import RobustTables.Witness.Run.Prepare
import RobustTables.Witness.Run.Values

/-! # The run for `u`: a coordinator serves all rounds

No preparer is corrupt. The coordinator forms each reply from the messages that it got, names the set `K j` to party `j`, and follows the chain of digests on the set `K₀`. -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}

/-! ## Views that differ in the set `K` alone -/
def Reply.naming (K : Finset Name) : Y.Reply → Y.Reply | .first e _ => .first e K | y => y
/-- The view with the set `K` in its first reply. -/
def naming (K : Finset Name) (u : Y.Sight) : Y.Sight := { u with said := u.said.map fun t => (Reply.naming K t.1, t.2) }
theorem same_naming (K : Finset Name) (u : Y.Sight) : Same (naming K u) u := by
  refine ⟨List.length_map _, ?_, ?_, ?_, ?_, fun b => ?_⟩
  · simp only [Sight.first, naming, List.head?_map]
    rcases u.said.head? with _ | ⟨_ | _ | _, _⟩ <;> rfl
  · funext a c; simp only [Sight.weight, naming, List.head?_map]; cases u.said.head? <;> rfl
  · funext n m; simp only [Sight.kept, naming, List.getElem?_map]
    rcases u.said[n + 1]? with _ | ⟨_ | _ | _, _⟩ <;> rfl
  · funext n; simp only [Sight.coin, naming, List.getElem?_map]; cases u.said[n + 1]? <;> rfl
  · funext s; simp only [Sight.opened, naming, List.getLast?_map]
    rcases u.said.getLast? with _ | ⟨_ | _ | _, _⟩ <;> rfl
theorem naming_collect (b n) (K K' : Finset Name) (m) : Reply.naming K (collect Y b n K' m) = collect Y b n K m := by unfold collect; split_ifs <;> rfl
theorem hashed_collect (r : Rules) (b n) (K : Finset Name) (m) : hashed r (collect Y b n K m) = collect Y b n (if r.chain then K else ∅) m := by
  unfold collect; by_cases n = 0 <;> by_cases n ≤ ((Y.blocks b).getD []).length <;> simp only [*, if_true, if_false, hashed]
theorem collect_congr {b n K} {m m' : p.Party → Y.Msg} (h : ∀ j ∈ X.crew b, m j = m' j) : collect Y b n K m = collect Y b n K m' := by
  have e (x) : ∑ j ∈ X.crew b, m j (.inr x) = ∑ j ∈ X.crew b, m' j (.inr x) := sum_congr rfl fun j hj => by rw [h j hj]
  have e' (x s) : Y.slots₁.decode (X.crew b) (fun j => m j (.inl x)) s = Y.slots₁.decode (X.crew b) (fun j => m' j (.inl x)) s :=
    sum_congr rfl fun j hj => by simp only [h j hj]
  simp only [collect, e, e']
theorem Served.named {U G b w} {u : Y.Sight} (h : Served C U G b w u) (pos : 0 < u.said.length) (K) : (naming K u).first.2 = K := by
  induction h with
  | start g g' => exact absurd pos (Nat.lt_irrefl 0)
  | @reply u _ _ _ _ _ _ ih =>
    obtain ⟨n, l, _ | ⟨y, said⟩⟩ := u
    exacts [rfl, ih (Nat.succ_pos _)]

/-! ## The script -/
section Script
variable (b : Name) (K : p.Party → Finset Name) (K₀ : Finset Name)
/-- Runs `f` for each preparer. -/
def all (f : p.Party → Y.Player C (Option β)) : Y.Player C (p.Party → Option β) := gather f (X.crew b).toList fun _ => none
/-- One reply to all preparers. It gives the next digest and the answers. -/
def round (n : ℕ) (g : Y.Dg) (m : p.Party → Y.Msg) : Y.Player C (Y.Dg × (p.Party → Option (Y.Msg ⊕ Y.Dg))) := do
  let a : Option (Y.Dg × Y.Coins) ← turn (.ask (.inl (.step (n + 1) g (collect Y b n K₀ m))))
  pure (a.elim g (·.1), ← all b fun j => turn (.reply j b (collect Y b n (K j) m)))
/-- Root, reveals and list, under the last digest `g` and on the commitments `h`. -/
def tally (g : Y.Dg) (h : p.Party → Option Y.Dg) : Y.Player C Unit := do
  let ρ : Option Y.Dg ← turn (.ask (.inr (.root g fun j => if j ∈ X.crew b then h j else none)))
  let e ← all b fun j => turn (.root j b (ρ.getD g))
  let _ ← all b fun j => turn (.list j b fun l => (e l).getD 0)
/-- The last `k + 1` replies and the tally. The script ends if a party stops. -/
def rounds : (k n : ℕ) → Y.Dg → (p.Party → Y.Msg) → Y.Player C Unit
  | 0, n, g, m => do let y ← round b K K₀ n g m; tally b y.1 fun j => (y.2 j).bind Sum.getRight?
  | k + 1, n, g, m => do
    let y ← round b K K₀ n g m
    if ∀ j ∈ X.crew b, y.2 j ≠ none then rounds k (n + 1) y.1 fun j => ((y.2 j).bind Sum.getLeft?).getD (m j) else pure ()
/-- The whole script, from the first state. -/
def play : Y.Player C Unit := do
  prepare b
  let g : Option Y.Dg ← turn (.ask (.inl (.name (b, []))))
  let m ← all b fun j => turn (.start j b [])
  rounds b K K₀ (Sight.rounds Y b - 1) 0 (g.getD (Classical.arbitrary _)) fun j => (m j).getD fun | .inl _ => 0 | .inr _ => 0
end Script

/-! ## Sweeps over all preparers -/
/-- What a step of `j` changes: its run, its seats in tallies and its stage. -/
def own (b : Name) (w : World Y C) (j : p.Party) : Option (Y.Sight × Phase) × (Y.Dg → Option (Y.tallying C).commits.Seat) × Firm.Stage :=
  (w.1.2.1.runs j b, fun κ => w.2.seat κ j, w.1.1.1.stage j b)
variable {r : Rules} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {b : Name} {w : World Y C}
theorem sweep {f : p.Party → Y.Player C (Option β)} {I : Finset p.Party → World Y C → Prop} {A : p.Party → _ → Prop} {B : p.Party → Option β → _ → Prop}
    (step : ∀ D w, ∀ j ∈ X.crew b, j ∉ D → I D w → A j (own b w j) →
      Ends r U N key E (fun x w' => I (insert j D) w' ∧ B j x (own b w' j) ∧ ∀ l ≠ j, own b w' l = own b w l) (f j) w)
    (h : I ∅ w) (h' : ∀ j ∈ X.crew b, A j (own b w j)) :
    Ends r U N key E (fun m w' => I (X.crew b) w' ∧ ∀ j ∈ X.crew b, B j (m j) (own b w' j)) (all b f) w := by
  refine (ends_all (Inv := fun D m w => I D w ∧ ∀ j ∈ X.crew b, if j ∈ D then B j (m j) (own b w j) else A j (own b w j)) (fun D m w j hj new h => ?_)
    ⟨h, by simpa using h'⟩).mono fun m w h => ⟨h.1, fun j hj => by simpa [hj] using h.2 j hj⟩
  refine (step D w j hj new h.1 (by simpa [new] using h.2 j hj)).mono fun x w' k => ⟨k.1, fun l hl => ?_⟩
  by_cases c : l = j
  · subst c; simpa using k.2.1
  · simpa [c, k.2.2 l c] using h.2 l hl

/-- What all steps keep: the values of the batch, the string and true values in the vault. -/
structure Kept (key : Key) (b : Name) (μ : Y.Masks) (G : Y.Ground) (w : World Y C) : Prop where
  known : w.1.2.1.known = some (blankKnown Y)
  offers : w.1.2.1.offers b = some (blankOffer Y, μ)
  ground : groundOf key w.1.1 (blankKnown Y) (blankOffer Y, μ) = G
  string : ∀ y ∈ w.1.2.1.string b, y = []
  true : ∀ a ∈ X.attempts b, (w.1.1.2.2.nonces a).reply = trueReply G.under a
/-- The passes of the parties in `D`. The first one fixes the set, and the run is broken exactly if a later one holds another set. -/
structure Passed (b : Name) (K : p.Party → Finset Name) (D : Finset p.Party) (w : World Y C) : Prop where
  first : ∀ K₁ ∈ w.1.1.1.chosen b, ∃ j ∈ D, K j = K₁
  done : ∀ j ∈ D, w.1.1.1.chosen b ≠ none ∧ (w.1.1.1.chosen b = some (K j) → w.1.1.1.stage j b = .passed)
  broken : w.1.2.2 ↔ ∃ j ∈ D, w.1.1.1.chosen b ≠ some (K j)
/-- A party has stopped at the coin of a level that meets a node. -/
def Stopped (b : Name) (T : Y.Track) : Prop :=
  ∃ j u, T.runs j b = some (u, .over) ∧ ∃ t ∈ u.said, (∃ g, t.1 = .level g) ∧ SeedEngine.Meets Y.node t.2.2
/-- The end of the script. -/
def Done (b : Name) (K : p.Party → Finset Name) (w : World Y C) : Prop :=
  Passed b K (X.crew b) w ∨ (Y.blocks b ≠ none ∧ Stopped b w.1.2.1 ∧ ¬ w.1.2.2)
theorem own_put {s T br τ j u x l} (h : l ≠ j) : own (Y := Y) (C := C) b ((s, Track.put T j b u x, br), τ) l = own b ((s, T, br), τ) l := by simp [own, Track.put, h]
theorem own_seat {s τ κ j x l} (h : l ≠ j) : own (Y := Y) (C := C) b (s, Committing.State.put τ κ j x) l = own b (s, τ) l := by
  refine Prod.ext rfl (Prod.ext (funext fun κ' => ?_) rfl)
  by_cases c : κ' = κ
  · subst c; simp [own, Committing.State.put, h]
  · simp [own, Committing.State.put, c]

end RobustTables.Witness.Run
