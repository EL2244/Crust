import Graupel.Adaptive.Quantum.Proof.CoinTop
import Graupel.Moves.Proof.MemorySlots
import Graupel.Moves.Proof.NatCount
import Graupel.Moves.Quantum.Proof.ToolSteady
/-! # Across resharing with calls in superposition: the lists of coins, and the coins that the code waiting keeps -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady.Coins
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge Proof.Up
variable {Q Q' σ σ' α β π τ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} {L : Line}

/-! ## An identifier names one list -/
/-- The tasks of all batches and lists are noted, and their identifiers differ unless the flag is set. -/
def Named (P : Setting E) (m : Memory E L) : Prop := (∀ j s y, m.slot j s = some y → y.t ∈ m.tasks) ∧ (∀ y ∈ m.listed, y.1 ∈ m.tasks) ∧
  (¬ m.bad → ∀ t ∈ m.tasks, ∀ t' ∈ m.tasks, P.tid t = P.tid t' → t = t')
section
variable {P : Setting E} {m m' : Memory E L}
theorem step_keeps (s : Step P m m') : m.listed ⊆ m'.listed ∧ (m.bad → m'.bad) := by
  cases s <;> first
    | exact ⟨List.Subset.refl _, id⟩
    | exact ⟨List.subset_cons_self .., id⟩
    | exact ⟨List.Subset.refl _, fun h => by simp [h]⟩
theorem Named.step (g : Named P m) (s : Step P m m') : Named P m' := by
  have k := (step_keeps s).2
  cases s
  case coin j s t h c _ _ _ _ _ _ _ =>
    refine ⟨fun _ _ y e => ?_, fun y e => .tail _ (g.2.1 y e), fun n a u b v e => ?_⟩
    · rcases slot_cases e with ⟨-, -, rfl⟩ | ⟨-, e⟩; exacts [.head _, .tail _ (g.1 _ _ y e)]
    have new (a) (u : a ∈ m.tasks) (e : P.tid a = P.tid t) : a = t := by_contra fun d => n (by simpa using .inr ⟨a, u, d, e⟩)
    rcases List.mem_cons.1 u with u | u <;> rcases List.mem_cons.1 v with v | v
    exacts [u.trans v.symm, u.trans (new b v (u ▸ e.symm)).symm, (new a u (v ▸ e)).trans v.symm, g.2.2 (fun d => n (k d)) a u b v e]
  case reveal j s y h l o e _ _ _ _ _ _ =>
    refine ⟨fun _ _ z u => ?_, List.forall_mem_cons.2 ⟨g.1 j s y e, g.2.1⟩, g.2.2⟩
    rcases slot_cases u with ⟨-, -, rfl⟩ | ⟨-, u⟩; exacts [g.1 j s y e, g.1 _ _ z u]
  case toss e _ _ =>
    refine ⟨fun _ _ z u => ?_, g.2⟩
    rcases slot_cases u with ⟨-, -, rfl⟩ | ⟨-, u⟩; exacts [(g.1 _ _ _ e :), g.1 _ _ z u]
  all_goals exact ⟨g.1, g.2.1, fun n => g.2.2 fun d => n (k d)⟩
theorem Named.find (g : Named P m) (b : ¬ m.bad) {y} (a : y ∈ m.listed) :
    (m.listed.find? fun z => P.tid z.1 = P.tid y.1 ∧ z.2 = y.2) = some y := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, a, (by simp : decide (P.tid y.1 = P.tid y.1 ∧ y.2 = y.2) = true)⟩ :
    (m.listed.find? fun z => P.tid z.1 = P.tid y.1 ∧ z.2 = y.2).isSome)
  have u : P.tid z.1 = P.tid y.1 ∧ z.2 = y.2 := by simpa using List.find?_some e
  rw [e, Prod.ext (g.2.2 b _ (g.2.1 z (List.mem_of_find?_eq_some e)) _ (g.2.1 y a) u.1) u.2]
end

/-! ## The routine on coins serves two kinds of requests -/
/-- The requests that keep the state, and those that open a piece of a coin. -/
abbrev quiet (x : Call E L) : Bool := looks (.inl x)
def opening : Call E L → Bool | .reveal .. | .bare .. => true | _ => false
variable (toss : Toss.Call coins → τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Digest × τ))
/-- The routine with no draw, and with draws alone. -/
def asking : Toss.Call coins → τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Digest × τ) | .draw, c => pure (0, c) | x, c => toss x c
def drawing : Toss.Call coins → τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Digest × τ) | .ask .., c => pure (0, c) | x, c => toss x c
theorem tests_same {c c' : Code R E L σ} (e : c.test = c'.test) (stem l' o) : ∀ l s, c.tests stem l' o l s = c'.tests stem l' o l s
  | [], _ => rfl
  | k :: l, s => by simp only [Code.tests, e, tests_same e stem l' o l]
variable (P : Setting E) (κ : Dealt L)
  (pad : (x : Pads.Call (pads L P) L.Place) → π → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (x.Reply × π))
theorem serve_asking {x : Call E L} (h : ¬ quiet x) (h' : ¬ opening x) (s) :
    (waiting P κ pad toss).serve P x s = (waiting P κ pad (asking toss)).serve P x s := by
  have t := tests_same (c := waiting P κ pad toss) (c' := waiting P κ pad (asking toss)) rfl
  obtain ⟨m, s⟩ := s
  cases x
  case read r x => cases x <;> rfl
  case give r x v => cases x <;> rfl
  all_goals first | exact absurd rfl h | exact absurd rfl h' | (simp only [Code.serve, t]; try rfl)
theorem serve_drawing {x : Call E L} (h : opening x) (s) :
    (waiting P κ pad toss).serve P x s = (waiting P κ pad (drawing toss)).serve P x s := by
  have t := tests_same (c := waiting P κ pad toss) (c' := waiting P κ pad (drawing toss)) rfl
  obtain ⟨m, s⟩ := s
  cases x <;> first | cases h; done | (simp only [Code.serve, t]; rfl)

/-! ## Kept coins stay, and each list is claimed once -/
/-- The coins that were kept. -/
abbrev Kept (L : Line) := Job L × ByParty Digest → Option (List Digest × Digest)
/-- The lists with no coin. -/
def unkept (l : View L) (K : Kept L) : ℕ := #{y ∈ l.toFinset | K y = none}
/-- The coins of K₀ are kept, and n pays for k more and for a claim of each list with no coin. -/
def Owes (K₀ : Kept L) (k : ℕ) (v : View L) (s _ : Waiting L π τ) (n : ℕ) : Prop :=
  unkept v s.kept + k ≤ n ∧ ∀ y r, K₀ y = some r → s.kept y = some r
theorem unkept_keep {l} {K : Kept L} {y r} (mem : y ∈ l) (e : K y = none) : unkept l (update K y (some r)) + 1 ≤ unkept l K := by
  refine card_lt_card ⟨fun x h => ?_, fun h => ?_⟩
  · simp only [mem_filter] at h ⊢
    by_cases c : x = y
    · exact ⟨h.1, c ▸ e⟩
    · exact ⟨h.1, (update_of_ne c ..).symm.trans h.2⟩
  · simpa using h (mem_filter.2 ⟨List.mem_toFinset.2 mem, e⟩)
theorem kept_keep {K₀ K : Kept L} {y r} (e : K y = none) (h : ∀ y r, K₀ y = some r → K y = some r) (z v) (u : K₀ z = some v) :
    update K y (some r) z = some v := (update_of_ne (fun c => by rw [c] at u; cases e.symm.trans (h _ _ u)) ..).trans (h z v u)
variable {w : Q ⊕ Table' L → ℕ} (cells : ∀ z, w (.inr z) = 0) (pads0 : ∀ x p, Whole.Costs w (pad x p) 0)
  (asks : ∀ x c, Whole.Costs w (toss x c) x.isAsk.toNat) (K₀ : Kept L)
include cells in
theorem free_cell (z : Table' L) : (countJudge w).Still (· ≤ ·) 0 (table (R := R) z) (table z) :=
  fun k n r => ⟨(cells z).trans_le (Nat.zero_le _), fun a => ⟨a, rfl, by rw [cells]; exact r⟩⟩
omit P κ pad toss in
theorem owes_turns {v : View L} {c : ℕ} {p : Waiting L π τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (α × Waiting L π τ)}
    (h : ∀ s, Whole.Costs w (p s) c) (l : ∀ s, Leaves (·.2.kept = s.kept) (p s)) : Turns (countJudge w) (Owes K₀) v c p p :=
  fun k s _ n r => spent_of (h s) (l s) (by have := r.1; omega) fun a m e u => ⟨a, rfl, by rw [e]; have := r.1; omega, e ▸ r.2⟩
omit P κ pad toss in
theorem owes_goes {v : View L} {c : ℕ} {p : Waiting L π τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Waiting L π τ)}
    (h : ∀ s, Whole.Costs w (p s) c) (l : ∀ s, Leaves (·.kept = s.kept) (p s)) : Goes (countJudge w) (Owes K₀) v c p p :=
  fun k s _ n r => spent_of (h s) (l s) (by have := r.1; omega) fun a m e u => ⟨a, by rw [e]; have := r.1; omega, e ▸ r.2⟩
include cells pads0 asks in
set_option maxRecDepth 4000 in
theorem owes_follows : Follows (countJudge w) (waiting P κ pad toss) (waiting P κ pad toss) (Owes K₀) ⟨0, 1, 1, 0, 0, 0, 1⟩ := by
  have f := waiting_follows κ (j := countJudge w) (Low := fun k _ _ n => k ≤ n) (o := 1) (fun _ _ _ _ _ => le_trans)
    (fun _ _ z _ => free_cell cells z) (pad := pad) (pad' := pad)
    (fun x k p _ _ _ n r => spent_of (pads0 x p) (leaves_true _) (Nat.zero_le _) fun a m _ u => ⟨a, rfl, by omega⟩)
    (toss := toss) (toss' := toss) fun x k _ c _ _ (n : ℕ) r =>
      have r : k + x.isAsk.toNat ≤ n := by cases e : x.isAsk <;> simpa [e] using r
      spent_of (asks x c) (leaves_true _) (by omega) fun a m _ u => ⟨a, rfl, by omega⟩
  have same (s : Waiting L π τ) (c : ℕ) : s.Same s ∧ 0 + c ≤ c := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (Nat.zero_add c).le⟩
  have still {α : Type} {v : View L} {s s' : Waiting L π τ} {c} {p p' : Prog (Q ⊕ Table' L) (Two R Table'.Ans) α} (h : Whole.Costs w p c) :
      (countJudge w).Still (Owes K₀ · v s s') c p p' :=
    fun k n r => spent_of h (leaves_true _) (by have := r.1; omega) fun a m _ u => ⟨a, rfl, by have := r.1; omega, r.2⟩
  have any {α β : Type} {p : Prog (Q ⊕ Table' L) (Two R Table'.Ans) α} {g : α → Prog (Q ⊕ Table' L) (Two R Table'.Ans) β} {q : β → Prop}
      (h : ∀ a, Leaves q (g a)) : Leaves q (p >>= g) := leaves_bind (leaves_true _) fun a _ => h a
  refine {
    less := fun _ _ _ _ _ _ l r => ⟨by have := r.1; omega, r.2⟩, low := zero_le_one, low' := le_rfl
    up := fun v s _ z => still (f.up v s s z 0 _ (same s _)).costs
    commit := fun v s _ a b => still (f.commit v s s a b 0 _ (same s _)).costs
    gate := fun v s _ a b c d => still (f.gate v s s a b c d 0 _ (same s _)).costs
    look := fun v s _ z => still (f.look v s s z 0 _ (same s _)).costs
    edge := fun v a b c d e => owes_turns K₀ (fun s => (f.edge v a b c d e 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    value := fun v a => owes_turns K₀ (fun s => (f.value v a 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    give := fun v a b c => owes_goes K₀ (fun s => (f.give v a b c 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    enter := fun v a b => owes_goes K₀ (fun s => (f.enter v a b 0 s s _ (same s _)).costs) fun _ => rfl
    lot := fun v a b c d => owes_turns K₀ (fun s => (f.lot v a b c d 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    fix := fun v a b => owes_turns K₀ (fun s => (f.fix v a b 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    bare := fun v a b c d => owes_turns K₀ (fun s => (f.bare v a b c d 0 s s _ (same s _)).costs)
      fun _ => any fun _ => any fun _ => leaves_map _ fun _ => rfl
    «unseal» := fun v a b => owes_turns K₀ (fun s => (f.unseal v a b 0 s s _ (same s _)).costs) fun _ => any fun _ => leaves_map _ fun _ => rfl
    test := fun v a b c => owes_turns K₀ (fun s => (f.test v a b c 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    settle := fun m a b => owes_goes K₀ (fun s => (f.settle m a b 0 s s _ (same s _)).costs) fun _ => any fun _ => any fun _ => rfl
    free := fun v a b c d => owes_goes K₀ (fun s => (f.free v a b c d 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    emit := fun v a b c => owes_turns K₀ (fun s => (f.emit v a b c 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    tell := fun m a => owes_turns K₀ (fun s => (f.tell m a 0 s s _ (same s _)).costs) fun _ => any fun _ => leaves_map _ fun _ => rfl
    close := fun m a b c => owes_turns K₀ (fun s => (f.close m a b c 0 s s _ (same s _)).costs)
      fun _ => any fun _ => any fun _ => any fun _ => any fun _ => rfl
    mark := fun v a => owes_turns K₀ (fun s => (f.mark v a 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    sync := fun m a b => owes_goes K₀ (fun s => (f.sync m a b 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    grow := fun k v y s _ n r => ⟨?_, r.2⟩, frees := rfl
    coin := fun m tid l pieces k s _ n r => spent_of (f.coin m tid l pieces 0 s s _ (same s _)).costs
      (L := fun a => a.2.kept = s.kept ∨ ∃ y u, y ∈ m.listed ∧ s.kept y = none ∧ a.2.kept = update s.kept y (some u)) ?_
      (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_left _ _) r.1)) fun a c e u => ⟨a, rfl, ?_⟩ }
  · refine leaves_bind (due_new P m _ _ _ tid l pieces) ?_
    rintro (_ | c | y) new
    exacts [leaves_map _ fun _ => .inl rfl, .inl rfl, leaves_map _ fun _ => .inr ⟨y, _, (new y rfl).1, (new y rfl).2, rfl⟩]
  · have := r.1
    rcases e with e | ⟨y, v, mem, no, e⟩ <;> rw [Owes, e]
    · exact ⟨by dsimp only at this u; omega, r.2⟩
    · have := unkept_keep (r := v) mem no
      exact ⟨by dsimp only at *; omega, kept_keep no r.2⟩
  · have : unkept (y :: v) s.kept ≤ unkept v s.kept + 1 := by
      unfold unkept; rw [List.toFinset_cons, filter_insert]; split_ifs
      exacts [card_insert_le .., Nat.le_succ _]
    have := r.1
    dsimp only at *; omega
end Graupel.Reshare.Moves.Wide.Steady.Coins
