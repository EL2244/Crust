import RobustTables.Witness.SwornRunKept
import RobustTables.Witness.Controls.Frame

/-! # An honest account is given and answered: a run from the first state -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open RobustTools (Checks Accounting)
open RobustTables.Sworn (Fns Keys low more keysIn)
open Adaptive.Records (Scheme)
open RobustTables.Sworn (Told statementOf)
open RobustTables.Sworn.Blinding (routes)
open RobustTables.Witness.Controls (Fix mem_quiet key_ends run_act moveBy_all step_act)
namespace Giving
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {α β : Type} {Q : ℕ} {key : Key} {g : Fns Y C} {t : Y.Streams C} {ε : ℝ}

def play' (x : X.Move) : Y.Player C (Option x.Reply) := call' (.move x)
/-- The call that makes an item. -/
def making : Item → Call p | .attempt a => .nonce a 0 | .kit κ => .kit κ 0 | .coin n => .coin n
/-- Makes the items, and names zero points. -/
def stock : List Item → Y.Player C Unit
  | [] => pure ()
  | y :: L => do let _ ← play' (.late (.call (making y) fun _ => {})); let _ ← play' (.name (some y) {} 0); stock L
/-- The key, the batch of the attempt `a`, the lock, ready and pass of `j` with `K = {a}`, the known streams, and single keys. -/
def opening (j : p.Party) (a : Name) : Y.Player C (Option (Option X.Keys)) := do
  let b := X.batch (.attempt a)
  let _ ← play' (.late (.call .key fun _ => {})); let _ ← play' (.name none {} 0); stock (X.items b)
  let _ ← play' (.lock j b); let _ ← play' (.ready j b); let _ ← play' (.pass j b {a})
  call' (.fix {} 0)
  play' (.single j a)
/-- Then the account of `j` on these keys, and the answer of `l`. -/
def script (j l : p.Party) (a : Name) : Y.Player C (Option ((Y.accounting C).Talk × Option Y.Γ.Sig) × Option ((c : Ring) → Y.carrier c)) := do
  let y := ((← opening j a).bind id).getD 0
  account (onKeys a y) j l (.inl (.keys a y))

/-- The tables that the moves read. -/
def fixOf (g : Fns Y C) : Fix X :=
  ⟨fun z => routes g (.inl (.inl (.inl z))), fun z => routes g (.inl (.inl (.inr z))), fun z => routes g (.inl (.inr z)), fun z => routes g (.inr z)⟩
theorem fixOf_all : (fixOf g).all = routes g := funext fun z => by rcases z with ((z | z) | z) | z <;> rfl
variable {P : β → X.State × Y.Oath C → Keys Y → Prop} {F : X.Front} {W : X.Held} {V : Vault p} {O : Y.Oath C} {b : Keys Y}
theorem on_move {x : X.Move} (hx : ¬ Gone x) {f : Option x.Reply → Y.Player C β} {s}
    (h : ∀ r ∈ (fixed (routes g) (move C C' Q key (trimmed x) s)).support, ∀ v, HEq v (some r.1) → Ends C' Q key g t P (f v) (r.2, O) b) :
    Ends C' Q key g t P (play' x >>= f) (s, O) b :=
  ends_then (T := fun v u b => Ends C' Q key g t P (f v) u b) (ends_call (.move x) fun y hy => by
    obtain ⟨r, hr, e, e', e''⟩ := mem_move hx hy
    rw [e', e'']; exact h r hr _ e) fun _ _ _ h => h
/-- A move with one end. -/
theorem on_pure {x : X.Move} (hx : ¬ Gone x) {f : Option x.Reply → Y.Player C β} {s s' v} (e : move C C' Q key (trimmed x) s = pure (v, s'))
    (h : ∀ v, Ends C' Q key g t P (f v) (s', O) b) : Ends C' Q key g t P (play' x >>= f) (s, O) b := on_move hx fun r hr v _ => by
  rw [e] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h v
theorem mem_call {x : Call p} {s r} (hr : r ∈ (fixed (routes g) (move C C' Q key (.late (.call x fun _ => {})) s)).support) :
    r ∈ (fixed (fixOf g).all (Controls.runBy {} C C' Q key (Controls.plain x) s)).support := by
  rwa [fixOf_all, Controls.plain, Controls.late, run_act, moveBy_all]
/-- The key stands, nobody has moved, and the items in `D` are named. -/
structure Early (key : Key) (D : Set Item) (F : X.Front) (W : X.Held) : Prop where
  keyed : W.desk.book.key = some key.pub
  first : F.names none ≠ none
  named : ∀ y ∈ D, F.names (some y) ≠ none
  still : F.stage = (fun _ _ => .fresh) ∧ F.spoiled = ∅ ∧ F.chosen = fun _ => none
theorem stock_ends (L : List Item) {D} (h : Early key D F W) :
    Ends C' Q key g t (fun _ u b' => Early key (D ∪ {y | y ∈ L}) u.1.1 u.1.2.1 ∧ u.2 = O ∧ b' = b) (stock L) ((F, W, V), O) b := by
  induction L generalizing D F W V with
  | nil => exact ends_pure ⟨by simpa using h, rfl, rfl⟩
  | cons y L ih =>
    refine on_move id fun r hr _ _ => ?_
    obtain ⟨z, hz, rfl⟩ := (mem_quiet (by cases y <;> trivial) (by cases y <;> trivial)).1 (mem_call hr)
    have made : z.1.2.key = some key.pub ∧ y ∈ z.1.2.made := by
      rw [step_act h.keyed] at hz
      cases y <;> simp only [making, Book.act] at hz <;> split_ifs at hz with c
      all_goals first
        | (rw [mem_lawWith_pure.1 hz]; exact ⟨h.keyed, c⟩)
        | (obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hz; exact ⟨h.keyed, .inl rfl⟩)
    refine on_pure id rfl fun _ => fun u hu => (ih (D := insert y D) ?_ u hu).imp_left fun e => ⟨e.keyed, e.first, fun x hx => e.named x (by simpa [or_left_comm, or_assoc] using hx), e.still⟩
    simp only [Front.note]
    split_ifs with c
    · refine ⟨made.1, by simpa using h.first, fun x hx => ?_, h.still⟩
      by_cases e : x = y
      · simp [e]
      · simpa [e] using h.named x (hx.resolve_left e)
    · refine ⟨made.1, h.first, fun x hx => hx.elim (fun e n => c ⟨e ▸ n, ?_⟩) (h.named x), h.still⟩
      rintro _ ⟨⟩; exact made.2
theorem opening_ends (ok : X.Ok ε) (hk : KeyTest key.2) {j a} (hj : j ∈ X.makers (.attempt a) \ C) :
    Ends C' Q key g t (fun r u b' => b' = b ∧ u.2.fixed ≠ none ∧ u.2.proved = (fun _ _ => none) ∧ ∃ y, r = some (some y) ∧ Told u.1 j (.inl (.keys a y)))
      (opening j a) (({}, {}, {}), {}) b := by
  have mem : Item.attempt a ∈ X.items (X.batch (.attempt a)) := ((ok.items _).2 _).2 rfl
  refine on_move id fun r hr _ _ => ?_
  rw [(key_ends hk).1 (mem_call hr)]
  refine on_pure id rfl fun _ => ends_then (stock_ends (D := ∅) _ ⟨rfl, by simp [Front.note], nofun, by simp [Front.note]⟩) ?_
  rintro _ ⟨⟨F, W, V⟩, _⟩ b ⟨h, rfl, rfl⟩
  obtain ⟨stage, spoiled, chosen⟩ := h.still
  dsimp only at h stage spoiled chosen
  have lock : F.MayLock C j (X.batch (.attempt a)) := ⟨hj, by rw [stage], h.first, fun y hy => h.named y (.inr hy)⟩
  refine on_move id fun r hr _ _ => ?_
  change r ∈ (fixed _ (Firm.move C C' Q key (.lock j _) _)).support at hr
  rw [Firm.move, if_pos lock] at hr
  obtain ⟨rows, -, hr⟩ := Pairs.mem_seq.1 hr
  obtain ⟨_, -, hr⟩ := Pairs.mem_seq.1 hr
  rw [Pairs.mem_pure.1 hr]
  refine on_pure id rfl fun _ => on_pure id rfl fun _ => ?_
  refine ends_then (T := fun _ u b' => u = (_, { fixed := some ({}, 0) }) ∧ b' = b) (ends_call (.fix {} 0) fun y hy => by
    rw [mem_lawWith_pure.1 hy]; exact ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  rw [← bind_pure (play' _)]
  refine on_move id fun r hr v e => ?_
  have att : a ∈ X.attempts (X.batch (.attempt a)) := List.mem_filterMap.2 ⟨_, mem, rfl⟩
  change r ∈ (fixed _ (Firm.move C C' Q key (.single j a) _)).support at hr
  rw [Firm.move, if_pos (by simp [Front.Audits, Front.note, Front.move, spoiled, chosen, att])] at hr
  obtain ⟨k, -, rfl⟩ := Pairs.mem_map.1 hr
  exact ends_pure ⟨rfl, nofun, rfl, _, eq_of_heq e, by simp [Told, Front.tell]⟩
end Giving
open Giving

variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {ε : ℝ}
/-- **An honest account is given and answered, from the first state.** The adversary makes and names a batch, takes the honest preparer `j` through lock, ready and pass, asks for
single keys and for the account on them, and hands the summary to the honest holder `l`. Under all fixed oracles and streams, for a key that passes its test and a signer
whose signatures pass, `j` sends a message with a signature and `l` sends values. -/
theorem account_played (fine : X.Fine C C' ε) (ok : Y.Ok C) (hk : KeyTest key.2) (g : Fns Y C) (t : Y.Streams C) (b : Keys Y) {j l : p.Party} {a : Name}
    (hj : j ∈ X.makers (.attempt a) \ C) (hl : l ∉ C) (signs : Signs b j) : ∀ z ∈ (run C' Q key g t (script j l a) (({}, {}, {}), {}) b).support, Served z.1.1 := by
  intro z hz
  rw [script, run_eq, serve_seq] at hz
  obtain ⟨y, hy, hz⟩ := mem_lawWith_seq.1 hz
  rw [← run_eq] at hy
  obtain ⟨e, fix, new, k, r, told⟩ := opening_ends fine.ok hk hj y hy
  rw [r] at hz
  refine account_given fine ok g t b _ (mem_sdiff.1 hj).2 hl (.inl (.keys a k)) y hy fix (by rw [new]) told (fun c => .inl ?_) (e ▸ signs) z ((run_eq ..).symm ▸ hz)
  cases c <;> simp [statementOf, onKeys, plain, rows]
/-- **The premises on parties and keys can be met:** each attempt has an honest preparer, and the keys of a correct scheme sign. -/
theorem account_met (fine : X.Fine C C' ε) (a : Name) : (∃ j, j ∈ X.makers (.attempt a) \ C) ∧
    ((∀ k ∈ Y.Γ.keygen.support, ∀ m, ∀ s ∈ (Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ Y.Γ.checks k.1 m σ) →
      ∀ b : Keys Y, ∀ j, b.key j ∈ Y.Γ.keygen.support → Signs b j) := by
  refine ⟨card_pos.1 ?_, fun h b j hb => h _ hb⟩
  have := le_card_sdiff C (X.makers (.attempt a))
  have := fine.ok.crews (X.batch (.attempt a))
  have := card_le_card fine.sub
  have := fine.card
  have := fine.ok.holders.2.1
  unfold makers at *
  omega
/-- **Coins that meet no node can be met.** The four statements have products over the two fields of a dispute alone. -/
theorem far_met (hK : 15 < Fintype.card X.R.K) (hL : 15 < Fintype.card X.R.L) (g : Fns Y C) :
    ∃ g' : Fns Y C, low g' = low g ∧ ∀ a F j c, Far g' (statementOf Y a F j c) := by
  have out {K : Type} [Field K] [Fintype K] (h : 15 < Fintype.card K) (ν : ℕ → K) : ∃ z, ¬ SeedEngine.Meets ν z := by
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card (s := (range 15).image ν) (t := univ) (card_image_le.trans_lt (by simpa using h))
    exact ⟨z, fun ⟨m, lt, e⟩ => hz (mem_image.2 ⟨m, mem_range.2 lt, (sub_eq_zero.1 (by simpa using e)).symm⟩)⟩
  obtain ⟨x, hx⟩ := out hK (Y.node .key)
  obtain ⟨y, hy⟩ := out hL (Y.node .wide)
  let coins : (Y.accounting C).Coins := fun | .key => (0, x) | .wide => (0, y) | .lane => 0 | .word => 0
  refine ⟨fun | .inr (.inl (.step _ d _)) => (d, coins) | z => g z, rfl, fun a F j c r => ?_⟩
  cases r
  · exact .inr fun _ _ _ => hx
  · exact .inr fun _ _ _ => hy
  all_goals rcases c with (_ | _) | (_ | _) <;> exact .inl (by simp [statementOf, onSums, onKeys, onLanes, onRow, plain, rows, comp_def])

end RobustTables.Witness
