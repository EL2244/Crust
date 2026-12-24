import LargeRobust.Witness.Script
import LargeTables.Proof.Signer.Honest.Reach
import LargeTables.Proof.Signer.Verdict
import SeedEngine.Proof.SharingTools

/-! # The phases of a list: stock, List, Number, Release, and the steps of disputes -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Plus KeyTest Fit ShortShift shift)
open MoulinTables.Witness (Steady)
open LargeTables (Profile Listing Long index)
variable {p : Profile} {W : Wires p}

/-- The list of S on the attempt, kit and coin with the name 0, with w* = 0. -/
def listOf (S : Finset p.Party) (msg : Bytes) : Listing p := ⟨S, msg, 0, [⟨0, 0, 0⟩]⟩
/-- The polynomial of degree #C' with the value y, which is zero on C'. -/
def through {F : Type} [CommRing F] (π : Points p.Party F) (a : F) (C' : Finset p.Party) (y : F) : F[X] :=
  if h : π.Slot a then (Points.shares_fill h Set.univ C' y 0).choose else 0
theorem through_spec {F : Type} [CommRing F] {π : Points p.Party F} {a : F} (h : π.Slot a) (C' : Finset p.Party) (y : F) :
    (through π a C' y).natDegree ≤ #C' ∧ (through π a C' y).eval a = y ∧ ∀ j, (through π a C' y).eval (π.x j) = π.fill a C' y 0 j := by
  rw [through, dif_pos h]
  have := (Points.shares_fill h Set.univ C' y 0).choose_spec
  exact ⟨this.1, this.2.1, fun j => this.2.2 j trivial⟩

namespace Own
variable (o : Own W)
def markAll (l : Listing p) (m : Mark W) : Own W := { o with mark := fun y => if y ∈ LargeTables.Listing.all l then some m else o.mark y }
def send (v : View W) : Own W := { o with lists := update o.lists v.list.coin (some v), called := insert v o.called }
def vote (w : Vote W) : Own W := { o with votes := insert w o.votes }
def tell (v : View W) : Own W := { o with told := insert v o.told }
def burn (v : View W) : Own W := (o.markAll v.list (.burnt v)).vote (.burn v)
/-- A holder with nothing, and one with the three free items. -/
def blank : Own W := ⟨fun _ => none, 0, fun _ => none, ∅, ∅, ∅⟩
def fresh : Own W := { blank with mark := fun y => if y = .coin 0 ∨ y = .attempt 0 ∨ y = .kit 0 then some .free else none }
end Own
/-- The key has shown, and records, disputes and memories are the given ones. -/
structure At (key : Key) (B : Book W) (R : Name → Option (Record W)) (O L : Set (View W)) (o : p.Party → Own W) : Prop where
  (key : B.key = some key.pub) (records : B.records = R) (opened : B.opened = O) (released : B.released = L)
  own : ∀ j, own B j = o j
/-- The step changes the memory of j to o, and nothing else. -/
def Changes (B B' : Book W) (j : p.Party) (o : Own W) : Prop := shared B' = shared B ∧ own B' j = o ∧ ∀ i ≠ j, own B' i = own B i

variable {H : Bytes → Out} {key : Key} {r : Option Rule} {C C' S : Finset p.Party} {Q : ℕ} {B : Book W} {V : Vault W} {P : Book W → Vault W → Prop}
  {R : Name → Option (Record W)} {O L : Set (View W)} {o : p.Party → Own W} {msg : Bytes} {c : Chal} {l : Steps W} {j : p.Party} {v : View W}
theorem At.mark (h : At key B R O L o) (j) : B.mark j = (o j).mark := congrArg Own.mark (h.own j)
theorem At.took (h : At key B R O L o) (j) : B.took j = (o j).took := congrArg Own.took (h.own j)
theorem At.lists (h : At key B R O L o) (j) : B.lists j = (o j).lists := congrArg Own.lists (h.own j)
theorem At.told (h : At key B R O L o) (j) : B.told j = (o j).told := congrArg Own.told (h.own j)
theorem At.called (h : At key B R O L o) (j) : B.called j = (o j).called := congrArg Own.called (h.own j)
theorem At.votes (h : At key B R O L o) (j) : B.votes j = (o j).votes := congrArg Own.votes (h.own j)
theorem At.congr {o'} (h : At key B R O L o) (e : ∀ j, o j = o' j) : At key B R O L o' := funext e ▸ h
/-- A loop over the holders of T. -/
theorem Leads.loop (h : At key B R O L o) (f : p.Party → Book W → Call W) (new : p.Party → Own W) (T : Finset p.Party)
    (step : ∀ j ∈ T, ∀ B' o', At key B' R O L o' → o' j = o j → (∀ i ∉ T, o' i = o i) → (∀ i, o' i = o i ∨ o' i = new i) →
      ∃ a B'', Gives H key (actBy r C C' Q B' key.pub (f j B')) V (a, B'') ∧ Changes B' B'' j (new j))
    (next : ∀ B', At key B' R O L (fun j => if j ∈ T then new j else o j) → Leads H key r C C' Q l B' V P) : Leads H key r C C' Q (T.toList.map f ++ l) B V P := by
  have at' {B' o'} (s : shared B' = shared B) (e : ∀ j, own B' j = o' j) : At key B' R O L o' := by
    simp only [shared, Prod.mk.injEq] at s
    exact ⟨s.1.trans h.key, s.2.2.2.2.1.trans h.records, s.2.2.2.2.2.1.trans h.opened, s.2.2.2.2.2.2.1.trans h.released, e⟩
  exact Leads.holders h.key f new T (fun j hj B' s a b d => step j hj B' (own B') (at' s fun _ => rfl) (a.trans (h.own j)) (fun i hi => (b i hi).trans (h.own i))
    fun i => (d i).imp_left (·.trans (h.own i))) fun B' s e => next B' (at' s fun j => by rw [e, h.own])
theorem changes_burn {x : Own W} (h : own B j = x) : Changes B (B.burning j v).2 j (x.burn v) :=
  ⟨rfl, by simp [← h, own, Own.burn, Own.markAll, Own.vote, Book.burning, Book.markAll, Book.setMarks, Book.vote],
    fun i hi => by simp [own, Book.burning, Book.markAll, Book.setMarks, Book.vote, hi]⟩
theorem changes_send {x : Own W} (h : own B j = x) : Changes B (B.send j v) j (x.send v) :=
  ⟨rfl, by simp [← h, own, Own.send, Book.send], fun i hi => by simp [own, Book.send, hi]⟩
theorem changes_vote {w} {x : Own W} (h : own B j = x) : Changes B (B.vote j w) j (x.vote w) :=
  ⟨rfl, by simp [← h, own, Own.vote, Book.vote], fun i hi => by simp [own, Book.vote, hi]⟩
theorem At.changed {B' o'} (h : At key B R O L o) (d : Changes B B' j o') : At key B' R O L (update o j o') := by
  have s := d.1; simp only [shared, Prod.mk.injEq] at s
  refine ⟨s.1.trans h.key, s.2.2.2.2.1.trans h.records, s.2.2.2.2.2.1.trans h.opened, s.2.2.2.2.2.2.1.trans h.released, fun i => ?_⟩
  by_cases e : i = j
  · subst e; rw [d.2.1, update_self]
  · rw [d.2.2 i e, update_of_ne e, h.own]

/-! ## Stock -/
variable (C) in
/-- Key, items, Commit on zero shares that are put right, passes, and Take with w* = 0. -/
def stock : Steps W := [fun _ => .key, fun _ => .nonce 0, fun _ => .kit 0, fun _ => .coin 0, fun _ => .commit 0 ⟨0, 0, 0, 0, 0, 0⟩] ++
  (Cᶜ.toList.map (fun j _ => .hold j (.coin 0)) ++ (Cᶜ.toList.map (fun j _ => .hold j (.kit 0)) ++ (Cᶜ.toList.map (fun j _ => .hold j (.attempt 0)) ++
  Cᶜ.toList.map fun j _ => .take j 0 0)))
/-- The key passes its test, the hash gives the message the fit challenge c with a short shift, and the cap holds an attempt. -/
structure Easy (H : Bytes → Out) (key : Key) (msg : Bytes) (c : Chal) (Q : ℕ) : Prop where
  (test : KeyTest key.2) (steady : Steady H key msg c) (fit : Fit c) (short : ShortShift (shift c key.2)) (cap : 1 ≤ Q)
theorem tr_value (one : W.tr W.one = 1) (a κ c) : W.tr (V.value key a κ c) = LargeTables.statistic key.2 (V.base.nonces a) c + (V.base.kits κ).mask := by
  rw [Vault.value, withTrace, map_add, map_nsmul, one, nsmul_one, ZMod.natCast_zmod_val, add_sub_cancel]
theorem bit_iff (κ D) : V.Bit κ D ↔ (V.base.kits κ).Passes (index D) := by
  have : ((cell D).val : ℤ) = index D % 128 := by
    have := Int.emod_nonneg (index D) (show (128 : ℤ) ≠ 0 by norm_num); have := Int.emod_lt_of_pos (index D) (show (0 : ℤ) < 128 by norm_num)
    simp only [cell, Fin.val_ofNat]; omega
  simp only [Vault.Bit, LargeTables.Kit.Passes, this]; omega
theorem taken (a : At key B R O L fun _ => .blank) (made : ∀ y, y = .coin 0 ∨ y = .attempt 0 ∨ y = .kit 0 → y ∈ B.made) (com : 0 ∈ B.committed)
    (next : ∀ B, At key B R O L (fun j => if j ∈ C then .blank else .fresh) → Leads H key r C C' Q l B V P) :
    Leads H key r C C' Q (Cᶜ.toList.map (fun j _ => .hold j (.coin 0)) ++ (Cᶜ.toList.map (fun j _ => .hold j (.kit 0)) ++
      (Cᶜ.toList.map (fun j _ => .hold j (.attempt 0)) ++ (Cᶜ.toList.map (fun j _ => .take j 0 0) ++ l)))) B V P := by
  have hk := a.key
  have o₀ := a.own
  let m (y : Item) (a : Mark W) (o : Own W) : Own W := { o with mark := update o.mark y (some a) }
  have hold (y : Item) (a : Mark W) (ha : a = match y with | .attempt _ => .waits | _ => .free) (hy : y ∈ B.made) (o : Own W) (no : o.mark y = none) {B' l}
      (s : shared B' = shared B) (e : ∀ j, own B' j = if j ∈ Cᶜ then o else .blank)
      (next : ∀ B'', shared B'' = shared B → (∀ j, own B'' j = if j ∈ Cᶜ then m y a o else .blank) → Leads H key r C C' Q l B'' V P) :
      Leads H key r C C' Q (Cᶜ.toList.map (fun j _ => .hold j y) ++ l) B' V P := by
    refine Leads.holders ((congrArg (·.1) s).trans hk) _ (fun _ => m y a o) _ (fun j hj B'' s' a' _ _ => ?_) fun B'' s' e' => next B'' (s'.trans s) fun j => by
      rw [e', e]; split_ifs <;> rfl
    have a' := a'.trans ((e j).trans (if_pos hj))
    have md : B''.made = B.made := congrArg (·.2.1) (s'.trans s)
    simp only [actBy, Book.act]
    rw [if_pos ⟨mem_compl.1 hj, md ▸ hy, (congrFun (congrArg Own.mark a') y).trans no⟩]
    refine ⟨_, _, gives_pure _, rfl, ?_, fun i hi => by simp [own, Book.setMarks, hi]⟩
    subst a' ha; simp [own, Book.setMarks, m]; cases y <;> rfl
  refine hold (.coin 0) .free rfl (made _ (by simp)) .blank rfl rfl (fun j => by simp [o₀]) fun B₁ s₁ e₁ =>
    hold (.kit 0) .free rfl (made _ (by simp)) _ (by simp [m, Own.blank]) s₁ e₁ fun B₂ s₂ e₂ =>
    hold (.attempt 0) .waits rfl (made _ (by simp)) _ (by simp [m, Own.blank]) s₂ e₂ fun B₃ s₃ e₃ => ?_
  refine Leads.holders ((congrArg (·.1) s₃).trans hk) _ (fun _ => .fresh) _ (fun j hj B' s' a' _ _ => ?_) fun B' s' e' => next B' ?_
  · have a' := a'.trans ((e₃ j).trans (if_pos hj))
    have md : B'.committed = B.committed := congrArg (·.2.2.1) (s'.trans s₃)
    simp only [own, m, Own.blank, Own.mk.injEq] at a'
    simp only [actBy, Book.act]
    rw [if_pos ⟨by simp [a'.1], md ▸ com⟩]
    refine ⟨_, _, gives_pure _, rfl, ?_, fun i hi => by simp [own, Book.setMarks, hi]⟩
    simp only [own, Book.setMarks, update_self, a', Own.fresh, Own.blank, Own.mk.injEq, and_true]
    refine ⟨funext fun y => ?_, by simp⟩
    by_cases a₁ : y = .attempt 0
    · subst a₁; simp
    by_cases a₂ : y = .kit 0
    · subst a₂; simp
    by_cases a₃ : y = .coin 0
    · subst a₃; simp
    · simp [a₁, a₂, a₃]
  · have s := s'.trans s₃; simp only [shared, Prod.mk.injEq] at s
    refine ⟨s.1.trans hk, s.2.2.2.2.1.trans a.records, s.2.2.2.2.2.1.trans a.opened, s.2.2.2.2.2.2.1.trans a.released, fun j => ?_⟩
    rw [e', e₃]; by_cases h : j ∈ C <;> simp [h]
theorem stocked (e : Easy H key msg c Q) (one : W.tr W.one = 1) (pass : Prop)
    (next : ∀ B V, At key B (fun _ => none) ∅ ∅ (fun j => if j ∈ C then .blank else .fresh) → (V.Bit 0 (W.tr (V.value key 0 0 c)) ↔ pass) →
      Leads H key r C C' Q l B V P) : Leads H key r C C' Q (stock C ++ l) {} {} P := by
  have below {x : LargeTables.Ask p} {V : Vault W} {y} (h : y ∈ (LargeTables.Vault.answer key x V.base).support) :
      (y.1, { V with base := y.2 }) ∈ (V.below key x).support := (PMF.mem_support_map_iff ..).2 ⟨y, h, rfl⟩
  simp only [stock, List.cons_append, List.nil_append, List.append_assoc]
  refine .cons ?_
  simp only [stepBy, Book.step, if_false]
  refine reaches_vault (r := (some key.pub, {})) (below (x := .key) (V := {}) (y := (some key.pub, {})) (by simp [LargeTables.Vault.answer, e.test, pure])) (.cons ?_)
  rw [step_act (k := key.pub) rfl]
  simp only [actBy, Book.act, Set.mem_empty_iff_false, if_false]
  refine reaches_vault (below (LargeTables.Signer.Honest.nonce_reaches key 0 _)) (.cons ?_)
  rw [step_act (k := key.pub) rfl]
  simp only [actBy, Book.act]
  rw [if_neg (by simp)]
  obtain ⟨k, hk, kp⟩ := LargeTables.Signer.Honest.kit_reaches LargeTables.Signer.verdict key e.fit e.short 0
    ({ nonces := update 0 0 0, masks := update 0 0 0 } : LargeTables.Vault p) pass
  refine reaches_vault ((PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, below hk⟩) (.cons ?_)
  rw [step_act (k := key.pub) rfl]
  simp only [actBy, Book.act]
  rw [if_neg (by simp)]
  refine reaches_vault (below (x := .coin 0) ((PMF.mem_support_map_iff ..).2 ⟨default, PMF.mem_support_uniformOfFintype _, rfl⟩)) (.cons ?_)
  rw [step_act (k := key.pub) rfl]
  simp only [actBy, Book.act]
  rw [if_pos ⟨by simp, by simp, e.cap⟩]
  generalize hV : Vault.mk _ _ = V
  have bit : V.Bit 0 (W.tr (V.value key 0 0 c)) ↔ pass := by rw [tr_value one, bit_iff, ← hV]; simpa using kp
  obtain ⟨y, hy⟩ := (LargeTables.Vault.answer key (.commit 0 C (LargeTables.Split.fixed ⟨0, 0, 0, 0, 0, 0⟩ C 0)) V.base).support_nonempty
  have same : y.2 = V.base := by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  refine reaches_vault (below hy) ?_
  rw [same]
  exact taken ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩ (by rintro _ (rfl | rfl | rfl) <;> simp) (by simp) fun B a => next B V a bit

end LargeRobust.Witness
