import Graupel.Adaptive.Keygen.Statement.ManyRounds
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
import Graupel.Keygen.Links.Proof.ManyTied
/-! # Many key generations on real messages: a session reads the secret streams of its own name, and the tables of both games -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Guessing
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links (Tools Seat)
open Graupel.Keygen.Links.Many (Only Match nameOf Serves Sits serves_step under_below asks_all ro_eq coupled_map)
open Graupel.Keygen.Links.Counts (step_moves)
open Wire (Secret turned)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {n : Λ.Name}

theorem only_leaves {Q α : Type} {R : Q → Type} {ok : Q → Prop} {P P' : α → Prop} {p : Prog Q R α} (a : Only ok P p) (b : Leaves P' p) :
    Only ok (fun x => P x ∧ P' x) p := by
  induction p with
  | ret _ => exact ⟨a, b⟩
  | draw _ _ ih => exact fun x => ih x (a x) (b x)
  | ask _ _ ih => exact ⟨a.1, fun r => ih r (a.2 r) (b r)⟩

theorem leaves_imp {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (a : Leaves P p) (i : ∀ x, P x → P' x) : Leaves P' p := by
  induction p with
  | ret _ => exact i _ a
  | draw _ _ ih => exact fun x => ih x (a x)
  | ask _ _ ih => exact fun r => ih r (a r)
section
variable {Z : Type} {V : Z → Type} {t t' : Tab V} {y z : Z}
theorem set_self {_ : DecidableEq Z} {v} : update t z v z = v := update_self ..
theorem set_ne {_ : DecidableEq Z} {v} (e : y ≠ z) : update t z v y = t y := update_of_ne e ..
theorem update_both {_ : DecidableEq Z} (e : t y = t' y) (v) : update t z v y = update t' z v y := by
  rcases eq_or_ne y z with rfl | u
  · rw [update_self, update_self]
  · rwa [update_of_ne u, update_of_ne u]
end

/-! ## Names -/
variable (n) in
def Named : Wire.Cell Λ → Prop | .inr (.inr z) => nameOf z = n | _ => True
def Open : Wire.Cell Λ → Prop | .inr (.inr _) => False | _ => True
theorem name_turned (O) (z : Λ.Paired Λ.Name Λ.Hist) : nameOf (.inl (turned O z)) = nameOf (.inl z) := by
  obtain ⟨k, a, b, u⟩ := z
  unfold turned; split_ifs <;> cases u <;> rfl
theorem named_keeper (C) (x) (w : Wire.Store Λ) (e : Serves n x) : Keygen.Links.Many.Asks (Named n) (Wire.Laying.keeper N (call (R := Wire.Cell.Ans Λ)) C x w) := by
  rcases x with (z | z) | x
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  refine Keygen.Links.Many.Asks.map ((under_below (C := ∅) (N := N) (.inr x) w.1 e).via ?_)
  rintro (((z | z) | z) | z | z) u
  iterate 3 exact ⟨trivial, fun _ => trivial⟩
  exacts [⟨(name_turned ..).trans u, fun _ => trivial⟩, ⟨u, fun _ => trivial⟩]
theorem open_ask {α : Type} (p : Keygen.Code α) : Keygen.Links.Many.Asks Open (Wire.onAsk Λ p) := (asks_all p).via fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem named_ask {α : Type} (p : Keygen.Code α) : Keygen.Links.Many.Asks (Named n) (Wire.onAsk Λ p) := (asks_all p).via fun _ _ => ⟨trivial, fun _ => trivial⟩
variable (n) in
def Seated (v : Wire.Stage Λ T N F) : Prop := ∀ i, Sits n (v.2.1 i)
/-- A call in a session reads cells of its name. It keeps the names of the parties' histories, and no party comes back to round 21. -/
theorem named_answer (x : Wire.Call Λ T N F) (v : Wire.Stage Λ T N F) (kind : (∃ y, x = .move y) ∨ ∃ i o, x = .order i o ∧
    ∀ m a b c, o = .begin m a b c → m = n) (e : Seated n v) : Only (Named n) (fun r => Seated n r.2 ∧
      ∀ i, (r.2.2.1 i).round = 21 → (v.2.1 i).round = 21) (Wire.answer Λ T N loads F (.inl x) v) := by
  obtain ⟨b, s, w, g, l⟩ := v
  rcases kind with ⟨y, rfl⟩ | ⟨i, o, rfl, f⟩ <;> rw [Wire.answer]
  · exact Only.ite (fun _ => Only.map (named_ask _) fun _ _ => ⟨e, fun _ => id⟩) fun _ => ⟨e, fun _ => id⟩
  refine Only.ite (fun _ => ⟨e, fun _ => id⟩) fun _ => ?_
  have back : Leaves (fun y : _ × _ × Seat Λ => y.2.2.round = 21 → (s i).round = 21) ((s i).step T N loads o) := by
    rcases step_moves (T := T) (N := N) (loads := loads) (s i) o with q | ⟨low, q⟩
    · rw [q]; exact id
    · exact leaves_imp q fun y u r => by omega
  refine ((only_leaves (serves_step (e i) o f) back).serve (named_keeper _) w).map fun y u => ⟨fun j => ?_, fun j => ?_⟩ <;>
    rcases eq_or_ne j i with rfl | q
  exacts [by simpa using u.1, by simpa [q] using e j, by simpa using u.2, by simp [q]]

/-! ## Tables -/
variable (Λ) in
abbrev Big := Tab (Wire.Cell.Ans Λ)
variable (Λ) in
abbrev Small := Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))
/-- The table t is s where s holds a value, and else t'. The cells of s have names in D other than o, and the secret cells of t' show or
have the name o. -/
structure Tabs (C : Finset Party) (o : Option Λ.Name) (D : List Λ.Name) (t : Big Λ) (s : Small Λ) (t' : Big Λ) : Prop where
  pub : ∀ z, Open z → t z = t' z
  own : ∀ z y, s z = some y → t (.inr (.inr z)) = some y ∧ nameOf z ∈ D ∧ o ≠ some (nameOf z)
  game : ∀ z, s z = none → t (.inr (.inr z)) = t' (.inr (.inr z))
  seen : ∀ z, t' (.inr (.inr z)) ≠ none → Wire.Shown C z ∨ o = some (nameOf z)
variable {C : Finset Party} {o : Option Λ.Name} {D : List Λ.Name} {t t' : Big Λ} {s : Small Λ}
/-- A cell that both games read in the table of the game. -/
theorem Tabs.both (e : Tabs C o D t s t') (z : Wire.Cell Λ) (u : Open z ∨ ∃ y, z = .inr (.inr y) ∧ s y = none ∧ (Wire.Shown C y ∨ o = some (nameOf y))) :
    Match (fun _ => True) (Tabs C o D · s ·) (ro (Wire.Cell.law Λ) z t) (ro (Wire.Cell.law Λ) z t') := by
  have same : t z = t' z := u.elim (e.pub z) fun ⟨y, a, b, _⟩ => a ▸ e.game y b
  rw [ro_eq, ro_eq, same]
  refine coupled_map (Coupled.refl _) ?_
  rintro v _ rfl
  dsimp only
  refine ⟨rfl, trivial, fun y m => update_both (e.pub y m) _, fun y x m => ⟨?_, (e.own y x m).2⟩,
    fun y m => update_both (V := Wire.Cell.Ans Λ) (z := z) (e.game y m) (some v), fun y m => ?_⟩
  · refine (set_ne fun q => ?_).trans (e.own y x m).1
    rcases u with u | ⟨y', a, b, -⟩
    · exact (q ▸ u : Open (.inr (.inr y)))
    · cases q.trans a; cases b.symm.trans m
  · by_cases q : .inr (.inr y) = z
    · rcases u with u | ⟨y', a, -, b⟩
      · exact (q ▸ u : Open (.inr (.inr y))).elim
      · cases q.trans a; exact b
    · exact e.seen y ((set_ne q).symm.trans_ne m)
theorem Tabs.target (m : o = some n) (z t t') (u : Named n z) (e : Tabs C o D t s t') :
    Match (fun _ => True) (Tabs C o D · s ·) (ro (Wire.Cell.law Λ) z t) (ro (Wire.Cell.law Λ) z t') := by
  rcases z with z | z | z
  exacts [e.both _ (.inl trivial), e.both _ (.inl trivial), e.both _ (.inr ⟨z, rfl, Option.eq_none_iff_forall_ne_some.2 fun y q =>
    (e.own z y q).2.2 (m.trans (congrArg some (Eq.symm u))), .inr (m.trans (congrArg some (Eq.symm u)))⟩)]
/-- A new cell of another session that does not show goes to the table of the layer. -/
theorem Tabs.fresh {i₁ : DecidableEq (Wire.Cell Λ)} {i₂ : DecidableEq (Secret Λ)} (e : Tabs C o D t s t') {z} (new : s z = none) (hid : ¬ Wire.Shown C z) (m : nameOf z ∈ D) (ne : o ≠ some (nameOf z)) :
    t (.inr (.inr z)) = none ∧ ∀ v, Tabs C o D (update t (.inr (.inr z)) (some v)) (update s z (some v)) t' := by
  refine ⟨(e.game z new).trans (by_contra fun q => (e.seen z q).elim hid ne), fun v => ⟨fun y u => (set_ne fun q => ?_).trans (e.pub y u),
    fun y x u => ?_, fun y u => ?_, e.seen⟩⟩
  · exact (q ▸ u : Open (.inr (.inr z)))
  · rcases eq_or_ne y z with rfl | q
    · exact ⟨set_self.trans ((set_self (t := s)).symm.trans u), m, ne⟩
    · have := e.own y x ((set_ne q).symm.trans u)
      exact ⟨(set_ne fun a => q (Sum.inr.inj (Sum.inr.inj a))).trans this.1, this.2⟩
  · have q : y ≠ z := by rintro rfl; cases (set_self (t := s)).symm.trans u
    exact (set_ne fun a => q (Sum.inr.inj (Sum.inr.inj a))).trans (e.game y ((set_ne q).symm.trans u))
theorem shown_mono {C' : Finset Party} (sub : C ⊆ C') {z : Secret Λ} (e : Wire.Shown C z) : Wire.Shown C' z := by
  rcases z with ⟨⟨_, a, b⟩, _⟩ | (_ | _ | _ | _)
  exacts [e.imp_right (Or.imp (sub ·) (sub ·)), sub e, sub e, sub e, sub e]
theorem Tabs.more (e : Tabs C o D t s t') {C' : Finset Party} (sub : C ⊆ C') : Tabs C' o D t s t' :=
  { e with seen := fun z m => (e.seen z m).imp_left (shown_mono sub) }
end Graupel.Adaptive.Keygen.ManyRounds.Guessing
