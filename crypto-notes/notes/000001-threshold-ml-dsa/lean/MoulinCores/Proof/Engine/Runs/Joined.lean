import MoulinCores.Proof.Engine.Runs.ToRuns
import MoulinCores.Proof.Counts

/-! # The calls of both translators, and the joined bound -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame

namespace Swap
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α : Type} (u v w : ℕ)
/-- The weights `u`, `v` and `w` for calls of `H`, of `Hash` and of the game. -/
def onWire : Bytes ⊕ Wire.Move F.rings → ℕ | .inl _ => u | .inr (.hash _) => v | .inr (.call ..) => w
/-- The price of a move of the adversary of the functionality. -/
def onRun : Bytes ⊕ F.Turn (F.setting C C').Adv → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine z) => (4 * u + F.perMove * w) * (Enters.isEnter z).toNat | _ => 4 * u + F.perMove * w
/-- The price of a move on messages. -/
def onMail : Bytes ⊕ F.Turn (F.Mail C C') → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine (.hash _)) => 0 | _ => 4 * u + F.perMove * w

theorem costs_through {P : F.MailPlayer C C' α} {n} (h : Costs (onMail u v w) P n) : Costs (onRun u v w) (through X P) n := by
  have sim {β : Type} {x : (F.setting C C').Acts β} {k} (hx : x.Calls Enters.isEnter k) : Costs (onRun (F := F) (C := C) (C' := C') u v w)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z)))
      ((4 * u + F.perMove * w) * k) := Costs.via (fun z => Costs.call le_rfl) ((Costs.of_calls hx).times _)
  have o := Enters.only_enter (G := F.setting C C')
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | z | k | _ | _ | _) s
  any_goals exact Costs.map (Costs.call le_rfl)
  · refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact (sim (Enters.started_calls ..)).map
  · exact (sim (Enters.fix_calls o ..)).le (Nat.zero_le _)
  · exact (sim (Enters.join_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
  · exact (sim (Enters.reply_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
  · exact (sim (Enters.verdict_calls o ..)).le (Nat.zero_le _)

section
variable {Q β : Type} {A : Q → Type} {c : Q → ℕ}
theorem costs_each {n k : ℕ} {f : Fin n → Prog Q A β} (h : ∀ i, Costs c (f i) k) : Costs c (each n f) (n * k) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind (fun _ => (ih fun i => h i.succ).bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
theorem costs_forM {ι : Type} {g : ι → Prog Q A Unit} {k} (h : ∀ i, Costs c (g i) k) (l : List ι) : Costs c (l.forM g) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact (h i).bind (fun _ => ih) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem costs_aside {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {x : Prog (Q ⊕ Y) (Two A U) β} {n}
    (h : Costs (Sum.elim c fun _ => 0) x n) : Costs c (aside ν x) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map
end

/-- The weights on the calls of the translator's code. -/
abbrev inRelay : (Bytes ⊕ Wire.Move F.rings) ⊕ (F.setting C C').Hash → ℕ := Sum.elim (onWire u v w) fun _ => 0
theorem costs_ideal (x named) : Costs (inRelay u v w) (ideal' (F := F) (C := C) (C' := C') x named) w := Costs.map (Costs.call le_rfl)
theorem costs_inner (x : Prog (F.setting C C').Hash (Hash.Ans _) α) (n) : Costs (inRelay u v w) (Frame.inner x) n := by
  unfold Frame.inner
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x n)
  exact fun z => Costs.call (le_refl 0)
theorem costs_forEach {β : Type} [Zero β] (o : F.Order) {f : F.Index → F.Relay C C' β} {k} (h : ∀ a, Costs (inRelay u v w) (f a) k) :
    Costs (inRelay u v w) (forEach o f) (F.most * k) := costs_each fun a => Costs.ite (h a) trivial
theorem costs_make (s : F.Copy C C') (o rid) : Costs (inRelay u v w) (s.make o rid) (F.most * w) := by
  unfold Copy.make
  refine Costs.ite ?_ trivial
  split
  · exact (costs_forEach u v w o fun _ => (costs_ideal ..).map).bind (fun _ => Costs.pure _ 0) le_rfl
  · exact (costs_forEach u v w o fun _ => (costs_ideal ..).map).map
  · trivial
theorem costs_start (s : F.Copy C C') (j x) : Costs (inRelay u v w) (s.start X j x) 0 :=
  (costs_inner u v w _ 0).bind (fun _ => (Costs.sample _ 0).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
theorem costs_pass (s : F.Copy C C') (j n out) : Costs (inRelay u v w) (s.pass j n out) (F.most * w + w) := by
  unfold Copy.pass
  split
  · refine Costs.ite ((costs_forEach u v w _ fun _ => (costs_ideal ..).map).bind (fun _ => ?_) le_rfl) (Costs.le (a := w) ?_ (by omega)) <;>
      exact (costs_ideal ..).bind (fun _ => Costs.pure _ 0) le_rfl
  · trivial
theorem costs_enter (s : F.Copy C C') (j m rid B o e y) : Costs (inRelay u v w) (s.enter j m rid B o e y) (F.most * (p.slots + 2) * w) := by
  refine (costs_forEach u v w o (k := (p.slots + 2) * w) fun a => ?_).bind (fun _ => Costs.pure _ 0) (by rw [Nat.mul_assoc]; omega)
  refine (costs_forM (k := w) (fun b => (costs_ideal ..).bind (fun _ => Costs.pure _ 0) le_rfl) _).bind
    (fun _ => (costs_ideal ..).bind (fun _ => (costs_ideal ..).map) le_rfl) ?_
  rw [List.length_finRange, Nat.add_mul]; omega

theorem costs_move : ∀ x s, Costs (inRelay u v w) (Copy.move N X x s) (onRun u v w (.inr x)) := by
  have big : F.most * w + w + w ≤ F.perMove * w := by
    rw [perMove, Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_right_comm F.most 2 w]; omega
  have big' : F.most * (p.slots + 2) * w ≤ F.perMove * w := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  rintro (z | _ | j | ⟨j, o | x⟩ | _ | _ | ⟨x, m⟩ | z) s
  all_goals simp only [Copy.move, onRun]
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · exact Costs.ite trivial ((costs_ideal ..).bind (fun _ => Costs.pure _ 0) (by omega))
  · exact Costs.ite trivial (costs_inner ..).map
  · refine Costs.ite ?_ ((costs_start ..).bind (b := F.most * w) (fun r => ?_) (by omega))
    · split
      · trivial
      · refine (costs_start ..).bind (b := w + (w + F.most * w)) (fun r => ?_) (by omega)
        split
        · trivial
        · exact Costs.ite ((costs_ideal ..).bind (fun _ => (costs_ideal ..).bind (fun _ => (costs_make ..).map) le_rfl) le_rfl)
            ((costs_ideal ..).bind (fun _ => (costs_make ..).map) (by omega))
    · split
      · trivial
      · exact (costs_make ..).map
  · trivial
  · split
    · exact Costs.ite ((costs_pass ..).map.le (by omega)) trivial
    · trivial
  · split
    · exact (costs_ideal ..).map.le (by omega)
    · trivial
  · refine Costs.ite (Costs.bind (a := w) (b := u * 4) (Costs.call le_rfl) (fun r => Costs.bind (b := 0) ?_ (fun _ => trivial) le_rfl) (by omega)) trivial
    refine Costs.via ?_ ((step_hashes C N x s.desk.book).times u)
    rintro (z | z)
    · exact Costs.call (by simp [onWire])
    · trivial
  · cases z
    case enter =>
      simp only [Copy.move]
      split
      · exact (costs_enter ..).le (by simp only [Enters.isEnter, Bool.toNat_true]; omega)
      · exact (costs_inner ..).map
    all_goals exact (costs_inner ..).map
theorem costs_translate {P : F.RunPlayer C C' α} {n} (h : Costs (onRun u v w) P n) : Costs (onWire u v w) (translate N X P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | x) s
  exacts [Costs.map (Costs.call le_rfl), costs_move N X u v w x s]
end Swap

theorem joinedCalls : JoinedCalls := fun p F C C' X N _ P h h' h'' m hP => by
  have k (u v w) : Costs (Swap.onWire u v w) (translate N X (through X P)) (u * h + v * h' + (4 * u + F.perMove * w) * m) :=
    Swap.costs_translate N X u v w (Swap.costs_through X u v w
      (((((Costs.of_calls hP.1).times u).add ((Costs.of_calls hP.2.1).times v)).add ((Costs.of_calls hP.2.2.2).times _)).mono
        (by rintro (z | z | _ | _ | _ | _ | _ | _ | z | _ | _ | _ | _) <;> simp [Swap.onMail]) le_rfl))
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
  all_goals rintro (z | z | _) <;> simp [Swap.onWire]

theorem onEngine (toRuns : ToRuns) (overRuns : OverRuns) (calls : JoinedCalls) (wire : Wire.UnforgeableOnMessages) : UnforgeableOnEngine :=
  fun p F C C' X N P k h h' h'' m n ε α J ok cap lo hi hP hb => by
    have a := toRuns p F C C' X N P k h h' h'' m n J hP hb
    have b := overRuns p F C C' X N (through X P) k J
    have c := wire p F.rings C C'.1 N _ _ _ _ ε α J.profile ok J.setting.within C'.2 cap lo hi (calls p F C C' X N _ P h h' h'' m hP)
    intro m'
    simp only [m'] at *
    linarith

end MoulinCores.Run
