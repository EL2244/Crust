import Pins.Paths
import Pins.Problems
import Quant.PinDef
import Quant.CallsWise
import Quant.SimDef
import Quant.PolyDef
import Quant.Tools
/-! What the counts of table uses, agreeing laws and lists of points mean. -/
namespace MlDsa.Pins.Calls
open Skel Skel.Q Skel.Dist Quant

/-- Two bits as registers. -/
def two : Reg Unit Unit where
  B := Bool × Bool
  uB := [(false, false), (false, true), (true, false), (true, true)]
  nodup := by decide
  all := fun (a, b) => by cases a <;> cases b <;> decide
  b0 := (false, false)
  y0 := ()
  pt _ := ()
  act _ b := b
  act_act _ _ := rfl
  pt_act _ _ := rfl

section calls
variable {X Y Q A α J V : Type} [DecidableEq J] {R : Reg X Y} {k : Nat}
theorem set_same {T T' : J → V} {j : J} (e : T' j = T j) : setAt T' j (T j) = T' := funext fun d => by
  unfold setAt; split
  · next y => rw [y, e]
  · rfl
theorem path {F : (J → V) → QP R Q A α} (c : Calls k F) (T l) (p : Path false (F T) l) :
    ∃ js : List J, js.length ≤ k ∧ ∀ T', (∀ j ∈ js, T' j = T j) → Path false (F T') l := by
  have none : ∀ {k} {F : (J → V) → QP R Q A α}, ∃ js : List J, js.length ≤ k ∧ ∀ T', (∀ j ∈ js, T' j = T j) → Path false (F T') [] :=
    ⟨[], Nat.zero_le _, fun _ _ => .stop _⟩
  induction c generalizing l with
  | ret x => exact ⟨[], Nat.zero_le _, fun _ _ => p⟩
  | ask q _ ih =>
    cases p with
    | stop => exact none
    | ask _ _ a l p => exact (ih a l p).imp fun _ h => ⟨h.1, fun T' e => .ask _ _ a l (h.2 T' e)⟩
  | coin d _ ih =>
    cases p with
    | stop => exact none
    | coin _ _ b _ s p => exact (ih b (s.resolve_left nofun) l p).imp fun _ h => ⟨h.1, fun T' e => .coin _ _ b l s (h.2 T' e)⟩
  | meas I _ ih =>
    cases p with
    | stop => exact none
    | meas _ _ o _ p => exact (ih o l p).imp fun _ h => ⟨h.1, fun T' e => .meas _ _ o l (h.2 T' e)⟩
  | qry u _ ih =>
    cases p with
    | stop => exact none
    | qry _ _ l p => exact (ih l p).imp fun _ h => ⟨h.1, fun T' e => .qry _ _ l (h.2 T' e)⟩
  | read j _ ih =>
    obtain ⟨js, a, z⟩ := ih (T j) l (by dsimp only; rw [set_same rfl]; exact p)
    refine ⟨j :: js, Nat.succ_le_succ a, fun T' y => ?_⟩
    have := z T' fun d hd => y d (List.mem_cons_of_mem _ hd)
    dsimp only at this
    rwa [set_same (y j List.mem_cons_self)] at this
  | call a σ _ _ ih =>
    cases p with
    | stop => exact none
    | meas _ _ o _ p => exact (ih l p).imp fun _ h => ⟨Nat.le_succ_of_le h.1, fun T' e => .meas _ _ o l (h.2 T' e)⟩
  | more _ le ih => exact (ih l p).imp fun _ h => ⟨Nat.le_trans h.1 le, h.2⟩
theorem result {F : (J → V) → QP R Q A α} (c : Calls k F) (T x) (p : F T = .ret x) :
    ∃ js : List J, js.length ≤ k ∧ ∀ T', (∀ j ∈ js, T' j = T j) → F T' = .ret x := by
  induction c with
  | ret x => exact ⟨[], Nat.zero_le _, fun _ _ => p⟩
  | ask | coin | meas | qry | call => cases p
  | read j _ ih =>
    obtain ⟨js, a, z⟩ := ih (T j) (by dsimp only; rw [set_same rfl]; exact p)
    refine ⟨j :: js, Nat.succ_le_succ a, fun T' y => ?_⟩
    have := z T' fun d hd => y d (List.mem_cons_of_mem _ hd)
    dsimp only at this
    rwa [set_same (y j List.mem_cons_self)] at this
  | more _ le ih => exact (ih p).imp fun _ h => ⟨Nat.le_trans h.1 le, h.2⟩
theorem local' (v : V) (js : List J) {F : (J → V) → QP R Q A α} (h : ∀ T T', (∀ j ∈ js, T j = T' j) → F T = F T') :
    Calls js.length F := by
  induction js generalizing F with
  | nil => exact (funext fun T => h T (fun _ => v) nofun : F = fun _ => F fun _ => v) ▸ Calls.const _
  | cons j js ih =>
    refine .read j fun s => ih fun T T' e => h _ _ fun d hd => ?_
    unfold setAt
    split
    · rfl
    · next n => exact e d ((List.mem_cons.1 hd).resolve_left n)
theorem exact (js : List J) (v v' : V) (d : v ≠ v') (n : js.Nodup) :
    Calls k (fun T => (.ret (js.map T) : QP R Q A (List V))) ↔ js.length ≤ k := by
  refine ⟨fun c => ?_, .more (local' v js fun _ _ e => congrArg QP.ret (List.map_congr_left e))⟩
  obtain ⟨l, a, z⟩ := result c (fun _ => v) _ rfl
  refine Nat.le_trans (n.length_le_of_subset fun j hj => Classical.byContradiction fun m => ?_) a
  have := List.map_inj_left.1 (QP.ret.inj (z (setAt (fun _ => v) j v') fun d hd => setAt_ne _ _ fun e => m (e ▸ hd))) j hj
  rw [setAt_self] at this
  exact d this.symm
theorem permutes (π : R.B → R.B) (h : ∀ b, π (π b) = b) : (perm π).l = [()] ∧ ∀ v, R.app ((perm π).M ()) v = fun b => v (π b) :=
  ⟨Target.Id.insOf_l _ _ fun w => by
    rw [lsum_cons, lsum_nil, Rat.add_zero, Target.Id.app_perm]
    exact le_of_eq' (lsum_invol R.nodup R.all π h fun b => w b * w b),
  fun v => (congrArg (fun M => R.app (M ()) v) (Target.Id.insOf_M ..)).trans (Target.Id.app_perm π v)⟩
end calls

/-! The algorithm of Deutsch on a table of two bits. -/
def sign (b : Bool) : Rat := if b then -1 / 2 else 1 / 2
theorem sq (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind
def spread : Ins two Unit := ⟨[()], fun _ (b c : Bool × Bool) => if c = (false, false) then sign b.2 else 0, fun v => by
  have := sq (v (false, true)); have := sq (v (true, false)); have := sq (v (true, true))
  simp [Reg.nrm, Reg.app, two, sign]; grind⟩
def gather : Ins two Bool := ⟨[false, true], fun o (b c : Bool × Bool) => if b = (false, false) then sign ((o && c.1) ^^ c.2) else 0, fun v => by
  have := sq (v (false, false) + v (false, true)); have := sq (v (true, false) + v (true, true))
  simp [Reg.nrm, Reg.app, two, sign]; grind⟩
noncomputable def deutsch (T : Bool → Bool) : QP two Unit Unit Bool :=
  .meas spread fun _ => .meas (perm fun b : Bool × Bool => (b.1, b.2 ^^ T b.1)) fun _ => .meas gather .ret
theorem parity : Calls 1 deutsch ∧ ∀ T, val [()] [] (deutsch T) = ind (T false ^^ T true) := by
  refine ⟨.meas _ fun _ => .call (R := two) (·.1) (fun v b => (b.1, b.2 ^^ v)) (fun v b => ⟨rfl, Prod.ext rfl (by simp)⟩) (Calls.const _), fun T => ?_⟩
  have full : Full [()] := ⟨by decide, fun _ => List.mem_cons_self⟩
  rw [val_eq' full () (zs := [()]) (by decide) (fun _ _ => by simp) (deutsch T) (fun _ _ _ _ _ _ => trivial)]
  refine (E_congr _ fun h => ?_).trans ((E_const _ _).trans (by rw [tabs_mass full, Rat.one_mul]))
  show lsum [()] (fun _ => ev _ ind (.meas (perm (R := two) fun b : Bool × Bool => (b.1, b.2 ^^ T b.1)) fun _ => .meas gather .ret) _) = _
  rw [lsum_cons, lsum_nil, Rat.add_zero]
  refine (Target.Id.ev_perm (G := two) (π := fun b : Bool × Bool => (b.1, b.2 ^^ T b.1)) (fun b => Prod.ext rfl (by simp)) ..).trans ?_
  simp only [ev, Reg.nrm, Reg.app, Reg.v0, two, spread, gather, lsum_cons, lsum_nil]
  cases a : T false <;> cases b : T true <;> simp [a, b, sign] <;> grind

section wise
open Classical
theorem all_iff {X Y : Type} (h : X → Y) (l : List (X × Y)) :
    (l.all fun e => h e.1 = e.2) = decide ((l.map (·.1)).map h = l.map (·.2)) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.map_map, List.map_inj_left]
  simp
theorem wise_iff {X Y : Type} (k) (D D' : Dist (X → Y)) : Wise k D D' ↔
    ∀ xs : List X, xs.length ≤ k → ∀ ys, D.Pr (xs.map · = ys) = D'.Pr (xs.map · = ys) := by
  refine ⟨fun w xs l ys => ?_, fun w l n => ?_⟩
  · by_cases e : xs.length = ys.length
    · have := w (xs.zip ys) (by simp; omega)
      simp only [all_iff] at this
      rwa [List.map_fst_zip (Nat.le_of_eq e), List.map_snd_zip (Nat.le_of_eq e.symm)] at this
    · have z : ∀ E : Dist (X → Y), E.Pr (xs.map · = ys) = 0 := fun E =>
        (E_congr _ fun h => by dsimp only; rw [decide_eq_false fun y => e (by rw [← y, List.length_map])]; rfl).trans (E_zero E)
      rw [z, z]
  · simp only [all_iff]
    exact w _ (by rwa [List.length_map]) _
theorem one_point : Wise 1 (unif [fun _ => false, fun _ => true, id, not]) (unif [fun _ => false, fun _ => true]) := fun l n => by
  match l, n with
  | [], _ => simp [Pr, E_unif]; decide +kernel
  | [(x, y)], _ => cases x <;> cases y <;> simp [Pr, E_unif] <;> decide +kernel
theorem two_points : ¬ Wise 2 (unif [fun _ => false, fun _ => true, id, not]) (unif [fun _ => false, fun _ => true]) := fun w => by
  have := w [(false, false), (true, true)] (by decide)
  simp [Pr, E_unif] at this
  exact absurd this (by decide +kernel)
end wise

section points
variable {X Y Q A α : Type} {R : Reg X Y}
theorem asks_iff [Nonempty A] (T : QP R Q A α) (p) : QAsks p T ↔ ∀ l, Path false T l → ∀ q, .inl q ∈ l → p q := by
  refine ⟨fun h l w => ?_, fun h => ?_⟩
  · induction w with
    | stop T => exact fun _ m => nomatch m
    | ask q k a l _ ih => exact fun w m => (List.mem_cons.1 m).elim (fun e => Sum.inl.inj e ▸ h.1) (ih (h.2 a) w)
    | coin d k b l s _ ih => exact ih (h b (s.resolve_left nofun))
    | meas I k o l _ ih => exact ih (h o)
    | qry u k l _ ih => exact fun w m => ih h w ((List.mem_cons.1 m).resolve_left nofun)
  · induction T with
    | ret x => trivial
    | ask q k ih => exact ⟨h _ (.ask q k Classical.ofNonempty [] (.stop _)) q List.mem_cons_self,
        fun a => ih a fun l w x m => h _ (.ask q k a l w) x (List.mem_cons_of_mem _ m)⟩
    | coin d k ih => exact fun b s => ih b fun l w => h l (.coin d k b l (.inr s) w)
    | meas I k ih => exact fun o => ih o fun l w => h l (.meas I k o l w)
    | qry u k ih => exact ih fun l w x m => h _ (.qry u k l w) x (List.mem_cons_of_mem _ m)
theorem cov_of [Nonempty Y] {T : QP R X Y α} {zs} (h : ∀ l, Path false T l → ∀ x, .inl x ∈ l → x ∈ zs) : Cov zs T := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨h _ (.ask q k Classical.ofNonempty [] (.stop _)) q List.mem_cons_self,
      fun a => ih a fun l w x m => h _ (.ask q k a l w) x (List.mem_cons_of_mem _ m)⟩
  | coin d k ih => exact fun b s => ih b fun l w => h l (.coin d k b l (.inr s) w)
  | meas I k ih => exact fun o _ => ih o fun l w => h l (.meas I k o l w)
  | qry u k ih => exact ih fun l w x m => h _ (.qry u k l w) x (List.mem_cons_of_mem _ m)
theorem asked_in {P : Prog X Y α} {zs} (c : Br.PCov zs P) (l) (a : Asks P l) : ∀ x ∈ l, x ∈ zs := by
  induction a with
  | stop => nofun
  | ask _ ih => exact fun x m => (List.mem_cons.1 m).elim (· ▸ c.1) (ih (c.2 _) x)
  | coin s _ ih => exact ih (c _ s)
theorem born_in [DecidableEq X] {T : QP R X Y α} {zs} (c : Cov zs T) (h v) : ∀ l, Asks (T.born h v) l → ∀ x ∈ l, x ∈ zs :=
  asked_in (Br.pcov_born h T c v)
theorem den_in [DecidableEq X] {T : QP R X Y α} {zs} (p : ∀ x ∈ R.pts, x ∈ zs) (c : Cov zs T) : ∀ l, Asks (T.den id) l → ∀ x ∈ l, x ∈ zs :=
  asked_in ((Br.pcov_read R.y0 R.pts p).bind fun h => Br.pcov_born h T c _)
end points

section reach
open Problems Signer Classical
theorem supp_of {α : Type} {u : List α} {x : α} (h : x ∈ u) : (unif u).Supp x :=
  ⟨_, List.mem_map.2 ⟨x, h, rfl⟩, Rat.inv_pos.2 (Rat.natCast_pos.2 (List.length_pos_of_mem h))⟩
theorem some_supp {α : Type} {d : Dist α} (m : d.mass = 1) : ∃ x, d.Supp x := byContradiction fun n => by
  have := E_le_const d (f := fun _ => 1) Rat.le_refl fun x s => (n ⟨x, s⟩).elim
  rw [show d.E (fun _ => 1) = 1 from m] at this
  exact absurd this (by decide +kernel)
theorem instances : (∃ M, matLaw.Supp M) ∧ (∃ t, flatT.Supp t) ∧ ∃ s, keyLaw.Supp s :=
  ⟨some_supp mass_mat, some_supp mass_flat, some_supp mass_key⟩
variable {B : Signer.QRed} {zs : List B.X}
theorem reach_of (p : ∀ b, B.R.pt b ∈ zs) (h : ∀ M, matLaw.Supp M →
    (∀ l, Path false (B.short M) l → ∀ x, .inl x ∈ l → x ∈ zs) ∧ ∀ t, flatT.Supp t ∨ (∃ s, keyLaw.Supp s ∧ t = tOf M s) →
      (∀ l, Path false (B.dist M t) l → ∀ x, .inl x ∈ l → x ∈ zs) ∧
        (flatT.Supp t → ∀ sb, ∀ l, Path false (B.solve sb M t) l → ∀ x, .inl x ∈ l → x ∈ zs)) : Reach B zs :=
  haveI : Nonempty Y := ⟨fun _ => 0⟩
  ⟨fun _ m => have ⟨b, _, e⟩ := List.mem_map.1 m; e ▸ p b, fun M m => ⟨cov_of (h M m).1,
    fun s z => cov_of ((h M m).2 _ (.inr ⟨s, z, rfl⟩)).1,
    fun t z => have g := (h M m).2 t (.inl z); ⟨cov_of g.1, fun sb _ => cov_of (g.2 z sb)⟩⟩⟩
theorem reach_in (r : Reach B zs) : (∀ b, B.R.pt b ∈ zs) ∧ ∀ M, matLaw.Supp M →
    (∀ l, Asks ((B.short M).den id) l → ∀ x ∈ l, x ∈ zs) ∧ ∀ t, flatT.Supp t ∨ (∃ s, keyLaw.Supp s ∧ t = tOf M s) →
      (∀ l, Asks ((B.dist M t).den id) l → ∀ x ∈ l, x ∈ zs) ∧
        (flatT.Supp t → ∀ sb, ∀ l, Asks ((B.solve sb M t).den id) l → ∀ x ∈ l, x ∈ zs) :=
  ⟨fun b => r.1 _ (List.mem_map.2 ⟨b, B.R.all b, rfl⟩), fun M m => have ⟨a, b, c⟩ := r.2 M m
    ⟨den_in r.1 a, fun t z => ⟨den_in r.1 (z.elim (fun z => (c t z).1) fun ⟨s, z, e⟩ => e ▸ b s z),
      fun z sb => den_in r.1 ((c t z).2 sb (supp_of (FinSum.mem_univ sb)))⟩⟩⟩
end reach
end MlDsa.Pins.Calls
