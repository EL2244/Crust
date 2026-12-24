import Signer.StandardDef
import Signer.Hard
import Target.IdealA
import Quant.Real.Cplx
/-! The solvers in standard form have the same advantages. -/
namespace MlDsa.Signer.Split
open Skel Skel.Q Skel.Dist Classical Quant
open Problems (Y Mat Sb Sol advMLWE succSTM)
open FinSum (univ)
open Modular (Fq)
attribute [local irreducible] FinSum.funsOn
set_option exponentiation.threshold 600
variable {G : Reg XQ Y} (S : Split G) {Q A α β : Type}

theorem lsum_bij {ι κ : Type} {u : List ι} {w : List κ} (hu : u.Nodup) (au : ∀ a, a ∈ u) (hw : w.Nodup) (aw : ∀ a, a ∈ w)
    (f : ι → κ) (g : κ → ι) (fg : ∀ b, f (g b) = b) (gf : ∀ a, g (f a) = a) (F : κ → Rat) : lsum u (fun a => F (f a)) = lsum w F := by
  have e1 : lsum u (fun b => F (f b)) = lsum u fun b => lsum w fun c => if f b = c then F c else 0 :=
    lsum_congr fun b _ => (lsum_ite_eq hw (aw _) F).symm
  rw [e1, lsum_comm]
  refine lsum_congr fun c _ => Eq.trans (lsum_congr fun b _ => ?_) (lsum_ite_eq hu (au (g c)) fun _ => F c)
  by_cases e : f b = c
  · rw [if_pos e, if_pos (by rw [← e, gf])]
  · rw [if_neg e, if_neg fun e' => e (by rw [← e', fg])]
def into (b : G.B) (z : Y) : S.C × Y × Y := ((S.part b).1, (S.part b).2, z)
theorem into_join (c y z) : S.into (S.join c y) z = (c, y, z) := by unfold into; rw [S.part_join]
theorem sum_wide (F : S.C × Y × Y → Rat) : lsum S.wide.uB F = lsum (univ Y) fun z => lsum G.uB fun b => F (S.into b z) := by
  have a := lsum_bij (u := FinSum.pairs (univ Y) G.uB) (w := univ (S.C × Y × Y)) (FinSum.nodup_pairs FinSum.nodup_univ G.nodup)
    (fun x => FinSum.mem_pairs.2 ⟨FinSum.mem_univ _, G.all _⟩) FinSum.nodup_univ FinSum.mem_univ
    (fun x => S.into x.2 x.1) (fun b => (b.2.2, S.join b.1 b.2.1)) (fun b => S.into_join ..)
    (fun x => Prod.ext rfl (S.join_part x.2)) F
  exact a.symm.trans (Target.Id.lsum_pairs _)
def amp : Rat := 1 / 2 ^ 256
theorem cardY : FinSum.card Y = 2 ^ 512 := by rw [FinSum.card_fun, FinSum.card_fin, FinSum.card_fin]
theorem sum_amp (x : Rat) : lsum (univ Y) (fun _ => amp * amp * x) = x := by
  have e : ∀ n : Nat, n = 2 ^ 512 → (n : Rat) * (amp * amp) = 1 := fun n h => by rw [h]; decide +kernel
  rw [lsum_const, ← Rat.mul_assoc, e (univ Y).length cardY, Rat.one_mul]
/-- The state v beside the uniform state. -/
def ext (v : G.V) : S.wide.V := fun b => amp * v (S.join b.1 b.2.1)
theorem nrm_wide (w : S.wide.V) : S.wide.nrm w = lsum (univ Y) fun z => G.nrm fun b => w (S.into b z) := S.sum_wide fun b => w b * w b
theorem nrm_ext (v : G.V) : S.wide.nrm (S.ext v) = G.nrm v := by
  rw [nrm_wide, ← sum_amp (G.nrm v)]
  refine lsum_congr fun z _ => Eq.trans (congrArg G.nrm (funext fun b => ?_)) (Reg.nrm_smul amp v)
  exact congrArg (fun b => amp * v b) (S.join_part b)

noncomputable def up (M : G.B → G.B → Rat) (b b' : S.C × Y × Y) : Rat :=
  if b'.2.2 = b.2.2 then M (S.join b.1 b.2.1) (S.join b'.1 b'.2.1) else 0
theorem row (M : G.B → G.B → Rat) (w : S.wide.V) (b : S.C × Y × Y) :
    S.wide.app (S.up M) w b = G.app M (fun c => w (S.into c b.2.2)) (S.join b.1 b.2.1) := by
  refine (S.sum_wide fun c => S.up M b c * w c).trans (Eq.trans (lsum_congr fun z _ => ?_)
    (lsum_ite_eq FinSum.nodup_univ (FinSum.mem_univ b.2.2) fun z => G.app M (fun c => w (S.into c z)) (S.join b.1 b.2.1)))
  by_cases e : b.2.2 = z
  · rw [if_pos e]
    refine lsum_congr fun c _ => congrArg (· * w (S.into c z)) ?_
    exact (if_pos e.symm).trans (congrArg _ (S.join_part c))
  · rw [if_neg e]
    exact (lsum_congr fun c _ => (congrArg (· * w (S.into c z)) (if_neg fun x => e x.symm)).trans (Rat.zero_mul _)).trans (lsum_zero _)
theorem up_ok (I : Ins (reg G) β) (w : S.wide.V) : lsum I.l (fun o => S.wide.nrm (S.wide.app (S.up (I.M o)) w)) ≤ S.wide.nrm w := by
  refine Rat.le_trans (le_of_eq' ((lsum_congr fun o _ => S.nrm_wide _).trans (lsum_comm _ _ _))) (Rat.le_trans ?_ (le_of_eq' (S.nrm_wide w).symm))
  refine lsum_le fun z _ => Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (I.le fun c => w (S.into c z))
  exact congrArg G.nrm (funext fun c => (S.row (I.M o) w _).trans (congrArg (G.app (I.M o) fun c => w (S.into c z)) (S.join_part c)))
theorem up_ext (M : G.B → G.B → Rat) (v : G.V) : S.wide.app (S.up M) (S.ext v) = S.ext (G.app M v) := funext fun b => by
  refine (S.row M _ b).trans (Eq.trans (lsum_congr fun c _ => ?_) (lsum_mul_left G.uB amp fun c => M (S.join b.1 b.2.1) c * v c))
  show _ * (amp * v (S.join (S.part c).1 (S.part c).2)) = _
  rw [S.join_part]; grind

theorem swap_swap (u : Table XQ Y) (b) : S.swap u (S.swap u b) = b := by
  unfold swap
  by_cases h : (held (S.p b.1) || (look u (S.p b.1)).isSome) = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
theorem write_write (u : Table XQ Y) (b) : S.write u (S.write u b) = b := by
  unfold write
  by_cases h : held (S.p b.1) = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h]
    cases e : look u (S.p b.1) with
    | none => simp only [Option.elim, if_neg h, e]
    | some a => simp only [Option.elim, if_neg h, e, xor_xor]
theorem call (u : Table XQ Y) (h : XQ → Y) (v : G.V) (b : S.C × Y × Y) :
    S.wide.orc h (fun b => S.ext v (S.swap u b)) (S.swap u (S.write u b)) = S.ext ((reg G).orc (over u h) v) b := by
  obtain ⟨c, y, z⟩ := b
  have o : ∀ (w : S.wide.V) c y z, S.wide.orc h w (c, y, z) = w (c, xorY y (h (S.p c)), z) := fun _ _ _ _ => rfl
  have r : (reg G).orc (over u h) v (S.join c y) =
      v (if held (G.pt (S.join c y)) then S.join c y else G.act (over u h (G.pt (S.join c y))) (S.join c y)) := rfl
  show _ = amp * (reg G).orc (over u h) v (S.join c y)
  rw [r, S.pt_join, S.act_join]
  unfold over
  by_cases k : held (S.p c) = true
  · simp only [write, swap, k, if_true, Bool.true_or, o, ext]
  · cases e : look u (S.p c) with
    | none => simp [write, swap, k, e, o, ext]
    | some a => simp [write, swap, k, e, o, ext]

theorem ev_insOf {R : Reg XQ Y} (l : List β) (M : β → R.B → R.B → Rat) (ok : ∀ v, lsum l (fun o => R.nrm (R.app (M o) v)) ≤ R.nrm v)
    (h : XQ → Y) (g : α → Rat) (k : β → QP R XQ Y α) (v : R.V) :
    ev h g (.meas (insOf l M) k) v = lsum l fun o => ev h g (k o) (R.app (M o) v) := by
  rw [ev, Target.Id.insOf_l _ _ ok, Up.insOf_M]
theorem ev_steps (h : XQ → Y) (g : α → Rat) (T : QP (reg G) XQ Y α) (v : G.V) :
    ev h g (S.steps T) (S.ext v) = ev (R := reg G) h g T v := by
  induction T generalizing v with
  | ret x => exact congrArg (· * g x) (S.nrm_ext v)
  | ask q k ih => exact ih _ v
  | coin d k ih => exact E_congr _ fun b => ih b v
  | meas I k ih =>
    exact (ev_insOf (R := S.wide) I.l (fun o => S.up (I.M o)) (S.up_ok I) h g _ _).trans
      (lsum_congr fun o _ => (congrArg (ev h g (S.steps (k o))) (S.up_ext (I.M o) v)).trans (ih o _))
  | qry u k ih =>
    refine (Target.Id.ev_perm (G := S.wide) (S.swap_swap u) h g _ _).trans ?_
    refine (Target.Id.ev_perm (G := S.wide) (S.swap_swap u) h g _ _).trans ?_
    refine (Target.Id.ev_perm (G := S.wide) (S.write_write u) h g _ _).trans ?_
    exact (congrArg (ev h g (S.steps k)) (funext (S.call u h v))).trans (ih _)
noncomputable def start (b b' : S.C × Y × Y) : Rat := if b' = S.wide.b0 ∧ S.join b.1 b.2.1 = G.b0 then 1 / 2 ^ 256 else 0
theorem app_start (w : S.wide.V) : S.wide.app S.start w = fun b => w S.wide.b0 * S.ext G.v0 b := funext fun b => by
  refine Eq.trans (lsum_congr fun c _ => ?_) (lsum_ite_eq S.wide.nodup (S.wide.all S.wide.b0) fun c => w c * S.ext G.v0 b)
  unfold start ext Reg.v0 amp
  by_cases e : S.wide.b0 = c
  · subst e
    by_cases f : S.join b.1 b.2.1 = G.b0
    · rw [if_pos ⟨rfl, f⟩, if_pos rfl, if_pos f]; grind
    · rw [if_neg fun x => f x.2, if_pos rfl, if_neg f]; grind
  · rw [if_neg fun x => e x.1.symm, if_neg e, Rat.zero_mul]
theorem ev_standard (h : XQ → Y) (g : α → Rat) (T : QP (reg G) XQ Y α) :
    ev h g (S.standard T) S.wide.v0 = ev h g T (reg G).v0 := by
  refine (ev_insOf (R := S.wide) [()] (fun _ => S.start) (fun w => ?_) h g _ _).trans ?_
  · rw [lsum_cons, lsum_nil, Rat.add_zero, app_start, Reg.nrm_smul, nrm_ext, Reg.nrm_v0, Rat.mul_one]
    exact le_lsum_of_mem (f := fun b => w b * w b) (fun _ _ => sq_nn _) (S.wide.all _)
  · have e : S.wide.v0 S.wide.b0 = 1 := if_pos rfl
    rw [lsum_cons, lsum_nil, Rat.add_zero, app_start]
    simp only [e, Rat.one_mul]
    exact S.ev_steps h g T G.v0
theorem val_standard (T : QP (reg G) XQ Y α) (f : α → Prog XQ Y Bool) :
    val (univ Y) [] ((S.standard T).bind fun x => .ofProg (f x)) = val (univ Y) [] (T.bind fun x => .ofProg (f x)) := by
  have e : ∀ h, ev h ind ((S.standard T).bind fun x => .ofProg (f x)) S.wide.v0 = ev h ind (T.bind fun x => .ofProg (f x)) (reg G).v0 :=
    fun h => by rw [ev_bind_ofProg, ev_bind_ofProg, ev_standard]
  have a := val_le (a := 1) (κ := 0) Hard.full (by decide) fun h => le_of_eq' ((e h).trans (by rw [Rat.one_mul, Rat.add_zero]))
  have b := val_le (a := 1) (κ := 0) Hard.full (by decide) fun h => le_of_eq' ((e h).symm.trans (by rw [Rat.one_mul, Rat.add_zero]))
  rw [Rat.one_mul, Rat.add_zero] at a b
  exact Rat.le_antisymm a b
theorem plain_steps (T : QP (reg G) Q A α) : Plain (S.steps T) := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact ih
  | meas I k ih => exact ih
  | qry u k ih => exact fun _ => ⟨rfl, fun _ _ => ih⟩
theorem budget_steps {c : Q → Nat} {cq n : Nat} {T : QP (reg G) Q A α} (h : T.Budget c cq n) : (S.steps T).Budget c cq n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact fun _ => ⟨h.1, fun _ _ => ih h.2⟩
theorem bind_ret {R : Reg XQ Y} (T : QP R Q A α) : (T.bind fun x => .ofProg (.ret x)) = T := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
  | meas I k ih => exact congrArg (QP.meas I) (funext ih)
  | qry u k ih => exact congrArg (QP.qry u) ih

theorem standard_of (dist : Mat → List Fq → QP (reg G) XQ Y Bool) (solve : Sb → Mat → List Fq → QP (reg G) XQ Y Sol)
    (short : Mat → QP (reg G) XQ Y (Nat → Int)) :
    Standard { X := XQ, inH := inH, R := reg G, dist, solve, short } (S.solvers dist solve short) := by
  let B : QRed := { X := XQ, inH := inH, R := reg G, dist, solve, short }
  let B' := S.solvers dist solve short
  refine ⟨fun M => ⟨fun _ => S.plain_steps _, fun t => ⟨fun _ => S.plain_steps _, fun sb _ => S.plain_steps _⟩⟩, ⟨?_, ?_, ?_⟩,
    fun c M => ⟨fun h _ => S.budget_steps h, fun t => ⟨fun h _ => S.budget_steps h, fun sb h _ => S.budget_steps h⟩⟩⟩
  · have e : ∀ M t, (B'.den.dist M t).Pr id = (B.den.dist M t).Pr id := fun M t => by
      refine (@Hard.den_dist B'.toQRed (inferInstance : DecidableEq XQ) M t).trans
        (Eq.trans ?_ (@Hard.den_dist B.toQRed (inferInstance : DecidableEq XQ) M t).symm)
      have := S.val_standard (dist M t) .ret
      rwa [bind_ret, bind_ret] at this
    show advMLWE B'.den.dist = advMLWE B.den.dist
    simp only [advMLWE, e]
  · have i : ∀ p x, inH p = some x → p = hpt x := fun p x e => by
      obtain ⟨d, y, i⟩ := p
      cases d <;> cases i <;> cases e
      rfl
    exact E_congr _ fun sb => E_congr _ fun M => E_congr _ fun t =>
      (@Hard.den_solve B'.toQRed (inferInstance : DecidableEq XQ) hpt (fun _ => rfl) i (Problems.PK.checkSol sb M t) sb M t).trans
        ((S.val_standard (solve sb M t) _).trans
          (@Hard.den_solve B.toQRed (inferInstance : DecidableEq XQ) hpt (fun _ => rfl) i (Problems.PK.checkSol sb M t) sb M t).symm)
  · exact E_congr _ fun M => (@Hop.Hard.den_short B' (inferInstance : DecidableEq XQ) M _).trans
      ((S.val_standard (short M) fun x => .ret _).trans (@Hop.Hard.den_short B (inferInstance : DecidableEq XQ) M _).symm)

noncomputable def ofUsual {I W : Type} [FinSum.FinT I] [FinSum.FinT W] (p : I → XQ) (i : I) (w : W) : Split (usual p i w) where
  C := I × W
  join c y := (c.1, y, c.2)
  part b := ((b.1, b.2.2), b.2.1)
  part_join _ _ := rfl
  join_part _ := rfl
  p c := p c.1
  pt_join _ _ := rfl
  act_join _ _ _ := rfl
noncomputable def twice : Split (QL.double G) where
  C := S.C × Bool
  join c y := (S.join c.1 y, c.2)
  part b := (((S.part b.1).1, b.2), (S.part b.1).2)
  part_join c y := by rw [S.part_join]
  join_part b := Prod.ext (S.join_part b.1) rfl
  p c := S.p c.1
  pt_join c y := S.pt_join c.1 y
  act_join c y a := Prod.ext (S.act_join c.1 y a) rfl
end MlDsa.Signer.Split
