import Target.ComplexDef
import Signer.Complex
import Quant.Real.Embed
/-! The step to one oracle for solvers with real amplitudes. -/
namespace MlDsa.Target.Real
open Skel Skel.Q Skel.QL Classical Quant Lean.Grind
open Problems (Y Mat Sb)
open Sig.Real (ofRat ofRat_add ofRat_mul ofRat_le)
open Sig.Ordered (mul_le_left)
variable {J : Type} [FinSum.FinT J] [Nonempty J]

theorem rsum_add {ι : Type} (f g : ι → Sig.Real) (u : List ι) : rsum u (fun x => f x + g x) = rsum u f + rsum u g := by
  induction u with
  | nil => simp only [rsum]; grind
  | cons x u ih => simp only [rsum, ih]; grind
theorem rsum_comm {ι κ : Type} (v : List κ) (f : ι → κ → Sig.Real) :
    ∀ u : List ι, rsum u (fun x => rsum v (f x)) = rsum v fun y => rsum u fun x => f x y
  | [] => (rsum_zero v).symm
  | x :: u => by simp only [rsum, rsum_comm v f u, rsum_add]
theorem rsum_pairs {ι κ : Type} (v : List κ) (f : ι × κ → Sig.Real) :
    ∀ u : List ι, rsum (FinSum.pairs u v) f = rsum u fun x => rsum v fun y => f (x, y)
  | [] => rfl
  | x :: u => by rw [FinSum.pairs_cons, rsum_append, rsum_map, rsum_pairs v f u, rsum]
theorem rsum_at {ι : Type} (z : ι) (f : ι → Sig.Real) : ∀ u : List ι, u.Nodup → rsum u (fun y => if y = z then f y else 0) = if z ∈ u then f z else 0
  | [], _ => rfl
  | c :: u, hu => by
    rw [List.nodup_cons] at hu
    rw [rsum, rsum_at z f u hu.2]
    by_cases e : c = z
    · subst e; rw [if_pos rfl, if_neg hu.1, if_pos (List.mem_cons_self ..)]; grind
    · rw [if_neg e]; simp only [List.mem_cons, Ne.symm e, false_or]; grind

section
variable {X K α β : Type} (hot : K → Option Pt) (key : X → K) (R : Reg X Y)
attribute [local irreducible] FinSum.funsOn
noncomputable def tens (M : R.B → R.B → Sig.Real) (b b' : (reg hot key R).B) : Sig.Real := if b'.2 = b.2 then M b.1 b'.1 else 0
theorem app_tens (M) (v : VR (reg hot key R)) (b : R.B) (z : Tern) :
    appR _ (tens hot key R M) v (b, z) = appR R M (fun c => v (c, z)) b := by
  refine (rsum_pairs _ _ _).trans (rsum_congr fun c _ => ?_)
  refine Eq.trans (rsum_congr fun y _ => ?_) ((rsum_at z (fun y => M b c * v (c, y)) _ FinSum.nodup_univ).trans (if_pos (FinSum.mem_univ _)))
  unfold tens
  dsimp only
  split <;> grind
theorem nrm_split (v : VR (reg hot key R)) : nrmR _ v = rsum (FinSum.univ Tern) fun z => nrmR R fun c => v (c, z) :=
  (rsum_pairs _ _ _).trans (rsum_comm ..)
theorem tens_le {l : List β} {f : β → VR R → VR R} {g : β → VR (reg hot key R) → VR (reg hot key R)} {c : Sig.Real}
    (e : ∀ o v b z, g o v (b, z) = f o (fun c => v (c, z)) b) (h : ∀ v, rsum l (fun o => nrmR R (f o v)) ≤ c * nrmR R v) (v) :
    rsum l (fun o => nrmR _ (g o v)) ≤ c * nrmR _ v := by
  simp only [nrm_split, e]
  rw [rsum_comm, ← rsum_mul]
  exact rsum_le fun z _ => h _
theorem wide_eq (I : InsR R β) : ∃ h, wide hot key R I = ⟨I.l, fun o => tens hot key R (I.M o), h⟩ := by
  have h := fun v => by
    have := tens_le hot key R (c := 1) (l := I.l) (g := fun o => appR _ (tens hot key R (I.M o))) (f := fun o => appR R (I.M o))
      (fun o => app_tens hot key R (I.M o)) (fun v => by have := I.le v; grind) v
    exact (show _ ≤ nrmR _ v from Std.le_trans this (by grind))
  exact ⟨h, dif_pos h⟩
theorem ins_eq (I : Ins R β) : let N := insOf (R := reg hot key R) I.l fun o b b' => if b'.2 = b.2 then I.M o b.1 b'.1 else 0
    N.l = I.l ∧ ∀ o, upM (N.M o) = tens hot key R (upM (I.M o)) :=
  ⟨Id.insOf_l _ _ (Id.lift_ok hot key R I _ (fun _ _ _ e => if_pos e) fun _ _ _ e => if_neg e), fun o => by
    refine (congrArg (fun M => upM (M o)) (Id.insOf_M (G := reg hot key R) _ _)).trans ?_
    funext b b'; unfold tens upM; beta_reduce; split <;> rfl⟩
theorem compile_alike (P : Plan J) {ε : Rat} {U : RP R X Y α} {T : QP R X Y α} (h : Alike ε U T) (τ : Table K (Aux J)) :
    Alike ε (compile hot key R P U τ) (Target.compile hot key R P T τ) := by
  induction h generalizing τ with
  | ret x => exact .ret x
  | ask q _ ih => exact .first _ fun r => ih r.1 r.2
  | coin d _ ih => exact .coin d fun b => ih b τ
  | qry u _ ih => exact .qry _ (.same _ fun _ => .qry _ (ih τ))
  | same I _ ih =>
    obtain ⟨a, b⟩ := ins_eq hot key R I
    obtain ⟨h, e⟩ := wide_eq hot key R ⟨I.l, fun o => upM (I.M o), valid_real I⟩
    have := Alike.same (insOf (R := reg hot key R) I.l fun o b b' => if b'.2 = b.2 then I.M o b.1 b'.1 else 0) fun o => ih o τ
    rw [compile, e]
    simp only [a, b] at this
    exact this
  | near I I' l d _ ih =>
    obtain ⟨a, b⟩ := ins_eq hot key R I'
    obtain ⟨h, e⟩ := wide_eq hot key R I
    rw [compile, e]
    refine .near _ _ (a.trans l) (fun v => ?_) fun o => ih o τ
    simp only [b]
    exact tens_le hot key R (g := fun o v b => appR _ (tens hot key R (I.M o)) v b - appR _ (tens hot key R (upM (I'.M o))) v b)
      (fun o v b z => by simp only [app_tens]) d v
end

attribute [local irreducible] lazy Problems.unifT realVal Dist.E
theorem has_bind {ι X Z α σ : Type} (st : Step σ X Z) (s : σ) (i : ι) (J : α → Prog X Z Bool) :
    ∃ C, Rep (fun P : ι → Prog X Z α => (((P i).bind J).out ⟨σ, .pure s, st⟩).Pr id) C :=
  has_congr (fun P => by simp only [Prog.out, Dist.Pr, Dist.E_map, Dist.E_bind, Dist.E_pure, Prog.E_run_bind])
    (has_run i st s (g := fun r => ((J r.1).run st r.2).E fun z => ind (id z.1))
      fun _ => ⟨Dist.E_test_nonneg _ (test_ind _), Dist.E_test_le_one _ (test_ind _)⟩)
theorem has_succ : ∃ C, Rep (succ zeta) C := by
  unfold succ
  exact has_E _ fun A => has_bind _ _ A _
attribute [local irreducible] succ Problems.succSTM
theorem tight {F : Rat} {D : Skel.Dist (Maps J)} (hF : 0 ≤ F) (h : TightQ F (reduceQ D)) : Tight F (reduce D) := fun B q hq => by
  have w := fun t (t0 : 0 < t) =>
    let B' : QRed := ⟨B.X, B.inH, B.R, fun M x => approx (B.dist M x) t, fun sb M x => approx (B.solve sb M x) t⟩
    have a : ∀ A, Alike t (reduce D B A) ((reduceQ D B').run A) := fun A => .coin _ fun P => .coin _ fun τ =>
      (compile_alike _ _ _ P (.approx _ t0) τ).bind fun _ _ => .ofProg ..
    And.intro a (h B' q fun _ _ _ => approx_budget (hq ..) t)
  refine ⟨le_of_small (c := 1 + ofRat F) fun t t0 _ => ?_, fun A => (((w 1 (by decide)).1 A).budget ..).2 ((w 1 (by decide)).2.2 A)⟩
  obtain ⟨a, b, -⟩ := w t t0
  have c := (Alike.val id (Signer.has_stm B.inH) (U := fun x : Sb × Mat × List Modular.Fq => B.solve x.1 x.2.1 x.2.2)
    (fun x => .approx _ t0) t0).1
  have d := mul_le_left (up_nn hF) (Alike.val id has_succ a t0).2
  have b := ofRat_le.2 b
  rw [ofRat_add, ofRat_mul] at b
  have b' := Std.le_trans c (OrderedAdd.add_le_left b _)
  refine Std.le_trans b' (Std.le_trans (OrderedAdd.add_le_left (OrderedAdd.add_le_left d _) _) ?_)
  clear w a b c d b'
  grind
theorem free {Q A α : Type} (P : Prog Q A α) : P.Budget (fun _ => 0) 0 := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun b _ => ih b
theorem compile_apart {X K α : Type} (hot : K → Option Pt) (key : X → K) (R : Reg X Y) (P : Plan J) {T : QP R X Y α} {s : Nat}
    (h : T.Budget (fun _ => 0) 1 s) (τ : Table K (Aux J)) : (Target.compile hot key R P T τ).Budget (fun _ => 0) 1 (2 * s) := by
  induction T generalizing s τ with
  | ret x => trivial
  | ask p k ih => exact ((QP.Budget.ofProg (free (step hot P τ (key p)))).bind fun r => ih r.1 (h.2 r.1) r.2).mono (by dsimp only at *; omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) τ
  | meas I k ih => exact fun o => ih o (h o) τ
  | qry u k ih =>
    have := h.1
    exact ⟨by omega, fun _ => ⟨by omega, (ih h.2 τ).mono (by omega)⟩⟩
/-- Classical queries stay classical, and a call in superposition becomes two. -/
theorem apart (D : Skel.Dist (Maps J)) (B : Signer.RRed) (s : Nat) (h : ∀ sb M t, (B.solve sb M t).Budget (fun _ => 0) 1 s) (A : Wide) :
    (reduce D B A).Budget (fun _ => 0) 1 (2 * s) :=
  let B' : QRed := ⟨B.X, B.inH, B.R, fun M x => approx (B.dist M x) 1, fun sb M x => approx (B.solve sb M x) 1⟩
  have a : Alike 1 (reduce D B A) ((reduceQ D B').run A) := .coin _ fun P => .coin _ fun τ =>
    (compile_alike _ _ _ P (.approx _ (by decide)) τ).bind fun _ _ => .ofProg ..
  (a.budget ..).2 fun P _ τ _ =>
    (compile_apart hotOf (keyOf B.inH) B.R P (approx_budget (h ..) 1) τ).bind (m := 0) fun _ => .ofProg (free _)
/-- On rational solvers the values are those of the rational games. -/
theorem rational (B : Signer.QRed) : let U : Signer.RRed := ⟨B.X, B.inH, B.R, fun M t => toReal (B.dist M t),
      fun sb M t => toReal (B.solve sb M t), fun M => toReal (B.short M)⟩
    (∀ strong, U.adv strong = ofRat (B.den.adv strong)) ∧ U.stm = ofRat (Problems.succSTM B.toQRed.den.solve) ∧
    ∀ D : Skel.Dist (Maps J), (∀ A ε, Alike ε (reduce D U A) ((reduceQ D B.toQRed).run A)) ∧
      realVal (succ zeta) id (reduce D U) = ofRat (succ zeta (reduceQ D B.toQRed).den) := by
  intro U
  have eq : ∀ {a b : Sig.Real}, (∀ t : Rat, 0 < t → a ≤ b + ofRat t ∧ b ≤ a + ofRat t) → a = b := fun h =>
    Std.le_antisymm (le_of_small (c := 1) fun t t0 _ => by have := (h t t0).1; grind)
      (le_of_small (c := 1) fun t t0 _ => by have := (h t t0).2; grind)
  refine ⟨Signer.adv_eq fun e => ⟨_, _, _, rfl, fun _ _ => .toReal _ e, fun _ _ _ => .toReal _ e, fun _ => .toReal _ e⟩,
    eq fun t t0 => Alike.val id (Signer.has_stm B.inH) (U := fun x : Sb × Mat × List Modular.Fq => U.solve x.1 x.2.1 x.2.2)
      (fun x => .toReal _ t) t0, fun D => ?_⟩
  have a : ∀ A ε, Alike ε (reduce D U A) ((reduceQ D B.toQRed).run A) := fun A ε => .coin _ fun P => .coin _ fun τ =>
    (compile_alike _ _ _ P (.toReal _ ε) τ).bind fun _ _ => .ofProg ..
  exact ⟨a, eq fun t t0 => Alike.val id has_succ (a · t) t0⟩
theorem tightQ_of {F : Rat} {D : Skel.Dist (Maps J)} (h : Tight F (reduce D)) : TightQ F (reduceQ D) := fun B q hq => by
  obtain ⟨-, s, r⟩ := rational (J := J) ⟨B, fun _ => .ret fun _ => 0⟩
  obtain ⟨a, b⟩ := h ⟨B.X, B.inH, B.R, fun M t => toReal (B.dist M t), fun sb M t => toReal (B.solve sb M t), fun _ => toReal (.ret fun _ => 0)⟩ q
    fun _ _ _ => ((Alike.toReal _ 1).budget ..).2 (hq ..)
  refine ⟨ofRat_le.1 ?_, fun A => (((r D).1 A 1).budget ..).1 (b A)⟩
  rw [ofRat_add, ofRat_mul]
  exact s ▸ (r D).2 ▸ a
end MlDsa.Target.Real
