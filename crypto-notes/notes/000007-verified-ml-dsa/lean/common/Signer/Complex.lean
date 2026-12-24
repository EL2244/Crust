import Signer.ComplexDef
import Signer.Hybrid
import Quant.ComplexGames
import Quant.Real.Alike
/-! From rational to complex amplitudes, with the reductions run on the adversary itself. -/
namespace MlDsa.Signer
open Skel Skel.Q Skel.QL Classical Spec Lean.Grind
open Problems (Y Env Key Rho Mat Sb Sol matLaw keyLaw flatT tOf unifT succSTM)
open Modular (Fq)
open Sig.Real (ofRat ofRat_add ofRat_mul ofRat_sub ofRat_le)
open Sig.Ordered (mul_le_left mul_nonneg')

def RRed.Alike (ε : Rat) (U : RRed) (B : QRed) : Prop := ∃ d s h,
  B = { X := U.X, inH := U.inH, R := U.R, dist := d, solve := s, short := h } ∧ (∀ M t, QL.Alike ε (U.dist M t) (d M t)) ∧
    (∀ sb M t, QL.Alike ε (U.solve sb M t) (s sb M t)) ∧ ∀ M, QL.Alike ε (U.short M) (h M)

theorem has_out {ι X α σ : Type} (st : Step σ X Y) (s : σ) (i : ι) (p : α → Bool) :
    ∃ C, Rep (fun P : ι → Prog X Y α => ((P i).out ⟨σ, .pure s, st⟩).Pr p) C :=
  has_congr (fun P => by simp only [Prog.out, Dist.Pr, Dist.E_map, Dist.E_bind, Dist.E_pure])
    (has_run i st s (g := fun r => ind (p r.1)) (test_ind _))
theorem has_via {ι X α σ τ : Type} (f : τ → X → Prog Bytes Y (Y × τ)) (t : τ) (st : Step σ Bytes Y) (s : σ) (i : ι) (J : α → Prog Bytes Y Bool) :
    ∃ C, Rep (fun P : ι → Prog X Y α => (((((P i).via f t).map (·.1)).bind J).out ⟨σ, .pure s, st⟩).Pr id) C :=
  has_congr (fun P => by
      simp only [Prog.out, Dist.Pr, Dist.E_map, Dist.E_bind, Dist.E_pure, Prog.E_run_bind, Prog.E_run_map]
      exact Prog.E_run_via _ _ _ _ _ fun r => ((J r.1).run st r.2.2).E fun z => ind (id z.1))
    (has_run i (Prog.wrap f st) (t, s) (g := fun r => ((J r.1).run st r.2.2).E fun z => ind (id z.1))
      fun _ => ⟨Dist.E_test_nonneg _ (test_ind _), Dist.E_test_le_one _ (test_ind _)⟩)
attribute [local irreducible] lazy matLaw keyLaw flatT unifT realVal Dist.E Quant.spare
theorem has_stm {X : Type} (inH : X → Option Bytes) : ∃ C, Rep (fun P : Sb × Mat × List Fq → Prog X Y Sol =>
    succSTM fun sb A t => ((P (sb, A, t)).via (Quant.spare inH) []).map (·.1)) C := by
  unfold succSTM Problems.sysH
  exact has_E _ fun sb => has_E _ fun A => has_E _ fun t => has_via _ _ _ _ (sb, A, t) _
theorem has_msis {X : Type} : ∃ C, Rep (fun P : Mat → Prog X Y (Nat → Int) => succMSIS fun A => alone (P A)) C := by
  unfold succMSIS alone
  exact has_E _ fun A => has_out _ _ A _
theorem has_mlwe {X Ω : Type} (D : Skel.Dist Ω) (f : Mat → Ω → List Fq) :
    ∃ C, Rep (fun P : Mat × List Fq → Prog X Y Bool => matLaw.E fun A => D.E fun s => (alone (P (A, f A s))).Pr id) C := by
  unfold alone
  exact has_E _ fun A => has_E _ fun s => has_out _ _ (A, f A s) _
attribute [local irreducible] succSTM succMSIS

theorem adv_near {ε : Rat} {U : RRed} {B : QRed} (h : U.Alike ε B) (hε : 0 < ε) (strong : Bool) :
    ofRat (B.den.adv strong) ≤ U.adv strong + 4 * ofRat ε ∧ U.adv strong ≤ ofRat (B.den.adv strong) + 4 * ofRat ε := by
  obtain ⟨d, s, m, rfl, hd, hs, hm⟩ := h
  have a := Alike.val id (has_mlwe keyLaw tOf) (U := fun x : Mat × List Fq => U.dist x.1 x.2) (fun x => hd x.1 x.2) hε
  have b := Alike.val id (has_mlwe flatT fun _ t => t) (U := fun x : Mat × List Fq => U.dist x.1 x.2) (fun x => hd x.1 x.2) hε
  have c := Alike.val id (has_stm U.inH) (U := fun x : Sb × Mat × List Fq => U.solve x.1 x.2.1 x.2.2) (fun x => hs x.1 x.2.1 x.2.2) hε
  have e := Alike.val id has_msis hm hε
  have p := up_pos hε
  have z : (QRed.den { X := U.X, inH := U.inH, R := U.R, dist := d, solve := s, short := m }).adv strong =
      (matLaw.E fun A => keyLaw.E fun s => (alone ((d A (tOf A s)).den id)).Pr id) -
      (matLaw.E fun A => flatT.E fun t => (alone ((d A t).den id)).Pr id) +
      (succSTM fun sb A t => (((s sb A t).den id).via (Quant.spare U.inH) []).map (·.1)) +
      if strong then (succMSIS fun A => alone ((m A).den id)) else 0 := by
    unfold Red.adv Problems.advMLWE QRed.den Quant.QRed.den alone; rfl
  rw [z, ofRat_add, ofRat_add, ofRat_sub]
  unfold RRed.adv RRed.stm
  dsimp only at a b c e ⊢
  cases strong
  · simp only [Bool.false_eq_true, if_false, Sig.Real.ofRat_zero]; grind
  · simp only [if_true]; grind
theorem adv_eq {U : RRed} {B : QRed} (h : ∀ ε, U.Alike ε B) (strong : Bool) : U.adv strong = ofRat (B.den.adv strong) :=
  Std.le_antisymm (le_of_small (c := 4) fun t t0 _ => (adv_near (h t) t0 strong).2)
    (le_of_small (c := 4) fun t t0 _ => (adv_near (h t) t0 strong).1)

theorem secureC_of {X : Type} {run : X → Exec} {off : X → Cmd → Nat} {red redR} (h : SecureQ run off red) (h' : Hybrid run off red)
    (hr : ∀ G U A g ε, QL.Alike ε U A → (redR G U g).Alike ε (red G A g))
    (hs : ∀ G U g s, U.Budget (fun _ => 0) 1 s → (redR G U g).Within 0 s) : SecureC run off redR := by
  intro strong G T x q s k n e he hp b0 b1 bs l b2 b3 c
  have w := fun t (t0 : 0 < t) =>
    have a := Amplitudes.Games.complex (fun w c => step (run c.2) w c.1) {} (won strong) (fun U => (lift U).mapQ (·, x)) T hp t0
    And.intro a.2.2 (And.intro
      (h' strong _ (approx T.real t) x q s k n e he a.1 (a.2.1 _ _ _ b0) (a.2.1 _ _ _ b1) (a.2.1 _ _ _ bs) l (a.2.1 _ _ _ b2) (a.2.1 _ _ _ b3))
      (h strong _ (approx T.real t) x q k n e he a.1 (a.2.1 _ _ _ b0) (a.2.1 _ _ _ b1) (a.2.1 _ _ _ b2) (a.2.1 _ _ _ b3)).2)
  refine ⟨le_of_small (c := 1 + ofRat (1 + e) * ofRat (1 + 1 / 2 ^ 60) * 4 * rsum (List.range k) fun _ => 1) fun t t0 _ => ?_,
    fun g => ⟨fun M => ?_, hs _ _ g s (CP.budget_real bs)⟩⟩
  · obtain ⟨a, b, -⟩ := w t t0
    have b := ofRat_le.2 b
    rw [← rsum_up] at b
    have e0 : 0 ≤ ofRat (1 + e) := up_nn (by grind)
    have e1 : 0 ≤ ofRat (1 + 1 / 2 ^ 60) := up_nn (by decide +kernel)
    have d := rsum_le (u := List.range k) (g := fun g => 1 * (ofRat (1 + e) * (ofRat (1 + 1 / 2 ^ 60) * (redR _ T.real g).adv strong +
        ofRat ((c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 396 + (c : Rat) ^ 3 / 2 ^ 448)) + ofRat ((1 + 1 / e) * (s : Rat) ^ 2 / 2 ^ 254)) +
        (ofRat (1 + e) * ofRat (1 + 1 / 2 ^ 60) * 4 * ofRat t) * 1)
      (f := fun g => ofRat ((1 + e) * ((1 + 1 / 2 ^ 60) * (red _ (approx T.real t) g).den.adv strong + (c : Rat) / 2 ^ 255 +
        (c : Rat) ^ 2 / 2 ^ 396 + (c : Rat) ^ 3 / 2 ^ 448) + (1 + 1 / e) * (s : Rat) ^ 2 / 2 ^ 254)) fun g _ => by
      have := mul_le_left (mul_nonneg' e0 e1) (adv_near (hr _ _ _ g t (.approx T.real t0)) t0 strong).1
      generalize (1 + 1 / 2 ^ 60 : Rat) = f at *
      generalize (1 + e : Rat) = f' at *
      simp only [ofRat_add, ofRat_mul]
      grind
    rw [rsum_lin] at d
    have := Std.le_trans b d
    unfold succ at this
    grind
  · obtain ⟨-, -, b⟩ := w 1 (by decide)
    obtain ⟨d, s, m, z, hd, hs, hm⟩ := hr _ _ _ g 1 (.approx T.real (by decide))
    have b := b g M
    rw [z] at b
    exact ⟨((hm M).budget ..).2 b.1, fun t => ⟨((hd M t).budget ..).2 (b.2 t).1, fun sb => ((hs sb M t).budget ..).2 ((b.2 t).2 sb)⟩⟩

namespace Real
variable {G : Reg XQ Y} {ε : Rat}
theorem land_alike (E : Env) (pad : Orc.Pad) {Q A α : Type} {U : RP G Q A α} {T : QP G Q A α} (h : Alike ε U T) :
    Alike ε (land E pad U) (Signer.land E pad T) := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | qry u _ ih => exact .same _ fun _ => .qry _ ih
  | same J _ ih => exact .same (R := reg G) ⟨J.l, J.M, J.le⟩ ih
  | near I J a b _ ih => exact .near (R := reg G) ⟨I.l, I.M, I.le⟩ ⟨J.l, J.M, J.le⟩ a b ih
theorem sim_alike (wr : Top → Cmd → Prog Low LowAns (Ans × Top)) (x : Env × Orc.Pad × Rho) (t : List Fq) {U : RP G Cmd Ans Forgery} {T}
    (h : Alike ε U T) : Alike ε
    ((((land x.1 x.2.1 U).via wr (fun _ => []) {}).bind fun r => .ofProg (claim x.1 ⟨x.2.2, t⟩ r)).via (simStep (x.1.xa x.2.2) x.1.chal t) Book.ov [])
    ((((Signer.land x.1 x.2.1 T).via wr (fun _ => []) {}).bind fun r => .ofProg (claim x.1 ⟨x.2.2, t⟩ r)).via
      (simStep (x.1.xa x.2.2) x.1.chal t) Book.ov []) :=
  (((land_alike _ _ h).via ..).bind fun _ _ => .ofProg ..).via ..
theorem reduceM_alike {ι : Type} (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry) (G U A g ε) (h : Alike ε U A) :
    (reduceM code tr G U g).Alike ε (reduceMQ code tr G A g) :=
  have a := ((((((h.via _ (fun _ => []) ()).map (·.1)).via (addLeak fun e => Processor.opened (code e)) (fun _ => []) ()).map (·.1)).via
    (absorb g) (fun _ => []) ({}, .seen [])).map (only g))
  ⟨_, _, _, rfl, fun _ t => .coin _ fun x => (sim_alike _ x t a).bind fun _ _ => .ofProg .., fun _ _ t => .coin _ fun x => (sim_alike _ x t a).map _,
    fun _ => .coin _ fun _ => .coin _ fun x => (sim_alike _ x _ a).map _⟩
theorem reduceLeaky_alike (G U A g ε) (h : Alike ε U A) : (reduceLeaky G U g).Alike ε (Leaky.reduceQ G A g) :=
  have a := (((h.via _ (fun _ => []) ()).map (·.1)).via (Leaky.absorb g) (fun _ => []) ({}, .seen [])).map (only g)
  ⟨_, _, _, rfl, fun _ t => .coin _ fun x => (sim_alike _ x t a).bind fun _ _ => .ofProg .., fun _ _ t => .coin _ fun x => (sim_alike _ x t a).map _,
    fun _ => .coin _ fun _ => .coin _ fun x => (sim_alike _ x _ a).map _⟩

/-! The wrappers make no calls in superposition of their own. -/
section
variable {X Q A Q' A' α β τ : Type} {R : Reg X Y} {n : Nat}
theorem calls_prog (P : Prog Q A α) {f : α → RP R Q A β} (h : ∀ x, (f x).Budget (fun _ => 0) 1 n) :
    ((RP.ofProg P).bind f).Budget (fun _ => 0) 1 n := by
  induction P with
  | ret x => exact h x
  | ask q k ih => exact ⟨Nat.zero_le _, ih⟩
  | coin d k ih => exact fun b _ => ih b
theorem calls_bind {T : RP R Q A α} (h : T.Budget (fun _ => 0) 1 n) {f : α → RP R Q A β} (hf : ∀ x m, (f x).Budget (fun _ => 0) 1 m) :
    (T.bind f).Budget (fun _ => 0) 1 n := by
  induction T generalizing n with
  | ret x => exact hf x n
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact ⟨h.1, ih h.2⟩
theorem calls_map {T : RP R Q A α} (h : T.Budget (fun _ => 0) 1 n) (f : α → β) : (T.map f).Budget (fun _ => 0) 1 n :=
  calls_bind h fun _ _ => trivial
theorem calls_then {T : RP R Q A α} (h : T.Budget (fun _ => 0) 1 n) (f : α → Prog Q A β) :
    (T.bind fun x => .ofProg (f x)).Budget (fun _ => 0) 1 n := calls_bind h fun x m => by
  induction f x with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.zero_le _, ih⟩
  | coin d k ih => exact fun b _ => ih b
theorem calls_via {T : RP R Q A α} (h : T.Budget (fun _ => 0) 1 n) (impl : τ → Q → Prog Q' A' (A × τ)) (ov t) :
    (T.via impl ov t).Budget (fun _ => 0) 1 n := by
  induction T generalizing n t with
  | ret x => trivial
  | ask q k ih => exact calls_prog _ fun r => ih r.1 (h.2 r.1) r.2
  | coin d k ih => exact fun b hb => ih b (h b hb) t
  | meas I k ih => exact fun o => ih o (h o) t
  | qry u k ih => exact ⟨h.1, ih h.2 t⟩
theorem calls_land (E : Env) (pad : Orc.Pad) {T : RP G Q A α} (h : T.Budget (fun _ => 0) 1 n) :
    (land E pad T).Budget (fun _ => 0) 1 n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact fun _ => ⟨h.1, ih h.2⟩
theorem calls_hard (wr) {U : RP G Cmd Ans Forgery} (h : U.Budget (fun _ => 0) 1 n) : (hard wr U).Within 0 n :=
  have a := fun (x : Env × Orc.Pad × Rho) (t : List Fq) => calls_via (calls_then (calls_via (calls_land x.1 x.2.1 h)
    (wr x.1 x.2.1 ⟨x.2.2, t⟩) (fun _ => []) {}) (claim x.1 ⟨x.2.2, t⟩)) (simStep (x.1.xa x.2.2) x.1.chal t) Book.ov []
  fun _ => ⟨fun _ _ x _ => calls_map (a x _) _, fun t => ⟨fun x _ => calls_then (a x t) _, fun _ x _ => calls_map (a x t) _⟩⟩
end
theorem reduceM_calls {ι : Type} (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry) (G U g s) (h : U.Budget (fun _ => 0) 1 s) :
    (reduceM code tr G U g).Within 0 s :=
  calls_hard _ (calls_map (calls_via (calls_map (calls_via (calls_map (calls_via h ..) _) ..) _) ..) _)
theorem reduceLeaky_calls (G U g s) (h : U.Budget (fun _ => 0) 1 s) : (reduceLeaky G U g).Within 0 s :=
  calls_hard _ (calls_map (calls_via (calls_map (calls_via h ..) _) ..) _)
end Real
end MlDsa.Signer
