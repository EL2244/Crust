import Rime.Mldsa87.Proof.Figures.Mask
import Rime.Mldsa87.Proof.GainsPass
import Rime.Mldsa87.Proof.KeyGeneration.Wit
import Rime.Mldsa87.Proof.Stamped.Join
import Rime.Mldsa87.Stamped.Statement
import Rime.Proof.Bound.Bound
open Common.Hop Rime.Bound Rime.Constants Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
open Rime.Bound (pass chance_nonneg)
structure Layers : Prop where
  (tools : Tools) (key : Keygen.Claims) (sessions : Share.Sessions) (shape : Share.Shape) (box : Box.Bound) (order : Order)
  (counted : Mark.Counted) (rule : Mark.MarkRule)
  (numbers : Mark.Numbers) (grid : Mark.Grid) (nodes : Mark.Bound) (more : More.Meets) (looks : MeetsLooks)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {x : Choice ρ Cn}
theorem fit (h : ρ.Fine) (f : Fit C' ld) : Keygen.Fit (signer ρ W) C' ld (signerWork ρ) :=
  signerFits ρ W C' ld h.1.1 h.1.2.1 f.honest f.sub f.lead f.small f.sound
theorem rates_ok (gr : Mark.Grid) (m : Mark.Bound) (ok : x.Ok) {c : ℝ} (h : c ≤ 8 * x.s ^ 2) : (rates x.s x.A x.M).Ok c := by
  obtain ⟨-, -, -, -, s0, a0, a1, l, g⟩ := ok
  have G := gr x.s x.A (x.M + 1) s0 a0 a1 l (Nat.succ_pos _)
  refine ⟨(m c x.s x.A _ _ h s0 a0 a1 (fun j hj => ?_) ?_).1, fun j hj => (G j hj).1⟩
  · simpa only [Tokens.Rates.rate, rates, Nat.cast_add, Nat.cast_one] using (G j hj).2
  · push_cast; rwa [mul_one_div, div_le_one (by positivity)]
theorem mask_le {b : ℕ} (h : 2 ≤ b) (h' : b ≤ 2 ^ 40) (m : ℕ) :
    Share.maskMoment b ^ (m / b : ℝ) ≤ Real.exp (1792 * m * b / 2 ^ 116) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : Hop.moment b Share.maskLaw (unif _) 1 = Constants.moment b maskLaw (unif _) := by
    simp only [Hop.moment, Constants.moment, Pi.one_apply, mul_one]; rfl
  have u : Share.maskMoment b ≤ Real.exp (1792 * b ^ 2 / 2 ^ 116) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (e.trans_le (Constants.mask_moment h h'))
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg u (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_mul]; congr 1; field_simp
theorem plus_under {v : Gains} (h : v.Plus) (c n) : (v.under c n).Plus := fun _ _ => h _ _
variable (H : Layers)
include H
theorem sessions_le (h : ρ.Fine) (f : Fit C' ld) (ok : x.Ok) (B : Share.Player ρ W) {v : Gains} {g : More} {N : ℕ} (p : v.Plus)
    (b : v.Bounds Dealt.Call.isOra B) (gb : g.Bounds Dealt.Call.isOra B) (gm : g.Marks Dealt.Call.isOra B)
    (n : Sends Dealt.Call.isOra B N)
    (gr : (Box.moreT (ρ := ρ) (g.under Share.profile (Share.mine ρ N)) (N + 2)).mark 1 (N + 2 + 2 + 2) ≤ 8 * x.s ^ 2) :
    (dealtGame (signer ρ W) .released C').chance B ≤ sessions C' x B v g N := by
  obtain ⟨reads, Inv, -, -, s, s'⟩ := H.shape.2 ρ W C'
  have ne : Nonempty (Share.toBox C').σ :=
    ⟨(⟨0, 0, 0, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], .empty, 0⟩ : Share.Above ρ W)⟩
  obtain ⟨b', n'⟩ := Bound.pass H.tools ne reads s s' b n
  rw [one_mul] at n'
  have t := More.through _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B g reads s ne n
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; have := h.1.1; change #C'.1 < ρ.t; omega)
  have core := H.box ρ W C' Cn x.O x.w _ x.a _ _ _ _ h f.sub f.tokens.1 f.tokens.2 ok.2.2.2.1 ok.1 (rates_ok H.grid H.nodes ok gr) b'
    (plus_under p _ _) (t.1 gb) (t.2 H.shape.1 gm) n'
  have hb : (1 : ℝ) < x.b := by exact_mod_cast ok.2.1
  have hx := (p 1 (Share.mine ρ N) 0 (W.qC / 2 ^ 384) (by positivity)).1
  have hf := (p 2 (Share.mine ρ N) W.qC (1 / 2 ^ 512) (by positivity)).2.2.1
  have hp := ((gb 2 (Share.mine ρ N)).1 (2 ^ 440) (by positivity)).1
  refine (H.sessions ρ W C' B few v g N b gb n x.b hb).trans ((Share.terms_mono ρ W v g N hb hx hf hp core).trans ?_)
  exact add_le_add_right (Share.past_mono hx (add_le_add_right (Share.past_mono hf (add_le_add_right
    (mul_le_mul_of_nonneg_right (mask_le ok.2.1 ok.2.2.1 _) (Real.rpow_nonneg (sq_nonneg _) _)) _)) _)) _
theorem bound : Bound := by
  intro ρ W Cn _ _ C' ld x h _ f ok A v g N p pl b gb gm n gr
  have k : (four ρ W).chance A ≤ terms solvers C' x ld A v g N := by
    refine (H.key.1 _ _ .released C' ld _ A v N (fit h f) p b n).trans (H.key.2.1 _ _ .released C' ld _ A v N _ _ p fun r _ => ?_)
    obtain ⟨reads, Inv, -, -, s, s'⟩ := H.key.2.2.1 _ _ C' ld _ r (fit h f)
    have ne : Nonempty (toDealt (signer ρ W) C' ld r).σ := ⟨(⟨fun _ => none, none, [], [], [], none, none, [],
      fun _ => (signer ρ W).empty, []⟩, Data.box _ ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (W.identity.gen 0).1)⟩
    obtain ⟨b', n'⟩ := Bound.pass H.tools ne reads s s' b n
    rw [one_mul] at n'
    have t := More.through _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A g reads s ne n
    have two : 2 ≤ width (setting ρ W) := le_max_left ..
    exact sessions_le H h f ok _ (plus_under pl _ _) b' (t.1 gb) (t.2 ⟨width (setting ρ W), by beta_reduce; omega⟩ gm) n' gr
  exact ⟨k, (H.order ρ W A).trans k⟩
theorem counted_of : Counted := fun ρ W Cn _ _ C' ld x h k f ok A q N c n =>
  have m := (H.more _ _ _ _ _).1 A q c
  bound H ρ W Cn C' ld x h k f ok A _ _ N (Keygen.pos_counted q) (fun _ _ _ _ _ => ⟨le_rfl, by simp only [Gains.counted]; positivity, le_rfl,
    by simp only [Gains.counted]; positivity⟩) ((H.tools.meets _ _ _ _ _).1 A q c) m.1 (m.2 H.counted) n
theorem quantum_of : Quantum := fun ρ W Cn _ _ C' ld x h l f ok A q d j N c n =>
  have m := H.looks.2.1 _ _ _ _ _ A q d j c
  bound H ρ W Cn C' ld x h l f ok _ _ _ N (fun k n => ⟨fun μ hμ => ⟨(((Keygen.pos_quantum q d j) k n).1 μ hμ).1,
      (((Keygen.pos_quantum q d j) k n).1 μ hμ).2.1, (H.looks.2.2 q d j k n).2 μ hμ⟩, (H.looks.2.2 q d j k n).1⟩)
    (fun _ _ _ _ _ => by simp only [looks, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity) m.1 m.2.1 (m.2.2 H.rule) n
theorem weights : Weights := fun _ _ _ _ _ _ _ x _ _ _ ok => by
  obtain ⟨-, -, -, -, s0, a0, a1, -⟩ := ok
  refine ⟨(H.numbers x.s x.A s0 a0 a1).2.2.2.2.2.2.1, ?_⟩
  simp only [rates, Mark.cap, Mark.level]; push_cast; ring
omit H in
theorem host : Host := fun _ _ _ _ => ⟨rfl, rfl⟩
end Rime.Mldsa87.Bound
