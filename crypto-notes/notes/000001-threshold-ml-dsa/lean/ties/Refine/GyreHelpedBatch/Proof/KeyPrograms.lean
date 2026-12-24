import Refine.GyreHelpedBatch.Proof.KeyTake
import GyreHelped.Engine.Proof.Key.Products
/-! # The two programs run their circuits -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open keycircuit
variable [Wide]

theorem within_key (p : KeyCircuit) (f : shows.Fresh) (h : f.next.val = 5920) :
    Within KeyCircuit.Insts.Gyre_helpedShowsProgram keySizes p f := ⟨h.le, c_fresh⟩
theorem drew {τ : ℕ → Fq} (p : KeyCircuit) (ht : Holds p.tape.val ((List.range 5920).map τ)) (hv : p.void = false) {bit trit : ℕ → Fq}
    (hr : Holds p.rho.val (ofFn fun b : Fin 32 => Gyre.Circuit.number bit (8 * b) 8))
    (hs : Holds p.s.val ((List.range 2816).map (Gyre.Circuit.small trit))) :
    Drew p (some ⟨fun c => Gyre.Circuit.small trit c, fun c => Gyre.Circuit.small trit (1280 + c),
      fun b => Gyre.Circuit.number bit (8 * b) 8, fun i => τ (Key.coinPlace i)⟩) := by
  have := Wide.max
  have := c_coins
  have tl : p.tape.val.length = 5920 := by rw [ht.length, List.length_map, List.length_range]
  have sl : p.s.val.length = 2816 := by rw [hs.length, List.length_map, List.length_range]
  have rl : p.rho.val.length = 32 := hr.len
  refine ⟨?_, (spec_ok _).2 ?_, (spec_ok _).2 (by rwa [deref_val]), ?_⟩
  · unfold KeyCircuit.impl.void
    rw [if_neg (by simp [hv])]
    dsimp only
    rw [if_neg (by simp; scalar_tac)]
    step with c_coef as ⟨a, ha⟩
    simp; scalar_tac
  · rw [deref_val, ofFn_range (5 * 256) (Gyre.Circuit.small trit), ofFn_range (6 * 256) fun c => Gyre.Circuit.small trit (1280 + c)]
    rwa [show 2816 = 5 * 256 + 6 * 256 from rfl, List.range_add, List.map_append, List.map_map] at hs
  · unfold KeyCircuit.coins coins_from
    step with c_fresh as ⟨a, ha⟩
    rw [if_pos (by scalar_tac)]
    step with c_fresh as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨s, h1, h2⟩
    refine holds_ofFn (by rw [h1, List.length_drop]; omega) fun i => ?_
    have := i.2
    rw [h1, getElem!_pos _ _ (by rw [List.length_drop]; omega), List.getElem_drop, ← getElem!_pos _ _ (by omega),
      show c.val = 5904 by omega]
    exact range_get ht (by omega)

theorem key_runs (t : Fq) (τ : ℕ → Fq) (f : shows.Fresh) (hf : Holds f.values.val ((List.range 5920).map τ)) (h0 : f.next.val = 0) :
    Runs (At 1 t) KeyCircuit.Insts.Gyre_helpedShowsProgram keySizes Drew τ (Key.circuit (At 1 t) τ)
      ⟨0#usize, .new _, .new _, .new _, .new _, false⟩ f 5920 0 := by
  have := Wide.max
  have := c_rho
  unfold Key.circuit Runs
  show KeyCircuit.Insts.Gyre_helpedShowsProgram.ask _ _ ⦃ _ ⦄
  unfold KeyCircuit.Insts.Gyre_helpedShowsProgram.ask
  step as ⟨i, hi⟩
  rw [show i.val = 1 from hi]
  refine spec_mono (key_first_spec _ f hf h0) ?_
  rintro ⟨v, _, f'⟩ ⟨⟨tp, rfl, ht⟩, hn, hv⟩
  generalize hx : (_ ++ _ : List (Show Fq)) = x
  have xl : x.length = 5904 := by rw [← hx, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
  refine ⟨List.ne_nil_of_length_pos (by omega), within_key _ _ hn, hv.asks τ _ xl fun j hj => ?_, by rw [hv.kept_all]; decide,
    by rw [xl]; decide, fun o outs ho ha => ?_⟩
  · subst hx
    by_cases c : j < 264
    · rw [List.getElem_append_left (by simpa using c), List.getElem_map, List.getElem_range, if_pos c]
      exact ⟨rfl, by simp [GyreHelped.Small], add_zero _⟩
    · rw [List.getElem_append_right (by simpa using c), List.getElem_map, List.getElem_range, if_neg c, List.length_map,
        List.length_range, Key.tritPlace, show 264 + (j - 264) = j by omega]
      exact ⟨rfl, by simp [GyreHelped.Small], neg_add_cancel _⟩
  obtain ⟨ol, ha⟩ := hv.answers (ho.trans xl) ha
  show KeyCircuit.Insts.Gyre_helpedShowsProgram.take _ _ ⦃ _ ⦄
  unfold KeyCircuit.Insts.Gyre_helpedShowsProgram.take
  rw [if_pos rfl]
  step with c_trit as ⟨a, ha'⟩
  step as ⟨b, hb⟩
  rw [if_pos (by scalar_tac)]
  refine spec_mono (take_first_spec (o := (o.getD · 0)) (sq := fun i => kept (At 1 t) (τ (Key.maskPlace i)) (o.getD (264 + i) 0)) t _ outs ht ol rfl
    (fun j hj => by simpa only [if_pos hj] using ha j (by omega))
    (fun j hj => by simpa only [if_neg (show ¬ 264 + j < 264 by omega), Nat.add_sub_cancel_left, Key.maskPlace] using ha (264 + j) (by omega))) ?_
  rintro p ⟨r1, r2, r3, r4⟩
  dsimp only at r1 r2
  rw [← r2] at ht
  unfold Runs
  show KeyCircuit.Insts.Gyre_helpedShowsProgram.ask _ _ ⦃ _ ⦄
  unfold KeyCircuit.Insts.Gyre_helpedShowsProgram.ask
  step as ⟨i, hi⟩
  rw [show i.val = 2 by rw [hi, r1]; rfl]
  step with key_second_spec { p with round := 2#usize } ht r3 as ⟨v2, hv2⟩
  generalize hy : (List.map _ (List.range 5640) : List (Show Fq)) = y
  have yl : y.length = 5640 := by rw [← hy, List.length_map, List.length_range]
  refine ⟨List.ne_nil_of_length_pos (by omega), within_key _ _ hn, hv2.asks τ _ yl fun j hj => ?_,
    by rw [hv.kept_all, hv2.kept_all]; decide, by rw [xl, yl]; decide, fun o2 outs2 ho2 ha2 => ?_⟩
  · subst hy
    rw [List.getElem_map, List.getElem_range, if_pos (yl ▸ hj)]
    exact ⟨rfl, by simp [GyreHelped.Small], add_zero _⟩
  obtain ⟨ol2, ha2⟩ := hv2.answers (ho2.trans yl) ha2
  have last (p' : KeyCircuit) (a) (i j) (h : p'.round = 2#usize) (d : ∀ r, Drew { p' with round := r } a) :
      Runs (At 1 t) KeyCircuit.Insts.Gyre_helpedShowsProgram keySizes Drew τ (.ret a) p' f' i j := by
    unfold Runs
    show KeyCircuit.Insts.Gyre_helpedShowsProgram.ask _ _ ⦃ _ ⦄
    unfold KeyCircuit.Insts.Gyre_helpedShowsProgram.ask
    step as ⟨i, hi⟩
    rw [show i.val = 3 by rw [hi, h]; rfl]
    exact (spec_ok _).2 ⟨rfl, within_key _ _ hn, d _⟩
  have void (p' : KeyCircuit) (h : p'.void = true) : Drew p' none := by simp [Drew, KeyCircuit.impl.void, h]
  show KeyCircuit.Insts.Gyre_helpedShowsProgram.take _ _ ⦃ _ ⦄
  unfold KeyCircuit.Insts.Gyre_helpedShowsProgram.take
  rw [if_neg (by simp), if_pos rfl]
  step with c_trit as ⟨a, ha'⟩
  rw [if_pos (by scalar_tac)]
  simp only [Key.bitPlace]
  generalize Key.bits (At 1 t) 264 256 _ _ = bits at r4 ⊢
  rcases bits with _ | bit
  · rw [if_pos r4]
    exact (spec_ok _).2 (last _ _ _ _ rfl fun _ => void _ r4)
  rw [if_neg (by simp [r4.1])]
  refine spec_mono (take_second_spec (o := (o2.getD · 0)) { p with round := 2#usize } outs2 ht r3 ol2 r4.1
    fun j hj => by simpa only [if_pos hj] using ha2 j hj) ?_
  rintro p2 ⟨s1, s2, s3, s4⟩
  simp only [Key.tritPlace, Option.bind_some]
  generalize Key.trits (S := Fq) 5640 5632 _ _ _ = trits at s4 ⊢
  rcases trits with _ | trit
  · exact last _ _ _ _ s1 fun _ => void _ s4
  · exact last _ _ _ _ s1 fun _ => drew _ (s2 ▸ ht) s4.1 (s3 ▸ r4.2) s4.2

theorem key_circuit (t : Fq) : KeyCircuit.new ⦃ p =>
    Implements (At 1 t) KeyCircuit.Insts.Gyre_helpedShowsProgram keySizes Drew p (Key.circuit (At 1 t)) ⦄ := by
  have := Wide.max
  have := c_rho
  refine (spec_ok _).2 ⟨c_fresh, ?_, by decide, fun _ τ f hf h0 => key_runs t τ f hf h0⟩
  dsimp only
  unfold KeyCircuit.Insts.Gyre_helpedShowsProgram.shows
  step with c_trit as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with c_trit as ⟨c, hc⟩
  simp only [made, nats, List.map_cons, List.map_nil, keySizes, hc, show b.val = 5904 by omega]
end Refine.GyreHelpedBatch
