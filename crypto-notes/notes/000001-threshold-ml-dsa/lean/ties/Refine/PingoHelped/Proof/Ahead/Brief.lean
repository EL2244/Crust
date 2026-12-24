import Refine.PingoHelped.Statement.AheadOwn
import Refine.PingoHelped.Proof.Draws
import Refine.PingoHelped.Proof.Low.Engine
import Refine.PingoHelped.Proof.Desk.RelaySizes
/-! # Helpers ahead: the messages of the engine for coins are short -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
variable {Γ : Family}

theorem width_lt {d} (hd : OnRow d Γ.row) {n : ℕ} (hn : 0 < n ∧ n ≤ 2 ^ 16) (r : ℕ) : Rig.width Γ n (r + 1) < 2 ^ 30 := by
  have hd' : Eng.OnRow d Γ.row := ⟨⟨hd.1.active, hd.1.nE, hd.1.far, .inl hd.1.T⟩, hd.2⟩
  obtain ⟨-, -, h3, -⟩ := PingoHelped.Eng.counts hd'
  obtain ⟨-, -, -, hp⟩ := Rl.plan hd' hn
  unfold Rig.width
  split
  · have : (Rig.sentIn Γ (r + 1)).length ≤ 2 ^ 10 := (List.length_filter_le ..).trans h3
    exact (Nat.mul_le_mul this hn.2).trans_lt (by norm_num)
  · split
    · have := (hp (r - 25) (by omega)).1
      rw [Rig.shown, show r + 1 - 25 = r - 25 + 1 by omega]; omega
    · norm_num
theorem said_lt {d} (hd : OnRow d Γ.row) (R : Rig Γ) (L : R.G.Lay) (hn : 0 < L.atts.length ∧ L.atts.length ≤ 2 ^ 16) (v) : (R.said L v).length < 2 ^ 32 := by
  have := (row_facts hd).2.2.2.1
  unfold Rig.said
  split
  · have := width_lt hd hn v.len
    rw [Pingo.Eng.encode_length]; omega
  · rw [Pingo.Eng.flat_length _ _ 32 fun _ => Pingo.Eng.put_length _ _]
    have := (List.length_filter_le (fun x => decide (x ≠ R.K.j)) (finRange _)).trans_eq List.length_finRange
    omega
  · simp

theorem brief_engine (hw : Words64) {p : engine.Parts} {K : Pingo.Signer Γ} {turns} (hk : IsParts p K turns) {O live} (M : MeetsEngine p O live) :
    ∃ start step live', MeetsEngine p { O with start, step } live' ∧ Brief { O with start, step } live' := by
  obtain ⟨τ⟩ := Pingo.Eng.tower
  obtain ⟨d, hd, -⟩ := hk.row
  have on (b s : ℕ) : IsParts p { K with blocks := b, size := s } turns := ⟨hk.row, hk.set, hk.place, hk.seeds, hk.pairs⟩
  let good (R : Rig Γ) (L : R.G.Lay) (H : engine.Engine → R.G.View → Prop) : Prop := ∀ e v, H e v → ∀ x : Slice U8,
    engine.Engine.step_on e p x ⦃ r => Res (fun
      | .Send e' out, .inl y => H e' y.1 ∧ bytes out.val = y.2
      | .Pass c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2
      | _, _ => False) r (R.stepOn L v (bytes x.val)) ⦄
  let seen (e : engine.Engine) : Prop := ∃ (R : Rig Γ) (L : R.G.Lay) (H : _) (v : _), (0 < L.atts.length ∧ L.atts.length ≤ 2 ^ 16) ∧ good R L H ∧ H e v
  have starts (x : Digest) (ℓ : engine.Layout) (h0 : 0 < ℓ.blocks.val * ℓ.attempts.val) (h1 : ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16) :
      ∃ y, engine.Engine.start_on p x ℓ = ok (.Ok y) ∧ seen y.1 ∧ y.2.length < 2 ^ 32 := by
    obtain ⟨R, L, e1, -, e3, -⟩ := PingoHelped.Eng.rigs Γ p _ turns τ (on ℓ.blocks.val ℓ.attempts.val) h1
    obtain ⟨H, a, b⟩ := PingoHelped.Eng.engines hw Γ R p turns L (e1 ▸ on _ _) e3 (by rw [e1]; exact h0)
    obtain ⟨_, e, y, rfl, hy⟩ := spec_imp_exists (a x ℓ (by rw [e1]) (by rw [e1]))
    have l : L.atts.length = ℓ.blocks.val * ℓ.attempts.val := by have := congrArg List.length e3.2.1; simpa [e1] using this
    have hn : 0 < L.atts.length ∧ L.atts.length ≤ 2 ^ 16 := by omega
    exact ⟨y, e, ⟨R, L, H, _, hn, fun e v q => (b e v q).2, hy.1⟩, by have := said_lt hd R L hn ⟨dig x, []⟩; rw [← hy.2] at this; simpa using this⟩
  have steps (e) (x : Slice U8) (hl : seen e) : ∃ r, engine.Engine.step_on e p x = ok r ∧ ∀ e' out, r = .Ok (.Send e' out) → seen e' ∧ out.length < 2 ^ 32 := by
    obtain ⟨R, L, H, v, h1, h2, h3⟩ := hl
    obtain ⟨r, e1, hr⟩ := spec_imp_exists (h2 e v h3 x)
    refine ⟨r, e1, ?_⟩
    rintro e' out rfl
    generalize hs : R.stepOn L v (bytes x.val) = o at hr
    rcases o with a' | (y | y) <;> try exact hr.elim
    have : y.2 = R.said L y.1 := by
      unfold Rig.stepOn at hs
      split at hs
      · split at hs <;> cases hs; rfl
      · split_ifs at hs; cases hs
    exact ⟨⟨R, L, H, y.1, h1, h2, hr.1⟩, by have k := said_lt hd R L h1 y.1; rw [← this, ← hr.2] at k; simpa using k⟩
  refine ⟨fun pid b s => (O.start pid b s).filter (·.2.length < 2 ^ 32), fun e x => (O.step e x).filter fun
      | .ok (.inl y) => y.2.length < 2 ^ 32
      | _ => true, fun e n => live e n ∧ seen e, ⟨fun x ℓ h0 h1 => ?_, M.verdict, fun e n x h => ?_⟩, fun pid b s _ _ y hy => ?_, fun e n x y _ hy => ?_⟩
  · obtain ⟨y, e, h2, h3⟩ := starts x ℓ h0 h1
    have a := M.start x ℓ h0 h1
    show Runs _ (Option.filter _ _) _
    rw [e] at a ⊢
    generalize O.start _ _ _ = o at a ⊢
    rcases o with _ | o
    · exact a
    obtain ⟨_, ⟨⟩, a1, a2, a3⟩ := (spec_ok _).1 a
    rw [Option.filter_some, if_pos (by rw [← a2]; simpa using h3)]
    exact Runs.ok ⟨_, rfl, a1, a2, a3, h2⟩
  · obtain ⟨r, e1, h2⟩ := steps e x h.2
    have a := M.step e n x h.1
    show Runs _ (Option.filter _ _) _
    rw [e1] at a ⊢
    generalize O.step _ _ = o at a ⊢
    rcases o with _ | o
    · exact a
    replace a := (spec_ok _).1 a
    rcases r with (⟨e', out⟩ | c) | _ <;> rcases o with _ | (o | o) <;> try first | exact a.elim | exact Runs.ok a
    obtain ⟨h3, h4⟩ := h2 _ _ rfl
    rw [Option.filter_some, if_pos (by dsimp only; rw [← a.2.1]; simpa using h4)]
    exact Runs.ok ⟨a.1, a.2.1, a.2.2, h3⟩
  · simpa using (Option.mem_filter_iff.1 hy).2
  · simpa using (Option.mem_filter_iff.1 hy).2
theorem briefly : ∀ [glaze_helped.Ext], Words64 → ∀ (Γ : Family) key (K : Signer Γ) O live, IsKey key K → Meets key O live →
    ∃ start step live', Meets key { O with start, step } live' ∧ Brief { O with start, step } live' := fun hw _ _ _ _ _ hk hm =>
  let ⟨a, b, l, h1, h2⟩ := brief_engine hw hk.parts hm.toMeetsEngine
  ⟨a, b, l, ⟨⟨h1, hm.twist, hm.steer⟩, hm.fix, hm.latent, hm.nonce⟩, h2⟩
theorem ownBrief : OwnBrief := fun hp hm hq hw Γ key K k A S hk hs hd =>
  let ⟨O, live, h⟩ := own_calls PingoHelped.Eng.ownEngine hp hm hq hw Γ key K k A S hk hs hd
  let ⟨_, _, l, h⟩ := briefly hw Γ key K O live hk h
  ⟨_, l, h⟩

end Refine.PingoHelped.Ahead
