import Refine.Nunatak.Proof.Dealer.Model
import Refine.Nunatak.Proof.Gf
import Refine.Nunatak.Proof.Wipe
import Refine.Mldsa.Proof.Keccak
import Rust.Std.SpecFuns
import Rust.Std.SpecLoop
/-! # The chain of digests and coins of the dealer's proof -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

variable [nunatak.Ext] {p : Plan} {s : Sid} {g : Oracle} {tr : Bytes}
omit [nunatak.Ext] in
theorem joined_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    nunatak.engine.joined a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold nunatak.engine.joined
  step as ⟨n, en⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) a (by simp) as ⟨x, ex⟩
  step with extend_spec x b (by rw [ex]; simpa) as ⟨y, ey⟩
  simp [ey, ex]
omit [nunatak.Ext] in
theorem append_spec (a : alloc.vec.Vec U8) (b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    nunatak.engine.append a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold nunatak.engine.append
  step with joined_spec a.deref b (by rwa [deref_val]) as ⟨x, ex⟩
  step
  rw [ex, deref_val]
theorem named_digest_spec (salt sid) (i : U8) (x : Slice U8) (hx : x.val.length < 2 ^ 30) {P : Arr 64#usize → Prop}
    (h : ∀ y : Slice U8, bytes y.val = bytes sid.val ++ byte i :: bytes x.val → nunatak.hash.digest salt y ⦃ P ⦄) :
    nunatak.engine.named_digest salt sid i x ⦃ P ⦄ := by
  unfold nunatak.engine.named_digest
  step as ⟨s₀, e₀⟩
  have n₀ : s₀.val.length = 64 := by rw [e₀]; simp
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨s₁, e₁⟩
  have n₁ : s₁.val = sid.val := by rw [e₁, to_slice_val]
  have w : (alloc.vec.Vec.with_capacity U8 b).val = [] := rfl
  step with extend_spec _ s₁ (by rw [w, n₁]; simp; scalar_tac) as ⟨d₁, f₁⟩
  rw [w, n₁, List.nil_append] at f₁
  step as ⟨d₂, f₂⟩
  step with extend_spec d₂ x (by rw [f₂, f₁]; simp; scalar_tac) as ⟨d₃, f₃⟩
  step with h d₃.deref (by rw [deref_val, f₃, f₂, f₁]; simp) as ⟨r, hr⟩
  step
  exact hr
/-- The chain holds the salt, the name and the digests gs. -/
structure Chained (c : nunatak.engine.Chain) (salt : B32) (s : Sid) (gs : List B64) : Prop where
  salt : bytes c.salt.val = b32Bytes salt
  sid : bytes c.sid.val = b64Bytes s
  digests : bytes c.digests.val = gs.flatMap b64Bytes
theorem chain_new_spec {k sid seed} (K : Keyed k sid s seed) (G : Digests p s g) (ok : p.Ok) (x : Slice U8)
    (hx : x.val.length = dealtLen p) : nunatak.engine.Chain.new k sid x ⦃ c =>
      Chained c (seed s).salt s [g (.digest (seed s).salt s (.dealt (dealtOf p (bytes x.val))))] ⦄ := by
  have lt := (twoLen_lt ok).2
  unfold twoLen at lt
  unfold nunatak.engine.Chain.new
  step as ⟨l, el⟩
  step with K.seed.salt s k sid l 0#u32 rfl K.named (by rw [el]; decide) rfl as ⟨f, st, gv, hf⟩
  step as ⟨s₂, back, e₂, eb⟩
  step with Mldsa.squeeze_spec st s₂ gv as ⟨st', s₃, n₃, e₃, g₃⟩
  have n₂ : s₂.val.length = 32 := by rw [e₂]; simp
  have v : (back s₃).val = s₃.val := by rw [eb]; simp [Array.from_slice, n₃, n₂]
  have salt : bytes (back s₃).val = b32Bytes (seed s).salt := by rw [v, e₃, n₂, hf]
  simp only [nunatak.params.LEVELS]
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step with named_digest_spec (back s₃) sid 0#u8 x (by omega) (fun y hy =>
    G.dealt (back s₃) y (bytes x.val) (by rw [hy, K.named]; rfl) (by simpa using hx)) as ⟨r, hr⟩
  step as ⟨u, eu⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 j) u (by rw [eu]; simp; scalar_tac) as ⟨w, ew⟩
  rw [salt, toB32_b32Bytes] at hr
  exact ⟨salt, K.named, by simp [ew, eu, hr]⟩
theorem chain_add_spec {c salt gs} (C : Chained c salt s gs) (G : Digests p s g) (i : Fin 5) (hi : gs.length = i.val + 1)
    (x : Slice U8) (hx : x.val.length = 32 * Check.count (dealerSlots p) i) (small : x.val.length < 2 ^ 30) :
    nunatak.engine.Chain.add c x ⦃ c' => Chained c' salt s
      (gs ++ [g (.digest salt s (.level i (levelOf (Check.count (dealerSlots p) i) (bytes x.val) 0)))]) ⦄ := by
  have n : c.digests.val.length = 64 * (i.val + 1) := by rw [← bytes_length, C.digests, digests_length, hi]
  have := i.isLt
  unfold nunatak.engine.Chain.add
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  have e : byte b = .ofNat 256 (i.val + 1) := by
    have : a.val = i.val + 1 := by rw [ea]; simp [n]
    refine Fin.ext ?_
    simp only [byte, eb, UScalar.cast_val_eq, this]; rfl
  step with named_digest_spec c.salt c.sid b x small (fun y hy =>
    G.level c.salt y i (bytes x.val) (by rw [hy, C.sid, e]) (by simpa using hx)) as ⟨r, hr⟩
  step as ⟨u, eu⟩
  step with extend_spec c.digests u (by rw [eu, n]; simp; scalar_tac) as ⟨v, ev⟩
  refine ⟨C.salt, C.sid, ?_⟩
  rw [C.salt, toB32_b32Bytes] at hr
  simp only [ev, eu, bytes_append, C.digests, List.flatMap_append, List.flatMap_singleton, ← hr, to_slice_val]
theorem chainBytes_snoc (gs : List B64) (cs : List GF) (h : gs.length = cs.length + 1) (c : GF) (d : B64) :
    chainBytes (gs ++ [d]) (cs ++ [c]) = chainBytes gs cs ++ fieldBytes c ++ b64Bytes d := by
  induction cs generalizing gs with
  | nil => obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h; rfl
  | cons e cs ih =>
    obtain _ | ⟨a, gs⟩ := gs
    · cases h
    · simp only [List.cons_append, chainBytes, ih gs (by simpa using h), List.append_assoc]
theorem slice_digest (gs : List B64) {i : ℕ} (h : i < gs.length) :
    ((gs.flatMap b64Bytes).drop (64 * i)).take 64 = b64Bytes gs[i] := by
  induction gs generalizing i with
  | nil => cases h
  | cons a gs ih =>
    cases i with
    | zero => simp [List.take_left' (b64Bytes_length a)]
    | succ i =>
      rw [show 64 * (i + 1) = 64 + 64 * i by ring, ← List.drop_drop, List.flatMap_cons, List.drop_left' (b64Bytes_length a)]
      exact ih (by simpa using h)
theorem chain_loop (G : Answers tr p g) (sid) (hs : bytes sid.val = b64Bytes s) (x : Slice U8) {gs : List B64} {k : ℕ}
    (hx : bytes x.val = gs.flatMap b64Bytes) (hk : gs.length = k + 1) (small : k ≤ 5) (count : Usize) (hc : count.val = k + 1)
    (input : alloc.vec.Vec U8) (z) (h₀ : bytes input.val = b64Bytes gs[0] ++ fieldBytes ((coinOf g s (gs.take 1) []).1 ⟨0, by norm_num⟩)) :
    nunatak.engine.chain_coin_loop ⟨1#usize, count⟩ sid x input z ⦃ r => k ≠ 0 → gf r.2 = pointOfChain g s gs (k - 1) ⦄ := by
  have n : x.val.length = 64 * (k + 1) := by rw [← bytes_length, hx, digests_length, hk]
  have m := usize_big
  unfold nunatak.engine.chain_coin_loop
  refine span_loop stepsSize (fun y : Span × alloc.vec.Vec U8 × nunatak.field.Gf256 =>
      nunatak.engine.chain_coin_loop.body sid x y.1 y.2.1 y.2.2)
    (fun i y => y.1.val.length = 96 * i ∧ (∀ d, bytes y.1.val ++ b64Bytes d = chainBytes (gs.take i ++ [d]) (coinsAfter g s gs (i - 1))) ∧
      (2 ≤ i → gf y.2 = pointOfChain g s gs (i - 2))) _ _ _ _ ?_ ?_ ?_
  · refine ⟨by rw [← bytes_length, h₀, List.length_append, b64Bytes_length]; exact congrArg (64 + ·) (fieldBytes_length _), fun d => ?_, fun h => by simp at h⟩
    rw [h₀, show gs.take (1#usize).val = [gs[0]] by
      rw [show (1#usize).val = 1 from rfl, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl]
    rfl
  · rintro i it it' ⟨inp, ρ⟩ h₁ hi en ⟨len, ch, -⟩
    obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by simp at h₁; omega⟩
    dsimp only at len ch
    unfold nunatak.engine.chain_coin_loop.body
    rw [en, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    step as ⟨d, ed, nd⟩
    have gd : bytes d.val = b64Bytes gs[i.val] := by
      rw [← slice_digest gs (by omega), ← hx, ← bytes_drop, ← bytes_take, ed, ea, ec, eb]; simp [List.slice]
    have nd' : d.val.length = 64 := by rw [← bytes_length, gd, b64Bytes_length]
    step with extend_spec inp d (by omega) as ⟨in₁, f₁⟩
    have c₁ : bytes in₁.val = chainBytes (gs.take (j + 2)) (coinsAfter g s gs j) := by
      rw [f₁, bytes_append, gd, ch, List.take_append_getElem, hj]; rfl
    have lt : (gs.take (j + 2)).length = (coinsAfter g s gs j).length + 1 := by simp [coinsAfter_length]; omega
    unfold nunatak.field.Gf256.Insts.NunatakFieldFieldU8.point
    step with G.later sid in₁.deref s _ _ (List.ne_nil_of_length_pos ((coinsAfter_length g s gs j).symm ▸ Nat.succ_pos j))
      ((coinsAfter_length g s gs j).trans_le (by omega)) lt hs
      (by rw [deref_val, c₁]) as ⟨r, hr⟩
    step as ⟨s₂, back, e₂, eb₂⟩
    have n₂ : s₂.val.length = 32 := by rw [e₂]; simp
    step with Gf.gf_to_bytes_spec r s₂ n₂ as ⟨s₃, e₃⟩
    have n₃ : s₃.val.length = 32 := by rw [← bytes_length, e₃]; simp [le]
    step as ⟨s₄, e₄⟩
    have v : s₄.val = s₃.val := by rw [e₄, to_slice_val, eb₂]; simp [Array.from_slice, n₃]
    step with extend_spec in₁ s₄ (by rw [f₁, v, List.length_append]; omega) as ⟨in₂, f₂⟩
    refine .inl ⟨_, rfl, by rw [f₂, f₁, v]; simp only [List.length_append]; omega, fun d => ?_, fun _ => ?_⟩
    · rw [f₂, bytes_append, c₁, v, e₃, ← Gf.gfCode_gf, hr, hj]
      exact (chainBytes_snoc _ _ lt _ d).symm
    · rw [hj]; exact hr
  · rintro it it' ⟨inp, ρ⟩ en ⟨-, -, h⟩
    unfold nunatak.engine.chain_coin_loop.body
    rw [en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, fun k0 => ?_⟩
    rw [show max (1#usize).val count.val = k + 1 by simp [hc]] at h
    exact h (by omega)
/-- The coin that follows the digests gs: the oracle after one digest, and else the chain's last point. -/
theorem chain_coin_spec (G : Answers tr p g) (sid) (hs : bytes sid.val = b64Bytes s) (x : Slice U8) {gs : List B64} {k : ℕ}
    (hx : bytes x.val = gs.flatMap b64Bytes) (hk : gs.length = k + 1) (small : k ≤ 5) :
    nunatak.engine.chain_coin sid x ⦃ c => if k = 0 then ∃ d, c = .Oracle sid d ∧ [toB64 (bytes d.val)] = gs
      else ∃ ρ, c = .Point ρ ∧ gf ρ = pointOfChain g s gs (k - 1) ⦄ := by
  have n : x.val.length = 64 * (k + 1) := by rw [← bytes_length, hx, digests_length, hk]
  have m := usize_big
  unfold nunatak.engine.chain_coin
  step as ⟨s₀, back, e₀, eb⟩
  have n₀ : s₀.val.length = 64 := by rw [e₀]; simp
  step as ⟨s₁, e₁, n₁⟩
  step as ⟨s₂, e₂⟩
  have g₀ : bytes (back s₂).val = b64Bytes gs[0] := by
    have := slice_digest gs (i := 0) (by omega)
    rw [← hx, ← bytes_drop, ← bytes_take] at this
    rw [← this, eb, e₂]; simp [Array.from_slice, e₁, List.slice, n]
  step as ⟨count, ec⟩
  have hc : count.val = k + 1 := by rw [ec]; simp [n]
  have one : gs.take 1 = [gs[0]] := by rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  split
  · rename_i e
    obtain rfl : k = 0 := by have := congrArg UScalar.val e; simp at this; omega
    refine (WP.spec_ok _).2 ((if_pos rfl).mpr ⟨_, rfl, ?_⟩)
    rw [g₀, toB64_b64Bytes, ← one, List.take_of_length_le (by omega)]
  rename_i e
  have k0 : k ≠ 0 := by rintro rfl; exact e (UScalar.eq_of_val_eq (by simpa using hc))
  step as ⟨i₁, e₃⟩
  step as ⟨s₃, e₄⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i₁) s₃ (by rw [e₄]; simp; omega) as ⟨in₁, f₁⟩
  step as ⟨s₄, e₅⟩
  step with G.head sid s₄ s gs[0] hs (by rw [e₅, to_slice_val, g₀]) as ⟨head, hh⟩
  step as ⟨s₅, e₆⟩
  step with extend_spec in₁ s₅ (by rw [f₁, e₄, e₆]; simp; omega) as ⟨in₂, f₂⟩
  step as ⟨z, hz⟩
  step with chain_loop G sid hs x hx hk small count hc in₂ z (by
    rw [one, f₂, f₁, e₄, e₆, with_capacity_val, List.nil_append, to_slice_val, to_slice_val, bytes_append, g₀, hh]
    rfl) as ⟨in₃, ρ, hρ⟩
  step
  rw [if_neg k0]
  exact ⟨ρ, rfl, hρ k0⟩

end Refine.Nunatak.Engine
