import Refine.Nunatak.Proof.Dealer.Tags
import Refine.Nunatak.Proof.Dealer.Forms
import Refine.Nunatak.Proof.Dealer.Levels
/-! # The dealer pads its parts and MACs them -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

variable [nunatak.Ext] {rq : Request} {s : Sid} {A : Mat} {seedA seedB seed : Seeds} {g : Oracle}
theorem read_length (f : ℕ → Fin 256) (i n : ℕ) : (Mldsa.read f i n).length = n := by simp [Mldsa.read]
theorem seal_one {k sid} (K : Keyed k sid s seed) (G : SealsOne rq.plan (seed s).linkMac g) (ok : rq.plan.Ok) (l x : Slice U8)
    (hl : bytes l.val = lab "dealer") (hx : x.val.length = oneLen rq.plan) {one : PartOne gfField etaMac}
    (h : oneOf rq.plan (bytes x.val) = one.restrict rq) : nunatak.engine.seal k sid l 0#u32 x ⦃ y =>
      let one' := (one + (seed s).padOne).restrict rq
      oneOf rq.plan (bytes y.val) = one' ∧ (bytes y.val).drop (oneLen rq.plan) = b32Bytes (g (.mac (seed s).linkMac (.one one'))) ⦄ := by
  have lt := twoLen_lt ok
  refine WP.spec_mono (seal_spec K l 0#u32 x (K.seed.pads s k sid l _ rfl K.named hl rfl)
    (fun z => b32Bytes (g (.mac (seed s).linkMac (.one (oneOf rq.plan z))))) (by omega) fun k' y e n => ?_) ?_
  · exact G k' l y e hl (n.trans hx)
  · rintro y ⟨f, P, e⟩
    have n : (xorWith (bytes x.val) (Mldsa.read f 0 x.val.length)).length = oneLen rq.plan := by
      rw [xorWith_length (by simp [read_length]), bytes_length, hx]
    have v : oneOf rq.plan (xorWith (bytes x.val) (Mldsa.read f 0 x.val.length)) = (one + (seed s).padOne).restrict rq := by
      rw [oneOf_xor (by simpa) (by rw [read_length, hx]), h, hx, ← (P rq ok).1, restrict_add_one]
    rw [e]
    exact ⟨(oneOf_append n).trans v, by rw [List.drop_left' n, v]⟩
theorem seal_two {k sid} (K : Keyed k sid s seed) (G : SealsTwo rq.plan (seed s).linkMac g) (ok : rq.plan.Ok) (l x : Slice U8)
    (hl : bytes l.val = lab "dealer") (hx : x.val.length = twoLen rq.plan) {two : PartTwo gfField etaMac}
    (h : twoOf rq.plan (bytes x.val) = two.restrict rq) : nunatak.engine.seal k sid l 0#u32 x ⦃ y =>
      let two' := (two + (seed s).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq
      twoOf rq.plan (bytes y.val) = two' ∧ (bytes y.val).drop (twoLen rq.plan) = b32Bytes (g (.mac (seed s).linkMac (.two two'))) ⦄ := by
  have lt := twoLen_lt ok
  refine WP.spec_mono (seal_spec K l 0#u32 x (K.seed.pads s k sid l _ rfl K.named hl rfl)
    (fun z => b32Bytes (g (.mac (seed s).linkMac (.two (twoOf rq.plan z))))) (by omega) fun k' y e n => ?_) ?_
  · exact G k' l y e hl (n.trans hx)
  · rintro y ⟨f, P, e⟩
    have n : (xorWith (bytes x.val) (Mldsa.read f 0 x.val.length)).length = twoLen rq.plan := by
      rw [xorWith_length (by simp [read_length]), bytes_length, hx]
    have v : twoOf rq.plan (xorWith (bytes x.val) (Mldsa.read f 0 x.val.length)) =
        (two + (seed s).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq := by
      rw [twoOf_xor (by simpa) (by rw [read_length, hx]), h, hx, ← (P rq ok).2, restrict_add_two]
    rw [e]
    exact ⟨(twoOf_append n).trans v, by rw [List.drop_left' n, v]⟩
/-- The final pair and the tags on coins as bytes. -/
abbrev finalBytes (x : FinalPair gfField) (t : Fin 5 → GF) : Bytes :=
  fieldBytes x.1 ++ fieldBytes x.2 ++ (List.ofFn t).flatMap fieldBytes
theorem finalBytes_length (x t) : (finalBytes x t).length = 224 := by
  have a := fieldBytes_length x.1; have b := fieldBytes_length x.2
  simp [List.ofFn_succ, fieldBytes_length, a, b]
theorem sealed_spec {d keys keyA keyB} (D : IsDeal A rq s seedA seedB d)
    (G : SealsOne rq.plan (seedA s).linkMac g ∧ SealsTwo rq.plan (seedB s).linkMac g) (ok : rq.plan.Ok)
    (hm : IsMat keys.a A) (a : HoldsSeed keys rq.plan.roles 0 keyA seedA) (b : HoldsSeed keys rq.plan.roles 1 keyB seedB)
    (first dealt second : Slice U8) {gs : List B64} {lv : ℕ → LevelVals gfField} {x₁ x₂ t₁ t₂ h}
    (hg : gs.length = 6) (h₁ : bytes first.val = gs.flatMap b64Bytes ++ finalBytes x₂ t₂)
    (h₂ : bytes second.val = levelsBytes (dealerSlots rq.plan) lv 5 ++ finalBytes x₁ t₁)
    (hv : ∀ i < 5, ∀ j : Fin 128, Check.count (dealerSlots rq.plan) i ≤ j.val → lv i j = 0)
    (hd : dealt.val.length = dealtLen rq.plan ∧ dealtOf rq.plan (bytes dealt.val) = h) :
    nunatak.engine.Deal.sealed d keys first dealt second ⦃ y =>
      let tags₁ := signingTags A rq s seedA seedB 0 keyA
      let tags₂ := signingTags A rq s seedB seedA 1 keyB
      let one : PartOne gfField etaMac := (fun i => gs.getD i 0, x₂, t₂, fun k => encodeTag (tags₁.1 k), fun a => encodeAttempt (tags₁.2 a))
      let two : PartTwo gfField etaMac := (h, fun i => lv i, x₁, t₁, fun k => encodeTag (tags₂.1 k), fun a => encodeAttempt (tags₂.2 a))
      let one' := (one + (seedA s).padOne).restrict rq
      let two' := (two + (seedB s).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq
      (oneOf rq.plan (bytes y.1.val) = one' ∧
        (bytes y.1.val).drop (oneLen rq.plan) = b32Bytes (g (.mac (seedA s).linkMac (.one one')))) ∧
      twoOf rq.plan (bytes y.2.val) = two' ∧
        (bytes y.2.val).drop (twoLen rq.plan) = b32Bytes (g (.mac (seedB s).linkMac (.two two'))) ⦄ := by
  have lt := twoLen_lt ok
  have n₁ : first.val.length = 608 := by rw [← bytes_length, h₁, List.length_append, digests_length, hg, finalBytes_length]
  have n₂ : second.val.length = levelsLen rq.plan + 224 := by
    rw [← bytes_length, h₂, List.length_append, levelsBytes_length, offset_five, finalBytes_length]; rfl
  have m : 2 ^ 21 ≤ Usize.max := by scalar_tac
  unfold oneLen twoLen at lt
  unfold nunatak.engine.Deal.sealed
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, bind_tc_ok]
  step with signing_tags_spec keys 0 true rfl D.plan ok D.keys.1.named hm a b as ⟨v, l₁, e₁⟩
  have k := ok.2.2.1
  unfold cap at k
  step with joined_spec first v.val.deref (by rw [deref_val]; omega) as ⟨y₁, f₁⟩
  step with joined_spec dealt second (by omega) as ⟨z, f₂⟩
  step with signing_tags_spec keys 1 false rfl D.plan ok D.keys.1.named hm b a as ⟨w, l₂, e₂⟩
  step with joined_spec z.deref w.val.deref (by rw [deref_val, deref_val, f₂, List.length_append]; omega) as ⟨y₂, f₃⟩
  rw [deref_val] at f₁
  rw [deref_val, deref_val] at f₃
  step as ⟨s₂, g₁⟩
  have o₁ : bytes y₁.val = gs.flatMap b64Bytes ++ finalBytes x₂ t₂ ++ bytes v.val.val := by simp [f₁, h₁]
  have o₂ : bytes y₂.val = bytes dealt.val ++ (levelsBytes (dealerSlots rq.plan) lv 5 ++ finalBytes x₁ t₁) ++ bytes w.val.val := by
    simp [f₃, f₂, h₂]
  step with seal_one D.keys.1 G.1 ok s₂ y₁.deref (by rw [g₁]; decide) (by rw [deref_val, f₁, List.length_append, oneLen]; omega)
    (one := (fun i => gs.getD i 0, x₂, t₂, fun k => encodeTag ((signingTags A rq s seedA seedB 0 keyA).1 k),
      fun a => encodeAttempt ((signingTags A rq s seedA seedB 0 keyA).2 a)))
    (by rw [deref_val, o₁]; refine (oneOf_parts _ gs hg x₂.1 x₂.2 t₂ _).trans ?_; rw [e₁]; rfl) as ⟨u₁, a₁, a₂⟩
  step as ⟨s₄, g₂⟩
  step with seal_two D.keys.2 G.2 ok s₄ y₂.deref (by rw [g₂]; decide) (by rw [deref_val, f₃, f₂, List.length_append, List.length_append, twoLen]; omega)
    (two := (h, fun i => lv i, x₁, t₁, fun k => encodeTag ((signingTags A rq s seedB seedA 1 keyB).1 k),
      fun a => encodeAttempt ((signingTags A rq s seedB seedA 1 keyB).2 a))) (by
      rw [deref_val, ← twoOf_restrict, o₂]
      refine (congrArg (PartTwo.restrict rq) (twoOf_parts _ _ (by simpa using hd.1) lv hv x₁.1 x₁.2 t₁ _)).trans ?_
      rw [e₂, hd.2]
      simp only [PartTwo.restrict, Prod.mk.injEq, true_and]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun a => ?_)))
      dsimp only
      split <;> rfl) as ⟨u₂, b₁, b₂⟩
  exact ⟨a₁, a₂, b₁, b₂⟩

end Refine.Nunatak.Engine
