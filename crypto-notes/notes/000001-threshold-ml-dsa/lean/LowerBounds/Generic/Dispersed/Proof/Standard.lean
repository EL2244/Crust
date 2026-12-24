import LowerBounds.Generic.Dispersed.Statement.Keys
import LowerBounds.Generic.Proof.Assemble
import Fips204.Proof.Canonical
import Fips204.Proof.Interface
/-! # The standard fits: one signature from two values of `rnd` gives a collision, and zero bytes are refused -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Common LowerBounds.Exact Fips204

variable {X : Xof} {b : Bound}

/-- `c s₁` for the challenge `a`. -/
def times (sk : Bytes) (a : Fips204.R) : Vector Rq ml65.l :=
  (scalarVectorNTT (ntt (toRq a)) ((Fips204.modq (skDecode ml65 sk).s1).map ntt)).map intt

/-- A signature shows its commitment hash and the response of one pass. -/
theorem signed_parts {sk mu rnd s : Bytes} (e : Fips204.signMu ml65 X b sk mu rnd = some s) :
    ∃ u < b.tries, ∃ ct a h, Fips204.sampleInBall ml65 X b ct = some a ∧ sigDecode ml65 s = (ct, centre (Fips204.add
      (Fips204.modq (expandMask ml65 X (X.h ((skDecode ml65 sk).K ++ rnd ++ mu) 64) (5 * u))) (times sk a)), some h) := by
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, h⟩, ea, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj e
  obtain ⟨u, hu, ea, -⟩ := (attempts_eq_some _ _ _ _).1 ea
  obtain ⟨a, ec, ea⟩ := Option.bind_eq_some_iff.1 ea
  dsimp only at ea
  split_ifs at ea with c1 c2
  · cases ea
  · cases ea
  obtain ⟨ect, ez, eh⟩ : _ ∧ _ ∧ _ := by simpa only [pure, Option.some.injEq, Prod.mk.injEq] using ea
  rw [not_or, not_le, not_le] at c1
  rw [not_or, not_le, not_lt] at c2
  obtain ⟨-, g2⟩ := sig_trip (.inr (.inl rfl)) ct (centre z) h (ect ▸ h_length _ _)
    (ez ▸ lt_of_lt_of_le c1.1 (Nat.sub_le _ _)) (eh ▸ c2.2)
  refine ⟨u, hu, ct, a, h, ect ▸ ec, ?_⟩
  rw [g2, ← ez, Nat.zero_add, Nat.mul_comm]
  rfl

/-- Equal responses under one challenge come from equal first blocks of ExpandMask. -/
theorem mask_eq {r r' : Bytes} {u u' : ℕ} {v : Vector Rq ml65.l}
    (e : centre (Fips204.add (Fips204.modq (expandMask ml65 X r u)) v) =
      centre (Fips204.add (Fips204.modq (expandMask ml65 X r' u')) v)) :
    X.h (r ++ integerToBytes u 2) 64 = X.h (r' ++ integerToBytes u' 2) 64 := by
  have e1 := congrArg Fips204.modq e
  rw [modq_centre, modq_centre] at e1
  have w : bitlen (2 ^ 19 - 1 + 2 ^ 19) = 20 := bitlens.2.2.2.2.2.1
  have w' : bitlen (2 ^ 19 - 1) = 19 := bitlens.2.2.2.1
  have e2 : bitUnpack (X.h (r ++ integerToBytes u 2) 640) (2 ^ 19 - 1) (2 ^ 19) =
      bitUnpack (X.h (r' ++ integerToBytes u' 2) 640) (2 ^ 19 - 1) (2 ^ 19) := by
    refine Vector.ext fun j hj => ?_
    have := congrArg (fun x : Vector Rq ml65.l => x[0][j]) e1
    simp only [Fips204.add, Fips204.modq, toRq, expandMask, Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_ofFn,
      add_left_inj, w', Nat.add_zero, show 32 * (1 + 19) = 640 from rfl] at this
    have g := fun x => bitUnpack_get x (2 ^ 19 - 1) (2 ^ 19) ⟨j, hj⟩
    simp only [Fin.getElem_fin, w] at g
    rw [g, g] at this ⊢
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
    have h1 := Nat.mod_lt (Pack.number (X.h (r ++ integerToBytes u 2) 640) / 2 ^ (20 * j)) (show 0 < 2 ^ 20 by norm_num)
    have h2 := Nat.mod_lt (Pack.number (X.h (r' ++ integerToBytes u' 2) 640) / 2 ^ (20 * j)) (show 0 < 2 ^ 20 by norm_num)
    simp only [q] at this
    omega
  have e3 := congrArg (bitPack · (2 ^ 19 - 1) (2 ^ 19)) e2
  rw [pack_bitUnpack _ _ _ (by rw [h_length, w]), pack_bitUnpack _ _ _ (by rw [h_length, w])] at e3
  rw [← h_take _ (show 64 ≤ 640 by norm_num), e3, h_take _ (by norm_num)]

theorem zero_response : ¬ Fips204.norm (sigDecode ml65 (List.replicate 3309 0)).2.1 < ml65.gamma1 - ml65.beta := fun h => by
  have := (norm_lt _ (by decide)).1 h ⟨0, by decide⟩ ⟨0, by decide⟩
  have g := bitUnpack_get (Fips204.part (List.replicate 3309 0) (ml65.lambda / 4 + 32 * (1 + bitlen (ml65.gamma1 - 1)) * 0)
    (32 * (1 + bitlen (ml65.gamma1 - 1)))) (ml65.gamma1 - 1) ml65.gamma1 ⟨0, by decide⟩
  have z : ∀ m i n, Pack.number (Fips204.part (List.replicate m (0 : Fin 256)) i n) = 0 := fun m i n => by
    simp [Pack.number, Fips204.part, List.drop_replicate, List.take_replicate, List.map_replicate]
  simp only [sigDecode, Fin.getElem_fin, Vector.getElem_ofFn] at this g
  rw [g, z] at this
  simp [Params.beta] at this

theorem zero_refused (pk mu : Bytes) : verifyMu ml65 X b pk mu (List.replicate 3309 0) ≠ some true := fun e => by
  have hz := zero_response
  rw [verifyMu_eq] at e
  split_ifs at e
  · cases e
  rcases hs : sigDecode ml65 (List.replicate 3309 0) with ⟨ct, z, _ | h⟩
  · rw [hs] at e; cases e
  · rw [hs] at e hz
    obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact hz (of_decide_eq_true (Option.some.inj e)).1

theorem empty_key (mu σ : Bytes) : verifyMu ml65 X b [] mu σ = some false := by
  rw [verifyMu_eq, if_pos (.inl (by decide))]

theorem standardFits : StandardFits := by
  intro X b
  refine ⟨⟨standard_hedged X b, fun pk msg σ => ?_, fun sk c c' mu σ hc e e' => ?_⟩, fun pk mu => zero_refused pk.1 mu⟩
  · show pure (verifyInternal ml65 X b pk.1 msg σ = some true) = pure (verifyMu ml65 X b pk.1 _ σ = some true)
    by_cases h : pk.1 = []
    · simp only [verifyInternal, h]
      exact congrArg (fun v => pure (v = some true)) ((empty_key _ σ).trans (empty_key _ σ).symm)
    · simp only [verifyInternal, standard, if_neg h]
  · obtain ⟨u, hu, ct, a, h, ec, ed⟩ := signed_parts e
    obtain ⟨u', hu', ct', a', h', ec', ed'⟩ := signed_parts e'
    rw [ed, Prod.mk.injEq, Prod.mk.injEq] at ed'
    obtain ⟨rfl, ez, -⟩ := ed'
    obtain rfl : a = a' := Option.some.inj (ec.symm.trans ec')
    by_cases hr : X.h ((skDecode ml65 sk).K ++ List.ofFn c ++ mu) 64 = X.h ((skDecode ml65 sk).K ++ List.ofFn c' ++ mu) 64
    · refine ⟨_, List.mem_append_left _ List.mem_cons_self, _, List.mem_append_right _ List.mem_cons_self, fun h => hc ?_, hr⟩
      exact List.ofFn_injective (List.append_cancel_left (List.append_cancel_right h))
    · refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)), _,
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨u', List.mem_range.2 hu', rfl⟩)),
        fun h => hr (List.append_inj_left h (by rw [h_length, h_length])), mask_eq ez⟩

end LowerBounds.Generic.Dispersed
