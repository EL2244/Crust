import Fips204.Witness.Run.Digest65
import Fips204.Proof.OnMessages
/-! # A collision of the pre-hash function forges on messages -/
noncomputable section
namespace Fips204.Witness
open Common Twin Classical Common.Threshold.Witness

theorem digested_signed : ∃ pk sk s, keyGenInternal ml65 real .least sign65.seed = some (pk, sk) ∧
    signInternal ml65 real .least sk digested (.replicate 32 0) = some s ∧ verifyInternal ml65 real .least pk digested s = some true := by
  have hp : Stock ml65 := .inr (.inl rfl)
  have h := digest65_check
  rw [now_eq] at h
  obtain ⟨A, pk, sk, e, hA, h⟩ := key_spec hp h
  rw [Bool.and_eq_true, len_eq, hash_eq] at h
  obtain ⟨s, es, -⟩ := sign_spec hp hA h.2
  have es : signInternal ml65 real bnd sk digested (.replicate 32 0) = some s := by rw [signInternal, skDecode]; exact es
  have v : verifyInternal ml65 real bnd pk digested s = some true := by
    obtain ⟨-, -, -, -, -, -, t⟩ := paired hp e
    rw [signInternal, t] at es
    rw [verifyInternal]
    exact accepts hp (Nat.eq_of_beq_eq_true h.1) (paired hp e) es
  exact ⟨pk, sk, s, keyGenInternal_keeps _ _ _ le_least _ e, signInternal_keeps _ _ _ _ _ le_least _ es,
    verifyInternal_keeps _ _ _ _ _ le_least _ v⟩

/-- The ends of a run of reuse. -/
theorem mem_run {PH X b full x x' r} : r ∈ (Env.closed.law (messageRun PH X b (Fixed.standardAt X b full).keygen (reuse x x'))).support ↔
    ∃ xi rnd : Fin 32 → Fin 256, let k := (keyGenInternal ml65 X b (List.ofFn xi)).getD ([], [])
      let s := if 255 < (x'.digest PH).1.length then none else (x'.digest PH).sign X b k.2 (List.ofFn rnd)
      r = (k.1, (x, s.getD []), [(x', s)]) := by
  have e : messageRun PH X b (Fixed.standardAt X b full).keygen (reuse x x') = .draw (unif (Fin 32 → Fin 256)) fun xi =>
      let k := (keyGenInternal ml65 X b (List.ofFn xi)).getD ([], [])
      (fun r => (k.1, (x, r.1.getD []), [(x', r.1)])) <$> outerHost (V := fun _ : Empty => Unit) X b k.2 (.inr (x'.digest PH)) [] := by
    refine congrArg (Prog.draw _) (funext fun xi => ?_)
    show ((reuse x x' _).serve _ [] >>= fun r => pure (_, r)) = _
    rw [reuse, serve_map]; erw [serve_call]
    rw [bind_pure_comp, Functor.map_map]; exact Functor.map_map ..
  have all (a : Fin 32 → Fin 256) : a ∈ (unif (Fin 32 → Fin 256)).support := PMF.mem_support_uniformOfFintype _
  rw [e, Env.closed, Common.Env.law_fixed, fixed, PMF.mem_support_bind_iff]
  refine exists_congr fun xi => (and_iff_right (all xi)).trans ?_
  dsimp only [outerHost]
  split_ifs
  · exact (PMF.mem_support_pure_iff ..).trans ⟨fun h => ⟨xi, h⟩, fun ⟨_, h⟩ => h⟩
  · exact (PMF.mem_support_bind_iff ..).trans (exists_congr fun a => (and_iff_right (all a)).trans (PMF.mem_support_pure_iff ..))

theorem collisionForges : CollisionForges := by
  refine ⟨fun PH x x' X b strong full c => ?_, ([], .inr (1, 10 :: .replicate 31 0 ++ [0])), ([], .inr (1, 10 :: .replicate 31 0)),
    ⟨_, _, _, _, rfl, rfl, by decide, by decide⟩, fun strong => ?_⟩
  · rw [← external.2.2.1, outerFixed]; erw [outer_hashing]; rw [Env.Pr, Env.law_map]
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl ?_)
    rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨r, hr, w⟩
    obtain ⟨xi, rnd, rfl⟩ := mem_run.1 hr
    have d : x'.digest PH = x.digest PH := by
      obtain ⟨ctx, n, M, M', rfl, rfl, -, e⟩ := c
      simp only [Outer.digest, e]
    obtain ⟨v, n⟩ := of_eq_true w
    generalize (if 255 < (x'.digest PH).1.length then none else (x'.digest PH).sign X b _ (List.ofFn rnd)) = s at v n
    cases strong
    · exact n (List.mem_singleton.2 d.symm)
    · cases s with
      | some s => exact n (List.mem_singleton.2 (Prod.ext d.symm rfl))
      | none =>
        by_cases l : 255 < (x.digest PH).1.length
        · exact verifies_long l v
        · exact empty_fails ((verifies_short l).1 v)
  · obtain ⟨pk, sk, s, hk, hs, hv⟩ := digested_signed
    rw [messageFixed, Env.Pr, Env.law_map]
    refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
    have hx : List.ofFn (fun i : Fin 32 => sign65.seed.getD i 0) = sign65.seed := by decide
    have hr : List.ofFn (fun _ : Fin 32 => (0 : Fin 256)) = .replicate 32 0 := by decide
    have l : ¬ 255 < ([] : Bytes).length := by decide
    refine ⟨(pk, (([], .inr (1, 10 :: .replicate 31 0 ++ [0])), s), [(([], .inr (1, 10 :: .replicate 31 0)), some s)]),
      mem_run.2 ⟨fun i => sign65.seed.getD i 0, fun _ => 0, ?_⟩, eq_true ⟨?_, ?_⟩⟩
    · intro k t
      have ek : k = (pk, sk) := by simp only [k, hx, hk, Option.getD_some]
      have et : t = some s := by
        refine (if_neg l).trans ((sign_short l).trans ?_)
        rw [ek, hr]; exact hs
      rw [ek, et]; rfl
    · exact (verifies_short l).2 hv
    · cases strong
      · exact fun m => absurd (List.mem_singleton.1 m) (by dsimp only; decide)
      · exact fun m => absurd (congrArg Prod.fst (List.mem_singleton.1 m)) (by dsimp only; decide)
end Fips204.Witness
