import Fips204.Proof.Sample
import Fips204.Proof.Rounding
import Fips204.Proof.RoundTrip
import Fips204.Proof.Products
/-! # KeyGen gives paired keys, and Verify accepts what Sign gives -/
namespace Fips204
variable {p : Params} {X : Xof} {b : Bound} {n : ℕ}

theorem modq_centre (v : Vector Rq n) : modq (centre v) = v := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [modq, centre, toRq, Vector.getElem_map, cast_modpm]
theorem split_t (t : Vector Rq n) : t = add (modq ((t.map (·.map fun r => (power2Round r).1)).map (·.map (· * 2 ^ d))))
    (modq (t.map (·.map fun r => (power2Round r).2))) := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  have : (t[i][j].val : ℤ) = (power2Round t[i][j]).1 * 2 ^ 13 + (power2Round t[i][j]).2 := (power2Round_spec t[i][j]).1
  simp only [add, modq, toRq, Vector.getElem_map, Vector.getElem_zipWith]
  rw [← Int.cast_add, d, ← this, Int.cast_natCast, ZMod.natCast_zmod_val]
theorem hints (hp : Stock p) (w cs2 ct0 : Vector Rq n) (h1 : norm ((sub w cs2).map (·.map (lowBits p))) < p.gamma2 - p.beta)
    (h2 : norm (centre ct0) < p.gamma2) (h3 : ∀ i (hi : i < n) (j : Fin 256), ∃ x : ℤ, x.natAbs ≤ p.beta ∧ cs2[i].get j = x) :
    Vector.zipWith (Vector.zipWith (useHint p)) (Vector.zipWith (Vector.zipWith (makeHint p)) (neg ct0) (add (sub w cs2) ct0))
      (add (sub w cs2) ct0) = w.map (·.map (highBits p)) := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  have a1 := (norm_lt _ (by omega)).1 h1 ⟨i, hi⟩ ⟨j, hj⟩
  have a2 := (norm_lt _ (by omega)).1 h2 ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨x, hx, e⟩ := h3 i hi ⟨j, hj⟩
  replace e : cs2[i][j] = x := e
  simp only [add, sub, neg, centre, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_zipWith, e] at a1 a2 ⊢
  have m := use_make hp (w[i][j] - x + ct0[i][j]) (-modpm ct0[i][j].val q) (by rwa [Int.natAbs_neg])
  rw [Int.cast_neg, cast_modpm] at m
  rw [m, add_neg_cancel_right, ← high_add hp _ x (by omega), sub_add_cancel]
theorem every_small {m : ℕ} {f : Fin m → Bytes} {v : Vector R m} (e : every (fun r => rejBoundedPoly p X b (f r)) = some v) : norm v ≤ p.eta :=
  (norm_le _ _).2 fun i j => rejBoundedPoly_small ((every_eq_some _ _).1 e i) j
theorem part_h (x : Bytes) {i m k : ℕ} (h : i + m ≤ k) : (part (X.h x k) i m).length = m := by
  rw [part, List.length_take, List.length_drop, h_length]; omega
theorem paired (hp : Stock p) {xi pk sk : Bytes} (e : keyGenInternal p X b xi = some (pk, sk)) : Paired p X b pk sk := by
  obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨s1, s2⟩, hS, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨s1', e1, hS⟩ := Option.bind_eq_some_iff.1 hS
  obtain ⟨s2', e2, hS⟩ := Option.bind_eq_some_iff.1 hS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hS)
  obtain ⟨hpk, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  unfold Paired
  rw [skDecode_skEncode hp _ ⟨part_h _ (by omega), part_h _ (by omega), h_length _ _⟩ (every_small e1) (every_small e2) fun i j => by
    simp only [Fin.getElem_fin, Vector.getElem_map]; exact (power2Round_spec _).2.2.2]
  exact ⟨A, hA, every_small e1, every_small e2, rfl, hpk.symm, congrArg (X.h · 64) hpk⟩
theorem accepts (hp : Stock p) {pk sk M rnd s : Bytes} (hl : sk.length = p.skLen) (h : Paired p X b pk sk)
    (e : signMu p X b sk M rnd = some s) : verifyMu p X b pk M s = some true := by
  obtain ⟨A, hA, -, n2, e0, epk, -⟩ := h
  replace hA : expandA p X b (skDecode p sk).rho = some A := hA
  obtain ⟨A', hA', e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl : A = A' := Option.some.inj (hA.symm.trans hA')
  obtain ⟨⟨ct, z, h⟩, ea, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj e
  obtain ⟨u, -, ea, -⟩ := (attempts_eq_some _ _ _ _).1 ea
  obtain ⟨a, ec, ea⟩ := Option.bind_eq_some_iff.1 ea
  have tau : p.tau ≤ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  have lr : (skDecode p sk).rho.length = 32 := by
    simp only [skDecode, part, List.drop_zero, List.length_take, hl, Params.skLen]; omega
  dsimp only at ea
  split_ifs at ea with c1 c2
  · cases ea
  · cases ea
  obtain ⟨ect, ez, eh⟩ : _ ∧ _ ∧ _ := by simpa only [pure, Option.some.injEq, Prod.mk.injEq] using ea
  rw [not_or, not_le, not_le] at c1
  rw [not_or, not_le, not_lt] at c2
  obtain ⟨p1, p2⟩ := pk_trip (p := p) _ _ lr fun i j => by
    rw [show ∀ t : Vector Rq p.k, (t.map (·.map fun r => (power2Round r).1))[i][j] = (power2Round t[i][j]).1 from fun t => by simp]
    exact ⟨(power2Round_spec _).2.1, (power2Round_spec _).2.2.1⟩
  rw [← epk] at p1 p2
  obtain ⟨g1, g2⟩ := sig_trip hp ct (centre z) h (ect ▸ h_length _ _) (ez ▸ lt_of_lt_of_le c1.1 (Nat.sub_le _ _)) (eh ▸ c2.2)
  replace ec : sampleInBall p X b ct = some a := ect ▸ ec
  have hT := split_t (add ((matrixVectorNTT A ((modq (skDecode p sk).s1).map ntt)).map intt) (modq (skDecode p sk).s2))
  rw [← e0] at hT
  simp only [verifyMu, p1, p2, g1, g2, ne_eq, not_true, or_self, if_false, hA, ec, Option.bind_eq_bind, Option.bind_some,
    modq_centre]
  rw [← ez, ← eh, approx _ _ _ _ _ _ _ hT, hints hp _ _ _ c1.2 c2.1 fun i hi j => by
    simpa only [(sampleInBall_weight tau ec).2, Params.beta] using short a _ _ n2 i hi j]
  simp only [pure, c1.1, ect, and_self, decide_true]
end Fips204

