import Refine.Serac.Proof.Honest.Weighed
/-! # The second kind releases -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg slotE bar)
open Refine.SeedEngine.Batch (listed)
namespace Second
variable {g : key.Group} {S : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Common.Bytes} {h : ℕ → Holding} {v : Values} {k : Shown}

theorem wide (t : Team g S sh layer) (kind : g.profile.kind = .Second) : f g.profile + f g.profile < (members S).card := by
  rw [t.signers.1, t.row.second kind]; omega

/-- On a true top, each group lies on a polynomial with the value zero. -/
theorem top_lies (t : Team g S sh layer) (hs : Shared g S sh h v S) (e : k.top = v.top) (b i : ℕ) :
    InK g.profile S b (fun j => (topGroups (sh j) k (h j).a b).getD i 0) 0 := by
  by_cases hi : i < groups g.profile b
  swap
  · refine (Lies.const 0).congr (fun j hj => ?_) rfl
    rw [List.getD_eq_default]
    simpa [topGroups, bar, t.group hj, groups, places] using hi
  have one (a : ℕ) : InK g.profile S b (fun j => (places g.profile b)[256 * i + a]?.elim 0 (fun l =>
      lane (deg g.profile.cores) 24 ((h j).a.w.val[l / 1536]!).val (l % 1536) + (k.top.testBit l).toNat) * gen ^ a) 0 := by
    cases el : (places g.profile b)[256 * i + a]? with
    | none => exact (Lies.const 0).congr (fun j _ => by simp) rfl
    | some l =>
      obtain ⟨l1, l2⟩ := mem_places t.row (List.mem_of_getElem? el)
      have := hs.top l l1
      simp only [l2] at this
      refine ((Lies.add this (Lies.const ((k.top.testBit l).toNat : K))).mul_const (gen ^ a)).congr (fun j _ => rfl) ?_
      rw [e, CharTwo.add_self_eq_zero, zero_mul]
  refine (Lies.sum (range 256) fun a _ => one a).congr (fun j hj => ?_) (by simp)
  rw [List.getD_eq_getElem _ _ (by simpa [topGroups, bar, t.group hj, groups, places] using hi)]
  simp only [topGroups, bar, t.group hj, List.getElem_map, List.getElem_range, places]

theorem rest_get (hs : Shared g S sh h v S) (t : Team g S sh layer) (c) {j : ℕ} (hj : j ∈ members S) :
    (restAll g sh h c j).length = 1536 ∧ ∀ l < 1536, (restAll g sh h c j)[l]! =
      (restOf (sh j) c ((h j).x (l / block g.profile.cores)))[l % block g.profile.cores]! := by
  have := flat_get (block g.profile.cores) (fun s => restOf (sh j) c ((h j).x s)) (stages g.profile) fun s hs' => by
    simp only [restOf, NunatakCores.shifted, List.length_mapIdx, ((hs.fit j hj).2 s hs').1.points.1]
  rwa [show stages g.profile * block g.profile.cores = 1536 from t.row.cores.block_eq.1] at this

/-- The same on a true low part. -/
theorem low_lies (t : Team g S sh layer) (hs : Shared g S sh h v S) (e : k.low = List.ofFn fun i => (v.low k.c i).val) (i : ℕ) (hi : i < 140) :
    InF g.profile S (fun j => (lowGroups k (restAll g sh h k.c j)).getD i 0) 0 := by
  have len : k.low.length = 1536 := by rw [e, List.length_ofFn]
  have one (a : ℕ) (ha : a ∈ range (min 11 (1536 - 11 * i))) :
      InF g.profile S (fun j => inF ((restAll g sh h k.c j)[11 * i + a]! - (k.low[11 * i + a]! : ℕ)) * genF ^ a) 0 := by
    have lt : 11 * i + a < 6 * 256 := by have := mem_range.1 ha; omega
    have low : ((k.low[11 * i + a]! : ℕ) : Fq) = v.low k.c ⟨_, lt⟩ := by
      rw [getElem!_pos _ _ (by omega)]
      simp only [e, List.getElem_ofFn]
      exact ZMod.natCast_zmod_val _
    refine (((hs.low t k.c ⟨_, lt⟩).sub (Lies.const (v.low k.c ⟨_, lt⟩))).toF.mul_const (genF ^ a)).congr (fun j hj => ?_) ?_
    · rw [(rest_get hs t k.c hj).2 _ lt, low]
    · rw [sub_self, inF, map_zero, zero_mul]
  refine (Lies.sum _ one).congr (fun j hj => ?_) (by simp)
  have lr := (rest_get hs t k.c hj).1
  rw [List.getD_eq_getElem _ _ (by simpa [lowGroups] using hi)]
  simp only [lowGroups, List.getElem_map, List.getElem_range]
  rw [SeedEngine.Proof.Rings.fOf_eq]
  simp only [List.length_map, List.length_take, List.length_drop, List.length_zipWith, lr, len, min_self]
  refine sum_congr rfl fun a ha => ?_
  have lt := mem_range.1 ha
  rw [List.getD_eq_getElem _ _ (by simp [lr, len]; omega), getElem!_pos _ _ (by omega), getElem!_pos k.low _ (by omega)]
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_zipWith]
  rw [inF, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_zmod_val]

variable {σ : ℕ → Secrets} {vw : Common.Bytes} {terms : ℕ → List Four}
/-- The terms of a signer, from its wires. -/
theorem terms_at (t : Team g S sh layer) {j i : ℕ} (hj : j ∈ members S) (hi : i ≤ f g.profile) {rest point}
    (e : releaseTerms (sh j) S vw k (h j).a rest point (h j).κ (σ j) = some (terms j)) :
    let L (b : ℕ) := weight (pointE (deg g.profile.cores)) (slotE g.profile.cores b) S j
    (terms j)[i]! = (∑ b ∈ range (slots g.profile), L b * ((σ j).top b i *
        ∑ x ∈ range (groups g.profile b), (topGroups (sh j) k (h j).a b).getD x 0 * onTop g.profile vw b x) + L 0 * ((σ j).keys i).1,
      inF (weight pointQ 0 S j) * (((σ j).blinds i).1 * (∑ x ∈ range 140, (lowGroups k rest).getD x 0 * onLow g.profile vw x) + ((σ j).keys i).2.1),
      inSix (weight pointP 0 S j) * (((σ j).blinds i).2.1 * inSix (point - k.d) + ((σ j).keys i).2.2.1),
      L (h j).κ.slot.val * (((σ j).blinds i).2.2 * failing (deg g.profile.cores) (h j).κ k.d) + L 0 * ((σ j).keys i).2.2.2) := by
  intro L
  unfold releaseTerms at e
  obtain ⟨⟨top, low⟩, ew, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨w1, w2⟩ := weighed_some ew
  rw [← Option.some.inj e]
  simp only [t.group hj, t.me hj, atSlot] at w1 w2 ⊢
  rw [getElem!_pos _ i (by simp; omega), List.getElem_map, List.getElem_range, w2]
  refine Prod.ext ?_ (Prod.ext (mul_comm _ _) (Prod.ext (mul_comm _ _) ?_))
  · simp only [L]
    rw [mul_comm (_ : K) ((σ j).keys i).1]
    exact congrArg (· + _) (sum_congr rfl fun b hb => by rw [w1 b (mem_range.1 hb)]; ring)
  · simp only [L]; ring

/-- The third values toward a keeper add up to its key plus blind times the error of D. -/
theorem third_sum (t : Team g S sh layer) (kind : g.profile.kind = .Second) (hs : Shared g S sh h v S) {i : ℕ} (hi : i ≤ f g.profile)
    {key b : Six} (hk : InSix g.profile S (fun j => ((σ j).keys i).2.2.1) key) (hb : InSix g.profile S (fun j => ((σ j).blinds i).2.1) b)
    {rest : ℕ → List Fq}
    (e : ∀ j ∈ members S, releaseTerms (sh j) S vw k (h j).a (rest j) (pointOf g sh h k.c j) (h j).κ (σ j) = some (terms j)) :
    ∑ j ∈ members S, ((terms j)[i]!).2.2.1 = b * inSix (v.masked g.profile.scale.val k.c - k.d) + key := by
  have d := ((hs.masked (fun j hj => (t.own j hj).2.2) k.c).sub (Lies.const (k.d : Fp))).toSix
  rw [← rebuildSix ((Lies.mul hb d).add (Lies.mono hk (Nat.le_add_right ..) subset_rfl)) (wide t kind)]
  exact sum_congr rfl fun j hj => by rw [terms_at t hj hi (e j hj)]

/-- On true replies and a pass, the terms toward a keeper add up to its keys. -/
theorem terms_sum (t : Team g S sh layer) (kind : g.profile.kind = .Second) (hs : Shared g S sh h v S) (hk : Keyed g S v σ)
    (shows : v.Shows g.profile.scale.val k) (pass : v.failing k.d = 0) {i : ℕ} (hi : i ≤ f g.profile)
    (e : ∀ j ∈ members S, releaseTerms (sh j) S vw k (h j).a (restAll g sh h k.c j) (pointOf g sh h k.c j) (h j).κ (σ j) = some (terms j)) :
    ∑ j ∈ members S, (terms j)[i]! = (σ (listed S)[i]!).own := by
  obtain ⟨k1, k2, k3, k4, tops, b, b1, b2, b3⟩ := hk i hi
  have w := wide t kind
  have w' : f g.profile < (members S).card := by omega
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [Prod.fst_sum, sum_congr rfl fun j hj => congrArg (·.1) (terms_at t hj hi (e j hj))]
    simp only
    rw [sum_add_distrib, rebuildK t.row t.signers.2 k1 w', sum_comm, sum_eq_zero, zero_add]
    intro s hs'
    obtain ⟨β, hβ⟩ := tops s (mem_range.1 hs')
    have wire := Lies.sum (range (groups g.profile s)) fun x _ => Lies.mul_const (top_lies t hs shows.1 s x) (onTop g.profile vw s x)
    rw [rebuildK t.row t.signers.2 (Lies.mul hβ wire) w]
    simp
  · rw [Prod.snd_sum, Prod.fst_sum, sum_congr rfl fun j hj => congrArg (·.2.1) (terms_at t hj hi (e j hj))]
    have wire := Lies.sum (range 140) fun x hx => Lies.mul_const (low_lies t hs shows.2.1 x (mem_range.1 hx)) (onLow g.profile vw x)
    rw [rebuildF ((Lies.mul b1 wire).add (Lies.mono k2 (Nat.le_add_right ..) subset_rfl)) w]
    simp
  · rw [Prod.snd_sum, Prod.snd_sum, Prod.fst_sum, third_sum t kind hs hi k3 b2 e, shows.2.2, ZMod.natCast_zmod_val, sub_self, inSix, map_zero,
      mul_zero, zero_add]
  · rw [Prod.snd_sum, Prod.snd_sum, Prod.snd_sum, sum_congr rfl fun j hj => congrArg (·.2.2.2) (terms_at t hj hi (e j hj))]
    simp only
    rw [sum_add_distrib, rebuildK t.row t.signers.2 k4 w', sum_congr rfl fun j hj => by rw [(hs.kit j hj).2.2.2.2],
      rebuildK t.row t.signers.2 (Lies.mul b3 (hs.failing k.d)) w, pass, mul_zero, zero_add]

theorem terms_some {sh : key.Share} {layer S vw k a rest point κ σ msg} (e : releaseMessage sh layer S vw k a rest point κ σ = some msg) :
    releaseTerms sh S vw k a rest point κ σ = some ((releaseTerms sh S vw k a rest point κ σ).getD []) := by
  unfold releaseMessage at e
  obtain ⟨x, ew, -⟩ := Option.bind_eq_some_iff.1 e
  simp only [releaseTerms, ew, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
end Second

theorem releaseOpens_holds : ReleaseOpens := by
  intro g S sh layer h v vw k σ msg p t kind hs hk shows pass e
  have len := t.signers.length
  have two := t.row.second kind
  rw [← hs.responses t k.c]
  refine Rel.opensHonest_holds g S sh layer t kind vw k (fun j => (h j).a) (restAll g sh h k.c) (pointOf g sh h k.c) (fun j => (h j).κ) σ
    (fun j => (releaseTerms (sh j) S vw k (h j).a (restAll g sh h k.c j) (pointOf g sh h k.c j) (h j).κ (σ j)).getD []) msg
    (fun j hj => ⟨(hs.fit j hj).1, Second.terms_some (e j hj), e j hj⟩) fun i hi => ?_
  have first : (listed S)[0]! ∈ members S := listed_get (by omega)
  have at' : (keepers (sh (listed S)[0]!) S)[i]! = (listed S)[i]! := by
    rw [keepers, t.group first, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getElem!_eq_getElem?_getD]
  simp only [at']
  exact Second.terms_sum t kind hs hk shows pass (Nat.le_of_lt_succ hi) fun j hj => Second.terms_some (e j hj)

end Refine.Serac.Proof.Honest
