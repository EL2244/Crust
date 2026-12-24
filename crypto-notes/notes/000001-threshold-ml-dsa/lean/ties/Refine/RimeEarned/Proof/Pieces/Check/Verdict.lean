import Refine.RimeEarned.Proof.Pieces.Check.Words
/-! # Tallies that tile the sample, and line 7 -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {s : check.Sampled} {ρ : Row} {xs : List (ℕ → ℤ)}
/-- The tallies l cover the samples from a on and below e once each. -/
def Chain (φ : Fns) (z : Search) : ℕ → List Tally → ℕ → Prop
  | a, [], e => a = e
  | a, x :: l, e => x.s.label φ = z.label φ ∧ x.start = a ∧ a ≤ x.stop ∧ Chain φ z x.stop l e
theorem chain_tiles {z : Search} (l : List Tally) (a : ℕ) : Chain φ z a l z.g.ρ.nc ↔ z.Tiles φ a l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [Chain, Search.Tiles, ih]
theorem chain_snoc {z : Search} (l : List Tally) (x : Tally) (a e : ℕ) : Chain φ z a (l ++ [x]) e ↔
    ∃ b, Chain φ z a l b ∧ x.s.label φ = z.label φ ∧ x.start = b ∧ b ≤ x.stop ∧ x.stop = e := by
  induction l generalizing a with
  | nil => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by obtain rfl : a = _ := e; exact h⟩
  | cons y l ih => simp only [List.cons_append, Chain, ih, exists_and_left, and_assoc]
theorem follows_spec (u : check.Tally) (label : Array U8 64#usize) (a : U64) :
    check.follows u label a ⦃ b => b = true ↔ bytes u.label.val = bytes label.val ∧ u.from.val = a.val ∧ a.val ≤ u.to.val ⦄ := by
  unfold check.follows
  have e : bytes u.label.val = bytes label.val ↔ u.label = label := ⟨fun e => (Array.eq_iff _ _).2 (bytes_inj.1 e), fun e => by rw [e]⟩
  rw [array_eq, bind_tc_ok, e]
  split
  · next c =>
    have c : u.label = label := by simpa using c
    split
    · next d => simp [c, d]
    · next d => simpa using fun _ q => absurd (UScalar.eq_of_val_eq q) d
  · next c => simpa using fun q => absurd q (by simpa using c)
theorem tiled_spec {z : Search} (h : Checked s.row z.g.ρ) (hl : bytes s.label.val = z.label φ) (v : Slice check.Tally) {l : List Tally}
    (hv : List.Forall₂ (fun u t => bytes u.label.val = t.s.label φ ∧ u.from.val = t.start ∧ u.to.val = t.stop) v.val l) :
    check.Sampled.tiled s v ⦃ b => b = true ↔ z.Tiles φ 0 l ⦄ := by
  have ll := hv.length_eq
  unfold check.Sampled.tiled check.Sampled.tiled_loop
  refine spec_bind (Pₘ := fun r : check.Sampled × U64 × Bool => r.1 = s ∧ ∀ e, (r.2.2 = true ∧ r.2.1.val = e ↔ Chain φ z 0 l e)) ?_ ?_
  · refine index_loop _ (fun k (x : U64 × Bool) => ∀ e, (x.2 = true ∧ x.1.val = e ↔ Chain φ z 0 (l.take k) e)) _ _ _ _ (by simp)
      (fun e => by simp [Chain]) ?_ ?_
    · rintro i it it' ⟨a, f⟩ hi en h1
      have hi : i.val < v.val.length := by simpa using hi
      have hi' : i.val < l.length := ll ▸ hi
      obtain ⟨e1, e2, e3⟩ := hv.get hi hi'
      simp only [List.get_eq_getElem] at e1 e2 e3
      unfold check.Sampled.tiled_loop.body
      simp only [en, bind_tc_ok]
      step as ⟨t, ht⟩
      refine spec_bind (follows_spec t s.label a) fun b hb => ?_
      step as ⟨t1, ht1⟩
      refine ⟨_, rfl, fun e => ?_⟩
      rw [ht, e1, e2, e3, hl] at hb
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, chain_snoc]
      simp only [Bool.and_eq_true, hb, ht1, e3, ← h1]
      constructor
      · rintro ⟨⟨p, q1, q2, q3⟩, q⟩; exact ⟨_, ⟨p, rfl⟩, q1, q2, q3, q⟩
      · rintro ⟨_, ⟨p, rfl⟩, q1, q2, q3, q⟩; exact ⟨⟨p, q1, q2, q3⟩, q⟩
    · rintro it it' ⟨a, f⟩ en h1
      unfold check.Sampled.tiled_loop.body
      simp only [en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [ll])] at h1
  · rintro ⟨s', a, f⟩ ⟨rfl, h1⟩
    dsimp only at h1 h
    rw [← chain_tiles, ← h1, ← (reads h).nc]
    change (if f = true then _ else _ : Result Bool) ⦃ _ ⦄
    split
    · next c => simp [c, UScalar.eq_equiv]
    · next c => simp [c]
omit [rime_earned.Ext] in
theorem hits_self {ψ r X key label a z} : hits ψ r X key label a a z = 0 := by
  rw [hits, Ico_self, filter_empty, card_empty]
omit [rime_earned.Ext] in
theorem hits_join {ψ r X key label a b e z} (h1 : a ≤ b) (h2 : b ≤ e) : hits ψ r X key label a b z +
    hits ψ r X key label b e z = hits ψ r X key label a e z := by
  unfold hits
  rw [card_filter, card_filter, card_filter]
  exact sum_Ico_consecutive _ h1 h2
/-- Tallies of one search that tile the sample add up to the hits of the whole sample. -/
theorem tiles_sum {z : Search} {l : List Tally} {a : ℕ} (h : z.Tiles φ a l) (X key label k) : a ≤ z.g.ρ.nc ∧
    (l.map fun t => hits φ z.g.ρ X key label t.start t.stop k).sum =
      hits φ z.g.ρ X key label a z.g.ρ.nc k := by
  induction l generalizing a with
  | nil => obtain rfl : a = z.g.ρ.nc := h; exact ⟨le_rfl, hits_self.symm⟩
  | cons x l ih =>
    obtain ⟨-, rfl, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih h3
    refine ⟨h2.trans i1, ?_⟩
    rw [List.map_cons, List.sum_cons, i2, hits_join h2 i1]
theorem total_spec (v : Slice check.Tally) (p : Usize) (hp : ∀ u ∈ v.val, p.val < u.hits.val.length) :
    check.total v p ⦃ r => r.val = (v.val.map fun u => (u.hits.val[p.val]!).val).sum % 2 ^ 64 ⦄ := by
  unfold check.total check.total_loop
  refine index_loop _ (fun k (r : U64) => r.val = ((v.val.take k).map fun u => (u.hits.val[p.val]!).val).sum % 2 ^ 64) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < v.val.length := by simpa using hi
    unfold check.total_loop.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    refine spec_bind (vget u.hits p (hp u (hu ▸ List.getElem_mem hi))) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append,
      core.num.U64.wrapping_add_val_eq, size64, hr, hw, hu]
    simp
  · intro it it' r en hr
    unfold check.total_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩
theorem rows_levels : ∀ ρ ∈ rows, 1 ≤ ρ.counts.length ∧ ρ.counts.length ≤ 25 ∧ ∀ c ∈ ρ.counts, c < 2 ^ 62 := by decide +kernel
theorem passes_spec' (h : Laid s ρ xs xs.length) (v : Slice check.Tally) {l : List (ℕ → ℕ → ℕ)}
    (hv : List.Forall₂ (fun u f => Tallied ρ xs u.hits.val f) v.val l) (hs : ∀ a z, (l.map (· a z)).sum ≤ ρ.nc) :
    check.Sampled.passes s v ⦃ b => b = true ↔ ∀ a < xs.length, ρ.Good xs[a]! ∧
      ∀ z < ρ.counts.length, (l.map (· a z)).sum ≤ ρ.counts[z]! ⦄ := by
  have := usize_big
  have nc : ρ.nc ≤ 10 ^ 8 := (reads h.row).snc
  obtain ⟨n1, n2, n3⟩ := rows_levels ρ h.row.1
  have ec : nats s.row.counts.val = ρ.counts := (reads h.row).counts
  have lc : s.row.counts.val.length = ρ.counts.length := by rw [← ec]; simp
  have ln : (alloc.vec.Vec.len s.row.counts).val = ρ.counts.length := by rw [← lc]; simp
  obtain ⟨er, lr⟩ := h.rests
  generalize hn : ρ.counts.length = n at *
  have big : n * xs.length ≤ 25 * 126 := Nat.mul_le_mul n2 lr
  have room : n * xs.length ≤ n * 8 * ((xs.length + 7) / 8) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have sums {a z} (ha : a < xs.length) (g : ρ.Good xs[a]!) (hz : z < n) :
      (v.val.map fun u => (u.hits.val[n * a + z]!).val).sum = (l.map (· a z)).sum := by
    clear hs
    generalize v.val = w at hv
    induction hv with
    | nil => rfl
    | cons p _ ih => simp only [List.map_cons, List.sum_cons, ih, ← hn ▸ p.2 a ha g z (hn ▸ hz)]
  unfold check.Sampled.passes check.Sampled.passes_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  rw [ln, er] at h1
  refine spec_bind (Pₘ := fun o : U64 => (o.val = 0 → s.bad.val = 0) ∧ (s.bad.val = 0 → (o.val = 0 ↔
    ∀ p < n * xs.length, (l.map (· (p / n) (p % n))).sum ≤ ρ.counts[p % n]!))) ?_ fun o ho => ?_
  · refine index_loop _ (fun k (o : U64) => (o.val = 0 → s.bad.val = 0) ∧ (s.bad.val = 0 → (o.val = 0 ↔
      ∀ p < k, (l.map (· (p / n) (p % n))).sum ≤ ρ.counts[p % n]!))) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro p it it' o hp en ⟨o1, o2⟩
      rw [h1] at hp
      have hz : p.val % n < n := Nat.mod_lt _ n1
      have ha : p.val / n < xs.length := Nat.div_lt_of_lt_mul hp
      unfold check.Sampled.passes_loop.body
      simp only [en, bind_tc_ok, lift]
      step as ⟨z, ez⟩
      rw [ln] at ez
      refine spec_bind (vget s.row.counts z (by omega)) fun c hc => ?_
      have e : c.val = ρ.counts[p.val % n]! := by
        rw [hc, ← ec, ez, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simp; omega)]; simp [nats]
      have bc : c.val < 2 ^ 62 := by rw [e, getElem!_pos ρ.counts _ (by omega)]; exact n3 _ (List.getElem_mem _)
      refine spec_bind (total_spec v p fun u hu => ?_) fun t ht => ?_
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
        have := (hv.get hk (hv.length_eq ▸ hk)).1
        simp only [List.get_eq_getElem, hn] at this
        omega
      step as ⟨w, hw⟩
      refine ⟨_, rfl, fun q => o1 ((or_zero _ _).1 q).1, fun q => ?_⟩
      have := sums ha (h.bad.1 q _ ha) hz
      rw [Nat.div_add_mod] at this
      have b := hs (p.val / n) (p.val % n)
      rw [this, Nat.mod_eq_of_lt (by omega)] at ht
      rw [top_bit _ _ (by omega) (by omega)] at hw
      rw [or_zero, o2 q, Nat.forall_lt_succ_right, hw, ← ht, ← e]
      exact and_congr_right fun _ => by
        by_cases q : c.val < t.val
        · rw [if_pos q]; exact iff_of_false one_ne_zero (not_le.2 q)
        · rw [if_neg q]; exact iff_of_true rfl (not_lt.1 q)
    · rintro it it' o en ho
      unfold check.Sampled.passes_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1 ▸ ho⟩
  · step as ⟨z, hz⟩
    rw [decide_eq_true_iff, UScalar.eq_equiv, hz, show (0#u64).val = 0 from rfl]
    constructor
    · intro q a ha
      refine ⟨h.bad.1 (ho.1 q) a ha, fun k hk => ?_⟩
      have := (ho.2 (ho.1 q)).1 q (n * a + k) (by nlinarith)
      rwa [Nat.mul_add_div n1, Nat.mul_add_mod, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, add_zero] at this
    · intro q
      exact (ho.2 (h.bad.2 fun a ha => (q a ha).1)).2 fun p hp => (q _ (Nat.div_lt_of_lt_mul hp)).2 _ (Nat.mod_lt _ n1)
end Refine.RimeEarned.Pieces.Check
