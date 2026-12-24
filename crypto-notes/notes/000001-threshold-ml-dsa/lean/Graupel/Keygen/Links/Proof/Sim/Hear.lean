import Graupel.Keygen.Links.Proof.Sim.HearTables
/-! # What the passed tests of the channel say: the echoes, the openings and the sum of the check shares -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
open MoulinUnaided (shareBits shareBits_injective)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}

theorem take_round {w : View} {ι : ℕ} {x : Reply} (h : (w.take ι x).isSome) :
    (∀ J, x = .digits J → ι = 28) ∧ (∀ c, x = .commits c → ι = 30) ∧ ∀ a b, x = .store a b → ι = 31 := by
  unfold View.take at h
  split at h
  all_goals first | (refine ⟨fun _ e => ?_, fun _ e => ?_, fun _ _ e => ?_⟩ <;> cases e <;> rfl) | cases h
theorem hear_calls (a : Seat Λ) (t : Party → Key) (p : Part) : (a.hear N t p).Calls isOther 0 := by
  have tested : ∀ e, (a.tested N e t).Calls isOther 0 := fun e =>
    .map (Prog.Calls.each (a := 0) fun j => .ite (.map ⟨le_rfl, fun _ => trivial⟩) trivial)
  cases p
  case digits => exact tested _
  case vows => exact .map (tested _)
  case openings r =>
    exact Prog.Calls.bind (b := 0) (tested _) fun _ => Prog.Calls.bind (b := 0)
      (Prog.Calls.each (a := 0) fun j => .ite (.map ⟨le_rfl, fun _ => trivial⟩) trivial) fun _ => trivial
  all_goals trivial
theorem sum_split {M : Type} [AddCommMonoid M] (f : Party → M) (h : ∀ j : Party, ¬ j.val < N → f j = 0) :
    ∑ j, f j = ∑ j ∈ honest N C, f j + ∑ c ∈ C with c.val < N, f c := by
  rw [← sum_union (disjoint_left.2 fun j a b => (mem_honest.1 a).2 (mem_filter.1 b).1)]
  refine (sum_subset (subset_univ _) fun j _ n => h j fun l => n ?_).symm
  by_cases c : j ∈ C
  · exact mem_union_right _ (mem_filter.2 ⟨c, l⟩)
  · exact mem_union_left _ (mem_honest.2 ⟨l, c⟩)
theorem sides_eq (t : Tables Λ) {j : Party} (hj : j ∈ honest N C) (ι : ℕ) (h : Λ.Hist) :
    (t.sides N C j ι h).2.2.2 = ∑ c ∈ C with c.val < N, (t.side j ι h c).2.2.2 := by
  rw [Tables.sides, Prod.snd_sum, Prod.snd_sum, Prod.snd_sum]
  refine sum_congr (filter_congr fun c hc => ⟨fun p => p.1, fun p => ⟨p, ?_⟩⟩) fun _ _ => rfl
  rintro rfl; exact (mem_honest.1 hj).2 hc

namespace World
variable {W : World Λ} {i k : Party}
/-- A tag that passes was made by the peer, under the same name of the key. -/
theorem Core.tested (c : W.Core T N C v) {e y ok} (hk : k ∈ honest N C) (n : k ≠ i) (o : ok)
    (t : Peer N (W.a i).me k → Tested C (W.a i) k e y ok W.m) : W.m.t.names k i = W.m.t.names i k ∧ W.Made k (W.a i).hist e := by
  have := (t ⟨(mem_honest.1 hk).1, by rwa [(c.now i).me]⟩).1 (mem_honest.1 hk).2 o
  rw [(c.now i).me] at this
  obtain ⟨j, i', e', h, q, m⟩ := c.tags _ (by rw [this]; simp)
  simp only [Tables.at, Prod.mk.injEq, Use.tag.injEq] at q
  obtain ⟨⟨a, -⟩, rfl, rfl, rfl, rfl⟩ := q
  exact ⟨a.symm, m⟩
/-- **K6.** The sum of the opened values is the sum that the ideal run tests. -/
theorem Core.opened_sum (c : W.Core T N C v) (hi : i ∈ honest N C) (r : (W.a i).round = 31) {z : Party → Digest}
    (hz : ∀ k ∈ honest N C, W.log k 31 = some (W.a i).hist ∧ z k = (W.a k).opening) {x : Party → Option Moulin.F}
    (hx : ∀ j : Party, if j.val < N then Unveiled C (W.a i) j (z j) (x j) W.m else x j = some 0) (all : ∀ j, (x j).isSome) :
    (∀ c ∈ C, c.val < N → W.m.t.prints (Λ.sid (W.a i).hist.1, c, z c) = some ((W.a i).vows c).1) ∧
    ∑ j, (x j).getD 0 = ∑ j ∈ honest N C, (W.s.pads j 31).2.2.2 + ∑ c ∈ C with c.val < N, (W.s.view i).commits c := by
  have s := c.sent _ _ _ (hz i hi).1
  obtain ⟨w, -, -, q⟩ := s.view
  obtain ⟨κ, hκ, e⟩ := q rfl
  have view : (W.s.view i).commits = κ := by
    have := (c.now i).round
    rw [if_neg (by omega), r] at this
    rw [Run.view, this, e]; rfl
  have bad : ∀ y ∈ C, y.val < N → W.m.t.prints (Λ.sid (W.a i).hist.1, y, z y) = some ((W.a i).vows y).1 ∧
      κ y = (x y).getD 0 + ∑ j ∈ honest N C, (W.m.t.side j 31 (W.a i).hist.back y).2.2.2 := fun y hy l => by
    have a := hx y; have b := hκ y; have d := all y
    rw [if_pos l] at a; rw [if_pos ⟨hy, l⟩] at b
    obtain ⟨g, a, a', -⟩ := a
    obtain ⟨p, b, b'⟩ := b
    split_ifs at a with u
    · obtain ⟨a₁, a₂⟩ := a' hy
      rw [u] at a₁ a₂
      obtain rfl : g.2 = p := Option.some.inj (a₂.symm.trans b)
      exact ⟨a₁, by rw [a]; exact b'⟩
    · rw [a] at d; cases d
  have good : ∀ k ∈ honest N C, (x k).getD 0 = (W.s.pads k 31).2.2.2 +
      ∑ y ∈ C with y.val < N, (W.m.t.side k 31 (W.a i).hist.back y).2.2.2 := fun k hk => by
    have a := hx k
    rw [if_pos (mem_honest.1 hk).1] at a
    obtain ⟨g, a, -, a'⟩ := a
    have b := ((c.sent _ _ _ (hz k hk).1).opening rfl).2.2.2
    rw [← (hz k hk).2, a' (mem_honest.1 hk).2] at b
    rw [a, ((s.opening rfl).2.1 k hk).2, Option.some.inj b, if_pos rfl, sub_sub_cancel, partialInv_left shareBits_injective,
      ← sides_eq _ hk]
    rfl
  refine ⟨fun y hy l => (bad y hy l).1, ?_⟩
  rw [sum_split (N := N) (C := C) _ fun j l => by have := hx j; rw [if_neg l] at this; rw [this]; rfl, view, sum_congr rfl good,
    sum_congr rfl fun y hy => (bad y (mem_filter.1 hy).1 (mem_filter.1 hy).2).2, sum_add_distrib, sum_add_distrib, sum_comm]
  abel
end World

theorem hears : Hears := by
  intro Λ T N C v W i tags p c hi ht
  refine ⟨hear_calls _ _ _, fun r hr => ?_⟩
  by_cases lost : r.2.2.lost
  · exact .inl lost
  right
  obtain ⟨r₁, r₂, r₃⟩ := take_round ht
  have now : ∀ ι, (W.a i).round = ι → 23 ≤ ι → ι ≤ 31 → W.log i ι = some (W.a i).hist := fun ι e a b => by
    subst e; exact ((c.now i).now a b).1
  have me := (c.now i).me
  cases p
  case digits J =>
    obtain ⟨a, b⟩ := mem_tested hr
    have c' := c.rose a.2 lost
    refine ⟨a.1, c', fun ok => ⟨fun _ _ k hk => ?_, nofun, nofun⟩⟩
    by_cases n : k = i
    · exact ⟨n ▸ now 28 (r₁ _ rfl) (by omega) (by omega), fun q => (q n).elim⟩
    · have := c'.tested hk n ok (b k)
      exact ⟨this.2, fun _ => this.1⟩
  case vows z =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨a, b⟩ := mem_tested hy
    have c' := c.rose a.2 lost
    refine ⟨a.1, c', fun ok => ⟨nofun, fun _ e => ?_, nofun⟩⟩
    cases e
    refine ⟨fun k hk => ?_, fun x hx l => (b x ⟨l, ?_⟩).2 hx _ rfl⟩
    · by_cases n : k = i
      · subst n; exact ⟨now 30 (r₂ _ rfl) (by omega) (by omega), by have := ok.1; rwa [me] at this⟩
      · exact (c'.tested hk n ok.2 (b k)).2
    · rw [me]; rintro rfl; exact (mem_honest.1 hi).2 hx
  case openings z =>
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr] at lost ⊢
    obtain ⟨a, b⟩ := mem_tested hy
    obtain ⟨a', b'⟩ := mem_opened hx
    have c' := c.rose (a.trans a').2 lost
    refine ⟨(a.trans a').1, c', fun ok => ⟨nofun, nofun, fun _ e => ?_⟩⟩
    cases e
    have logs : ∀ k ∈ honest N C, W.log k 31 = some (W.a i).hist ∧ z k = (W.a k).opening := fun k hk => by
      by_cases n : k = i
      · subst n; exact ⟨now 31 (r₃ _ _ rfl) (by omega) (by omega), by have := ok.1; rwa [me] at this⟩
      · exact (c'.tested hk n ok.2.1 fun q => (b k q).mono a'.2).2
    have := c'.opened_sum hi (r₃ _ _ rfl) logs b' ok.2.2.1
    exact ⟨logs, this.1, this.2.symm.trans ok.2.2.2⟩
  all_goals rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, c, fun _ => ⟨nofun, nofun, nofun⟩⟩
end Graupel.Keygen.Links
