import Refine.MoulinMajority.Proof.Batch.Coins
import Refine.MoulinMajority.Proof.Packed.Count
import Refine.MoulinMajority.Proof.Packed.Turn
import Refine.MoulinMajority.Proof.Wire.Group
import Rust.MoulinMajority.Funs.PackedLayout
import MoulinMajority.Proof.Packed.SizePlaces
open MoulinMajority.Check MoulinMajority.Packed
/-! # layout.rs: the sizes and places of a packed batch

The code's Layout holds the model's sizes of a packed batch, and each of its places is the model's place of the same name. -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Refine.Moulin (GroupIs Sound placeOf placesOf)
variable {G : MoulinMajority.Setup} {t : MoulinMajority.Task G}

/-- Vector v of a packed field in reply n: plain values mod P, kept values mod P and kept values mod q. -/
def vecOf (t : MoulinMajority.Task G) (n v : ℕ) : Bool × Bool × ℕ := (MoulinMajority.vectors t n).getD v (false, false, 0)

theorem mem_kept {j : MoulinMajority.Party G} : j ∈ holders t true ↔ j ∈ t.signers := Finset.mem_sort _
theorem mem_plain {j : MoulinMajority.Party G} : j ∈ holders t false ↔ j ∈ t.parties := Finset.mem_sort _

theorem start_twelve (t : MoulinMajority.Task G) : start t 12 = 25 * polysPerVector t + 2695 * attemptGroups t := by
  simp [start, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, zeroed, roots]; omega
theorem start_mono (t : MoulinMajority.Task G) {a b : ℕ} (h : a ≤ b) : start t a ≤ start t b :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)
theorem start_le (t : MoulinMajority.Task G) (n : ℕ) : start t n ≤ start t 12 := by
  induction n with
  | zero => exact start_mono t (by omega)
  | succ n ih =>
    by_cases h : n + 1 ≤ 12
    · exact start_mono t h
    · rwa [start_succ t (by omega), zeroed_late t (by omega)]
theorem zeroed_le (t : MoulinMajority.Task G) (n : ℕ) : zeroed t n ≤ start t 12 := by
  have := start_le t (max n 3 + 1)
  rw [start_succ t (by omega)] at this
  have e : zeroed t n = zeroed t (max n 3) := by unfold zeroed; congr 1; omega
  omega
theorem per_spec (n c : Usize) (hc : 0 < c.val) : deal.per n c ⦃ r => r.val = ceilDiv n.val c.val ⦄ := by
  exact Rust.roundUp_spec n c hc
@[step] theorem tied_count : coins.TIED ⦃ r => r.val = 121 ⦄ := by
  unfold coins.TIED dist.CELLS; step as ⟨r, e⟩; simpa using e
theorem n_val : ntt.N.val = 256 := by unfold ntt.N; rfl
theorem coordinates_val : dist.COORDINATES.val = 2816 := by unfold dist.COORDINATES; rfl

/-- The code's layout l holds the sizes of the packed batch t. -/
structure LayoutIs (l : packed.layout.Layout) (t : MoulinMajority.Task G) : Prop where
  ok : Ok t
  wide : System.Platform.numBits = 64
  k : l.k.val = t.slots
  d : l.d.val = deg t
  c : l.c.val = polysPerUnit t
  groups : l.groups.val = attemptGroups t
  b : l.b.val = polysPerVector t
  width : l.width.val = MoulinMajority.Packed.width t
  roots : l.roots.val = MoulinMajority.Packed.roots t
  mixing : l.mixing.val = MoulinMajority.Packed.mixing t
  tied : l.tied.val = MoulinMajority.Packed.tied t
  candidates : l.candidates.val = t.candidates
  pieces : nats l.pieces.val = [(plan t).k1, (plan t).k2]
  counts : nats l.counts.val = [(count t false).1, (count t true).1, (count t true).2]

namespace LayoutIs
variable {l : packed.layout.Layout} (h : LayoutIs l t)
include h
theorem facts : Facts t := h.ok.facts
theorem max : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, h.wide]
/-- Each size of the layout lies far below a word. -/
theorem small : t.slots < 2 ^ 8 ∧ polysPerUnit t ≤ 256 ∧ attemptGroups t ≤ 32 ∧ polysPerVector t < 2 ^ 20 ∧ MoulinMajority.Packed.width t ≤ 128 ∧ MoulinMajority.Packed.roots t < 2 ^ 25 ∧
    MoulinMajority.Packed.mixing t < 2 ^ 20 ∧ MoulinMajority.Packed.tied t < 2 ^ 25 ∧ t.candidates < 2 ^ 8 ∧ (count t false).1 < 2 ^ 40 ∧
    (count t true).1 < 2 ^ 40 ∧ (count t true).2 < 2 ^ 40 ∧ (∀ n, zeroed t n < 2 ^ 25) ∧
    (∀ n, start t n ≤ 12 * 2 ^ 25) ∧ 1 ≤ MoulinMajority.Packed.width t ∧ 1 ≤ polysPerUnit t := by
  have F := h.facts
  have a1 := F.k63; have a2 := F.c_le; have a3 := F.c_pos; have a4 := F.T_le; have a5 := F.B_le; have a6 := F.width_le
  have a7 := F.cands_le; have a8 := F.counts; have a9 := F.K32; have b1 := start_twelve t
  have b2 : MoulinMajority.Packed.mixing t ≤ 128 * 352 := Nat.mul_le_mul a2 ((per_le_self _ _ (by omega)).trans (by omega))
  have b3 : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (by omega) a7.1
  have b4 : MoulinMajority.Packed.tied t ≤ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t := per_le_self _ _ (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by unfold MoulinMajority.Packed.roots; omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun n => by have := zeroed_le t n; omega, fun n => by have := start_le t n; omega, by omega, by omega⟩
end LayoutIs

theorem mul_le_max {x y a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) (hab : a + b ≤ 64) (m : Usize.max = 2 ^ 64 - 1) :
    x * y ≤ Usize.max := by
  rw [m]
  have h1 := Nat.mul_lt_mul'' hx hy
  have h2 : 2 ^ a * 2 ^ b ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hab
  omega
theorem mul_lt_pow {x y a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) : x * y < 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_lt_mul'' hx hy

/-- rank is the position in the rotation. -/
@[step] theorem rank_spec («at» g m : Usize) (hm : 0 < m.val) (ha : «at».val + m.val ≤ Usize.max) :
    packed.layout.rank «at» g m ⦃ r => r.val = rank «at».val g.val m.val ⦄ := by
  unfold packed.layout.rank
  step as ⟨a, ha'⟩
  step as ⟨b, hb⟩
  have hb' : b.val < m.val := by rw [hb]; exact Nat.mod_lt _ hm
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩
  rw [hr, hc, ha', hb]
  rfl

/-- tells is the test of the model. -/
@[step] theorem tells_spec (i j g m o : Usize) (hm : 0 < m.val) (hi : i.val + m.val ≤ Usize.max) (hj : j.val + m.val ≤ Usize.max) :
    packed.layout.tells i j g m o ⦃ r => (r = true ↔ tells i.val j.val g.val m.val o.val) ⦄ := by
  obtain ⟨rj, erj, hrj⟩ := spec_imp_exists (rank_spec j g m hm hj)
  obtain ⟨ri, eri, hri⟩ := spec_imp_exists (rank_spec i g m hm hi)
  have hij : i = j ↔ i.val = j.val := ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have hr0 : rj = 0#usize ↔ rj.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by simpa using e)⟩
  unfold packed.layout.tells
  simp only [eri, erj, bind_tc_ok]
  have e1 : (i < m) = (i.val < m.val) := rfl
  have e2 : (ri ≥ o) = (o.val ≤ ri.val) := rfl
  have e3 : (rj < o) = (rj.val < o.val) := rfl
  have e4 : ((i != j) = true) = (i.val ≠ j.val) := by rw [bne_iff_ne, ne_eq, hij]
  have e5 : decide (rj = 0#usize) = decide (rj.val = 0) := by rw [decide_eq_decide]; exact hr0
  simp only [e1, e2, e3, e4, e5]
  unfold tells
  rw [← hri, ← hrj]
  split_ifs with h1 h2 h3 h4 h3 h4 h3 h4 <;> simp only [bind_tc_ok, spec_ok] <;>
    simp_all

namespace LayoutIs
variable {l : packed.layout.Layout} (h : LayoutIs l t)
include h

theorem rest_spec (kept : Bool) : l.rest kept ⦃ r => r.val = rest t kept ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  unfold packed.layout.Layout.rest
  cases kept
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    have := mul_le_max (x := l.width.val) (y := l.mixing.val) (a := 8) (b := 20) (by rw [h.width]; omega) (by rw [h.mixing]; omega) (by norm_num) m
    step as ⟨r, e⟩
    rw [e, h.width, h.mixing]; rfl
  · simp only [if_true]
    have := mul_le_max (x := l.k.val) (y := l.tied.val) (a := 8) (b := 25) (by rw [h.k]; omega) (by rw [h.tied]; omega) (by norm_num) m
    step as ⟨a, ea⟩
    have := mul_le_max (x := l.width.val) (y := a.val) (a := 8) (b := 33) (by rw [h.width]; omega)
      (by rw [ea, h.k, h.tied]; exact mul_lt_pow s1 s8) (by norm_num) m
    step as ⟨r, e⟩
    rw [e, ea, h.width, h.k, h.tied]; rfl

theorem tie_at_spec (n s : Usize) (hn : n.val < 2 ^ 32) (hs : s.val < 2 ^ 32) :
    l.tie_at n s ⦃ r => r.val = tieAt t n.val s.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have w0 : l.width.val ≠ 0 := by rw [h.width]; omega
  have k8 : l.k.val < 2 ^ 8 := by rw [h.k]; exact s1
  have w8 : l.width.val < 2 ^ 8 := by rw [h.width]; omega
  unfold packed.layout.Layout.tie_at
  step as ⟨a, ea⟩
  have := mul_le_max (x := l.k.val) (y := a.val) (a := 8) (b := 32) k8 (by rw [ea]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hn) (by norm_num) m
  step as ⟨b, eb⟩
  have hb : b.val < 2 ^ 41 := by
    rw [eb]; have := mul_lt_pow k8 (show a.val < 2 ^ 32 by rw [ea]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hn)
    simp only [show 8 + 32 = 40 by rfl] at this; omega
  step as ⟨c, ec⟩
  have := mul_le_max (x := l.width.val) (y := c.val) (a := 8) (b := 42) w8 (by rw [ec]; omega) (by norm_num) m
  step as ⟨d, ed⟩
  have hd : d.val < 2 ^ 50 := by rw [ed]; have := mul_lt_pow w8 (show c.val < 2 ^ 42 by rw [ec]; omega); simpa using this
  step as ⟨e, ee⟩
  have he : e.val < 2 ^ 8 := by rw [ee]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  step as ⟨r, er⟩
  rw [er, ed, ec, eb, ea, ee, h.width, h.k]; rfl

theorem mix_at_spec (p : Usize) (hp : p.val < 2 ^ 32) : l.mix_at p ⦃ r => r.val = mixAt t p.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have w0 : l.width.val ≠ 0 := by rw [h.width]; omega
  have c0 : l.c.val ≠ 0 := by rw [h.c]; omega
  have c9 : l.c.val < 2 ^ 9 := by rw [h.c]; omega
  have w8 : l.width.val < 2 ^ 8 := by rw [h.width]; omega
  unfold packed.layout.Layout.mix_at
  step as ⟨u, eu⟩
  have hu : u.val < 2 ^ 32 := by rw [eu]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hp
  step as ⟨a, ea⟩
  have ha : a.val < 2 ^ 32 := by rw [ea]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hu
  have := mul_le_max c9 ha (by norm_num) m
  step as ⟨b, eb⟩
  have hb : b.val < 2 ^ 41 := by rw [eb]; have := mul_lt_pow c9 ha; simpa using this
  step as ⟨c, ec⟩
  have hc : c.val < 2 ^ 9 := by rw [ec]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  step as ⟨d, ed⟩
  have := mul_le_max w8 (show d.val < 2 ^ 42 by rw [ed]; omega) (by norm_num) m
  step as ⟨e, ee⟩
  have he : e.val < 2 ^ 50 := by rw [ee]; have := mul_lt_pow w8 (show d.val < 2 ^ 42 by rw [ed]; omega); simpa using this
  step as ⟨f, ef⟩
  have hf : f.val < 2 ^ 8 := by rw [ef]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  step as ⟨r, er⟩
  rw [er, ee, ed, ec, eb, ea, ef, eu, h.width, h.c]; rfl

theorem ahead_spec (n : Usize) : l.ahead n ⦃ r => r.val = MoulinMajority.Packed.ahead t n.val ⦄ := by
  unfold packed.layout.Layout.ahead MoulinMajority.Packed.ahead
  by_cases h5 : n = 5#usize
  · subst h5; simp [h.b]
  · by_cases h6 : n = 6#usize
    · subst h6; simp [h.b]
    · have a : n.val ≠ 5 := fun e => h5 (UScalar.eq_of_val_eq (by simpa using e))
      have b : n.val ≠ 6 := fun e => h6 (UScalar.eq_of_val_eq (by simpa using e))
      simp [h5, h6, a, b]

theorem zeroed_spec (n : Usize) (h3 : 3 ≤ n.val) (h11 : n.val ≤ 11) : l.zeroed n ⦃ r => r.val = zeroed t n.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have ek := h.k; have ec := h.c; have eg := h.groups; have eb := h.b; have ew := h.width; have em := h.mixing; have et := h.tied
  have cb := coin_bits
  unfold packed.layout.Layout.zeroed
  split
  · next c => rw [spec_ok, c, h.roots]; rfl
  · next c =>
    step as ⟨a, ha⟩; rw [← eg] at s3
    have : coins.COIN_BITS.val * l.groups.val ≤ 764 * 32 := by rw [cb]; omega
    step as ⟨b, hb⟩; step as ⟨r, e⟩
    rw [e, ha, hb, c, cb, eb, eg]; rfl
  · next c => step as ⟨r, e⟩; rw [e, c, eg]; simp [zeroed]
  · next c3 c4 c11 =>
    have h5 : 5 ≤ n.val ∧ n.val ≤ 10 := by scalar_tac
    step as ⟨a, ha⟩
    have st : coins.STEPS.val.map (·.val) = [320, 352, 373, 75, 30, 15] := by unfold coins.STEPS; rfl
    step as ⟨b, hb⟩
    have eb' : [320, 352, 373, 75, 30, 15][a.val]? = some b.val := by
      rw [← st, hb]; exact nats_at _
    clear hb
    have hb' : b.val ≤ 373 ∧ zeroed t n.val = b.val * attemptGroups t := by
      have : n.val = a.val + 5 := by omega
      rw [this]
      have : a.val ≤ 5 := by omega
      generalize a.val = u at *
      interval_cases u <;> simp at eb' <;> simp [zeroed, eb']
    have : b.val * l.groups.val ≤ 373 * 32 := Nat.mul_le_mul hb'.1 (by omega)
    step as ⟨r, e⟩
    rw [e, hb'.2, eg]

theorem start_spec (n : Usize) (h3 : 3 ≤ n.val) (h12 : n.val ≤ 12) : l.start n ⦃ r => r.val = start t n.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  unfold packed.layout.Layout.start packed.layout.Layout.start_loop
  refine Circ.span_loop _ (fun e s => s.val = start t e) _ _ _ _ (by simpa using h3) (by simp [start])
    (fun e it it' s h1 h2 ex I => ?_) fun it it' s ex I => ?_
  · unfold packed.layout.Layout.start_loop.body
    simp only [ex, bind_tc_ok]
    refine spec_bind (h.zeroed_spec e (by simpa using h1) (by omega)) fun z hz => ?_
    have := s13 e.val; have := s14 e.val
    step as ⟨r, er⟩
    exact ⟨_, rfl, by rw [er, I, hz, start_succ t (by simpa using h1)]⟩
  · unfold packed.layout.Layout.start_loop.body
    simp only [ex, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem shown_spec (n : Usize) (h3 : 3 ≤ n.val) (h11 : n.val ≤ 11) : l.shown n ⦃ r => r.val = openedIn t n.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have ek := h.k; have ec := h.c; have eg := h.groups; have eb := h.b; have ew := h.width; have em := h.mixing; have et := h.tied
  unfold packed.layout.Layout.shown
  refine spec_bind (h.ahead_spec n) fun a ha => spec_bind (h.zeroed_spec n h3 h11) fun z hz => ?_
  have := s13 n.val
  have : MoulinMajority.Packed.ahead t n.val ≤ polysPerVector t := by unfold MoulinMajority.Packed.ahead; split <;> omega
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun x : Usize => x.val = if n.val = 11 then 242 * attemptGroups t else 0) ?_ fun x hx => ?_
  · split
    · step as ⟨u, hu⟩; step as ⟨v, hv⟩
      have : v.val * l.groups.val = 242 * attemptGroups t := by rw [hv, hu, eg]
      step as ⟨w, hw⟩
      rw [if_pos (by scalar_tac)]; omega
    · rw [spec_ok, if_neg (by scalar_tac)]; rfl
  · have : x.val ≤ 242 * 32 := by rw [hx]; split <;> omega
    step as ⟨r, e⟩
    rw [e, hb, ha, hz, hx]; rfl
theorem coverings_spec : l.coverings ⦃ r => r.val = coverDealings t ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have ek := h.k; have ec := h.c; have eg := h.groups; have eb := h.b; have ew := h.width; have em := h.mixing; have et := h.tied
  unfold packed.layout.Layout.coverings
  step as ⟨a, ha⟩
  refine spec_bind (h.start_spec 12#usize (by simp) (by simp)) fun s hs => spec_bind (per_spec s l.width (by omega)) fun p hp => ?_
  have := per_le_self s.val l.width.val (by omega); have := s14 12
  replace hs : s.val = start t 12 := hs
  step as ⟨r, e⟩
  rw [e, ha, hp, hs, em, et, ew]; rfl
omit h in
/-- The list live names the candidates that reply r leaves, and it has one for each attempt. -/
def Lives (t : MoulinMajority.Task G) (r : MoulinMajority.Broadcast G) (live : List Usize) : Prop :=
  nats live = (List.range t.candidates).filter (· ∉ r.audited) ∧ t.attempts ≤ live.length
theorem tied_of_spec {r : MoulinMajority.Broadcast G} (live : Slice Usize) (n j : Usize) (h6 : n.val = 6 → Lives t r live.val ∧ j.val < polysPerVector t)
    (h11 : n.val ≠ 6 → 2 * attemptGroups t ≤ j.val ∧ j.val < 2 ^ 32) : l.tied_of live n j ⦃ x => x.val = MoulinMajority.Packed.tiedOf t r n.val j.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have ek := h.k; have ec := h.c; have eg := h.groups; have eb := h.b; have ew := h.width; have em := h.mixing; have et := h.tied
  have ed := h.candidates
  unfold packed.layout.Layout.tied_of
  step as ⟨e, he⟩
  have he' : e.val = 11 * polysPerUnit t := by omega
  split
  · next c =>
    have c : n.val = 6 := by scalar_tac
    obtain ⟨⟨l1, l2⟩, l3⟩ := h6 c
    step as ⟨a, ha⟩
    have : a.val < t.attempts := by rw [ha, he']; exact Nat.div_lt_of_lt_mul l3
    step as ⟨b, hb⟩
    have lv : b.val = MoulinMajority.candidateOf t r a.val := by rw [MoulinMajority.candidateOf, ← l1, nats_getD _ (by omega), hb]
    have : b.val < 2 ^ 8 := by rw [lv]; exact (live_lt r _ (by have := h.facts.K4; unfold MoulinMajority.Task.candidates; omega)).trans s9
    have : e.val * b.val < 2 ^ (12 + 8) := mul_lt_pow (by omega) this
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    have : v.val < e.val := by rw [hv]; exact Nat.mod_lt _ (by omega)
    step as ⟨w, hw⟩
    rw [hw, hu, hv, lv, ha, he', c]; rfl
  · next c =>
    have c : n.val ≠ 6 := by scalar_tac
    have := h11 c
    have : e.val * l.candidates.val < 2 ^ (12 + 8) := mul_lt_pow (by omega) (by omega)
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨u, hu⟩; step as ⟨w, hw⟩
    rw [MoulinMajority.Packed.tiedOf, if_neg c, ← he', ← ed]; omega
theorem cover_of_spec {r : MoulinMajority.Broadcast G} (live : Slice Usize) (n start j : Usize) (h3 : 3 ≤ n.val) (h11 : n.val ≤ 11)
    (h6 : n.val = 6 → Lives t r live.val) (hs : start.val = MoulinMajority.Packed.start t n.val) (hj : j.val < openedIn t n.val) :
    l.cover_of live n start j ⦃ x => x.val = coverOf t r n.val j.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have ek := h.k; have ec := h.c; have eg := h.groups; have eb := h.b; have ew := h.width; have em := h.mixing; have et := h.tied
  have b1 : l.width.val * l.mixing.val < 2 ^ (8 + 20) := mul_lt_pow (by omega) (by omega)
  have b2 : l.width.val * (l.mixing.val + l.tied.val) < 2 ^ (8 + 26) := mul_lt_pow (by omega) (by omega)
  have b3 := s14 n.val; have b4 := s13 n.val
  have b5 : MoulinMajority.Packed.ahead t n.val ≤ polysPerVector t := by unfold MoulinMajority.Packed.ahead; split <;> omega
  have b6 : j.val < 2 ^ 27 := by unfold openedIn at hj; split at hj <;> omega
  have tied (c : (n.val ≠ 5 ∧ j.val < MoulinMajority.Packed.ahead t n.val) ∨ n.val = 11 ∧ 2 * attemptGroups t ≤ j.val) :
      (do let i1 ← l.width * l.mixing; let i2 ← l.tied_of live n j; i1 + i2) ⦃ x => x.val = coverOf t r n.val j.val ⦄ := by
    have a6 : j.val < MoulinMajority.Packed.ahead t n.val → n.val ≠ 5 → n.val = 6 ∧ j.val < polysPerVector t := by unfold MoulinMajority.Packed.ahead; split <;> omega
    step as ⟨a, ha⟩
    refine spec_bind (h.tied_of_spec (r := r) live n j (fun e => ⟨h6 e, by omega⟩) fun e => by omega) fun b hb => ?_
    have : b.val < 2 ^ 32 := by
      have p : 11 * polysPerUnit t * t.candidates < 2 ^ (12 + 8) := mul_lt_pow (by omega) s9
      rw [hb]; by_cases e : n.val = 6
      · rw [e]; have := h.facts.tiedOf6 r j.val; omega
      · rw [MoulinMajority.Packed.tiedOf, if_neg e]; omega
    step as ⟨x, hx⟩
    rw [coverOf, if_neg (by omega), if_pos (by omega), hx, ha, hb, ew, em]
  have plain (c : ¬ j.val < MoulinMajority.Packed.ahead t n.val) (c' : ¬ (n.val = 11 ∧ 2 * attemptGroups t ≤ j.val)) :
      (do let i1 ← l.mixing + l.tied; let i2 ← l.width * i1; let i3 ← i2 + start; let i4 ← i3 + j; let i5 ← l.ahead n; i4 - i5) ⦃ x =>
        x.val = coverOf t r n.val j.val ⦄ := by
    step as ⟨a, ha⟩
    have : l.width.val * a.val < 2 ^ (8 + 26) := by rwa [ha]
    step as ⟨b, hb⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
    refine spec_bind (h.ahead_spec n) fun w hw => ?_
    step as ⟨x, hx⟩
    rw [coverOf, if_neg (by unfold MoulinMajority.Packed.ahead at c; split at c <;> omega), if_neg (by omega), ← ew, ← em, ← et, ← ha, ← hb]; omega
  unfold packed.layout.Layout.cover_of
  split
  · next c =>
    have c : n.val = 5 := by scalar_tac
    have e5 : MoulinMajority.Packed.ahead t n.val = polysPerVector t := by rw [c]; rfl
    split
    · refine spec_mono (h.mix_at_spec j (by omega)) fun x hx => ?_
      rw [coverOf, if_pos ⟨c, by scalar_tac⟩, hx]
    · refine spec_bind (h.ahead_spec n) fun w hw => ?_
      rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
      exact plain (by scalar_tac) (by omega)
  · next c =>
    have c : n.val ≠ 5 := by scalar_tac
    refine spec_bind (h.ahead_spec n) fun w hw => ?_
    split
    · exact tied (.inl ⟨c, by scalar_tac⟩)
    · split
      · step as ⟨u, hu⟩
        split
        · exact tied (.inr ⟨by scalar_tac, by scalar_tac⟩)
        · exact plain (by scalar_tac) (by scalar_tac)
      · exact plain (by scalar_tac) (by scalar_tac)
theorem coordinate_spec (v g : Usize) (hv : v.val < 2 ^ 16) (hg : g.val < 2 ^ 16) : l.coordinate v g ⦃ x =>
    nats x.val = [polysPerUnit t * (11 * v.val + g.val / 256) + g.val % 256 % polysPerUnit t, g.val % 256 / polysPerUnit t] ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have ek := h.k; have ec := h.c; have eg := h.groups; have eb := h.b; have ew := h.width; have em := h.mixing; have et := h.tied
  have N := n_val
  unfold packed.layout.Layout.coordinate
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  have : b.val ≤ g.val := by rw [hb]; exact Nat.div_le_self _ _
  step as ⟨c, hc⟩
  have : l.c.val * c.val < 2 ^ (9 + 21) := mul_lt_pow (by omega) (by omega)
  step as ⟨d, hd⟩; step as ⟨e, he⟩; step as ⟨f, hf⟩
  have : f.val < l.c.val := by rw [hf]; exact Nat.mod_lt _ (by omega)
  step as ⟨u, hu⟩; step as ⟨w, hw⟩; step as ⟨x, hx⟩
  simp [nats, hu, hx, hd, hf, hc, ha, hb, he, hw, N, ec]
theorem gives_spec (n v : Usize) (h2 : 2 ≤ n.val) (h11 : n.val ≤ 11) (hv : v.val < 3) :
    l.gives n v ⦃ r => r.val = (vecOf t n.val v.val).2.2 ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h.small
  have m := h.max
  have ek := h.k; have ec := h.c; have eg := h.groups; have eb := h.b; have ew := h.width; have em := h.mixing; have et := h.tied
  have p := h.facts.prods.2.1
  unfold packed.layout.Layout.gives vecOf
  split
  · next c =>
    have c : n.val = 2 := by scalar_tac
    step as ⟨r, e⟩
    have := congrArg (·[v.val]?) h.counts
    rw [nats_at (by simpa using hv), ← e] at this
    rw [c]; clear e
    generalize v.val = u at *
    interval_cases u <;> simpa [MoulinMajority.vectors, gives] using this
  · next c =>
    have c : n.val ≠ 2 := by scalar_tac
    split
    · have v0 : v.val = 1 ∨ v.val = 2 := by scalar_tac
      split
      · split
        · have : l.k.val * l.b.val = t.slots * polysPerVector t := by rw [ek, eb]
          step as ⟨r, e⟩
          rw [show v.val = 1 by scalar_tac, show n.val = 6 by scalar_tac]; simp [MoulinMajority.vectors, gives]; omega
        · rw [spec_ok, show v.val = 2 by scalar_tac]; simp [MoulinMajority.vectors, c]
      · have : n.val ≠ 6 := by scalar_tac
        rw [spec_ok]; rcases v0 with e | e <;> simp [e, MoulinMajority.vectors, gives, c, this]
    · rw [show v.val = 0 by scalar_tac]
      simp only [MoulinMajority.vectors, List.getD_cons_zero, gives_false, if_neg c]
      split
      · have := h.roots
        step as ⟨r, e⟩
        rw [if_pos (by scalar_tac)]; omega
      · rw [if_neg (show n.val ≠ 3 by scalar_tac)]
        split
        · refine spec_bind (h.zeroed_spec n (by omega) h11) fun z hz => ?_
          refine spec_bind (Pₘ := fun x : Usize => x.val = if n.val = 5 then polysPerVector t else 0) ?_ fun x hx => ?_
          · split
            · rw [spec_ok, if_pos (by scalar_tac), eb]
            · rw [spec_ok, if_neg (by scalar_tac)]; rfl
          · have := s13 n.val
            have : x.val ≤ polysPerVector t := by rw [hx]; split <;> omega
            step as ⟨r, e⟩
            rw [if_pos (by scalar_tac), e, hz, hx]
        · rw [spec_ok, if_neg (by scalar_tac)]; rfl
end LayoutIs
end Refine.Moulin.Packed
