import Refine.GlazeSamples.Proof.Leaves.Rows
/-! # The sums over leaves -/
noncomputable section
namespace Refine.GlazeSamples.Leaves.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (Flow)
open Mldsa (read)
open GlazeLasting (IsPrefix turbo Sponges.Laws)
open GlazeLasting.Many (read_add read_length)
open MoulinUnaided.Ring (big big_zero)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Vector (word after)
open _root_.Refine.GlazeSamples.Vector.Drawn (set_at)
open moulin_core (secret.Secret.new secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut secret.Secret.Insts.CoreOpsDerefDeref.deref)

def third (f : Flow) (i : ℕ) : ℤ := word f (2 * i) + 2 ^ 64 * word f (2 * i + 1)
theorem third_eq (f i) : third f i = number (read f (16 * i) 16) := by
  rw [third, word, word, show 16 = 8 + 8 by rfl, read_add, GlazeLasting.Trees.number_append, read_length, show 8 * (2 * i) = (8 + 8) * i by ring,
    show 8 * (2 * i + 1) = (8 + 8) * i + 8 by ring, show 256 ^ 8 = 2 ^ 64 by norm_num, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
theorem third_le (f i) {a : ℤ} (ha : |a| ≤ 2 ^ 10) : |a * third f i| ≤ 2 ^ 138 := by
  have := number_lt (read f (16 * i) 16)
  rw [read_length] at this
  rw [abs_mul, show (2 : ℤ) ^ 138 = 2 ^ 10 * 2 ^ 128 by norm_num, third_eq]
  exact mul_le_mul ha (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast this.le) (abs_nonneg _) (by norm_num)
theorem mask_eq (f m) : mask f m = third f (3 * m) + 2 ^ 128 * third f (3 * m + 1) + 2 ^ 256 * third f (3 * m + 2) := by
  rw [mask, third_eq, third_eq, third_eq, show 48 = 16 + (16 + 16) by rfl, read_add, read_add, GlazeLasting.Trees.number_append, GlazeLasting.Trees.number_append,
    read_length, read_length, show 16 * (3 * m) = (16 + (16 + 16)) * m by ring, show 16 * (3 * m + 1) = (16 + (16 + 16)) * m + 16 by ring,
    show 16 * (3 * m + 2) = (16 + (16 + 16)) * m + 16 + 16 by ring]; push_cast; ring
theorem sum_le {g : ℕ → ℤ} {B : ℤ} (h : ∀ y, |g y| ≤ B) (n : ℕ) : |∑ y ∈ range n, g y| ≤ n * B :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun y _ => h y).trans (by simp))
theorem touch {K : Usize} (out : Array setup.leaves.Sums K) (k : Usize) (hk : k.val < K.val) (g : setup.leaves.Sums → setup.leaves.Sums) {β} (next : _ → Result β) (post)
    (h : ∀ s ∈ out.val[k.val]?, ∀ a : Array _ K, a.val = out.val.set k.val (g s) → next a ⦃ post ⦄) :
    (do massert (k < K); let (s1, back) ← out.index_mut_usize k; let (s2, back1) ← (back s1).index_mut_usize k; next (back1 (g s2))) ⦃ post ⦄ := by
  step
  step as ⟨s1, back, h1, hb⟩
  step as ⟨s2, back1, h2, hb1⟩
  refine h s2 (by rw [h2, hb, h1]; simp) _ ?_
  rw [hb1, hb]; simp
theorem zero_spec {K : Usize} (n : Usize) (out : Array setup.leaves.Sums K) : setup.leaves.sums_loop0 ⟨0#usize, K⟩ n out ⦃ o => Long o n.val fun _ _ => 0 ⦄ := by
  unfold setup.leaves.sums_loop0
  refine index_loop _ (fun t (o : Array setup.leaves.Sums K) => ∀ k < t, ∀ s ∈ o.val[k]?, longOf s = .replicate n.val 0#i32) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' o ht e I
    simp only [setup.leaves.sums_loop0.body, e, bind_tc_ok, secret.Secret.new]
    refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨hv, _⟩ => ?_
    refine touch o t ht (fun s => { s with long := v }) (fun a => ok (cont (it', a))) _ fun s _ a ea => (spec_ok _).2 ⟨_, rfl, fun k hk z m => ?_⟩
    rw [ea] at m
    rcases mem_set m with ⟨_, rfl⟩ | ⟨c, m⟩
    · exact hv
    · exact I k (by omega) z m
  · intro it it' o e I
    simp only [setup.leaves.sums_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun k s m => ?_⟩
    rw [I k (by simpa using (List.getElem?_eq_some_iff.1 m).1) s m]
    exact ⟨by simp, fun i hi => by simp [hi]⟩
def Masks {K} (out : Array setup.leaves.Sums K) (k t : ℕ) (B : ℕ → ℤ) : Prop := ∀ s ∈ out.val[k]?, (masksOf s).length = 4 ∧ ∀ m < t, big (masksOf s)[m]! = B m
def joinedAt (P : List I192) (x : ℕ) : ℤ := (big P[3 * x]! + 2 ^ 128 * big P[3 * x + 1]! + 2 ^ 256 * big P[3 * x + 2]!) % Q2
variable [Wide.Laws]
theorem four_masks {K : Usize} (out : Array setup.leaves.Sums K) (P : zeroize.Zeroizing (alloc.vec.Vec I192)) (k : Usize) (hk : k.val < K.val)
    (lP : P.val.val.length = 12 * K.val) (hP : ∀ x < 12 * K.val, |big P.val.val[x]!| ≤ 2 ^ 160) (h : Masks out k.val 0 0) :
    setup.leaves.sums_loop2_loop0 ⟨0#usize, params.OWN_LANES⟩ out P k ⦃ o => Masks o k.val 4 (fun m => joinedAt P.val.val (4 * k.val + m)) ∧
      ∀ j, ∀ s ∈ o.val[j]?, ∃ s' ∈ out.val[j]?, longOf s = longOf s' ∧ (j ≠ k.val → s = s') ⦄ := by
  have := P.val.property
  have nO : params.OWN_LANES.val = 4 := by simp [params.OWN_LANES]
  unfold setup.leaves.sums_loop2_loop0
  refine index_loop _ (fun t (o : Array setup.leaves.Sums K) => Masks o k.val t (fun m => joinedAt P.val.val (4 * k.val + m)) ∧
    ∀ j, ∀ s ∈ o.val[j]?, ∃ s' ∈ out.val[j]?, longOf s = longOf s' ∧ (j ≠ k.val → s = s')) _ _ _ _ (by simp)
    ⟨fun s m => ⟨(h s m).1, by simp⟩, fun j s m => ⟨s, m, rfl, fun _ => rfl⟩⟩ ?_ ?_
  · intro m it it' o hm e ⟨I, J⟩
    rw [nO] at hm
    simp only [setup.leaves.sums_loop2_loop0.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    rw [nO] at hi
    step as ⟨i1, h1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, h2⟩
    step as ⟨s, es, ls⟩
    have ls' : s.val.length = 3 := by have : s.length = s.val.length := rfl; omega
    have get j (hj : j < 3) : s.val[j]! = P.val.val[3 * (4 * k.val + m.val) + j]! := by
      rw [getElem!_pos s.val _ (by omega), getElem!_pos P.val.val _ (by omega)]
      simp only [es, List.slice, List.getElem_take, List.getElem_drop, ha, h1, hi]
    step with joined_spec s (by omega) (fun j hj => get j hj ▸ (hP _ (by omega)).trans_lt (by norm_num)) as ⟨z, hz⟩
    step as ⟨s1, back, hs1, hb⟩
    have m1 : s1 ∈ o.val[k.val]? := by rw [hs1]; simp
    obtain ⟨l1, v1⟩ := I s1 m1
    have l1' : (show alloc.vec.Vec I192 from s1.masks).val.length = 4 := l1
    step as ⟨_, back1, _, hb1⟩
    have el : masksOf { s1 with masks := back1 z } = (masksOf s1).set m.val z := by rw [hb1]; exact alloc.vec.Vec.set_val_eq ..
    refine ⟨_, rfl, fun y my => ?_, fun j y my => ?_⟩ <;> rw [hb, Array.set_val_eq] at my <;> rcases mem_set my with ⟨c, rfl⟩ | ⟨c, my⟩
    · rw [el]
      refine ⟨by simpa using l1, fun j hj => ?_⟩
      rw [set_at _ _ _ (by omega)]
      split
      · next q => rw [hz, get 0 (by omega), get 1 (by omega), get 2 (by omega), q]; rfl
      · exact v1 j (by omega)
    · exact absurd rfl c
    · obtain ⟨s', m', e1, _⟩ := J k.val s1 m1
      exact ⟨s', c ▸ m', e1, fun n => absurd c n⟩
    · exact J j y my
  · intro it it' o e I
    simp only [setup.leaves.sums_loop2_loop0.body, e, bind_tc_ok]
    rw [nO] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem masks_spec {K : Usize} (out : Array setup.leaves.Sums K) (P : zeroize.Zeroizing (alloc.vec.Vec I192)) {n A} (h : Long out n A)
    (lP : P.val.val.length = 12 * K.val) (hP : ∀ x < 12 * K.val, |big P.val.val[x]!| ≤ 2 ^ 160) :
    setup.leaves.sums_loop2 ⟨0#usize, K⟩ out P ⦃ o => Long o n A ∧ ∀ k < K.val, Masks o k 4 fun m => joinedAt P.val.val (4 * k + m) ⦄ := by
  have nO : params.OWN_LANES.val = 4 := by simp [params.OWN_LANES]
  unfold setup.leaves.sums_loop2
  refine index_loop _ (fun t (o : Array setup.leaves.Sums K) => Long o n A ∧ ∀ k < t, Masks o k 4 fun m => joinedAt P.val.val (4 * k + m)) _ _ _ _ (by simp)
    ⟨h, by simp⟩ ?_ ?_
  · intro t it it' o ht e ⟨L, I⟩
    simp only [setup.leaves.sums_loop2.body, e, bind_tc_ok, secret.Secret.new]
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨_, lv⟩ => ?_
    refine touch o t ht (fun s => { s with masks := v }) (fun a => do
      let out2 ← setup.leaves.sums_loop2_loop0 ⟨0#usize, params.OWN_LANES⟩ a P t; ok (cont (it', out2))) _ fun s ms a ea => ?_
    refine spec_bind (four_masks a P t ht lP hP fun y my => ?_) fun o' ⟨M, J⟩ => (spec_ok _).2 ⟨_, rfl, fun j y my => ?_, fun k hk y my => ?_⟩
    · rw [ea] at my
      rcases mem_set my with ⟨_, rfl⟩ | ⟨c, _⟩
      · exact ⟨lv.trans nO, by simp⟩
      · exact absurd rfl c
    · obtain ⟨s', m', e1, -⟩ := J j y my
      rw [e1]; rw [ea] at m'
      rcases mem_set m' with ⟨rfl, rfl⟩ | ⟨_, m'⟩
      · exact L _ s ms
      · exact L j s' m'
    · by_cases c : k = t.val
      · exact c ▸ M y (c ▸ my)
      · obtain ⟨s', m', -, e1⟩ := J k y my
        rw [e1 c]; rw [ea] at m'
        rcases mem_set m' with ⟨q, _⟩ | ⟨_, m'⟩
        · exact absurd q c
        · exact I k (by omega) s' m'
  · intro it it' o e I
    simp only [setup.leaves.sums_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem sums_spec [Sponges.Laws] [V : Vector.Laws] {K : Usize} {p pre} (nodes : Slice U8) (names : Slice U64) (weights : Slice (Array I32 K)) (count : Usize) (out)
    (hp : IsPrefix p pre) (hK : K.val ≤ 2 ^ 10) (_ : count.val ≤ 2 ^ 20) (hn : names.length ≤ 2 ^ 10) (ln : 32 * names.length ≤ nodes.length) (lw : names.length ≤ weights.length)
    (hw : ∀ a ∈ weights.val, ∀ w ∈ a.val, |w.val| ≤ 2 ^ 10) :
    let f := stream pre (bytes nodes.val) (nats names.val); let w (k y : ℕ) : ℤ := (weights.val[y]!.val[k]!).val
    setup.leaves.sums p nodes names weights count out ⦃ r => ∀ k, ∀ s ∈ r.val[k]?, SumsAre s
      ((List.range count.val).map fun i => ∑ y ∈ range names.length, w k y * entry (f y) i)
      ((List.range 4).map fun m => (∑ y ∈ range names.length, w k y * mask (f y) m) % Q2) ⦄ := by
  intro f w
  have := usize_big
  have nO : params.OWN_LANES.val = 4 := by simp [params.OWN_LANES]
  obtain ⟨At, new, next⟩ := V.scan
  let W (k y : ℕ) : ℤ := if y < names.length ∧ k < K.val then w k y else 0
  have small k y : |W k y| ≤ 2 ^ 10 := by
    simp only [W]; split
    · next c =>
      simp only [w]
      rw [getElem!_pos weights.val _ (c.1.trans_le lw), getElem!_pos _ _ (by simpa using c.2)]
      exact hw _ (List.getElem_mem _) _ (List.getElem_mem _)
    · norm_num
  have cut k (hk : k < K.val) (g : ℕ → ℤ) m (hm : names.length ≤ m) : ∑ y ∈ range m, W k y * g y = ∑ y ∈ range names.length, w k y * g y := by
    rw [← sum_subset (range_mono hm) fun y _ c => by simp only [W]; rw [if_neg fun z => c (mem_range.2 z.1), zero_mul]]
    exact sum_congr rfl fun y hy => by simp only [W]; rw [if_pos ⟨mem_range.1 hy, hk⟩]
  have room k i m (hm : m ≤ 1020) : |∑ y ∈ range m, W k y * entry (f y) i| + 4 * (1705 * 2 ^ 10) < 2 ^ 31 := by
    have := sum_le (fun y => times_le (small k y) (pair_le (after (f y) 192) i)) m
    have : (m : ℤ) ≤ 1020 := by exact_mod_cast hm
    change |∑ y ∈ range m, W k y * pair (after (f y) 192) i| + _ < _
    omega
  have fits k i m (hm : m ≤ 1024) : |∑ y ∈ range m, W k y * third (f y) i| ≤ 2 ^ 160 := by
    have := sum_le (fun y => third_le (f y) i (small k y)) m
    have : (m : ℤ) ≤ 1024 := by exact_mod_cast hm
    omega
  unfold setup.leaves.sums
  step as ⟨i, hi⟩
  step as ⟨n, hn'⟩
  rw [nO, hi] at hn'
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨hv, lv⟩ => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (zero_spec count out) fun o₀ h₀ => ?_
  step as ⟨m, hm⟩
  have hm : m.val = (names.length + 3) / 4 := by simpa using hm
  have groups : setup.leaves.sums_loop1 ⟨0#usize, m⟩ p nodes names weights count o₀ ⟨v⟩ ⟨Array.repeat 96#usize 0#u64⟩ ⦃ y =>
      Long y.1 count.val (fun k i => ∑ y ∈ range (4 * m.val), W k y * entry (f y) i) ∧ y.2.val.val.length = 12 * K.val ∧
      ∀ x < 12 * K.val, big y.2.val.val[x]! = ∑ y ∈ range (4 * m.val), W (x / 12) y * third (f y) (x % 12) ⦄ := by
    unfold setup.leaves.sums_loop1
    refine index_loop _ (fun t (y : Array setup.leaves.Sums K × zeroize.Zeroizing (alloc.vec.Vec I192) × zeroize.Zeroizing (Array U64 96#usize)) =>
      Long y.1 count.val (fun k i => ∑ y ∈ range (4 * t), W k y * entry (f y) i) ∧ y.2.1.val.val.length = 12 * K.val ∧
      ∀ x < 12 * K.val, big y.2.1.val.val[x]! = ∑ y ∈ range (4 * t), W (x / 12) y * third (f y) (x % 12)) _ _ _ _ (by simp)
      ⟨by simpa using h₀, by rw [show v.val.length = n.val from lv]; omega, fun x hx => by
        dsimp only; rw [hv, getElem!_pos _ _ (by simp; omega), List.getElem_replicate, big_zero]; simp⟩ ?_ ?_
    · intro t it it' ⟨o, P, words⟩ ht e ⟨L, lP, I⟩
      dsimp only at L lP I
      simp only [setup.leaves.sums_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
        core.slice.index.SliceIndexRangeFullSlice.index_mut]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨b, hb⟩
      refine spec_bind (gather_spec nodes names weights t.val a b ha (by omega) ln lw fun l hl => ?_) fun ⟨u, heads, seeds⟩ G => ?_
      · rw [if_neg (by omega)]
        intro k hk
        rw [wt, getElem!_pos _ k (by simpa using hk)]
        interval_cases l <;> simp [Array.repeat]
      dsimp only at G ⊢
      have eu k (hk : k < K.val) l (hl : l < 4) : wt u k l = W k (4 * t.val + l) := by
        have := G l hl; simp only [W]
        split at this
        · next c => rw [if_pos ⟨c.2, hk⟩]; exact this.2.2 k hk
        · rw [if_neg (by omega)]; exact this k hk
      have su : Small u := fun k hk l hl => eu k hk l hl ▸ small ..
      refine spec_bind (V.new heads.val seeds.val hp) fun x hx => ?_
      generalize hg : (fun l : ℕ => turbo pre heads.val.val[l]!.val ((List.range 4).flatMap fun w : ℕ => le 8 (seeds.val.val[w]!.val[l]!).val)) = g at hx
      have lane k (hk : k < K.val) l (hl : l < 4) (φ : Flow → ℤ) : wt u k l * φ (g l) = W k (4 * t.val + l) * φ (f (4 * t.val + l)) := by
        rw [eu k hk l hl]
        by_cases c : 4 * t.val + l < names.length
        · have := G l hl
          rw [if_pos ⟨by omega, c⟩] at this
          congr 2
          rw [← hg]; simp only [f, stream]
          rw [this.1, ← GlazeLasting.Trees.bytes_four _ (by simp; have : nodes.length = nodes.val.length := rfl; omega)]
          congr 1
          · rw [getElem!_pos names.val _ c, getElem!_pos (nats names.val) _ (by simpa using c)]; simp [nats]
          · refine List.flatMap_congr fun j hj => ?_
            rw [this.2.1 j (List.mem_range.1 hj), List.drop_drop]; congr 4; omega
        · simp only [W]; rw [if_neg (by omega), zero_mul, zero_mul]
      have l96 : (Array.to_slice words.val).length = 96 := by simp [Array.to_slice]
      refine spec_bind (V.words (Array.to_slice words.val) hx) fun ⟨x', z⟩ ⟨rd, lz, hz⟩ => ?_
      dsimp only at rd lz hz ⊢
      rw [l96] at rd lz hz
      have ez : (Array.from_slice words.val z).val = z.val := by simp [Array.from_slice, show z.val.length = 96 from lz]
      have pc i (hi : i < 12) l (hl : l < 4) : piece (Array.from_slice words.val z) i l = third (g l) i := by
        have w1 := hz (8 * i + l) (by omega); have w2 := hz (8 * i + 4 + l) (by omega)
        rw [if_pos (by omega)] at w1 w2
        rw [piece, ez, w1, w2, third, show (8 * i + l) % 4 = l by omega, show (8 * i + 4 + l) % 4 = l by omega, show 0 + (8 * i + l) / 4 = 2 * i by omega,
          show 0 + (8 * i + 4 + l) / 4 = 2 * i + 1 by omega]
      refine spec_bind (parts_spec P ⟨Array.from_slice words.val z⟩ u _ (by simpa using lP) (by simp) su fun y hy => ?_) fun P' ⟨lP', I'⟩ => ?_
      · rw [I y (by simpa [lP] using hy)]; exact fits _ _ _ (by omega)
      refine spec_bind (new _ _ _ rd) fun s hs => spec_bind (draws_spec next count o u hs L su fun k _ i => room _ _ _ (by omega)) fun o' L' =>
        (spec_ok _).2 ⟨_, rfl, L'.congr fun k hk i _ => ?_, by simpa [lP] using lP', fun y hy => ?_⟩
      · rw [four_sum]; exact congrArg _ (sum_congr rfl fun l hl => lane k hk l (mem_range.1 hl) fun h => entry h i)
      · dsimp only
        rw [I' y (by simpa [lP] using hy), I y hy, four_sum]
        exact congrArg _ (sum_congr rfl fun l hl => by
          rw [pc _ (by omega) l (mem_range.1 hl), mul_comm]; exact lane _ (by omega) l (mem_range.1 hl) fun h => third h (y % 12))
    · intro it it' ⟨o, P, words⟩ e I
      simp only [setup.leaves.sums_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  refine spec_bind groups fun ⟨o, P⟩ ⟨L, lP, I⟩ => spec_mono (masks_spec o P L lP fun x hx => by rw [I x hx]; exact fits _ _ _ (by omega)) fun r ⟨L', M⟩ k s ms => ?_
  have hk : k < K.val := by simpa using (List.getElem?_eq_some_iff.1 ms).1
  obtain ⟨l1, v1⟩ := L' k s ms
  obtain ⟨l2, v2⟩ := M k hk s ms
  beta_reduce at v1 v2
  dsimp only at I
  refine ⟨List.ext_getElem (by simpa [longOf] using l1) fun i h1 h2 => ?_, List.ext_getElem (by simpa [masksOf] using l2) fun j h1 h2 => ?_⟩
  · have hi : i < count.val := by simpa using h2
    have := v1 i hi
    rw [getElem!_pos _ i (by omega), cut k hk _ _ (by omega)] at this
    rw [List.getElem_map, List.getElem_map, List.getElem_range]; exact this
  · have hj : j < 4 := by simpa using h2
    have := v2 j hj
    rw [getElem!_pos _ j (by omega), joinedAt, I _ (by omega), I _ (by omega), I _ (by omega), show 3 * (4 * k + j) / 12 = k by omega,
      show (3 * (4 * k + j) + 1) / 12 = k by omega, show (3 * (4 * k + j) + 2) / 12 = k by omega, show 3 * (4 * k + j) % 12 = 3 * j by omega,
      show (3 * (4 * k + j) + 1) % 12 = 3 * j + 1 by omega, show (3 * (4 * k + j) + 2) % 12 = 3 * j + 2 by omega, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib, sum_congr rfl (g := fun y => W k y * mask (f y) j) fun y _ => by rw [mask_eq]; ring, cut k hk _ _ (by omega)] at this
    rw [List.getElem_map, List.getElem_map, List.getElem_range]; exact this

end Refine.GlazeSamples.Leaves.Own
namespace Refine.GlazeSamples.Leaves
open Aeneas.Std.WP Own

theorem claim : Claim := fun {_ _ _} => ⟨label_spec, residue_spec, by
  simp only [glaze_lasting_samples.setup.leaves.Sums.empty, moulin_core.secret.Secret.new, Aeneas.Std.bind_tc_ok, spec_ok]; exact ⟨rfl, rfl⟩, sums_spec⟩

end Refine.GlazeSamples.Leaves
