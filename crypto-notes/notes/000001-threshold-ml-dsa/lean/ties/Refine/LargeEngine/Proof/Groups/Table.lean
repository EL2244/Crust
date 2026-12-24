import Refine.LargeEngine.Proof.Groups.Carried
/-! # The digests of the keys of three, and the MACs on them -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs Setup
set_option linter.unusedSimpArgs false

/-- The digest of the key of G, and the MAC from a to c on the digests of the keys that both hold. -/
def hashedIn (x : Grouping) (ks : List Bytes) (G : List ℕ) : Bytes :=
  digest "large-engine/group-hash" (ks[x.all.idxOf G]! ++ x.sid ++ G.flatMap (le 1))
def macIn (x : Grouping) (ks : List Bytes) (a c : ℕ) : Bytes :=
  short (x.pair (a + c - x.me)) "large-engine/group-echo" (x.sid ++ two a c ++ digest "large-engine/group-both"
    ((x.rest.filter (· ≠ a + c - x.me)).flatMap fun d => hashedIn x ks (triple3 (min (a + c - x.me) d) (max (a + c - x.me) d) x.me)))
/-- The table holds the digest of each group at both orders of its two other members. -/
def Table (x : Grouping) (ks : List Bytes) (T : alloc.vec.Vec Digest) : Prop := T.val.length = x.n * x.n ∧
  ∀ l < x.n, ∀ c < x.n, l ≠ x.me → c ≠ x.me → c ≠ l → bytes T.val[l * x.n + c]!.val = hashedIn x ks (triple3 (min l c) (max l c) x.me)
theorem place_inj {n a b c d : ℕ} (hb : b < n) (hd : d < n) (e : a * n + b = c * n + d) : a = c ∧ b = d := by
  have h := congrArg (· % n) e
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h
  exact ⟨Nat.eq_of_mul_eq_mul_right (show 0 < n by omega) (by omega), h⟩
theorem place_lt {n a b : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have := Nat.mul_le_mul_right n (show a + 1 ≤ n from ha)
  rw [Nat.succ_mul] at this; omega

variable [W : Fact Words64] {x : Grouping}
theorem table_spec (n me : Usize) (sid : Digest) (v : alloc.vec.Vec (Array U8 32#usize)) (all : alloc.vec.Vec (Array U8 3#usize))
    (T : zeroize.Zeroizing (alloc.vec.Vec Digest)) (hn : n.val = x.n) (hm : me.val = x.me) (hs : bytes sid.val = x.sid) (lt : x.me < x.n)
    (le : x.n ≤ 256) (ha : Lists all x.n x.me) (hv : v.val.length = all.val.length) (hT : T.val.val.length = x.n * x.n) :
    groups.Setup.echo_loop2 ⟨0#usize, all.len⟩ n me sid v all T ⦃ r => Table x (keyList v) r.val ⦄ := by
  have big := umax
  have la := ha.count
  have sq : x.n * x.n ≤ 256 * 256 := Nat.mul_le_mul le le
  unfold groups.Setup.echo_loop2
  refine index_loop _ (fun k (y : zeroize.Zeroizing (alloc.vec.Vec Digest)) => ∃ f : ℕ → Bytes,
    y.val.val.map (bytes ·.val) = (List.range (x.n * x.n)).map f ∧ ∀ a b, a < b → b < x.n → a ≠ x.me → b ≠ x.me →
      x.all.idxOf (triple3 a b x.me) < k → f (a * x.n + b) = hashedIn x (keyList v) (triple3 a b x.me) ∧
        f (b * x.n + a) = hashedIn x (keyList v) (triple3 a b x.me)) _ _ _ _ (by simp)
    ⟨fun i => bytes T.val.val[i]!.val, by rw [← hT]; exact map_range .., by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨f, h1, h2⟩
    have hi : i.val < all.val.length := by simpa using hi
    have ly : y.val.val.length = x.n * x.n := by simpa using congrArg List.length h1
    have eg := ha.at hi
    rw [getElem!_pos _ _ (la ▸ hi)] at eg
    obtain ⟨a, b, ab, bn, am, bm, eG⟩ := mem_groups.1 (List.getElem_mem (la ▸ hi))
    have ei : x.all.idxOf (triple3 a b x.me) = i.val := eG ▸ (groups_nodup ..).idxOf_getElem _ _
    rw [eG] at eg
    simp only [groups.Setup.echo_loop2.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨g, hg⟩
    step as ⟨k, hk⟩
    step as ⟨g', hg'⟩
    rw [← hg] at eg hg'
    subst hg'
    step with digest_spec _ _ label_hash as ⟨one, ho⟩
    have ho' : bytes one.val = hashedIn x (keyList v) (triple3 a b x.me) := by
      rw [ho, hashedIn, ei, ← eg, ← group_bytes, ← hs, getElem!_pos _ _ (by simpa [keyList, hv] using hi), hk]
      simp [joined, parts, Array.make, keyList]
    obtain ⟨p, q, r, e3⟩ : ∃ p q r, g'.val = [p, q, r] := List.length_eq_three.1 g'.property
    simp only [e3, nats, triple3, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eg
    have cast (u : U8) : (UScalar.cast .Usize u).val = u.val := by simp
    have flag (u : U8) : (UScalar.cast_fromBool .Usize (decide (UScalar.cast .Usize u = me))).val = if u.val = x.me then 1 else 0 := by
      by_cases c : u.val = x.me <;> simp [UScalar.eq_equiv, c, hm]
    step as ⟨u0, hu0⟩
    obtain rfl : u0 = p := by simp [hu0, e3]
    have f0 := flag u0
    step as ⟨u1, hu1⟩
    have ea : u1.val = a := by simp only [hu1, e3, f0]; split_ifs <;> simp <;> omega
    step as ⟨u2, hu2⟩
    obtain rfl : u2 = r := by simp [hu2, e3]
    have f2 := flag u2
    step as ⟨i8, hi8⟩
    · rw [f2]; split <;> simp
    rw [f2] at hi8
    step as ⟨u3, hu3⟩
    have eb : u3.val = b := by simp only [hu3, e3, hi8]; split_ifs <;> simp <;> omega
    have c1 := cast u1; have c3 := cast u3
    have p1 := place_lt (ab.trans bn) bn
    have p2 := place_lt bn (ab.trans bn)
    have : (UScalar.cast .Usize u1).val * n.val ≤ Usize.max := by rw [c1, ea, hn]; omega
    step as ⟨i10, hi10⟩
    rw [c1, ea, hn] at hi10
    step as ⟨i11, hi11⟩
    rw [c3, eb, hi10] at hi11
    step as ⟨_, back, _, hb⟩
    subst hb
    have : (UScalar.cast .Usize u3).val * n.val ≤ Usize.max := by rw [c3, eb, hn]; omega
    step as ⟨i12, hi12⟩
    rw [c3, eb, hn] at hi12
    step as ⟨i13, hi13⟩
    rw [c1, ea, hi12] at hi13
    step as ⟨_, back, _, hb⟩
    subst hb
    refine ⟨_, rfl, _, list_set (list_set h1 i11 one) i13 one, fun a' b' ab' bn' am' bm' c => ?_⟩
    rw [hi11, hi13, ho']
    by_cases d : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := d
      simp only [Function.update_apply, if_true, ite_self, and_self]
    · have c' : x.all.idxOf (triple3 a' b' x.me) ≠ i.val := fun c' => d (triple_inj (j := x.me) ab' ab (by
        rwa [← ei, Grouping.all, List.idxOf_inj (mem_groups.2 ⟨a', b', ab', bn', am', bm', rfl⟩)] at c'))
      have an := ab.trans bn; have an' := ab'.trans bn'
      rw [Function.update_of_ne fun h => by have := place_inj bn' an h; omega, Function.update_of_ne fun h => d (place_inj bn' bn h),
        Function.update_of_ne fun h => d (place_inj an' an h).symm, Function.update_of_ne fun h => by have := place_inj an' bn h; omega]
      exact h2 a' b' ab' bn' am' bm' (by omega)
  · rintro it it' y e ⟨f, h1, h2⟩
    simp only [groups.Setup.echo_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have ly : y.val.val.length = x.n * x.n := by simpa using congrArg List.length h1
    refine ⟨_, rfl, ly, fun l hl c hc lm cm cl => ?_⟩
    have p := place_lt hl hc
    have := congrArg (·[l * x.n + c]?) h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem (ly ▸ p), List.getElem?_range p, Option.map_some, Option.some_inj] at this
    rw [getElem!_pos _ _ (ly ▸ p), this]
    have key := h2 (min l c) (max l c) (by omega) (by omega) (by omega) (by omega) (by
      rw [vec_len_val, la]
      exact List.idxOf_lt_length_of_mem (mem_groups.2 ⟨_, _, by omega, by omega, by omega, by omega, rfl⟩))
    rcases Nat.le_total l c with d | d
    · rw [min_eq_left d, max_eq_right d] at key ⊢; exact key.1
    · rw [min_eq_right d, max_eq_left d] at key ⊢; exact key.2

theorem macs_spec (n me : Usize) (sid : Digest) (v : alloc.vec.Vec (Array U8 32#usize)) (z : zeroize.Zeroizing (alloc.vec.Vec U8))
    (T : zeroize.Zeroizing (alloc.vec.Vec Digest)) (out : alloc.vec.Vec U8) {ks : List Bytes} (hn : n.val = x.n) (hm : me.val = x.me)
    (hs : bytes sid.val = x.sid) (lt : x.me < x.n) (le : x.n ≤ 256) (hv : keyList v = (List.range x.n).map x.pair) (hT : Table x ks T.val)
    (hz : z.val.val = []) (ho : out.val = []) : groups.Setup.echo_loop3 ⟨0#usize, n⟩ n me sid v z T out ⦃ z' o =>
      bytes z'.val.val = x.rest.flatMap (macIn x ks · x.me) ∧ bytes o.val = x.rest.flatMap (macIn x ks x.me) ⦄ := by
  have big := umax
  have lv := keys_count hv
  have sq : x.n * x.n ≤ 256 * 256 := Nat.mul_le_mul le le
  unfold groups.Setup.echo_loop3 Ring3.rest
  refine index_loop _ (fun k (y : zeroize.Zeroizing (alloc.vec.Vec U8) × alloc.vec.Vec U8) => y.1.val.val.length ≤ 32 * k ∧
    y.2.val.length ≤ 32 * k ∧ bytes y.1.val.val = (others k x.me).flatMap (macIn x ks · x.me) ∧
    bytes y.2.val = (others k x.me).flatMap (macIn x ks x.me)) _ _ _ _ (by simp) (by simp [hz, ho]) ?_ ?_
  · rintro l it it' ⟨y, o⟩ hl e ⟨h1, h2, h3, h4⟩
    have hl : l.val < x.n := hn ▸ hl
    dsimp only at h1 h2 h3 h4
    have up : (l.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right _ hl
    have up' : (l.val + 1) * x.n = l.val * x.n + x.n := Nat.succ_mul ..
    have lT := hT.1
    simp only [groups.Setup.echo_loop3.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hn] at hi
    rw [hi1, hn] at hi2
    step as ⟨s, hs', ls⟩
    have ls : s.val.length = x.n := by simp only [Slice.length] at ls; omega
    step with flattened s (by simp [ls]; omega) as ⟨row, hrow⟩
    have er : bytes row.val = (List.range x.n).flatMap fun c => bytes T.val.val[l.val * x.n + c]!.val := by
      rw [hrow, flat_bytes, List.flatMap_def, map_range, ls]
      refine congrArg _ (List.map_congr_left fun c hc => ?_)
      have := List.mem_range.1 hc
      rw [getElem!_pos _ _ (ls ▸ this), getElem!_pos _ _ (by omega)]
      simp [hs', List.slice, hi]
    have lr : row.val.length = 64 * x.n := by rw [← bytes_length, er, flat_length (n := 64) fun _ _ => by simp, List.length_range]
    step as ⟨lo, hlo⟩
    have hlo' : lo.val = min l.val x.me := by rw [hlo, ← hm]; simp
    step as ⟨low, hlow⟩
    step as ⟨hi', hhi⟩
    have hhi' : hi'.val = max l.val x.me := by rw [hhi, ← hm]; simp
    have : hi'.val < x.n := by omega
    step as ⟨high, hhigh⟩
    split
    · rename_i c
      have c : l.val ≠ x.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans hm.symm)] at c
      have : lo.val < hi'.val := by omega
      step as ⟨s1, hs1, _⟩
      step as ⟨i5, hi5⟩
      step as ⟨s2, hs2, _⟩
      step as ⟨i6, hi6⟩
      step as ⟨s3, hs3, _⟩
      step with digest_spec _ _ label_both as ⟨both, hb⟩
      have eb : bytes both.val = digest "large-engine/group-both" ((x.rest.filter (· ≠ l.val)).flatMap fun d =>
          hashedIn x ks (triple3 (min l.val d) (max l.val d) x.me)) := by
        have w := row_without (fun c => bytes T.val.val[l.val * x.n + c]!.val) (n := x.n) (lo := lo.val) (hi := hi'.val) (by omega) (by omega)
          fun _ => by simp
        dsimp only at w
        rw [← er] at w
        have fl : (List.range x.n).filter (fun c => c ≠ lo.val ∧ c ≠ hi'.val) = x.rest.filter (· ≠ l.val) := by
          rw [Ring3.rest, others, List.filter_filter]
          exact List.filter_congr fun c _ => by rw [Bool.eq_iff_iff]; simp; omega
        have eq : ∀ c ∈ x.rest.filter (· ≠ l.val), bytes T.val.val[l.val * x.n + c]!.val =
            hashedIn x ks (triple3 (min l.val c) (max l.val c) x.me) := fun d hd =>
          have h := List.mem_filter.1 hd
          hT.2 _ hl d (mem_others.1 h.1).1 c (mem_others.1 h.1).2 (by simpa using h.2)
        rw [fl, List.flatMap_congr eq] at w
        rw [hb, ← w, ← hlow, ← hhigh, ← hi5, ← hi6]
        simp [joined, parts, Array.make, hs1, hs2, hs3, List.slice, bytes_take, bytes_drop]
      step as ⟨k, hk⟩
      have ek : bytes k.val = x.pair l.val := by rw [hk, key_at hv]
      step with short_spec k _ _ label_echo as ⟨m1, hm1⟩
      have e1 : bytes m1.val = macIn x ks x.me l.val := by
        rw [hm1, macIn, Nat.add_sub_cancel_left, ← eb, ek, ← hs, ← hm, ← two_cast]; simp [joined, parts, Array.make]
      step with extend_spec o m1.to_slice (by simp; omega) as ⟨o', ho'⟩
      step with short_spec k _ _ label_echo as ⟨m2, hm2⟩
      have e2 : bytes m2.val = macIn x ks l.val x.me := by
        rw [hm2, macIn, Nat.add_sub_cancel, ← eb, ek, ← hs, ← hm, ← two_cast]; simp [joined, parts, Array.make]
      step with extend_spec y.val m2.to_slice (by simp; omega) as ⟨y', hy'⟩
      refine ⟨_, rfl, by simp [hy']; omega, by simp [ho']; omega, ?_, ?_⟩
      · rw [others_flat, if_neg c, ← h3, ← e2, hy']; simp
      · rw [others_flat, if_neg c, ← h4, ← e1, ho']; simp
    · rename_i c
      have c : l.val = x.me := by rw [← hm]; simpa using c
      simp only [spec_ok]
      exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, by rw [others_flat, if_pos c, List.append_nil]; exact h3,
        by rw [others_flat, if_pos c, List.append_nil]; exact h4⟩
  · rintro it it' ⟨y, o⟩ e ⟨-, -, h3, h4⟩
    simp only [groups.Setup.echo_loop3.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hn ▸ h3, hn ▸ h4⟩

end Refine.LargeEngine.Proof.Threes
