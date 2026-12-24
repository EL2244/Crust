import Refine.RimeWider.Proof.Piece
import Refine.RimeWider.Proof.Sets
import Refine.AllLive.Proof.Padded
/-! # padded.rs: cells, their sums, the test of seeds and the opening of a sum -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (slice_index slice_range fill_list drop_get word_six word_lt unpackAt_add unpackAt_drop unpackAt_take unpackAt_first)

theorem high_spec (bits : U32) (w : Poly) (hb : 10 ≤ bits.val ∧ bits.val ≤ 11) (hw : Red w) : padded.high bits w ⦃ y =>
    ∀ j < 256, (y.val[j]!).val = ((w.val[j]!).val + (w.val[j]!).val / 2 ^ 10) / 2 ^ (23 - bits.val) ⦄ :=
  AllLive.Tie.high_spec bits w hb hw
theorem padded_add_spec (x : Slice Poly) (bits : U32) (sum : Slice Poly) (hb : bits.val ≤ 11) (hl : x.val.length = sum.val.length) :
    padded.add x bits sum ⦃ y => y.val.length = sum.val.length ∧ AllUnder (2 ^ bits.val) y.val sum.val.length ∧
      ∀ p < 256 * sum.val.length, word y.val p = (word sum.val p + word x.val p) % 2 ^ bits.val ⦄ :=
  spec_mono (AllLive.Tie.padded_add_spec x bits sum hb hl) fun y ⟨h1, h2, h3⟩ =>
    ⟨h1, (show y.val.length = sum.val.length from h1) ▸ h2, h3⟩
namespace Ports
theorem subtract_spec (x : Slice Poly) (bits : U32) (sum : Slice Poly) (hb : bits.val ≤ 11) (hl : x.val.length = sum.val.length) :
    padded.subtract x bits sum ⦃ y => y.val.length = sum.val.length ∧ AllUnder (2 ^ bits.val) y.val y.val.length ∧
      ∀ p < 256 * sum.val.length, (word y.val p : ZMod (2 ^ bits.val)) = word sum.val p - word x.val p ⦄ :=
  AllLive.Tie.subtract_spec x bits sum hb hl
theorem middle_spec (bits : U32) (n : U64) (x : Poly) (hb : bits.val ≤ 11) (hn : n.val ≤ 25) (hx : Under (2 ^ 11) x) :
    padded.middle bits n x ⦃ y => ∀ j < 256,
      (y.val[j]!).val = (2 * (x.val[j]!).val + n.val) * q / 2 ^ (bits.val + 1) % q ⦄ :=
  AllLive.Tie.middle_spec bits n x hb hn hx

/-! ## Strings in parts of one length -/
theorem signers_few {ρ : Row} (h : ρ ∈ rows) : ρ.T ≤ 25 := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;> simp [ramp, grouped]
theorem H_length (φ : Fns) (label : String) (parts : List Bytes) (n : ℕ) : (φ.H label parts n).length = n := by
  simp [Fns.H, first]
theorem flatMap_length {α β : Type} (f : α → List β) (n : ℕ) (h : ∀ a, (f a).length = n) (l : List α) :
    (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring
theorem part_flatMap {α β : Type} (f : α → List β) (n : ℕ) (h : ∀ a, (f a).length = n) :
    ∀ (l : List α) (m : ℕ) (hm : m < l.length), ((l.flatMap f).drop (n * m)).take n = f l[m]
  | a :: l, 0, _ => by simp [List.take_left' (h a)]
  | a :: l, m + 1, hm => by
    rw [List.flatMap_cons, show n * (m + 1) = (f a).length + n * m by rw [h]; ring, ← List.drop_drop, List.drop_left]
    exact part_flatMap f n h l m (by simpa using hm)
/-- Value p of attempt m among the pads of the attempts from a on. -/
theorem pads_unpack (φ : Fns) (parts : ℕ → List Bytes) (bits a n m p : ℕ) (hm : m < n) (hp : p < 1536) :
    unpackAt ((List.range' a n).flatMap fun k => φ.H "commit-pad" (parts k) (192 * bits)) 0 bits (1536 * m + p) =
      (φ.flow "commit-pad" (parts (a + m))).unpack bits p := by
  have : bits * (p + 1) ≤ bits * 1536 := Nat.mul_le_mul_left _ hp
  rw [show 1536 * m + p = 8 * (192 * m) + p by ring, unpackAt_add, show 0 + bits * (192 * m) = 192 * bits * m + 0 by ring,
    ← unpackAt_drop, ← unpackAt_take _ (192 * bits) _ _ _ (by omega),
    part_flatMap _ _ (fun _ => H_length ..) _ m (by simpa using hm), List.getElem_range', one_mul, Fns.H,
    unpackAt_first _ _ _ _ (by omega)]
theorem idxOf_get (S : Parties) {m : ℕ} (hm : m < (members S).length) : (members S).idxOf (members S)[m] = m :=
  (Finset.sort_nodup _ _).idxOf_getElem m hm
theorem sum_members {M : Type} [AddCommMonoid M] (S : Parties) (f : ℕ → M) : ((members S).map f).sum = ∑ j ∈ S, f j := by
  rw [members, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

/-- The signer at place m, and its seed among the seeds of all signers. -/
theorem signer_at {g : Group} {S : Parties} (hS : g.ρ.Quorum S) (signers : Slice U16) (hs : nats signers.val = members S)
    (seeds : Slice U8) (m : Usize) (hm : m.val < signers.val.length) :
    signers.val.length = g.ρ.T ∧ ∃ h : m.val < (members S).length, (signers.val[m.val]!).val = (members S)[m.val] ∧
      1 ≤ (members S)[m.val] ∧ bytes ((seeds.val.drop (48 * m.val)).take 48) = Group.seedOf S (bytes seeds.val) (members S)[m.val] := by
  have l : signers.val.length = (members S).length := by rw [← hs, nats_length]
  have h : m.val < (members S).length := l ▸ hm
  refine ⟨by rw [l, members_length, hS.1], h, ?_, ?_, ?_⟩
  · simp only [← hs, nats, List.getElem_map, getElem!_pos signers.val m.val hm]
  · exact (Finset.mem_Icc.1 (hS.2 (mem_members.1 (List.getElem_mem h)))).1
  · rw [Group.seedOf, idxOf_get S h, bytes_take, bytes_drop, part]

end Ports
open Ports
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g)
  {S : Parties} (hS : g.ρ.Quorum S) (signers : Slice U16) (hs : nats signers.val = members S)
include hX hg hS hs
theorem unopened_spec (digests seeds : Slice U8) (hd : digests.val.length = 64 * g.ρ.T) (he : seeds.val.length = 48 * g.ρ.T) :
    padded.unopened x signers digests seeds
      ⦃ j => j.val = ((members S).find? (¬ g.Opens φ S (bytes digests.val) (bytes seeds.val) ·)).getD 0 ⦄ := by
  have hT := signers_few hg.row.listed
  have ls : signers.val.length = (members S).length := by rw [← hs, nats_length]
  generalize hB : (fun j => decide (¬ g.Opens φ S (bytes digests.val) (bytes seeds.val) j)) = bad
  have pos (t : ℕ) : ∀ j ∈ ((members S).take t).find? bad, 1 ≤ j := fun j hj =>
    (Finset.mem_Icc.1 (hS.2 (mem_members.1 (List.mem_of_mem_take (List.mem_of_find?_eq_some hj))))).1
  unfold padded.unopened padded.unopened_loop
  refine index_loop _ (fun t (f : U16) => f.val = (((members S).take t).find? bad).getD 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro m it it' f hm e I
    have hm' : m.val < signers.val.length := by simpa using hm
    obtain ⟨lT, h, e1, -, e3⟩ := signer_at hS signers hs seeds m hm'
    unfold padded.unopened_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index signers m hm') fun i ei => ?_
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    refine spec_bind (slice_range seeds i1 i3 (by omega) (by omega)) fun s hs' => ?_
    rw [show i3.val - i1.val = 48 by omega, f1] at hs'
    refine spec_bind (hX.commit x.gid i s) fun d hd' => ?_
    rw [hg.gid, ei, e1, hs', e3] at hd'
    rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.find?_append]
    split
    · rename_i z
      have none : ((members S).take m.val).find? bad = none := by
        rcases c : ((members S).take m.val).find? bad with _ | j
        · rfl
        · have := pos _ j c
          rw [c, z] at I; simp at I; omega
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
      step as ⟨i4, f4⟩
      step as ⟨i5, f5⟩
      step as ⟨i6, f6⟩
      refine spec_bind (slice_range digests i4 i6 (by omega) (by omega)) fun s2 hs2 => ?_
      rw [show i6.val - i4.val = 64 by omega, f4] at hs2
      have iff : d.to_slice.val = s2.val ↔ ¬ bad (members S)[m.val] := by
        rw [← hB, ← bytes_inj, to_slice_val, hd', hs2, bytes_take, bytes_drop]
        simp only [decide_eq_true_eq, not_not, Group.Opens, Group.digestOf, idxOf_get S h, part]
        rfl
      rw [ne_of_eq _ (slice_eq _ _)]
      simp only [bind_tc_ok]
      rw [none, Option.none_or]
      split
      · rename_i c
        have b : bad (members S)[m.val] = true := by
          by_contra nb
          simp [iff.2 nb] at c
        refine spec_bind (slice_index signers m hm') fun f1 ef => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [ef, e1, List.find?_cons, b]; rfl
      · rename_i c
        have b : bad (members S)[m.val] = false := by simpa using iff.1 (by simpa using c)
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [List.find?_cons, b, z]; rfl
    · rename_i z
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rcases c : ((members S).take m.val).find? bad with _ | j
      · rw [c] at I; exact absurd (UScalar.eq_of_val_eq I) z
      · rw [I, c]; rfl
  · intro it it' f e I
    unfold padded.unopened_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, List.take_of_length_le (by simp [ls])]
theorem open_spec (sum seeds : Slice U8) (a n : Usize) (hd : sum.val.length = g.sumLen) (he : seeds.val.length = 48 * g.ρ.T)
    (h : a.val + n.val ≤ g.ρ.K) : padded.open x signers sum seeds a n ⦃ w => w.val.length = 6 * n.val ∧ AllRed w.val (6 * n.val) ∧
      ∀ k < n.val, fqs 6 (w.val.drop (6 * k)) = g.opened φ S (bytes sum.val) (bytes seeds.val) (a.val + k) ⦄ := by
  have hT := signers_few hg.row.listed
  have ⟨_, _, b1, b2, _, _, hK⟩ := (tame hg.row.listed).session
  have eb := hg.row.session.2.1
  have ls : signers.val.length = (members S).length := by rw [← hs, nats_length]
  have lT : signers.val.length = g.ρ.T := by rw [ls, members_length, hS.1]
  rw [Group.sumLen] at hd
  generalize hP : (fun j k p => ((g.pad φ j (Group.seedOf S (bytes seeds.val) j) k p : ℕ) : ZMod (2 ^ g.ρ.bits))) = P
  unfold padded.open
  refine spec_bind (padded_len_spec hg.row) fun len hlen => ?_
  have m1 : len.val * a.val ≤ 2112 * 210 := Nat.mul_le_mul (by omega) (by omega)
  have m2 : len.val * (a.val + n.val) ≤ 2112 * 210 := Nat.mul_le_mul (by omega) (by omega)
  have m3 : len.val * (a.val + n.val) ≤ len.val * g.ρ.K := Nat.mul_le_mul_left _ h
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e1] at e2
  have m4 : i2.val - i.val = 32 * g.ρ.bits * (6 * n.val) := by rw [e2, ei, hlen, mul_add, Nat.add_sub_cancel_left]; ring
  refine spec_bind (slice_range sum i i2 (by rw [ei, e2, mul_add]; omega) (by rw [hd, e2, ← hlen]; exact m3)) fun s hs' => ?_
  have lsl : s.val.length = i2.val - i.val := by rw [hs', List.length_take, List.length_drop, hd, ← hlen]; omega
  rw [K_val]
  step as ⟨i3, e3⟩
  refine spec_bind (take_spec s x.row.bits i3 (by omega) (by omega) (by rw [lsl, m4, eb, e3])) fun w ⟨w1, w2, w3⟩ => ?_
  rw [eb] at w2 w3
  have w0 (m : ℕ) (hm : m < n.val) (p : ℕ) (hp : p < 1536) :
      word w.val (1536 * m + p) = unpackAt (bytes sum.val) 0 g.ρ.bits (1536 * (a.val + m) + p) := by
    have : g.ρ.bits * (1536 * m + p + 1) ≤ g.ρ.bits * (1536 * n.val) := Nat.mul_le_mul_left _ (by omega)
    rw [w3 _ (by omega), hs', bytes_take, bytes_drop, unpackAt_take _ _ _ _ _ (by rw [m4]; nlinarith), unpackAt_drop,
      show i.val + 0 = 0 + g.ρ.bits * (192 * a.val) by rw [ei, hlen]; ring, ← unpackAt_add,
      show 8 * (192 * a.val) + (1536 * m + p) = 1536 * (a.val + m) + p by omega]
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec Poly => y.val.length = 6 * n.val ∧ AllUnder (2 ^ g.ρ.bits) y.val y.val.length ∧
    ∀ m < n.val, ∀ p < 1536, (word y.val (1536 * m + p) : ZMod (2 ^ g.ρ.bits)) =
      word w.val (1536 * m + p) - ∑ j ∈ S, P j (a.val + m) p) ?_ fun y ⟨y1, y2, y3⟩ => ?_
  · unfold padded.open_loop0
    refine index_loop _ (fun t (y : alloc.vec.Vec Poly) => y.val.length = 6 * n.val ∧ AllUnder (2 ^ g.ρ.bits) y.val y.val.length ∧
      ∀ m < n.val, ∀ p < 1536, (word y.val (1536 * m + p) : ZMod (2 ^ g.ρ.bits)) =
        word w.val (1536 * m + p) - (((members S).take t).map (P · (a.val + m) p)).sum) _ _ _ w (by simp)
      ⟨by omega, by rw [w1]; exact w2, fun m hm p hp => by simp⟩ ?_ ?_
    · rintro j it it' y hj e ⟨l1, l2, l3⟩
      have hj' : j.val < signers.val.length := by simpa using hj
      obtain ⟨-, h', f1, -, f3⟩ := signer_at hS signers hs seeds j hj'
      unfold padded.open_loop0.body
      simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (slice_index signers j hj') fun u eu => ?_
      step as ⟨j1, g1⟩
      step as ⟨j2, g2⟩
      step as ⟨j3, g3⟩
      refine spec_bind (slice_range seeds j1 j3 (by omega) (by omega)) fun sd hsd => ?_
      rw [show j3.val - j1.val = 48 by omega, g1] at hsd
      refine spec_bind (hX.commitPad x.gid u sd a n len (by omega) (by omega)) fun pads hp => ?_
      rw [Same, hg.gid, eu, f1, hsd, f3, hlen] at hp
      have lp : pads.val.length = 192 * g.ρ.bits * n.val := by
        rw [← bytes_length, hp, flatMap_length _ _ (fun _ => H_length ..), List.length_range']
      rw [K_val]
      step as ⟨j4, g4⟩
      refine spec_bind (take_spec pads.deref x.row.bits j4 (by omega) (by omega)
        (by rw [deref_val, lp, eb, g4]; exact le_of_eq (by ring))) fun v ⟨v1, _, v3⟩ => ?_
      refine spec_bind (subtract_spec v.deref x.row.bits y.slice (by omega) (by rw [deref_val, v1, g4]; exact l1.symm))
        fun z ⟨z1, z2, z3⟩ => ?_
      rw [eb] at z2 z3 v3
      have z1' : z.val.length = 6 * n.val := z1.trans l1
      refine (spec_ok _).2 ⟨_, rfl, z1', z2, fun m hm p hp' => ?_⟩
      have lt : 1536 * m + p < 256 * y.slice.val.length := by rw [show y.slice.val.length = 6 * n.val from l1]; omega
      have k := z3 _ lt
      rw [deref_val, v3 _ (by omega), deref_val, hp, pads_unpack φ _ _ _ _ _ _ hm hp'] at k
      refine k.trans ?_
      rw [show word y.slice.val (1536 * m + p) = word y.val (1536 * m + p) from rfl, l3 m hm p hp', List.take_add_one,
        List.getElem?_eq_getElem h', Option.toList_some, List.map_append, List.sum_append, ← hP]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Group.pad]
      ring
    · rintro it it' y e ⟨l1, l2, l3⟩
      unfold padded.open_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, l1, l2, fun m hm p hp => ?_⟩
      rw [l3 m hm p hp, List.take_of_length_le (by simp [ls]), sum_members]
  · unfold padded.open_loop1
    refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => ∀ j < 256,
      (u.val[j]!).val = (2 * ((y.val[l]!).val[j]!).val + S.card) * q / 2 ^ (g.ρ.bits + 1) % q) _ _ y (by simp) (by simp) ?_ ?_) ?_
    · intro l it it' s _ hl e hs _ h2
      have hl' : l.val < y.val.length := by simpa using hl
      unfold padded.open_loop1.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (AllLive.Tie.Steer.vec_put s l (by omega)) ?_
      rintro ⟨u, back⟩ ⟨hu, hback⟩
      rw [← getElem!_pos s.val l.val, h2 _ (.inr le_rfl)] at hu
      have nn : (UScalar.cast .U64 signers.len).val = S.card := by
        rw [hS.1, ← lT]; have : signers.len.val = signers.val.length := by simp
        scalar_tac
      refine spec_bind (middle_spec x.row.bits _ u (by omega) (by rw [nn, hS.1]; omega) fun j hj =>
        (hu ▸ y2.2 _ hl' j hj).trans_le (Nat.pow_le_pow_right (by omega) b2)) fun z hz => ?_
      exact (spec_ok _).2 ⟨_, z, fun j hj => by rw [hz j hj, nn, eb, hu], hback z, rfl⟩
    · intro it it' s e
      simp [padded.open_loop1.body, e]
    · rintro z ⟨z1, z2, -⟩
      refine ⟨z1.trans y1, ⟨(z1.trans y1).ge, fun l hl j hj => ?_⟩, fun m hm => funext fun p => ?_⟩
      · rw [z2 l (by simp) (by simp; omega) j hj]; exact Nat.mod_lt _ (by norm_num)
      · have hp := p.isLt
        have lt : word y.val (1536 * m + p.val) < 2 ^ g.ρ.bits := word_lt y2 (by omega)
        have c : (word y.val (1536 * m + p.val) : ℤ) = ((unpackAt (bytes sum.val) 0 g.ρ.bits (1536 * (a.val + m) + p.val) : ℤ) -
            ∑ j ∈ S, (g.pad φ j (Group.seedOf S (bytes seeds.val) j) (a.val + m) p.val : ℤ)) % 2 ^ g.ρ.bits := by
          have k := y3 m hm p.val hp
          rw [w0 m hm p.val hp, ← hP] at k
          rw [← Int.emod_eq_of_lt (a := (word y.val (1536 * m + p.val) : ℤ)) (b := 2 ^ g.ρ.bits) (by positivity) (by exact_mod_cast lt)]
          have := (ZMod.intCast_eq_intCast_iff' (word y.val (1536 * m + p.val) : ℤ)
            ((unpackAt (bytes sum.val) 0 g.ρ.bits (1536 * (a.val + m) + p.val) : ℤ) -
              ∑ j ∈ S, (g.pad φ j (Group.seedOf S (bytes seeds.val) j) (a.val + m) p.val : ℤ)) (2 ^ g.ρ.bits)).1 (by push_cast; exact k)
          exact_mod_cast this
        have b : ((y.val[6 * m + p.val / 256]!).val[p.val % 256]!).val = word y.val (1536 * m + p.val) := (word_six _ _ _).symm
        rw [fqs, word, drop_get, z2 _ (by simp) (by simp; omega) _ (by omega), b, ZMod.natCast_mod, Group.opened]
        rw [← c, ← Int.cast_natCast]
        push_cast
        rfl
end Refine.RimeWider
