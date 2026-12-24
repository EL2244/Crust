import Refine.RimeEarned.Proof.Groups.Run.Kit
import Refine.RimeEarned.Proof.Groups.Rests
import Refine.RimeEarned.Statement.GroupsRunCalls
/-! # The state of a run -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
/-- The guard, on what the code holds. -/
def guardOf (x : groups.run.KeyGen) : Bytes := first (Hk "guard" [x.roots.val.flatMap (bytes ·.val), bytes x.seeds.own.val,
  x.seeds.shared.val.flatMap (bytes ·.val),
  (List.range (256 * x.share.val.length)).flatMap fun p => le 4 ((x.share.val[p / 256]!).val[p % 256]!).val,
    le 2 (x.i.val % 2 ^ 16), bytes x.run.val, bytes x.kem.val, bytes x.identity.val, bytes x.hedge.val, bytes x.own.val, bytes x.sid.val,
    bytes x.salt.val, bytes x.rho.val, bytes x.listed.val, bytes x.opening.val, bytes x.drawn.val]) 32
/-- A state whose guard is current. -/
def Guarded (x : groups.run.KeyGen) : Prop := x.share.val.length ≤ 15 ∧ bytes x.guard.val = guardOf x
/-- The links, by place among the other parties. -/
def Links (v : List groups.run.Link) (N i : ℕ) (y : ℕ → Bytes × Bytes) : Prop := v.length = N - 1 ∧
  ∀ a < N - 1, ∃ l, v[a]? = some l ∧ (bytes l.ct.val, bytes l.ss.val) = y (other i a)
/-- The roots of the pairs, and the sums modulo 2^32, by place among the other parties. -/
def Roots (x : groups.run.KeyGen) (u : Run) : Prop := x.roots.val.length = u.d.ρ.N - 1 ∧
  ∀ a < u.d.ρ.N - 1, bytes (x.roots.val[a]!).val = u.root (other u.k.i a)
def Sums (x : groups.run.KeyGen) (u : Run) : Prop := x.sums.val.length = 15 * (u.d.ρ.N - 1) ∧
  ∀ a < u.d.ρ.N - 1, Wraps 32 15 (part x.sums.val (15 * a) 15) ((u.k.sum (other u.k.i a)).getD 0)
/-- What holds in all rounds. -/
structure Core (x : groups.run.KeyGen) (u : Run) : Prop where
  (desc : IsDesc x.d u.d) (row : u.k.ρ = u.d.ρ) (party : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N)
  (identity : bytes x.identity.val = identitySeed u.seed) (hedge : bytes x.hedge.val = u.draw 4 0 32)
  (held : nats x.held.val = holding u.d.ρ (2 ^ u.k.i)) (dealers : nats x.dealers.val = (holding u.d.ρ (2 ^ u.k.i)).map (dealer u.d.ρ))
  (own : bytes x.seeds.own.val = u.k.own) (shared : x.seeds.shared.val.map (bytes ·.val) = (holding u.d.ρ (2 ^ u.k.i)).map u.k.shared)
/-- What the streams of a pair read. -/
structure Paired (x : groups.run.KeyGen) (u : Run) : Prop where
  (desc : IsDesc x.d u.d) (party : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N) (salt : bytes x.salt.val = u.k.salt) (roots : Roots x u) (ends : u.Ends)
/-- The states after the messages of rounds 1 to 4, but for the number of the round. -/
structure After1 (x : groups.run.KeyGen) (u : Run) : Prop extends Core x u where
  (kem : bytes x.kem.val = kemSeed u.seed) (run : bytes x.run.val = u.run) (mine : bytes x.own.val = u.own)
  (sent : Links x.sent.val u.d.ρ.N u.k.i u.sent) (roots : x.roots.val.length = u.d.ρ.N - 1) (sums : x.sums.val.length = 15 * (u.d.ρ.N - 1))
  (guard : Guarded x)
structure After2 (x : groups.run.KeyGen) (u : Run) : Prop extends Core x u where
  (run : bytes x.run.val = u.run) (sent : Links x.sent.val u.d.ρ.N u.k.i u.sent)
  (listed : bytes x.listed.val = u.listed ∧ u.listed.length = 64 * u.d.ρ.N) (sid : bytes x.sid.val = u.k.sid) (roots : Roots x u)
  (sums : x.sums.val.length = 15 * (u.d.ρ.N - 1)) (guard : Guarded x)
structure Late (x : groups.run.KeyGen) (u : Run) : Prop extends Core x u where
  (sid : bytes x.sid.val = u.k.sid) (salt : bytes x.salt.val = u.k.salt) (rho : bytes x.rho.val = u.rho) (drawn : bytes x.drawn.val = u.drawn)
  (share : Residues 7 x.share.val u.share) (roots : Roots x u) (guard : bytes x.guard.val = guardOf x)
structure After3 (x : groups.run.KeyGen) (u : Run) : Prop extends Late x u where
  (mine : bytes x.own.val = u.own) (opening : bytes x.opening.val = u.opening) (sums : Sums x u) (ends : u.Ends)
structure After4 (x : groups.run.KeyGen) (u : Run) : Prop extends Late x u where
  (listed : bytes x.listed.val = u.listed ∧ u.listed.length = 64 * u.d.ρ.N)
def Stands (x : groups.run.KeyGen) (u : Run) : Prop := x.round.val = u.round ∧
  (u.round = 1 ∧ After1 x u ∨ u.round = 2 ∧ After2 x u ∨ u.round = 3 ∧ After3 x u ∨ u.round = 4 ∧ After4 x u)
/-- A step gives a message and a state that meets P, with the same number of the round. -/
def Steps (P : groups.run.KeyGen → Run → Prop) (x : groups.run.KeyGen) (s : Except Why (Run × Bytes)) (r : Res (alloc.vec.Vec U8))
    (x' : groups.run.KeyGen) : Prop := Gives (fun v y => Same v y.2 ∧ P x' y.1 ∧ x'.round = x.round) r s
variable {x : groups.run.KeyGen} {u : Run}
theorem n_call (h : IsDesc x.d u.d) : groups.run.KeyGen.n x ⦃ r => r.val = u.d.ρ.N ∧ 19 ≤ u.d.ρ.N ∧ u.d.ρ.N ≤ 25 ⦄ :=
  spec_mono (class_n h.cls) fun _ hr => ⟨hr, by have := h.cls.three.nums.1; omega⟩
omit [rime_earned.Ext] in
theorem take_all {α : Type} (l : List α) : l.take l.length = l := List.take_length
theorem more_call (x : groups.run.KeyGen) {y l} (h : IsHk y "guard" l) : groups.run.KeyGen.more x y ⦃ z => IsHk z "guard" (l ++
    [le 2 (x.i.val % 2 ^ 16), bytes x.run.val, bytes x.kem.val, bytes x.identity.val, bytes x.hedge.val, bytes x.own.val, bytes x.sid.val,
    bytes x.salt.val, bytes x.rho.val, bytes x.listed.val, bytes x.opening.val]) ⦄ := by
  have n : groups.public.number x.i ⦃ a => bytes a.val = le 2 (x.i.val % 2 ^ 16) ⦄ := by
    simp only [groups.public.number, lift, bind_tc_ok, spec_ok, u16_to_le]; rw [UScalar.cast_val_eq]; rfl
  unfold groups.run.KeyGen.more
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind n fun a ha => spec_bind (h.absorb _) fun _ h1 => spec_bind (h1.absorb _) fun _ h2 => spec_bind (h2.absorb _) fun _ h3 =>
    spec_bind (h3.absorb _) fun _ h4 => spec_bind (h4.absorb _) fun _ h5 => spec_bind (h5.absorb _) fun _ h6 =>
    spec_bind (h6.absorb _) fun _ h7 => spec_bind (h7.absorb _) fun _ h8 => spec_bind (h8.absorb _) fun _ h9 =>
    spec_bind (h9.absorb _) fun _ h10 => spec_mono (h10.absorb _) fun _ h11 => ?_
  simpa only [Array.val_to_slice, ha, deref_val, List.append_assoc, List.cons_append, List.nil_append] using h11
theorem waiting_call (x : groups.run.KeyGen) (h : x.share.val.length ≤ 15) : groups.run.KeyGen.waiting x ⦃ r => bytes r.val = guardOf x ⦄ := by
  have := @usize_big
  unfold groups.run.KeyGen.waiting
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind (hk_spec _ "guard" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => ?_
  refine spec_bind (Pₘ := fun y => IsHk y "guard" [x.roots.val.flatMap (bytes ·.val)]) ?_ fun x1 h1 => spec_bind (h1.absorb _) fun x2 h2 => ?_
  · unfold groups.run.KeyGen.waiting_loop0
    refine index_loop _ (fun k y => IsHk y "guard" [(x.roots.val.take k).flatMap (bytes ·.val)]) _ _ _ _ (by simp) (by simpa [IsHk] using h0) ?_ ?_
    · rintro a it it' y ha e hy
      have ha : a.val < x.roots.val.length := by simpa using ha
      unfold groups.run.KeyGen.waiting_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
      refine spec_bind (vec_index _ a ha) fun w hw => spec_bind (hy.absorb _) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [take_succ_get _ _ ha, ← hw]; simpa [IsHk] using hz
    · rintro it it' y e hy
      unfold groups.run.KeyGen.waiting_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, take_all] at hy⟩
  refine spec_bind (Pₘ := fun y => IsHk y "guard" [x.roots.val.flatMap (bytes ·.val), bytes x.seeds.own.val,
    x.seeds.shared.val.flatMap (bytes ·.val)]) ?_ fun x3 h3 => ?_
  · unfold groups.run.KeyGen.waiting_loop1
    refine index_loop _ (fun k y => IsHk y "guard" [x.roots.val.flatMap (bytes ·.val), bytes x.seeds.own.val,
      (x.seeds.shared.val.take k).flatMap (bytes ·.val)]) _ _ _ _ (by simp) (by simpa [IsHk] using h2) ?_ ?_
    · rintro a it it' y ha e hy
      have ha : a.val < x.seeds.shared.val.length := by simpa using ha
      unfold groups.run.KeyGen.waiting_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
      refine spec_bind (vec_index _ a ha) fun w hw => spec_bind (hy.absorb _) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [take_succ_get _ _ ha, ← hw]; simpa [IsHk] using hz
    · rintro it it' y e hy
      unfold groups.run.KeyGen.waiting_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, take_all] at hy⟩
  step as ⟨n, hn⟩
  have hn : n.val = 256 * x.share.val.length := by simpa using hn
  refine spec_bind (Pₘ := fun y => IsHk y "guard" [x.roots.val.flatMap (bytes ·.val), bytes x.seeds.own.val,
    x.seeds.shared.val.flatMap (bytes ·.val),
    (List.range (256 * x.share.val.length)).flatMap fun p => le 4 ((x.share.val[p / 256]!).val[p % 256]!).val]) ?_ fun x4 h4 =>
      spec_bind (more_call _ h4) fun _ hm => spec_bind (hm.with _) fun x5 h5 => spec_mono (secret_call h5 _) fun r hr => by
        simpa [guardOf] using hr
  unfold groups.run.KeyGen.waiting_loop2
  refine index_loop _ (fun k y => IsHk y "guard" [x.roots.val.flatMap (bytes ·.val), bytes x.seeds.own.val,
    x.seeds.shared.val.flatMap (bytes ·.val), (List.range k).flatMap fun p => le 4 ((x.share.val[p / 256]!).val[p % 256]!).val])
    _ _ _ _ (by simp) (by simpa [IsHk] using h3) ?_ ?_
  · rintro p it it' y hp e hy
    unfold groups.run.KeyGen.waiting_loop2.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩
    refine spec_bind (vec_index _ i (by omega)) fun w hw => ?_
    step as ⟨j, hj⟩
    refine spec_bind (array_index w j (by simp; omega)) fun z hz => spec_bind (hy.absorb _) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hi, ← hj, ← hw, ← hz, ← u32_to_le]
    simpa only [IsHk, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc,
      Array.val_to_slice] using hy'
  · rintro it it' y e hy
    unfold groups.run.KeyGen.waiting_loop2.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hy⟩
theorem list_call (h : IsDesc x.d u.d) (hi : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N) (ho : bytes x.own.val = u.own) (b : Slice U8)
    (hb : 64 * u.d.ρ.N ≤ b.val.length) : groups.run.KeyGen.list x b ⦃ r x' => (∃ v, x' = { x with listed := v } ∧
      bytes v.val = (bytes b.val).take (64 * u.d.ρ.N)) ∧ Gives (fun _ _ => True) r (need (part (bytes b.val) (64 * u.k.i) 64 = u.own) .nobody) ⦄ := by
  have := @usize_big
  unfold groups.run.KeyGen.list
  refine spec_bind (n_call h) fun n ⟨hn, _, _⟩ => ?_
  step as ⟨i1, h1⟩
  step as ⟨s, hs, ls⟩
  step as ⟨v, hv⟩
  step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  have ev : bytes v.val = (bytes b.val).take (64 * u.d.ρ.N) := by rw [hv, hs, List.slice, List.drop_zero, bytes_take, Nat.sub_zero, h1, hn]
  have lv : v.val.length = 64 * u.d.ρ.N := by rw [← bytes_length, ev, List.length_take, bytes_length]; omega
  refine spec_bind (vec_range v i2 i4 64 (by omega) (by omega)) fun t ht => ?_
  have et : bytes t.val = part (bytes b.val) (64 * u.k.i) 64 := by
    rw [ht, bytes_part, ev, h2, hi.1, part, part, List.drop_take, List.take_take, min_eq_left (by omega)]
  simp only [Slice.Insts.CoreCmpPartialEqArray.eq, same_list, bind_tc_ok, ← et, ← ho, bytes_inj]
  split_ifs with c
  · exact (spec_ok _).2 ⟨⟨v, rfl, ev⟩, by rw [need_pos (by simpa using c)]; trivial⟩
  · exact (spec_ok _).2 ⟨⟨v, rfl, ev⟩, by rw [need_neg (by simpa using c)]; rfl⟩
theorem same_of_call (h : IsDesc x.d u.d) (hs : bytes x.sid.val = u.k.sid) (i j a : Usize) (hi : i.val < 64) (hj : j.val < 64)
    (ha : a.val < x.roots.val.length) {o} (hr : bytes (x.roots.val[a.val]!).val = u.root o) (l : groups.run.Link) :
    groups.run.KeyGen.same_of x i j a l ⦃ r => bytes r.val = u.same i.val j.val o (bytes l.ct.val, bytes l.ss.val) ⦄ := by
  unfold groups.run.KeyGen.same_of
  simp only [lift, bind_tc_ok]
  refine spec_bind (keyed_call _ "same" (by rw [Array.val_to_slice]; decide) (by simp) _ i j hi hj _ _ _) fun x0 h0 =>
    spec_bind (vec_index _ a ha) fun w hw => spec_bind (h0.with _) fun x1 h1 => spec_mono (secret_call h1 _) fun r e => ?_
  rw [e, Array.val_to_slice, Array.val_to_slice, hw, hr, hs, deref_val]; rfl
theorem paired_call (h : Paired x u) (lab : Slice U8) (t : String) (ht : bytes lab.val = ascii t) (hl : lab.length ≤ 40) (i j a : Usize)
    (hi : i.val < 64) (hj : j.val < 64) (ha : a.val < u.d.ρ.N - 1) : groups.run.KeyGen.paired x lab i j a
      ⦃ y => IsHk y t [u.k.salt, le 2 i.val, le 2 j.val, u.root (other u.k.i a.val)] ⦄ := by
  unfold groups.run.KeyGen.paired
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec lab t ht hl) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 => spec_bind (number_call i hi) fun b hb =>
    spec_bind (h1.with _) fun x2 h2 => spec_bind (number_call j hj) fun c hc => spec_bind (h2.with _) fun x3 h3 =>
    spec_bind (vec_index _ a (h.roots.1 ▸ ha)) fun w hw => spec_mono (h3.with _) fun y hy => ?_
  simpa only [List.nil_append, List.cons_append, Array.val_to_slice, hb, hc, hw, h.roots.2 _ ha, h.salt] using hy
omit [rime_earned.Ext] in
theorem mem_others {a : ℕ} (ha : a < u.d.ρ.N - 1) : other u.k.i a ∈ u.others :=
  List.nodup_range.mem_erase_iff.2 ⟨(other_lt ha).2, List.mem_range.2 (other_lt ha).1⟩
/-- P from i to j, where these are the party and party number a among the others, in either order. -/
theorem derived_call (h : Paired x u) (i j a : Usize) (ha : a.val < u.d.ρ.N - 1)
    (hij : i.val = u.k.i ∧ j.val = other u.k.i a.val ∨ i.val = other u.k.i a.val ∧ j.val = u.k.i) : groups.run.KeyGen.derived x i j a
      ⦃ r => Words 7 r.val (u.point i.val j.val (other u.k.i a.val)) ∧ ∀ p < 1792, u.point i.val j.val (other u.k.i a.val) p < prime ⦄ := by
  obtain ⟨nums, l7, -⟩ := h.desc.cls.three.nums
  have lt := (other_lt (i := u.k.i) ha).1
  have pi := h.party.2
  have rich : Rich (u.pointFlow i.val j.val (other u.k.i a.val)) 20 prime (256 * 7) := by
    have := h.ends _ (mem_others ha)
    rw [l7] at this
    rcases hij with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exacts [this.1, this.2.1]
  unfold groups.run.KeyGen.derived
  refine spec_bind (derives_call h.desc i j (by omega) (by omega)) fun b hb => spec_bind (Pₘ := fun y =>
    IsHk y (if Derives u.d.ρ i.val j.val then "point" else "cover") [u.k.salt, le 2 i.val, le 2 j.val, u.root (other u.k.i a.val)]) ?_ fun y hy => ?_
  · simp only [lift, bind_tc_ok, ← hb]
    split_ifs
    · exact paired_call h _ "point" (by rw [Array.val_to_slice]; decide) (by simp) i j a (by omega) (by omega) ha
    · exact paired_call h _ "cover" (by rw [Array.val_to_slice]; decide) (by simp) i j a (by omega) (by omega) ha
  step as ⟨m, hm, _⟩
  have hm : m.val = 2 ^ 20 := by rw [hm]; simp [U32.size, U32.numBits]
  step as ⟨m1, hm1⟩
  refine spec_bind (class_l h.desc.cls) fun l hl => spec_bind prime_val fun P hP => spec_mono
    (below_call hy m1 P 20 (by norm_num) (by omega) (by rw [hP]; decide) l (by omega) (by rw [hP, hl]; exact rich)) fun r hr => ?_
  rw [hP, hl] at hr; exact hr
theorem absorb_sums_call (h3 : Three ρ) {y t l} (h : IsHk y t l) (v : Slice SignedPoly) {X} (hv : Wraps 32 15 v.val X) :
    groups.run.absorb_sums y v ⦃ z => IsHk z t (l ++ [words ρ X]) ⦄ := by
  have := @usize_big
  have l15 := hv.1
  unfold groups.run.absorb_sums
  step as ⟨n, hn⟩
  step as ⟨o, ho, lo⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨n', hn'⟩
  have lo : o.val.length = 15360 := by simp [l15] at hn; rw [← hn]; exact lo
  have hn' : n'.val = 3840 := by simpa [l15] using hn'
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = words ρ X) ?_ fun r hr => spec_mono (h.absorb _) fun z hz => by
    rwa [deref_val, hr] at hz
  unfold groups.run.absorb_sums_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 15360 ∧
    bytes (r.val.take (4 * k)) = (List.range k).flatMap fun p => le 4 (X p % 2 ^ 32).toNat) _ _ _ _ (by simp) ⟨lo, rfl⟩ ?_ ?_
  · rintro c it it' r hc e ⟨a1, a2⟩
    unfold groups.run.absorb_sums_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    step as ⟨s, back, hs, ls, hback⟩
    step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
    refine spec_bind (slice_index v i3 (by omega)) fun w hw => spec_bind (array_index w i4 (by simp; omega)) fun z hz => ?_
    step as ⟨s2, e2⟩
    have ez : (IScalar.hcast .U32 z).val = (X c.val % 2 ^ 32).toNat := by
      have := hv.2 c.val (by omega)
      rw [← e3, ← e4, ← hw, ← hz] at this
      rw [IScalar.hcast_val_eq, ← this]; rfl
    have l4 : s2.val.length = 4 := by simp [e2]
    have eb : (back s2).val = r.val.setSlice! i.val s2.val := by rw [hback, vec_setSlice_val]
    refine ⟨_, rfl, by rw [eb, List.length_setSlice!, a1], ?_⟩
    rw [eb, setSlice_fit _ _ _ (by omega), List.range_succ, List.flatMap_append, List.flatMap_singleton, ← a2, ← ez, ← u32_to_le,
      List.take_left' (by simp [l4]; omega), bytes_append, hi, e2, Array.val_to_slice]
  · rintro it it' r e ⟨a1, a2⟩
    unfold groups.run.absorb_sums_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn', List.take_of_length_le (by omega)] at a2
    rw [a2, words, h3.nums.2.1, h3.nums.2.2.1]
theorem agree_call (h : Paired x u) (hs : Sums x u) (i j a : Usize) (ha : a.val < u.d.ρ.N - 1)
    (hij : i.val = u.k.i ∧ j.val = other u.k.i a.val ∨ i.val = other u.k.i a.val ∧ j.val = u.k.i) (e : Slice U8) :
    groups.run.KeyGen.agree x i j a e ⦃ r => bytes r.val = u.agree i.val j.val (other u.k.i a.val) (bytes e.val) ⦄ := by
  have := @usize_big
  obtain ⟨nums, l7, -⟩ := h.desc.cls.three.nums
  have lt := (other_lt (i := u.k.i) ha).1
  have pi := h.party.2
  have ls := hs.1
  unfold groups.run.KeyGen.agree
  simp only [lift, bind_tc_ok]
  refine spec_bind (paired_call h _ "agree" (by rw [Array.val_to_slice]; decide) (by simp) i j a (by omega) (by omega) ha) fun y hy =>
    spec_bind (class_polys h.desc.cls) fun n hn => ?_
  have : a.val * n.val ≤ 400 := by rw [hn]; omega
  step as ⟨i0, h0⟩; step as ⟨i1, h1⟩
  have : i1.val * n.val ≤ 400 := by rw [hn]; omega
  step as ⟨i2, h2⟩
  rw [hn] at h0 h2
  refine spec_bind (vec_range _ i0 i2 15 (by omega) (by omega)) fun s es => spec_bind (absorb_sums_call h.desc.cls.three hy s
    (by rw [es, h0, mul_comm]; exact hs.2 _ ha)) fun y1 hy1 => spec_bind (derived_call h i j a ha hij) fun w ⟨w1, w2⟩ =>
    spec_bind (packed_call _ (by rwa [deref_val]) fun p hp => (w2 p hp).trans (by decide)) fun k hk => spec_bind (hy1.with _) fun y2 hy2 =>
    spec_bind (hy2.with _) fun y3 hy3 => spec_mono (secret_call hy3 _) fun r hr => ?_
  rw [hr, deref_val, hk, Run.agree, l7]; rfl
end Rn
end Refine.RimeEarned.Groups
