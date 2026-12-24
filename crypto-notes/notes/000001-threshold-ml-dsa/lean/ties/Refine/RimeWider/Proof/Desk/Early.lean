import Refine.RimeWider.Proof.Desk.Tools
import Refine.AllLive.Proof.Coordinator.Committed
/-! # The steps of the coordinator up to the seeds -/
noncomputable section
namespace Refine.RimeWider.Desks
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-- The tests on the values: none is empty, and each has the length len. -/
theorem lengths (signers : Slice U16) (vs : Values) (len : Usize) {S : Parties} (hs : nats signers.val = members S)
    (h0 : 0 ∉ members S) (hl : vs.val.length = (members S).length) {n : ℕ} (hn : len.val = n) (no : [] ∉ owned vs.val) :
    coordinator.misfit signers vs len ⦃ j => (coordinator.require j = ok (.Ok ()) ∧ heard S (owned vs.val) (·.length = n) = .ok () ∧
      ∀ m (hm : m < vs.val.length), vs.val[m].val.length = n) ∨
      (coordinator.require j = ok (.Err (.Party j)) ∧ heard S (owned vs.val) (·.length = n) = .error (why (.Party j))) ⦄ := by
  refine spec_mono (misfit_spec signers vs len hs h0 hl) fun j hj => ?_
  rw [heard, need_pos no, ok_bind]
  rcases blame_cases (P := fun i => (valueOf S (owned vs.val) i).length = n) h0 (by simp [hn]) hj with ⟨a, b, c⟩ | ⟨a, b⟩
  · refine .inl ⟨require_zero a, b, fun m hm => ?_⟩
    have := fits_all (fits := (·.length = n)) c (hl ▸ hm)
    rwa [owned_get _ hm, bytes_length] at this
  · exact .inr ⟨require_some a, b⟩
theorem silent_heard {S : Parties} {v : List Bytes} (fits : Bytes → Prop) (h : [] ∈ v) : heard S v fits = .error (why .Nobody) := by
  rw [heard, need_neg (not_not.2 h), err_bind]; rfl
theorem take_succ_owned (vs : List (alloc.vec.Vec U8)) {n : ℕ} (h : n < vs.length) :
    (owned vs).take (n + 1) = (owned vs).take n ++ [bytes vs[n].val] := by
  rw [List.take_succ_eq_append_getElem (by rw [owned_length]; exact h), ← getElem!_pos, owned_get _ h]
/-- The digests, and the sum of the padded cells. -/
theorem sum_loop (vs : Values) (bits : U32) (k m : Usize) {B K : ℕ} (eb : bits.val = B) (eK : k.val = K) (b10 : 10 ≤ B) (b11 : B ≤ 11)
    (k210 : K ≤ 210) (n64 : vs.val.length ≤ 64) (fit : ∀ j (hj : j < vs.val.length), vs.val[j].val.length = 64 + 192 * B * K)
    (zero : alloc.vec.Vec Poly) (hm : m.val = 6 * K) (hz : zero.val = List.replicate m.val (Array.repeat 256#usize 0#u32)) :
    coordinator.Session.committed_loop ⟨0#usize, vs.len⟩ vs bits k (alloc.vec.Vec.new U8) zero ⦃ ds tot =>
      ds.val.length = 64 * vs.val.length ∧ bytes ds.val = (owned vs.val).flatMap (·.take 64) ∧ tot.val.length = 6 * K ∧
      AllUnder (2 ^ B) tot.val (6 * K) ∧ ∀ p < 1536 * K, word tot.val p = ((owned vs.val).map (unpackAt · 64 B p)).sum % 2 ^ B ⦄ := by
  have big := usize_big
  unfold coordinator.Session.committed_loop
  let I (n : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec Poly) := s.1.val.length = 64 * n ∧
    bytes s.1.val = ((owned vs.val).take n).flatMap (·.take 64) ∧ s.2.val.length = 6 * K ∧
    AllUnder (2 ^ B) s.2.val (6 * K) ∧
    ∀ p < 1536 * K, word s.2.val p = (((owned vs.val).take n).map (unpackAt · 64 B p)).sum % 2 ^ B
  have z0 (l : ℕ) (hl : l < 6 * K) (j : ℕ) (hj : j < 256) : ((zero.val[l]!).val[j]!).val = 0 := by
    have e : zero.val[l]! = Array.repeat 256#usize 0#u32 := by
      rw [hz, hm, getElem!_pos (List.replicate _ _) l (by simpa using hl), List.getElem_replicate]
    rw [e, Array.repeat_val, getElem!_pos (List.replicate _ _) j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]; rfl
  refine spec_mono (index_loop _ I (I vs.val.length) _ _ _ (by simp) ⟨by simp, by simp, by rw [hz]; simp [hm],
    ⟨by rw [hz]; simp [hm], fun l hl j hj => by rw [z0 l hl j hj]; positivity⟩,
    fun p hp => by rw [word, z0 _ (by omega) _ (by omega)]; simp⟩ ?_ ?_) ?_
  rotate_right
  · rintro ⟨ds, tot⟩ ⟨l1, b1, l2, u2, w2⟩
    rw [List.take_of_length_le (by rw [owned_length])] at b1 w2
    exact ⟨l1, b1, l2, u2, w2⟩
  · rintro i it it' ⟨ds, tot⟩ hi e ⟨l1, b1, l2, u2, w2⟩
    have hi : i.val < vs.val.length := by simpa using hi
    have li := fit _ hi
    dsimp only at l1 b1 l2 u2 w2
    unfold coordinator.Session.committed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, K_val, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨u, hu⟩
    have lu : u.val.length = 64 + 192 * B * K := by rw [hu]; exact li
    step as ⟨s, hs, _⟩
    replace hs : s.val = u.val.take 64 := by rw [hs, List.slice]; simp
    refine spec_bind (extend_spec _ _ (by rw [hs, List.length_take]; omega)) fun ds' hd => ?_
    step as ⟨u', hu'⟩
    refine spec_bind (AllLive.Tie.vec_tail u' _ (by rw [hu']; show 64 ≤ _; omega)) fun t ht => ?_
    refine spec_bind (Usize.mul_spec (by rw [eK]; show 6 * _ ≤ _; omega)) fun m' hm' => ?_
    have hm' : m'.val = 6 * K := by rw [hm', eK]; rfl
    refine spec_bind (take_spec t _ m' (by omega) (by omega) (by
      rw [ht, List.length_drop, hu', li, eb, hm']; show _ ≤ 64 + _ - 64
      rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring))) fun x ⟨x1, _, x3⟩ => ?_
    refine spec_bind (padded_add_spec _ _ _ (by omega) (by simp only [deref_val]; exact (x1.trans hm').trans l2.symm))
      fun w ⟨y1, y2, y3⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_, y1.trans l2, ?_, fun p hp => ?_⟩
    · show ds'.val.length = _
      rw [hd, List.length_append, hs, List.length_take]; omega
    · show bytes ds'.val = _
      rw [hd, bytes_append, b1, take_succ_owned _ hi, List.flatMap_append, hs, bytes_take, hu]; simp
    · rw [← eb, ← l2]; exact y2
    · refine (y3 p (by show p < 256 * tot.val.length; omega)).trans ?_
      show (word tot.val p + _) % _ = _
      rw [w2 p hp, deref_val, x3 p (by omega), ht, bytes_drop, AllLive.Tie.unpackAt_drop, hu', eb, take_succ_owned _ hi, List.map_append,
        List.sum_append, Nat.mod_add_mod]; simp
  · rintro it it' ⟨ds, tot⟩ e h
    unfold coordinator.Session.committed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩

variable [rime_wider.Ext] {φ : Fns} {y : group.Group} {g : Group} (hg : IsGroup φ y g)
include hg
theorem committed_spec (s : U64) (vs : Values) : coordinator.Session.committed y s vs
    ⦃ (Gives IsDesk · (Desk.committed φ g (setOf s.val) (owned vs.val))) ⦄ := by
  have hr := hg.row.listed
  have ⟨t3, tn, n64, _⟩ := (tame hr).sizes
  have ⟨_, _, b10, b11, _, _, k210⟩ := (tame hr).session
  have big := usize_big
  have wr : 192 * g.ρ.bits * g.ρ.K ≤ 192 * 11 * 210 := Nat.mul_le_mul (by omega) k210
  have eb := hg.row.session.2.1
  have eK := hg.row.session.2.2.2.1
  have ⟨_, et, en, _⟩ := hg.row.sizes
  unfold coordinator.Session.committed Desk.committed
  refine spec_bind (members_spec s) fun signers hsig => ?_
  generalize hS : setOf s.val = S at *
  have ls : signers.val.length = S.card := by rw [← nats_length, hsig, members_length]
  have lead : coordinator.leader signers.deref ⦃ i => 0 < S.card → i.val ∈ S ⦄ := by
    unfold coordinator.leader
    step as ⟨b, hb⟩
    split <;> rename_i c
    · exact (spec_ok _).2 fun k => absurd (hb ▸ c : signers.deref.length = 0) (by simp only [Slice.length, deref_val]; omega)
    · have pos : 0 < signers.val.length := Nat.pos_of_ne_zero fun k => c (hb ▸ (by simpa [Slice.length] using k))
      step as ⟨i, hi⟩
      rw [← mem_members, hi, ← hsig]
      simp only [deref_val]
      exact List.mem_map_of_mem (List.getElem_mem _)
  refine spec_bind lead fun i hi => spec_bind (quorum_spec _ _ s i (by omega)) fun b hb => ?_
  rw [hS, et, en] at hb
  split <;> rename_i c
  swap
  · rw [spec_ok, need_neg fun k => c (hb.2 ⟨k.1.1, k.1.2, hi (by rw [k.1.1]; omega)⟩), err_bind]; rfl
  have hq : g.ρ.Quorum S := ⟨(hb.1 c).1, (hb.1 c).2.1⟩
  have h0 := zero_not_mem hq
  dsimp only
  split <;> rename_i c'
  · rw [spec_ok, need_neg fun k => ?_, err_bind]; · rfl
    have := k.2; rw [owned_length, ← hq.1, ← ls] at this; scalar_tac
  have lv : vs.val.length = g.ρ.T := by rw [← hq.1, ← ls]; scalar_tac
  rw [need_pos ⟨hq, by rw [owned_length, lv]⟩, ok_bind]
  refine spec_bind (padded_len_spec hg.row) fun pl hpl =>
    spec_bind (Usize.mul_spec (by rw [hpl, eK, mul_comm]; omega)) fun len hlen => ?_
  have hlen : len.val = 192 * g.ρ.bits * g.ρ.K := by rw [hlen, hpl, eK, mul_comm]
  refine spec_bind (silent_spec vs) fun r hr' => ?_
  by_cases no : [] ∈ owned vs.val
  · simp only [hr', if_pos no, try_err, passed_on, bind_tc_ok, spec_ok, silent_heard _ no, err_bind]; rfl
  simp only [hr', if_neg no, try_ok, bind_tc_ok]
  step as ⟨all, hall⟩
  refine spec_bind (lengths _ vs all (by rw [deref_val]; exact hsig) h0 (by rw [lv, members_length, hq.1]) (n := 64 + g.sumLen)
    (by rw [hall, hlen]; rfl) no) fun j hj => ?_
  rcases hj with ⟨a, e, fit⟩ | ⟨a, e⟩
  swap
  · simp only [a, e, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; rfl
  simp only [a, e, ok_bind, try_ok, bind_tc_ok, K_val, Std.lift, alloc.vec.Vec.deref_mut]
  unfold Group.sumLen at fit
  refine spec_bind (Usize.mul_spec (by rw [eK]; show 6 * _ ≤ _; omega)) fun m hm => ?_
  have hm : m.val = 6 * g.ρ.K := by rw [hm, eK]; rfl
  refine spec_bind (AllLive.Tie.copies_spec core.clone.CloneU32 (fun _ => rfl) _ _) fun zero hz => ?_
  refine spec_bind (sum_loop vs _ _ m eb eK b10 b11 k210 (by omega) fit zero hm hz) ?_
  rintro ⟨ds, tot⟩ ⟨l1, b1, l2, u2, w2⟩
  simp only [uncurry_apply_pair]
  step as ⟨sum, hsum⟩
  have lsum : sum.val.length = 192 * g.ρ.bits * g.ρ.K := by rw [hsum]; simp [hlen]
  refine spec_bind (put_spec tot.deref _ _ _ (by omega) (by omega) (by rw [deref_val, l2, eb]; exact u2)
    (by rw [deref_val, l2, eb]; show 0 + _ ≤ sum.val.length; rw [lsum]; exact le_of_eq (by ring))) fun out ⟨o1, _⟩ => ?_
  have lp (f : ℕ → ℕ) : (packed g.ρ.bits (6 * g.ρ.K) f).length = 192 * g.ρ.bits * g.ρ.K := by
    rw [packed_eq, AllLive.Tie.packed_length]; ring
  rw [deref_val, l2, eb, packed_eq, AllLive.Tie.packed_congr fun p hp => w2 p (by omega), ← packed_eq] at o1
  have o1 : bytes out.val = (bytes sum.val).take 0 ++ _ ++ (bytes sum.val).drop (0 + _) := o1
  rw [lp, List.drop_of_length_le (by rw [bytes_length]; omega), List.take_zero, List.nil_append, List.append_nil] at o1
  have ld : ((owned vs.val).flatMap (·.take 64)).length = 64 * g.ρ.T := by rw [← b1, bytes_length, l1, lv]
  have mu : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by simp [bytes]; rfl
  have lo := lp fun p => ((owned vs.val).map (unpackAt · 64 g.ρ.bits p)).sum % 2 ^ g.ρ.bits
  generalize packed g.ρ.bits (6 * g.ρ.K) _ = σ at o1 lo ⊢
  exact (spec_ok _).2 (gives_ok ⟨⟨hg.gid, hr⟩, rfl, ⟨hS, hsig, hq⟩, ⟨b1, ld⟩, ⟨o1, lo⟩, mu,
    ⟨rfl, fun h => absurd h (by show ¬ 3 ≤ 1; omega)⟩, ⟨.nil, Nat.zero_le _, fun _ h => nomatch h⟩, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩)

variable (hX : Computes φ) {x : coordinator.Session} {d : Desk} (hs : IsDesk x d) (fit : d.gid = g.gid φ → d.ρ = g.ρ)
include hX hs
theorem reveal_spec (ctx msg : Slice U8) :
    x.reveal y ctx msg ⦃ r x' => Moves Same IsDesk d (d.reveal φ g (bytes ctx.val) (bytes msg.val)) r x' ⦄ := by
  have ⟨t3, tn, n64, _⟩ := (tame hs.gid.2).sizes
  have ⟨_, _, b10, b11, _, _, k210⟩ := (tame hs.gid.2).session
  have big := usize_big
  have wr : 192 * d.ρ.bits * d.ρ.K ≤ 192 * 11 * 210 := Nat.mul_le_mul (by omega) k210
  have l : x.signers.len.val = d.S.card := by rw [vec_len_val, ← nats_length, hs.set.2.1, members_length]
  unfold coordinator.Session.reveal Desk.reveal
  rw [← l]
  rcases gate hs hg 1#u8 x.signers.len with ⟨e, a, b, -, st, -⟩ | ⟨e, a | ⟨a, b⟩⟩
  rotate_left
  · erw [e]; simp only [a, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  · erw [e]; simp only [a, b, try_ok, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  erw [e]
  simp only [a, b, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (mu_spec hX hg ctx msg) fun r hr => ?_
  generalize g.mu φ (bytes ctx.val) (bytes msg.val) = m at hr
  rcases r with mu | err <;> rcases m with w | m <;> try exact hr.elim
  swap
  · obtain rfl : why err = w := hr
    simp only [try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  have l1 : x.digests.val.length = 64 * d.ρ.T := by rw [← bytes_length, hs.digests.1, hs.digests.2]
  have l2 : x.sum.val.length = 192 * d.ρ.bits * d.ρ.K := by rw [← bytes_length, hs.sum.1, hs.sum.2]
  simp only [try_ok, bind_tc_ok, Std.lift, ok_bind]
  refine spec_bind (to_vec_spec _) fun o ho => ?_
  have l0 : o.val.length = 8 := by rw [ho]; simp
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun o1 h1 =>
    spec_bind (extend_spec _ _ (by rw [h1, List.length_append, deref_val, deref_val]; omega)) fun o2 h2 => (spec_ok _).2 (moves_ok ?_ ?_)
  · show bytes o2.val = _
    rw [h2, h1, ho, bytes_append, bytes_append, deref_val, deref_val, hs.digests.1, hs.sum.1, to_slice_val, u64_to_le, ← hs.set.1,
      bitset_setOf (by scalar_tac)]
  · exact ⟨hs.gid, rfl, hs.set, hs.digests, hs.sum, hr, ⟨hs.seeds.1, fun h => absurd h (by show ¬ 3 ≤ 2; omega)⟩, hs.picks,
      fun _ => hs.early (by rw [st]; decide), hs.counts⟩
include fit
theorem revealed_spec (vs : Values) :
    x.revealed y vs ⦃ r x' => Moves Same IsDesk d (d.revealed φ g (owned vs.val)) r x' ⦄ := by
  have ⟨t3, tn, n64, _⟩ := (tame hs.gid.2).sizes
  have big := usize_big
  unfold coordinator.Session.revealed coordinator.Session.revealed_loop Desk.revealed
  rw [owned_length, show vs.val.length = vs.len.val by simp]
  rcases gate hs hg 2#u8 vs.len with ⟨e, a, b, gid, st, lv⟩ | ⟨e, a | ⟨a, b⟩⟩
  rotate_left
  · erw [e]; simp only [a, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  · erw [e]; simp only [a, b, try_ok, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  erw [e]
  have hq := hs.set.2.2
  have h0 := zero_not_mem hq
  have lv : vs.val.length = d.ρ.T := by rw [← hq.1, ← lv]; simp
  simp only [a, b, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (silent_spec vs) fun r hr' => ?_
  by_cases no : [] ∈ owned vs.val
  · simp only [hr', if_pos no, try_err, passed_on, bind_tc_ok, spec_ok, silent_heard _ no, err_bind]; exact moves_err hs
  simp only [hr', if_neg no, try_ok, bind_tc_ok]
  refine spec_bind (lengths _ vs _ (by rw [deref_val]; exact hs.set.2.1) h0 (by rw [lv, members_length, hq.1]) (n := 48) rfl no)
    fun j hj => ?_
  rcases hj with ⟨a, e, len⟩ | ⟨a, e⟩
  swap
  · simp only [a, e, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  simp only [a, e, ok_bind, try_ok, bind_tc_ok]
  refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec U8) => v.val.length = 48 * n ∧ bytes v.val = ((owned vs.val).take n).flatten)
    (fun v : alloc.vec.Vec U8 => v.val.length = 48 * d.ρ.T ∧ bytes v.val = (owned vs.val).flatten) _ _ _ (by simp) ⟨by simp, by simp⟩
    ?_ ?_) fun seeds ⟨lseeds, hseeds⟩ => ?_
  · rintro i it it' v hi e ⟨l, b⟩
    have hi : i.val < vs.val.length := by simpa using hi
    have li := len _ hi
    unfold coordinator.Session.revealed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    refine spec_bind (extend_spec _ _ (by rw [deref_val, hu]; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hw, List.length_append, deref_val, hu]; omega
    · rw [hw, bytes_append, b, take_succ_owned _ hi, List.flatten_append, deref_val, hu]; simp
  · rintro it it' v e ⟨l, b⟩
    unfold coordinator.Session.revealed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [lv] using l, by rw [b, List.take_of_length_le (by simp [owned_length])]⟩
  have eρ := fit gid
  refine spec_bind (unopened_spec hX hg (eρ ▸ hq) _ (by rw [deref_val]; exact hs.set.2.1) _ _
    (by rw [deref_val, ← bytes_length, hs.digests.1, hs.digests.2, eρ]) (by rw [deref_val, lseeds, eρ])) fun k hk => ?_
  rw [deref_val, deref_val, hs.digests.1, hseeds] at hk
  rcases blame_cases (P := g.Opens φ d.S d.digests (owned vs.val).flatten) h0 (by simp) hk with ⟨a, b, -⟩ | ⟨a, b⟩
  swap
  · simp only [require_some a, b, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err (e := .Party k) hs
  simp only [require_zero a, b, try_ok, bind_tc_ok, vec_clone, spec_ok, ok_bind]
  exact moves_ok hseeds ⟨hs.gid, rfl, hs.set, hs.digests, hs.sum, hs.mu, ⟨hseeds, fun _ => by
    show List.length _ = _; rw [← hseeds, bytes_length, lseeds]⟩, hs.picks, fun _ => hs.early (by rw [st]; decide), hs.counts⟩
end Refine.RimeWider.Desks
