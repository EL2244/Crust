import Refine.Nunatak.Proof.Keygen.Link
/-! # receive, for key generation and for an import -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)

theorem under_succ (f : Party → ℕ) (i : Party) : ∑ k : Party with k.val < i.val + 1, f k = ∑ k : Party with k.val < i.val, f k + f i := by
  fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_three]
theorem under_le (f : Party → ℕ) (n : ℕ) : ∑ k : Party with k.val < n, f k ≤ ∑ k, f k :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
theorem expected_at [nunatak.Ext] {job len last} (L : Lengths job len last) (s i j : Usize) {a b : Party} (hi : i.val = a) (hj : j.val = b) :
    nunatak.keygen.expected job s i j ⦃ n => n.val = if s.val = 0 then 0 else len (s.val - 1) a b ⦄ := by
  unfold nunatak.keygen.expected
  split
  · rename_i e; simp [e]
  · rename_i e
    have : s.val ≠ 0 := fun z => e (usize_ext.2 z)
    step as ⟨r, hr⟩
    have := L.spec r i j
    step with this as ⟨n, hn⟩
    rw [hn, hr, hi, hj, between_party, if_neg ‹_›]

variable {H : Hashes}
/-- An input cut into its messages. -/
structure Cut (H : Hashes) where
  (pre : ℕ → Party → Bytes → Bytes) (len : ℕ → Party → Party → ℕ) (st : State H) (x : Bytes)
namespace Cut
variable (C : Cut H) (i : Party)
def n : ℕ := if C.st.stage = 0 then 0 else C.len (C.st.stage - 1) i C.st.me
def head : ℕ := if C.st.stage = 0 then 0 else 1
def message : Bytes := (C.x.drop (C.head + ∑ k : Party with k.val < i.val, C.n k)).take (C.n i)
def tag : Bytes := (C.message i).drop (C.n i - 32)
def plain : Bytes := padded H C.st (C.st.stage - 1) i C.st.me (C.tag i) ((C.message i).take (C.n i - 32))
def part : Bytes := if C.st.stage ≤ 2 then C.message i else C.plain i
def Good : Prop := 3 ≤ C.st.stage → 0 < C.n i →
  C.tag i = tagOn H C.st (C.st.stage - 1) i C.st.me (C.pre (C.st.stage - 1) i (C.plain i) ++ C.plain i)
theorem opened : openWith H C.pre C.len C.st C.x =
    if ¬ (if C.st.stage = 0 then C.x = [] else C.x.head?.map Fin.val = some C.st.stage) then .error .Order
    else if C.x.length ≠ C.head + ∑ i, C.n i then .error .Malformed else if ∀ i, C.Good i then .ok C.part else .error .Mac := by
  unfold openWith
  by_cases z : C.st.stage = 0
  · have g : ∀ i, C.Good i := fun i a => by omega
    have p : C.part = fun _ => [] := by funext i; simp [part, message, n, z]
    by_cases e : C.x = [] <;> simp [z, e, g, p, head, n]
  · have en : C.n = fun i => C.len (C.st.stage - 1) i C.st.me := funext fun _ => if_neg z
    have eh : C.head = 1 := if_neg z
    simp only [z, if_false, ne_eq, en, eh]
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
    by_cases two : C.st.stage ≤ 2
    · rw [if_pos (by omega), if_pos (show ∀ i, C.Good i from fun i a => by omega)]
      congr 1; funext i
      simp only [part, message, en, eh, two, if_true]; rfl
    · have ep : C.part = C.plain := funext fun _ => if_neg two
      rw [if_neg (by omega), ep]
      refine if_congr (forall_congr' fun i => ?_) ?_ rfl
      · simp only [Good, plain, tag, message, en, eh, show 3 ≤ C.st.stage by omega, true_imp_iff]; rfl
      · congr 1; funext i
        simp only [plain, tag, message, en, eh]; rfl
theorem room (total : C.x.length = C.head + ∑ i, C.n i) : C.head + ∑ k : Party with k.val < i.val, C.n k + C.n i ≤ C.x.length := by
  have := under_le C.n (i.val + 1); rw [under_succ] at this; omega
theorem message_length (total : C.x.length = C.head + ∑ i, C.n i) : (C.message i).length = C.n i := by
  have := C.room i total
  rw [message, List.length_take, List.length_drop]; omega
theorem part_length (total : C.x.length = C.head + ∑ i, C.n i) :
    (C.part i).length = C.n i - if C.st.stage ≤ 2 then 0 else 32 := by
  have := C.message_length i total
  unfold part plain
  split
  · simpa
  · rw [padded_length, List.length_take]; omega
end Cut

abbrev Tuple (τ : Type) := Job × Usize × Usize × Std.Array U8 32#usize × Std.Array U8 32#usize ×
  Std.Array (Std.Array (alloc.vec.Vec U8) 3#usize) 2#usize × Std.Array (Std.Array U8 64#usize) 3#usize ×
  Std.Array (Std.Array U8 32#usize) 3#usize × Std.Array U8 64#usize × Std.Array (alloc.vec.Vec U32) 3#usize ×
  nunatak.keygen.Work × Std.Array U8 32#usize × alloc.vec.Vec U32 × alloc.vec.Vec U8 × alloc.vec.Vec U32 × τ
def tuple {τ : Type} (x : nunatak.keygen.Keygen) (h : Std.Array (Std.Array U8 64#usize) 3#usize) (t : τ) : Tuple τ :=
  (x.job, x.party, x.step, x.own, x.nonce, x.heard, h, x.keys, x.sid, x.pieces, x.work, x.rho, x.t, x.pk, x.t0, t)
/-- The state of the loop of receive after k senders. -/
def Scan (x : nunatak.keygen.Keygen) (C : Cut H) (k : ℕ) (y : Tuple (Std.Array (alloc.vec.Vec U8) 3#usize × Usize × Bool)) : Prop :=
  ∃ h parts a b, y = tuple x h (parts, a, b) ∧ a.val = C.head + ∑ i : Party with i.val < k, C.n i ∧
    (∀ i : Party, i.val < k → bytes (parts.val[i.val]!).val = C.part i) ∧ (b = true ↔ ∀ i : Party, i.val < k → C.Good i) ∧
    ∀ i : Party, bytes (h.val[i.val]!).val = if i.val < k ∧ 3 ≤ C.st.stage ∧ Carries x.job (C.st.stage - 1) i C.st.me
      then (C.part i).take 64 else bytes (x.held.val[i.val]!).val
/-- What the link asks of the lengths and of the prefix. -/
def Fitted (x : nunatak.keygen.Keygen) (pre : ℕ → Party → Bytes → Bytes) (len : ℕ → Party → Party → ℕ) (st : State H) : Prop :=
  3 ≤ st.stage → ∀ i : Party, (Carries x.job (st.stage - 1) i st.me → 96 ≤ len (st.stage - 1) i st.me) ∧
    (0 < len (st.stage - 1) i st.me → i ≠ st.me ∧ 32 ≤ len (st.stage - 1) i st.me ∧
    (∀ p ∈ finalIdx x.job (st.stage - 1) i st.me, (x.work.chains.val[p]!).val.length ≤ 384) ∧ ∀ body, pre (st.stage - 1) i body =
      (if Signs x.job i then (if Carries x.job (st.stage - 1) i st.me then body.take 64 else bytes (x.held.val[i.val]!).val)
        else []) ++ (finalIdx x.job (st.stage - 1) i st.me).elim [] fun p => bytes (x.work.chains.val[p]!).val)

variable [nunatak.Ext] {x : nunatak.keygen.Keygen} {C : Cut H} (R : Runs H) {last} (L : Lengths x.job C.len last)
  {incoming : Slice U8} (cx : C.x = bytes incoming.val) (me : x.party.val = C.st.me) (stage : x.step.val = C.st.stage)
  (hs : C.st.stage ≤ 9) (K : 3 ≤ C.st.stage → Keyed H x C.st) (link : Fitted x C.pre C.len C.st)
include L in
theorem cut_small (i : Party) : C.n i ≤ 2 ^ 16 := by
  have := L.small (C.st.stage - 1) i C.st.me
  unfold Cut.n; split <;> simp_all
include L me stage in
theorem cut_expected (i : Usize) (a : Party) (hi : i.val = a) : nunatak.keygen.expected x.job x.step i x.party ⦃ m =>
    m.val = C.n a ⦄ := by
  simpa only [stage, Cut.n] using expected_at L x.step i x.party hi me
include R L cx me stage hs K link in
theorem scan_step (total : C.x.length = C.head + ∑ i, C.n i)
    (k : Usize) (it it') (hk : k.val < 3) (en : nextOf it = ok (some k, it')) {h parts a b}
    (ha : a.val = C.head + ∑ i : Party with i.val < k.val, C.n i)
    (hparts : ∀ i : Party, i.val < k.val → bytes (parts.val[i.val]!).val = C.part i)
    (hb : b = true ↔ ∀ i : Party, i.val < k.val → C.Good i)
    (hh' : ∀ i : Party, bytes (h.val[i.val]!).val = if i.val < k.val ∧ 3 ≤ C.st.stage ∧ Carries x.job (C.st.stage - 1) i C.st.me
      then (C.part i).take 64 else bytes (x.held.val[i.val]!).val) :
    nunatak.keygen.Keygen.receive_loop1.body incoming it x.job x.party x.step x.own x.nonce x.heard h x.keys x.sid x.pieces
      x.work x.rho x.t x.pk x.t0 parts a b ⦃ r => ∃ s', r = cont (it', s') ∧ Scan x C (k.val + 1) s' ⦄ := by
  have big := usize_big
  have small : ∀ i, C.n i ≤ 2 ^ 16 := cut_small L
  have exp : ∀ (i : Usize) (a : Party), i.val = a → nunatak.keygen.expected x.job x.step i x.party ⦃ m => m.val = C.n a ⦄ :=
    cut_expected L me stage
  have mlen (i : Party) := C.message_length i total
  have room (i : Party) := C.room i total
  simp only [cx, bytes_length] at room
  obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨_, hk⟩, rfl⟩
  have lt (i : Party) : i.val < k.val + 1 ↔ i.val < k.val ∨ i = j := by rw [Fin.ext_iff]; omega
  have rm := room j
  rw [← hj, ← ha] at rm
  simp only [tuple, nunatak.keygen.Keygen.receive_loop1.body, en, bind_tc_ok, tag_len]
  have e := exp k j hj
  step with e as ⟨m, hm⟩
  have cut (lo hi : ℕ) (l : lo ≤ hi) (r : hi ≤ C.n j) :
      bytes (List.slice (a.val + lo) (a.val + hi) incoming.val) = ((C.message j).take hi).drop lo := by
    simp only [Cut.message, cx, ← hj, ← ha, List.slice, bytes_take, bytes_drop, List.take_take, Nat.min_eq_left r, List.drop_take,
      List.drop_drop]
    congr 1; omega
  have plainCase (c : ¬ (3 ≤ C.st.stage ∧ 0 < C.n j)) : (do
      let i2 ← a + m
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) incoming ⟨a, i2⟩
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      massert (k < 3#usize)
      let (v4, back) ← Array.index_mut_usize parts k
      let a8 ← Array.update (back v4) k v3
      let at1 ← a + m
      ok (cont (it', tuple x h (a8, at1, b))) : Result (ControlFlow _ (Tuple (Std.Array (alloc.vec.Vec U8) 3#usize × Bool)))) ⦃ r =>
        ∃ s', r = cont (it', s') ∧ Scan x C (k.val + 1) s' ⦄ := by
    step as ⟨i2, hi2⟩
    step as ⟨s, hs, _⟩
    step as ⟨v3, hv3⟩
    step
    step as ⟨v4, back, hv4, hback⟩
    step as ⟨a8, ha8⟩
    step as ⟨at1, hat⟩
    refine ⟨_, rfl, _, _, _, _, rfl, by rw [hat, ha, hm, hj, under_succ, Nat.add_assoc], fun i hi => ?_, ?_, fun i => ?_⟩
    · rw [ha8, hback]
      simp only [Array.set_val_eq, List.set_set]
      rw [set_bang (by simpa using hk)]
      rcases (lt i).1 hi with l | rfl
      · rw [if_neg (by omega), hparts i l]
      · have := cut 0 (C.n i) (Nat.zero_le _) le_rfl
        rw [if_pos hj.symm, hv3, hs, hi2, hm]
        refine this.trans ?_
        rw [List.drop_zero, List.take_of_length_le (mlen i).le]
        rw [Cut.part]
        split
        · rfl
        · have z : C.n i = 0 := by omega
          have := mlen i
          rw [z, List.length_eq_zero_iff] at this
          simp [Cut.plain, this, padded]
    · rw [hb]
      exact ⟨fun g i hi => ((lt i).1 hi).elim (g i) fun e => by rw [Cut.Good]; exact fun a b => absurd ⟨a, e ▸ b⟩ c,
        fun g i hi => g i (by omega)⟩
    · rw [hh' i]
      refine if_congr ⟨fun a => ⟨by omega, a.2⟩, fun a => ⟨((lt i).1 a.1).resolve_right ?_, a.2⟩⟩ rfl rfl
      rintro rfl
      have := (link a.2.1 i).1 a.2.2
      exact c ⟨a.2.1, by rw [Cut.n, if_neg (by omega)]; omega⟩
  split
  swap; · rename_i o; exact plainCase fun c => o (by scalar_tac)
  split
  swap; · rename_i o; exact plainCase fun c => o (by scalar_tac)
  rename_i three pos
  have three : 3 ≤ C.st.stage := by scalar_tac
  have pos : 0 < C.n j := by scalar_tac
  clear plainCase
  have nj : C.n j = C.len (C.st.stage - 1) j C.st.me := if_neg (by omega)
  obtain ⟨carry, rest⟩ := link three j
  rw [← nj] at carry rest
  obtain ⟨ne, wide, chains, hpre⟩ := rest pos
  have t3 := third_val ne
  have := C.st.me.isLt
  have : j.val ≠ C.st.me.val := fun e => ne (Fin.ext e)
  have := small j
  step as ⟨i2, hi2⟩
  step as ⟨key, hkey⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨place, hplace⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨tg, htg, ltg⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨s, hs, _⟩
  step as ⟨v3, hv3⟩
  step
  step as ⟨v4, back, hv4, hback⟩
  step as ⟨parts2, hparts2⟩
  step as ⟨v5, back1, hv5, hback1⟩
  step with deref_mut_spec as ⟨s1, back', hs1, hback'⟩
  have etag : bytes tg.val = C.tag j := by
    have := cut (C.n j - 32) (C.n j) (by omega) le_rfl
    rw [List.take_of_length_le (mlen j).le] at this
    rw [htg, show i6.val = a.val + (C.n j - 32) by omega, show i7.val = a.val + C.n j by omega, this]; rfl
  have ebody : bytes s1.val = (C.message j).take (C.n j - 32) := by
    have := cut 0 (C.n j - 32) (by omega) (by omega)
    rw [hs1, hv5, hparts2]
    simp only [Array.set_val_eq, List.getElem_set_self]
    rw [hv3, hs, show i9.val = a.val + (C.n j - 32) by omega]
    exact this
  have K' : Keyed H { x with held := h } C.st := ⟨(K three).party, (K three).sid, (K three).keys⟩
  have pd := pad_spec R K' key place tg s1 (r := C.st.stage - 1) (i := j) (j := C.st.me) (by omega) (by omega) (by omega)
    (by rw [← bytes_length, etag]; simp only [Cut.tag, List.length_drop, mlen]; omega)
  step with pd as ⟨s2, hs2⟩
  rw [etag, ebody] at hs2
  change _ = C.plain j at hs2
  have l2 : s2.val.length = C.n j - 32 := by rw [← bytes_length, hs2, Cut.plain, padded_length, List.length_take, mlen]; omega
  step as ⟨v7, hv7⟩
  have e7 : v7.val = s2.val := by rw [hv7, ← hback' s2]; simp [hback1]
  have th := take_held_spec (x := { x with held := h }) k v7.deref hk (by show 1 ≤ x.step.val; omega) (fun c => by
    have := carry (by rw [← hj, ← stage, ← me]; exact c)
    rw [deref_val, e7]; omega)
  step with th as ⟨y, hy, hheld⟩
  rw [stage, me, hj, deref_val, e7, hs2] at hheld
  generalize y.held = h' at hy hheld
  subst hy
  step as ⟨i10, hi10⟩
  step as ⟨v8, hv8⟩
  have e8 : v8.val = s2.val := by rw [hv8, ← hback' s2]; simp [hback1]
  have K'' : Keyed H { x with held := h' } C.st := ⟨(K three).party, (K three).sid, (K three).keys⟩
  have r10 : i10.val = C.st.stage - 1 := by omega
  have lt' := link_tag_spec R K'' i10 k x.party v8.deref hj me ne (by omega) (by rw [deref_val, e8]; omega)
    (by rw [r10]; exact chains)
  step with lt' as ⟨a8, ha8⟩
  step as ⟨s5, hs5⟩
  step as ⟨g, hg⟩
  step as ⟨at1, hat⟩
  have Pj : C.part j = C.plain j := if_neg (by omega)
  have old := hh' j
  rw [if_neg (by omega)] at old
  have epre : rawPre { x with held := h' } (C.st.stage - 1) j C.st.me = C.pre (C.st.stage - 1) j (C.plain j) := by
    rw [hpre, rawPre, hheld j j.isLt, old]; simp only [true_and]
  refine ⟨_, rfl, _, _, _, _, rfl, by rw [hat, ha, hm, hj, under_succ, Nat.add_assoc], fun i hi => ?_, ?_, fun i => ?_⟩
  · rw [hback1, hparts2, hback]
    simp only [Array.set_val_eq, List.set_set]
    rw [set_bang (by simpa using hk)]
    rcases (lt i).1 hi with l | rfl
    · rw [if_neg (by omega), hparts i l]
    · rw [if_pos hj.symm, hback', hs2, Pj]
  · rw [Bool.and_eq_true, hb, hg, hs5, Array.val_to_slice, ha8, r10, epre, deref_val, e8, hs2, etag]
    exact ⟨fun g i hi => ((lt i).1 hi).elim (g.1 i) fun e => by rw [Cut.Good, e]; exact fun _ _ => g.2.symm,
      fun g => ⟨fun i hi => g i (by omega), ((g j (by omega)) three pos).symm⟩⟩
  · rw [hheld i i.isLt, hh' i]
    by_cases e : i = j
    · subst e; simp only [Pj, three, hj, lt_irrefl, Nat.lt_succ_self, false_and, true_and, if_false]
    · have : i.val ≠ j.val := fun z => e (Fin.ext z)
      rw [if_neg (this ·.1)]
      exact if_congr (and_congr_left' (by omega)) rfl rfl
include R L cx me stage hs K link in
theorem receive_gen : nunatak.keygen.Keygen.receive x incoming ⦃ r x' =>
    Gives r (openWith H C.pre C.len C.st (bytes incoming.val)) fun parts P =>
      (∀ i : Party, bytes (parts.val[i.val]!).val = P i ∧ (P i).length =
        C.n i - if C.st.stage ≤ 2 then 0 else 32) ∧
      { x' with held := x.held } = x ∧
      ∀ i : Party, bytes (x'.held.val[i.val]!).val = if 3 ≤ C.st.stage ∧ Carries x.job (C.st.stage - 1) i C.st.me then (P i).take 64
        else bytes (x.held.val[i.val]!).val ⦄ := by
  have big := usize_big
  have small : ∀ i, C.n i ≤ 2 ^ 16 := cut_small L
  have exp : ∀ (i : Usize) (a : Party), i.val = a → nunatak.keygen.expected x.job x.step i x.party ⦃ m => m.val = C.n a ⦄ :=
    cut_expected L me stage
  have sum : ∑ i, C.n i ≤ 2 ^ 18 := by
    have := small 0; have := small 1; have := small 2
    rw [Fin.sum_univ_three]; omega
  have hh : C.head ≤ 1 := by unfold Cut.head; split <;> omega
  rw [← cx, C.opened]
  unfold nunatak.keygen.Keygen.receive
  step with this_round_spec as ⟨b, hb⟩
  rw [stage, ← cx] at hb
  split
  swap
  · rename_i o
    rw [if_pos (mt hb.2 o)]; exact (spec_ok _).2 rfl
  rename_i o
  rw [if_neg (not_not.2 (hb.1 o))]
  have h0 : (if x.step = 0#usize then ok 0#usize else ok 1#usize : Result Usize) ⦃ t => t.val = C.head ⦄ := by
    simp only [Cut.head, ← stage, usize_ext]; split <;> simp_all
  step with h0 as ⟨t, ht⟩
  have h1 : nunatak.keygen.Keygen.receive_loop0 ⟨0#usize, 3#usize⟩ x.job x.party x.step t ⦃ u => u.val = C.head + ∑ i, C.n i ⦄ := by
    unfold nunatak.keygen.Keygen.receive_loop0
    refine index_loop (fun y : Span × Usize => nunatak.keygen.Keygen.receive_loop0.body x.job x.party x.step y.1 y.2)
      (fun k u => u.val = C.head + ∑ i : Party with i.val < k, C.n i) _ _ _ _ (by simp) (by simp [ht]) ?_ ?_
    · intro k it it' u hk en hu
      obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨_, hk⟩, rfl⟩
      simp only [nunatak.keygen.Keygen.receive_loop0.body, en, bind_tc_ok]
      have e := exp k j hj
      step with e as ⟨m, hm⟩
      have := under_le C.n k.val
      have := small j
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, hu, hm, hj, under_succ, Nat.add_assoc]⟩
    · intro it it' u en hu
      simp only [nunatak.keygen.Keygen.receive_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [hu, Finset.filter_true_of_mem fun i _ => i.isLt]⟩
  step with h1 as ⟨u, hu⟩
  split
  · rename_i e
    rw [if_pos (by rw [← hu, cx]; simpa [usize_ext] using e)]; exact (spec_ok _).2 rfl
  rename_i e
  have total : C.x.length = C.head + ∑ i, C.n i := by rw [← hu, cx]; simpa [usize_ext] using e
  rw [if_neg (not_not.2 total)]
  step as ⟨p0, hp0⟩
  have h2 : nunatak.keygen.Keygen.receive_loop1 ⟨0#usize, 3#usize⟩ x.job x.party x.step x.own x.nonce x.heard x.held x.keys x.sid
      x.pieces x.work x.rho x.t x.pk x.t0 incoming p0 t true ⦃ y => ∃ h parts b, y = tuple x h (parts, b) ∧
        (∀ i : Party, bytes (parts.val[i.val]!).val = C.part i) ∧ (b = true ↔ ∀ i, C.Good i) ∧
        ∀ i : Party, bytes (h.val[i.val]!).val = if 3 ≤ C.st.stage ∧ Carries x.job (C.st.stage - 1) i C.st.me then (C.part i).take 64
          else bytes (x.held.val[i.val]!).val ⦄ := by
    unfold nunatak.keygen.Keygen.receive_loop1
    refine index_loop _ (Scan x C) _ _ _ _ (by simp) ⟨_, _, _, _, rfl, by simp [ht], by simp, by simp, by simp⟩ ?_ ?_
    · rintro k it it' _ hk en ⟨h, parts, a, b, rfl, ha, hparts, hb, hh'⟩
      exact scan_step R L cx me stage hs K link total k it it' hk en ha hparts hb hh'
    · rintro it it' _ en ⟨h, parts, a, b, rfl, -, hparts, hb, hh'⟩
      simp only [tuple, nunatak.keygen.Keygen.receive_loop1.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, _, _, _, rfl, fun i => hparts i i.isLt, hb.trans ⟨fun g i => g i i.isLt, fun g i _ => g i⟩,
        fun i => (hh' i).trans (if_congr (and_iff_right i.isLt) rfl rfl)⟩
  obtain ⟨_, e2, h, parts, b', rfl, hparts, hb', hh'⟩ := spec_imp_exists h2
  rw [e2]
  simp only [tuple, bind_tc_ok]
  step as ⟨b1, hb1⟩
  subst hb1
  split
  · rename_i g
    rw [if_pos (hb'.1 g)]
    exact (spec_ok _).2 ⟨fun i => ⟨hparts i, C.part_length i total⟩, rfl, hh'⟩
  · rename_i g
    rw [if_neg (mt hb'.2 g)]
    step with wipe_spec
    rfl

/-! ## Key generation -/

omit [nunatak.Ext] in
theorem jobs {roles : nunatak.Roles} {ρ : Roles} (h : IsRoles roles ρ) (r : ℕ) (i j : Party) :
    (Signs (.Generate roles) i ↔ ρ.symm i ≠ 0) ∧
    (i ≠ j → (Carries (.Generate roles) r i j ↔ ρ.symm i ≠ 0 ∧ ρ.symm j ≠ 0 ∧ r = (ρ.symm i).val + 1)) ∧
    (Carries (.Generate roles) r i j → i ≠ j) ∧
    (i ≠ j → finalIdx (.Generate roles) r i j = (finalOf r (ρ.symm i) (ρ.symm j)).map (·.val)) := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨i, rfl⟩ := ρ.surjective i
  obtain ⟨j, rfl⟩ := ρ.surjective j
  simp only [Signs, Carries, finalIdx, Joins, finalOf, a, b, c, Fin.val_inj, ρ.injective.eq_iff, ne_eq, Equiv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> simp <;> (try split_ifs) <;> simp_all
omit [nunatak.Ext] in
theorem carried_long (ρ : Roles) {r : ℕ} {i j : Party} (ne : i ≠ j) (a : ρ.symm i ≠ 0) (b : ρ.symm j ≠ 0)
    (e : r = (ρ.symm i).val + 1) : 64 ≤ bodyLength ρ r i j := by
  obtain ⟨i, rfl⟩ := ρ.surjective i
  obtain ⟨j, rfl⟩ := ρ.surjective j
  subst e
  simp only [ρ.injective.ne_iff, Equiv.symm_apply_apply] at ne a b ⊢
  fin_cases i <;> fin_cases j <;> simp_all [bodyLength]
omit [nunatak.Ext] in
/-- A signer that sends, after its first body, is one whose digest of the dealing the receiver holds. -/
theorem sender_known (ρ : Roles) {r : ℕ} {i j : Party} (two : 2 ≤ r) (pos : 0 < bodyLength ρ r i j) (a : ρ.symm i ≠ 0)
    (first : ¬ (ρ.symm j ≠ 0 ∧ r = (ρ.symm i).val + 1)) :
    (if ρ.symm j = 2 then 4 else if ρ.symm j = 1 ∧ ρ.symm i = 2 then 5 else 3) ≤ r + 1 := by
  obtain ⟨i, rfl⟩ := ρ.surjective i
  obtain ⟨j, rfl⟩ := ρ.surjective j
  simp only [Equiv.symm_apply_apply] at a first ⊢
  rcases Nat.lt_or_ge r 4 with l | l
  · obtain rfl | rfl : r = 2 ∨ r = 3 := by omega
    all_goals fin_cases i <;> fin_cases j <;> simp_all [bodyLength]
  · split_ifs <;> omega
omit [nunatak.Ext] in
theorem final_known {r : ℕ} {a b : Role} {p} (ne : a ≠ b) (e : finalOf r a b = some p) :
    p ≠ a ∧ p ≠ b ∧ (if p = 2 then 5 else 4) = r + 1 := by
  unfold finalOf at e
  split_ifs at e <;> cases e <;> fin_cases a <;> fin_cases b <;> simp_all
theorem receives (R : Runs H) : Receives H := by
  intro own x st incoming h
  obtain ⟨roles, job, hρ⟩ := h.job
  have L : Lengths x.job (messageLength st.roles) 9 := job ▸ lengths_generate R.sizes hρ
  have fit : Fitted x (prefixOf H own st) (messageLength st.roles) st := fun three i => by
    obtain ⟨signs, carries, apart, final⟩ := jobs hρ (st.stage - 1) i st.me
    rw [← job] at signs carries apart final
    have two : 2 ≤ st.stage - 1 := by omega
    refine ⟨fun c => ?_, fun pos => ?_⟩
    · obtain ⟨a, b, e⟩ := (carries (apart c)).1 c
      have := carried_long st.roles (apart c) a b e
      unfold messageLength; rw [if_pos ⟨two, by omega⟩]; omega
    have pos' : 0 < bodyLength st.roles (st.stage - 1) i st.me := by unfold messageLength at pos; split at pos <;> omega
    have ne : i ≠ st.me := by rintro rfl; simp [bodyLength] at pos'
    have chain (p) (e : finalOf (st.stage - 1) (st.roles.symm i) st.role = some p) :
        ∃ g, run H own (st.myDigests p) = some g ∧ bytes (x.work.chains.val[p.val]!).val = chainBytes g := by
      obtain ⟨-, b, c⟩ := final_known (st.roles.symm.injective.ne ne) e
      exact (h.finals p b (by omega)).2
    refine ⟨ne, by unfold messageLength; rw [if_pos ⟨two, pos'⟩]; omega, fun p e => ?_, fun body => ?_⟩
    · rw [final ne, Option.mem_def, Option.map_eq_some_iff] at e
      obtain ⟨p, e, rfl⟩ := e
      obtain ⟨g, -, e⟩ := chain p e
      rw [← bytes_length, e, chainBytes_length]
    · rw [final ne]
      unfold prefixOf
      dsimp only
      congr 1
      · by_cases z : st.roles.symm i = 0
        · rw [if_pos z, if_neg (by rw [signs]; exact not_not.2 z)]
        · rw [if_neg z, if_pos (signs.2 z)]
          refine if_ctx_congr (((carries ne).trans (and_iff_right z)).symm) (fun _ => rfl) fun c => ?_
          obtain ⟨δ, a, b⟩ := h.held _ z (by
            have := sender_known st.roles two pos' z (mt ((carries ne).trans (and_iff_right z)).2 c)
            exact le_trans this (by omega))
          rw [Equiv.apply_symm_apply] at b
          rw [a, b]; rfl
      · change _ = ((finalOf _ _ st.role).map _).elim _ _
        cases e : finalOf (st.stage - 1) (st.roles.symm i) st.role with
        | none => rfl
        | some p =>
          obtain ⟨g, a, b⟩ := chain p e
          simp only [Option.bind, a, Option.map, Option.elim, b]
  refine spec_mono (receive_gen (C := ⟨prefixOf H own st, messageLength st.roles, st, bytes incoming.val⟩) R L rfl h.place.1
    h.place.2.1 h.place.2.2.1 (Holds.keyed H h) fit) ?_
  rintro ⟨r, x'⟩ g
  change Gives r (opened H own st (bytes incoming.val)) _ at g
  change Gives r (opened H own st (bytes incoming.val)) _
  cases r <;> cases e : opened H own st (bytes incoming.val) <;> rw [e] at g <;> try exact g
  obtain ⟨a, b, c⟩ := g
  refine ⟨fun i => ⟨(a i).1, (a i).2.trans ?_⟩, b, fun i => (c i).trans (if_congr ?_ rfl rfl)⟩
  · simp only [Cut.n, messageLength]
    split_ifs <;> omega
  · obtain ⟨-, carries, apart, -⟩ := jobs hρ (st.stage - 1) i st.me
    rw [← job] at carries apart
    have z : i ≠ st.roles 0 ↔ st.roles.symm i ≠ 0 := not_congr (Equiv.symm_apply_eq _).symm
    dsimp only
    rw [z]
    refine ⟨fun ⟨t, c⟩ => ?_, fun ⟨ne, a, b, e⟩ => ?_⟩
    · obtain ⟨a, b, e⟩ := (carries (apart c)).1 c
      exact ⟨apart c, a, b, by omega⟩
    · have : (st.roles.symm i).val ≠ 0 := fun e => a (Fin.ext e)
      exact ⟨by omega, (carries ne).2 ⟨a, b, by omega⟩⟩
theorem sends (R : Runs H) : Sends H := by
  intro own x st out box l A stage O heads
  have big := usize_big
  have h := A ⟨BitVec.ofNat _ (x.step.val + 1)⟩ (usize_mk_val _ (by omega))
  obtain ⟨roles, job, hρ⟩ := h.job
  have nine := h.place.2.2.1
  refine send_gen R h.place.1 (fun two => ?_) (by omega) O fun two j m e => ?_
  · have K := Holds.keyed H h (by omega)
    exact ⟨K.party, K.sid, K.keys⟩
  have ne : st.me ≠ j := by rintro rfl; rw [O.1] at e; cases e
  obtain ⟨signs, -, -, final⟩ := jobs hρ x.step.val st.me j
  change x.job = _ at job
  rw [← job] at signs final
  rw [heads two j m e, rawPre, final ne]
  refine ⟨?_, fun p e => ?_⟩
  · congr 1
    · by_cases z : st.role = 0
      · rw [if_pos z, if_neg (by rw [signs]; exact not_not.2 z)]
      · rw [if_neg z, if_pos (signs.2 z)]
    · change _ = ((finalOf _ st.role _).map _).elim _ _
      cases finalOf x.step.val st.role (st.roles.symm j) <;> rfl
  · rw [Option.mem_def, Option.map_eq_some_iff] at e
    obtain ⟨p, e, rfl⟩ := e
    obtain ⟨a, -, c⟩ := final_known (st.roles.symm.injective.ne ne) e
    obtain ⟨g, -, e⟩ := (h.finals p a (by omega)).2
    rw [← bytes_length]
    exact (congrArg List.length e).trans_le (chainBytes_length g).le

end Refine.Nunatak.Keygen
