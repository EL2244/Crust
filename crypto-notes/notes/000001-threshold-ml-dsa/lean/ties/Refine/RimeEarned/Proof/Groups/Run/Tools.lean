import Refine.RimeEarned.Proof.Groups.Describe
import Refine.RimeEarned.Statement.GroupsRun
import Refine.Mldsa.Proof.EncodeBase
import Refine.Mldsa.Proof.Verify
/-! # Tools and the public hashes of a run -/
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
theorem try_gives {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Except Why δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hk : ∀ a b, P a b → s = .ok b → f (.Continue a) ⦃ (Gives Q · (g b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gives Q · (s >>= g)) ⦄ := by
  rcases r with a | e <;> rcases s with w | b <;> simp only [gives_ok, gives_err, gives_ok_err, gives_err_ok] at h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; exact hk a b h rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hb]; exact (spec_ok _).2 h
theorem leave {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem branch_ok {α : Type} (v : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res α) = ok (.Continue v) := rfl
theorem branch_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) := rfl
theorem cases_of {α β : Type} {P : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s) :
    (∃ a b, r = .Ok a ∧ s = .ok b ∧ P a b) ∨ ∃ e, r = .Err e ∧ s = .error (why e) := by
  cases r <;> cases s
  · exact h.elim
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, congrArg _ (Eq.symm h)⟩
  · exact h.elim
omit [rime_earned.Ext] in section
theorem ok_bind {α β : Type} (v : α) (f : α → Except Why β) : (Except.ok v >>= f) = f v := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem same_list (l m : List U8) : core.cmp.sameList core.cmp.PartialEqU8 l m = ok (decide (l = m)) := by
  unfold core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) l m
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
/-- A loop with a measure that the state does not show. -/
theorem ghost_loop {α β : Type} (body : α → Result (ControlFlow α β)) (I : ℕ → α → Prop) (post : β → Prop)
    (hs : ∀ k x, I k x → body x ⦃ r => (∃ y, r = done y ∧ post y) ∨ ∃ x' k', r = cont x' ∧ k' < k ∧ I k' x' ⦄) (k : ℕ) (x : α) (h : I k x) :
    loop body x ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => if h : ∃ k, I k x then Nat.find h else 0) (fun x => ∃ k, I k x) _ _ _ ?_ ⟨k, h⟩
  intro x hx
  refine spec_mono (hs _ x (Nat.find_spec hx)) ?_
  rintro _ (⟨y, rfl, hy⟩ | ⟨x', k', rfl, lt, hi⟩)
  · exact hy
  · refine ⟨⟨k', hi⟩, ?_⟩
    simp only [dif_pos hx, dif_pos (⟨k', hi⟩ : ∃ k, I k x')]
    exact (Nat.find_min' _ hi).trans_lt lt
theorem slice_range {T : Type} (b : Slice T) (i j : Usize) (n : ℕ) (hj : j.val = i.val + n) (hb : j.val ≤ b.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) b ⟨i, j⟩ ⦃ s => s.val = part b.val i.val n ⦄ := by
  step as ⟨s, h1, h2⟩
  rw [h1, hj, List.slice, part, Nat.add_sub_cancel_left]
theorem vec_range {T : Type} (b : alloc.vec.Vec T) (i j : Usize) (n : ℕ) (hj : j.val = i.val + n) (hb : j.val ≤ b.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) b ⟨i, j⟩ ⦃ s => s.val = part b.val i.val n ⦄ := by
  step as ⟨s, h1, h2⟩
  rw [h1, hj, List.slice, part, Nat.add_sub_cancel_left]
theorem part_len {α : Type} {b : List α} {i n : ℕ} (h : i + n ≤ b.length) : (part b i n).length = n := by simp [part]; omega
theorem owned_get (l : List (alloc.vec.Vec U8)) (j : ℕ) : (owned l)[j]! = bytes (l[j]!).val := by
  simp only [owned, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
theorem words_get {n v X} (h : Words n v X) {l c : ℕ} (hl : l < n) (hc : c < 256) : (((v[l]!).val[c]!).val : ℤ) = X (256 * l + c) := by
  have := h.2 (256 * l + c) (by omega)
  rwa [show (256 * l + c) / 256 = l by omega, show (256 * l + c) % 256 = c by omega] at this
theorem words_of {n} {v : List Poly} {X : ℕ → ℤ} (hl : v.length = n) (h : ∀ l < n, ∀ c < 256, (((v[l]!).val[c]!).val : ℤ) = X (256 * l + c)) :
    Words n v X := ⟨hl, fun p hp => by rw [h _ (by omega) _ (by omega), Nat.div_add_mod]⟩
theorem words_ri {n v X} (h : Words n v X) {l : ℕ} (hl : l < n) : ri v[l]! = (polys n X)[l] :=
  Vector.ext fun c hc => by simp only [ri, polys, Vector.getElem_ofFn, words_get h hl hc]
theorem read_eq (f : ℕ → Fin 256) (i n : ℕ) : Mldsa.read f i n = part (first f (i + n)) i n :=
  List.ext_getElem (by simp [Mldsa.read, part]) fun j _ _ => by simp [Mldsa.read, first, part]
theorem first_take (f : ℕ → Fin 256) {n k : ℕ} (h : k ≤ n) : (first f n).take k = first f k := by
  simp [first, ← List.map_take, List.take_range, h]
theorem packed_succ (e n : ℕ) (X : ℕ → ℤ) :
    packed e (n + 1) X = packed e n X ++ simpleBitPack (Vector.ofFn fun i : Fin 256 => X (256 * n + i)) (2 ^ e - 1) := by
  have e (k : ℕ) : (polys k X).toList = (List.range k).map fun l => Vector.ofFn fun i : Fin 256 => X (256 * l + i) :=
    List.ext_getElem (by simp) fun j _ _ => by simp only [polys, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, List.getElem_range]
  unfold packed
  rw [e, e, List.range_succ, List.map_append, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
theorem packed_congr (e n : ℕ) {X Y : ℕ → ℤ} (h : ∀ p < 256 * n, X p = Y p) : packed e n X = packed e n Y := by
  have : polys n X = polys n Y := Vector.ext fun l hl => Vector.ext fun c hc => by
    simp only [polys, Vector.getElem_ofFn]; exact h _ (by omega)
  rw [packed, packed, this]
end
theorem number_call (i : Usize) (h : i.val < 64) : groups.public.number i ⦃ a => bytes a.val = le 2 i.val ⦄ := by
  simp only [groups.public.number, lift, bind_tc_ok, spec_ok, u16_to_le]
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
theorem named_call (x : U32) : groups.public.named x ⦃ a => bytes a.val = le 8 x.val ⦄ := by
  simp only [groups.public.named, lift, bind_tc_ok, spec_ok, u64_to_le]; rfl
theorem secret_call {x t l} (h : IsHk x t l) (N : Usize) : groups.public.secret N x ⦃ a => bytes a.val = first (Hk t l) N.val ⦄ := by
  unfold groups.public.secret
  step as ⟨o, ho⟩
  exact spec_bind h.finish fun s hs => squeeze_array hs o
theorem keyed_call (lab : Slice U8) (t : String) (ht : bytes lab.val = ascii t) (hl : lab.length ≤ 40) (nm) (i j : Usize)
    (hi : i.val < 64) (hj : j.val < 64) (more ct : Slice U8) (ss) : groups.public.keyed lab nm i j more ct ss
      ⦃ x => IsHk x t (linked (bytes nm.val) i.val j.val (bytes more.val) (bytes ct.val, bytes ss.val)) ⦄ := by
  unfold groups.public.keyed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec lab t ht hl) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 => spec_bind (number_call i hi) fun a ha =>
    spec_bind (h1.with _) fun x2 h2 => spec_bind (number_call j hj) fun b hb => spec_bind (h2.with _) fun x3 h3 =>
    spec_bind (h3.with _) fun x4 h4 => spec_bind (h4.with _) fun x5 h5 => spec_mono (h5.with _) fun x6 h6 => ?_
  simpa [linked, ha, hb] using h6
variable {x : groups.describe.Description} {d : Description}
theorem coin_call (h : IsDesc x d) (j : Usize) (hj : j.val < 64) (c : Slice U8) :
    groups.public.coin x j c ⦃ a => bytes a.val = d.coin j.val (bytes c.val) ⦄ := by
  unfold groups.public.coin
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "coin" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (number_call j hj) fun a ha => spec_bind (h1.with _) fun x2 h2 => spec_bind (h2.with _) fun x3 h3 =>
    spec_mono h3.digest fun r hr => ?_
  simpa [Description.coin, ha, h.did] using hr
theorem view_call (h : IsDesc x d) (c : Slice U8) : groups.public.view x c ⦃ a => bytes a.val = d.view (bytes c.val) ⦄ := by
  unfold groups.public.view
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "view" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (h1.with _) fun x2 h2 => spec_mono h2.digest fun r hr => ?_
  simpa [Description.view, h.did] using hr
theorem commitment_call (sid) (j : Usize) (hj : j.val < 64) (c : Slice U8) :
    groups.public.commitment sid j c ⦃ a => bytes a.val = commitment (bytes sid.val) j.val (bytes c.val) ⦄ := by
  unfold groups.public.commitment
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "commit" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (number_call j hj) fun a ha => spec_bind (h1.with _) fun x2 h2 => spec_bind (h2.with _) fun x3 h3 =>
    spec_mono h3.digest fun r hr => ?_
  simpa [commitment, ha] using hr
theorem kid_call (c : Slice U8) : groups.public.kid c ⦃ a => bytes a.val = first (Hk "id" [bytes c.val]) 64 ⦄ := by
  unfold groups.public.kid
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "id" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_mono h1.digest fun r hr => by simpa using hr
theorem toss_call (x : groups.describe.Description) (sid) (c : Slice U8) : groups.public.toss x sid c ⦃ rho salt =>
    bytes rho.val = (toss (bytes sid.val) (bytes c.val)).take 32 ∧ bytes salt.val = (toss (bytes sid.val) (bytes c.val)).drop 32 ⦄ := by
  unfold groups.public.toss
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (hk_spec _ "toss" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (h1.with _) fun x2 h2 => spec_bind h2.finish fun s hs => spec_bind (Mldsa.squeeze_spec s _ hs) fun ⟨s1, y⟩ ⟨a1, a2, a3⟩ =>
    spec_bind (Mldsa.squeeze_spec s1 _ a3) fun ⟨s2, z⟩ ⟨b1, b2, _⟩ => spec_bind (matrix_seed_spec _ _) fun r hr => (spec_ok _).2 ?_
  simp only [Array.val_to_slice, Array.repeat_val, List.length_replicate, List.nil_append, List.cons_append] at a1 a2 b1 b2
  refine ⟨?_, ?_⟩
  · rw [hr, Array.from_slice_val _ _ a1, a2, toss, first_take _ (by norm_num)]; exact read_first _ _
  · show bytes (Array.from_slice _ z).val = _
    rw [Array.from_slice_val _ _ b1, b2, toss, read_eq, part]
    exact List.take_of_length_le (by simp)
theorem certifies_call (kid : Array U8 64#usize) (j : Usize) (hj : j.val < 64) :
    groups.public.certifies kid j ⦃ v => bytes v.val = bytes kid.val ++ le 2 j.val ⦄ := by
  have := @usize_big
  unfold groups.public.certifies
  simp only [lift, bind_tc_ok]
  refine spec_bind (number_call j hj) fun a ha => spec_mono (join_spec _ _ (by simp; omega)) fun v hv => by simp [hv, ha]
theorem string_call (kid : Array U8 64#usize) (i : Usize) (hi : i.val < 64) (r b : Slice U8) (hl : r.length + b.length ≤ 2 ^ 20 - 64) :
    groups.public.string kid i r b ⦃ v => bytes v.val = le 2 i.val ++ bytes r.val ++ bytes b.val ++
      first (Hk "store" [bytes kid.val, le 2 i.val, bytes b.val]) 32 ⦄ := by
  have := @usize_big
  simp only [Slice.length] at hl
  unfold groups.public.string groups.public.tag
  step as ⟨i2, h2⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  simp only [wipe.Wiped.new, lift, bind_tc_ok, whole_index, bind_assoc]
  refine spec_bind (number_call i hi) fun a ha => ?_
  step as ⟨v1, e1⟩; · simp; omega
  step as ⟨v2, e2⟩; · simp [e1]; omega
  step as ⟨v3, e3⟩; · simp [e2, e1]; omega
  refine spec_bind (hk_spec _ "store" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (number_call i hi) fun a' ha' => spec_bind (h1.with _) fun x2 h2 => spec_bind (h2.with _) fun x3 h3 =>
    spec_bind (secret_call h3 _) fun w hw => ?_
  step as ⟨v4, e4⟩; · simp [e3, e2, e1]; omega
  simp only [List.nil_append, List.cons_append, Array.val_to_slice, ha'] at hw
  simp [e4, e3, e2, e1, ha, hw]
theorem derives_call (h : IsDesc x d) (i j : Usize) (hi : i.val < d.ρ.N) (hj : j.val < d.ρ.N) :
    groups.public.derives x i j ⦃ b => b = true ↔ Derives d.ρ i.val j.val ⦄ := by
  have := @usize_big
  have hN : d.ρ.N ≤ 25 := by have := h.cls.three.nums.1; omega
  unfold groups.public.derives
  refine spec_bind (class_n h.cls) fun n hn => ?_
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  refine spec_bind (class_n h.cls) fun n' hn' => ?_
  step as ⟨c, hc⟩
  refine spec_bind (class_t h.cls) fun t ht => (spec_ok _).2 ?_
  rw [decide_eq_true_iff, Derives, ← ht, UScalar.lt_equiv, hc, hb, ha, hn, hn']
theorem sent_len_call (h : IsDesc x d) (i j : Usize) (hi : i.val < d.ρ.N) (hj : j.val < d.ρ.N) :
    groups.public.sent_len x i j ⦃ r => r.val = if Derives d.ρ i.val j.val then 0 else 4480 ⦄ := by
  have := @usize_big
  unfold groups.public.sent_len
  refine spec_bind (derives_call h i j hi hj) fun b hb => ?_
  split_ifs with c e e
  · exact (spec_ok _).2 rfl
  · exact absurd (hb.1 c) e
  · exact absurd (hb.2 e) c
  · refine spec_bind (class_l h.cls) fun l hl => ?_
    unfold groups.points.SHORT
    step as ⟨r, hr⟩; simp [hr, hl]
theorem opening_len_call (h : IsDesc x d) : groups.public.opening_len x ⦃ r => r.val = 5920 ⦄ := by
  have := @usize_big
  have := h.cls.three.nums.2.2.1
  unfold groups.public.opening_len groups.public.PACKED
  refine spec_bind (k2_spec h.cls.row) fun k hk => ?_
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; omega
theorem record_len_call (h : IsDesc x d) : groups.public.record_len x ⦃ r => r.val = 6176 ⦄ := by
  have := @usize_big
  have := h.cls.three.nums.2.2.1
  unfold groups.public.record_len groups.public.PACKED groups.public.NAMES
  refine spec_bind (k2_spec h.cls.row) fun k hk => ?_
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; omega
theorem take_call (r : groups.public.Reader) (b : Slice U8) (n : Usize) (h : r.at.val + n.val ≤ b.val.length) :
    groups.public.Reader.take r b n ⦃ s r' => s.val = part b.val r.at.val n.val ∧ r'.at.val = r.at.val + n.val ⦄ := by
  have := b.property
  unfold groups.public.Reader.take
  step as ⟨i, hi⟩; step as ⟨j, hj⟩
  refine spec_bind (slice_range b j i n.val (by omega) (by omega)) fun s hs => (spec_ok _).2 ⟨?_, hi⟩
  rw [hs, show j.val = r.at.val by omega]
theorem dealer_call (h3 : Three ρ) (n : Usize) (hn : n.val = ρ.N) (H : U32) (hH : H.val ∈ ordered (all ρ.N) ρ.h) :
    groups.public.dealer n H ⦃ r => r.val = dealer ρ H.val ∧ r.val < ρ.N ∧ H.val.testBit r.val = true ⦄ := by
  have nums := h3.nums.1
  have a32 : all ρ.N < 2 ^ 32 := (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨sub, sz⟩ := (mem_ordered a32).1 hH
  unfold groups.public.dealer
  refine spec_bind (members_spec H) fun l hl => spec_bind (all_spec n (by omega)) fun a ha => ?_
  rw [hn] at ha
  refine spec_bind (rank_spec a H (by rw [ha, size, members_all (by omega)]; simp; omega) (by rwa [ha])) fun k hk => ?_
  have ll : l.val.length = ρ.h := by rw [← nats_length, hl]; exact sz
  step as ⟨i, hi⟩
  · simp [ll]; omega
  have hi : i.val = k.val % ρ.h := by simpa [ll] using hi
  have lt : i.val < ρ.h := hi ▸ Nat.mod_lt _ (by omega)
  refine spec_mono (vec_index l i (by omega)) fun r hr => ?_
  have e : r.val = (members H.val)[i.val]! := by rw [hr, ← hl, Picks.size_get]
  have mem := mem_members.1 (e ▸ get_mem (l := members H.val) (j := i.val) (by rw [← size, sz]; exact lt))
  refine ⟨by rw [e, hi, hk, ha, sz, dealer], ?_, mem.2⟩
  have := congrArg (·.testBit r.val) sub
  simpa [mem.2, testBit_all] using this
end Rn
end Refine.RimeEarned.Groups
