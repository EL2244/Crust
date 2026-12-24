import Refine.Chain.Proof.Bytes
import Consensus.Proof.Bytes
/-! # Committees -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

private theorem dig_inj {a b : Array Std.U8 48#usize} : dig a = dig b ↔ a.val = b.val :=
  ⟨fun h => Rust.bytes_injective (congrArg Subtype.val h), fun h => Subtype.ext (by simp [dig, h])⟩

@[step] private theorem MEMBER_spec : committee.MEMBER ⦃ r => r.val = 2000 ⦄ := by
  unfold committee.MEMBER DIGEST KEY
  step*

/-- A list with one more item has no repeat if the list has none and lacks the item. -/
private theorem nodup_take_succ {α β : Type} (f : α → β) (l : List α) (k : ℕ) (h : k < l.length) :
    ((l.take (k + 1)).map f).Nodup ↔ ((l.take k).map f).Nodup ∧ ¬ ∃ m ∈ l.take k, f m = f l[k] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.nodup_append]
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_self, List.mem_map, List.mem_singleton, true_and]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, fun ⟨m, hm, e⟩ => b _ ⟨m, hm, rfl⟩ _ rfl e⟩
  · rintro ⟨a, b⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨m, hm, rfl⟩ _ rfl e
    exact b ⟨m, hm, e⟩

/-- The encoding of members, one after another. -/
private def entries (ms : List committee.Member) : Common.Bytes := (ms.map toMember).flatMap fun m => m.id.1 ++ m.key

private theorem entries_append (ms : List committee.Member) (m : committee.Member) :
    entries (ms ++ [m]) = entries ms ++ Rust.bytes m.id.val ++ Rust.bytes m.key.val := by
  simp [entries, toMember, dig]

private theorem entries_length (ms : List committee.Member) : (entries ms).length = 2000 * ms.length := by
  induction ms using List.reverseRecOn with
  | nil => rfl
  | append_singleton ms m ih => rw [entries_append]; simp [ih]; omega

private theorem input_length (K : _root_.Consensus.Committee) (h : ∀ m ∈ K, m.key.length = 1952) :
    K.input.length = 2 + 2000 * K.length := by
  have : ∀ K : _root_.Consensus.Committee, (∀ m ∈ K, m.key.length = 1952) →
      (K.flatMap fun m => m.id.1 ++ m.key).length = 2000 * K.length := by
    intro K h
    induction K with
    | nil => rfl
    | cons a K ih =>
      rw [List.flatMap_cons, List.length_append, List.length_append, a.id.2, h a (by simp),
        ih fun m hm => h m (by simp [hm]), List.length_cons]
      omega
  rw [_root_.Consensus.Committee.input, List.length_append, _root_.Consensus.length_be, this K h]

variable {S : Suite} [Ext]
set_option linter.unusedSectionVars false

@[step] theorem faults_spec (n : Std.Usize) (h : 1 ≤ n.val) : committee.faults n ⦃ f => f.val = faults n.val ⦄ := by
  unfold committee.faults faults
  step*

@[step] theorem quorum_spec (n : Std.Usize) (h : 1 ≤ n.val) : committee.quorum n ⦃ q => q.val = quorum n.val ⦄ := by
  unfold committee.quorum quorum
  step with faults_spec as ⟨i, hi⟩
  have : i.val ≤ n.val := by rw [hi]; unfold faults; omega
  step*

@[step] theorem repeats_spec (ms : Slice committee.Member) (pos : Std.Usize) (h : pos.val < ms.val.length) :
    committee.repeats ms pos ⦃ b => b = true ↔ ∃ m ∈ ms.val.take pos.val, dig m.id = dig (ms.val[pos.val]'h).id ⦄ := by
  unfold committee.repeats committee.repeats_loop
  apply loop.spec_decr_nat (fun x => pos.val - x.2.val)
    (fun x => x.2.val ≤ pos.val ∧ (x.1 = true ↔ ∃ m ∈ ms.val.take x.2.val, dig m.id = dig (ms.val[pos.val]'h).id))
  · rintro ⟨e, k⟩ ⟨hk, hek⟩
    simp only at hk hek
    simp only [committee.repeats_loop.body]
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hlt
        have hk' : k.val < pos.val := by scalar_tac
        step as ⟨m, hm⟩
        step as ⟨s, hs⟩
        step as ⟨m1, hm1⟩
        step as ⟨s1, hs1⟩
        step with same_spec as ⟨b, hb⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hb, hs, hs1, Rust.to_slice_val, Rust.to_slice_val, ← dig_inj, hm, hm1, hi1,
          List.take_succ_eq_append_getElem (by omega)]
        simp only [Bool.false_eq_true, false_iff] at hek
        constructor
        · intro e; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), e⟩
        · rintro ⟨x, hx, e⟩
          rcases List.mem_append.1 hx with c | c
          · exact absurd ⟨x, c, e⟩ hek
          · rw [List.mem_singleton.1 c] at e; exact e
      · rename_i hge
        have : k.val = pos.val := by scalar_tac
        simp only [WP.spec_ok]
        rwa [show List.take k.val ms.val = List.take pos.val ms.val by rw [this]] at hek
    · simp only [↓reduceIte, WP.spec_ok, true_iff]
      obtain ⟨m, hm, e⟩ := hek.1 rfl
      exact ⟨m, List.take_subset_take_left _ hk hm, e⟩
  · simp

@[step] theorem well_formed_spec (ms : Slice committee.Member) :
    committee.well_formed ms ⦃ b => b = true ↔ Formed ms.val ⦄ := by
  have loop_spec (fine : Bool) (hf : fine = true ↔ 1 ≤ ms.val.length ∧ ms.val.length ≤ 1024) :
      committee.well_formed_loop ms fine 0#usize ⦃ b => b = true ↔ Formed ms.val ⦄ := by
    unfold committee.well_formed_loop
    apply loop.spec_decr_nat (fun x => ms.val.length - x.2.val)
      (fun x => x.2.val ≤ ms.val.length ∧ (x.1 = true ↔ (1 ≤ ms.val.length ∧ ms.val.length ≤ 1024) ∧
        ((ms.val.take x.2.val).map fun m => dig m.id).Nodup))
    · rintro ⟨e, k⟩ ⟨hk, hek⟩
      simp only at hk hek
      simp only [committee.well_formed_loop.body]
      cases e
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff] at hek ⊢
        rintro ⟨a, b, c⟩
        exact hek ⟨⟨a, b⟩, c.sublist ((List.take_sublist _ _).map _)⟩
      · simp only [↓reduceIte]
        obtain ⟨hn, hd⟩ := hek.1 rfl
        split
        · rename_i hlt
          have hk' : k.val < ms.val.length := by scalar_tac
          step with repeats_spec as ⟨b, hb⟩
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi1, nodup_take_succ _ _ _ hk', ← hb]
          simp only [hn, hd, true_and, decide_eq_true_eq]
        · rename_i hge
          have : k.val = ms.val.length := by scalar_tac
          simp only [WP.spec_ok, true_iff]
          rw [this, List.take_length] at hd
          exact ⟨hn.1, hn.2, hd⟩
    · simp [hf]
  unfold committee.well_formed
  step as ⟨b, hb⟩
  split
  · rename_i ht
    simp only [bind_tc_ok]
    apply loop_spec
    simp_all
  · rename_i ht
    simp only [bind_tc_ok]
    apply loop_spec
    have : ms.val.length ≠ 0 := by simp_all
    simp [committee.MAX_MEMBERS]
    omega

@[step] theorem committee_new_spec (ms : alloc.vec.Vec committee.Member) :
    committee.Committee.new ms ⦃ r => (r.isSome ↔ Formed ms.val) ∧ ∀ K ∈ r, K.members = ms ⦄ := by
  unfold committee.Committee.new
  step with well_formed_spec as ⟨b, hb⟩
  rw [Rust.deref_val] at hb
  split
  · rename_i ht
    simp [hb.1 ht]
  · rename_i ht
    simp [← hb, ht]

@[step] theorem committee_size_spec (K : committee.Committee) :
    committee.Committee.size K ⦃ n => n.val = (toCommittee K).length ⦄ := by
  unfold committee.Committee.size toCommittee
  simp

@[step] theorem committee_members_spec (K : committee.Committee) :
    committee.Committee.impl.members K ⦃ ms => ms.val = K.members.val ⦄ := by
  unfold committee.Committee.impl.members
  simp

@[step] theorem committee_encode_spec (K : committee.Committee) (h : Formed K.members.val) :
    committee.Committee.encode K ⦃ y => Rust.bytes y.val = _root_.Consensus.Committee.input (toCommittee K) ⦄ := by
  have big := Rust.usize_big
  obtain ⟨-, hn, -⟩ := h
  unfold committee.Committee.encode
  step with put_u16_spec as ⟨o, ho⟩
  unfold committee.Committee.encode_loop
  apply loop.spec_decr_nat (fun x => K.members.val.length - x.2.val)
    (fun x => x.2.val ≤ K.members.val.length ∧
      Rust.bytes x.1.val = be 2 K.members.val.length ++ entries (K.members.val.take x.2.val))
  · rintro ⟨out, k⟩ ⟨hk, hek⟩
    simp only at hk hek
    have hl : out.val.length = 2 + 2000 * k.val := by
      have := congrArg List.length hek
      simpa [_root_.Consensus.length_be, entries_length, hk] using this
    simp only [committee.Committee.encode_loop.body]
    split
    · rename_i hlt
      have hk' : k.val < K.members.val.length := by scalar_tac
      step as ⟨m, hm⟩
      step as ⟨s, hs⟩
      have ls : s.val.length = 48 := by simp [hs]
      step with Rust.extend_spec as ⟨o1, ho1⟩
      step as ⟨m1, hm1⟩
      step as ⟨s1, hs1⟩
      have ls1 : o1.val.length + s1.val.length ≤ Usize.max := by simp [hs1, ho1, ls]; omega
      step with Rust.extend_spec as ⟨o2, ho2⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1, List.take_succ_eq_append_getElem hk', entries_append, ho2, ho1, hs, hs1, hm, hm1]
      simp [hek]
    · rename_i hge
      have : k.val = K.members.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hek, this, List.take_length]
      simp [_root_.Consensus.Committee.input, toCommittee, entries]
  · simpa [entries] using ho

@[step] theorem get_member_spec (input : Slice Std.U8) (pos : Std.Usize) (h : pos.val + 2000 ≤ input.val.length) :
    committee.get_member input pos ⦃ m => Rust.bytes m.id.val = Rust.bytes ((input.val.drop pos.val).take 48) ∧
      Rust.bytes m.key.val = Rust.bytes ((input.val.drop (pos.val + 48)).take 1952) ⦄ := by
  unfold committee.get_member
  step*
  all_goals try simp only [DIGEST_val] at *
  all_goals try scalar_tac
  refine ⟨a_post, ?_⟩
  rw [to_slice_mut_back_post, s2_post, Array.from_slice, dif_pos (by rw [s1_post]; simp [List.slice]; omega)]
  simp [s1_post, List.slice, i_post, i2_post, i1_post]

private theorem decode_loop_spec (input : Slice Std.U8) (n : Std.Usize) (hl : input.val.length = 2 + 2000 * n.val) :
    committee.Committee.decode_loop input n (alloc.vec.Vec.new committee.Member) 0#usize ⦃ ms =>
      ms.val.length = n.val ∧ entries ms.val = Rust.bytes (input.val.drop 2) ⦄ := by
  have hin : input.val.length ≤ Usize.max := by scalar_tac
  unfold committee.Committee.decode_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ x.1.val.length = x.2.val ∧
      entries x.1.val = Rust.bytes ((input.val.drop 2).take (2000 * x.2.val)))
  · rintro ⟨ms, k⟩ ⟨hk, hm, hek⟩
    simp only at hk hm hek
    simp only [committee.Committee.decode_loop.body]
    split
    · rename_i hlt
      have hk' : k.val < n.val := by scalar_tac
      step with MEMBER_spec as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with get_member_spec as ⟨m, hm1, hm2⟩
      step as ⟨ms1, hms1⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, by simp [hms1, hm, hi4], ?_, by omega⟩
      have e3 : i3.val = 2 + 2000 * k.val := by rw [hi3, hi2, hi1]; omega
      rw [hms1, entries_append, hek, hm1, hm2, hi4, e3, ← Rust.bytes_append, ← Rust.bytes_append,
        show 2000 * (k.val + 1) = 2000 * k.val + 48 + 1952 by omega, List.take_add, List.take_add,
        List.drop_drop, List.drop_drop]
      rfl
    · rename_i hge
      have : k.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_⟩
      rw [hek, List.take_of_length_le (by simp; omega)]
  · simp [entries]

@[step] theorem committee_decode_spec (input : Slice Std.U8) : committee.Committee.decode input ⦃ r =>
    (r.isSome ↔ ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ 1 ≤ K.length ∧ K.length ≤ 1024 ∧
      (K.map (·.id)).Nodup ∧ ∀ m ∈ K, m.key.length = 1952) ∧
    ∀ K ∈ r, Formed K.members.val ∧ (toCommittee K).input = Rust.bytes input.val ⦄ := by
  have big := Rust.usize_big
  -- a committee with this encoding has the length that the first two bytes give
  have lens : ∀ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val → (∀ m ∈ K, m.key.length = 1952) →
      input.val.length = 2 + 2000 * K.length ∧ be 2 K.length = Rust.bytes (input.val.take 2) := by
    intro K e hk
    refine ⟨by rw [← input_length K hk, e, Rust.bytes_length], ?_⟩
    rw [Rust.bytes_take, ← e, _root_.Consensus.Committee.input, List.take_left' (_root_.Consensus.length_be _ _)]
  unfold committee.Committee.decode
  dsimp only
  split
  · rename_i hlt
    have : input.val.length < 2 := by scalar_tac
    simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
      IsEmpty.forall_iff, implies_true, and_true]
    rintro ⟨K, e, -, -, -, hk⟩
    have := (lens K e hk).1
    omega
  rename_i hge
  have h2 : 2 ≤ input.val.length := by scalar_tac
  step with get_u16_spec as ⟨i2, hi2, hi2b⟩
  step with MEMBER_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have count : ∀ (x : Std.Usize), x.val < 2 ^ 16 → be 2 x.val = Rust.bytes (input.val.take 2) → ∀ k ≤ 1024,
      be 2 k = Rust.bytes (input.val.take 2) → x.val = k := fun x hx e k hk e' =>
    _root_.Consensus.be_inj 2 _ _ (by omega) (by omega) (e.trans e'.symm)
  split
  · rename_i hne
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val] at hne
    simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
      IsEmpty.forall_iff, implies_true, and_true]
    rintro ⟨K, e, -, hn, -, hk⟩
    obtain ⟨l1, l2⟩ := lens K e hk
    have := count i2 hi2 hi2b _ hn l2
    apply hne
    show input.val.length = _
    rw [l1, hi5, hi4, hi3, this]
    omega
  rename_i heq
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, not_not] at heq
  replace heq : input.val.length = i5.val := heq
  step with get_u16_spec as ⟨n, hn, hnb⟩
  have hni : n.val = i2.val := _root_.Consensus.be_inj 2 _ _ (by omega) (by omega) (hnb.trans hi2b.symm)
  step with decode_loop_spec as ⟨ms, hml, hme⟩
  have hin : _root_.Consensus.Committee.input (ms.val.map toMember) = Rust.bytes input.val := by
    have : entries ms.val = (ms.val.map toMember).flatMap fun m => m.id.1 ++ m.key := rfl
    rw [_root_.Consensus.Committee.input, List.length_map, hml, hnb, ← this, hme, ← Rust.bytes_append, List.take_append_drop]
  have hkeys : ∀ m ∈ ms.val.map toMember, m.key.length = 1952 := by
    intro m hm
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
    simp [toMember]
  have hids : (ms.val.map toMember).map (·.id) = ms.val.map fun m => dig m.id := by simp [toMember]
  apply spec_mono (committee_new_spec ms)
  rintro r ⟨hr, hr'⟩
  refine ⟨hr.trans ⟨fun hf => ⟨_, hin, by simpa using hf.1, by simpa using hf.2.1, hids ▸ hf.2.2, hkeys⟩, ?_⟩, ?_⟩
  · rintro ⟨K, e, h1, hK, hd, hk⟩
    have hc := count n hn hnb _ hK (lens K e hk).2
    have : K = ms.val.map toMember :=
      _root_.Consensus.Committee.input_inj hk hkeys hK (by rw [List.length_map]; omega) (e.trans hin.symm)
    subst this
    exact ⟨by simpa using h1, by simpa using hK, hids ▸ hd⟩
  · intro K hK
    have e := hr' K hK
    refine ⟨e ▸ hr.1 (by rw [Option.mem_def.1 hK]; rfl), ?_⟩
    rw [toCommittee, e, hin]

@[step] theorem committee_digest_spec (hA : Agrees S) (K : committee.Committee) (h : Formed K.members.val) :
    committee.Committee.digest K ⦃ d => dig d = _root_.Consensus.Committee.digest S (toCommittee K) ⦄ := by
  unfold committee.Committee.digest
  step with committee_encode_spec as ⟨y, hy⟩
  have hh := hA.committee (alloc.vec.Vec.deref y)
  step with hh as ⟨d, hd⟩
  rw [hd, Rust.deref_val, hy]
  rfl

theorem committees (hA : Agrees S) : Committees S :=
  ⟨faults_spec, quorum_spec, well_formed_spec, committee_new_spec, committee_size_spec, committee_members_spec,
    committee_encode_spec, committee_decode_spec, committee_digest_spec hA⟩

end Refine.Chain
