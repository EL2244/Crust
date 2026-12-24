import Refine.Yedoma.Proof.Party.Below
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]

omit X in
/-- A bit of a set, as the code reads it. -/
theorem bit_of {U a b : U32} {j : ℕ} (ha : a.val = U.val >>> j) (hb : b.val = (a &&& 1#u32).val) :
    (b = 1#u32 ↔ U.val.testBit j = true) ∧ (b = 0#u32 ↔ U.val.testBit j = false) := by
  have e : b.val = U.val / 2 ^ j % 2 := by
    rw [hb, UScalar.val_and, ha, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
  rw [Nat.testBit_eq_decide_div_mod_eq, ← e, UScalar.eq_equiv, UScalar.eq_equiv]
  have : b.val < 2 := by rw [e]; omega
  simp; omega
omit X in
theorem rule_ok (k : I32) (h : 0 ≤ k.val ∧ k.val < 64) : (1#u64 <<< k : Result U64) ⦃ _ => True ⦄ := by
  step*

omit X in
theorem kind_spec (m : Slice U8) : party.kind m ⦃ r => Matches (·.val = ·) r (kindOf (bytes m.val)) ⦄ := by
  unfold party.kind
  have c : party.CLOSE.val = 2 := by simp [party.CLOSE]
  cases hm : m.val with
  | nil => simp [core.slice.Slice.is_empty, kindOf, Matches, hm, Slice.length]
  | cons x rest =>
    simp only [core.slice.Slice.is_empty, bind_tc_ok]
    rw [if_neg (by simp [hm, Slice.length])]
    have : 0 < m.val.length := by simp [hm]
    step as ⟨first, hf⟩
    have hf : first = x := by simpa [hm] using hf
    subst hf
    have e : ((decide (first > party.CLOSE) || (decide (first = party.CLOSE) && decide (Slice.len m > 1#usize))) = true) ↔
        (2 < (byte first).val ∨ (byte first).val = 2 ∧ bytes rest ≠ []) := by
      have l : (Slice.len m).val = rest.length + 1 := by simp [hm]
      have r : bytes rest ≠ [] ↔ 0 < rest.length := by rw [← List.length_pos_iff, bytes_length]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, byte_val, UScalar.eq_equiv, c, r, nums.1, l]
      simp
    simp only [bytes_cons, kindOf]
    split <;> rename_i h <;> rw [e] at h
    · rw [if_pos h]; exact (spec_ok _).2 rfl
    · rw [if_neg h]; exact (spec_ok _).2 rfl

omit X in
theorem holds_spec (l : Slice Usize) (x : Usize) : party.holds l x ⦃ b => (b = true ↔ x.val ∈ nats l.val) ⦄ := by
  unfold party.holds party.holds_loop
  refine index_loop _ (fun k b => b = true ↔ x ∈ l.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < l.val.length := by simpa using hi
    simp only [party.holds_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs, ← hy, List.mem_append, Option.toList_some, List.mem_singleton, @eq_comm _ x y]
  · intro it it' s e hs
    simp only [party.holds_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs]
    simp only [Slice.len_val, Slice.length, List.take_length, nats, List.mem_map]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => UScalar.eq_of_val_eq e ▸ h⟩

omit X in
theorem alike_spec (a b : sign.Request) : party.alike a b ⦃ r => (r = true ↔ (Request.of a).Alike (.of b)) ⦄ := by
  unfold party.alike
  simp [array_eq, Request.Alike, Request.of, and_assoc]

omit X in
theorem together_spec (l : Slice items.Origin) (online : U32) :
    party.together l online ⦃ r => (r = true ↔ Together (l.val.map .of) online) ⦄ := by
  unfold party.together party.together_loop
  refine spec_mono (all_loop _ (fun j => ∀ x ∈ l.val[j]?, (∀ y ∈ l.val.head?, x.preparers = y.preparers) ∧
    online &&& ~~~x.preparers = 0#u32 ∧ (x.online = 0#u32 ∨ x.online = online)) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' s _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [party.together_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    have e1 : v = online &&& ~~~y.preparers := by rw [UScalar.eq_equiv, hv, UScalar.val_and, UScalar.val_and, hu]
    have e2 : l.val.head? = some z := by rw [List.head?_eq_getElem?, hz]; simp
    rw [List.getElem?_eq_getElem hi, ← hy, e1, e2]
    simp [and_assoc]
  · intro it it' s e
    simp [party.together_loop.body, e]
  · intro r hr
    rw [hr]
    simp only [Together, List.forall_mem_map, List.head?_map, Origin.of, Option.mem_def, Option.map_eq_some_iff, true_and]
    constructor
    · intro h x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨a, b⟩ := h j (by simp) (by simpa using hj) _ (List.getElem?_eq_getElem hj)
      exact ⟨by rintro _ ⟨y, hy, rfl⟩; exact a y hy, b⟩
    · intro h j _ _ x hx
      obtain ⟨a, b⟩ := h x (List.mem_of_getElem? hx)
      exact ⟨fun y hy => a _ ⟨y, hy, rfl⟩, b⟩

theorem approves_spec (_B : Below) (x : party.Party) (a : Option party.Approval) (r : sign.Request) (me : x.share.me.val < 32) :
    party.Party.approves x a r ⦃ o => o = orOrder (Approves x.share.group.kid x.share.group.tr x.share.me.val (a.map .of) (.of r)) ⦄ := by
  unfold party.Party.approves
  apply spec_bind (Pₘ := fun y : sign.Request × Bool => y.1 = r ∧
    (y.2 = true ↔ ∃ b ∈ a.map Approval.of, b.kid = x.share.group.kid ∧ b.tr = x.share.group.tr ∧ b.mu = r.mu ∧ b.message = r.message))
  · cases a with
    | none => simp
    | some b =>
      simp only [array_eq, bind_tc_ok, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', Approval.of]
      by_cases h1 : b.kid = x.share.group.kid <;> by_cases h3 : b.tr = x.share.group.tr <;> by_cases h2 : b.mu = r.mu <;> simp [h1, h2, h3]
  · rintro ⟨_, good⟩ ⟨rfl, hg⟩
    dsimp only at hg ⊢
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have t := bit_of hi hi1
    simp only [Approves, Request.of, orOrder, ← hg, ← t.2, rule.APPROVES, rule.Limits.holds]
    split
    · simp [*]
    split
    · simp [*]
    refine spec_bind (rule_ok _ (by decide)) fun _ _ => ?_
    simp only [bind_tc_ok, if_true, spec_ok]
    rw [if_neg (by rintro (h | h) <;> contradiction)]

theorem sets_spec (B : Below) (x : party.Party) (r : Request) (me : x.share.me.val < 32) :
    party.Party.sets x r.online r.approvers ⦃ o => o = orOrder (r.Sets (.of x.share.group.profile) x.share.me.val) ⦄ := by
  unfold party.Party.sets
  have count (U : U32) := ((B.sets B.words).2.2 U).2.1
  refine spec_bind (count _) fun i hi => ?_
  step as ⟨i1, hi1⟩
  have e1 : i1.val = card r.online := by rw [hi1, ← hi]; scalar_tac
  apply spec_bind (Pₘ := fun g : Bool => (g = true ↔ r.Sets (.of x.share.group.profile) x.share.me.val))
  · simp only [Request.Sets, Profile.of, ← e1]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.1) ‹_›⟩
    refine spec_bind (count _) fun i2 hi2 => ?_
    step as ⟨i3, hi3⟩
    have e3 : i3.val = card r.approvers := by rw [hi3, ← hi2]; scalar_tac
    rw [← e3]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.2.1) ‹_›⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have e4 : v = r.approvers &&& ~~~r.online := by rw [UScalar.eq_equiv, hv, UScalar.val_and, UScalar.val_and, hu]
    rw [← e4]
    split
    · step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      rw [← (bit_of hi6 hi7).1, decide_eq_true_iff]
      exact ⟨fun h => ⟨congrArg _ ‹i1 = _›, congrArg _ ‹i3 = _›, ‹v = 0#u32›, h⟩, fun h => h.2.2.2⟩
    · simp only [rule.INSIDE, rule.Limits.holds]
      refine spec_bind (rule_ok _ (by decide)) fun _ _ => ?_
      simp only [bind_tc_ok, if_true, spec_ok]
      exact ⟨nofun, fun h => absurd h.2.2.1 ‹_›⟩
  · intro g hg
    cases g <;> simp_all [orOrder]

theorem kept_spec (x : party.Party) (r : sign.Request) (named : Bool) :
    party.Party.kept x r named ⦃ o => Matches Eq o (keptApproval (x.approved.map fun y => (y.1, .of y.2)) (.of r) named) ⦄ := by
  unfold party.Party.kept keptApproval
  cases named with
  | false => simp [Matches]
  | true =>
    cases h : x.approved with
    | none => simp [Matches, orElse]
    | some old =>
      obtain ⟨a, q⟩ := old
      simp only [if_true, rule.KEPT_APPROVAL, rule.Limits.holds]
      refine spec_bind (alike_spec q r) fun b hb => spec_bind (rule_ok _ (by decide)) fun _ _ => ?_
      cases b <;> simp_all [Matches, orElse, Option.filter]

end Refine.Yedoma.PartyProof
