import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.ReshareDealPartyTrade
import Refine.MoulinMajorityFull.Proof.ReshareStages
import Refine.MoulinMajorityFull.Proof.StartStore
open _root_.Rust MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

omit X in
theorem join_per_lt (hok : G.Ok) {t : MoulinMajority.Task G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (ht : t.Ok)
    (hk : t = .reshare S key ρ) (b : Bool) :
    ∀ f : Bool, ceilDiv (if f then (t.plan.count t b).2 else (t.plan.count t b).1) t.width
      < 2 ^ 21 := by
  have hall := allParties_length_le hok ht
  have hw : t.width ≤ 256 := by
    unfold Task.width
    subst hk
    simp only [allParties, List.length_append, Task.dealers] at hall ⊢
    have : (Task.reshare S key ρ : MoulinMajority.Task G).partyList = S.sort (· ≤ ·) := rfl
    rw [this] at hall
    omega
  intro f
  have d1 := Nat.div_le_self ((if f then (t.plan.count t b).2 else (t.plan.count t b).1) + t.width - 1) t.width
  simp only [ceilDiv] at d1 ⊢
  subst hk
  cases b <;> cases f <;> simp only [Plan.count, Bool.false_eq_true, if_false, if_true] at d1 ⊢ <;> omega

omit X in
theorem learns_store (Y : Tables) (d : Duty G) (key : KeyInfo) (share : Vals) (H : Here G) (l : Line) :
    Learns Y (fun v => v.2 = { H with report := (storedAt Y d key share H).report }) ((store d key share).run H) l := by
  intro _ v l' he
  rw [store_exec] at he
  dsimp only at he
  rcases h1 : l.lacks (fix 64 (storedAt Y d key share H).rh) with ⟨_ | (_ | _ | b | _ | _ | _), l₁⟩ <;>
    rw [h1] at he <;> try cases he
  cases b
  · simp at he
  · simp only [if_true] at he
    rcases h2 : l₁.create (fix 64 (storedAt Y d key share H).rh) (storedAt Y d key share H).keyShare with
      ⟨_ | (_ | _ | _ | c | _ | _), l₂⟩ <;> rw [h2] at he <;> try cases he
    cases c
    · simp at he
    · simp only [if_true, Prod.mk.injEq] at he
      obtain ⟨h, -⟩ := he
      injection h with h
      injection h with h
      rw [← h]

omit X in
theorem vec_index_from_spec (v : alloc.vec.Vec U8) (i : Usize) (hi : i.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := i } ⦃ s => s.val = v.val.drop i.val ⦄ := by
  simp only [alloc.vec.Vec.index]
  exact spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ hi) fun s h => h.1

omit X in
theorem secret_into_spec (v8 : alloc.vec.Vec U8) : core.convert.IntoFrom.into
    (secret.Secret.Insts.CoreConvertFrom (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes)) v8 ⦃ s => s.val = v8 ⦄ := by
  simp [core.convert.IntoFrom.into, secret.Secret.Insts.CoreConvertFrom.from]

omit X in
theorem keys_len_old {x : link.Link} {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {i : Party G} {n : ℕ}
    (hR : LinkRel .committed x H) (hA : ReshareAt H S key ρ i n) (hi : i ∉ S) :
    64 * H.l.task.partyList.length ≤ x.keys.val.val.length := by
  have hkt : H.l.task = .reshare S key ρ := hA.task
  have hol : 0 < H.l.task.partyList.length := by
    rw [hkt]; exact List.length_pos_of_ne_nil (olds_ne_nil (hkt ▸ hA.ok))
  set p := H.l.task.partyList.length - 1 with hp
  have hpl : p < H.l.task.partyList.length := by omega
  set j := H.l.task.partyList[p] with hjdef
  have hjs : partyOfPlace H.l.task p = some j := by
    simp [partyOfPlace, hjdef, List.getElem?_append_left hpl]
  have hjne : j ≠ H.l.party := by
    intro e
    have hjo : j ∈ H.l.task.partyList := List.getElem_mem hpl
    rw [e, hA.me, hkt] at hjo
    exact hi ((Finset.mem_sort _).1 hjo)
  have hj64 := hA.keys j (List.mem_append_left _ (List.getElem_mem hpl)) hjne
  have hblk := hR.1.keys (by rw [hA.bare]; simp) p j hjs hjne (by intro e; rw [e] at hj64; simp at hj64)
  have hlen := congrArg List.length hblk
  rw [hj64] at hlen
  simp only [blockAt, List.length_take, List.length_drop] at hlen
  have : (bytes x.keys.val.val).length = x.keys.val.val.length := by simp [bytes]
  omega

omit X in
theorem join_origin_spec (task1 : task.Task) : (match task1.key_share with
    | none => Result.ok (alloc.vec.Vec.new U8)
    | some record1 => do
      let s1 ← Std.lift record1.to_slice
      alloc.slice.Slice.to_vec core.clone.CloneU8 s1) ⦃ v2 => bytes v2.val = (asked task1).keyShare.getD [] ⦄ := by
  rcases hr : task1.key_share with _ | r1
  · simp [asked, hr, bytes, alloc.vec.Vec.new]
  · simp only [asked, hr, Std.lift, bind_tc_ok]
    exact spec_mono (Code.to_vec_spec _) fun r h => by simp [h, bytes, Std.Array.to_slice]

omit X in
theorem bind_pair_ok {A B : Type} (c : Result (A × B)) : (do let (r, L₁) ← c; Result.ok (r, L₁)) = c := by
  have e : (fun x : A × B => match x with | (r, L₁) => Result.ok (r, L₁)) = (pure : _ → Result _) :=
    funext fun x => by cases x; rfl
  exact (congrArg (c >>= ·) e).trans (bind_pure c)

omit X in
theorem tab_goods_p {l : List field.Fp} {n : ℕ} {f} (h : Check.Tab Check.IsP l n f) :
    ∀ a ∈ l, fpLaws.good a := fun a ha => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (h.2 i hi).1
omit X in
theorem tab_goods_q {l : List field.Fq} {n : ℕ} {f} (h : Check.Tab Check.IsQ l n f) :
    ∀ a ∈ l, fqLaws.good a := fun a ha => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (h.2 i hi).1

omit X in
theorem pair_key_mul (n : Usize) (k : ℕ) (hn : n.val = k) (hk : k ≤ 256) :
    (link.PAIR_KEY * n) ⦃ r => r.val = 64 * k ⦄ := by
  have hpk : link.PAIR_KEY.val = 64 := by simp [link.PAIR_KEY]
  have := Code.usize_big
  step*

omit X in
theorem degrees : (16#usize).val = 16 ∧ (32#usize).val = 32 := ⟨by simp, by simp⟩

omit X in
theorem reshare_first_both : resharing.first ⦃ v => (∀ (t : MoulinMajority.Task G) n kept, t.receivers ≠ ∅ →
    List.Forall₂ (FieldIs t n kept) v.val [.nonces, .ciphertexts t.partyList t.receiverList, .ciphertexts t.receiverList (t.partyList ++ t.receiverList)]) ∧
    ∀ c ∈ v.val, c.from = .Old ∨ c.from = .All ∨ c.from = .New ⦄ := by
  obtain ⟨v, e, h1⟩ := spec_imp_exists (reshare_first_spec (G := G))
  obtain ⟨v', e', h2⟩ := spec_imp_exists reshare_first_from
  rw [e] at e' ⊢
  simp only [Result.ok.injEq] at e'
  subst e'
  exact (spec_ok _).2 ⟨h1, h2⟩

end Refine.MoulinMajorityFull
