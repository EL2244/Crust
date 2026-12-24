import Refine.StatelessKeygen.Proof.Coord.Seal
import Refine.StatelessKeygen.Proof.Coord.StoredLoad
import Refine.StatelessKeygen.Proof.Coord.StoredDefaults
import Refine.StatelessKeygen.Proof.ReadTop
import Refine.Stateless.Proof.Code
import Rust.Std.Extra.MixedEq
/-! # The start of a coordinator, its stored bytes, and the replies that it takes -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64 Gives branch_ok branch_err try_err)

/-- A coordinator that has just been made. -/
def Opened (C : Calls) (u : keygen.seeds.Purpose) (key : Slice U8) (fresh : Std.Array U8 32#usize) (c : Coordinator) : Prop :=
  Begins C u key fresh c ∧ c.chosen.certificate = none ∧ ¬ Kept c
def Fresh (C : Calls) (u : keygen.seeds.Purpose) (key : Slice U8) (fresh : Std.Array U8 32#usize) (r : core.result.Result Coordinator Abort) : Prop :=
  ∀ c, r = .Ok c → Shape 0 c ∧ c.coordinators.val.length = 1 ∧ Opened C u key fresh c
theorem differ (a b : List U8) : (!·) <$> core.cmp.sameList core.cmp.PartialEqU8 a b = ok (!decide (a = b)) := by
  unfold core.cmp.sameList
  split
  · rw [core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq])]
    simp [Functor.map]
  · rename_i n
    simp [Functor.map, show a ≠ b from fun e => n (e ▸ rfl)]

variable [Outside] {C : Calls} (law : Laws C) (w : Words64) {B : ℕ} {S : keygen.seeds.Certificate → Prop} {c : Coordinator}
include law w

theorem new_fresh {u key secret fresh earlier} (h : ShortStart u key secret earlier) :
    Coordinator.new u key secret fresh ⦃ Fresh C u key fresh ⦄ := by
  obtain ⟨⟨ht, hi⟩, hk, -⟩ := h
  have no : (ok (.Err .Key) : Result (core.result.Result Coordinator Abort)) ⦃ r => Fresh C u key fresh r ⦄ := (spec_ok _).2 fun _ e => by cases e
  unfold Coordinator.new
  refine spec_bind (law.nameOf key (lt_trans hk (by norm_num))) fun n _ => ?_
  refine spec_bind (well_formed_spec law u) fun b _ => ?_
  split
  swap
  · exact no
  dsimp only
  split
  · exact no
  rename_i hl
  refine spec_bind (law.secretName secret) fun o _ => ?_
  have : ∃ b, core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) o (some n) = ok b := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, -ok.injEq]
  obtain ⟨b1, e1⟩ := this
  simp only [e1, bind_tc_ok]
  split
  · exact no
  simp only [lift, bind_tc_ok]
  refine spec_bind (Stateless.code_same_spec _ _) fun b2 e2 => ?_
  split
  · exact no
  have drawn : bytes fresh.val ≠ zeros 32 := fun z => ‹¬ b2 = true› (e2.2 (by rw [to_slice_val, z]; rfl))
  simp only [array_copy, bind_tc_ok]
  refine spec_bind (purpose_digest_spec law w u ht hi) fun π eπ => ?_
  simp only [to_vec_eq, bind_tc_ok, lift]
  refine spec_bind dealt_default fun d hd => spec_bind chosen_default fun k hk => spec_bind circuit_default fun x hx =>
    spec_bind ending_default fun e he => ?_
  simp only [link.boxed, Counts.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine (spec_ok _).2 ?_
  rintro _ ⟨⟩
  refine ⟨⟨?_, all_repeat (by simp), by simp, by simp, all_repeat le_rfl, all_repeat (all_repeat le_rfl), hd, hk.1, hx, he,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by simp⟩, by simp [alloc.slice.Slice.into_vec],
    ⟨rfl, eπ, rfl, ⟨all_repeat rfl, all_repeat rfl⟩, drawn, rfl, rfl, all_repeat rfl⟩, hk.2.1, fun k => k.2 hk.2.2.2⟩
  have : key.val.length = 1952 := by simpa [UScalar.eq_equiv] using hl
  exact this
theorem new_spec {u key secret fresh earlier} (h : ShortStart u key secret earlier) :
    Coordinator.new u key secret fresh ⦃ r => ∀ c, r = .Ok c → Shape 0 c ⦄ :=
  spec_mono (new_fresh law w h) fun _ f c e => (f c e).1
theorem take_over_opened {u key secret fresh earlier} (h : ShortStart u key secret earlier) :
    Coordinator.take_over u key secret fresh earlier ⦃ r => ∀ c, r = .Ok c → Shape 0 c ∧ Opened C u key fresh c ⦄ := by
  have big := usize_big
  obtain ⟨-, -, -, hn, he⟩ := id h
  unfold Coordinator.take_over Coordinator.take_over_loop
  refine spec_bind (new_fresh law w h) ?_
  rintro (c | e) f <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok]
  swap
  · exact (spec_ok _).2 fun _ e => by cases e
  obtain ⟨h0, l0, o0⟩ := f c rfl
  refine spec_bind (index_loop _ (fun k x => Shape 0 x ∧ x.coordinators.val.length = 1 + k ∧ Opened C u key fresh x)
    (fun x => Shape 0 x ∧ Opened C u key fresh x) _ earlier.len c (by simp)
    ⟨h0, l0, o0⟩ ?_ ?_) fun x hx => (spec_ok _).2 (by rintro _ ⟨⟩; exact ⟨{ hx.1 with }, hx.2⟩)
  · rintro k it it' x hk e ⟨hx, lx, ox⟩
    simp only [Coordinator.take_over_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v, ev⟩
    have hv : v.val.length < 2 ^ 48 := all_at he ev
    refine spec_bind (law.nameOf _ (show v.deref.val.length < 2 ^ 60 by simpa [alloc.vec.Vec.deref] using hv.trans (by norm_num))) fun n _ => ?_
    step as ⟨v1, e1⟩
    exact ⟨_, rfl, { hx with }, by simp [e1, lx, Nat.add_assoc], ox⟩
  · rintro it it' x e ⟨hx, -, ox⟩
    simp only [Coordinator.take_over_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hx, ox⟩
theorem take_over_spec {u key secret fresh earlier} (h : ShortStart u key secret earlier) :
    Coordinator.take_over u key secret fresh earlier ⦃ r => ∀ c, r = .Ok c → Shape 0 c ⦄ :=
  spec_mono (take_over_opened law w h) fun _ f c e => (f c e).1
theorem restart_spec {u key secret fresh earlier} (h : ShortStart u key secret earlier) (x : Slice U8) (hx : Short x.val) :
    stored.Coordinator.restart u key secret fresh earlier x ⦃ r => ∀ c, r = .Ok c →
      Shape (2 ^ 13) c ∧ Begins C u key fresh c ∧ Sealed C (bytes key.val) (bytes x.val) ⦄ := by
  have no : (ok (.Err .Key) : Result (core.result.Result Coordinator Abort)) ⦃ r =>
      ∀ c, r = .Ok c → Shape (2 ^ 13) c ∧ Begins C u key fresh c ∧ Sealed C (bytes key.val) (bytes x.val) ⦄ :=
    (spec_ok _).2 fun _ e => by cases e
  unfold Short at hx
  unfold stored.Coordinator.restart
  refine spec_bind (take_over_opened law w h) ?_
  rintro (c | e) f <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok]
  swap
  · exact (spec_ok _).2 fun _ e => by cases e
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  split
  · exact no
  step as ⟨n, en⟩
  step as ⟨s1, es1, ls1⟩
  refine spec_bind (disk_digest_spec law w key s1 h.2.1 (by scalar_tac)) fun a ea => ?_
  step as ⟨s2, es2⟩
  simp only [Array.Insts.CoreCmpPartialEqSlice.ne, Slice.Insts.CoreCmpPartialEqArray.ne, differ, bind_tc_ok]
  split
  · exact no
  have sealed : Sealed C (bytes key.val) (bytes x.val) := by
    rw [Sealed, Calls.seal, bytes_length, show x.val.length - 64 = n.val by scalar_tac, ← bytes_drop, ← bytes_take, ← es2,
      ← show a.val = s2.val by simpa using ‹¬ (!decide (a.val = s2.val)) = true›, ea, es1]
    simp [List.slice]
  step as ⟨s3, es3⟩
  refine spec_bind law.rules fun v _ => ?_
  step as ⟨a1, ea1⟩
  split
  · exact no
  step as ⟨s4, es4⟩
  split
  · exact no
  step as ⟨s5, es5⟩
  obtain ⟨f0, ⟨f1, f2, f3, f4, f5⟩, -⟩ := f c rfl
  refine spec_bind (load_spec (o := c) law w ⟨f0, ⟨rfl, rfl⟩, rfl, rfl⟩ s5) ?_
  rintro ⟨b3 | e, c'⟩ h' <;> simp only [Std.uncurry_apply_pair]
  · split
    · obtain ⟨p, k⟩ := Prod.mk.inj h'.2.2.2
      obtain ⟨k, z⟩ := Prod.mk.inj k
      exact (spec_ok _).2 (by
        rintro _ ⟨⟩
        exact ⟨{ h'.1 with dealt := { h'.1.dealt with } }, ⟨h'.2.2.1.trans f1, p ▸ f2, k ▸ f3, ⟨h'.2.1.1 ▸ f4.1, h'.2.1.2 ▸ f4.2⟩, z ▸ f5⟩, sealed⟩)
    · exact no
  · exact no
theorem opens : Opens C := fun _ _ _ _ _ h =>
  ⟨spec_mono (new_fresh law w h) fun _ f c e => (f c e).2.2, spec_mono (take_over_opened law w h) fun _ f c e => (f c e).2,
    fun x hx => spec_mono (restart_spec law w h x hx) fun _ f c e => (f c e).2⟩
theorem take_spec (h : Shape B c) (j y) : Coordinator.take c j y ⦃ c' => Shape B c' ∧
    c' = { c with replies := c'.replies, refusals := c'.refusals } ∧
    c'.replies.val.map (·.map toReply) = match y with
      | .Ok b => match (both (take 64) Reply.read).all (bytes b.val) with
        | some (d, r) => if j.val < 4 ∧ c.asked.val[j.val]!.isSome ∧ d = bytes (c.sent.val[j.val]!).val then
            (c.replies.val.map (·.map toReply)).set j.val (some r) else c.replies.val.map (·.map toReply)
        | none => c.replies.val.map (·.map toReply)
      | .Err _ => c.replies.val.map (·.map toReply) ⦄ := by
  have refused (e) : Coordinator.keep_refusal c j e ⦃ c' => Shape B c' ∧
      c' = { c with replies := c'.replies, refusals := c'.refusals } ∧ c'.replies = c.replies ⦄ :=
    spec_mono (keep_refusal_spec c j e h.refusals) fun c' e => by
      rw [e.1]; exact ⟨{ h with refusals := e.2 }, rfl, rfl⟩
  unfold Coordinator.take
  split
  · rename_i hj
    have : ¬ j.val < 4 := by have := parties; scalar_tac
    refine (spec_ok _).2 ⟨h, rfl, ?_⟩
    split
    · split <;> simp [this]
    · rfl
  have hj : j.val < 4 := by have := parties; scalar_tac
  step as ⟨o, eo⟩
  have ea : c.asked.val[j.val]! = o := by rw [eo, getElem!_pos]
  split
  · rename_i hn
    have : o = none := by simpa using hn
    refine (spec_ok _).2 ⟨h, rfl, ?_⟩
    split
    · split <;> simp [ea, this]
    · rfl
  rename_i hn
  have so : o.isSome = true := by simpa [Option.isSome_iff_ne_none] using hn
  rcases y with b | e
  swap
  · simp only [bind_tc_ok]
    exact spec_mono (refused e) fun c' ⟨a, b, r⟩ => ⟨a, b, by rw [r]⟩
  refine spec_bind (reply_decode_named_spec b.deref) ?_
  have ed : b.deref.val = b.val := by simp [alloc.vec.Vec.deref]
  rw [ed]
  rcases er : (both (take 64) Reply.read).all (bytes b.val) with _ | ⟨d, r⟩ <;> rintro (⟨d', r'⟩ | e) g <;>
    simp only [Gives, Option.elim] at g
  · exact spec_mono (refused e) fun c' ⟨a, b, r⟩ => ⟨a, b, by simp only [r, er]⟩
  obtain ⟨⟨⟩, gr⟩ := g
  simp only [Std.uncurry_apply_pair]
  step as ⟨a, es⟩
  have es' : c.sent.val[j.val]! = a := by rw [es, getElem!_pos]
  simp only [arrays_eq, bind_tc_ok, ea, es', so, hj, true_and, bytes_arr_inj]
  step as ⟨_⟩
  by_cases same : d' = a <;> simp only [same, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  · step as ⟨o1, back, e1, eb⟩
    step as ⟨a2, e2⟩
    have : a2.val = c.replies.val.set j.val (some r') := by rw [e2, eb, e1, set_same]; simp
    exact ⟨{ h with replies := by rw [this]; exact mem_set h.replies (by rintro _ ⟨⟩; exact gr) }, by rw [this]; simp [List.map_set, er, same]⟩
  · exact (spec_ok _).2 ⟨h, rfl, by simp only [er, bytes_arr_inj, same, if_false]⟩

end Refine.StatelessKeygen.Coord
