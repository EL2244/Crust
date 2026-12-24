import Refine.Frazil.Proof.List.Seeds.Keepers
import Refine.Frazil.Proof.List.Seeds.Hand
import Refine.Frazil.Proof.List.Picks
import Refine.Frazil.Proof.List.Start
import Refine.Frazil.Proof.List.Response
import Refine.FrazilRobust.Statement.Held
import Refine.FrazilRobust.Proof.Basics
import Refine.FrazilRobust.Proof.Profile
import Refine.FrazilRobust.Proof.Items
import Refine.FrazilRobust.Proof.Story
import Refine.FrazilRobust.Proof.Draw
import Refine.FrazilRobust.Proof.Rebuild
/-! # The reading of a list, sizes of a row, and weights -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

/-! ## The reading -/
def sealedOf (b : list.Body) : Sealed :=
  ⟨bytes b.chain.val, bytes b.accept.val, elsK b.terms.val, nats b.places.val.val, b.asked.val.map (bytes ·.val), b.proved⟩
/-- The reading of all fields. -/
def raw (l : list.List) : Opened :=
  ⟨ident l.coin, Desk.pairs l.positions.val, l.held, l.born.val, tale l.story, bytes l.mu.val, bytes l.chain.val, elsK l.points.val,
    l.picks.val.map taken, nats l.numbers.val, l.bodies.val.map sealedOf, l.sent.val.map both, l.quarrel.map fun x => (feud x.1, both x.2), l.signed.val⟩
theorem opened_eq (l : list.List) : opened l = if l.held then (raw l).shut else raw l := rfl
theorem raw_of {l o} (h : IsList l o) (ho : ¬ o.held) : l.held = false ∧ raw l = o := by
  have e := h.1
  rw [opened_eq] at e
  split at e
  · exact absurd (by rw [← e]; rfl) ho
  · exact ⟨Bool.eq_false_iff.2 ‹_›, e⟩
/-- The words modulo P that were sent are reduced. -/
def Reduced (l : list.List) : Prop := (∀ x ∈ l.sent.val, RedSix x.p.val) ∧ ∀ x ∈ l.quarrel, RedSix x.2.p.val
theorem isList_raw {l : list.List} (h : l.held = false) (r : Reduced l) : IsList l (raw l) := ⟨by rw [opened_eq, h]; rfl, r⟩
theorem shut_shut (o : Opened) : o.shut.shut = o.shut := by
  by_cases h : o.tale.steps = [] <;> simp [Opened.shut, h]
theorem held_eq {l o} (h : IsList l o) : o.held = l.held := by
  rw [← h.1, opened_eq]; split
  · exact (‹_› : _ = true).symm
  · rfl
theorem shut_eq {l o} (h : IsList l o) : o.shut = (raw l).shut := by
  rw [← h.1, opened_eq]; split
  exacts [shut_shut _, rfl]

@[simp] theorem append_k (a b : Both) : (a ++ b).k = a.k ++ b.k := rfl
@[simp] theorem append_p (a b : Both) : (a ++ b).p = a.p ++ b.p := rfl

/-! ## Steps that may refuse -/
section
variable {α β : Type}
theorem tbind_ok {x : Try α} {f : α → Try β} {y : β} : (x >>= f) = some (.ok y) ↔ ∃ a, x = some (.ok a) ∧ f a = some (.ok y) :=
  Frazil.Proof.Lists.bind_ok
theorem must_ok {e : Abort} {x : Option α} {a : α} : must e x = some (.ok a) ↔ x = some a := Frazil.Proof.Lists.must_ok
theorem drawn_some {x : Option α} {z : Except Abort α} : drawn x = some z ↔ ∃ a, x = some a ∧ z = .ok a := Frazil.Proof.Lists.drawn_some
theorem drawn_ok {x : Option α} {a : α} : drawn x = some (.ok a) ↔ x = some a := Frazil.Proof.Lists.drawn_ok
theorem need_pos {c : Prop} {e} (h : c) : need c e = .ok () := if_pos h
theorem need_neg {c : Prop} {e} (h : ¬ c) : need c e = .error e := if_neg h
theorem sure_ok {c : Prop} {e u} : sure (need c e) = some (.ok u) ↔ c := by by_cases h : c <;> simp [sure, need, h, try_inj]
theorem drawn_bind {x : Option α} {f : α → Try β} {z} (e : (drawn x >>= f) = some z) : ∃ a, x = some a ∧ f a = some z := by
  obtain ⟨_, e1, -⟩ | ⟨a, e1, e⟩ := bind_some.1 e
  · obtain ⟨_, -, ⟨⟩⟩ := drawn_some.1 e1
  · exact ⟨a, drawn_ok.1 e1, e⟩
theorem tmap_eq (f : α → β) (x : Try α) : f <$> x = x >>= fun a => pure (f a) := by
  rcases x with _ | _ | _ <;> rfl
end

theorem branch_ok {T E : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
theorem branch_err {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem residual_eq (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

/-! ## Rows and holders -/
structure Sizes (p : Profile) : Prop where
  served : Served p
  three : Three p
  f : 1 ≤ p.f.val ∧ p.f.val ≤ 8
  t : p.t.val = 2 * p.f.val + 1
  n : p.n.val = 3 * p.f.val + 1
  slots : p.slots.val = p.f.val + 1
  lanes : lanes p = p.f.val + 1
  cells : cells p = 128
  bundles : bundles p ≤ 640
  late : late p = p.f.val
  stored : storedLanes p = p.f.val + 1
variable [X : Ext]
theorem sizes {p : Profile} (h : Robust p) : Sizes p := by
  obtain ⟨s, -, e, -⟩ := rows_holds.2 p h
  simp only [Prod.mk.injEq] at e
  obtain ⟨x, hx, -⟩ := h.row
  have nf : ¬ Fixed p := by simp [Fixed, h.kind.2.2.2.2.1]
  refine ⟨s, h.kind.1, ?_, h.sizes.2.1, h.sizes.1, h.sizes.2.2.1, e.1, e.2.2.1, (Frazil.Proof.Lists.wide_sizes s).2.2.2.2.2.2.2.2.2.1,
    by rw [late, if_neg nf], by rw [storedLanes, if_neg nf, e.1]⟩
  generalize p.f.val = f at hx
  unfold rows at hx
  split at hx <;> first | omega | cases hx
theorem _root_.Refine.FrazilRobust.FitHolder.sizes {h : Holder} (hh : FitHolder h) : Sizes h.share.group.profile :=
  Lists.sizes hh.holds.share.group.row
theorem _root_.Refine.FrazilRobust.FitHolder.seeded {h : Holder} (hh : FitHolder h) : Seeded h.keys := hh.holds.keys.1.seeded
theorem _root_.Refine.FrazilRobust.FitHolder.terms {h : Holder} (hh : FitHolder h) :
    h.keys.terms.n = h.share.group.profile.n ∧ h.keys.terms.slots = h.share.group.profile.slots ∧ h.keys.me.val < h.share.group.profile.n.val ∧
      h.keys.me.val < 32 ∧ degreeOf h.keys.terms = deg h.share.group.profile := by
  have s := hh.holds.keys.2.1
  have z := hh.sizes
  have m := hh.seeded.me
  rw [s.1] at m
  exact ⟨s.1, s.2.2, m, by have := z.n; have := z.f; omega, Frazil.Proof.Lists.serves_deg s⟩
/-- T holders of the row, with j among them. -/
def Signing (p : Profile) (j S : ℕ) : Prop := (rising S).length = p.t.val ∧ S < 2 ^ p.n.val ∧ S.testBit j
theorem signing_of {g : Group} {y : Tale} {n j} (h : y.Sized g n) (hj : y.signers.testBit j) : Signing g.profile j y.signers := by
  obtain ⟨s, hs, -⟩ := h.counts.2.2.2.2
  obtain ⟨a, b⟩ := h.signers.2.2 s (List.mem_of_getElem? hs)
  exact ⟨h.signers.1, (b ▸ Nat.and_le_right).trans_lt a.crew.1, hj⟩
theorem Signing.lt {p : Profile} {j S l : ℕ} (h : Signing p j S) (hl : l ∈ rising S) : l < p.n.val := by
  by_contra c
  have := Nat.testBit_lt_two_pow (h.2.1.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))
  simp [(mem_rising.1 hl).2] at this

theorem me_eq (h : Holder) : Holder.me h = ok h.keys.me := rfl
theorem group_eq (h : Holder) : Holder.group h = ok h.share.group := rfl
theorem holds_eq (h : Holder) (r : U64) : Holder.holds h r = ok true := rfl
theorem shift_ok (n : I32) (h : 0 ≤ n.val ∧ n.val < 64) : ∃ r, (1#u64 <<< n : Result U64) = ok r :=
  (spec_imp_exists (P := fun _ => True) (by step*)).imp fun _ h => h.1
theorem d_spec (W : Words64) (s : story.Story) : story.Story.d s ⦃ r => bytes r.val = (tale s).d ⦄ := ((tales_holds W).2.2 s).1

theorem weight_spec (h : Holder) (hh : FitHolder h) (l : list.List) (slot : Usize)
    (hS : l.story.signers.val < 2 ^ h.share.group.profile.n.val) (hs : slot.val < h.share.group.profile.slots.val) :
    list.List.weight l h slot ⦃ r => elK r = (raw l).weightK h slot.val ⦄ := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := hh.terms
  have := Frazil.Proof.Lists.wide_sizes hh.sizes.served
  unfold list.List.weight
  refine spec_bind (SeedEngine.Proof.small_spec _ hh.seeded.valid) fun e he => ?_
  rw [me_eq, bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.slot_spec _ slot hh.seeded.valid (t2 ▸ hs)) fun a ha => ?_
  refine spec_bind (SeedEngine.Proof.lagrange_atE_spec _ e l.story.signers h.keys.me a he ha (by rw [t5]; omega) hS t3 t4) fun w hw => ?_
  exact SeedEngine.Proof.embedK_spec e w he hw

/-- The number of members below j is the place of j. -/
theorem rank_of (S : U32) (j : Usize) (hj : j.val < 32) : (do
    let i1 ← 1#u32 <<< j
    let i2 ← i1 - 1#u32
    let i3 ← lift (S &&& i2)
    let i4 ← core.num.U32.count_ones i3
    ok (UScalar.cast .Usize i4)) ⦃ r => r.val = ((rising S.val).filter (· < j.val)).length ⦄ := by
  refine spec_bind (shl_one _ hj) fun a ha => ?_
  have := Nat.two_pow_pos j.val
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  refine spec_bind (SeedEngine.Proof.count_members_spec c) fun n hn => (spec_ok _).2 ?_
  have le := SeedEngine.Proof.Naming.members_le c.val
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), hn, SeedEngine.Proof.Naming.members_card, rising, List.filter_filter]
  refine congrArg _ (List.filter_congr fun u _ => ?_)
  rw [hc, UScalar.val_and, hb, ha, Nat.testBit_and]
  simp [Nat.testBit_two_pow_sub_one, Bool.and_comm]
theorem rank_spec (h : Holder) (hh : FitHolder h) (l : list.List) (hS : l.story.signers.val.testBit h.keys.me.val) :
    list.List.rank l h ⦃ r => (rising l.story.signers.val)[r.val]? = some h.keys.me.val ⦄ := by
  unfold list.List.rank
  rw [me_eq, bind_tc_ok]
  refine spec_mono (rank_of _ _ hh.terms.2.2.2.1) fun r hr => ?_
  rw [hr]; exact Frazil.Proof.Lists.filter_lt_get (rising_sorted _) (mem_rising.2 ⟨hh.terms.2.2.2.1, hS⟩)
/-- The other signers. -/
theorem others_spec {β : Type} (S : U32) (j : Usize) (hj : j.val < 32) {k : U32 → alloc.vec.Vec Usize → Result β} {Q : β → Prop}
    (hk : ∀ u v, rising u.val = (rising S.val).erase j.val → nats v.val = (rising S.val).erase j.val → k u v ⦃ Q ⦄) : (do
    let i1 ← 1#u32 <<< j
    let i2 ← lift (~~~ i1)
    let i3 ← lift (S &&& i2)
    let others ← seed_engine.program.members i3
    k i3 others) ⦃ Q ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have e := Frazil.Proof.rising_without hj ha hb hc
  exact spec_bind (Frazil.Proof.rising_spec c) fun v hv => hk c v e (hv.trans e)
theorem layer_at {h : Holder} (hh : FitHolder h) {l : Usize} (hl : l.val < h.share.group.profile.n.val) :
    ∃ q : l.val < h.layer.val.val.length, bytes h.layer.val.val[l.val].val = Opened.layer h l.val := by
  have e := hh.layer
  have len : l.val < h.layer.val.val.length := by
    have := congrArg List.length e
    simp only [keyList, layersOf, SeedEngineFirm.byPair, List.length_map, List.length_range, hh.terms.1] at this
    omega
  exact ⟨len, by rw [Opened.layer, ← e, keyList, getElem!_pos _ _ (by simpa using len)]; simp⟩
theorem expand_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) (rid : Digest) (a b : Slice Want) (ha : Placed a.val) (hb : Placed b.val)
    (hs : ∀ w ∈ a.val, w.slot.val < h.share.group.profile.slots.val) :
    frazil.sources.expand h.keys rid a b ⦃ (ofBatch aes h.keys (bytes rid.val)).Gave a.val b.val ⦄ :=
  (expands_holds _ aes hX h.keys rid a b hh.seeded ha hb (hh.terms.2.1 ▸ hs)).1

end Refine.FrazilRobust.Proof.Lists
