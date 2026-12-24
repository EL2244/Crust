import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckCut
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendListParts
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumWeight
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup}
variable {x : link.received.Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}

theorem private_loop_upto (h : LandedAt x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (pr : Slice U8) (hpr : bytes pr.val = private')
    (i : Usize) (hi : i.val ≤ fs.length) (hp : formsSize (formsOf (privateForms t j) (fs.take i.val)) ≤ private'.length) :
    link.received.Received.private_loop x.fields x.place x.quorum i pr 0#usize 0#usize ⦃ r =>
      r.val = formsSize (formsOf (privateForms t j) (fs.take i.val)) ⦄ := by
  obtain ⟨hpl, hje⟩ := party_of hj
  have hmax := h.short.2
  have hlen := h.fields.length_eq
  have hprl : pr.val.length = private'.length := by rw [← hpr]; simp [bytes]
  unfold link.received.Received.private_loop
  refine loop.spec_decr_nat (fun s => i.val - s.2.val) (fun s => s.2.val ≤ i.val ∧
    s.1.val = formsSize (formsOf (privateForms t j) (fs.take s.2.val))) _ _ _ ?_ ⟨by simp, by simp [formsOf, formsSize]⟩
  rintro ⟨st, k⟩ ⟨a1, a2⟩
  unfold link.received.Received.private_loop.body
  dsimp only at *
  by_cases hk : k < i
  ·
    have hk' : k.val < fs.length := by scalar_tac
    have hkx : k.val < x.fields.val.length := hlen ▸ hk'
    have e := formsSize_take_succ (privateForms t j) fs k.val hk'
    have le := formsSize_take_le (privateForms t j) (fs.take i.val) (k.val + 1)
    rw [List.take_take, min_eq_left (by scalar_tac)] at le
    replace le := le.trans hp
    rw [if_pos hk]
    step as ⟨f, hf⟩
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have hF : FieldIs t n kept f fs[k.val] := hf ▸ h.fields.get hkx hk'
    step with field_private_in_spec h.gok h.group h.small h.ok hF x.place hpl (h.vecs_two (hf ▸ List.getElem_mem _)).2 as ⟨v, hv⟩
    have hv' : Shaped v.deref.val (privateForms t j fs[k.val]) := by
      rw [privateForms, ← hje]; simpa [alloc.vec.Vec.deref] using hv.1
    have hsz : sizeOf' (privateForms t j fs[k.val]) = formsSize (privateForms t j fs[k.val]) := rfl
    step with Shaped.len_spec hv' (by rw [hsz]; omega) as ⟨m, hm⟩
    rw [hsz] at hm
    have hst : st.val ≤ pr.len.val := by rw [Slice.len_val]; show st.val ≤ pr.val.length; omega
    step as ⟨d, hd⟩
    rw [if_pos (by scalar_tac)]
    have hroom : st.val + m.val ≤ Usize.max := by omega
    step as ⟨st', hst'⟩
    step as ⟨k', hk2⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hk2, e, hst', a2, hm]
  ·
    simp only [hk, if_false, spec_ok]
    rw [a2]; congr 3; scalar_tac

theorem private_upto (h : LandedAt x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (i : Usize) (hi : i.val < fs.length)
    (le : formsSize (formsOf (privateForms t j) (fs.take (i.val + 1))) ≤ private'.length) :
    x.private i ⦃ s => bytes s.val = bytesOf (privateForms t j) fs i.val private' ⦄ := by
  obtain ⟨hpl, hje⟩ := party_of hj
  have hmax := h.short.2
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  have e := formsSize_take_succ (privateForms t j) fs i.val hi
  unfold link.received.Received.«private»
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  set pr := x.reply.private.slice
  have hpr' : bytes pr.val = private' := h.bytesP
  have hprl : pr.val.length = private'.length := by rw [← hpr']; simp [bytes]
  step with private_loop_upto h hj pr hpr' i hi.le (by omega) as ⟨st, hst⟩
  have hix' : i.val < x.fields.slice.val.length := by rw [show x.fields.slice.val = x.fields.val from rfl]; exact hix
  step as ⟨f, hf⟩
  try simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hF : FieldIs t n kept f fs[i.val] := by subst hf; exact h.fields.get hix hi
  step with field_private_in_spec h.gok h.group h.small h.ok hF x.place hpl (h.vecs_two (hf ▸ List.getElem_mem _)).2 as ⟨v, hv⟩
  have hv' : Shaped v.deref.val (privateForms t j fs[i.val]) := by
    rw [privateForms, ← hje]; simpa [alloc.vec.Vec.deref] using hv.1
  have hsz : sizeOf' (privateForms t j fs[i.val]) = formsSize (privateForms t j fs[i.val]) := rfl
  step with Shaped.len_spec hv' (by rw [hsz]; omega) as ⟨m, hm⟩
  rw [hsz] at hm
  have hstl : st.val ≤ pr.len.val := by rw [Slice.len_val]; show st.val ≤ pr.val.length; omega
  step as ⟨d, hd⟩
  rw [if_pos (by scalar_tac)]
  have hroom : st.val + m.val ≤ Usize.max := by omega
  step as ⟨e3, he3⟩
  step as ⟨s, hs⟩
  rw [hs, ← hpr', bytesOf, fieldForms_eq _ _ _ hi, ← hst, ← hm]
  simp [List.slice, bytes, List.map_take, List.map_drop, he3]

variable {β : Type} {p : MoulinMajority.Field G → Option β}
theorem find_slots_nil (f : MoulinMajority.Field G) (h : p f = none) (P : List Bytes) :
    ((fieldSlots t f).zip P).findSome? (fun y => (p y.1.1).map (·, y.2)) = none := by
  rw [List.findSome?_eq_none_iff]
  intro y m
  obtain ⟨z, -, e⟩ := List.mem_map.1 (List.of_mem_zip m).1
  rw [← e, h]; rfl
theorem find_first : ∀ (F : List (MoulinMajority.Field G)) (d : Bytes) (i : ℕ) (hi : i < F.length) (v : β) (z : Form × ℕ),
    (∀ i' (h : i' < F.length), i' < i → p F[i'] = none) → p F[i] = some v → F[i].common t = [z] →
    ((commonSlots t F).zip (pieces (sizes (formsOf (·.common t) F)) d)).findSome? (fun y => (p y.1.1).map (·, y.2)) =
      some (v, bytesOf (·.common t) F i d)
  | f :: F, d, 0, _, v, z, _, hv, hz => by
    simp only [List.getElem_cons_zero] at hv hz
    obtain ⟨o, ho⟩ : ∃ o, fieldSlots t f = [(f, o)] := by
      unfold fieldSlots; rw [hz]; cases f.senders t <;> simp
    simp [commonSlots_cons, ho, formsOf, hz, sizes, pieces, hv, bytesOf, fieldForms, formsSize]
  | f :: F, d, i + 1, hi, v, z, h0, hv, hz => by
    have e : pieces (sizes (formsOf (·.common t) (f :: F))) d = pieces (sizes (f.common t)) d ++
        pieces (sizes (formsOf (·.common t) F)) (d.drop (formsSize (f.common t))) := by
      rw [formsSize_eq, ← pieces_append]; simp [formsOf, sizes]
    rw [commonSlots_cons, e, List.zip_append (by rw [fieldSlots_length, pieces_length, sizes, List.length_map]), List.findSome?_append,
      find_slots_nil f (h0 0 (by simp) (by omega)), Option.none_or,
      find_first F _ i (by simpa using hi) v z (fun i' h l => h0 (i' + 1) (by simpa using h) (by omega)) hv hz]
    simp [bytesOf, fieldForms, formsOf, formsSize_append, List.drop_drop]
variable {b : Bool} {l : Link G} {y : Cut G}
theorem cut_find (h : cutAt b l common private' = some y) (i : ℕ) (hi : i < l.fields.length) {v : β} {z : Form × ℕ}
    (h0 : ∀ i' (h : i' < l.fields.length), i' < i → p l.fields[i'] = none) (hv : p l.fields[i] = some v) (hz : l.fields[i].common l.task = [z]) :
    y.find p = some (v, bytesOf (·.common l.task) l.fields i common) := by
  rw [Cut.find, cutAt_cs h]; exact find_first _ _ i hi v z h0 hv hz
theorem cut_packed (h : cutAt b l common private' = some y) (hk : l.task.slots ≠ 0) {pre post : List (MoulinMajority.Field G)} {m : ℕ}
    (hf : l.fields = pre ++ .packed m :: post) (hpre : ∀ f ∈ pre, f.sources l.task l.party = []) :
    let z := Field.pieceAt l.task l.party (.packed m); let u := private'.take (formsSize [z])
    formsSize [z] ≤ private'.length ∧ (cutBy [z] u).isSome ∧ l.received y = fun c _ => placed l.task l.party m u c := by
  intro z u
  obtain ⟨Q, hQ⟩ : ∃ Q, (if b then l.fields.filter (fun f => !(f matches .echo ..)) else l.fields).flatMap
      (fun f => (f.sources l.task l.party).map (f, ·)) = (.packed m, l.party) :: Q := by
    have nil (L : List (MoulinMajority.Field G)) (hL : ∀ f ∈ L, f ∈ pre) : L.flatMap (fun f => (f.sources l.task l.party).map (f, ·)) = [] :=
      List.flatMap_eq_nil_iff.2 fun f mf => by rw [hpre f (hL f mf)]; rfl
    rw [hf]
    split
    · rw [List.filter_append, List.flatMap_append, nil _ fun f mf => List.mem_of_mem_filter mf]; exact ⟨_, rfl⟩
    · rw [List.flatMap_append, nil _ fun f mf => mf]; exact ⟨_, rfl⟩
  simp only [cutAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, -, q, hq, e⟩ := h
  erw [hQ] at hq e
  subst e
  obtain ⟨e1, e2⟩ := Check.cutBy_pieces hq
  have cut := (cut_append_iff [z] _ private').1 (Option.isSome_iff_exists.2 ⟨q, hq⟩)
  refine ⟨(Nat.le_add_right _ _).trans ((formsSize_append [z] _).symm.trans e2).le, cut.1, ?_⟩
  funext c j
  simp only [Link.received, if_pos hk, e1, sizes, List.map_cons, pieces, List.zip_cons_cons, List.findSome?_cons, Option.getD_some]
  simp [u, z, formsSize]
end Refine.MoulinMajorityFull.PackedRun.Party
