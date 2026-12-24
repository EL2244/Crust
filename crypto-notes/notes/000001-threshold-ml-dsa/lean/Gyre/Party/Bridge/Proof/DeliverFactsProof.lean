import Gyre.Party.Bridge.Proof.DeliverFacts
import Gyre.Party.Bridge.Proof.DeliverClaimsMoves
import Gyre.Party.Bridge.Proof.DeliverClaimsNeat
import Gyre.Keyed.Proof.TypedMoveATools
/-! # The equalities between bytes and typed values, in the forms that a running member takes -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed.Typed (Calm calm_hash calm_ask calm_part calm_signedBy)
variable {p : Setup} {κ : Fixed} {gt : (x : Keyed.Typed.In p (prims κ)) → x.Out} {gp : Table} {z H E sign} {w : World p κ}

theorem ok_lt (h : p.Ok) : p.N < 256 := h.1.trans_lt (by norm_num)
theorem tagsEq : TagsEq := by
  intro p κ gt gp z H E sign w t B v c c₀ x wl r D y u e S hb hm hD O
  have := vouch_tags' (gp := gp) (z := z) (v := v) (bk := w.b) (sign := sign) (ok_lt S.ok) S.base S.dealt S.holds.members.1
    S.holds.got.1 S.holds.got.2.1 e
  rw [show List.flatMap _ _ = _ from this, tagsT, hb, hm, hD]
  refine (Gives.mapM fun l _ => ?_).map _
  rcases (Drawn.party p l).bind (evC gt z w.b (Keyed.Typed.tagsOn t B.sid e)) with _ | k
  · exact (Gives.hashB (l := .tagKey) (by simp) _).bind ((Gives.hashB (l := .tag) (by simp) _).map _)
  · exact .pure _
theorem proofsEq : ProofsEq := by
  intro p κ gt gp z sign w t B v c c₀ x wl r D b i l e Y S hl hY
  obtain ⟨nd, mem⟩ := proofsOf_some (D := D) (by rw [← S.holds.members.1]; exact hl)
  exact count_valid (ok_lt S.ok) S.ground S.base S.dealt S.holds.members.2.1 nd mem hY
theorem partsEq : PartsEq := by
  intro p κ gt gp z H E sign w n t B v c c₀ x wl r D rest V a k l req b i S A view _ node short asked
  obtain ⟨c₁, -, e⟩ := A.toInBatch.drive (H := H) (E := E) (z := z) (mv := .parts n (groupsOf req)) trivial rfl
  have fine : ∀ i < #D, ∀ G ∈ groupsOf (p := p) req i, G ⊆ D ∧ #G = 2 * p.f + 1 := fun j _ => by
    rcases asked with rfl | asked
    · exact nofun
    · exact blockGroups_spec (S.holds.members.1 ▸ asked) j
  refine ⟨_, gives_calm e ?_ (evC_parts A.live A.seen node short fine), ?_⟩
  · simp only [Keyed.Typed.step, node, A.live, A.seen]
    refine (Calm.mapM (fun _ => .elim (.pure _) fun _ => calm_hash _) _).bind fun _ => .ite (.pure _)
      ((Calm.mapM (fun _ => ?_) _).bind fun _ => .pure _)
    split
    · exact .ite (calm_part ..) (.pure _)
    · exact .pure _
  · rcases asked with rfl | asked
    · rfl
    · exact (parts_eq (ok_lt S.ok) S.base S.dealt S.holds.members.1 S.holds.got.2.1 view asked a).symm
theorem polysEq : PolysEq := fun _ _ _ _ _ _ own ok _ hb len new hu =>
  let ⟨a, b, c⟩ := polys_spec (ok_lt ok) hb len new hu own; ⟨fun i => (a i).symm, b.symm, c⟩
theorem approvalsEq : ApprovalsEq := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hs hl count _ len => by
    rw [S.base.task.1] at hl count ⊢
    exact allSigned_iff (ok_lt S.ok) S.ground S.base hs hl count (by simp; omega)
theorem gives_objections (c v x wl within b) : Gives gt gp z H E sign (objectionsT κ wd c within b 0) w
    (objections (ora κ gt gp c v x wl sign) c within b 0) w := by
  refine (Gives.mapM fun _ _ => .dig ..).bind (cast (congrArg (Gives gt gp z H E sign · w _ w) (congrArg pure ?_)) (.pure _))
  refine if_congr (and_congr_right' (and_congr_right' (and_congr_right' ?_))) rfl rfl
  rw [List.forall_mem_iff_getElem]
  refine forall₂_congr fun k hk => ?_
  simp only [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ hk), List.getElem_map]
  rfl
theorem answerEq : AnswerEq := by
  intro p κ gt gp z H E sign w t B v c c₀ x wl y b ok S g hc hc₀ base dealt proc hb hm _ left
  have objs := gives_objections (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := w) c v x wl x.batch.listed b
  rcases e : objections (ora κ gt gp c v x wl sign) c x.batch.listed b 0 with _ | l <;> rw [e] at objs <;>
    simp only [left, Member.answer, base.task.1, answerT, hb, hm, e]
  · exact ⟨Gives.get.bind (by rw [hc]; exact objs.bind (.pure _)), fun _ ha => by cases ha⟩
  refine ⟨Gives.get.bind ?_, fun a ha => by cases ha; exact ⟨rfl, rfl⟩⟩
  rw [hc]
  refine objs.bind ((Gives.mapM (v := fun a => x.batch.fresh (ora κ gt gp c v x wl sign) x.seed x.me a.1) fun a ha => ?_).bind
    (by rw [← List.flatMap_def]; exact .pure _))
  obtain ⟨mem, mine⟩ := List.mem_filter.1 ha
  obtain ⟨j, hj, ct, k, val, fresh⟩ := answer_eq (ok_lt ok) S g base dealt e mem (of_decide_eq_true mine) H E y.n w.s
  obtain ⟨c₁, h₁, drive⟩ := InBatch.drive (H := H) (E := E) (z := z) ⟨⟨_, hc₀⟩, proc, dealt.batch⟩ (mv := .answer y.n j _) trivial rfl
  cases hc₀.symm.trans h₁
  rw [hj, fresh]
  refine (gives_calm drive ?_ val).bind (.pure _)
  simp only [Keyed.Typed.step]
  split
  · exact (calm_signedBy ..).bind fun _ => .ite (.pure _) ((Calm.map _ calm_ask).bind fun _ => .pure _)
  · exact .pure _
theorem facts : Facts := ⟨tagsEq, proofsEq, partsEq, polysEq, approvalsEq, answerEq, fun _ => neat⟩
end Gyre.Party.Bridge
