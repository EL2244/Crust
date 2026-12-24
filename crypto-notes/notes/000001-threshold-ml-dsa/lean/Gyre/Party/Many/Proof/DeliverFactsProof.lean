import Gyre.Party.Many.Proof.DeliverFacts
import Gyre.Party.Many.Proof.DeliverClaimsMoves
/-! # The equalities between bytes and typed values, in the forms that a running member takes -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Records.Typed (Calm calm_hash calm_ask calm_signedBy)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : Records.Typed.In p (primitives p κ K)) → x.Out} {gp : Table} {z H E sign} {w : World p κ K}

theorem tagsEq : TagsEq := by
  intro p κ K gt gp z H E sign w t B v c a x wl r D y u e S hb hm hc hD O
  have := vouch_tags' (z := z) (v := v) (bk := w.b) (sign := sign) S.base S.dealt S.holds e
  rw [show List.flatMap _ _ = _ from this, tagsT, hb, hm, hD]
  refine (Gives.mapM fun l _ => ?_).map _
  rw [Shade.at, hc]
  rcases (Records.Typed.member t.com l).bind (evC gt z w.b (Records.Typed.tagsOn t B.sid e)) with _ | k
  · exact (Gives.hashB (l := .tagKey) (by simp) _).bind ((Gives.hashB (l := .tag) (by simp) _).map _)
  · exact .pure _
theorem partsEq : PartsEq := by
  intro p κ K gt gp z H E sign w n t B v c a x wl r D rest V u k l req b i y S A view hb hc node short asked
  have e := A.toInBatch.drive (H := H) (E := E) (z := z) (mv := .parts n (groupsOf y req)) trivial rfl
  have fine : ∀ i < #D, ∀ G ∈ groupsOf y req i, G ⊆ D ∧ #G = 2 * t.com.f + 1 := fun j _ => by
    rcases asked with rfl | asked
    · exact nofun
    · exact groupsOf_spec S.base S.dealt S.holds hb hc asked j
  refine ⟨_, gives_calm e ?_ (evC_parts A.live A.seen node short fine), ?_⟩
  · simp only [Records.Typed.step, node, A.live, A.seen]
    refine (Calm.mapM (fun _ => .elim (.pure _) fun _ => calm_hash _) _).bind fun _ => .ite (.pure _)
      ((Calm.mapM (fun _ => ?_) _).bind fun _ => .pure _)
    split
    · exact .ite (.foldlM (fun _ _ => .bind calm_ask fun _ => .bind calm_ask fun _ => .bind calm_ask fun _ => .pure _) ..) (.pure _)
    · exact .pure _
  · rcases asked with rfl | asked
    · rfl
    · exact (parts_eq S.ground.root S.base S.dealt S.holds hb hc view asked u).symm
theorem gives_objections (c v c' a wl within b i) : Gives gt gp z H E sign (objectionsT κ K wd c within b i) w
    (objections (ora κ gt gp v c' a wl sign) c within b i) w := by
  refine (Gives.mapM fun _ _ => .dig ..).bind (cast (congrArg (Gives gt gp z H E sign · w _ w) (congrArg pure ?_)) (.pure _))
  refine if_congr (and_congr_right' (and_congr_right' (and_congr_right' ?_))) rfl rfl
  rw [List.forall_mem_iff_getElem]
  refine forall₂_congr fun k hk => ?_
  simp only [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ hk), List.getElem_map]
  rfl
theorem answerEq : AnswerEq := by
  intro p κ K gt gp z H E sign w t B v c a x wl y b S R base dealt proc hb hm ht hc left
  have objs := gives_objections (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := w) c v c a wl x.batch.listed b 0
  rcases e : objections (ora κ gt gp v c a wl sign) c x.batch.listed b 0 with _ | l <;> rw [e] at objs <;>
    simp only [left, Member.answer, base.task.1, answerT, hb, hm, ht, e]
  · exact ⟨objs.bind (.pure _), fun _ ha => by cases ha⟩
  refine ⟨?_, fun o ho => by cases ho; exact ⟨rfl, rfl⟩⟩
  refine objs.bind ((Gives.mapM (v := fun u => x.batch.fresh (ora κ gt gp v c a wl sign) x.seed x.me u.1) fun u hu => ?_).bind
    (by rw [← List.flatMap_def]; exact .pure _))
  obtain ⟨mem, mine⟩ := List.mem_filter.1 hu
  obtain ⟨j, hj, ct, k, val, fresh⟩ := answer_eq (bk := w.b) S R base dealt e mem (of_decide_eq_true mine) H E y.n w.s
  rw [Shade.at, hc, hj, fresh]
  refine (gives_calm (InBatch.drive ⟨proc, dealt.batch⟩ (by trivial) (by rfl)) ?_ val).bind (.pure _)
  simp only [Records.Typed.step]
  split
  · exact (calm_signedBy ..).bind fun _ => .ite (.pure _) ((Calm.map _ calm_ask).bind fun _ => .pure _)
  · exact .pure _
theorem facts : Facts := ⟨tagsEq, partsEq, answerEq, fun _ => neat⟩
end Gyre.Party.Many
