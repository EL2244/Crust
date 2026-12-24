import Refine.MoulinMajorityFull.Proof.JoinPointsBase
import Refine.MoulinMajorityFull.Proof.JoinPointsLocal
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β γ : Type} (X : Tables)

theorem allQ_prg_filterM {P : Query → Prop} (f : α → Prg Bool) (l : List α) (hf : ∀ a ∈ l, AllQ P (f a).run) :
    AllQ P (l.filterM f).run := by
  suffices h : ∀ acc : List α, AllQ P (List.filterAuxM f l acc).run by
    unfold List.filterM; exact allQ_prg_bind (h []) fun _ => allQ_prg_pure _
  induction l with
  | nil => intro acc; exact allQ_prg_pure _
  | cons a l ih =>
    intro acc
    simp only [List.filterAuxM]
    exact allQ_prg_bind (hf a (by simp)) fun b => ih (fun a h => hf a (by simp [h])) _

theorem allQ_each {P : Query → Prop} (n : ℕ) (f : Fin n → Prg β) (hf : ∀ i, AllQ P (f i).run) : AllQ P (each n f).run := by
  induction n with
  | zero => exact allQ_prg_pure _
  | succ n ih =>
    unfold each
    exact allQ_prg_bind (hf 0) fun a => allQ_prg_bind (ih _ fun i => hf i.succ) fun v => allQ_prg_pure _

variable (H : Here G)
theorem allQ_entry (S : List Point) (b : Message G) (f : MoulinMajority.Field G) : AllQ (Within S) (H.entry b f).run := by
  unfold Here.entry
  split
  all_goals first
    | exact allQ_prg_pure _
    | split
      · exact allQ_prg_map _ (allQ_prg_mapM _ _ fun y _ => by
          rcases y with ⟨x, c⟩; exact allQ_prg_map _ (allQ_gAt_quiet S _ _ (by simp)))
      · exact allQ_prg_map _ (allQ_prg_mapM _ _ fun j _ => allQ_prg_map _ (allQ_gAt_quiet S _ _ (by simp)))
      · exact allQ_prg_pure _
theorem allQ_tag (S : List Point) (o : Party G) (w : String) (i j : Party G) (x : Bytes) : AllQ (Within S) (H.tag o w i j x).run :=
  allQ_prg_map _ (allQ_prfAt_quiet S _ _ _ (by simp))
theorem allQ_spoiled (S : List Point) (x : Cut G) : AllQ (Within S) (H.spoiled x).run := by
  unfold Here.spoiled
  refine allQ_prg_map _ (allQ_prg_filterM _ _ fun y _ => ?_)
  rcases y with ⟨⟨f, j⟩, y⟩
  cases f <;> first | exact allQ_prg_pure _ | exact allQ_prg_map _ (allQ_tag H S _ _ _ _ _)
theorem allQ_keyed (S : List Point) (K : Kem) (x : Cut G) : AllQ (Within S) (H.keyed K x).run := by
  unfold Here.keyed
  dsimp only
  split_ifs
  all_goals refine allQ_prg_bind (by first | exact allQ_prg_pure _ | exact allQ_hashAt S _ _) fun y => ?_
  all_goals refine allQ_prg_bind (allQ_prg_mapM _ _ fun c _ => ?_) fun got =>
    allQ_prg_bind (allQ_prg_mapM _ _ fun j _ => allQ_prg_map _ (allQ_prfAt_quiet S _ _ _ (by simp))) fun runs => allQ_prg_pure _
  all_goals
    rcases c with ⟨⟨_, j⟩, ct⟩
    exact allQ_prg_bind (allQ_need _ _) fun _ => allQ_prg_bind (allQ_prfAt_quiet S _ _ _ (by simp)) fun u =>
      allQ_prg_bind (allQ_query _ trivial) fun _ => allQ_prg_bind (allQ_prfAt_quiet S _ _ _ (by simp)) fun v => allQ_prg_pure _
theorem allR_lift_pure_bind {P : Query → Prop} (v : α) (f : α → Run G β) (H : Here G) (hf : AllQ P (Run.prog (f v) H)) :
    AllQ P (Run.prog (lift (pure v) >>= f) H) := by
  have e : (lift (pure v) >>= f : Run G β) = f v := by
    simp only [lift, bind, pure, ExceptT.pure, ExceptT.mk]
    rfl
  rw [e]; exact hf

theorem pointsIn_of_allQ {S : List Point} {p : Prog Query Query.Ans α} (h : AllQ (Within S) p) (l : Line) :
    PointsIn X p l S := allQ_points X h l
theorem pointsIn_mono {S S' : List Point} (hS : ∀ z ∈ S, z ∈ S') {p : Prog Query Query.Ans α} {l : Line}
    (h : PointsIn X p l S) : PointsIn X p l S' := fun z hz hr => hS z (h z hz hr)
theorem pointsIn_run_bind {x : Run G α} {f : α → Run G β} {H : Here G} {l : Line} {S : List Point}
    (hx : PointsIn X (Run.prog x H) l S)
    (hf : ∀ a H' l', exec X (Run.prog x H) l = (.ok (.ok (a, H')), l') → PointsIn X (Run.prog (f a) H') l' S) :
    PointsIn X (Run.prog (x >>= f) H) l S := by
  intro z hz hr
  rw [pointsAsked_run_bind] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hx z hz hr
  · rcases he : exec X (Run.prog x H) l with ⟨(e | ⟨a, H'⟩) | _ | _, l'⟩ <;> rw [he] at hz
    · exact absurd hz (List.not_mem_nil)
    · exact hf a H' l' he z hz hr
    · exact absurd hz (List.not_mem_nil)
    · exact absurd hz (List.not_mem_nil)
theorem pointsIn_prg_bind {p : Prg α} {f : α → Prg β} {l : Line} {S : List Point} (hp : PointsIn X p.run l S)
    (hf : ∀ a l', exec X p.run l = (.ok (.ok a), l') → PointsIn X (f a).run l' S) : PointsIn X (p >>= f).run l S := by
  intro z hz hr
  rw [pointsAsked_prg_bind] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hp z hz hr
  · rcases he : exec X p.run l with ⟨(e | a) | _ | _, l'⟩ <;> rw [he] at hz
    · exact absurd hz (List.not_mem_nil)
    · exact hf a l' he z hz hr
    · exact absurd hz (List.not_mem_nil)
    · exact absurd hz (List.not_mem_nil)
theorem pointsIn_lift {p : Prg α} {H : Here G} {l : Line} {S : List Point} (hp : PointsIn X p.run l S) :
    PointsIn X (Run.prog (lift p : Run G α) H) l S := by
  rw [run_lift]
  intro z hz hr
  rw [← bind_pure_comp, pointsAsked_prg_bind] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hp z hz hr
  · rcases he : exec X p.run l with ⟨(e | a) | _ | _, l'⟩ <;> rw [he] at hz <;> exact absurd hz (List.not_mem_nil)

theorem allQ_arc (o i j : Party G) :
    AllQ (Within (arcPts H.l.task H.l.party H.runs H.keys H.l.sid o i j)) (H.arc o i j).run := by
  unfold Here.arc
  dsimp only
  refine allQ_prg_bind (allQ_prg_mapM _ _ fun u hu => allQ_prg_seq (allQ_prg_map _ ?_) ?_) fun v => allQ_prg_pure _
  all_goals
    split_ifs with h1 h2
    · refine allQ_prg_map _ (allQ_prfAt_in _ _ _ _ ?_)
      exact List.mem_flatMap.2 ⟨u, hu, by simp [arcPt, h1]⟩
    · split
      · rename_i y hy
        refine allQ_prg_map _ (allQ_gAt_in _ _ _ ?_)
        refine List.mem_flatMap.2 ⟨u, hu, ?_⟩
        simp only [arcPt, h1, h2, if_false, if_true, List.mem_append]
        simp only [Link.streamId] at hy
        first
          | (left; split
             · rename_i y' heq; cases Option.some.inj (hy.symm.trans heq); simp
             · rename_i heq; cases hy.symm.trans heq)
          | (right; split
             · rename_i y' heq; cases Option.some.inj (hy.symm.trans heq); simp
             · rename_i heq; cases hy.symm.trans heq)
      · exact allQ_prg_pure _
    · exact allQ_prg_pure _
theorem allQ_named :
    AllQ (Within (namedPts H.l.task H.l.party H.runs H.keys H.l.sid))
      (((H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party).mapM fun j =>
        (fun x y => (j, x, y)) <$> H.arc j H.l.party j <*> H.arc j j H.l.party).run := by
  refine allQ_prg_mapM _ _ fun j hj => allQ_prg_seq (allQ_prg_map _ ?_) ?_
  · exact allQ_within_mono (fun z hz => List.mem_flatMap.2 ⟨j, hj, List.mem_append_left _ hz⟩) (allQ_arc H j H.l.party j)
  · exact allQ_within_mono (fun z hz => List.mem_flatMap.2 ⟨j, hj, List.mem_append_right _ hz⟩) (allQ_arc H j j H.l.party)

theorem allQ_dithers (row : Row) :
    AllQ (Within (ditherPts H.seeds H.l.dither))
      (H.seeds.zipIdx.mapM fun (yc : Bytes × ℕ) => (fun v => ditherOf row (nth v)) <$>
        each 8 fun j => gAt "dither" (yc.1 :: H.l.dither yc.2 ++ [le 2 j])).run := by
  refine allQ_prg_mapM _ _ fun yc hyc => allQ_prg_map _ (allQ_each _ _ fun j => allQ_gAt_in _ _ _ ?_)
  exact List.mem_flatMap.2 ⟨yc, hyc, List.mem_map.2 ⟨j.val, List.mem_range.2 j.2, rfl⟩⟩
end Refine.MoulinMajorityFull
