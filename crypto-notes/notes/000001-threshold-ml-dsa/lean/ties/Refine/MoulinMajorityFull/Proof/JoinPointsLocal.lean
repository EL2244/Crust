import Refine.MoulinMajorityFull.Proof.JoinPoints
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
def Within (S : List Point) : Query → Prop
  | .fn f => Risky (.inr f) → (.inr f : Point) ∈ S
  | .ora z => Risky (.inl z) → (.inl z : Point) ∈ S
  | _ => True

inductive AllQ (P : Query → Prop) : {α : Type} → Prog Query Query.Ans α → Prop
  | ret {α : Type} (a : α) : AllQ P (.ret a)
  | draw {α γ : Type} (p : PMF γ) (k : γ → Prog Query Query.Ans α) : (∀ x, AllQ P (k x)) → AllQ P (.draw p k)
  | ask {α : Type} (q : Query) (k : q.Ans → Prog Query Query.Ans α) : P q → (∀ r, AllQ P (k r)) → AllQ P (.ask q k)

variable {G : Setup} {α β γ : Type} (X : Tables)

theorem allQ_points {S : List Point} {p : Prog Query Query.Ans α} (h : AllQ (Within S) p) :
    ∀ l, PointsIn X p l S := by
  induction h with
  | ret a => intro l z hz; exact absurd hz (by simp [pointsAsked])
  | draw p k _ ih => intro l; exact ih _ l
  | ask q k hq _ ih =>
    intro l z hz hr
    cases q with
    | fn f =>
      simp only [pointsAsked, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hq hr
      · exact ih _ l z hz hr
    | ora o =>
      simp only [pointsAsked, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hq hr
      · exact ih _ l z hz hr
    | trade m =>
      simp only [pointsAsked] at hz
      split at hz
      · exact ih _ _ z hz hr
      · exact absurd hz (List.not_mem_nil)
    | leave m => exact ih _ _ z hz hr
    | spent => exact absurd hz (List.not_mem_nil)
    | fresh pu =>
      simp only [pointsAsked] at hz; split at hz
      · exact ih _ _ z hz hr
      · exact absurd hz (List.not_mem_nil)
    | lacks a =>
      simp only [pointsAsked] at hz; split at hz
      · exact ih _ _ z hz hr
      · exact absurd hz (List.not_mem_nil)
    | create a x =>
      simp only [pointsAsked] at hz; split at hz
      · exact ih _ _ z hz hr
      · exact absurd hz (List.not_mem_nil)
    | filled e =>
      simp only [pointsAsked] at hz; split at hz
      · exact ih _ _ z hz hr
      · exact absurd hz (List.not_mem_nil)
    | dec c =>
      simp only [pointsAsked] at hz; split at hz
      · exact ih _ _ z hz hr
      · exact absurd hz (List.not_mem_nil)

theorem allQ_mono {P P' : Query → Prop} (hP : ∀ q, P q → P' q) {p : Prog Query Query.Ans α} (h : AllQ P p) :
    AllQ P' p := by
  induction h with
  | ret a => exact .ret a
  | draw p k _ ih => exact .draw p k ih
  | ask q k hq _ ih => exact .ask q k (hP q hq) ih

theorem allQ_bind {P : Query → Prop} {p : Prog Query Query.Ans α} {f : α → Prog Query Query.Ans β} (hp : AllQ P p)
    (hf : ∀ a, AllQ P (f a)) : AllQ P (p >>= f) := by
  induction hp with
  | ret a => exact hf a
  | draw p k _ ih => exact .draw p _ ih
  | ask q k hq _ ih => exact .ask q _ hq ih

theorem allQ_pure {P : Query → Prop} (a : α) : AllQ P (pure a : Prog Query Query.Ans α) := .ret a

theorem allQ_bind_pure_bind {P : Query → Prop} {q : Prog Query Query.Ans α} (hq : AllQ P q)
    (g : α → Prog Query Query.Ans β) (h : β → Prog Query Query.Ans γ) (hg : ∀ a, ∃ b, g a = pure b ∧ AllQ P (h b)) :
    AllQ P ((q >>= g) >>= h) := by
  induction hq with
  | ret a => obtain ⟨b, hb, hh⟩ := hg a; show AllQ P (g a >>= h); rw [hb]; exact hh
  | draw p k _ ih => exact .draw p _ ih
  | ask q k hq _ ih => exact .ask q _ hq ih

theorem allQ_map {P : Query → Prop} {p : Prog Query Query.Ans α} (f : α → β) (hp : AllQ P p) : AllQ P (f <$> p) := by
  rw [← bind_pure_comp]; exact allQ_bind hp fun a => allQ_pure _
theorem allQ_prg_bind {P : Query → Prop} {p : Prg α} {f : α → Prg β} (hp : AllQ P p.run) (hf : ∀ a, AllQ P (f a).run) :
    AllQ P (p >>= f).run := by
  rw [ExceptT.run_bind]
  refine allQ_bind hp fun r => ?_
  rcases r with _ | a
  · exact allQ_pure _
  · exact hf a
theorem allQ_prg_pure {P : Query → Prop} (a : α) : AllQ P (pure a : Prg α).run := .ret _
theorem allQ_prg_map {P : Query → Prop} {p : Prg α} (f : α → β) (hp : AllQ P p.run) : AllQ P (f <$> p).run := by
  rw [← bind_pure_comp]; exact allQ_prg_bind hp fun a => allQ_prg_pure _
theorem allQ_query {P : Query → Prop} (q : Query) (hq : P q) : AllQ P (query q).run :=
  .ask q _ hq fun _ => .ret _
theorem allQ_halt {P : Query → Prop} (h : Halt) : AllQ P (halt h : Prg α).run := .ret _
theorem allQ_need {P : Query → Prop} (p : Prop) [Decidable p] (h : Halt) : AllQ P (need p h).run := by
  unfold need; split_ifs <;> exact .ret _
theorem allQ_prg_ite {P : Query → Prop} {c : Prop} [Decidable c] {p q : Prg α} (hp : c → AllQ P p.run)
    (hq : ¬ c → AllQ P q.run) : AllQ P (if c then p else q).run := by
  split_ifs with h
  exacts [hp h, hq h]
theorem allQ_prg_seq {P : Query → Prop} {p : Prg (α → β)} {q : Prg α} (hp : AllQ P p.run) (hq : AllQ P q.run) :
    AllQ P (p <*> q).run := by
  rw [seq_eq_bind_map]
  exact allQ_prg_bind hp fun f => allQ_prg_map _ hq
theorem allQ_prg_mapM {P : Query → Prop} (f : α → Prg β) (l : List α) (hf : ∀ a ∈ l, AllQ P (f a).run) :
    AllQ P (l.mapM f).run := by
  induction l with
  | nil => exact allQ_prg_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact allQ_prg_bind (hf a (by simp)) fun b => allQ_prg_bind (ih fun a h => hf a (by simp [h])) fun _ => allQ_prg_pure _

theorem allR_lift {P : Query → Prop} (p : Prg α) (H : Here G) (hp : AllQ P p.run) : AllQ P (Run.prog (lift p : Run G α) H) := by
  rw [run_lift]; exact allQ_prg_map _ hp
theorem allR_bind {P : Query → Prop} (x : Run G α) (f : α → Run G β) (H : Here G) (hx : AllQ P (Run.prog x H))
    (hf : ∀ a H', AllQ P (Run.prog (f a) H')) : AllQ P (Run.prog (x >>= f) H) := by
  simp only [Run.prog, StateT.run_bind]
  exact allQ_prg_bind hx fun a => hf a.1 a.2
theorem allR_get_bind {P : Query → Prop} (f : Here G → Run G β) (H : Here G) (hf : AllQ P (Run.prog (f H) H)) :
    AllQ P (Run.prog (get >>= f) H) := hf
theorem allR_lift_bind {P : Query → Prop} (p : Prg α) (f : α → Run G β) (H : Here G) (hp : AllQ P p.run)
    (hf : ∀ a, AllQ P (Run.prog (f a) H)) : AllQ P (Run.prog (lift p >>= f) H) := by
  simp only [Run.prog, StateT.run_bind, lift, StateT.run_lift, ExceptT.run_bind]
  refine allQ_bind_pure_bind hp _ _ fun r => ?_
  rcases r with e | a
  · exact ⟨_, rfl, .ret _⟩
  · exact ⟨_, rfl, hf a⟩
theorem allR_set_bind {P : Query → Prop} (H' : Here G) (f : PUnit → Run G β) (H : Here G)
    (hf : AllQ P (Run.prog (f ⟨⟩) H')) : AllQ P (Run.prog (set H' >>= f) H) := hf
theorem allR_pure {P : Query → Prop} (a : α) (H : Here G) : AllQ P (Run.prog (pure a : Run G α) H) := .ret _
theorem within_hash (S : List Point) (y : Bytes) : Within S (.fn (.hash y)) := fun h => h.elim
theorem within_g (S : List Point) (w : String) (y : Bytes) (hw : label w ∈ [label "tie", label "seed", label "key", label "source"]) :
    Within S (.fn (.g (label w) y)) := fun h => absurd hw h
theorem within_prf (S : List Point) (key : Bytes) (w : String) (y : Bytes)
    (hw : label w ∈ [label "echo", label "run", label "pair"]) : Within S (.fn (.prf key (label w) y)) := fun h => absurd hw h
theorem allQ_hashAt (S : List Point) (w : String) (parts : List Bytes) : AllQ (Within S) (hashAt w parts).run :=
  allQ_prg_map _ (allQ_query _ (within_hash S _))
theorem allQ_gAt_quiet (S : List Point) (w : String) (parts : List Bytes)
    (hw : label w ∈ [label "tie", label "seed", label "key", label "source"]) : AllQ (Within S) (gAt w parts).run :=
  allQ_query _ (within_g S w _ hw)
theorem allQ_prfAt_quiet (S : List Point) (key : Bytes) (w : String) (parts : List Bytes)
    (hw : label w ∈ [label "echo", label "run", label "pair"]) : AllQ (Within S) (prfAt key w parts).run :=
  allQ_query _ (within_prf S key w _ hw)
theorem allQ_gAt_in (S : List Point) (w : String) (parts : List Bytes) (hz : (.inr (.g (label w) (encode parts)) : Point) ∈ S) :
    AllQ (Within S) (gAt w parts).run := allQ_query _ fun _ => hz
theorem allQ_prfAt_in (S : List Point) (key : Bytes) (w : String) (parts : List Bytes)
    (hz : (.inr (.prf key (label w) (encode parts)) : Point) ∈ S) : AllQ (Within S) (prfAt key w parts).run :=
  allQ_query _ fun _ => hz
theorem allQ_leave (S : List Point) (m : Option Bytes) : AllQ (Within S) (query (.leave m)).run :=
  allQ_query _ trivial
theorem allQ_within_mono {S S' : List Point} (hS : ∀ z ∈ S, z ∈ S') {p : Prog Query Query.Ans α}
    (h : AllQ (Within S) p) : AllQ (Within S') p := by
  refine allQ_mono (fun q hq => ?_) h
  cases q with
  | fn f => exact fun hr => hS _ (hq hr)
  | ora o => exact fun hr => hS _ (hq hr)
  | _ => trivial
end Refine.MoulinMajorityFull
