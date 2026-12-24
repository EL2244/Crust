import Gyre.Party.Proof.SeedWire
/-! # A member reads its seeds at few places: the steps after dealing -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Member
open Gyre.Engine (Plan)
variable {O : Oracles} {S S' : Keyed} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {x : Member} {id id' : Identity}

def plain : Phase → Phase | .hello _ => .hello [] | p => p
/-- The member without its secret seeds. -/
def ers (x : Member) : Member :=
  { x with link := [], hedge := [], seed := zeros 32, phase := plain x.phase, stored := x.stored.map fun s => ({ s.1 with link := [] }, s.2) }
/-- What no step after dealing changes. -/
structure Stay (x y : Member) : Prop where
  (task : y.task = x.task) (me : y.me = x.me) (link : y.link = x.link) (seed : y.seed = x.seed) (batch : y.batch = x.batch)
  (hedge : y.hedge = x.hedge) (calls : y.calls = x.calls) (dealt : ∀ b, y.phase ≠ .hello b) (members : ∀ r, y.phase = .running r → ∀ l ∈ r.members, l ∈ x.task.who.all)
structure Ctx (O : Oracles) (S S' : Keyed) (x : Member) (id id' : Identity) : Prop where
  kind : x.task.kind ≠ .reshare
  len : ∀ k b, (O.digest k b).length = 64
  listed : ∀ l ∈ x.batch.listed, l ∈ x.task.who.all
  keys : Keys S S' (· ∈ x.task.who.all) x.seed (zeros 32) x.batch.sid x.me
  signs : Signs O S S' id id'
  kem : S'.linkKemSeed [] = S.linkKemSeed x.link
/-- The replies are equal and show no seed, and the members are equal but for seeds. -/
def Rel (x : Member) (a a' : Bytes × Member) : Prop := a' = (a.1, ers a.2) ∧ a.1.head? ≠ some 6 ∧ Stay x a.2
theorem made_eq (c : Ctx O S S' x id id') {l} (h : l ∈ x.task.who.all) : (ers x).made (put O S') l = x.made (put O S) l := (c.keys l h).1
theorem parts_eq (c : Ctx O S S' x id id') {r v req} (h : ∀ l ∈ req.active, l ∈ x.task.who.all) :
    (ers x).parts (put O S') r v req = x.parts (put O S) r v req := by
  unfold parts
  refine congrArg (fun l => 2 :: pack l) (List.flatMap_congr fun b _ => ?_)
  refine if_congr Iff.rfl (List.map_congr_left fun k _ => congrArg (_ + List.sum ·) (List.map_congr_left fun l m => ?_)) rfl
  beta_reduce; rw [made_eq c (h l (group_mem _ _ _ l (List.mem_of_mem_erase m)))]; rfl
theorem answerParts_eq (c : Ctx O S S' x id id') {r v req} (h : ∀ l ∈ req.active, l ∈ x.task.who.all) :
    (ers x).answerParts (put O S') r v req = x.answerParts (put O S) r v req := if_congr Iff.rfl (parts_eq c h) rfl
theorem answerParts_head {r v req} : (x.answerParts O r v req).head? ≠ some 6 := by unfold answerParts parts; split <;> simp
theorem vouched_iff (c : Ctx O S S' x id id') {l} (h : l ∈ x.task.who.all) (a y) : (ers x).Vouched (put O S') l a y ↔ x.Vouched (put O S) l a y := by
  unfold Vouched; rw [made_eq c h]; rfl
theorem quorum_iff (c : Ctx O S S' x id id') {r : Run} (h : ∀ l ∈ r.members, l ∈ x.task.who.all) (k b) :
    (ers x).Quorum (put O S') r k b ↔ x.Quorum (put O S) r k b :=
  exists_congr fun l => and_congr_right fun hl => by
    rw [List.countP_congr (q := fun a => decide (x.Vouched (put O S) a.1 a.2 (x.statement (put O S) r k (zeros 64)))) fun a ha => by
      simp only [decide_eq_true_eq]; exact vouched_iff c (h _ (proofs_mem hl a ha)) _ _]; rfl
theorem opened_eq (c : Ctx O S S' x id id') {r : Run} (h : ∀ l ∈ r.members, l ∈ x.task.who.all) (k v b) :
    (ers x).opened (put O S') r k v b = x.opened (put O S) r k v b := by
  unfold opened
  refine Option.bind_congr fun base _ => ?_
  refine if_congr Iff.rfl rfl (Option.bind_congr fun l hl => Option.bind_congr fun w _ => ?_)
  refine if_congr ?_ rfl rfl
  rw [List.countP_congr (q := fun a => decide (x.Vouched (put O S) a.1 a.2 (x.statement (put O S) r k
    (O.digest 19 (pack (through (base ++ [x.me]) (w ++ [v]) a.1 v.length)))))) fun a ha => by
      simp only [decide_eq_true_eq]; exact vouched_iff c (h _ (proofs_mem hl a ha)) _ _]; rfl
theorem stay_at {r : Run} (h : ∀ l ∈ r.members, l ∈ x.task.who.all) : Stay x (x.at' r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [at'], fun _ e => by cases e; exact h⟩
theorem echo_rel {r : Run} (h : ∀ l ∈ r.members, l ∈ x.task.who.all) (k) : Rel x (x.echo (put O S) r k) ((ers x).echo (put O S') r k) :=
  ⟨rfl, by simp [echo], { stay_at h with }⟩
theorem enter_rel (c : Ctx O S S' x id id') {req : Request} (hq : ∀ l ∈ req.active, l ∈ x.task.who.all) (P : Plan Fq) {r : Run}
    (h : ∀ l ∈ r.members, l ∈ x.task.who.all) :
    Rel x (x.enter (put O S) E Ends (some id) req r P) ((ers x).enter (put O S') E Ends (some id') req r P) := by
  induction P generalizing r with
  | coin k ih => exact ih _ h
  | lock k ih => exact ih h
  | sum v k => exact ⟨Prod.ext (answerParts_eq c hq) rfl, answerParts_head, stay_at h⟩
  | echo k => exact echo_rel (r := { r with plan := .echo k }) h _
  | «show» v note k => exact ⟨rfl, by simp [enter], { stay_at (r := { r with
      plan := .show v note k, shown := if ¬ r.locked then 0 else if note = [] then r.shown + 1 else 1 }) h with }⟩
  | tell v k =>
    unfold enter; rw [if_neg c.kind, if_neg (show (ers x).task.kind ≠ _ from c.kind)]
    exact ⟨rfl, by simp, { stay_at (r := { r with plan := k, view := O.view r.view 15 [] }) h with }⟩
  | ask k => exact ⟨rfl, by simp [enter], stay_at h⟩
  | store rho t s1 =>
    unfold enter; dsimp only [Option.elim]; rw [c.signs _ _ (c.len ..)]
    refine ⟨?_, by simp, { stay_at (r := { r with plan := .stop }) h with }⟩
    split <;> rfl
  | stop => exact ⟨rfl, by unfold enter; split <;> simp, stay_at h⟩
theorem begin_rel (c : Ctx O S S' x id id') {req : Request} (hq : ∀ l ∈ req.active, l ∈ x.task.who.all) {D} (h : ∀ l ∈ D, l ∈ x.task.who.all)
    (own got failed b) : Rel x (x.begin (put O S) H E Ends (some id) own got failed D b req)
      ((ers x).begin (put O S') H E Ends (some id') own got failed D b req) := enter_rel c hq _ h
/-- The same for steps that may abort. -/
def RelE (x : Member) : Reply → Reply → Prop
  | .ok a, .ok a' => Rel x a a'
  | .error e, .error e' => e' = e
  | _, _ => False
theorem wellFormed_mem (c : Ctx O S S' x id id') {header b D req} (h : x.wellFormed (put O S) header b = some (D, req)) :
    (∀ l ∈ D, l ∈ x.task.who.all) ∧ ∀ l ∈ req.active, l ∈ x.task.who.all := by
  unfold wellFormed at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h; exact ⟨fun a m => c.listed _ (parties_mem hl a m), fun a m => c.listed _ (parties_mem hl _ (request_mem ho a m))⟩
  · cases h
theorem test_rel (c : Ctx O S S' x id id') (header own got b) :
    RelE x (x.test (put O S) H E Ends (some id) header own got b) ((ers x).test (put O S') H E Ends (some id') header own got b) := by
  unfold test
  rw [show (ers x).wellFormed (put O S') header b = x.wellFormed (put O S) header b from rfl]
  cases e : x.wellFormed (put O S) header b with
  | none => exact rfl
  | some y =>
    obtain ⟨D, req⟩ := y; obtain ⟨h1, h2⟩ := wellFormed_mem c e
    dsimp only; split
    · exact begin_rel c h2 h1 ..
    rw [show (ers x).link = [] from rfl, c.kem]
    show RelE x (if _ then _ else _) (if _ then _ else _)
    split
    · rw [if_pos (by assumption)]; exact begin_rel c h2 h1 ..
    · rw [if_neg (by assumption)]
      refine ⟨Prod.ext (congrArg (11 :: ·) (List.flatMap_congr fun i _ => congrArg (byte x.me :: byte i :: ·) (c.signs _ _ (c.len ..)))) rfl, by simp,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
theorem answer_rel (c : Ctx O S S' x id id') (hs : Stay x x) (b) : RelE x (x.answer (put O S) b) ((ers x).answer (put O S') b) := by
  unfold Member.answer
  rw [show objections (put O S') (ers x).task.who (ers x).batch.listed b 0 = objections (put O S) x.task.who x.batch.listed b 0 from rfl]
  cases e : objections (put O S) x.task.who x.batch.listed b 0 with
  | none => exact rfl
  | some l => exact ⟨Prod.ext (congrArg (12 :: ·) (List.flatMap_congr fun a m =>
      fresh_eq c.keys (c.listed _ (objections_mem e a (List.mem_filter.1 m).1)))) rfl, by simp, hs⟩
theorem answered_rel (c : Ctx O S S' x id id') (own got missing failed t b) :
    RelE x (x.answered (put O S) H E Ends (some id) own got missing failed t b)
      ((ers x).answered (put O S') H E Ends (some id') own got missing failed t b) := by
  unfold answered
  show RelE x (match parties b 0 x.batch.listed with | some l => _ | _ => _) (match parties b 0 x.batch.listed with | some l => _ | _ => _)
  cases parties b 0 x.batch.listed with
  | none => exact rfl
  | some l =>
    show RelE x (match parties t 0 x.batch.listed with | some l => _ | _ => _) (match parties t 0 x.batch.listed with | some l => _ | _ => _)
    cases e : parties t 0 x.batch.listed with
    | none => exact rfl
    | some D =>
      show RelE x (match request b _ D x.batch.f with | some l => _ | _ => _) (match request b _ D x.batch.f with | some l => _ | _ => _)
      cases e' : request b (1 + l.length * (1 + sealBytes)) D x.batch.f with
      | none => exact rfl
      | some req =>
        dsimp only; split
        · exact rfl
        · exact begin_rel c (fun a m => c.listed _ (parties_mem e _ (request_mem e' a m))) (fun a m => c.listed _ (parties_mem e a m)) ..
end Gyre.Party.Seeds
