import Graupel.Proof.Delivery.TieFreshBase
import Graupel.Witness.Builds.Value.Run
open Graupel.Proof
/-! # Graupel: no step before W2 reads a pad on v, and preprocessing does not call the hash H -/
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Luck.Some
variable {E : Evaluator} {F : Primitives E} {msg : Bytes} {h : Prop} {α : Type}

/-! ## The calls of the early steps -/
/-- The call reads no pad on v, and it goes to H only if h holds. -/
def Plain (h : Prop) : Call E → Prop | .prf _ (.pad _ _ .value _) => False | .oracle (.H _) => h | _ => True
/-- The input belongs to preprocessing, or to step W1 if h holds. -/
def Before (h : Prop) : Input → Prop | .openers _ | .values _ => False | .sign .. => h | _ => True
theorem plain_oracle (u : h) (z) : Plain (E := E) h (.oracle z) := by cases z <;> first | exact u | trivial
theorem plain_hash (x) : Only (Plain h) (hash (E := E) x) := only_call trivial
theorem plain_coins (p σ u x) : Only (Plain h) (coins (E := E) p σ u x) := only_call trivial
theorem plain_commit (p S σ rid a b) : Only (Plain h) (commitW (E := E) p S σ rid a b) :=
  (plain_coins ..).bind fun _ => (plain_coins ..).bind fun _ =>
    Only.bind (only_each fun _ => by split_ifs; exacts [only_call trivial, trivial]).map fun _ =>
      (plain_coins ..).bind fun _ => (only_call trivial).bind fun _ => trivial
theorem plain_gated (p S view o) : Only (Plain h) (gated (E := E) p S view o) := by
  unfold gated; dsimp only
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  exact Only.map (only_forEach fun _ _ => Only.map (only_call trivial))
theorem plain_step (s : State E) (r x) (early : Before h x) : Only (Plain h) (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (u : Only (Plain h) a) (u' : Only (Plain h) b) :
      Only (Plain h) (ite c a b) := by split_ifs <;> assumption
  unfold step
  dsimp only
  split
  all_goals first | exact False.elim early | skip
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible exact plain_hash ..
    | with_reducible exact plain_coins ..
    | with_reducible exact plain_gated ..
    | with_reducible exact plain_commit ..
    | exact only_digest (plain_oracle early) ..
    | split
    | exact trivial
    | exact fun _ => trivial
    | exact only_call trivial

/-! ## The moves of the coordinator -/
variable (F) in
def Soon (h : Prop) : Move (scheme F 2 4) → Prop
  | .oracle z => Plain (E := E) h (.oracle z)
  | .step _ _ x => ∀ p x', input p x = some x' → Before h x'
  | _ => False
theorem plain_moved {i n x} (early : Soon F h (.step i n x)) (s : State E) : Only (Plain h) (Out.moved s n x) := by
  unfold Out.moved
  cases e : input s.secrets x
  exacts [trivial, plain_step _ _ _ (early _ _ e)]
theorem soon_round {run x} (u : ∀ p x', input p x = some x' → Before h x') (l) : Moves (Soon F h) (Control.round F 2 4 run x l) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact ⟨u, fun _ => ih.bind fun _ => trivial⟩
theorem soon_prepare : Moves (Soon F h) (prepare F 2 4 pair) := by
  unfold prepare
  iterate 4 refine Moves.bind (soon_round (fun _ _ e => by cases e; trivial) _) fun _ => ?_
  trivial
theorem soon_asks (p : Prog Oracle Oracle.Ans α) : Moves (Soon F True) (asks F 2 4 p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨plain_oracle trivial x, ih⟩
theorem soon_opening (pk) : Moves (Soon F True) (opening F pk msg) := by
  rw [opening_eq]
  refine soon_prepare.bind fun b => (soon_round (fun p x e => ?_) _).bind fun _ => (soon_asks _).bind fun _ =>
    (soon_asks _).bind fun _ => (soon_asks _).bind fun _ => trivial
  simp only [input, request] at e
  split_ifs at e; cases e; trivial
theorem Plain.tie {P : Call E → Prop} {p : Code E α} (u : Only P p) : Luck.Tie.Only P p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
/-- A program whose moves belong to preprocessing leads to no call of H. -/
theorem no_hash {p : Player F 2 4 α} (early : Moves (Soon F False) p) (w) :
    Luck.Tie.Only (fun z => ∀ x, z ≠ .H x) (p.serve (model F 2 4).answer w) := by
  have plain {z} (u : Plain (E := E) False (.oracle z)) (x) : z ≠ .H x := by rintro rfl; exact u
  induction p generalizing w with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (early b) w
  | ask x k ih =>
    refine Luck.Tie.Only.bind (p := (model F 2 4).answer x w) ?_ fun r => ih r.1 (early.2 r.1) r.2
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · exact ⟨plain early.1, fun _ => trivial⟩
    · rw [answer_step]
      split_ifs
      swap; · trivial
      refine Luck.Tie.Only.bind (fun _ => trivial) fun _ => Luck.Tie.Only.bind
        (p := (Out.moved (w.state i) n x).via (primitives F (w.state i : State E).secrets.keys))
        (Luck.Tie.only_via (fun y u => ?_) (Plain.tie (plain_moved early.1 _))) fun _ => trivial
      rcases y with z | _ | _
      exacts [⟨plain u, fun _ => trivial⟩, trivial, trivial]
    · exact early.1.elim
    · exact x.elim

/-! ## Two PRFs that differ in the pads on v alone -/
variable (f : Key → (x : PrfInput) → x.Ans)
/-- The same state of the game, with the PRF f. -/
def carried (w : Conf F 2 4) : Conf (withPrf F f) 2 4 :=
  ⟨⟨w.log.pub, w.log.events.map (sameEvent F F.prf f 2 4)⟩, w.state, ()⟩
variable (same : ∀ keys x, Plain True x → primitives F keys x = primitives (withPrf F f) keys x)
include same
theorem answer_carried (x : Move (scheme F 2 4)) (early : Soon F True x) (w) :
    (carry F f 2 4 ∅ x).serve (model (withPrf F f) 2 4).answer (carried f w) =
      (fun r => (r.1, carried f r.2)) <$> (model F 2 4).answer x w := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · have ok : Out.Allowed (withPrf F f) 2 4 (carried f w) i n x ↔ Out.Allowed F 2 4 w i n x := by
      by_cases bad : w.log.Corrupt i
      · exact iff_of_false (fun u => u.1 (List.mem_map.2 ⟨_, bad, rfl⟩)) fun u => u.1 bad
      · exact allowed_iff (F := F) (f := F.prf) (C := ∅) (by simp [Like, carried]) bad (notMem_empty i) n x
    have one : carry F f 2 4 ∅ (.step i n x) = call (Move.step (S := scheme (withPrf F f) 2 4) i n x) := by
      rw [carry]; exact if_neg (notMem_empty i)
    erw [one, Common.serve_call, answer_step, answer_step]
    by_cases al : Out.Allowed F 2 4 w i n x
    swap; · rw [if_neg al, if_neg (mt ok.1 al)]; rfl
    rw [if_pos al, if_pos (ok.2 al), (plain_moved early (w.state i)).via_eq (same _)]
    refine Eq.symm ((Text.then_map ..).trans (bind_congr fun _ => (Text.map_twice ..).trans ?_))
    rfl
  · exact early.elim
  · exact x.elim
theorem serve_carried {p : Player F 2 4 α} (early : Moves (Soon F True) p) (w) :
    (p.via (carry F f 2 4 ∅)).serve (model (withPrf F f) 2 4).answer (carried f w) =
      (fun r => (r.1, carried f r.2)) <$> p.serve (model F 2 4).answer w := by
  rw [Text.serve_via]
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (early b) w)
  | ask x k ih =>
    refine (congrArg (Prog.bind · _) (answer_carried f same x early.1 w)).trans ((Law.map_bind ..).trans
      (Eq.trans ?_ (Law.bind_assoc ((model F 2 4).answer x w) ..).symm))
    exact congrArg _ (funext fun y => ih y.1 (early.2 y.1) y.2)
omit same in
theorem opening_carry (pk) : (opening F pk msg).via (carry F f 2 4 ∅) = opening (withPrf F f) pk msg := by
  have ora (z : Oracle) : ∀ j y, Call.oracle (E := E) z ≠ .prf j y := nofun
  unfold opening
  dsimp only
  rw [Hop.via_bind, requested_carry F f 2 4 ∅ fun j _ => notMem_empty j]
  refine congrArg _ (funext fun ⟨⟨rid, x⟩, r⟩ => ?_)
  dsimp only
  rw [Hop.via_bind, code_carry F f 2 4 ∅ (only_each fun _ => only_each fun _ => only_unmask ora ..)]
  refine congrArg _ (funext fun o => ?_)
  rw [Hop.via_bind, code_carry F f 2 4 ∅ (only_digest ora ..)]
  refine congrArg _ (funext fun μ => ?_)
  rw [Hop.via_map, code_carry F f 2 4 ∅ (only_each fun a => ?_)]
  refine (only_openAll (fun _ _ => only_oracle ora _) ..).bind fun y => ?_
  cases y; exacts [trivial, only_pick ora ..]
theorem front_carried : front (withPrf F f) msg = (fun y => (y.1, y.2.1, carried f y.2.2)) <$> front F msg := by
  unfold front dealThen
  iterate 3 (rw [Text.then_map]; refine bind_congr fun _ => ?_)
  rename_i κ a K
  have start : (dealtBy (withPrf F f) 2 4 κ a K).start (withPrf F f) {3} = carried f ((dealtBy F 2 4 κ a K).start F {3}) := by
    simp only [carried, Dealt.start, List.map_map]
    rfl
  dsimp only
  rw [start, ← opening_carry, serve_carried f same (soon_opening _), Text.map_twice, Text.map_twice]
  rfl
end Graupel.Builds.Value
