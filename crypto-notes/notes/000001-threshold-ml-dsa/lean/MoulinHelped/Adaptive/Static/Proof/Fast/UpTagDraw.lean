-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpTagDraw`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagAlg
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpTag
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_sample)
variable {G : Setup} {g : Oracles} {s : State G} {a b : OnlineRun G} {c k of : ℕ} {x : OutputShares → Vals} {sums : Vals} {l : List Box.KeyState}

def totAt (s : State G) (a : OnlineRun G) : OutputShares := secretOf a.transcript.task.testers (G.f (G.committee a.party)) (s.sharesOf a.own.1)
def baseAt (s : State G) (a : OnlineRun G) (of : ℕ) (x : OutputShares → Vals) : Vals :=
  (s.fast.drawn.lookup (of, 0)).getD (cut (2944, 1280) (x (totAt s a)))
def errAt (s : State G) (a : OnlineRun G) (of : ℕ) (x : OutputShares → Vals) (sums : Vals) : Vals :=
  cat (5912, 2608) (x (totAt s a) - baseAt s a of x) (narrow (element (totAt s a .tagTest) 2 + element sums 0))
def vecAt (s : State G) (a : OnlineRun G) (k of : ℕ) (x : OutputShares → Vals) (sums u : Vals) : Vals := let e := errAt s a of x sums
  kept (a.transcript.task.receivers ≠ ∅) k (element (totAt s a .tagTest) 7) (picks (a.transcript.task.receivers ≠ ∅) k (∃ g, (e g).1 ≠ 0, ∃ g, (e g).2 ≠ 0) u)
def lifted (a : OnlineRun G) (v : Vals) (b : OnlineRun G) : OnlineRun G := if b.own.1 = a.own.1 ∧ b.party ∈ a.transcript.task.testers then
  { b with own := (a.own.1, b.own.2 + Pi.single .tagTest (vanishing (G.committee a.party) b.party • v)) } else b
def bumped (s : State G) (a : OnlineRun G) (k of : ℕ) (base v : Vals) : State G := { s with
  fast.drawn := ((a.own.1, k), v) :: (if k < 5 then [] else [((of, 0), base)]) ++ s.fast.drawn, runs := s.runs.map (lifted a v) }
def Draws (s : State G) (no k : ℕ) : Prop := ¬ (k = 2 ∨ (s.fast.drawn.lookup (no, k)).isSome)
theorem retag_still (h : ¬ Draws s a.own.1 k) : s.retag a k of x sums = pure s := if_pos (not_not.1 h)
theorem fixed_retag (h : Draws s a.own.1 k) : fixed g (s.retag a k of x sums) =
    (unif (Fin 128 → Twin)).map fun u => bumped s a k of (baseAt s a of x) (vecAt s a k of x sums (nth u)) := by
  refine (congrArg (fixed g) (if_neg h)).trans ((fixed_bind ..).trans ?_)
  rw [fixed_sample, PMF.map]
  refine congrArg _ (funext fun u => ?_)
  dsimp only [comp]
  rw [fixed_pure]
  refine congrArg (fun v => PMF.pure (bumped s a k of (baseAt s a of x) v)) ?_
  unfold vecAt kept picks errAt baseAt totAt
  convert rfl
theorem bumped_still (base v : Vals) : ¬ Draws (bumped s a k of base v) a.own.1 k := fun h => h (.inr (by simp [bumped]))
theorem lifted_seat (v : Vals) : (lifted a v b).party = b.party ∧ (lifted a v b).own.1 = b.own.1 ∧ (lifted a v b).transcript = b.transcript ∧
    (lifted a v b).log = b.log ∧ (lifted a v b).wait = b.wait ∧ (lifted a v b).result = b.result := by
  unfold lifted; split_ifs with h
  exacts [⟨rfl, h.1.symm, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
theorem lifted_took (v : Vals) (r : Broadcast G) : (lifted a v b).took r = lifted a v (b.took r) := by
  unfold lifted OnlineRun.took; dsimp only; split_ifs <;> rfl
theorem lifted_take (v : Vals) (tags fr r p) : (lifted a v b).take tags fr r p = b.take tags fr r p := by
  unfold lifted; split_ifs <;> rfl
theorem held_congr {s' : State G} (h : s'.runs.map (fun b => (b.party, b.own)) = s.runs.map fun b => (b.party, b.own)) :
    s'.sharesOf = s.sharesOf := by
  have e (s : State G) (no j) : s.sharesOf no j =
      ((s.runs.map fun b => (b.party, b.own)).find? fun b => b.1 = j ∧ b.2.1 = no).elim 0 (·.2.2) := by
    rw [State.sharesOf, List.find?_map]
    show _ = (Option.map _ (s.runs.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _
    cases s.runs.find? fun b => b.party = j ∧ b.own.1 = no <;> rfl
  funext no j; rw [e, e, h]
theorem held_put (h : s.runs[c]? = some b) (r : Broadcast G) : (s.put c (b.took r)).sharesOf = s.sharesOf := held_congr (by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 h
  show (s.runs.set c _).map _ = _
  rw [List.map_set]
  exact (congrArg _ (List.getElem_map (fun b : OnlineRun G => (b.party, b.own)) (h := by simpa using hc)).symm).trans (List.set_getElem_self _))
theorem fixed_retag_put (h : s.runs[c]? = some b) (r : Broadcast G) (d : Draws s a.own.1 k) :
    fixed g ((s.put c (b.took r)).retag a k of x sums) = (unif (Fin 128 → Twin)).map fun u => let v := vecAt s a k of x sums (nth u)
      (bumped s a k of (baseAt s a of x) v).put c (lifted a v (b.took r)) := by
  rw [fixed_retag (s := s.put c (b.took r)) d]
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  have t : totAt (s.put c (b.took r)) a = totAt s a := by rw [totAt, held_put h]; rfl
  have e : baseAt (s.put c (b.took r)) a of x = baseAt s a of x := by rw [baseAt, t]; rfl
  have e' : vecAt (s.put c (b.took r)) a k of x sums (nth u) = vecAt s a k of x sums (nth u) := by simp only [vecAt, errAt, t, e]
  rw [e, e']
  simp only [bumped, State.put, List.map_set]

variable {wide : Bool → X Vals} {pad : Pad G}
theorem fixed_settle_tag (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, s.runs[c]? = some a →
    fixed g (State.settle (hooksOf wide true pad) c p s) = match p.head g with
      | .send f k => (fixed g (retagging a f.step (s.called g a p))).map fun s₁ => s₁.sends c (s₁.runs[c]?.getD a) f k
      | _ => PMF.pure (s.ends g c a p) := by
  induction p with
  | done b => intro s h; simp only [State.settle, h]; rfl
  | fail => intro s _; rfl
  | send f k _ =>
    intro s h
    simp only [State.settle, h, Option.elim, fixed_bind]
    rfl
  | ask x k ih =>
    intro s h
    simp only [State.settle, h, Option.elim]
    show fixed g (s.serve a x >>= _) = _
    rw [fixed_bind, fixed_serve, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem called_side (p : PostCommit G (Option ReadyBatch)) : (s.called g a p).fast = s.fast := by
  unfold State.called
  induction p.asks g generalizing s with
  | nil => rfl
  | cons x l ih => exact ih.trans (by cases x <;> rfl)
def Still (g : Oracles) (s : State G) (no : ℕ) (p : PostCommit G (Option ReadyBatch)) : Prop :=
  ∀ f k n of x y, p.head g = .send f k → f.step = .tag n of x y → ¬ Draws s no n
theorem retagging_still {f : Outgoing G OutputShares} (h : ∀ n of x y, f.step = .tag n of x y → ¬ Draws s a.own.1 n) :
    retagging a f.step s = pure s := by
  unfold retagging; split
  · rename_i e; exact retag_still (h _ _ _ _ e)
  · rfl
theorem settle_still {p : PostCommit G (Option ReadyBatch)} (h : s.runs[c]? = some a) (st : Still g s a.own.1 p) :
    fixed g (State.settle (hooksOf wide true pad) c p s) = PMF.pure (s.ends g c a p) := by
  rw [fixed_settle_tag p s h]
  split
  · rename_i f k e
    rw [retagging_still fun n of x y e' => by unfold Draws; rw [called_side]; exact st f k n of x y e e', fixed_pure, PMF.pure_map,
      called_runs, h, State.ends, e]; rfl
  · rfl
theorem next_still {r p} (st : ∀ b P, s.runs[c]? = some b → b.take s.tags (fun _ => False) r p = some (.inr P) → Still g s b.own.1 P) :
    fixed g (State.answer (hooksOf wide true pad) (.next c r p) s) = fixed g (State.answer (plainHooks wide pad) (.next c r p) s) := by
  rw [answer_next, answer_next]
  rcases h : s.runs[c]? with _ | b
  · rfl
  dsimp only
  rcases e : b.take s.tags (fun _ => False) r p with _ | x | P
  · rfl
  · rfl
  · dsimp only
    rw [settle_still (put_get h (b.took r)) (st b P h e), fixed_settle g wide _ _ (put_get h _)]

section
variable {r p P f q} (h : s.runs[c]? = some b) (e : b.take s.tags (fun _ => False) r p = some (.inr P)) (hd : P.head g = .send f q)
  (ha : P.asks g = []) (st : f.step = .tag k of x sums) (d : Draws s b.own.1 k)
include h e hd ha st d
theorem draws_mid : fixed g (State.answer (hooksOf wide true pad) (.next c r p) s) =
    (fixed g (retagging (b.took r) f.step s)).bind fun s₁ => fixed g (State.answer (hooksOf wide true pad) (.next c r p) s₁) := by
  have cl (s : State G) (a) : s.called g a P = s := by rw [State.called, ha]; rfl
  rw [answer_next, h]; dsimp only; rw [e]; dsimp only
  rw [fixed_settle_tag P _ (put_get h _), hd]; dsimp only
  rw [cl, st, retagging, retagging, fixed_retag_put (a := b.took r) h r d, fixed_retag (a := b.took r) d, PMF.map_comp, PMF.bind_map, PMF.map]
  refine congrArg _ (funext fun u => ?_)
  generalize baseAt s (b.took r) of x = β
  generalize hv : vecAt s (b.took r) k of x sums (nth u) = v
  have h' : (bumped s (b.took r) k of β v).runs[c]? = some (lifted (b.took r) v b) := by rw [bumped, List.getElem?_map, h]; rfl
  simp only [comp, hv]
  rw [answer_next, h']; dsimp only
  rw [lifted_take, show (bumped s (b.took r) k of β v).tags = s.tags from rfl, e]; dsimp only
  rw [settle_still (put_get h' _) fun f' _ n _ _ _ e1 e2 => ?_, State.ends, hd, cl, lifted_took, put_get h']
  · rfl
  · obtain ⟨rfl, -⟩ := PartySteps.send.inj (hd.symm.trans e1)
    obtain ⟨rfl, -⟩ := Step.tag.inj (st.symm.trans e2)
    rw [lifted_took, (lifted_seat v).2.1]
    exact bumped_still (a := b.took r) β v
theorem draws_sim : onBox G g (State.answer Sim.hooks (.next c r p) s) l =
    (fixed g (retagging (b.took r) f.step s)).bind fun s₁ => onBox G g (State.answer Sim.hooks (.next c r p) s₁) l := by
  have cl (s : State G) (a) : s.called g a P = s := by rw [State.called, ha]; rfl
  have bf (a : OnlineRun G) (s : State G) : Sim.before a (.tag k of x sums) s = viaIdeal (s.retag a k of x sums) := by
    unfold Sim.before; split <;> first | rfl | simp_all
  rw [answer_next, h]; dsimp only; rw [e]; dsimp only
  rw [onBox_settle g l P _ (put_get h _), hd]; dsimp only
  rw [cl, st, bf, onBox_boxed, retagging, fixed_retag_put (a := b.took r) h r d, fixed_retag (a := b.took r) d, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.map]
  refine congrArg _ (funext fun u => ?_)
  generalize baseAt s (b.took r) of x = β
  generalize hv : vecAt s (b.took r) k of x sums (nth u) = v
  have h' : (bumped s (b.took r) k of β v).runs[c]? = some (lifted (b.took r) v b) := by rw [bumped, List.getElem?_map, h]; rfl
  simp only [comp, hv]
  rw [answer_next, h']; dsimp only
  rw [lifted_take, show (bumped s (b.took r) k of β v).tags = s.tags from rfl, e]; dsimp only
  rw [onBox_settle g l P _ (put_get h' _), hd]; dsimp only
  rw [cl, st, bf, retag_still, onBox_boxed, fixed_pure, PMF.pure_map, PMF.pure_map, lifted_took, put_get h']
  · rfl
  · rw [lifted_took, (lifted_seat v).2.1]
    exact bumped_still (a := b.took r) β v
end
end MoulinHelped.Adaptive.UpTag
