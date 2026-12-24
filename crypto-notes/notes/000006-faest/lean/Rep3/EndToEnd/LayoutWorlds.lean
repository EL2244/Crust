import Rep3.Spec.Layouts
import Rep3.EndToEnd.SetUp
/-! A local translation of inputs and outputs can be moved into the environment. -/
namespace Faest.Rep3.E2E.Relayout
open Prog hiding pure bind
set_option maxHeartbeats 50000

section
variable {α : Type} (f : α → Option α)

def status : Status α → Status α | .output a => (f a).elim .stopped .output | s => s
def trace (t : Trace α) : Trace α := ⟨t.toPrev, t.toNext, status f t.status⟩
def view (v : View α) : View α := ⟨v.messages, fun i => status f (v.status i)⟩
def net (N : Net α) : Net α := ⟨fun i => (N.proc i).map (reading f), N.arrived⟩

theorem run_reading (p : Proc α) (a b) : (reading f p).run a b = trace f (p.run a b) := by
  induction p generalizing a b with
  | done x => simp only [reading, Proc.run, trace, status]; cases f x <;> rfl
  | stop => rfl
  | round _ _ u v k ih => simp only [reading, Proc.run, ih]; cases receive u a <;> cases receive v b <;> rfl

theorem trace_net (N : Net α) (i) : (net f N).trace i = trace f (N.trace i) := by
  simp only [Net.trace, net]; cases N.proc i
  · rfl
  · exact run_reading ..

theorem sent_net (N : Net α) (i j) : (net f N).sent i j = N.sent i j := by simp only [Net.sent, trace_net, trace]
theorem view_net (N : Net α) (c) : (net f N).view c = view f (N.view c) := by simp only [Net.view, sent_net, trace_net, trace, view]
end

variable (Y : Layout)

def pre : Action → Action | .join i d x => .join i d (Y.put i x) | a => a
def post (r : Result) : Option Result := (Y.read r.1).map (·, r.2)
def through (w : World) : World := fun h => view (post Y) (w (h.map (pre Y)))

theorem netAfter_reading {α} (f : α → Option α) (c) (code : Party → Bits → Bits → Proc α) (h) :
    netAfter c (fun i d x => reading f (code i d (Y.put i x))) h = net f (netAfter c code (h.map (pre Y))) := by
  induction h using SetUp.snoc_induction with
  | nil => rfl
  | snoc l a ih =>
    rw [List.map_append, List.map_singleton, SetUp.netAfter_snoc, SetUp.netAfter_snoc, ih]
    generalize netAfter c code _ = N
    cases a with
    | join i d x =>
      simp only [pre, SetUp.act, Net.join, net]
      congr 1; funext j; split
      · cases N.proc i <;> rfl
      · rfl
    | send j m => cases c <;> rfl
    | deliver i j =>
      simp only [pre, SetUp.act, Net.deliver, sent_net]
      rw [show (net f N).arrived = N.arrived from rfl]
      cases (N.sent i j)[(N.arrived i j).length]? <;> rfl

theorem real_eq (E : Setting) (π σ) : E.real (Y.protocol π) σ = through Y (E.real π σ) := by
  funext h
  simp only [through, Setting.real]
  rw [← view_net, ← netAfter_reading]
  congr 2; funext i d x
  simp only [Protocol.start, reading, apply_ite (reading (post Y))]; rfl

theorem joined_pre (h : List Action) (i) : joined (h.map (pre Y)) i = (joined h i).map fun e => (e.1, Y.put i e.2) := by
  simp only [joined, List.findSome?_map, List.map_findSome?]
  congr 1; funext a
  cases a with
  | join j d x => by_cases e : j = i <;> simp [pre, e]
  | _ => rfl

theorem allJoined_pre (c) (h : List Action) : allJoined c (h.map (pre Y)) = allJoined c h := by
  simp only [allJoined, joined_pre, Option.isSome_map]

theorem hide_pre (h : List Action) : (h.map (pre Y)).map Action.hide = h.map Action.hide := by
  rw [List.map_map]; congr 1; funext a; cases a <;> rfl

variable {Y} {P P' : Program}

theorem box_eq (r : Y.Relates P P') (E : Setting) (sim : Setting → Stream → Simulator) (σ coins h) :
    boxOutput E.corrupt P' (BitVec.setWidth _ coins) (sim E σ) (h.map (pre Y)) =
      (boxOutput E.corrupt P coins (Y.simulator sim E σ) h).map fun o => ⟨Y.write o.opened, o.given⟩ := by
  simp only [boxOutput, List.length_map, List.map_findSome?]
  congr 1; funext n
  rw [Function.comp_apply, ← List.map_take, allJoined_pre, hide_pre]
  generalize h.take n = p
  split
  next all =>
    simp only [Layout.simulator]
    cases (sim E σ).supply (p.map Action.hide) with
    | none => rfl
    | some x =>
      refine congrArg some ((r.run (fun i => if E.corrupt = some i then x else ((joined (p.map (pre Y)) i).getD ([], [])).2) coins).trans ?_)
      refine congrArg (fun y => Output.mk (Y.write (P.run y coins).opened) (P.run y coins).given) (funext fun i => ?_)
      by_cases c : E.corrupt = some i
      · simp only [c, ite_true, Option.getD_some]
      · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (SetUp.allJoined_iff.1 all i c)
        simp only [c, ite_false, joined_pre, he, Option.map_some, Option.getD_some, r.inputs]
  next => rfl

theorem box_runs {c coins S h o} (e : boxOutput c P coins S h = some o) : ∃ x, P.run x coins = o := by
  obtain ⟨n, -, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
  exact ⟨_, e⟩

theorem ideal_eq (r : Y.Relates P P') (E : Setting) (sim : Setting → Stream → Simulator) (σ coins) :
    ideal E.corrupt P coins (Y.simulator sim E σ) = through Y (ideal E.corrupt P' (coins.setWidth _) (sim E σ)) := by
  funext h
  simp only [through, ideal, box_eq r, hide_pre, view]
  cases e : boxOutput E.corrupt P coins (Y.simulator sim E σ) h with
  | none =>
    simp only [Option.map_none, Layout.simulator]
    congr 1; funext i
    cases ((sim E σ).view (h.map Action.hide) none).status i <;> rfl
  | some o =>
    have back : ∀ v, Y.read (Y.write o.opened) = some v → v = o.opened := by obtain ⟨x, rfl⟩ := box_runs e; exact r.read x coins
    simp only [Option.map_some, Layout.simulator, Output.leak]
    generalize (sim E σ).view _ _ = v
    congr 1; funext i
    cases v.status i with
    | output _ =>
      simp only [status, post, Output.to]
      cases k : Y.read (Y.write o.opened) with
      | none => rfl
      | some x => rw [back x k]; rfl
    | _ => rfl

variable (Y) in
def env (Z : Env) : Env := Z.lift (S := Acts) fun a => .query (pre Y a) fun v => .pure (view (post Y) v)

theorem interact_through (Z : Env) (w : World) : interact Z (through Y w) = interact (env Y Z) w := by
  suffices ∀ h : List Action, (Z.simulate (S := Acts) (S' := Sig.empty) (fun a h => .pure (through Y w (h ++ [a]), h ++ [a])) h).bind (.pure ·.1) =
    ((env Y Z).simulate (S := Acts) (fun a h => .pure (w (h ++ [a]), h ++ [a])) (h.map (pre Y))).bind (.pure ·.1) from this []
  induction Z with
  | pure => exact fun _ => rfl
  | unif n k ih => exact fun h => congrArg (Prog.unif n) (funext fun i => ih i h)
  | query a k ih =>
    intro h
    refine (ih _ (h ++ [a])).trans ?_
    simp only [through, List.map_append]; rfl

end Relayout
open Relayout

theorem layoutsRealise : LayoutsRealise := by
  intro Y P P' π sim B ε r h
  refine ⟨fun i d x _ _ _ _ e => congrArg (reading _) (h.reads i d _ _ _ _ _ e), fun E Z => ?_, fun E σ σ' coins l e => ?_⟩
  · have a : realProb (Y.protocol π) B E Z = realProb π B E (Relayout.env Y Z) := by simp only [realProb, Relayout.real_eq, interact_through]
    have b : idealProb P (Y.simulator sim E) B E.corrupt Z = idealProb P' (sim E) B E.corrupt (Relayout.env Y Z) := by
      simp only [idealProb, Relayout.ideal_eq r, interact_through]
      have e := r.coins
      obtain ⟨_, n, _⟩ := P'
      obtain rfl : n = _ := e
      simp only [BitVec.setWidth_eq]
    rw [a, b]; exact h.close E _
  · rw [Relayout.real_eq, Relayout.ideal_eq r]
    exact congrArg (Relayout.view _) (h.idle E σ σ' _ _ ((allJoined_pre Y _ l).trans e))

theorem layoutsQualify_of (h : Three.Secure) : LayoutsQualify := fun D L Y P' v job pk hj => by
  have := layoutsRealise (Y job) _ _ _ _ _ _ (v job pk hj).1 (h (P' job pk) (L.choice job pk) (L.length job) (v job pk hj).2)
  cases job <;> exact this

theorem sameLayout : SameLayout := fun _ =>
  ⟨rfl, fun _ _ => rfl, fun _ _ => by rw [BitVec.setWidth_eq]; rfl, fun _ _ _ e => (Option.some.inj e).symm⟩

end Faest.Rep3.E2E
