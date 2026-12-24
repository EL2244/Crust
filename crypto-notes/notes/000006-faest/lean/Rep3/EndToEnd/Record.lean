import Rep3.EndToEnd.Defs
/-! What `record` keeps true, and that it ignores the honest inputs. -/
namespace Faest.Rep3.E2E.Fixed
open Prog hiding pure bind
open Scenario
variable (D : Scenario) (M : Simulation D.C) {S S' : Sig} {σ : Type}

theorem joined_snoc (h a i) : joined (h ++ [a]) i = (joined h i).or (joined [a] i) := List.findSome?_append
theorem joined_join (j d x i) : joined [.join j d x] i = if j = i then some (d, x) else none := by
  by_cases h : j = i <;> simp [joined, h]

theorem joined_hide (h : List Action) (i) : (joined (h.map Action.hide) i).isSome = (joined h i).isSome := by
  simp only [joined, List.findSome?_map, List.isSome_findSome?]
  congr 1; funext a
  cases a <;> simp only [Function.comp, Action.hide]
  split <;> rfl

theorem allJoined_hide (c) (h : List Action) : allJoined c (h.map Action.hide) = allJoined c h := by
  simp only [allJoined, joined_hide]

theorem allJoined_iff {c h} : allJoined c h = true ↔ ∀ i, c ≠ some i → (joined h i).isSome = true := decide_eq_true_iff

theorem allJoined_snoc {c h} (a) (e : allJoined c h = true) : allJoined c (h ++ [a]) = true :=
  allJoined_iff.2 fun i hi => by rw [joined_snoc, Option.isSome_or, allJoined_iff.1 e i hi]; rfl

structure Good (P : Party → Bits → PK D.C.P → Prop) (I : Instance D.C) : Prop where
  all : I.stream.isSome = true → allJoined D.corrupt I.history = true
  each : ∀ i e, D.corrupt ≠ some i → joined I.history i = some e → P i e.2 (I.pk i)

variable {D} in
theorem Good.of_stream {P I} (h : Good D P I) (hs : I.stream.isSome = true) {i} (hi : D.corrupt ≠ some i) :
    P i ((joined I.history i).getD ([], [])).2 (I.pk i) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allJoined_iff.1 (h.all hs) i hi)
  rw [he]; exact h.each i e hi he

theorem good_empty (P) : Good D P {} := ⟨nofun, nofun⟩

theorem record_good {P I} (h : Good D P I) (m : Move D.C) (hm : ∀ i d x, m.action = .join i d x → P i x m.pk) :
    All (Good D P) (D.record M (S := S) bits m I) := by
  obtain ⟨job, a, pk⟩ := m
  cases a with
  | join j d x =>
    simp only [record, bind_eq, pure_eq]
    split
    next c =>
      refine ⟨fun e => allJoined_snoc _ (h.all e), fun i e hi he => h.each i e hi ?_⟩
      simp only [joined_snoc, joined_join] at he
      cases hj : joined I.history i <;> grind
    next c =>
      have key (i e) (hi : D.corrupt ≠ some i) (he : joined (I.history ++ [.join j d x]) i = some e) :
          P i e.2 (if i = j then pk else I.pk i) := by
        simp only [joined_snoc, joined_join] at he
        have := h.each i e hi
        have := hm j d x rfl
        cases hj : joined I.history i <;> grind
      refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => ?_) _)) _)
      split
      next c => exact all_bind.2 (all_of_forall (fun _ => ⟨fun _ => c, key⟩) _)
      next => exact ⟨fun e => allJoined_snoc _ (h.all e), key⟩
  | _ => exact ⟨fun e => allJoined_snoc _ (h.all e), fun i e hi he => h.each i e hi (by rw [← he, joined_snoc]; exact Option.or_none.symm)⟩

def hideI {C} (I : Instance C) : Instance C := { I with history := I.history.map Action.hide }

theorem record_hide (g : Handler S S' σ) (t) (job a pk) (I : Instance D.C) :
    (D.record M bits ⟨job, Action.hide a, pk⟩ (hideI I)).simulate g t = (D.record M bits ⟨job, a, pk⟩ I).bind fun J => .pure (hideI J, t) := by
  have e := allJoined_hide D.corrupt (I.history ++ [a])
  rw [List.map_append, List.map_singleton] at e
  cases a with
  | join j d x =>
    rw [Action.hide] at e ⊢
    simp only [record, hideI, bind_eq, pure_eq, joined_hide, e, simulate_ite, ite_bind, simulate_bind, simulate_bits, simulate_pure,
      bind_assoc', pure_bind', List.map_append, List.map_singleton]
    rfl
  | _ => simp only [record, hideI, Action.hide, pure_eq, simulate_pure, pure_bind', List.map_append, List.map_singleton]

theorem setUpView_hide (I : Instance D.C) : D.setUpView (hideI I) = D.setUpView I := by
  simp only [setUpView, Setting.real, netAfter, hideI, List.foldl_map]
  congr 2; funext N a; cases a <;> rfl

def Mute {α} (p : Proc α) : Prop := ∀ a b r, (p.run a b).status ≠ .output r

theorem mute_round {α a b c d} {k : Bits → Bits → Proc α} (h : ∀ x y, Mute (k x y)) : Mute (.round a b c d k) := fun p n r => by
  simp only [Proc.run]; split
  · exact h _ _ _ _ _
  · nofun

theorem mute_ite {α} {c : Prop} [Decidable c] {p : Proc α} (h : Mute p) : Mute (if c then .stop else p) := by
  split
  · exact fun _ _ _ => nofun
  · exact h

theorem net_mute {α} (c) {code : Party → Bits → Bits → Proc α} (hc : ∀ i d x, Mute (code i d x)) (h) :
    ∀ i p, (netAfter c code h).proc i = some p → Mute p := by
  refine List.foldlRecOn (motive := fun N : Net α => ∀ i p, N.proc i = some p → Mute p) h _ nofun fun N ih a _ => ?_
  cases a with
  | join j d x =>
    intro i p e
    simp only [Net.join] at e
    have := hc j d x
    cases hj : N.proc j <;> grind
  | send j m => cases c <;> exact ih
  | deliver i j => simp only [Net.deliver]; cases (N.sent i j)[(N.arrived i j).length]? <;> exact ih

theorem setUpView_outputs (I : Instance D.C) (i) : outputs (D.setUpView I) i = none := by
  unfold outputs; split
  next r e =>
    simp only [setUpView, Setting.real, Net.view, Net.trace] at e
    generalize hp : Net.proc _ i = p at e
    cases p with
    | none => cases e
    | some p =>
      refine absurd e (net_mute _ (fun _ _ _ => ?_) _ i p hp _ _ _)
      exact mute_round fun _ _ => mute_ite (mute_round fun _ _ => mute_ite fun _ _ _ => nofun)
  next => rfl

theorem hidden_honest (I : Instance D.C) : D.corrupt ≠ some (D.setting I).hidden := by
  show D.corrupt ≠ some (D.corrupt.getD 0 + 2)
  cases D.corrupt with
  | none => nofun
  | some c => revert c; decide

theorem stream_of_supply {job} {I : Instance D.C} {f : Simulator → Option Bits} {x} (h : (D.simulatorOf M job I).bind f = some x) :
    I.stream.isSome = true := by
  unfold simulatorOf at h; cases e : I.stream <;> simp_all

/-- The middle of `simulatedMove`. -/
def maybeRun (pk : PK D.C.P) (leak : Result) (n : Nat) : Option Result → Option Bits → Job → Prog D.Ideal (Option Result × Nat)
  | none, some _, .keyGen => .pure (some leak, n)
  | none, some x, .presign b nonce => (D.runBatch pk n b nonce x).bind fun v => .pure (some (v, []), n + 1)
  | l, _, _ => .pure (l, n)

def simView (job : Job) (I : Instance D.C) (l : Option Result) : View Result :=
  (D.simulatorOf M job I).elim (D.setUpView I) fun sim => released (sim.view I.history l) fun _ => l.map fun l => (l.1, [])

theorem simulatedMove_eq (pk leak m s) : D.simulatedMove M pk leak m s =
    (D.record M bits m (s.instances m.job)).bind fun I =>
    (maybeRun D pk leak s.checks (s.leak m.job) ((D.simulatorOf M m.job I).bind (·.supply I.history)) m.job).bind fun r =>
    .pure (shown (simView D M m.job I r.1), ⟨update s.instances m.job I, update s.leak m.job r.1, r.2,
      { s.memory with output := update s.memory.output m.job (outputs (simView D M m.job I r.1)) }⟩) := by
  obtain ⟨job, a, pk'⟩ := m
  simp only [simulatedMove, bind_eq, pure_eq]
  congr 1; funext I
  generalize s.leak job = l
  generalize (D.simulatorOf M job I).bind _ = x
  cases l <;> cases x <;> cases job <;> simp only [maybeRun, bind_assoc', pure_bind', simView]

end Faest.Rep3.E2E.Fixed
