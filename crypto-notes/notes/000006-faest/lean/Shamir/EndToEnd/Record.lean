import Shamir.EndToEnd.Defs
import Rep3.EndToEnd.Fixed
/-! What record keeps true, and that it ignores the honest inputs. -/
namespace Faest.Shamir.E2E.Fixed
open Rep3 (Output)
open Prog hiding pure bind
open Scenario
variable (D : Scenario) (M : Simulation D.G) {S S' : Sig} {σ : Type} {n : Nat}

theorem joined_snoc (h : List (Action n)) (a i) : joined (h ++ [a]) i = (joined h i).or (joined [a] i) := List.findSome?_append
theorem joined_join (j : Fin n) (d x i) : joined [.join j d x] i = if j = i then some (d, x) else none := by
  by_cases h : j = i <;> simp [joined, h]

theorem joined_hide (h : List (Action n)) (i) : (joined (h.map Action.hide) i).isSome = (joined h i).isSome := by
  simp only [joined, List.findSome?_map, List.isSome_findSome?]
  congr 1; funext a
  cases a <;> simp only [Function.comp, Action.hide]
  split <;> rfl

theorem allJoined_hide (c) (h : List (Action n)) : allJoined c (h.map Action.hide) = allJoined c h := by
  simp only [allJoined, joined_hide]

theorem allJoined_iff {c} {h : List (Action n)} : allJoined c h = true ↔ ∀ i, c i = false → (joined h i).isSome = true := by
  simp only [allJoined, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true]
  exact forall_congr' fun i => by cases c i <;> simp

theorem allJoined_snoc {c} {h : List (Action n)} (a) (e : allJoined c h = true) : allJoined c (h ++ [a]) = true :=
  allJoined_iff.2 fun i hi => by rw [joined_snoc, Option.isSome_or, allJoined_iff.1 e i hi]; rfl

theorem corrupted_false {i} : D.corrupted i = false ↔ i ∉ D.corrupt := by simp [corrupted]

structure Good (P : D.G.Party → Input → PK D.C.P → Prop) (I : Instance D.G) : Prop where
  all : I.streams.isSome = true → allJoined D.corrupted I.history = true
  each : ∀ i e, i ∉ D.corrupt → joined I.history i = some e → P i e.2 (I.pk i)

variable {D} in
theorem Good.of_stream {P I} (h : Good D P I) (hs : I.streams.isSome = true) {i} (hi : i ∉ D.corrupt) :
    P i (inputOf I.history i) (I.pk i) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allJoined_iff.1 (h.all hs) i ((corrupted_false D).2 hi))
  rw [inputOf, he]; exact h.each i e hi he

theorem good_empty (P) : Good D P {} := ⟨nofun, nofun⟩

theorem record_good {P I} (draw) (h : Good D P I) (m : Move D.G) (hm : ∀ i d x, m.action = .join i d x → P i x m.pk) :
    All (Good D P) (D.record (S := S) draw m I) := by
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
      have key (i e) (hi : i ∉ D.corrupt) (he : joined (I.history ++ [.join j d x]) i = some e) :
          P i e.2 (if i = j then pk else I.pk i) := by
        simp only [joined_snoc, joined_join] at he
        have := h.each i e hi
        have := hm j d x rfl
        cases hj : joined I.history i <;> grind
      refine all_bind.2 (all_of_forall (fun _ => ?_) _)
      split
      next c => exact all_bind.2 (all_of_forall (fun _ => ⟨fun _ => c, key⟩) _)
      next => exact ⟨fun e => allJoined_snoc _ (h.all e), key⟩
  | _ => exact ⟨fun e => allJoined_snoc _ (h.all e), fun i e hi he => h.each i e hi (by rw [← he, joined_snoc]; exact Option.or_none.symm)⟩

def hideI {G} (I : Instance G) : Instance G := { I with history := I.history.map Action.hide }

theorem simulate_drawStrings (g : Handler S S' σ) (t) (ids : List (StreamId n)) :
    (drawStrings ids).simulate g t = (drawStrings ids).bind fun x => .pure (x, t) := by
  have (l : List (StreamId n)) : (mapList (S := S) (fun _ => (bits 128).bind fun a => (bits 128).bind fun b => .pure ((⟨a⟩, ⟨b⟩) : Seed)) l).simulate g t =
      (mapList (fun _ => (bits 128).bind fun a => (bits 128).bind fun b => .pure ((⟨a⟩, ⟨b⟩) : Seed)) l).bind fun x => .pure (x, t) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [mapList, simulate_bind, simulate_bits, simulate_pure, bind_assoc', pure_bind', ih]
  simp only [drawStrings, bind_eq, pure_eq, simulate_bind, this, simulate_pure, bind_assoc', pure_bind']

theorem record_hide (g : Handler S S' σ) (t) (job a pk) (I : Instance D.G) :
    (D.record D.simulatorCoins ⟨job, Action.hide a, pk⟩ (hideI I)).simulate g t =
      (D.record D.simulatorCoins ⟨job, a, pk⟩ I).bind fun J => .pure (hideI J, t) := by
  have e := allJoined_hide D.corrupted (I.history ++ [a])
  rw [List.map_append, List.map_singleton] at e
  cases a with
  | join j d x =>
    rw [Action.hide] at e ⊢
    simp only [record, hideI, bind_eq, pure_eq, joined_hide, e, simulate_ite, ite_bind, simulate_bind, simulate_bits, simulate_pure,
      simulatorCoins, simulate_drawStrings, bind_assoc', pure_bind', List.map_append, List.map_singleton]
    rfl
  | _ => simp only [record, hideI, Action.hide, pure_eq, simulate_pure, pure_bind', List.map_append, List.map_singleton]

theorem setUpView_hide (job) (I : Instance D.G) : D.setUpView job (hideI I) = D.setUpView job I := by
  simp only [setUpView, Setting.real, viewAfter, hideI, List.foldl_map]
  congr 2; funext N a; cases a <;> rfl

def Mute {α} (p : Proc n α) : Prop := ∀ q r, (p.run q).status ≠ .output r

theorem mute_round {α a b} {k : (Fin n → Msg) → Proc n α} (h : ∀ x, Mute (k x)) : Mute (.round a b k) := fun q r => by
  simp only [Proc.run]; split
  · exact h _ _ _
  · nofun

theorem net_mute {α} (c) {code : Fin n → Bits → Input → Proc n α} (hc : ∀ i d x, Mute (code i d x)) (h : List (Action n)) :
    ∀ i p, (h.foldl (fun (N : Net n α) a => N.act c code a) {}).proc i = some p → Mute p := by
  refine List.foldlRecOn (motive := fun N : Net n α => ∀ i p, N.proc i = some p → Mute p) h _ nofun fun N ih a _ => ?_
  cases a with
  | join j d x =>
    intro i p e
    simp only [Net.act] at e
    have := hc j d x
    cases hj : N.proc j <;> grind
  | send c' j m => simp only [Net.act]; split <;> exact ih
  | deliver i j => simp only [Net.act]; cases ((N.trace i).sent j)[(N.arrived i j).length]? <;> exact ih

theorem setUpView_outputs (job) (I : Instance D.G) (i) : outputs (D.setUpView job I) i = none := by
  unfold outputs; split
  next r e =>
    simp only [setUpView, Setting.real, viewAfter, Net.view, Net.trace] at e
    generalize hp : Net.proc _ i = p at e
    cases p with
    | none => cases e
    | some p =>
      refine absurd e (net_mute _ (fun _ _ _ => ?_) _ i p hp _ _)
      exact mute_round fun _ => mute_round fun _ => by rw [ite_self]; exact fun _ _ => nofun
  next => rfl

theorem lead_honest (h : D.Standard) : D.lead ∉ D.corrupt := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := h
  unfold lead
  cases e : (List.finRange D.G.n).find? (· ∉ D.corrupt) with
  | some i => simpa using List.find?_some e
  | none =>
    have all : ∀ i ∈ List.finRange D.G.n, i ∈ D.corrupt := by simpa using List.find?_eq_none.1 e
    have := Rep3.E2E.Fixed.length_le (List.nodup_finRange _) all
    rw [List.length_finRange] at this
    omega

theorem stream_of_supply {job} {I : Instance D.G} {f : Simulator D.G.n → Option Input} {x} (h : (D.simulatorOf M job I).bind f = some x) :
    I.streams.isSome = true := by
  unfold simulatorOf at h; cases e : I.streams <;> simp_all

/-- The middle of simulatedMove. -/
def maybeRun (pk : PK D.C.P) (leak : Output) (n : Nat) : Option Output → Option Input → Job D.G → Prog D.Ideal (Option Output × Nat)
  | none, some _, .keyGen => .pure (some leak, n)
  | none, some x, .presign b nonce => (D.runBatch pk n b nonce x).bind fun v => .pure (some ⟨v, fun _ => []⟩, n + 1)
  | l, _, _ => .pure (l, n)

def simView (job : Job D.G) (I : Instance D.G) (l : Option Output) : View D.G.n Output :=
  (D.simulatorOf M job I).elim (D.setUpView job I) fun sim => released (sim.view I.history l) fun _ => l.map fun l => ⟨l.opened, fun _ => []⟩

theorem simulatedMove_eq (pk leak m s) : D.simulatedMove M pk leak m s =
    (D.record D.simulatorCoins m (s.instances m.job)).bind fun I =>
    (maybeRun D pk leak s.checks (s.leak m.job) ((D.simulatorOf M m.job I).bind (·.supply I.history)) m.job).bind fun r =>
    .pure (shown (simView D M m.job I r.1), ⟨update s.instances m.job I, update s.leak m.job r.1, r.2,
      { s.memory with output := update s.memory.output m.job (outputs (simView D M m.job I r.1)) }⟩) := by
  obtain ⟨job, a, pk'⟩ := m
  simp only [simulatedMove, bind_eq, pure_eq]
  congr 1; funext I
  generalize s.leak job = l
  generalize (D.simulatorOf M job I).bind _ = x
  cases l <;> cases x <;> cases job <;> simp only [maybeRun, bind_assoc', pure_bind', simView]

end Faest.Shamir.E2E.Fixed
