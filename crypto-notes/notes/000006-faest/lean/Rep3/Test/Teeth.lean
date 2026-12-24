import Rep3.EndToEnd.Callers
import Faest.Spec.Tables.All
/-! Tests of the statements: broken protocols fail `Realises` for every simulator, `thm:e2e` has a closed instance for EM-128f,
and it fails for a broken protocol. -/
namespace Faest.Rep3.Teeth
open Prog hiding pure bind

/-! ## Broken protocols -/

/-- Do these actions and a last one, and go on with the view. -/
def steps {α} (k : View Result → Prog Acts α) (last : Action) : List Action → Prog Acts α
  | [] => .query last k
  | a :: l => .query a fun _ => steps k last l

theorem sim_steps {α} (k : View Result → Prog Acts α) (last l) (w : World) (h : List Action) :
    (steps k last l).simulate (S := Acts) (S' := Sig.empty) (fun a h => .pure (w (h ++ [a]), h ++ [a])) h =
      (k (w (h ++ (l ++ [last])))).simulate (S := Acts) (S' := Sig.empty) (fun a h => .pure (w (h ++ [a]), h ++ [a])) (h ++ (l ++ [last])) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => exact (ih (h ++ [a])).trans (by simp)

def script (test : View Result → Bool) : Action → List Action → Env := steps fun v => .pure (test v)

theorem interact_script (test last l) (w : World) : interact (script test last l) w = .pure (test (w (l ++ [last]))) := by
  unfold interact script; rw [sim_steps]; rfl

theorem real_eq {π B} {E : Setting} {test last l} {b : Bool} (h : ∀ σ, test (E.real π σ (l ++ [last])) = b) :
    realProb π B E (script test last l) = if b then 1 else 0 := by
  simp only [realProb, interact_script, h]
  exact (expect_bind ..).trans (expect_const ..)

theorem ideal_le {P sim B c test last l} {p : Rat}
    (h : ∀ S, (bits P.coins).expect (fun coins => if test (ideal c P coins S (l ++ [last])) then 1 else 0) ≤ p) :
    idealProb P sim B c (script test last l) ≤ p := by
  simp only [idealProb, interact_script]
  refine Rat.le_trans (Std.le_of_eq (expect_bind ..)) (expect_le _ fun σ => ?_)
  exact Rat.le_trans (Std.le_of_eq (expect_bind ..)) (h _)

/-- Whatever the simulator does, an honest output is an output of the program. -/
theorem ideal_output {c P coins S h i r} (e : (ideal c P coins S h).status i = .output r) : ∃ x, r = (P.run x coins).to i := by
  simp only [ideal] at e
  split at e
  next o _ ho =>
    obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some ho
    split at hn
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hn
      exact ⟨_, (Status.output.inj e).symm⟩
    · cases hn
  all_goals cases e

def E : Setting := ⟨some 0, fun _ => (0, 0), fun _ _ _ => false⟩

/-- The set-up with party 0 corrupt, when party 1 has the input `x`. -/
def setUp (x : Bool) : List Action := [.join 1 [] [x], .join 2 [] [], .send 1 (.replicate 256 false), .send 2 (.replicate 256 false),
  .deliver 1 2, .deliver 2 1, .send 1 [], .send 2 [], .deliver 1 2, .deliver 2 1]

/-- One bit from each party, and the output is always 0. -/
def constant : Program := ⟨fun _ => 1, 0, fun _ _ => ⟨[false], fun _ => []⟩⟩
def coinToss : Program := ⟨fun _ => 0, 1, fun _ c => ⟨[c.getLsbD 0], fun _ => []⟩⟩

theorem allJoined_hide (c) (h : List Action) : allJoined c (h.map Action.hide) = allJoined c h := by
  have this (i : Party) : (joined (h.map Action.hide) i).isSome = (joined h i).isSome := by
    induction h with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | join j => by_cases e : j = i <;> simp only [joined, List.map, Action.hide, List.findSome?, e, ite_true, ite_false] <;> first | rfl | exact ih
      | _ => exact ih
  simp only [allJoined, this]

theorem ideal_constant {c coins S} {h h' : List Action} (e : h.map Action.hide = h'.map Action.hide) :
    ideal c constant coins S h = ideal c constant coins S h' := by
  have t (n) : (h.take n).map Action.hide = (h'.take n).map Action.hide := by simp only [List.map_take, e]
  have j (n) : allJoined c (h.take n) = allJoined c (h'.take n) := by rw [← allJoined_hide, t, allJoined_hide]
  have l : h.length = h'.length := by simpa using congrArg List.length e
  have : boxOutput c constant coins S h = boxOutput c constant coins S h' := by simp only [boxOutput, t, j, l]; rfl
  simp only [ideal, this, e]

/-- A protocol that ignores its streams. -/
def plain (f : Bits → Proc Result) : Protocol := fun _ _ input _ _ => f input
def viewOf (f : Bits → Proc Result) (x : Bool) : View Result := E.real (plain f) (fun _ => false) (setUp x ++ [.send 1 [true]])

theorem viewOf_eq (f σ x) : E.real (plain f) σ (setUp x ++ [.send 1 [true]]) = viewOf f x :=
  congrFun (show E.real (plain f) σ = E.real (plain f) fun _ => false by unfold Setting.real Protocol.start plain; rfl) _

variable {sim : Setting → Stream → Simulator} {B : Nat} {ε : Rat}

theorem leaks {f} (test : View Result → Bool) (h : ∀ x, test (viewOf f x) = x) (r : Realises (plain f) constant sim B ε) : 1 / 2 ≤ ε := by
  have a := (r.close E (script test (.send 1 [true]) (setUp true))).1
  have b := (r.close E (script test (.send 1 [true]) (setUp false))).2
  rw [real_eq fun _ => (congrArg test (viewOf_eq ..)).trans (h _)] at a b
  have e : idealProb constant (sim E) B E.corrupt (script test (.send 1 [true]) (setUp true)) =
      idealProb constant (sim E) B E.corrupt (script test (.send 1 [true]) (setUp false)) := by
    simp only [idealProb, interact_script, ideal_constant (h := setUp true ++ [.send 1 [true]]) (h' := setUp false ++ [.send 1 [true]]) rfl]
  grind

/-- The input goes to the corrupt party. -/
theorem sendsInput : Realises (plain fun x => .round (some x) none false false fun _ _ => .done ([false], [])) constant sim B ε → 1 / 2 ≤ ε :=
  leaks (fun v => (v.messages 1 0).getLast? == some [true]) (by decide +kernel)

/-- The length of a message between honest parties depends on the input. -/
theorem leaksLength :
    Realises (plain fun x => .round none (some (x.filter id)) false false fun _ _ => .done ([false], [])) constant sim B ε → 1 / 2 ≤ ε :=
  leaks (fun v => (v.messages 1 2).getLast? != some []) (by decide +kernel)

/-- The corrupt party can make an abort depend on the input. -/
theorem selectiveAbort :
    Realises (plain fun x => .round none none true false fun m _ => if m = x then .stop else .done ([false], [])) constant sim B ε → 1 / 2 ≤ ε :=
  leaks (fun v => v.status 1 matches .stopped) (by decide +kernel)

/-- A party outputs what its predecessor says. -/
def gullible (_ : Bits) : Proc Result := .round none none true false fun m _ => .done (m, [])
def outputsOne (v : View Result) : Bool := match v.status 1 with | .output r => r.1 == [true] | _ => false

theorem fooled {P} (r : Realises (plain gullible) P sim B ε) (p : Rat) (ok : BitVec P.coins → Bool)
    (h : ∀ x coins, (P.run x coins).opened = [true] → ok coins) (hp : (bits P.coins).expect (fun c => if ok c then 1 else 0) ≤ p) : 1 ≤ p + ε := by
  have a := (r.close E (script outputsOne (.send 1 [true]) (setUp true))).1
  rw [real_eq (b := true) fun _ => by rw [viewOf_eq]; decide +kernel] at a
  have : idealProb P (sim E) B E.corrupt (script outputsOne (.send 1 [true]) (setUp true)) ≤ p :=
    ideal_le fun S => Rat.le_trans (expect_mono _ fun c => by
      have : outputsOne (ideal E.corrupt P c S (setUp true ++ [.send 1 [true]])) → ok c := by
        unfold outputsOne; split
        next e => obtain ⟨x, rfl⟩ := ideal_output e; exact fun k => h x c (eq_of_beq k)
        next => nofun
      grind) hp
  grind

theorem changesOutput (r : Realises (plain gullible) constant sim B ε) : 1 ≤ ε := by
  have := fooled r 0 (fun _ => false) (fun _ _ => nofun) (by decide +kernel); grind

theorem biasesCoin (r : Realises (plain gullible) coinToss sim B ε) : 1 / 2 ≤ ε := by
  have := fooled r (1 / 2) (·.getLsbD 0) (fun _ _ e => (List.cons.inj e).1) (by decide +kernel); grind

/-! ## The simulator sees no coin and no private output of an honest party -/

theorem half (f : BitVec 1 → Bool) (h : ¬ (f 0 = true ∧ f 1 = true)) : (bits 1).expect (fun c => if f c then 1 else 0) ≤ (1 / 2 : Rat) := by
  have : (bits 1).expect (fun c => if f c then (1 : Rat) else 0) = (0 + (if f 0 then 1 else 0) + (if f 1 then 1 else 0)) / ((1 + 1 : Nat) : Rat) := rfl
  rw [this]
  generalize f 0 = a at *; generalize f 1 = b at *; revert h; cases a <;> cases b <;> decide +kernel

/-- A secret coin goes to party 1 alone. -/
abbrev secretCoin : Program := ⟨fun _ => 0, 1, fun _ c => ⟨[], fun i => if i = 1 then [c.getLsbD 0] else []⟩⟩

/-- Party 1 takes the coin from the hidden stream and tells the corrupt party. -/
def blabs : Protocol := fun i _ _ _ nxt =>
  if i = 1 then .round (some [nxt 0]) none false false fun _ _ => .done ([], [nxt 0]) else .done ([], [])

def toldCoin (v : View Result) : Bool := match v.status 1 with | .output r => (v.messages 1 0).getLast? == some r.2 | _ => false

theorem messages_secretCoin (S h c c') : (ideal (some 0) secretCoin c S h).messages = (ideal (some 0) secretCoin c' S h).messages := by
  have : (boxOutput (some 0) secretCoin c S h).map (·.leak (some 0)) = (boxOutput (some 0) secretCoin c' S h).map (·.leak (some 0)) := by
    simp only [boxOutput, List.map_findSome?]
    congr 1; funext n; simp only [Function.comp]
    split
    · simp only [Option.map_map]; rfl
    · rfl
  simp only [ideal, this]

theorem leaksCoin (r : Realises blabs secretCoin sim B ε) : 1 / 2 ≤ ε := by
  have a := (r.close E (script toldCoin (.send 1 [true]) (setUp true))).1
  rw [real_eq (b := true) fun σ => by
    have : E.real blabs σ = E.real blabs fun _ => σ 0 := by
      unfold Setting.real Protocol.start blabs; funext h; congr; funext i; funext _ _; congr; funext _ _; congr; funext _ _; congr 1
      by_cases e : i = 1
      · subst e; rfl
      · simp only [e, ite_false]
    rw [this]; generalize σ 0 = b; cases b <;> decide +kernel] at a
  have : idealProb secretCoin (sim E) B E.corrupt (script toldCoin (.send 1 [true]) (setUp true)) ≤ 1 / 2 :=
    ideal_le fun S => half (fun c => toldCoin (ideal (some 0) secretCoin c S _)) fun ⟨x, y⟩ => by
      unfold toldCoin at x y
      split at x
      next ex =>
        split at y
        next ey =>
          obtain ⟨_, rfl⟩ := ideal_output ex
          obtain ⟨_, rfl⟩ := ideal_output ey
          rw [messages_secretCoin S _ (0 : BitVec 1) (1 : BitVec 1), eq_of_beq y] at x
          exact absurd x (show ¬ (some [true] == some [false]) = true by decide)
        next => cases y
      next => cases x
  grind

/-- A simulator that reads past its `B = 1` random bits finds nothing about the coin. -/
example : idealProb secretCoin (fun σ => ⟨fun _ => some [], fun _ _ => ⟨fun _ _ => [[σ 1]], fun _ => .output ()⟩⟩) 1 (some 0)
    (script toldCoin (.send 1 [true]) (setUp true)) = 1 / 2 := by
  simp only [idealProb, interact_script]; decide +kernel

/-- Until party 2 has joined, the simulator sends only what party 1 sends in the set-up, whatever the error. -/
theorem idles {π P} (r : Realises π P sim B ε) (σ coins) :
    (ideal (some 0) P coins (sim E σ) [.join 1 [] []]).messages 1 0 = [toBits (0 : Seed)] :=
  congrArg (·.messages 1 0) (r.idle E σ σ coins _ (by decide)).symm

/-! ## The input of the corrupt party is fixed before anybody gets an output -/

/-- Party 2 gets the input bit of party 0. -/
abbrev forward : Program := ⟨fun i => if i = 0 then 1 else 0, 0, fun x _ => ⟨[], fun i => if i = 2 then [(x 0).getLsbD 0] else []⟩⟩

def done1 (v : View Result) : Bool := v.status 1 matches .output _
def got2 (b : Bool) (v : View Result) : Bool := match v.status 2 with | .output r => r.2 == [b] | _ => false

/-- Party 1 has finished after `l` and `last`, and party 2 outputs `b` after `more b` and `fin b`. -/
def late (l : List Action) (last : Action) (more : Bool → List Action) (fin : Bool → Action) (b : Bool) (w : World) : Bool :=
  done1 (w (l ++ [last])) && got2 b (w (l ++ [last] ++ (more b ++ [fin b])))

def lateEnv (l : List Action) (last : Action) (more : Bool → List Action) (fin : Bool → Action) (b : Bool) : Env :=
  steps (fun v => steps (fun v' => .pure (done1 v && got2 b v')) (fin b) (more b)) last l

theorem interact_late (l last more fin b) (w : World) : interact (lateEnv l last more fin b) w = .pure (late l last more fin b w) := by
  unfold interact lateEnv; rw [sim_steps, sim_steps]; rfl

theorem findSome_congr {α β} {f g : α → Option β} {l : List α} (e : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih => have ⟨x, y⟩ := List.forall_mem_cons.1 e; simp only [List.findSome?_cons, x, ih y]

/-- The box runs once. -/
theorem box_mono {c P coins S o} (t : List Action) : ∀ {h}, boxOutput c P coins S h = some o → boxOutput c P coins S (h ++ t) = some o := by
  induction t with
  | nil => simp
  | cons a t ih =>
    intro h e
    rw [show h ++ a :: t = (h ++ [a]) ++ t by simp]
    refine ih ?_
    rw [boxOutput, List.length_append, List.length_singleton, List.range_succ, List.findSome?_append,
      findSome_congr fun n hn => by rw [List.take_append_of_le_length (Nat.le_of_lt_succ (List.mem_range.1 hn))]]
    exact Option.or_eq_some_iff.2 (.inl e)

theorem ideal_late {c P coins S l last more fin} : ¬ (late l last more fin false (ideal c P coins S) = true ∧ late l last more fin true (ideal c P coins S) = true) := by
  intro ⟨x, y⟩
  simp only [late, Bool.and_eq_true] at x y
  obtain ⟨o, e⟩ : ∃ o, boxOutput c P coins S (l ++ [last]) = some o := by
    have d := x.1
    simp only [done1, ideal] at d
    cases e : boxOutput c P coins S (l ++ [last]) with
    | some o => exact ⟨o, rfl⟩
    | none => rw [e] at d; split at d <;> rename_i k <;> first | (split at k <;> simp_all) | cases d
  have k (b) (g : got2 b (ideal c P coins S (l ++ [last] ++ (more b ++ [fin b]))) = true) : o.given 2 = [b] := by
    simp only [got2, ideal, box_mono _ e] at g
    split at g
    next k => split at k <;> simp_all [Output.to]; grind
    next => cases g
  exact absurd ((k _ x.2).symm.trans (k _ y.2)) (by decide)

/-- If the corrupt party can choose what party 2 outputs after party 1 has finished, the error is at least one half. -/
theorem lateChoice {π P} {E : Setting} (l last more fin) (h : ∀ b σ, late l last more fin b (E.real π σ) = true) (r : Realises π P sim B ε) : 1 / 2 ≤ ε := by
  have a (b) : 1 ≤ idealProb P (sim E) B E.corrupt (lateEnv l last more fin b) + ε := by
    have := (r.close E (lateEnv l last more fin b)).1
    simp only [realProb, interact_late, h] at this
    have e : ((bits B).bind fun _ => (Prog.pure true : Prog Sig.empty Bool)).prob = 1 := (expect_bind ..).trans (expect_const ..)
    exact e ▸ this
  have : idealProb P (sim E) B E.corrupt (lateEnv l last more fin false) + idealProb P (sim E) B E.corrupt (lateEnv l last more fin true) ≤ 1 := by
    simp only [idealProb, interact_late, Prog.prob, bind, expect_bind, ← expect_add]
    refine expect_le _ fun σ => expect_le _ fun coins => ?_
    have := ideal_late (c := E.corrupt) (P := P) (coins := coins) (S := sim E σ.getLsbD) (l := l) (last := last) (more := more) (fin := fin)
    simp only [expect]; grind
  have := a false; have := a true; grind

/-- Party 1 finishes at once, and party 2 outputs whatever comes later. -/
def hasty : Protocol := fun i _ _ _ _ => if i = 1 then .done ([], []) else .round none none false true fun _ m => .done ([], m)

theorem lateInput (r : Realises hasty forward sim B ε) : 1 / 2 ≤ ε :=
  lateChoice (E := E) (setUp true) (.send 1 []) (fun _ => []) (fun b => .send 2 [b]) (fun b σ => by
    rw [show E.real hasty σ = E.real hasty fun _ => false by unfold Setting.real Protocol.start hasty; rfl]
    cases b <;> decide +kernel) r

/-! ## With the sketch, Round 2 uses only the pads that the signer put into the box -/
open E2E

open Static.Sketch in
theorem layout_zero (G : Group) (f) (j : Fin (2 * G.C.P.L - 2)) (h : width G.C.P ≤ j) : (layout G f)[j] = 0 := by
  simp only [layout, Fin.getElem_fin, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none]; rfl
  simpa [List.length_flatMap, width, List.map_const', Nat.mul_comm] using h

theorem release_uses_input {C : Ctx} (b : Batch) (ch3) (v w : (trio C).Nodes) (e : treePart b v = treePart b w) :
    (b.code C).release ch3 v = (b.code C).release ch3 w := by
  have same (j : Fin (2 * C.P.L - 2)) (h : j < b.treeWidth C) : v[j] = w[j] := by
    simpa [treePart, List.getElem?_take, h] using congrArg (·[j.val]?) e
  refine List.map_congr_left fun row m => congrArg _ (funext fun j => ?_)
  by_cases h : j < b.treeWidth C
  · rw [same j h]
  · unfold Batch.treeWidth at h; unfold Batch.code at m
    split at h
    next c =>
      rw [ite_eq_left c] at m
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      rw [layout_zero (trio C) _ j (Nat.le_of_not_lt h), GF.zero_mul, GF.zero_mul]
    next => exact absurd j.isLt h

/-! ## A closed instance -/

abbrev em : Ctx := faest .em128f (ParamSet.regenTables .em128f) true

/-- A prefix-free encoding. -/
def framed (l : Bits) : Bits := l.flatMap ([true, ·]) ++ [false]
def partyBits (l : List Party) : Bits := framed (l.flatMap fun i => [i.val.testBit 0, i.val.testBit 1])
def sidBits (s : Group.Sid (trio em)) : Bits := framed s.name ++ partyBits s.first.toList ++ partyBits s.signers
def squeezed (input : Bits) (start n : Nat) : Vector em.K n :=
  let out := (Standards.Fips202.SHAKE128 (input ++ toBits (0x80 : BitVec 8)) (128 * (start + n))).toList
  Vector.ofFn fun c => ⟨slice out (128 * (start + c)) _⟩

/-- SHAKE128 in a domain of its own. (This is not the encoding of the Rust code.) -/
def shakePrf : Static.Prf (trio em) where
  coins κ x :=
    let input := toBits κ ++ false :: toBits x.1 ++ sidBits x.2.1 ++ partyBits [x.2.2]
    ⟨squeezed input 10 _, squeezed input 0 9, (squeezed input 9 1)[0], squeezed input 26 _⟩
  mask κ x := squeezed (toBits κ ++ true :: toBits x.1 ++ sidBits x.2.1.sid ++ x.2.1.Q.toList ++ toBits x.2.1.mu ++ partyBits [x.2.2.1, x.2.2.2]) 0 _

variable (dealt : Bool) (helper corrupt : Option Party)

abbrev base : Scenario :=
  { C := em, H := shakeHash _, prf := shakePrf, seedLabel := sidBits, pairLabel := fun _ => [], counter := BitVec.ofNat 128
    dealt, retries := 127, helper, corrupt, qp := 2 ^ 32, protocol := fun _ _ _ _ _ _ _ => .stop }

/-- The 550-round and the 121-round listing. -/
def tuning : Job → Fin 2 → Tuning
  | .keyGen, _ => ⟨fun _ => .replicate 10 .direct, false, byRound, Three.plainSettings⟩
  | .presign .., 0 => ⟨fun _ => .replicate 130 .direct, false, byRound, Three.plainSettings⟩
  | .presign .., 1 => ⟨fun _ => [.masked (.replicate 31 true ++ .replicate 68 false)], true, byRound, Three.plainSettings⟩

theorem tuning_ok : ∀ job k, (tuning job k).sched.Sound ∧ (∀ before, ((tuning job k).settings.plan before).Valid (unchecked before)) ∧
    (∀ before m, ((tuning job k).settings.manner before).Keeps m) ∧ ∀ ivpre, (((tuning job k).plan ivpre).map Stretch.depth).sum = if job = .keyGen then 10 else forestDepth .em128f
  | .keyGen, _ => ⟨fun _ h => h, fun _ => Three.plainPlanValid _, fun _ => Three.keeps_plain _, fun _ => rfl⟩
  | .presign .., 0 | .presign .., 1 =>
    ⟨fun _ h => h, fun _ => Three.plainPlanValid _, fun _ => Three.keeps_plain _, fun _ => by simp only [tuning, reduceCtorEq, ite_false]; decide +kernel⟩

def pick (ident : Bits) : Fin 2 := if ident.headD false then 1 else 0

def choice (D : Scenario) {s T sk} (e : D.C = faest s T sk) (job : Job) (pk : PK D.C.P) (ident : Bits) : Three.Choice :=
  ⟨ourListing D e (tuning job (pick ident)) job pk, (tuning job (pick ident)).settings⟩

theorem choice_ok (D : Scenario) {s T sk} (e : D.C = faest s T sk) (hs : s = .em128f) (h : IsShake D.H) :
    ∃ length, D.ValidMenu ⟨choice D e, length⟩ :=
  ourListingsQualify D s T sk e (hs ▸ rfl) h 2 (fun job _ => tuning job) pick fun job _ k =>
    have ⟨a, b, c, d⟩ := tuning_ok job k; ⟨a, b, fun _ _ _ _ => c _ _, hs ▸ d⟩

theorem base_ctx : (base dealt helper corrupt).C = faest .em128f (ParamSet.regenTables .em128f) true := rfl
theorem base_shake : IsShake (base dealt helper corrupt).H := by dsimp only [base]; exact isShake_shakeHash _

theorem choice_valid : ∃ length, (base dealt helper corrupt).ValidMenu ⟨choice _ (base_ctx dealt helper corrupt), length⟩ :=
  choice_ok _ (base_ctx dealt helper corrupt) rfl (base_shake dealt helper corrupt)

noncomputable abbrev menu : Menu (base dealt helper corrupt).C :=
  ⟨choice _ (base_ctx dealt helper corrupt), (choice_valid dealt helper corrupt).choose⟩

/-- EM-128f with SHAKE128, `2^32` sessions and `2^64` requests. The only hypothesis is the adversary's query bound. -/
theorem em128f (A : Adversary em) (qs : Nat) (h : A.Bounded (2 ^ 64) qs) (strong : Bool) :
    let D := (base dealt helper corrupt).running (menu dealt helper corrupt)
    D.advantage strong A ≤ D.bound ((base dealt helper corrupt).simulation (menu dealt helper corrupt)) strong A (2 ^ 64) (1 / 2 ^ 11) :=
  unforgeable (base dealt helper corrupt) (menu dealt helper corrupt) ⟨.em128f, _, true, rfl, rfl⟩ (choice_valid dealt helper corrupt).choose_spec
    A _ qs h strong _ (by decide +kernel)

/-- Rule (b): each session has the quorum of its first two signers. -/
def firstTwo (sid : (trio em).Sid) (Q : (trio em).Quorum) : Bool := Q = Vector.ofFn fun i => decide (i ∈ sid.signers.take 2)

/-- The same deployment behind callers with records. Every forgery counts. -/
theorem em128fBehindCallers (early : Bool) (A : Adversary em) (qs : Nat) (h : A.Bounded (2 ^ 64) qs) (strong : Bool) :
    let D := (base dealt helper corrupt).running (menu dealt helper corrupt)
    forges D strong (behind D firstTwo early A) ≤
      D.bound ((base dealt helper corrupt).simulation (menu dealt helper corrupt)) strong (behind D firstTwo early A) (2 ^ 64) (1 / 2 ^ 11) :=
  unforgeableBehindCallers (base dealt helper corrupt) (menu dealt helper corrupt) ⟨.em128f, _, true, rfl, rfl⟩
    (choice_valid dealt helper corrupt).choose_spec firstTwo early
    (fun _ => .inl fun _ _ a b => (of_decide_eq_true a).trans (of_decide_eq_true b).symm) A _ qs h strong _ (by decide +kernel)

theorem admissible_zero : em.admissible 0 = true := by decide +kernel

/-- `Composes` is false without its hypothesis on the protocol. -/
theorem realisedIsNeeded : ¬ ∀ (D : Scenario) M, D.Standard → ∀ (A : Adversary D.C) qr qs, A.Bounded qr qs →
    ∀ strong η, 0 ≤ η → D.advantage strong A ≤ D.bound M strong A qr η := fun h => by
  let D : Scenario := { base true none none with H := fun _ => 0, protocol := fun _ _ => Sanity.leaky }
  have hD : D.Standard := ⟨.em128f, _, true, rfl, rfl⟩
  have hT : D.C.TablesOK := regenTables_ok .em128f true
  obtain ⟨b, k⟩ := Sanity.leakBeatsBound D hD
  have := h D (Sanity.mute _) hD _ 0 0 b false 0 Rat.le_refl
  have found (key : D.C.Key × PK D.C.P) : (withHash D.H (D.C.sign' key.1 key.2 [] 0)).isSome = true := by
    have g (ch2 a mu) : (withHash D.H (D.C.challenge ch2 a mu)).isSome = true := by
      rw [Ctx.challenge, show 2 ^ 32 = (2 ^ 32 - 1) + 1 from rfl]
      generalize 2 ^ 32 - 1 = n
      rw [Ctx.grind', Sanity.withHash_bind, show withHash D.H (D.C.hash .H23 _ D.C.P.lam) = (0 : D.C.Key) from by simp [Ctx.hash, ask, withHash, D],
        ite_eq_left (show D.C.admissible 0 = true from admissible_zero)]
      rfl
    simp only [Ctx.sign', Ctx.finish, bind_eq, Sanity.withHash_bind, pure_eq, withHash, Option.isSome_map, g]
  rw [(k false).1 0 Rat.le_refl, (k false).2 hT rfl rfl (by decide) rfl fun _ _ => rfl,
    (Sanity.leakyProtocolLoses D hD hT rfl rfl (by decide) rfl fun _ _ => rfl).2, Prog.prob, expect_bind] at this
  simp only [found, expect_pure, ite_true, expect_const] at this
  exact absurd this (by decide +kernel)

/-- The constants are rationals, and small. -/
example : (0 : Rat) < 170 / 2 ^ 128 ∧ (170 / 2 ^ 128 : Rat) < 1 / 2 ^ 120 ∧
    ((173 * (2 ^ 32 + 1) + 2 ^ 64 : Nat) : Rat) / 2 ^ 128 < 1 / 2 ^ 63 := by decide +kernel

#print axioms sendsInput
#print axioms leaksLength
#print axioms selectiveAbort
#print axioms changesOutput
#print axioms biasesCoin
#print axioms leaksCoin
#print axioms lateInput
#print axioms release_uses_input
#print axioms em128f
#print axioms em128fBehindCallers
#print axioms realisedIsNeeded

end Faest.Rep3.Teeth
