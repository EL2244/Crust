import Sylvanite.Spec.Lemmas.Witness.PwYardLive
import Sylvanite.Spec.Passwords.YardLive
import Sylvanite.Proof.Math.Passwords.LimitDefs
import Sylvanite.Proof.Impl.Pw.Defs
/-! Runs of the games of YardLive on toy hosts: each clause can fire, and a correct host meets all that is due. -/
namespace Sylvanite.Witness.PwYardLive
open Final Pw Pw.Yard Pw.Web Pw.Limit Impl.Pw
local instance : Raid.Channel := .closed

def mix (s : Bytes) : Block := let x := s.foldl (fun a b => (a * 31 + b.toNat) % 2 ^ 61) 7; fun i => .ofNat 64 (x * (i.1 + 3))
/-- The tags of envelopes are constant. -/
def blunt (s : Bytes) : Block := if str "envelope tag" <:+: s.take 32 then mix [] else mix s

/-- The state counts coins and calls of Finalize; a session holds tag and input. -/
def host (f : Bytes → Block) (fin : ℕ → (session resp : Bytes) → Option Bytes) :
    ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ
  | .block s, n => (f s, n)
  | .rand k, n => (List.replicate k (.ofNat 8 n.1), n.1 + 1, n.2)
  | .hard _ _ y, n => (y, n)
  | .oprf .gen, n => (some ((), [], [.ofNat 8 n.1]), n.1 + 1, n.2)
  | .oprf (.corrupt _), n => ([], n)
  | .oprf (.evaluate ..), n => (some [1], n)
  | .oprf (.validate ..), n => (some (), n)
  | .oprf (.blind _ t x), n => (some ([.ofNat 8 n.1], t ++ x), n.1 + 1, n.2)
  | .oprf (.finalize t r), n => (fin n.2 t r, n.1, n.2 + 1)

def good := host mix fun _ t _ => some t
/-- Refuses answer number `k`. -/
def refusing (k : ℕ) := host mix fun n t _ => if n = k then none else some t
def drifting (f) := host f fun n _ _ => some [.ofNat 8 n]
/-- The output follows the response; `[9]` is refused. -/
def bending := host mix fun _ t r => if r = [9] then none else some (t ++ r)

def shape : Bytes → Option Shape := fun _ => some ⟨true, 1, 1, 1⟩
def rates : Rate × Rate := (⟨9, 1⟩, ⟨9, 1⟩)
def desk : Desk := { rate := ⟨1, 1⟩, now := 0, ledger := [some 0, some 0, some 1, some 0], get := .works, swap := .works, faults := [] }
def cfg (k : ℕ) (older : List ℕ) : Harden.Cfg := ⟨[], k, older, ⟨19456, 2, 1⟩, List.replicate 32 1⟩
def served (j : ℕ) : Op := .answer desk j (.service ⟨[0, 1], 0, false, fun _ => true⟩) false
def enrol : List Op := [.key, .key, .enrol (cfg 0 []) desk [] (some [7]), served 0]
def check (pw : Bytes) (k : ℕ) (older : List ℕ) : Op := .check (cfg k older) desk [] (some pw)

/-- Enrol, check, change, renew, check, and a check under the newer key; then a move to the newer key and a check under
it alone. -/
def story : List Op := enrol ++ [check [7] 0 [], served 1, .change (cfg 0 []) desk [] (some [7]) (some [8]), served 2,
  .renew (cfg 0 []) desk 0, served 3, check [8] 0 [], served 4,
  check [8] 1 [0], served 5, .renew (cfg 1 [0]) desk 1, served 6, check [8] 1 [], served 7]
def given (r : Bytes) : List Op := enrol ++ [.corrupt 0, check [7] 0 [], .answer desk 1 (.given r) false]

def steps {G σ η : Type} {RG : G → Type} (ans : ∀ q : Call Unit Bytes Unit, η → q.Ans × η) (step : ∀ q : G, σ → Hon Unit Bytes Unit (RG q × σ)) :
    List G → σ × η → Option σ
  | [], s => some s.1
  | q :: l, s => (exec ans (step q s.1) s.2).bind fun o => steps ans step l (o.1.2, o.2)

/-- The state of `g` after the calls. -/
def final {G RG} (g : Game G RG Unit) (ans : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ) (l : List G) :
    Option (g.σ Unit Bytes Unit) := (exec ans g.init (1, 0)).bind (steps ans g.step l)
def wins {G RG} (g : Game G RG Unit) (ans : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ) (l : List G) : Option Bool := (final g ans l).map (g.judge ())

/-! The same runs, where each string is written out before it is hashed, so that kernels compare hashes by their inputs. -/
def written {α} : Bytes → (Bytes → α) → α
  | [], k => k []
  | b :: l, k => b.toNat.casesOn (written l fun l => k (.ofNat 8 0 :: l)) fun n => written l fun l => k (.ofNat 8 n.succ :: l)

theorem written_eq {α} (s) (k : Bytes → α) : written s k = k s := by
  induction s generalizing k with
  | nil => rfl
  | cons b l ih =>
    have e : BitVec.ofNat 8 b.toNat = b := by simp
    rw [written]
    generalize b.toNat = n at e
    subst e
    cases n <;> exact ih _

def counted {α} (h : ℕ × ℕ) (k : ℕ × ℕ → α) : α :=
  h.1.casesOn (h.2.casesOn (k (0, 0)) fun b => k (0, b.succ)) fun a => h.2.casesOn (k (a.succ, 0)) fun b => k (a.succ, b.succ)

theorem counted_eq {α} (h) (k : ℕ × ℕ → α) : counted h k = k h := by rcases h with ⟨_ | _, _ | _⟩ <;> rfl

section
variable (ans : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ)

def execS {α : Type} : Hon Unit Bytes Unit α → ℕ × ℕ → Option (α × ℕ × ℕ)
  | .pure a, h => some (a, h)
  | .query (.block s) k, h => written s fun s => execS (k (ans (.block s) h).1) (ans (.block s) h).2
  | .query q k, h => counted (ans q h).2 (execS (k (ans q h).1))
  | .sample .., _ => none

theorem exec_eq {α} (c : Hon Unit Bytes Unit α) (h) : exec ans c h = execS ans c h := by
  induction c generalizing h with
  | query q k ih =>
    cases q
    case block s => exact (ih _ _).trans (written_eq s fun s => execS ans (k (ans (.block s) h).1) (ans (.block s) h).2).symm
    all_goals exact (ih _ _).trans (counted_eq _ _).symm
  | _ => rfl

def stepsS {G σ : Type} {RG : G → Type} (step : ∀ q : G, σ → Hon Unit Bytes Unit (RG q × σ)) :
    List G → σ × ℕ × ℕ → Option σ
  | [], s => some s.1
  | q :: l, s => (execS ans (step q s.1) s.2).bind fun o => stepsS step l (o.1.2, o.2)

theorem final_eq {G RG} (g : Game G RG Unit) (l) :
    final g ans l = (exec ans g.init (1, 0)).bind (stepsS ans g.step l) := by
  refine congrArg _ (funext fun s => ?_)
  induction l generalizing s with
  | nil => rfl
  | cons q l ih => simp only [steps, stepsS, exec_eq, ih]
end

section
variable {K St SK : Type} (firm : Bool) (n : Notes) (s s' : State K St SK)
deriving instance DecidableEq for Except

def opens (d : Desk) (fits : Prop) [Decidable fits] (o : Out) (w : Want) : Notes := match o with
  | some (.ok (.send _), _) => { n with wants := n.wants ++ [w] }
  | some (r, _) => { n with
      failed := n.failed || denied r || r.isOk || decide (calm d ∧ gives d ∧ fits ∧ (r = .error none ∨ r = .error (some .conflict))) }
  | none => n

theorem opens_eq (d fits) [Decidable fits] (o w) : n.opens d fits o w = opens n d fits o w := by
  unfold Notes.opens opens
  rcases o with _ | ⟨_ | _ | _ | _, _⟩ <;> first | rfl | (dsimp only; congr)

def closes (w : Want) (sound : Bool) (due : Prop) [Decidable due] (r : Except Why Seen) (stored : Bool) : Notes :=
  if w.sets then { n with
    made := n.made ++ if stored ∧ sound then
      ((s'.records w.account).bind fun y => (⟨w.account, y, w.pw, ·⟩) <$> w.key.or (shown r)).toList else []
    failed := n.failed || denied r || decide ((∃ k ∈ w.key, ∃ k' ∈ shown r, k' ≠ k) ∨ (r.isOk ∧ ¬ stored) ∨ due ∧ ¬ r.isOk) }
  else { n with
    left := n.left ++ match r with | .ok (.passed k) => [(w.account, w.next, k)] | _ => []
    failed := n.failed || decide (r.isOk ∧ (w.found = none ∨ (r matches .ok (.passed _)) ≠ w.leaves) ∨
      ∃ m ∈ n.made, some m.record = w.found ∧ if (m.account, m.pw) = (w.account, w.pw) then
        (∃ k' ∈ shown r, k' ≠ m.key) ∨ sound ∧ denied r ∨ due ∧ ¬ r.isOk else r.isOk) }

theorem closes_eq (w sound due) [Decidable due] (r stored) :
    n.closes s' w sound due r stored = closes n s' w sound due r stored := by
  unfold Notes.closes closes
  dsimp only
  split
  · congr
  · congr 2; exact decide_eq_decide.2 .rfl

def after : ∀ q : Op, q.Ans → Notes
  | .enrol _ d a pw, o => opens n d (s.records a = none) o { account := a, pw := (s.word pw).getD [], next := [], sets := true }
  | .check c d a pw, o => opens n d (Notes.reads s a) o (Notes.test s c d a pw none)
  | .change c d a pw new, o => opens n d (Notes.reads s a) o (Notes.test s c d a pw (some new))
  | .renew _ d i, o => n.left[i]?.elim n fun x =>
    opens n d True o { account := x.1, pw := x.2.1, next := [], sets := true, key := x.2.2 }
  | .answer d j src clash, (reply, some (r, _, stored)) => n.wants[j]?.elim n fun w =>
    closes n s' w (firm || !(src matches .given _))
      ((∃ y, reply = some (.ok y) ∧ y.length < 2 ^ 23) ∧ gives d ∧ calm d ∧ !clash) r stored
  | _, _ => n

theorem after_eq (q a) : n.after firm s s' q a = after firm n s s' q a := by
  cases q
  case answer => rcases a with ⟨_, _ | ⟨_, _, _⟩⟩ <;> simp only [Notes.after, after, closes_eq]; rfl
  all_goals simp only [Notes.after, after, opens_eq]
end

noncomputable def failingC (firm : Bool) : Game Op Op.Ans Unit :=
  { (yard shape rates [] fun (_ : Unit) _ => False).watch {} (fun q a s s' n => after firm n s s' q a) Notes.failed with
    judge := fun _ s => s.2.failed }

theorem failing_eq (firm) : failing shape rates [] firm = failingC firm := by
  simp only [failing, failingC, after_eq, Game.watch, yard, decide_false, Bool.false_or]

def snub : ∀ q : Op, q.Ans → Bool
  | .answer _ _ (.service _) _, a => refused a.2
  | _, _ => false
def lied : ∀ q : Op, q.Ans → List ℕ
  | .answer _ _ (.given _) _, a => if refused a.2 then [0] else []
  | _, _ => []
def waits : ∀ q : Op, q.Ans → Bool
  | .enrol .., a | .check .., a | .change .., a | .renew .., a | .answer _ _ (.given _) _, (_, a) => waited a
  | .answer _ _ (.service _) _, a => a.1.any (·.isOk) && waited a.2
  | _, _ => false
theorem eye_eq (firm) {K St SK} (q a) (s s' : State K St SK × Notes) (x) : let e := eye shape rates [] firm
    (e.snub q a s s' ↔ snub q a) ∧ e.lied q a s s' = lied q a ∧ (e.starved q a s s' x ↔ waits q a ∧ ¬ x 0) := by
  cases q
  case answer src _ => cases src <;> simp [eye, snub, lied, waits, and_assoc]
  all_goals simp [eye, snub, lied, waits]

theorem heeded_eq (firm) : (eye shape rates [] firm).heeded =
    (failingC firm).watch false (fun q a _ _ x => x || snub q a) id := by
  rw [← failing_eq]
  unfold Eye.heeded
  congr
  funext K St SK q a s s' x
  exact congrArg _ (Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (_)).trans (eye_eq firm q a s s' fun _ => True).1))

theorem live_eq (firm r F) : (eye shape rates [] firm).live (u := 1) (t₀ := 0) (t₁ := 0) r F =
    ((failingC firm).through F).watch (fun _ => ({} : Tally), false) (fun q a _ _ w =>
      (Function.update w.1 q.2.1 ((w.1 q.2.1).after q.2.2.1 (lied q.1 a)),
        w.2 || snub q.1 a || waits q.1 a && !decide ((w.1 q.2.1).Excuses r q.2.2.1 0))) (·.2) := by
  rw [← failing_eq]
  unfold Eye.live Eye.note
  congr
  funext K St SK q a s s' w
  obtain ⟨x, y, z⟩ := eye_eq firm q.1 a s.2 s'.2 ((w.1 q.2.1).Excuses r q.2.2.1)
  dsimp only
  rw [y, Bool.or_assoc]
  congr 2
  simp [x, z]

/-- On a correct host nothing fails, three records with one key are noted and two checks leave a password to set; and
each of the eight answers is due: a host that refuses it loses. -/
theorem story_due : ((final (failing shape rates [] false) good story).map fun s =>
      (s.2.failed, s.2.made.length, s.2.left.length, (s.2.made.map (·.key)).dedup.length)) = some (false, 3, 2, 1) ∧
    ∀ k < 8, wins (failing shape rates [] false) (refusing k) story = some true := by
  have : ∀ {g}, g = failingC false → ∀ v : g.σ Unit Bytes Unit → Notes, HEq v (Prod.snd : State Unit Bytes Unit × Notes → _) →
      ((final g good story).map fun s => ((v s).failed, (v s).made.length, (v s).left.length,
        ((v s).made.map (·.key)).dedup.length)) = some (false, 3, 2, 1) := by
    rintro _ rfl _ ⟨⟩; rw [final_eq]; decide +kernel
  refine ⟨this (failing_eq _) _ .rfl, fun k h => ?_⟩
  rw [failing_eq]; simp only [wins, final_eq]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Outputs that drift: the password is called wrong, or, with constant tags, gives another key. With constant tags
another password opens the record. -/
theorem drift_fails : wins (failing shape rates [] false) (drifting mix) (story.take 6) = some true ∧
    wins (failing shape rates [] false) (drifting blunt) (story.take 6) = some true ∧
    wins (failing shape rates [] false) (host blunt fun _ t _ => some t) (story.take 6) = some false ∧
    wins (failing shape rates [] false) (host blunt fun _ t _ => some t) (enrol ++ [check [9] 0 [], served 1]) = some true := by
  rw [failing_eq]; simp only [wins, final_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- If outputs follow the response, an answer under a stolen key wins exactly when `firm` is set. -/
theorem given_firm (firm) : wins (failing shape rates [] firm) bending (given [2]) = some firm := by
  rw [failing_eq]; cases firm <;> decide +kernel

/-- A check on a planted record: `heeded` sees a refusal that `failing` does not count. -/
theorem snubbed : let l := [.key, .plant [] (some (1 :: 1 :: 1 :: List.replicate 32 0 ++ (cfg 0 []).stretch.bytes ++ List.replicate num(64 + digestBytes) 0)),
      check [7] 0 [], served 0]
    wins (eye shape rates [] false).heeded (refusing 0) l = some true ∧
    wins (failing shape rates [] false) (refusing 0) l = some false ∧ wins (eye shape rates [] false).heeded good l = some false := by
  rw [heeded_eq, failing_eq]; decide +kernel

def timed (l : List Op) : List (Timed Op 1 0 0) := l.map (·, 0, ⟨0, le_rfl, le_rfl⟩)

/-- `keeper`, but for the largest number written: no unit comes back. -/
def stingy (r : Rate) : Front Op Op.Ans (Timed Op 1 0 0) (·.1.Ans) where
  ω := ℕ
  init := 0
  step | (q, _, now), x => (fun a => let a := cast (q.desk_ans _) a; (a, (q.written a).foldl max x)) <$>
    Comp.ask (R := Op.Ans) (q.desk (holding r now x))

/-- With one unit: the story passes behind `keeper`; behind `stingy` the check starves. After a refused answer of the
adversary the wait is excused; after a refused answer of the service the game is lost. -/
theorem live_runs : let live := (eye shape rates [] false).live (u := 1) (t₀ := 0) (t₁ := 0) ⟨1, 1⟩
    let again := given [9] ++ [check [7] 0 []]
    wins (live (keeper ⟨1, 1⟩ 1 0 0)) good (timed story) = some false ∧
    wins (live (stingy ⟨1, 1⟩)) good (timed (story.take 5)) = some true ∧
    wins (live (keeper ⟨1, 1⟩ 1 0 0)) bending (timed again) = some false ∧
    ((final ((failing shape rates [] false).through (keeper ⟨1, 1⟩ 1 0 0)) bending (timed again)).map fun s => s.1 0) = some 1 ∧
    wins (live (keeper ⟨1, 1⟩ 1 0 0)) (refusing 0) (timed enrol) = some true := by
  simp only [live_eq]
  refine ⟨by rw [wins, final_eq]; decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  have : ∀ {g}, g = failingC false →
      ((final (g.through (keeper ⟨1, 1⟩ 1 0 0)) bending (timed (given [9] ++ [check [7] 0 []]))).map fun s => s.1 0) = some 1 := by
    rintro _ rfl; decide +kernel
  exact this (failing_eq _)

/-- The clauses on the machine itself, which no host sets off: a verdict, a key or a false blame at the first step; a
denial, another key or nothing stored when a password is set; a key without a record; a change that leaves nothing. -/
theorem machine_clauses : let s : State Unit Unit Unit := {}; let n : Notes := {}
    let set : Want := ⟨[], [], [], true, false, some [1], none⟩
    (∀ r ∈ [.error (some .denied), .ok (.done []), .error none], (n.opens desk True (some (r, [], false)) set).failed) ∧
    (∀ x ∈ [(.error (some .denied), false), (.ok (.done [2]), true), (.ok (.done [1]), false)],
      (n.closes s set true False x.1 x.2).failed) ∧ ¬ (n.closes s set true True (.ok (.done [1])) true).failed ∧
    ∀ w ∈ [⟨[], [], [], false, false, none, none⟩, (⟨[], [], [], false, true, none, some []⟩ : Want)],
      (n.closes s w true False (.ok (.done [1])) false).failed := by
  simp only [opens_eq, closes_eq]; decide +kernel

end Sylvanite.Witness.PwYardLive
