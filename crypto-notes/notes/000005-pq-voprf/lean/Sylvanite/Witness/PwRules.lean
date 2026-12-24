import Sylvanite.Spec.Passwords.PorterRules
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Impl.Pw.Exec
/-! Weaker machines lose the game `current` of Spec/Passwords/PorterRules, on a toy host with a constant hash function. -/
namespace Sylvanite.Pw.Rules.Wit
open Final Harden Web Account Probe
open Impl.Pw hiding Bytes

def shape : Bytes → Option Shape := fun _ => some ⟨true, 0, 0, 0⟩

/-- The generator counts. -/
def host : ∀ q : Call Unit Unit Unit, ℕ → q.Ans × ℕ
  | .block _, h => (fun _ => 0, h)
  | .rand n, h => (List.replicate n (BitVec.ofNat 8 h), h + 1)
  | .hard .., h => ([], h)
  | .oprf (.validate ..), h => (some (), h)
  | .oprf (.blind ..), h => (some ([], ()), h)
  | .oprf (.finalize ..), h => (some [], h)
  | .oprf .gen, h => (none, h)
  | .oprf (.corrupt _), h => ([], h)
  | .oprf (.evaluate ..), h => (none, h)

variable (m : Machine)

noncomputable def plays : List Op → (Notes × Box Unit Unit) × Bool → Hon Unit Unit Unit ((Notes × Box Unit Unit) × Bool)
  | [], s => pure s
  | q :: l, s => (current shape m).step q s >>= fun o => plays l o.2

/-- Some list of calls wins. -/
def Loses : Prop := ∃ l s h, exec host ((current shape m).init >>= plays m l) 0 = some (s, h) ∧
  (current shape m).judge (SK := Unit) () s

noncomputable def runs : List Op → Notes × Box Unit Unit → Hon Unit Unit Unit (Notes × Box Unit Unit)
  | [], s => pure s
  | q :: l, s => (game shape m).step q s >>= fun o => runs l o.2

theorem watched (l) : ∀ s x h t h', exec host (runs m l s) h = some (t, h') →
    ∃ y, exec host (plays m l (s, x)) h = some ((t, y), h') := by
  induction l with
  | nil => rintro s x h t h' ⟨⟩; exact ⟨x, rfl⟩
  | cons q l ih =>
    intro s x h t h' e
    simp only [runs, plays, current, Game.watch, exec_bind, exec_map] at e ⊢
    obtain ⟨o, a, b⟩ := Option.bind_eq_some_iff.1 e
    erw [a]
    exact ih _ _ _ _ _ b

def desk : Desk := { rate := ⟨1, 1⟩, now := 0, ledger := List.replicate 4 (some 0), get := .works, swap := .works, faults := [] }
def call (x : ℕ × Event) : Op := .step ⟨[], x.1, [0], ⟨19456, 2, 1⟩, []⟩ desk x.2
def one (x : ℕ × Event) (s : Box Unit Unit) (h : ℕ) := exec host (serve shape m ⟨[], x.1, [0], ⟨19456, 2, 1⟩, []⟩ desk x.2 s) h

/-- A test on the last call. -/
def last (bad : Notes → Box Unit Unit → Event → Out → Box Unit Unit → Bool) (x : ℕ × Event) :
    List (ℕ × Event) → Notes → Box Unit Unit → ℕ → Bool
  | [], n, s, h => (one m x s h).any fun o => bad n s x.2 o.1.1 o.1.2
  | y :: l, n, s, h => (one m y s h).any fun o => last bad x l (n.add s y.2) o.1.2 o.2

theorem keeps_congr {n n' : Notes} (a : n.jobs = n'.jobs) (b : n.renewals = n'.renewals) {s : Box Unit Unit} {e o s'} :
    Keeps n s e o s' ↔ Keeps n' s e o s' := by simp only [Keeps, a, b]

theorem wins {bad} (hb : ∀ n s e o s', bad n s e o s' → ¬ Keeps n s e o s') (x l) : ∀ n n' s h, n'.jobs = n.jobs →
    n'.renewals = n.renewals → last m bad x l n s h →
    ∃ t h', exec host (runs m ((l ++ [x]).map call) (n', s)) h = some (t, h') ∧ t.1.broken := by
  induction l with
  | nil =>
    intro n n' s h a b z
    obtain ⟨o, e, z⟩ := (Option.any_eq_true ..).1 z
    unfold one at e
    refine ⟨_, _, by simp only [List.nil_append, List.map, runs, call, game, exec_bind, exec_map]; erw [e]; rfl, ?_⟩
    simp [mt (keeps_congr a b).1 (hb _ _ _ _ _ z)]
  | cons y l ih =>
    intro n n' s h a b z
    obtain ⟨o, e, z⟩ := (Option.any_eq_true ..).1 z
    unfold one at e
    simp only [List.cons_append, List.map, runs, call, game, exec_bind, exec_map]
    erw [e]
    refine ih _ _ _ _ ?_ ?_ z <;> rcases y with ⟨_, _ | _ | _ | _ | _⟩ <;> simp [Notes.add, a, b]

theorem loses {bad} (hb : ∀ n s e o s', bad n s e o s' → ¬ Keeps n s e o s') (x l)
    (h : last m bad x l {} { decoy := List.replicate 32 0 } 1) : Loses m :=
  let ⟨t, h', e, z⟩ := wins m hb x l {} {} _ _ rfl rfl h
  let ⟨y, e⟩ := watched m _ _ false _ _ _ e
  ⟨(l ++ [x]).map call, (t, y), h', (exec_bind ..).trans e, Bool.or_eq_true_iff.2 (.inl z)⟩

/-- Two keys, and an account under the first. -/
def opening : List (ℕ × Event) := [(0, .load [] [1]), (0, .load [] [2]), (0, .visit (.enrol [7] [])), (0, .answer 0 (.ok []))]

/-- No second look at the store. -/
def unread : Machine := { shipped with
  resume := fun r j => match j with
    | .check p _ _ s => do pure (.done (← guarded (verified p s (← heard r))).secret)
    | j => Account.resume r j }
/-- A new handle at each move. -/
def renamed : Machine := { shipped with renew := fun sh w n => Account.renew sh w { n with handle := none } }
/-- A change is called done when its check has passed. -/
def hasty : Machine := { shipped with
  resume := fun r j => (fun | .passed n => .done n.secret | x => x) <$> Account.resume r j }
/-- The store is written without a comparison. -/
def blunt : Machine := { shipped with
  resume := fun r j => match j with
    | .set p k _ => do Account.resume r (.set p k (← lookup p.account))
    | j => Account.resume r j }

/-- An enrolment replaces whatever is stored. -/
def seizing : Machine := { shipped with
  begin := fun sh w v => match v with
    | .enrol a pw => do Account.set sh w a pw none (← lookup a)
    | v => Account.begin sh w v }
/-- A change skips its check. -/
def trusting : Machine := { shipped with
  begin := fun sh w v => match v with
    | .change a _ new => do Account.set sh w a new none (← lookup a)
    | v => Account.begin sh w v }

private theorem unfit (m : Machine) (x l) (h : last m (fun _ s e o s' => match e, s'.jobs.drop s.jobs.length with
      | .visit _, [some (.set _ _ (some _))] => o.any (·.1.isOk)
      | _, _ => false) x l {} { decoy := List.replicate 32 0 } 1) : Loses m := loses _
  (fun n s e o s' h k => by
    split at h
    · rename_i v _ _ _ a
      obtain ⟨j, e, -, -, f⟩ := k.2 h
      rw [e, List.drop_left] at a
      cases a
      cases v <;> simp [Fits, aim] at f
    · cases h) x l h

theorem seizing_loses : Loses seizing := unfit _ (0, .visit (.enrol [7] [1])) opening (by decide +kernel)
theorem trusting_loses : Loses trusting := unfit _ (0, .visit (.change [7] [2] [1])) opening (by decide +kernel)

theorem unread_loses : Loses unread := loses _
  (bad := fun _ s e o _ => match e with
    | .answer j _ => match s.jobs[j]?.join with
      | some (.check p record ..) => o.any (·.1.isOk) && s.records p.account != record
      | _ => false
    | _ => false)
  (fun n s e o s' h k => by
    split at h
    · split at h
      · simp_all [Keeps]
      · cases h
    · cases h)
  (0, .answer 1 (.ok [])) (opening ++ [(0, .visit (.check [7] [])), (0, .lose [7])]) (by decide +kernel)

theorem hasty_loses : Loses hasty := loses _
  (bad := fun n s e o _ => match e with
    | .answer j _ => match s.jobs[j]?.join, n.jobs j, o with
      | some (.check ..), .change _, some (.ok (.done _), _) => true
      | _, _, _ => false
    | _ => false)
  (fun n s e o s' h k => by
    split at h
    · split at h
      · simp_all [Keeps, Except.isOk, Except.toBool]
      · cases h
    · cases h)
  (0, .answer 1 (.ok [])) (opening ++ [(0, .visit (.change [7] [] [1]))]) (by decide +kernel)

theorem renamed_loses : Loses renamed := loses _
  (bad := fun n s e o _ => match e with
    | .renew i => match s.renewals[i]?.join, n.renewals i, o with
      | some x, .check, some (.ok (.send msg), _) => ((Record.read.all x.old).toOption.map (·.handle)) != some (msg.take 32)
      | _, _, _ => false
    | _ => false)
  (fun n s e o s' h k => by
    split at h
    · split at h
      · rename_i x _ _ a b
        obtain ⟨y, e, _, _, ⟨⟩, -, -, z⟩ := k.2 rfl
        cases a.symm.trans e
        obtain ⟨r, c, d⟩ := z b
        simp [c, d, Except.toOption] at h
      · cases h
    · cases h)
  (1, .renew 0) (opening ++ [(1, .visit (.check [7] [])), (1, .answer 1 (.ok []))]) (by decide +kernel)

/-- A move overwrites a change that was stored after its check. -/
theorem blunt_loses : Loses blunt := loses _
  (bad := fun _ s e o _ => match e with
    | .answer j _ => match s.jobs[j]?.join with
      | some (.set p _ old) => o.any (·.1.isOk) && s.records p.account != old
      | _ => false
    | _ => false)
  (fun n s e o s' h k => by
    split at h
    · split at h
      · simp_all [Keeps]
      · cases h
    · cases h)
  (1, .answer 4 (.ok [])) (opening ++ [(1, .visit (.check [7] [])), (1, .answer 1 (.ok [])), (1, .visit (.change [7] [] [1])),
    (1, .answer 2 (.ok [])), (1, .renew 1), (1, .answer 3 (.ok [])), (1, .renew 0)]) (by decide +kernel)

/-- New passwords go under the oldest key that is still live. -/
def lagging : Machine := { shipped with
  begin := fun sh w => Account.begin sh { w with key := w.older.getLastD w.key } }

/-- New passwords get other costs than those of the settings. -/
def fixed : Machine := { shipped with begin := fun sh w => Account.begin sh { w with stretch := ⟨20000, 2, 1⟩ } }

private theorem late (m : Machine) (h : (exec host ((current shape m).init >>= plays m
    ([(0, .load [] [1]), (0, .load [] [2]), (1, .visit (.enrol [7] []))].map call)) 0).map (·.1.2) = some true) : Loses m :=
  let ⟨o, e, z⟩ := Option.map_eq_some_iff.1 h
  ⟨_, o.1, o.2, e, Bool.or_eq_true_iff.2 (.inr z)⟩

/-- Both lose at the first enrolment after a second key is loaded. -/
theorem lagging_loses : Loses lagging := late _ (by decide +kernel)
theorem fixed_loses : Loses fixed := late _ (by decide +kernel)

end Sylvanite.Pw.Rules.Wit
