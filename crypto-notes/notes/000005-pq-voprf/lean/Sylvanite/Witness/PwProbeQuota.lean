import Sylvanite.Witness.PwProbeAnswers
import Sylvanite.Spec.Passwords.WebProbeQuota
/-! The quota of an honest service in the game of Spec/Passwords/WebProbeQuota, on the web server of the specification: an
entry that has not refilled shows the record without a pass, and after the refill the calls are answered. -/
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Recover Probe
variable {M : Model Bytes H}
set_option maxRecDepth 8000

/-- The library's default rates. -/
def defaults : Rate × Rate := (⟨10, 360000⟩, ⟨30, 8640000⟩)

/-- The entry after `n` more tries at time `now`, or the refusal. -/
def tried (now : ℕ) : ℕ → ℕ × ℕ → Except Err (ℕ × ℕ)
  | 0, e => .ok e
  | n + 1, e => spendEntry defaults ⟨now, 1, false⟩ e >>= tried now n

/-- A minute after an enrolment of one unit (V192T) the tenth try is refused, after one of two units (P192T) the ninth, and
without an entry the eleventh. The entries have refilled after 2.4 and 4.8 hours. -/
theorem tries_left : let one := (360000, 8640000); let two := (720000, 17280000)
    charge defaults (0, 0) 1 0 = .ok one ∧ charge defaults (0, 0) 2 0 = .ok two ∧
    ((tried 60000 9 one).isOk ∧ tried 60000 10 one = .error (.limited 300)) ∧
    ((tried 60000 8 two).isOk ∧ tried 60000 9 two = .error (.limited 300)) ∧
    ((tried 60000 10 (0, 0)).isOk ∧ tried 60000 11 (0, 0) = .error (.limited 360)) ∧
    live one (144 * 60000) = false ∧ live two (288 * 60000) = false := by decide

/-- A key is loaded, the name `[0]` is seeded with the entry `x` and tried, and the service answers if the quota allows it.
The result says whether the check was denied and whether the game counts a pass. -/
noncomputable def metered (f : Bytes → Block) (r : Rate × Rate) (wait b : Bool) (d h e : Bytes) (x : ℕ × ℕ) (g : Gate) :=
  let call (q : Probe.Op ((Bytes × Bytes) × ℕ × ℕ)) := Comp.ask (R := fun q : Gated (Bytes × Bytes) => q.2.Ans) (g, q)
  (fun o => (o.1.1.1, o.1.2.1.passed)) <$> (((do
    _ ← call (.step (cfg 0) desk (.load [] [1]))
    call (.seed (cfg 0) [0] ((h, e), x))
    _ ← call (.step (cfg 0) desk (.visit (.check [0] [])))
    refused <$> call (.step (cfg 0) desk (.answer 0 (.ok [])))).sim (quota r wait b).step {}).sim (probe shape b)
      ({}, { decoy := d })).sim (low (M := M) f) ⟨0, 0, 0, []⟩

variable {f : Bytes → Block} {wait b : Bool} {d h e : Bytes} (l : d.length = 32) (lh : h.length = 32)
  (le : e.length = num(64 + digestBytes))
include l lh le

theorem admitted {r x g} {Φ : Bool × Bool → Prop} (go : (wait && live x g.now) = false)
    (run : Ends f plain b d h e (match spendEntry r g (if b then (0, 0) else x) with
      | .error y => .error (some y) | .ok _ => .ok []) Φ) : (metered (M := M) f r wait b d h e x g).All Φ := by
  refine .map (lowered f (Φ := fun o : (Bool × Meter) × Watch × Box ℕ ℕ => Φ (o.1.1, o.2.1.passed)) ?_ _)
  simp only [Comp.sim_bind, Comp.sim_ask, Comp.sim_map, quota, bind_map_left]
  refine Always.bind (Φ := fun o => o.1 = some (.ok (.done [1]), [], false) ∧ o.2 = ({}, ⟨d, [([1], 0)], fun _ => none, [], []⟩))
    (.query _ _ (by rintro _ rfl; exact .pure _ ⟨rfl, rfl⟩)) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  dsimp only
  rw [seeds lh le, pure_bind]
  refine (posted l lh le).bind ?_
  rintro ⟨_, _⟩ ⟨⟨m, y, rfl⟩, rfl⟩
  have := heard l run
  rw [probeOn_same] at this
  simp only [Meter.note, List.nil_append, List.getElem?_cons_zero, Option.elim, Event.tries, Function.update_self, go,
    Bool.false_eq_true, if_false, Nat.zero_max]
  revert this
  cases spendEntry r g (if b then (0, 0) else x) <;> intro this <;>
    simp only [Comp.sim_map, Comp.sim_ask, Functor.map_map] <;> exact this.bind fun _ z => .pure _ z

/-- One unit at once: after the enrolment, only the name with a record is refused. No check passes. -/
theorem charge_shows (b) : let r : Rate := ⟨1, 360000⟩
    (metered (M := M) f (r, r) false b d h e (360000, 360000) ⟨60000, 1, false⟩).All (· = (b, false)) :=
  admitted l lh le rfl (by cases b; exacts [.pure _ rfl, denied nofun])

variable (no : discloseF f (rwF f (fun _ _ _ => []) costs [1] (tagOf h) (inp f) []) [str "harden", [0]] e = .error .denied)
include no

/-- A full table and a wrong password: only the name with a record is answered, and so denied. -/
theorem full_shows (b) :
    (metered (M := M) f defaults false b d h e (360000, 8640000) ⟨60000, 1, true⟩).All (· = (!b, false)) :=
  admitted l lh le rfl (by cases b; exacts [denied fun _ => no, .pure _ rfl])

/-- The layer of the claim answers once the entry has refilled, and refuses both names while its table is full. -/
theorem refilled_answers (b full) :
    (metered (M := M) f defaults true b d h e (360000, 8640000) ⟨8640000, 1, full⟩).All (· = (!full, false)) :=
  have v : ∀ b full : Bool, spendEntry defaults ⟨8640000, 1, full⟩ (if b then (0, 0) else (360000, 8640000)) =
      if full then .error (.limited 60) else .ok (9000000, 17280000) := by decide
  admitted l lh le (by cases full <;> decide)
    (by rw [v]; cases full <;> cases b; exacts [denied fun _ => no, denied nofun, .pure _ rfl, .pure _ rfl])

omit l lh le no
/-- An envelope that does not open. -/
theorem some_wrong : ∃ e : Bytes, e.length = num(64 + digestBytes) ∧
    discloseF f (rwF f (fun _ _ _ => []) costs [1] (tagOf h) (inp f) []) [str "harden", [0]] e = .error .denied := by
  generalize rwF .. = k
  let t := hashF f num(digestBytes) "envelope tag" [k, List.replicate 64 0, str "harden", [0]]
  have l : t.length = num(digestBytes) := length_hashF _ (by decide) ..
  refine ⟨List.replicate 64 0 ++ t.map (~~~·), by simp [l], if_neg fun z => ?_⟩
  have z := z.2
  rw [List.take_left' (by simp), List.drop_left' (by simp)] at z
  change t = _ at z
  rcases t with _ | ⟨a, _⟩
  · cases l
  · exact absurd (List.cons.inj z).1 ((by decide : ∀ a : Byte, a ≠ ~~~a) a)

/-- The table counts by handle: where an empty entry admits one message and refuses the next, the second of two messages is
refused if it has the handle of the first. -/
theorem counts {X} {r g n x} (first : spendEntry r g (0, 0) = .ok n) (next : spendEntry r g n = .error x) (wait b c k e y) {h h' : Bytes}
    (l : h.length = 32) (l' : h'.length = 32) (p q) :
    let F := quota (X := X) r wait b
    let answer j y := Comp.ask (R := Probe.Op.Ans) (.step c k (.answer j y) : Probe.Op X)
    let sent (m : Meter) x := m.note c (.renew e) (some (.ok (.send x), [], false))
    Prod.fst <$> (F.step (g, .step c k (.answer 0 y)) (sent (sent {} (h ++ p)) (h' ++ q)) >>= fun o =>
      F.step (g, .step c k (.answer 1 y)) o.2) = answer 0 y >>= fun _ => answer 1 (if h' = h then .error (some x) else y) := by
  by_cases z : h' = h <;> [rw [if_pos z]; rw [if_neg z]] <;> cases b <;>
    simp [quota, Meter.note, Event.tries, live, List.take_left' l, List.take_left' l', first, next, z]

theorem pw_probe_quota : type_of% tries_left ∧ type_of% @charge_shows ∧ type_of% @full_shows ∧ type_of% @refilled_answers ∧
    type_of% @some_wrong ∧ type_of% @counts :=
  ⟨tries_left, @charge_shows, @full_shows, @refilled_answers, @some_wrong, @counts⟩

end Sylvanite.Pw.Account.Wit
