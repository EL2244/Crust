import Sylvanite.Witness.PwYardLive
import Sylvanite.Witness.Passwords.Recover
import Sylvanite.Spec.Passwords.YardOffline
import Sylvanite.Spec.Passwords.YardQuota
import Sylvanite.Spec.Passwords.ArgonFixed
/-! Guesses in the games of naming on toy hosts: a try at the web server, a request under a stolen tag and a call of Argon2id each
count one and name one of two passwords; logins of the user and of others count nothing; the claim lapses where the head of
Challenge/Hardening says. -/
open ENNReal
namespace Sylvanite.Witness.PwYardGuess
open Final Pw Pw.Yard Pw.Harden Impl.Pw
open PwYardLive (shape rates desk cfg served bending)
local instance : Raid.Channel := .closed

abbrev World := State Unit Bytes Unit
abbrev Plan := Hon Unit Bytes Unit
noncomputable abbrev step := State.step (K := Unit) (St := Bytes) (SK := Unit) shape rates []

noncomputable def calls : List Op → World → Plan World
  | [], s => pure s
  | q :: l, s => do calls l (← step q s).2

/-- The hidden password is enrolled, its user logs in, and another user enrols and logs in. -/
def before : List Op := [.key, .key, .enrol (cfg 0 []) desk [] none, served 0, .check (cfg 0 []) desk [] none, served 1,
  .enrol (cfg 0 []) desk [1] (some [9]), served 2, .check (cfg 0 []) desk [1] (some [9]), served 3]

/-- Tries `[7]` at the web server. -/
noncomputable def knock (s : World) : Plan (Bytes × World) := do
  let (_, s) ← step (.check (cfg 0 []) desk [] (some [7])) (← calls before s)
  let (a, s) ← step (served 4) s
  pure (if a.2.any (·.1.isOk) then [7] else [8], s)

/-- Steals the record and tests `[7]` on it, with the service's answer if `asks`, else with the answer `[1]`. -/
noncomputable def rob (asks : Bool) (s : World) : Plan (Bytes × World) := do
  let (r, s) ← step (.steal []) (← calls before s)
  let .ok (m, p, _) ← ((cfg 0 []).web s.book.keys >>= (verify shape · [] [7] r)).run | pure ([], s)
  let (.ok y, s) ← if asks then step (.send [] m ⟨[0], 0, false, fun _ => true⟩) s else pure (.ok [1], s) | pure ([], s)
  pure (if (← (verified p false y).run).isOk then [7] else [8], s)

/-- Steals record and key and tests `[7]`, with Argon2id from the game if `asks`, else taking its input for its value. -/
noncomputable def search (asks : Bool) (s : World) : Plan (Bytes × World) := do
  let G := (guessingOff shape rates [] true 0 1).exposed
  let (r, s) ← G.step (.inl (.steal [])) (← calls before s)
  let (_, s) ← G.step (.inl (.corrupt 0)) s
  let .ok (_, p, _) ← ((cfg 0 []).web s.book.keys >>= (verify shape · [] [7] r)).run | pure ([], s)
  let c := p.record
  let .ok (y, salt) ← (do pure (← agree p.states [1], ← hash 32 "salt" [c.kref, p.tag])).run | pure ([], s)
  let (hard, s) ← if asks then G.step (.inr (c.stretch, salt, y)) s else pure (y, s)
  let o ← (do disclose (← hash num(digestBytes) "rw" [c.kref, p.tag, c.stretch.bytes, salt, p.x, y, hard]) [str "harden", []] c.envelope).run
  pure (if o.isOk then [7] else [8], s)

/-- The host on which the service answers `[a]` and Argon2id puts `x` before its input. `keyed 1 []` gives what the plans expect
without a call. -/
def keyed (a : Byte) (x : Bytes) : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ
  | .oprf (.evaluate ..), n => (some [a], n)
  | .hard _ _ y, n => (x ++ y, n)
  | q, n => bending q n

noncomputable def law : PMF Bytes := PMF.uniformOfFinset {[7], [8]} (by simp)
noncomputable def drawn (w : Bytes) : World := { book.pw := some (law, w) }
theorem law_half : Dict (0 + 1) (1 / 2) law := by simpa [law] using Recover.dict_uniform (s := {[7], [8]}) (by simp) 1

/-! No call changes the password or its law. -/
section
variable {d : PMF Bytes × Bytes}
abbrev Stays {α} (d) (c : Plan (α × World)) := c.All fun o => o.2.book.pw = some d

theorem run_stays {s : World} (h : s.book.pw = some d) (k p m n) : Stays d (s.run k p m n) :=
  .map (.of_forall _ (by rintro ⟨_ | _ | _ | _, _⟩ <;> exact h))
theorem start_stays {s : World} (h : s.book.pw = some d) (c k p m n) : Stays d (s.start [] c k p m n) :=
  (Comp.All.triv _).bind (by rintro (_ | _) -; exacts [.pure _ h, run_stays h ..])
theorem reply_stays {s : World} (h : s.book.pw = some d) (k j job x r g c) : Stays d (s.reply [] k j job x r g c) :=
  (run_stays (by exact h) ..).bind fun _ z => .pure _ z
theorem send_stays {r} {s : World} (h : s.book.pw = some d) (t m n) : Stays d (s.raid shape r (.send t m n)) :=
  .map ((Comp.All.triv _).bind fun ⟨r, _⟩ _ => .pure _ (by rcases r with _ | ⟨_, _, _⟩ <;> exact h))

theorem step_stays {r} (q) {s : World} (h : s.book.pw = some d) : Stays d (State.step shape r [] q s) := by
  cases q <;> simp only [State.step]
  case key =>
    refine .map ((Comp.All.triv _).bind ?_)
    rintro (_ | ⟨_, _, _⟩) -
    exacts [.pure _ h, (Comp.All.triv _).bind fun _ _ => .pure _ h]
  case load => exact .map (.map (.of_forall _ fun _ => h))
  case corrupt i =>
    simp only [State.raid, Raid.Site.step]
    cases s.book.secrets[i]?
    exacts [.pure _ h, .map (.map (.of_forall _ fun _ => h))]
  case draw =>
    simp only [State.raid, Raid.Site.step, h, Option.isSome_some, if_true]
    split <;> exact .pure _ h
  case send => exact send_stays h ..
  case enrol | check => cases s.word _; exacts [.pure _ h, start_stays h ..]
  case change => cases Option.bind ..; exacts [.pure _ h, start_stays h ..]
  case renew => cases Option.join _; exacts [.pure _ h, start_stays (by exact h) ..]
  case answer src _ =>
    cases Option.join _
    · exact .pure _ h
    cases src
    · exact (send_stays h ..).bind fun _ z => .map (reply_stays z ..)
    · dsimp only [Option.elim]; split; exacts [.map (reply_stays h ..), .pure _ h]
    · exact .map (reply_stays h ..)
  case steal => refine .pure _ ?_; dsimp only; split <;> exact h
  case plant => exact .pure _ h
  case restore i => refine .pure _ ?_; dsimp only; cases s.past[i]? <;> exact h

theorem calls_stay (l) : ∀ {s : World}, s.book.pw = some d → (calls l s).All (·.book.pw = some d) := by
  induction l with
  | nil => exact fun h => .pure _ h
  | cons q l ih => exact fun h => (step_stays q h).bind fun _ => ih

theorem knock_stays (w) : Stays (law, w) (knock (drawn w)) :=
  (calls_stay _ rfl).bind fun _ h => (step_stays _ h).bind fun _ h => (step_stays _ h).bind fun _ h => .pure _ h
theorem rob_stays (asks w) : Stays (law, w) (rob asks (drawn w)) := by
  refine (calls_stay _ rfl).bind fun _ h => (step_stays _ h).bind fun _ h => (Comp.All.triv _).bind ?_
  rintro (_ | ⟨_, _, _⟩) -
  · exact .pure _ h
  cases asks
  · refine Comp.All.bind (.pure _ rfl) ?_
    rintro _ rfl
    exact (Comp.All.triv _).bind fun _ _ => .pure _ h
  refine (step_stays _ h).bind ?_
  rintro ⟨_ | _, _⟩ z
  exacts [.pure _ h, (Comp.All.triv _).bind fun _ _ => .pure _ z]
theorem search_stays (asks w) : Stays (law, w) (search asks (drawn w)) := by
  have k q {s : World} (h : s.book.pw = some (law, w)) : Stays (law, w) ((guessingOff shape rates [] true 0 1).exposed.step (.inl q) s) :=
    step_stays q (s := { s with book := _ }) h
  refine (calls_stay _ rfl).bind fun _ h => (k (.steal []) h).bind fun _ h => (k (.corrupt 0) h).bind fun _ h => (Comp.All.triv _).bind ?_
  rintro (_ | ⟨_, _, _⟩) -
  · exact .pure _ h
  refine (Comp.All.triv _).bind ?_
  rintro (_ | ⟨_, _⟩) -
  · exact .pure _ h
  cases asks <;> refine Comp.All.bind (Φ := (·.2.book.pw = some (law, w))) ?_ fun _ z => (Comp.All.triv _).bind fun _ _ => .pure _ z
  exacts [.pure _ h, .map (.of_forall _ fun _ => h)]

theorem ends {α} {P : α → Prop} {c : Plan α} (a : c.All P) {ans : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ} :
    ∀ {h o}, exec ans c h = some o → P o.1 := by
  induction a with
  | pure _ x => rintro _ _ ⟨⟩; exact x
  | query _ _ _ ih => exact ih _
  | sample => nofun
end

/-- With the password `w`, `A` wins the game of naming, online or with offline search, exactly if `n` guesses are allowed, at every
bound `p` that the law meets. -/
def Names (ans : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ) (off : Bool) (A : World → Plan (Bytes × World)) (n : ℕ) (w : Bytes) : Prop :=
  ∃ o, exec ans (A (drawn w)) (1, 0) = some o ∧ ∀ g p, Dict (g + 1) p law →
    (bif off then (guessingOff shape rates [] true g p).exposed.judge o.1.1 o.1.2 else (guessing shape rates [] g p).judge o.1.1 o.1.2) =
      decide (n ≤ g)

theorem names {ans off A} {n : ℕ} {w} (k : Stays (law, w) (A (drawn w))) (h : ((exec ans (A (drawn w)) (1, 0)).map fun o =>
    decide (o.1.1 = w ∧ o.1.2.book.guesses off = (n : ℕ∞) ∧ o.1.2.first.isNone)) = some true) : Names ans off A n w := by
  obtain ⟨o, e, x⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b, c⟩ := of_decide_eq_true x
  have z := ends k e
  refine ⟨o, e, fun g p D => ?_⟩
  cases off <;> exact (@decide_eq_decide _ _ (_) _).2 ⟨fun x => by simpa [b] using x.2.1.1,
    fun x => ⟨by rw [z, a]; rfl, ⟨by simpa [b] using x, by rw [z]; rintro _ ⟨⟩; exact D⟩, Option.isNone_iff_eq_none.1 c⟩⟩

/-- What `A` names if the password is `[7]`. -/
noncomputable def named (ans : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ) (A : World → Plan (Bytes × World)) : Option Bytes :=
  (exec ans (A (drawn [7])) (1, 0)).map (·.1.1)

/-- A try at the web server is one guess. -/
theorem knock_counts : ∀ w ∈ [[7], [8]], Names bending false knock 1 w := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor <;> refine names (knock_stays _) ?_ <;> rw [PwYardLive.exec_eq] <;> decide +kernel

/-- A request under a stolen tag is one guess and names the password, which the same test without it misses. If the service's
answer is known, the test needs no guess, against a bound of 1/2 (`law_half`). -/
theorem rob_counts : (∀ w ∈ [[7], [8]], Names (keyed 2 []) false (rob true) 1 w ∧ Names (keyed 1 []) false (rob false) 0 w) ∧
    named (keyed 2 []) (rob false) = some [8] := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by rw [named, PwYardLive.exec_eq]; decide +kernel⟩ <;> refine names (rob_stays ..) ?_ <;>
    rw [PwYardLive.exec_eq] <;> decide +kernel

/-- The same for a call of Argon2id after the theft of record and key. -/
theorem search_wins : (∀ w ∈ [[7], [8]], Names (keyed 1 [5]) true (search true) 1 w ∧ Names (keyed 1 []) true (search false) 0 w) ∧
    named (keyed 1 [5]) (search false) = some [8] := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by rw [named, PwYardLive.exec_eq]; decide +kernel⟩ <;> refine names (search_stays ..) ?_ <;>
    rw [PwYardLive.exec_eq] <;> decide +kernel

/-- The counts after the calls, online and with offline search. -/
noncomputable def counts (l : List Op) : Option (ℕ∞ × ℕ∞) := (exec bending (calls l (drawn [7])) (1, 0)).map fun o =>
  (o.1.book.guesses false, o.1.book.guesses true)

/-- The holder of the key answers the enrolment with the service's own reply, then steals the record: no guess is made, and all
claims on guessing, forging and data keys have lapsed, offline too. Without the theft, or under another key, they have not.
A login on a retired record exposes the current key, and a record that is put back is exposed by its theft. -/
theorem lapses : let set : List Op := [.key, .key, .corrupt 0, .enrol (cfg 0 []) desk [] none, .answer desk 0 (.given [1]) false]
    counts (set ++ [.steal []]) = some (⊤, ⊤) ∧ counts set = some (0, 0) ∧
    counts (before ++ [.steal [], .corrupt 1]) = some (0, 0) ∧ counts (before ++ [.steal [], .corrupt 0]) = some (⊤, 0) ∧
    counts (before ++ [.check (cfg 1 []) desk [] none, .corrupt 1]) = some (⊤, 0) ∧
    counts (before ++ [.plant [] none, .restore 0, .steal [], .corrupt 0]) = some (⊤, 0) := by
  simp only [counts, PwYardLive.exec_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The user's own record is stolen and written back, and the holder of its key answers the next login. -/
noncomputable def back (s : World) : Plan World := do
  let (r, s) ← step (.steal []) (← calls before s)
  calls [.corrupt 0, .plant [] r, .check (cfg 0 []) desk [] none, .answer desk 4 (.given [1]) false] s

/-- A login that exposes a key ends the offline claims if the holder of the key answers it, also where the record was made with the
password: under a retired key, where an answer of the service does not, and on a stolen record written back, which is neither
`foreign` nor a forgery. -/
theorem logins_lapse : let retired : List Op := before ++ [.corrupt 1, .check (cfg 1 []) desk [] none]
    counts (retired ++ [.answer desk 4 (.given [1]) false]) = some (⊤, ⊤) ∧ counts (retired ++ [served 4]) = some (⊤, 0) ∧
    (exec bending (back (drawn [7])) (1, 0)).map (fun o => (o.1.book.guesses true, o.1.foreign [], o.1.first.isNone)) = some (⊤, false, true) := by
  simp only [counts, PwYardLive.exec_eq]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Whether the last call ran, and the offline count, on the channel `c`. -/
noncomputable def across (c : Raid.Channel) (l : List Op) (j : ℕ) : Option (Bool × ℕ∞) :=
  (exec bending (calls l (drawn [7]) >>= @State.step c _ _ _ shape rates [] (.answer desk j (.given [1]) false)) (1, 0)).map fun o =>
    (o.1.1.2.isSome, o.1.2.book.guesses true)

/-- Only the open channel lets a reply through without the key, and there a reply under a corrupt key of the service is no lapse. -/
theorem open_channel : let login : List Op := before ++ [.check (cfg 1 []) desk [] none]
    across .closed login 4 = some (false, 0) ∧ across .opened login 4 = some (true, 0) ∧
    across .closed (login ++ [.corrupt 1]) 4 = some (true, ⊤) ∧ across .opened (login ++ [.corrupt 1]) 4 = some (true, 0) := by
  simp only [across, PwYardLive.exec_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Sylvanite.Witness.PwYardGuess
