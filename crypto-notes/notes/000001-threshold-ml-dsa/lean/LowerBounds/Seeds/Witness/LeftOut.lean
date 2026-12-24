import LowerBounds.Seeds.Main
/-! # A dealer that reveals the shares that were not acknowledged

Processes 0 to 3 are voters, 4 is a dealer and 5 is a chain. The dealer's coins are a polynomial of degree two, the
value is its constant term, and any three shares open it. The dealer sends each voter its share. Once three or more
voters have acknowledged, it posts the shares of the others, and the chain keeps the first post. Voter 0 is corrupt, so
the attacker reads the states of 0 and of the chain. Voter 3 is honest and late. -/
namespace LowerBounds.Seeds.LeftOut.Witness

/-- The coins: three coefficients. -/
abbrev Coins := ℚ × ℚ × ℚ
/-- The point of voter `i`. -/
def pt (i : Fin 6) : ℚ := (i : ℕ) + 1
/-- The share of voter `i`. -/
def share (ω : Coins) (i : Fin 6) : ℚ := ω.1 + ω.2.1 * pt i + ω.2.2 * pt i ^ 2

/-- A message: a share, an acknowledgement, or a post that shows some shares. -/
inductive Note
  | share (x : ℚ)
  | ack
  | post (shown : Fin 6 → Option ℚ)

/-- A state: the dealer's coins and list, a voter's share, and the post that the chain keeps. -/
structure St where
  coins : Coins := 0
  acks : List (Fin 6) := []
  mine : Option ℚ := none
  kept : Option (Fin 6 → Option ℚ) := none

/-- The shares of the voters that are not listed. -/
def unlisted (ω : Coins) (acks : List (Fin 6)) : Fin 6 → Option ℚ :=
  fun i => if i < 4 ∧ i ∉ acks then some (share ω i) else none

/-- The dealer lists who acknowledged, and deals or posts. The chain keeps the first post. A voter keeps its share and
acknowledges it. -/
def code : Code (Fin 6) St Note := fun p s _ inbox =>
  if p = 4 then
    let acks := (s.acks ++ inbox.map (·.src)).eraseDups
    ({ s with acks := acks }, if 3 ≤ acks.length then [(5, .post (unlisted s.coins acks))]
      else [0, 1, 2, 3].map fun i => (i, .share (share s.coins i)))
  else if p = 5 then
    ({ s with kept := s.kept.or (inbox.findSome? fun m => match m.data with | .post r => some r | _ => none) }, [])
  else match inbox.findSome? fun m => match m.data with | .share x => some x | _ => none with
    | some x => ({ s with mine := some x }, [(4, .ack)])
    | none => (s, [])

/-- The set-up is complete when the chain keeps a post. A verifier accepts from each voter its share. The dealer and
the chain have no field, written as zero. -/
def dealer : SetUp (Fin 6) St Note ℚ ℚ {3} where
  code := code
  complete s := (s 5).kept.isSome
  value s := (s 4).coins.1
  field s i := if i < 4 then share (s 4).coins i else 0
  reads s s' h := by rw [h 4 (by decide), h 5 (by decide)]; exact ⟨Iff.rfl, rfl, rfl⟩

/-- Only the dealer holds the coins at the start. -/
def start (ω : Coins) : Cfg (Fin 6) St Note := ⟨fun p => if p = 4 then { coins := ω } else {}, fun _ => [], 0⟩
def all : Fin 6 → ℕ → Bool := fun _ _ => true
/-- Voter 3 has crashed. -/
def crash : List (Ev (Fin 6)) := [.act 4 all, .act 0 all, .act 1 all, .act 2 all, .act 4 all, .act 5 all]
/-- Voter 3 acknowledges first, and its acknowledgement is held. -/
def hold : List (Ev (Fin 6)) := Ev.hold {3} 0 (.act 4 all) :: .act 3 all :: crash.tail.map (Ev.hold {3} 0)
/-- Voter 3 acknowledges first, and its acknowledgement is delivered. -/
def prompt : List (Ev (Fin 6)) := .act 4 all :: .act 3 all :: crash.tail

/-- The states after a list of events. -/
def after (ω : Coins) (es : List (Ev (Fin 6))) : Fin 6 → St := (run code (start ω) es).state
/-- The voters. -/
def voters : Finset (Fin 6) := {0, 1, 2, 3}
/-- The processes that the attacker reads: the corrupt voter and the chain. -/
def read : Finset (Fin 6) := {0, 5}
/-- Interpolation at zero. -/
def opn (_ : read → St) (Q : Finset (Fin 6)) (x : Fin 6 → ℚ) : ℚ :=
  ∑ i ∈ Q, x i * ∏ j ∈ Q.erase i, pt j / (pt j - pt i)
/-- The share that the chain shows. -/
def late (s : read → St) (i : Fin 6) : ℚ := (((s ⟨5, by decide⟩).kept.getD fun _ => none) i).getD 0

theorem step (c : Cfg (Fin 6) St Note) (e : Ev (Fin 6)) :
    ((c.apply code e).state 4).coins = (c.state 4).coins ∧
      ((c.state 5).kept.isSome → ((c.apply code e).state 5).kept = (c.state 5).kept) := by
  cases e with
  | tick => exact ⟨rfl, fun _ => rfl⟩
  | act p pick =>
    refine ⟨?_, fun h => ?_⟩
    · by_cases e : p = 4
      · subst e; simp [Cfg.apply, code]
      · simp [Cfg.apply, Function.update_of_ne (Ne.symm e)]
    · by_cases e : p = 5
      · subst e
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
        simp [Cfg.apply, code, hr]
      · simp [Cfg.apply, Function.update_of_ne (Ne.symm e)]

theorem steps : ∀ (es : List (Ev (Fin 6))) (c : Cfg (Fin 6) St Note),
    ((run code c es).state 4).coins = (c.state 4).coins ∧
      ((c.state 5).kept.isSome → ((run code c es).state 5).kept = (c.state 5).kept)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | e :: es, c => by
    obtain ⟨a, b⟩ := steps es (c.apply code e)
    obtain ⟨a', b'⟩ := step c e
    exact ⟨a.trans a', fun h => (b (b' h ▸ h)).trans (b' h)⟩

theorem coins_after (ω : Coins) (es : List (Ev (Fin 6))) : (after ω es 4).coins = ω := (steps es (start ω)).1

theorem final (c : Cfg (Fin 6) St Note) : dealer.Final c := by
  intro es later s t h
  obtain ⟨a, b⟩ := steps later (run code c es)
  have e : t = (run code (run code c es) later).state := by simp only [t, run, List.foldl_append]; rfl
  have a' : (t 4).coins = (s 4).coins := e ▸ a
  have b' : (t 5).kept = (s 5).kept := e ▸ b h
  exact ⟨show (t 5).kept.isSome from b' ▸ h, show (t 4).coins.1 = (s 4).coins.1 by rw [a'],
    funext fun i => show (if i < 4 then share (t 4).coins i else 0) = _ by rw [a']; rfl⟩

theorem opn_shares (ω : Coins) (s : read → St) (Q : Finset (Fin 6)) (hQ : Q ⊆ voters) (hc : Q.card = 3)
    (x : Fin 6 → ℚ) (hx : ∀ i ∈ Q, x i = if i < 4 then share ω i else 0) : opn s Q x = ω.1 := by
  have cases : ∀ Q : Finset (Fin 6), Q ⊆ voters → Q.card = 3 →
      Q = {0, 1, 2} ∨ Q = {0, 1, 3} ∨ Q = {0, 2, 3} ∨ Q = {1, 2, 3} := by decide
  rw [opn, Finset.sum_congr rfl fun i hi => by rw [hx i hi]]
  rcases cases Q hQ hc with rfl | rfl | rfl | rfl <;>
    simp +decide [Finset.erase_insert_of_ne, share, pt] <;> ring

theorem crash_0 (ω : Coins) : after ω crash 0 = { mine := some (share ω 0) } := by
  simp +decide [crash, after, run, Cfg.apply, code, start, Function.update, all, List.eraseDups, List.eraseDupsBy,
    List.eraseDupsBy.loop]
theorem crash_5 (ω : Coins) : after ω crash 5 = { kept := some (unlisted ω [0, 1, 2]) } := by
  simp +decide [crash, after, run, Cfg.apply, code, start, Function.update, all, List.eraseDups, List.eraseDupsBy,
    List.eraseDupsBy.loop]
theorem hold_0 (ω : Coins) : after ω hold 0 = { mine := some (share ω 0) } := by
  simp +decide [crash, hold, Ev.hold, after, run, Cfg.apply, code, start, Function.update, all, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]
theorem hold_3 (ω : Coins) : (after ω hold 3).mine = some (share ω 3) := by
  simp +decide [crash, hold, Ev.hold, after, run, Cfg.apply, code, start, Function.update, all, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]
theorem hold_5 (ω : Coins) : after ω hold 5 = { kept := some (unlisted ω [0, 1, 2]) } := by
  simp +decide [crash, hold, Ev.hold, after, run, Cfg.apply, code, start, Function.update, all, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]
theorem hold_wait (ω : Coins) : ((run code (start ω) hold).queue 4).map (·.src) = [3] := by
  simp +decide [crash, hold, Ev.hold, run, Cfg.apply, code, start, Function.update, all,
    List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]
theorem prompt_0 (ω : Coins) : after ω prompt 0 = { mine := some (share ω 0) } := by
  simp +decide [crash, prompt, after, run, Cfg.apply, code, start, Function.update, all, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]
theorem prompt_5 (ω : Coins) : after ω prompt 5 = { kept := some (unlisted ω [3, 0, 1, 2]) } := by
  simp +decide [crash, prompt, after, run, Cfg.apply, code, start, Function.update, all, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]

/-- **Witness.** The dealer meets every premise of the claim that a set-up leaves honest parties out, for all coins.
The corrupt voter 0, the late voter 3 and voter 1 make a quorum of three. -/
theorem left_out_witness :
    Disjoint read {3} ∧ ({0} ∪ {3} ∪ {1} : Finset (Fin 6)) ⊆ voters ∧ Disjoint ({0} : Finset (Fin 6)) {3} ∧
    Disjoint ({0} ∪ {3} : Finset (Fin 6)) {1} ∧
    ({0} : Finset (Fin 6)).card + ({3} : Finset (Fin 6)).card + ({1} : Finset (Fin 6)).card = 3 ∧
    (∀ ω, StartsAt {3} (start ω) ∧ Crash {3} crash ∧ Holds {3} (start ω).clock crash hold) ∧
    (∀ ω, dealer.Final (start ω) ∧ dealer.complete (after ω crash)) ∧
    (∀ ω, ∀ Q ⊆ voters, ∀ x, Q.card = 3 → (∀ i ∈ Q, x i = dealer.field (after ω crash) i) →
      opn (fun a => after ω crash a) Q x = dealer.value (after ω crash)) ∧
    (∀ ω, ∀ i ∈ ({3} : Finset (Fin 6)), dealer.field (after ω crash) i = late (fun a => after ω crash a) i) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun ω => ⟨fun _ _ h => by simp [start] at h,
    by simp [Crash, crash, Ev.by], rfl⟩, fun ω => ⟨final _, by simp [dealer, crash_5]⟩, fun ω Q hQ x hc hx => ?_,
    fun ω i hi => ?_⟩
  · exact (opn_shares ω _ Q hQ hc x fun i hi => by rw [hx i hi]; simp only [dealer, coins_after]).trans
      (by simp only [dealer, coins_after])
  · obtain rfl := Finset.mem_singleton.1 hi
    simp [dealer, late, coins_after, crash_5, unlisted]

/-- **The release point falls.** In the hold run voter 3 holds its share and its acknowledgement still waits for the
dealer. Yet the chain shows its share, so the attacker opens the value from what it reads and the field of voter 1
alone. This stays so after any later events. -/
theorem left_out_opens (ω : Coins) : (after ω hold 3).mine = some (share ω 3) ∧
    ((run code (start ω) hold).queue 4).map (·.src) = [3] ∧
    ∀ later, let t := (run code (start ω) (hold ++ later)).state
      dealer.complete t ∧ ∀ x : Fin 6 → ℚ, (∀ i ∈ ({0} ∪ {1} : Finset (Fin 6)), x i = dealer.field t i) →
        opn (fun a => after ω hold a) ({0} ∪ {3} ∪ {1}) (fun i => if i ∈ ({3} : Finset (Fin 6))
          then late (fun a => after ω hold a) i else x i) = dealer.value t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := left_out_witness
  exact ⟨hold_3 ω, hold_wait ω, fun later => LowerBounds.Seeds.left_out (Fin 6) St Note ℚ ℚ Coins voters {3} read {0} {1}
    dealer 3 opn late start (fun _ => crash) (fun _ => hold) a1 a2 a3 a4 a5 a6 a7 a8 a9 ω later⟩

/-- **What the attacker reads hides the value.** For any coins and any value, other coins give that value and the same
states of voter 0 and of the chain at the end of the hold run. So the field of one honest voter is needed. -/
theorem left_out_hidden (ω : Coins) (v : ℚ) : ∃ ω' : Coins, ω'.1 = v ∧ after ω' hold 0 = after ω hold 0 ∧
    after ω' hold 5 = after ω hold 5 := by
  set k := (v - ω.1) / 4
  refine ⟨(ω.1 + 4 * k, ω.2.1 - 5 * k, ω.2.2 + k), by simp only [k]; ring, ?_, ?_⟩
  · rw [hold_0, hold_0]; congr 2; simp [share, pt]; ring
  · rw [hold_5, hold_5]; congr 2; funext i; simp only [unlisted]
    split_ifs with h
    · obtain rfl : i = 3 := by revert i; decide
      simp [share, pt]; ring
    · rfl

/-- **Control.** If the acknowledgement is delivered, nobody is left out and the chain shows no share. Then for any
coins and any value, other coins give that value, the same states of voter 0 and of the chain, and the same field of
voter 1. So the attacker needs two honest fields. -/
theorem left_out_control (ω : Coins) (v : ℚ) : dealer.complete (after ω prompt) ∧
    (after ω prompt 5).kept = some (fun _ => none) ∧
    ∃ ω' : Coins, ω'.1 = v ∧ after ω' prompt 0 = after ω prompt 0 ∧ after ω' prompt 5 = after ω prompt 5 ∧
      dealer.field (after ω' prompt) 1 = dealer.field (after ω prompt) 1 := by
  have none : unlisted ω [3, 0, 1, 2] = fun _ => none := funext fun i => by
    simp only [unlisted]; split_ifs with h
    · exfalso; revert i; decide
    · rfl
  set k := (v - ω.1) / 2
  refine ⟨by simp [dealer, prompt_5], by rw [prompt_5, none], (ω.1 + 2 * k, ω.2.1 - 3 * k, ω.2.2 + k),
    by simp only [k]; ring, ?_, ?_, ?_⟩
  · rw [prompt_0, prompt_0]; congr 2; simp [share, pt]; ring
  · rw [prompt_5, prompt_5]; congr 2; funext i; simp only [unlisted]; split_ifs with h
    · exfalso; revert i; decide
    · rfl
  · simp [dealer, coins_after, share, pt]; ring

end LowerBounds.Seeds.LeftOut.Witness
