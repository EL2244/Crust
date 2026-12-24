import MoulinBinary.End
/-! Witnesses: the statement on two calls has calls with different secrets under it, the premise on callers leaves the moves open, and a
move Call of the game on binaries answers with the events of the machine. No theorem on security uses them. -/
namespace Threshold.Moulin.On
open Lang Processor

/-- **What a call of make shows does not depend on the last 96 bytes of its coins**, under each calling program that keeps its rules. -/
theorem make_steady (i : Bool) (H : Caller Entry) (h : H.Ok (moulin JCode.entry i) JCode.entry) (x y : Bytes) (hx : Octs 128 x) (hy : Octs 128 y)
    (e : x.take 32 = y.take 32) (O : Oracle) :
    let run (z : Bytes) := let ins := [[], [], [], [], [], z]
      (moulin JCode.entry i).kept JCode.entry .make (H.place .make [0, 0, 0, 0, 0, 128]) ins (H.junk .make ins) false O (H.start .make ins)
    (run x).map open_ = (run y).map open_ := by
  obtain ⟨_, r, -⟩ := refines
  have ok : ∀ z, Octs 128 z → ((moulin JCode.entry i).call JCode.entry .make (H.place .make [0, 0, 0, 0, 0, 128]) [[], [], [], [], [], z] (H.junk .make [[], [], [], [], [], z]) false).Ready (H.start .make [[], [], [], [], [], z]) [[], [], [], [], [], z] := fun z hz => by
    have := h .make [[], [], [], [], [], z] (by
      simp only [List.forall_mem_cons]
      exact ⟨by simp, by simp, by simp, by simp, by simp, ⟨by rw [hz.1]; decide, hz.2⟩, nofun⟩) (JPf.entry_fits ..)
    unfold Caller.call at this
    simp only [List.map_cons, List.map_nil, List.length_nil, hz.1] at this
    exact { this with }
  have n : ∀ z, Octs 128 z → Ev.fault ∉ trace keccakOracle (JCode.entry .make) [[], [], [], [], [], z] := fun z hz f => by
    have m : Ev.fault ∈ marks keccakOracle (JCode.entry .make) [[], [], [], [], [], z] := List.mem_filter.2 ⟨f, rfl⟩
    rw [r.make keccakOracle z hz] at m
    simp at m
  have k : (Kem.keyGen (x.take 64)).1 = (Kem.keyGen (y.take 64)).1 := by
    simp only [Kem.keyGen_eq, List.take_take, show min 32 64 = 32 from rfl, e]
  refine (carried i).2.1 .make _ [] [] [] [] [] [] [] x y _ _ _ _ O (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl, hx.1.trans hy.1.symm⟩ (ok x hx) (ok y hy)
    ⟨n x hx, n y hy⟩ ?_
  rw [r.make keccakOracle x hx, r.make keccakOracle y hy]
  simp only [List.map_cons, List.map_nil, open_, k]

/-- **Under some calling program, all set-ups, starts and calls on strings and stores of the stated sizes are within the premise.** -/
theorem moves_open (i : Bool) : ∃ H, (∀ p, off (moulin JCode.entry) JCode.entry (.make p, i, H) = 0) ∧
    (∀ p e d a b inp coins, a < 2 ^ 31 → b < 2 ^ 31 → inp.length ≤ 2 ^ 31 → coins.length ≤ 2 ^ 31 →
      off (moulin JCode.entry) JCode.entry (.start p e d a b inp coins, i, H) = 0) ∧
    ∀ h e inp msg, inp.length ≤ 2 ^ 31 → msg.length ≤ 2 ^ 31 → off (moulin JCode.entry) JCode.entry (.call h e inp msg, i, H) = 0 := by
  obtain ⟨H, h⟩ := (carried i).2.2.1
  refine ⟨H, fun _ => ?_, fun _ _ _ a b _ _ ha hb u v => ?_, fun _ _ _ _ u v => ?_⟩
  · exact if_pos ⟨h, rfl⟩
  · simp only [off, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.add_zero]
    exact if_pos ⟨h, by simp only [List.all_cons, List.all_nil, u, v, decide_true, Bool.and_self]⟩
  · exact if_pos ⟨h, by simp only [List.all_cons, List.all_nil, u, v, decide_true, Bool.and_self]⟩
/-- **A move Call in the game on binaries answers with the open part of the events of the machine**, for all binaries, with the hash functions
as oracles. The entries 5 to 12 in the order of Entry are those of Call: first, step, begin, phase, close, handed, free, and assist where there is one. -/
theorem call_shown {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (x : ι × Caller Entry) (W : Num → Com) (w : World Store)
    {h : Nat} {P : Moulin.Proc Store} (hp : w.procs[h]? = some P) (e : Entry) (he : 5 ≤ e.ctorIdx ∧ e.ctorIdx ≤ 12) (inp msg : Octets) (O : Oracle) :
    let ins := [P.store.1, P.store.2, inp.nat, msg.nat, [], []]
    ∃ w', Gives O (step (machine B code x) W w (.call h e inp msg))
      (.seen (((B x.1).kept code e (x.2.place e (ins.map (·.length))) ins (x.2.junk e ins) true O (x.2.start e ins)).map open_), w') := by
  intro ins
  have key : ∀ (m : Machine XQ Store) l, m.view = (·.1) → Gives O (m.exec e P.store ⟨inp.nat, msg.nat, [], []⟩) l →
      ∃ w', Gives O (step m W w (.call h e inp msg)) (.seen (l.map open_), w') := fun m l v g => by
    have s : see m = open_ := funext fun y => by cases y <;> simp only [see, open_, v]
    simp only [step, hp]
    rw [if_pos (by revert he; cases e <;> decide), ← s]
    exact ⟨_, g.map _⟩
  have g := call_events_gives (B x.1) code x.2 O e ins
  unfold Caller.call at g
  unfold Binary.kept
  generalize Processor.Call.events _ O _ = u at g ⊢
  have g3 : Gives O ((machine B code x).exec e P.store ⟨inp.nat, msg.nat, [], []⟩) (settle P.store u) := g.map _
  exact key _ _ rfl g3

end Threshold.Moulin.On

/-- info: 'Threshold.Moulin.On.make_steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.make_steady
/-- info: 'Threshold.Moulin.On.moves_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.moves_open
/-- info: 'Threshold.Moulin.On.call_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.call_shown
