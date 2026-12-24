import Steps.End
/-! Controls: a call on each processor has a run, a binary that spins has none, and it loses the game. No theorem uses them. -/
namespace Threshold.Moulin.Free.Control
open Skel Skel.Dist Lang Processor Orc
open E2E (Y bytesOf)

theorem ends_of {B : Binary Entry} {code F} (k : EndsInPlace B code (· = .make) F) {H : Caller Entry} (h : H.Ok B code) (O : Oracle) {t : Events}
    (f : (code .batch).head.fits 0 [1, 0, 0, 0, 0, 0] = true) (m : marks keccakOracle (code .batch) [[1], [], [], [], [], []] = t) (n : Ev.fault ∉ t) :
    ∃ P junk s u, (B.call code .batch P [[1], [], [], [], [], []] junk false).Ready s [[1], [], [], [], [], []] ∧
      B.Ends code .batch P [[1], [], [], [], [], []] junk false O s u ∧ noLeak u = t := by
  have r := h .batch [[1], [], [], [], [], []] (by simp) f
  have n : Ev.fault ∉ trace keccakOracle (code .batch) [[1], [], [], [], [], []] := fault_noLeak (by rwa [← m] at n)
  obtain ⟨G, k⟩ := k
  obtain ⟨u, v, a, ⟨l, b, e1⟩, e2, -⟩ := (k .batch _ _ _ _ O r nofun).2 n
  obtain ⟨u', ⟨l', b', e3⟩, c, -⟩ := (k .batch _ _ _ _ keccakOracle r nofun).1 n
  exact ⟨_, _, _, u, { r with }, a, by rw [e2, marks_replace, e1, b.unique b', ← e3, c, m]⟩
/-- A start on a store that is in use ends with the refusal, on the code with its own Keccak. -/
theorem ends (i : Bool) (O : Oracle) : ∃ P junk s u,
    ((moulin JCode.entry i).call JCode.entry .batch P [[1], [], [], [], [], []] junk false).Ready s [[1], [], [], [], [], []] ∧
    (moulin JCode.entry i).Ends JCode.entry .batch P [[1], [], [], [], [], []] junk false O s u ∧ noLeak u = [.commit ([1], []), .reply [] []] :=
  (On.carried i).2.2.1.elim fun _ h => ends_of (carried i).1 h O (JPf.entry_fits ..)
    (Moulin.refuses keccakOracle .batch (by simp) [1] [] [] [] [] [] ⟨nofun, nofun⟩ (.inl (by decide))) (by simp)

theorem no_run {c : Processor.Call} {O s l} (a : s.rip.toNat ≠ c.P.back) (b : c.move O s = some (l, s)) : ¬ ∃ u, c.Runs O s u := by
  rintro ⟨u, r⟩
  induction r with
  | back e => exact a e
  | stuck _ e => rw [b] at e; cases e
  | step _ e _ ih => rw [b] at e; cases e; exact ih a b
/-- Each byte is a jump to itself. -/
def still (_ : Isa.Core.Mem) : Isa.Core.Env := ⟨fun a => some ({ mn := .s .jmp, ops := [.rel 0] }, a), fun _ => 0⟩
theorem spins {c : Processor.Call} {O s ins} (r : c.Ready s ins) (he : c.entry < c.I.bytes.length) (hd : c.T.fetch = still)
    (hk : c.I.hooks = []) : ¬ ∃ u, c.Runs O s u := by
  have st := r.start
  have far : ∀ a ∈ c.P.back :: c.P.caller.drop 1, a ≠ s.rip.toNat := fun a ha h => by
    have := r.outside.2 a ha
    simp only [apart] at *; omega
  have no : (c.P.caller.drop 1).idxOf? s.rip.toNat = none := List.idxOf?_eq_none_iff.2 fun m => far _ (List.mem_cons_of_mem _ m) rfl
  have i : Machine.inside [(c.P.code, c.I.bytes.length)] s.rip.toNat 0 = true := by
    simp only [Machine.inside, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]; omega
  refine no_run (l := [.leak [s.rip.toNat, 0, 0, 0]]) (fun h => far _ List.mem_cons_self h.symm) ?_
  have z : Isa.stepM still Machine.observer (c.junk s).reg s = some (s, ⟨s.rip, 0, 0, false, []⟩) :=
    Eq.trans (b := some (⟨s.reg, s.mem, s.rip + 0⟩, ⟨s.rip, 0, 0, false, []⟩)) rfl (by rw [show s.rip + 0 = s.rip from BitVec.add_zero _])
  have p : (fun l => if l = Machine.parity then s.reg Machine.parity else s.reg l) = s.reg := funext fun l => by split <;> simp [*]
  have k : c.T.keeps s s = true := decide_eq_true fun _ _ => .inr (.inl rfl)
  unfold Call.move
  rw [no, hk]
  show c.step s = _
  simp [-BitVec.toNat_sub, Call.step, Machine.Target.step, hd, z, still, i, k, guard, Machine.Rights.allow, Machine.words, Machine.listed, Machine.plain,
    Machine.shadow, p]
/-- The binary B, without hooks, on a processor that reads each byte as a jump to itself. -/
def spin (B : Binary Entry) (_ : Unit) : Binary Entry :=
  { B with T := { B.T with fetch := still }, I := { B.I with hooks := [] } }
theorem loses {B : Binary Entry} {code X W p} {H : Caller Entry} (h : H.Ok B code) (hX : Strict (spin B) code X) (hp : Honest W p) (o)
    (f : (code .make).head.fits 0 [0, 0, 0, 0, 0, 128] = true) (he : (B.entry .make).1 < B.I.bytes.length) :
    H.Ok (spin B ()) code ∧ Processor.wins (fun w (c : CmdOn Unit) => step (machineBy code X c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) (.ask (.make p, (), H) fun _ => .ret o) = 1 := by
  have h' : H.Ok (spin B ()) code := fun e ins a b => have r := h e ins a b
    ⟨r.start, r.lens, r.image, r.io, r.arrays, r.regs, r.stack, r.back, r.ranges, r.outside⟩
  refine ⟨h', (lazy_eq_of_under E2E.PF.univ_ne _ (.ret true) [] ind ind fun O _ => ?_).trans (by simp only [Prog.run, E_pure, ind_true])⟩
  rw [Prog.via, bind_assoc', under_bind, under_ret, ind_true]
  simp only [step]
  rw [if_pos ⟨hp, rfl⟩, under_coin, E_congr_supp (g := fun _ => 1), E_const,
    Orc.iid_mass (mass_unif (E2E.PF.univ_ne (α := Y) (h := ⟨fun _ => 0⟩))), Rat.one_mul]
  intro ys hys
  have two : (ys.flatMap bytesOf).length = 128 ∧ ∀ x ∈ ys.flatMap bytesOf, x < 256 := by
    match ys, iid_length _ _ hys with
    | [_, _], _ => exact ⟨by simp [bytesOf], fun x hx => by
      obtain ⟨y, -, m⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      exact (y j).isLt⟩
  generalize ys.flatMap bytesOf = z at two
  have r := h' .make [[], [], [], [], [], z] (by
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp, by simp, by simp, by simp, ⟨by omega, two.2⟩, nofun⟩) (by rw [← two.1] at f; exact f)
  have g : Gives O ((machineBy code X ((), H)).exec .make ((machineBy code X ((), H)).blank 0 0) ⟨[], [], [], z⟩) [.fault] :=
    (hX ((), H) .make _ O (spins r he rfl rfl)).map (settle ([], []))
  rw [gives_under (g.map _)]
  simp only [Prog.via, Prog.bind]
  rw [won, if_pos (by rfl), under_ret, ind_true]
theorem entry_in : ((moulin JCode.entry false).entry .make).1 < (moulin JCode.entry false).I.bytes.length := by
  unfold moulin written; dsimp only; rw [Small.length_unpack]; decide +kernel
/-- Under a calling program that keeps its rules, an adversary wins the game against the binary that spins with its first call. -/
theorem spin_loses {X W p} (hX : Strict (spin (moulin JCode.entry false)) JCode.entry X) (hp : Honest W p) (o) :
    ∃ H : Caller Entry, H.Ok (spin (moulin JCode.entry false) ()) JCode.entry ∧
      Processor.wins (fun w (c : CmdOn Unit) => step (machineBy JCode.entry X c.2) W w c.1) (start _)
        (fun o w => won (codeMachine JCode.entry) W w Fips.verify o) (.ask (.make p, (), H) fun _ => .ret o) = 1 :=
  (On.carried false).2.2.1.imp fun _ h => loses h hX hp o (JPf.entry_fits ..) entry_in

end Threshold.Moulin.Free.Control
