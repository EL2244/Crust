import Witness.Isolated.Chosen
import Witness.Isolated.Padding
/-! # Traces depend neither on registers that are no inputs nor on unspecified values -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Guesses
open Isa Isa.Core
open Isa.X86 hiding rsp rax

/-- All unspecified values are `v`. -/
abbrev always (v : W) : Nat → Loc → W := fun _ _ => v

/-- The end of the longest run of fewer than 20 steps. -/
def longest (env : Env) (u : Nat → Loc → W) (s : State) : State × List Event := ((List.range 20).reverse.findSome? (run env · u s)).getD (s, [])

theorem longest_steps {env u s} : Steps env u s (longest env u s).1 (longest env u s).2 := by
  unfold longest
  cases e : (List.range 20).reverse.findSome? (run env · u s)
  · exact .done
  · obtain ⟨n, -, h⟩ := List.exists_of_findSome?_eq_some e
    exact steps_iff.2 ⟨n, h⟩

/-- Two runs that leave the code at `a` have different traces. -/
theorem apart {env u u' s s' r r' t} {a : W} (k : Steps env u s r t) (k' : Steps env u' s' r' t) (e : r.rip = a) (e' : r'.rip = a)
    (h : (longest env u s).1.rip = a ∧ (longest env u' s').1.rip = a ∧ (env.code a).isNone = true ∧ (longest env u s).2 ≠ (longest env u' s').2) : False := by
  have out {x : State} (e : x.rip = a) : env.code x.rip = none := e ▸ Option.isNone_iff_eq_none.1 h.2.2.1
  exact h.2.2.2 ((Join.Controls.steps_end longest_steps k (out h.1) (out e)).2.trans (Join.Controls.steps_end longest_steps k' (out h.2.1) (out e')).2.symm)

x86_program code "x86_64/guesses.S" seen_by PQ.observer

section
open Isa.Sym Real Edge Edge.Claims Executions Isolated.Routines Chosen
open PQ.Claims (call)

/-! ## Entry code -/

abbrev changed : List (Loc × Val) := (1, .any) :: flags
abbrev edge (name : String) : Contract := Routines.terms code name false [] changed

abbrev LeafOn (name : String) : Prop := Leaf code name false [] changed (fun _ => True) (fun _ => []) on
  [[envOf code (edge name), bases code (edge name), [back], start code (edge name) [back], always 0],
   [envOf code (edge name), bases code (edge name), [back], start code (edge name) [back], always 1]]

instance {name} : Shown (LeafOn name) :=
  let t (u) := (longest (envOf code (edge name)) u (start code (edge name) [back])).2
  have : Tries ((Nat → W) → List W → List Event) := ⟨[fun _ _ => t (always 0)]⟩
  have : Tries ((Nat → Loc → W) → (Nat → W) → List W → List Event) := ⟨[fun u _ _ => t u]⟩
  by delta LeafOn; infer_instance

theorem enter_guesses : ¬LeafOn "enter_guesses" := fun ⟨entry, he, k⟩ => by
  cases (show _ = some ((code.labels.lookup "enter_guesses").getD 0) by decide +kernel).symm.trans he
  obtain ⟨a, b, -, d⟩ := valid_ok (p := code) (c := edge "enter_guesses") (x := [back]) (w := 2) (by decide +kernel)
  obtain ⟨_, k, k'⟩ := k a
  obtain ⟨_, r, post, -⟩ := k b d trivial
  obtain ⟨_, r', post', -⟩ := k' b d trivial
  exact apart (a := back) r r' post.rip post'.rip (by decide +kernel)

/-! ## Routines -/

/-- No arguments and no results. -/
def nothing : Meaning := { sig := { a64 := false, params := [] }, pre _ := True, post _ _ := True }
abbrev bare (name : String) : Contract := Claims.contract code name nothing.sig
abbrev saved : List W := call nothing.sig []

instance {i o} : Decidable (nothing.post i o) := isTrue trivial

/-- In the second call the other registers hold `w` and the unspecified values are `v`. -/
abbrev ActsOn (name : String) (w v : W) : Prop := Acts code name nothing on
  [[envOf code (bare name), bases code (bare name), saved, start code (bare name) saved 2, always 0],
   [envOf code (bare name), bases code (bare name), saved, start code (bare name) saved w, always v]]

instance {name w v} : Shown (ActsOn name w v) :=
  let t (u s) := (longest (envOf code (bare name)) u s).2
  let s := start code (bare name) saved 2
  have : Tries ((Nat → W) → List W → List Bytes → List Event) := ⟨[fun _ _ _ => t (always 0) s]⟩
  have : Tries (State → (Nat → W) → List W → List Bytes → List Event) := ⟨[fun s _ _ _ => t (always 0) s]⟩
  have : Tries ((Nat → Loc → W) → (Nat → W) → List W → List Bytes → List Event) := ⟨[fun u _ _ _ => t u s]⟩
  by delta ActsOn; infer_instance

theorem not_acts {name w v} (h : let env := envOf code (bare name); let s (w : W) := start code (bare name) saved w
      (valid code (bare name) saved 2 = true ∧ valid code (bare name) saved w = true) ∧ (longest env (always 0) (s 2)).1.rip = back ∧
        (longest env (always v) (s w)).1.rip = back ∧ (env.code back).isNone = true ∧ (longest env (always 0) (s 2)).2 ≠ (longest env (always v) (s w)).2) :
    ¬ActsOn name w v := fun ⟨entry, he, k⟩ => by
  obtain rfl : entry = (code.labels.lookup name).getD 0 := (congrArg (·.getD 0) he).symm
  obtain ⟨a, b, -, d⟩ := valid_ok h.1.1
  have low (b) : (bases code (bare name) b).toNat < 2 ^ 64 - 2 ^ 32 := by
    have := Isa.Witness.residue_lt code.data.length (bare name).aligns b; rw [bases, BitVec.toNat_ofNat]; split <;> omega
  obtain ⟨_, k, k'⟩ := k a
  obtain ⟨_, _, r, post, -⟩ := k b low d trivial
  obtain ⟨_, _, r', post', -⟩ := k' b low (valid_ok h.1.2).2.2.2 trivial
  exact apart (a := back) r r' post.rip post'.rip h.2

theorem looks : ¬ActsOn "enter_looks" 3 0 := not_acts (by decide +kernel)
theorem guesses : ¬ActsOn "enter_guesses" 2 1 := not_acts (by decide +kernel)

/-! ## Copies -/

abbrev copied : State := copy code "copy_guesses" false 8232 0

/-- `Copies` on one call, with the unspecified values 0 and `v`. -/
abbrev CopiesOn (v : W) : Prop := Copies code "copy_guesses" false on
  [[envOf code none', copied, always 0, (8232 : W), 8192, 4096, 40], [envOf code none', copied, always v, (8232 : W), 8192, 4096, 40]]

instance {v} : Shown (CopiesOn v) :=
  let t (u) := (longest (envOf code none') u copied).2
  have : Tries (W → W → Nat → W → List Event) := ⟨[fun _ _ _ _ => t (always 0)]⟩
  have : Tries ((Nat → Loc → W) → W → W → Nat → W → List Event) := ⟨[fun u _ _ _ _ => t u]⟩
  by delta CopiesOn; infer_instance

theorem copy_guesses : ¬CopiesOn 1 := fun ⟨entry, he, k⟩ => by
  cases (show _ = some ((code.labels.lookup "copy_guesses").getD 0) by decide +kernel).symm.trans he
  obtain ⟨_, k, k'⟩ := k (loaded (by decide +kernel))
  obtain ⟨_, r, e, -⟩ := k (by decide +kernel) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) fun _ => by decide
  obtain ⟨_, r', e', -⟩ := k' (by decide +kernel) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) fun _ => by decide
  exact apart (a := 4096) r r' (e.trans (by decide +kernel)) (e'.trans (by decide +kernel)) (by decide +kernel)

theorem twins : LeafOn "enter_returns" ∧ ActsOn "enter_returns" 3 1 ∧ CopiesOn 0 := by shown
end

/-! ## Calls from C

One call of a routine that returns its argument, in two states or under two choices of unspecified values. Each alone satisfies the statement. -/
namespace Calls
open Join.Controls Chosen.Calls

def skipping (test : Instr) (jump : SMn) : List Instr := [move, test, { mn := .s jump, ops := [.label (.code 4)] }, { mn := .s .nop }, ret]
def looking := skipping { mn := .s .test, ops := [.r 6 64, .r 6 64] } (.jcc .e)
def guessing := skipping { mn := .s .lzcnt, ops := [.r 1 64, .r 1 64] } (.jcc .s)
/-- The call on the word 0 with `w` in rsi. -/
def entered (w : W) : State := { start 0 with reg l := if l = 6 then w else (start 0).reg l }
abbrev program (code : List Instr) : Program := ⟨code, [], [("routine", 0)]⟩

abbrev RunsOn (code : List Instr) (w v : W) : Prop := (build code).Runs returns (fun _ _ _ => 0) on
  [["routine", [.int 0], held 0, place code, entered 0, always 0], ["routine", [.int 0], held 0, place code, entered w, always v]]

theorem called {code : List Instr} (h : code.length < 100) (w) : (place code).Calls false (program code) (held 0) 0 [.int 0] (entered w) :=
  have c := calls h 0
  ⟨c.loaded, c.low, c.apart, c.placed, c.data, c.holds, c.rip, fun i v e => by cases i <;> cases e; rfl, c.sp, c.link, c.mxcsr⟩

theorem returned {code w v} (h : let r := longest (place code).env (always v) (entered w)
      r.1.rip = 100 ∧ r.1.reg 4 = 528 ∧ (∀ l ∈ (Frame.abi false).saved ++ (Frame.abi false).fixed, r.1.reg l = (entered w).reg l) ∧ 0 = (r.1.reg 0).toNat ∧
      r.2.flatMap Executions.stored = [] ∧ ∀ e ∈ r.2, e.size = 0 ∨ e.addr = 520 ∧ e.size = 8 ∧ e.isStore = false)
    (c : (place code).Calls false (program code) (held 0) 0 [.int 0] (entered w)) : ∃ r, returns "routine" [.int 0] (held 0) r ∧
      (place code).Returns false (program code) (held 0) (always v) (entered w) (longest (place code).env (always v) (entered w)).2 r := by
  obtain ⟨rip, sp, kept, val, mem, seen⟩ := h
  refine ⟨_, ⟨0, rfl, rfl⟩, _, longest_steps, rip, sp, kept, .inr (congrArg _ val), ?_, fun _ => rfl, fun e he => (seen e he).imp_right ?_⟩
  · obtain ⟨_, r⟩ := steps_iff.1 (longest_steps (env := (place code).env) (u := always v) (s := entered w))
    rw [funext fun a => (Executions.run_other r).2 a (mem ▸ nofun)]; exact c.holds
  · rintro ⟨a, n, s⟩; exact ⟨.link, _, rfl, by rw [a]; exact Nat.le_refl _, by rw [a, n]; exact Nat.le_refl _, by simp [s]⟩

theorem not_runs {code w v} (len : code.length < 100) (h : let env := (place code).env; let s := entered
      (longest env (always 0) (s 0)).1.rip = 100 ∧ (longest env (always v) (s w)).1.rip = 100 ∧ (env.code 100).isNone = true ∧
        (longest env (always 0) (s 0)).2 ≠ (longest env (always v) (s w)).2) : ¬RunsOn code w v := fun ⟨_, k⟩ => by
  obtain ⟨-, _, hp, _, he, -, k, k'⟩ := k (by decide) ⟨_, 0, rfl, rfl⟩
  cases List.mem_singleton.1 hp; cases he
  obtain ⟨_, -, _, r, e, -⟩ := k (called len 0)
  obtain ⟨_, -, _, r', e', -⟩ := k' (called len w)
  exact apart (a := 100) r r' e e' h

/-- `RunsOn` with the trace `t`. -/
macro "runs_with " t:term : tactic => `(tactic| exact ⟨$t, fun _ _ => ⟨show 1 ≤ 6 by decide, _, .head _, 0, rfl, fun _ h _ => List.mem_singleton.1 h,
  returned (by decide +kernel), returned (by decide +kernel)⟩⟩)

theorem twin : RunsOn guessing 0 0 := by runs_with fun _ _ _ => (longest (place guessing).env (always 0) (entered 0)).2

macro_rules | `(tactic| deny) => `(tactic| (refine fun k => k ?_; first
  | runs_with fun s _ _ _ => (longest (place looking).env (always 0) s).2
  | runs_with fun u _ _ _ => (longest (place guessing).env u (entered 0)).2))

theorem looks : ¬RunsOn looking 1 0 := not_runs (by decide) (by decide +kernel)
theorem guesses : ¬RunsOn guessing 0 1 := not_runs (by decide) (by decide +kernel)

/-- An object at an address that no call admits. -/
def unplaced : NistP.Edge.Mem := #[⟨#[], false, 1, some (2 ^ 64), 0⟩]

/-- For given external functions, some results meet all side conditions and are not theirs. -/
theorem dodged {code} (X : NistP.Edge.Outside) {Q : Classes → Prop} : ∃ E κ, (build code).Runs E κ ∧ Compares E κ ∧ Derived E ∧ Recording E ∧
    ∀ _ : Unit, (∀ f args m, (∃ r, E f args m r) → ∃ r, E f args m r ∧ X f args m = some r) → Q κ := by
  classical
  refine ⟨fun f a m r => f = "routine" ∧ a = [] ∧ m = unplaced ∧ r = (if X "routine" [] unplaced = some (.unset, unplaced) then .int 0 else .unset, unplaced),
    fun _ _ _ => 0, ⟨fun _ _ _ => [], ?_⟩, ⟨fun _ => ([], [], []), fun _ _ ⟨_, e, _⟩ => absurd e (by decide)⟩, ?_, ?_, fun _ k => ?_⟩
  · rintro _ _ _ - ⟨_, rfl, rfl, rfl, -⟩
    refine ⟨Nat.zero_le _, _, .head _, 0, rfl, fun _ h _ => List.mem_singleton.1 h, fun ρ _ _ c => absurd (c.low (.block 0) _ rfl) ?_⟩
    rw [show ρ.block 0 = 2 ^ 64 from c.placed 0 _ rfl]; decide
  · rintro _ _ _ _ ⟨-, -, rfl, rfl⟩ _ _; exact .inl rfl
  · rintro _ _ _ _ _ ⟨-, -, rfl, e⟩
    exact .inl ⟨fun _ k => k.2.2.2.trans e.symm, fun _ => by cases e; rfl⟩
  · obtain ⟨_, ⟨-, -, -, rfl⟩, e⟩ := k _ _ _ ⟨_, rfl, rfl, rfl, rfl⟩
    split at e <;> rename_i h
    · cases e.symm.trans h
    · exact absurd e h

macro_rules | `(tactic| deny) => `(tactic| first | exact fun k => k ⟨Join.framed (by decide), fun X => dodged X⟩ | fail)

theorem errs : ¬(build wrong).Joined api := wrong_rejected

end Calls

/-! ## The same on machine code -/
namespace Fetching
open Isa.Link Bytes.Controls

/-- mov rax, rdi; test rsi, rsi; je over a no-op -/
def looking := object ([0x48, 0x89, 0xf8, 0x48, 0x85, 0xf6, 0x74, 0x01, 0x90] ++ tail)
/-- mov rax, rdi; shl rcx, 5, which leaves OF unspecified; jo over a no-op -/
def guessing := object ([0x48, 0x89, 0xf8, 0x48, 0xc1, 0xe1, 0x05, 0x70, 0x01, 0x90] ++ tail)
def entered (I : Image) (w : W) : State := { start I 0 with reg l := if l = 6 then w else (start I 0).reg l }

/-- The runs of fewer than nine steps. -/
def runs (I : Image) (u : Nat → Loc → W) (s : State) : List (State × List Event) := (List.range 9).filterMap (runM I.fetch observer · u s)
def last (I : Image) (u : Nat → Loc → W) (s : State) : State × List Event := (runs I u s).getLast?.getD (s, [])

theorem fetches {I u s} : Fetches I u s (last I u s).1 (last I u s).2 := by
  unfold last
  cases e : (runs I u s).getLast?
  · exact ⟨0, rfl⟩
  · obtain ⟨n, -, h⟩ := List.mem_filterMap.1 (List.mem_of_getLast? e)
    exact ⟨n, h⟩

theorem among {I u s s' t} (stop : (runM I.fetch observer 9 u s).isNone = true) (h : Fetches I u s s' t) : (s', t) ∈ runs I u s := by
  obtain ⟨k, h⟩ := h
  refine List.mem_filterMap.2 ⟨k, List.mem_range.2 (Nat.lt_of_not_le fun c => ?_), h⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
  rw [runM_none j (Option.isNone_iff_eq_none.1 stop)] at h; cases h

abbrev FetchedOn (O : Object) (w v : W) : Prop := Build.Fetched ⟨false, [text], ⟨[], []⟩⟩ [(text, O)] returns (fun _ _ _ => 0) on
  [["routine", [.int 0], memory, O.link choice, (4096 : W), frame (O.link choice), entered (O.link choice) 0, always 0],
   ["routine", [.int 0], memory, O.link choice, (4096 : W), frame (O.link choice), entered (O.link choice) w, always v]]

theorem returned {I : Image} {w v} (h : let r := last I (always v) (entered I w)
      r.1.rip = 256 ∧ r.1.reg 4 = 1040 ∧ (∀ l ∈ (Frame.abi false).saved ++ (Frame.abi false).fixed, r.1.reg l = (entered I w).reg l) ∧ 0 = (r.1.reg 0).toNat ∧
      ∀ e ∈ r.2, e.size = 0 ∨ e.addr = 1032 ∧ e.size = 8 ∧ e.isStore = false) : ∃ r s', returns "routine" [.int 0] memory r ∧
      Fetches I (always v) (entered I w) s' (last I (always v) (entered I w)).2 ∧
      (frame I).Ended false I.program memory (entered I w) s' (last I (always v) (entered I w)).2 r := by
  obtain ⟨rip, sp, kept, val, seen⟩ := h
  refine ⟨_, _, ⟨rfl, 0, rfl, rfl, rfl⟩, fetches, rip, sp, kept, .inr (congrArg _ val), fun b o => ?_, fun _ => rfl, fun e he => (seen e he).imp_right ?_⟩
  · rcases b with _ | _ | _ | b <;> rcases o with _ | o <;> simp [NistP.Edge.Mem.cell, memory]
  · rintro ⟨a, n, s⟩; exact ⟨.link, _, rfl, by rw [a]; exact Nat.le_refl _, by rw [a, n]; exact Nat.le_refl _, by simp [s]⟩

theorem not_fetched {O : Object} {w v} (x : O.a64 = false) (d : O.data = []) (len : (O.link choice).bytes.length ≤ 16) (some : 0 < (O.link choice).bytes.length)
    (zero : O.labels.getD 0 0 = 0) (h : let I := O.link choice; let s := entered I
      (runM I.fetch observer 9 (always 0) (s 0)).isNone = true ∧ (runM I.fetch observer 9 (always v) (s w)).isNone = true ∧
      ∀ a ∈ runs I (always 0) (s 0), ∀ b ∈ runs I (always v) (s w), a.1.rip = 256 → b.1.rip = 256 → a.2 ≠ b.2) : ¬FetchedOn O w v := fun ⟨_, k⟩ => by
  obtain ⟨_, hx, -, _, he, k, k'⟩ := k (by decide) ⟨_, rfl, 0, rfl, rfl, rfl⟩
  cases List.mem_singleton.1 hx; cases he
  have c := calls d len some zero 0
  have called (w) : (frame (O.link choice)).Calls false (O.link choice).program memory 0 [.int 0] (entered (O.link choice) w) :=
    ⟨c.loaded, c.low, c.apart, c.placed, c.data, c.holds, c.rip, fun i v e => by cases i <;> cases e; rfl, c.sp, c.link, c.mxcsr⟩
  have off (w a) (e : (frame (O.link choice)).spot false (O.link choice).program memory w = .some a) (wr : a.2.2 = true) :
      a.1 + a.2.1 ≤ (4096 : W).toNat ∨ (4096 : W).toNat + (O.link choice).bytes.length ≤ a.1 := by
    rcases spots d e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | exact .inl (by decide) | exact .inr (Nat.le_refl _) | cases wr
  obtain ⟨_, _, -, f, e, -⟩ := k (placed O x len) rfl (called 0) (inside _ len 0) off
  obtain ⟨_, _, -, f', e', -⟩ := k' (placed O x len) rfl (called w) (inside _ len 0) off
  exact h.2.2 _ (among h.1 f) _ (among h.2.1 f') e e' rfl

/-- `FetchedOn` with the trace `t`. -/
macro "fetched_with " t:term : tactic => `(tactic| exact ⟨$t, fun _ _ => ⟨_, .head _, .head _, 0, rfl,
  fun _ _ _ _ _ => returned (by decide +kernel), fun _ _ _ _ _ => returned (by decide +kernel)⟩⟩)

theorem twin : FetchedOn guessing 0 0 := by
  fetched_with fun _ _ _ _ _ => (last (guessing.link choice) (always 0) (entered (guessing.link choice) 0)).2

macro_rules | `(tactic| deny) => `(tactic| (refine fun k => k ?_; first
  | fetched_with fun s _ _ I _ _ => (last I (always 0) s).2
  | fetched_with fun u _ _ I _ _ => (last I u (entered I 0)).2))

theorem looks : ¬FetchedOn looking 1 0 := not_fetched rfl rfl (by decide) (by decide) rfl (by decide +kernel)
theorem guesses : ¬FetchedOn guessing 0 1 := not_fetched rfl rfl (by decide) (by decide) rfl (by decide +kernel)

/-! ## One choice of unspecified values in the text serves all runs -/

def shift : Instr := op .shl [.r 1 64, .imm 5]
/-- shl rcx, 5 in the text and shl rcx, `n` in the bytes -/
def shifting (n : Byte) : Program × Object := (⟨[shift], [], []⟩, ⟨false, [([0x48, 0xc1, 0xe1, n], [])], [0, 4], []⟩)
abbrev image (n : Byte) : Image := (shifting n).2.link choice
def before (n : Byte) : State := { start (image n) 0 with reg l := if l = 1 then 1 else 0 }

theorem shifted {env : Env} {u nx n} (k : env.code 4096 = some (shift, nx)) :
    ∃ s e, step env u (before n) = some (s, e) ∧ s.reg 1 = 32 ∧ s.reg Loc.of = u Loc.of ∧ s.rip = nx ∧ e.isStore = false :=
  ⟨_, _, by simp only [step, show (before n).rip = 4096 from rfl, k]; rfl, rfl, rfl, rfl, rfl⟩

/-- For a given final state, some value of OF leads elsewhere. -/
theorem evaded (s' tr) : ∃ u', Steps (textEnvOf [shift] (image 6)) u' (before 6) s' tr → (∀ e ∈ tr, Spares (image 6) 4096 e) →
    Fetches (image 6) (always 0) (before 6) s' [] := ⟨always (s'.reg Loc.of + 1), fun k _ => by
  cases k with
  | done => exact ⟨0, rfl⟩
  | step e k =>
    obtain ⟨_, _, e', -, o, r, -⟩ := shifted (env := textEnvOf [shift] (image 6)) (u := always (s'.reg Loc.of + 1) 0) (nx := 4100) (n := 6) rfl
    cases e.symm.trans e'
    cases k with
    | done => exact absurd o (by generalize s'.reg Loc.of = x; bv_omega)
    | step e => simp only [step, r, show (textEnvOf [shift] (image 6)).code 4100 = none from rfl] at e; cases e⟩

macro_rules | `(tactic| deny) => `(tactic| first
  | exact fun k => k fun _ => ⟨rfl, textEnvOf [shift] (image 6), fun i _ h => (by rcases i with _ | i <;> cases h; rfl), rfl, fun _ _ => [], nofun, fun _ => evaded⟩
  | fail)

theorem shifts_more : ¬(Executes (shifting 6) on [[right, image 6, (4096 : W), always 0, before 6]]) := fun h => by
  obtain ⟨-, env, ld, sy, Φ, -, k⟩ := h ⟨by decide, ⟨_, rfl⟩, nofun, fun k i l hk r => by
    obtain rfl : i = shift := List.mem_singleton.1 (List.mem_of_getElem? hk)
    rw [PQ.Bytes.row_plain rfl (by simp [shift, op]) r]; nofun⟩
  have c := ld 0 shift rfl
  rw [show env.sym (.code 0) = 4096 by rw [sy]; rfl] at c
  obtain ⟨u', k⟩ := k (inside _ (by decide) 0)
  obtain ⟨s, e, st, v, -, -, w⟩ := shifted (u := u' 0) (n := 6) c
  have f := k s [e] (.step st .done) fun _ he q => by cases List.mem_singleton.1 he; cases w.symm.trans q
  exact (by decide +kernel : ∀ r ∈ runs (image 6) (always 0) (before 6), r.1.reg 1 ≠ 32) _ (among (by decide +kernel) f) v

end Fetching
end PQ.Isolated.Guesses
