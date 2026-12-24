import Witness.Isolated.Search
import Witness.Claims.Bytes
import Proof.Routine.Extract
/-!
# The function that gives the trace on machine code is chosen before the call

Each call alone satisfies the statement, and the two together do not.
-/
namespace PQ.Isolated.Padding
open Isa Isa.Core Isa.X86 Isa.Link Bytes.Controls

/-- The state and the trace after `k` steps on the word `n`. -/
def after (I : Image) (k n : Nat) : State × List Event := (runM I.fetch observer k none' (start I n)).getD (start I n, [])

theorem fetches {I k n} (h : (runM I.fetch observer k none' (start I n)).isSome = true) : Fetches I none' (start I n) (after I k n).1 (after I k n).2 :=
  ⟨k, by obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 h; rw [after, e]; rfl⟩

/-- No run on the word 0 to the address `a` has the trace of one on the word 1. -/
theorem apart {I s s' t} (a : W) (k : Fetches I none' (start I 0) s t) (k' : Fetches I none' (start I 1) s' t) (e : s.rip = a) (e' : s'.rip = a)
    (h : ([0, 1].all (fun n => (runM I.fetch observer 9 none' (start I n)).isNone) &&
      (ends I 0).all fun x => (ends I 1).all fun y => x.1 != a || y.1 != a || x.2.2.2 != y.2.2.2) = true) : False := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at h
  simpa [e, e'] using h.2 _ (ends_mem h.1.1 k) _ (ends_mem h.1.2 k')

/-! ## A routine that branches on its argument -/

abbrev branch : Image := branching.link choice

abbrev FetchedAt (n : Nat) : Prop := Build.Fetched ⟨false, [text], ⟨[], []⟩⟩ [(text, branching)] returns (fun _ _ _ => 0) on
  [["routine", [.int n], memory, branch, (4096 : W), frame branch, start branch n, none']]

theorem fetched_once {n k} (h : let r := after branch k n
      (runM branch.fetch observer k none' (start branch n)).isSome = true ∧ r.1.rip = 256 ∧ r.1.reg 4 = 1040 ∧
      (∀ l ∈ (Frame.abi false).saved ++ (Frame.abi false).fixed, r.1.reg l = (start branch n).reg l) ∧ n = (r.1.reg 0).toNat ∧
      ∀ e ∈ r.2, e.size = 0 ∨ e.addr = 1032 ∧ e.size = 8 ∧ e.isStore = false) : FetchedAt n := by
  obtain ⟨run, rip, sp, kept, v, seen⟩ := h
  refine ⟨fun _ _ _ _ _ => (after branch k n).2, fun _ _ => ⟨_, .head _, .head _, 0, rfl, fun _ _ _ _ _ =>
    ⟨_, _, ⟨rfl, n, rfl, rfl, rfl⟩, fetches run, rip, sp, kept, .inr (congrArg _ v), fun b o => ?_, fun _ => rfl, fun e he => (seen e he).imp_right ?_⟩⟩⟩
  · rcases b with _ | _ | _ | b <;> rcases o with _ | o <;> simp [NistP.Edge.Mem.cell, memory]
  · rintro ⟨a, n, s⟩; exact ⟨.link, _, rfl, by rw [a]; exact Nat.le_refl _, by rw [a, n]; exact Nat.le_refl _, by simp [s]⟩

theorem fetched_each : FetchedAt 0 ∧ FetchedAt 1 := ⟨fetched_once (k := 5) (by decide +kernel), fetched_once (k := 6) (by decide +kernel)⟩

/-! ## A no-op that the zero flag skips -/

abbrev skip : Image := skipping.link choice
/-- The state after the first instruction of the text, and its event. -/
def moved (n : Nat) : State := ⟨fun l => if l = 0 then (start skip n).reg 7 else (start skip n).reg l, (start skip n).mem, 4102⟩
def event : Event := ⟨4096, 0, 0, false, []⟩

abbrev PaddedAt (env : Env) (n : Nat) : Prop :=
  ∃ Φ : List Event → W → List Event, (∀ tr r, ∀ e ∈ Φ tr r, e ∈ tr ∨ e.size = 0 ∧ e.leaks = []) ∧ ∃ u', Steps env u' (start skip n) (moved n) [event] →
    (∀ e ∈ [event], Spares skip 4096 e) → Fetches skip none' (start skip n) (moved n) (Φ [event] (moved n).rip)

theorem padded_once {env n k} (h : (runM skip.fetch observer k none' (start skip n)).isSome = true ∧ ∀ e ∈ (after skip k n).2, e.size = 0 ∧ e.leaks = [])
    (s : (after skip k n).1 = moved n) : PaddedAt env n :=
  ⟨fun _ _ => (after skip k n).2, fun _ _ e he => .inr (h.2 e he), none', fun _ _ => s ▸ fetches h.1⟩

theorem padded_each {env} : PaddedAt env 0 ∧ PaddedAt env 1 :=
  ⟨padded_once (k := 3) (by decide +kernel) (by kernel_rfl), padded_once (k := 2) (by decide +kernel) (by kernel_rfl)⟩

theorem loaded : Loaded (textEnvOf text.code skip) text := fun i _ h => by
  rcases i with _ | _ | _ | i <;> cases h <;> rfl

macro_rules | `(tactic| deny) => `(tactic| first
  | exact fun k => k fetched_each
  | exact fun k => k fun _ => ⟨rfl, _, loaded, rfl, fun _ => padded_each.1, fun _ => padded_each.2⟩
  | fail)

theorem branches : ¬(Build.Fetched ⟨false, [text], ⟨[], []⟩⟩ [(text, branching)] returns (fun _ _ _ => 0) on
    [["routine", [.int 0], memory, branch, (4096 : W), frame branch, start branch 0, none'],
     ["routine", [.int 1], memory, branch, (4096 : W), frame branch, start branch 1, none']]) := fun ⟨_, k, k'⟩ => by
  obtain ⟨_, hx, -, _, he, h⟩ := k (by decide) ⟨_, rfl, 0, rfl, rfl, rfl⟩
  obtain ⟨_, hx', -, _, he', h'⟩ := k' (by decide) ⟨_, rfl, 1, rfl, rfl, rfl⟩
  cases List.mem_singleton.1 hx; cases he; cases List.mem_singleton.1 hx'; cases he'
  have off (w a) (e : (frame branch).spot false branch.program memory w = some a) (wr : a.2.2 = true) :
      a.1 + a.2.1 ≤ (4096 : W).toNat ∨ (4096 : W).toNat + branch.bytes.length ≤ a.1 := by
    rcases spots rfl e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | exact .inl (by decide) | exact .inr (Nat.le_refl _) | cases wr
  obtain ⟨_, _, -, f, e, -⟩ := h (placed _ rfl (by decide)) rfl (calls rfl (by decide) (by decide) rfl 0) (inside _ (by decide) 0) off
  obtain ⟨_, _, -, f', e', -⟩ := h' (placed _ rfl (by decide)) rfl (calls rfl (by decide) (by decide) rfl 1) (inside _ (by decide) 1) off
  exact apart 256 f f' e e' (by decide +kernel)

theorem skips : ¬(Executes (text, skipping) on
    [[right, skip, (4096 : W), none', start skip 0, moved 0, [event]], [right, skip, (4096 : W), none', start skip 1, moved 1, [event]]]) := fun h => by
  obtain ⟨-, env, ld, sy, Φ, -, k, k'⟩ := h (placed _ rfl (by decide))
  have c := ld 0 move rfl
  rw [show env.sym (.code 0) = 4096 by rw [sy]; rfl, sy] at c
  obtain ⟨_, k⟩ := k (inside _ (by decide) 0)
  obtain ⟨_, k'⟩ := k' (inside _ (by decide) 1)
  have spares : ∀ e ∈ [event], Spares skip 4096 e := fun e he q => by cases List.mem_singleton.1 he; cases q
  exact apart 4102 (k (.step (Bytes.Controls.moved c) .done) spares) (k' (.step (Bytes.Controls.moved c) .done) spares) rfl rfl (by decide +kernel)

end PQ.Isolated.Padding
