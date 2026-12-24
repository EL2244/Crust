import Sylvanite.Spec.Passwords.AccountInd
import Sylvanite.Proof.Math.Passwords.BridgeDefs
import Sylvanite.Witness.Passwords.HardenRun
import Sylvanite.Proof.Math.Passwords.ToolsRun
import Sylvanite.Proof.Math.Ind.Swap
/-! Weakened web servers, a toy OPRF, and rules for runs of the swap game. -/
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Ind Recover

/-- What stands for `renew`. -/
class Renews where
  run : ∀ {K St SK}, (Bytes → Option Shape) → Web K → Renewal → Act K St SK (Next St)
@[reducible] def Renews.shipped : Renews := ⟨renew⟩

section
variable {K St SK : Type} (shape : Bytes → Option Shape) (B : Web K → Web.Ask → Act K St SK (Next St))
  (Z : Web K → Except Why Bytes → Job St → Act K St SK (Next St))

/-- `step` with `B` for `begin`, `Z` for `resume` and `N` for `renew`. -/
def stepWith [N : Renews] (i : face.In) (a : Acct St) (s : Shared K) : Hon K St SK (Out × Acct St × Shared K) := do
  let (c, d, k, e) := i
  let decoy ← s.decoy.elim (Comp.ask (R := Call.Ans) (.rand 32)) pure
  if k < s.count then return (none, a, { s with decoy := some decoy })
  let (b, n) := (a.book, a.book.notes)
  let s := { s with decoy := some decoy, count := k + 1 }
  let note (a : Acct St) (l : List Entry) := { a with book.log := l.map (k, ·) ++ a.book.log }
  let run (a : Acct St) (g : ℕ) (r : Ref) (door : Door) (v : ℕ) (p : Web K → Act K St SK (Next St)) :
      Hon K St SK (Out × Acct St × Shared K) := do
    let .ok w ← ({ c with decoy }.web s.keys).run | pure (none, a, s)
    (fun o => (some (Next.seen door o.1, o.2.written, o.2.stored), match o.1 with
      | .ok (.send _ j) => { a with jobs := Function.update a.jobs g (a.jobs g ++ [some (j, r, door, v)]) }
      | .ok (.passed x) => if door = .moves then note { a with renewal := some x } [.pass v r x.handle.isSome] else a
      | _ => if o.2.stored then note { a with record := o.2.records a.name } [.store g] else a, s)) <$>
      (p w).run { d with records := fun x => if x = a.name then a.record else none, written := [], stored := false }
  let sets (a : Acct St) (l : List Entry) (r : Ref) :=
    run (note a (l ++ .offer r :: if n.era = none then [.era] else [])) (n.era.getD k) r .seen 0
  let tests (r : Ref) (door : Door) (q : Web.Ask) :=
    let a := if door = .moves then note a [.offer r] else a
    match n.record with
    | none => run (note a (if n.unknown = none then [.unknown] else [])) (n.unknown.getD k) r door 0 (B · q)
    | some (v, g) => run a g r door v (B · q)
  let idle : Hon K St SK (Out × Acct St × Shared K) := pure (none, a, s)
  if !n.named then
    match e with
    | .named x =>
      if x ∈ s.names ∨ 2 ^ 20 ≤ x.length then idle else
      pure (none, note { a with name := x } [.named], { s with names := x :: s.names })
    | _ => idle
  else match e with
    | .named _ => idle
    | .enrol r => (b.read r).elim idle fun pw => sets a [] r (B · (.enrol a.name pw))
    | .check r door => (b.read r).elim idle fun pw => tests r door (.check a.name pw)
    | .change r r' => (b.read r).elim idle fun pw => (b.read r').elim idle fun new => tests r' .moves (.change a.name pw new)
    | .renew =>
      a.renewal.elim idle fun x => n.next.elim idle fun r => sets { a with renewal := none } [.renewed] r (N.run shape · x)
    | .answer g j x =>
      (a.jobs g)[j]?.join.elim idle fun (job, r, door, v) =>
        run { a with jobs := Function.update a.jobs g ((a.jobs g).set j none) } g r door v fun w => Z w x job
    | .lose => pure (none, note { a with record := none } [.lose], s)

theorem stepWith_same : stepWith (N := .shipped) (SK := SK) (St := St) (K := K) shape (begin shape) (fun _ => resume) = step shape := rfl
end

def shape : Bytes → Option Shape := fun _ => some ⟨true, 0, 0, 0⟩

abbrev Begin := ∀ {K St SK}, Web K → Web.Ask → Act K St SK (Next St)
abbrev Resume := ∀ {K St SK}, Web K → Except Why Bytes → Job St → Act K St SK (Next St)

/-- The accounts with another machine and the same leakage. -/
noncomputable def weak [Renews] (B : Begin) (Z : Resume) : Clients leakage := { clients shape with step := stepWith shape B Z }

variable (f : Bytes → Block) {M : Model Bytes H}

/-- A fixed hash function, fair coins, and an OPRF whose requests are empty. -/
noncomputable def low : Low M Empty (fun _ => Unit) Unit
  | .block s, c => pure (f s, c)
  | .rand n, c => (·, c) <$> Comp.coin (bytes n)
  | .hard .., c => pure ([], c)
  | .oprf (.validate ..), c => pure (some 0, c)
  | .oprf (.blind ..), c => pure (some ([], 0), c)
  | .oprf (.finalize ..), c => pure (some [], c)
  | .oprf .gen, c => pure (none, c)
  | .oprf (.corrupt _), c => pure ([], c)
  | .oprf (.evaluate ..), c => pure (none, c)

def P : ∀ q : Call ℕ ℕ ℕ, q.Ans → Prop
  | .block s, r => r = f s
  | .rand n, r => r.length = n
  | .hard .., r => r = []
  | .oprf (.validate ..), r => r = some 0
  | .oprf (.blind ..), r => r = some ([], 0)
  | .oprf (.finalize ..), r => r = some []
  | _, _ => True

theorem base : Base (P f) f fun _ _ _ => [] := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem lowered {α} {Φ : α → Prop} {p : Hon ℕ ℕ ℕ α} (h : Always (P f) Φ p) (c) :
    (p.sim (low (M := M) f) c).All (Φ ·.1) := by
  induction h generalizing c with
  | pure a h => exact .pure _ h
  | sample p _ _ ih => exact .sample p _ fun b e => ih b e c
  | query q k _ ih =>
    refine Comp.All.bind (Φ := fun o => P f q o.1) ?_ fun o h => ih _ h _
    rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _)
    case rand => exact .map (.coin fun _ h => mem_bytes.1 h)
    all_goals exact .pure _ (by first | rfl | trivial)

theorem calm {α} {Φ : α → Prop} {p : Hon ℕ ℕ ℕ α} (h : Always (P f) Φ p) :
    Always (P f) (fun o => ∃ a, o = (some a, []) ∧ Φ a) (faulty p []) := by
  induction h with
  | pure a h => exact .pure _ ⟨a, rfl, h⟩
  | sample p _ _ ih => exact .sample p _ ih
  | query q k _ ih => rcases q with _ | _ | _ | _ <;> exact .query _ _ ih

theorem party_ok {α} {Φ : α → Prop} {p : Party ℕ ℕ ℕ α} (h : Ok (P f) p Φ) {d : Desk} (e : d.faults = []) :
    Always (P f) (fun o => ∃ a, o = (.ok a, d) ∧ Φ a) (party p d) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := d
  cases e
  refine Always.bind (calm f h) ?_
  rintro _ ⟨_, rfl, a, rfl, x⟩
  exact .pure _ ⟨a, rfl, x⟩

def web (d k : Bytes) : Web ℕ := ⟨[], (k, 0), [], costs, d⟩

theorem start_ok (d a x) {k : Bytes} (hk : k.length < 256) {r : Record} (e : r.kref = k) (h : r.handle.length = 32) :
    Ok (P f) (start shape (web d k) a x r 1) fun o => o.1.take 32 = r.handle ∧ o.2 = ⟨a, x, tagOf r.handle, r, [(0, 0)]⟩ := by
  refine .step (.need (a := 0) (by simp [web, e])) (.step (.lift (tag_of h))
    (.step (.lift (put8_eq_ok.2 ⟨e ▸ hk, rfl⟩)) ?_))
  simp only [List.replicate, List.mapM_cons, List.mapM_nil]
  refine .step (a := [(put32 [], 0, 0)]) (.step (a := (put32 [], 0, 0)) ?_ (.step (.pure rfl) (.pure rfl)))
    (.pure ⟨by rw [List.append_assoc, List.take_left' h], rfl⟩)
  refine .step (.need rfl) ((Ok.call _).bind fun r x => ?_)
  cases (x : r = _)
  exact .step (.need rfl) (.pure rfl)

/-- The state of the real game: the accounts, the shared part and the counters. -/
abbrev T := (ℕ → Acct ℕ) × Shared ℕ × Cnt Unit
abbrev Λ := leakage.shown Unit
variable [Renews] (B : Begin) (Z : Resume)
noncomputable def real : ∀ q : Obs Λ, T → M.Adv Empty (fun _ => Unit) (q.Ans × T) :=
  ((weak B Z).machine (low (M := M) f)).real (Λ := Λ) fun m h s => (weak B Z).leak m h.1 s
/-- Every result of the swap game with bit `b`, from the windows `s` and the state `t`, satisfies `Φ`. -/
def Goes {α} (b : Bool) (A : M.Adv (Swap Λ) Swap.Ans α) (s : Windows Λ) (t : T) (Φ : α → Prop) : Prop :=
  (wrap (real f B Z) (wrap (Ind.hidden b) A s) t).All (Φ ·.1.1)

variable {f B Z} {α : Type} {b : Bool} {s : Windows Λ} {a : ℕ → Acct ℕ} {h : Shared ℕ} {c : Cnt Unit} {Φ : α → Prop}

theorem Goes.step {n n' m i} {k : _ → M.Adv (Swap Λ) Swap.Ans α} {Ψ} (r : route b s n m = some n')
    (ad : leakage.admits m i ((a n').book.shows m)) (run : Always (P f) Ψ (stepWith shape B Z i (a n') h))
    (next : ∀ o l c, Ψ o → Goes f B Z b (k (some (some (o.1, l), none))) s (Function.update a n' o.2.1, o.2.2, c) Φ) :
    Goes f B Z b (Model.call (RG := Swap.Ans) (.obs (.step n m i)) >>= k) s (a, h, c) Φ := by
  unfold Goes
  rw [wrap_bind, wrap_call, wrap_bind]
  simp only [Ind.hidden, r, Option.elim]
  erw [wrap_map, wrap_call]
  simp only [real, Machine.real]
  erw [if_pos ad]
  erw [bind_map_left, bind_map_left, bind_map_left]
  refine (lowered f run _).bind fun o x => ?_
  dsimp only
  rw [if_neg (by simp)]
  exact next o.1 o.2.leaks o.2 x

theorem Goes.load {x} {k : _ → M.Adv (Swap Λ) Swap.Ans α}
    (next : ∀ o c, Goes f B Z b (k o) s (a, { h with keys := h.keys ++ [(x.2, 0)] }, c) Φ) :
    Goes f B Z b (Model.call (RG := Swap.Ans) (.obs (.ask x)) >>= k) s (a, h, c) Φ := next _ _

open Classical in
theorem Goes.hide {w} {k : _ → M.Adv (Swap Λ) Swap.Ans α} (e : (a 0).book.shows w = (a 1).book.shows w)
    (next : Goes f B Z b (k true) (fun n => if n ∈ [0, 1] then some (w, [0, 1], Equiv.swap 0 1) else none) (a, h, c) Φ) :
    Goes f B Z b (Model.call (RG := Swap.Ans) (.hide w [0, 1] (Equiv.swap 0 1)) >>= k) (fun _ => none) (a, h, c) Φ := by
  unfold Goes
  rw [wrap_bind, wrap_call, wrap_bind]
  simp only [Ind.hidden]
  rw [if_pos ⟨trivial, fun _ _ => trivial, fun n x => Equiv.swap_apply_of_ne_of_ne (by simp_all) (by simp_all)⟩]
  erw [wrap_map, wrap_level (l := fun n => (a n).book.shows w) (fun _ => rfl) (P := True) (by simp [e])]
  simpa [Goes] using next

/-! ### Steps -/

def desk : Desk := { rate := ⟨1, 1⟩, now := 0, ledger := List.replicate 4 (some 0), get := .works, swap := .works, faults := [] }
def cfg (k : ℕ) : Cfg := ⟨[], k, [], costs, []⟩
def keys : List (Key ℕ) := [([1], 0), ([2], 0)]
/-- The handle of a name without a record. -/
def dec (f : Bytes → Block) (d n : Bytes) : Bytes := hashF f 32 "decoy handle" [d, n]
def on (a : Acct ℕ) : Desk := { desk with records := fun x => if x = a.name then a.record else none }
def sent (o : Out) : Bytes := match o with | some (.ok (.send m), _) => m.take 32 | _ => []

omit [Renews] in
theorem web_eq {d : Bytes} (l : d.length = 32) : (∀ k ∈ [0, 1], ({ cfg k with decoy := d }.web keys : Party ℕ ℕ ℕ _).run =
    pure (.ok (web d [.ofNat 8 (k + 1)]))) := by
  have : costs.ok = true := by decide
  simp [Cfg.web, cfg, l, this, keys, check, need, web]; constructor <;> rfl

omit [Renews] in
theorem closed_ok (d n pw) {k : Bytes} (hk : k.length < 256) : Ok (P f) (verify shape (web d k) n pw none)
    fun o => o.1.take 32 = dec f d n := by
  refine .step ((base f).hash ..) (.step (.pure rfl) (.step ((base f).hash ..) ?_))
  exact (start_ok f d n _ hk (r := (web d k).blank _) rfl (length_hashF _ (by decide) ..)).bind fun _ x => .pure x.1

structure Is (x : Acct ℕ) (n : Bytes) (log : List (ℕ × Entry)) (r : Option Bytes) (js : List (Option (Job ℕ × Ref × Door × ℕ))) : Prop where
  name : x.name = n
  book : x.book = ⟨[], log⟩
  record : x.record = r
  jobs : x.jobs 6 = js

theorem named_run {n} (h₁ : n ∉ h.names) (h₂ : n.length < 2 ^ 20) : Always (P f)
    (fun o => Is o.2.1 n [(h.count, .named)] none [] ∧ ∃ d : Bytes, (h.decoy.elim (d.length = 32) (· = d)) ∧
      o.2.2 = { h with decoy := some d, names := n :: h.names, count := h.count + 1 })
    (stepWith shape B Z (cfg 0, desk, h.count, .named n) {} h) := by
  have e : ¬(n ∈ h.names ∨ 2 ^ 20 ≤ n.length) := by simp [h₁]; omega
  refine Always.bind (Φ := fun d : Bytes => h.decoy.elim (d.length = 32) (· = d)) ?_ fun d x => ?_
  · cases h.decoy
    exacts [.query _ _ fun r x => .pure _ x, .pure _ rfl]
  · simp only [e, lt_irrefl, if_false]
    exact .pure _ ⟨⟨rfl, rfl, rfl, rfl⟩, d, x, rfl⟩

def sh (d : Bytes) (n : ℕ) : Shared ℕ := ⟨some d, keys, [[1], [0]], n⟩

def Sends (P : Bytes → Job ℕ → Prop) (r : Except Why (Next ℕ) × Desk) : Prop := ∃ m j, r.1 = .ok (.send m j) ∧ P (m.take 32) j
def Kept (x : Acct ℕ) (r : Except Why (Next ℕ) × Desk) : Prop := ∃ k h e : Bytes, h.length = 32 ∧ e.length = num(64 + digestBytes) ∧
  r.1 = .ok (.done k) ∧ r.2.stored = true ∧ r.2.records x.name = some (recOf [1] h e)

variable {d : Bytes} (l : d.length = 32) {x : Acct ℕ} {n : Bytes} {R : Bytes → Job ℕ → Prop}
include l

omit l [Renews] in
theorem added {β} {js : ℕ → List β} {u v} (j : js 6 = u) : Function.update js 6 (js 6 ++ v) 6 = u ++ v := by simp [j]

/-- The log of an account that was named at step `p` and found unknown at step `q`. -/
def log₁ (p q : ℕ) : List (ℕ × Entry) := [(q, .unknown), (p, .named)]
def log₂ (p q : ℕ) : List (ℕ × Entry) := (6, .offer (.inr [])) :: (6, .era) :: log₁ p q
def log₃ (p q : ℕ) : List (ℕ × Entry) := (7, .store 6) :: log₂ p q

theorem first_run {p q} (hq : q ≠ 6) (i : Is x n [(p, .named)] none [])
    (run : Always (P f) (Sends R) ((B (web d [1]) (.check x.name [])).run (on x))) :
    Always (P f) (fun o => (∃ j, R (sent o.1) j) ∧ Is o.2.1 n (log₁ p q) none [] ∧ o.2.2 = sh d (q + 1))
      (stepWith shape B Z (cfg 0, desk, q, .check (.inr []) .seen) x (sh d q)) := by
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, j⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l 0 (by simp)]
  refine run.bind ?_
  rintro ⟨_, _⟩ ⟨m, y, ⟨⟩, z⟩
  exact .pure _ ⟨⟨y, z⟩, ⟨rfl, rfl, rfl, (Function.update_of_ne hq.symm ..).trans j⟩, rfl⟩

theorem enrol_run {p q} (i : Is x n (log₁ p q) none [])
    (run : Always (P f) (Sends R) ((B (web d [1]) (.enrol x.name [])).run (on x))) :
    Always (P f) (fun o => ∃ j, R (sent o.1) j ∧ Is o.2.1 n (log₂ p q) none [some (j, .inr [], .seen, 0)] ∧ o.2.2 = sh d 7)
      (stepWith shape B Z (cfg 0, desk, 6, .enrol (.inr [])) x (sh d 6)) := by
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, j⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l 0 (by simp)]
  refine run.bind ?_
  rintro ⟨_, _⟩ ⟨m, y, ⟨⟩, z⟩
  exact .pure _ ⟨y, z, ⟨rfl, rfl, rfl, added j⟩, rfl⟩

theorem store_run {p q j} (i : Is x n (log₂ p q) none [some (j, .inr [], .seen, 0)])
    (run : Always (P f) (Kept x) ((Z (web d [1]) (.ok []) j).run (on x))) :
    Always (P f) (fun o => ∃ h e : Bytes, h.length = 32 ∧ e.length = num(64 + digestBytes) ∧
      Is o.2.1 n (log₃ p q) (some (recOf [1] h e)) [none] ∧ o.2.2 = sh d 8)
      (stepWith shape B Z (cfg 0, desk, 7, .answer 6 0 (.ok [])) x (sh d 7)) := by
  obtain ⟨_, _, _, _, js⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, (j : js 6 = _)⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l 0 (by simp), j]
  refine run.bind ?_
  rintro ⟨_, u⟩ ⟨k, h, e, lh, le, ⟨⟩, (z : u.stored = true), y⟩
  refine .pure _ ⟨h, e, lh, le, ?_, rfl⟩
  simp only [z, if_true]
  exact ⟨rfl, rfl, y, Function.update_self 6 _ js⟩

theorem check_run {p q r k} (hk : k ∈ [0, 1]) (i : Is x n (log₃ p q) r [none])
    (run : Always (P f) (Sends R) ((B (web d [.ofNat 8 (k + 1)]) (.check x.name [])).run (on x))) :
    Always (P f) (fun o => ∃ j, R (sent o.1) j ∧ Is o.2.1 n (log₃ p q) r [none, some (j, .inr [], .seen, 7)] ∧ o.2.2 = sh d 9)
      (stepWith shape B Z (cfg k, desk, 8, .check (.inr []) .seen) x (sh d 8)) := by
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, j⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l k hk]
  refine run.bind ?_
  rintro ⟨_, _⟩ ⟨m, y, ⟨⟩, z⟩
  exact .pure _ ⟨y, z, ⟨rfl, rfl, rfl, added j⟩, rfl⟩

theorem error_run {p q r j e} (i : Is x n (log₃ p q) r [none, some (j, .inr [], .seen, 7)])
    (run : Always (P f) (Sends R) ((Z (web d [1]) (.error e) j).run (on x))) :
    Always (P f) (fun o => ∃ j, R (sent o.1) j) (stepWith shape B Z (cfg 0, desk, 9, .answer 6 1 (.error e)) x (sh d 9)) := by
  obtain ⟨_, _, _, _, js⟩ := x
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, (j : js 6 = _)⟩ := i
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq l 0 (by simp), j]
  refine run.bind ?_
  rintro ⟨_, _⟩ ⟨m, y, ⟨⟩, z⟩
  exact .pure _ ⟨y, z⟩

end Sylvanite.Pw.Account.Wit
