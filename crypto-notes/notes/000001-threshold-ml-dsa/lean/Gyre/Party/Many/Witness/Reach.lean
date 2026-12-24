import Gyre.Party.Many.Witness.Cast
import Gyre.Party.Witness.HonestWin
/-! # The states that a list of moves reaches, the adversary that makes these moves, and single moves -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical
open Gyre.Engine (Setup)
open Gyre.Party.Witness (mem_pure mem_of_eq)
open Gyre.Party.Bridge (parsed)

/-! ## Scripts -/
section
variable {p : Setup} {α : Type}
/-- The program that makes the moves `l`, reads no reply, and goes on as `k`. -/
def plays (l : List (Move p)) (k : Prog (Move p) Move.Reply α) : Prog (Move p) Move.Reply α := l.foldr (fun x k => .ask x fun _ => k) k
/-- The adversary that makes the moves `l` and returns `out`. -/
def script (l : List (Move p)) (out : Bytes × Bytes × Sig) : Adversary p := fun _ => plays l (.ret out)
def Short : Move p → Prop | .deliver _ b => b.length < 2 ^ 62 | _ => True
theorem plays_calls (o : Move p → Bool) (a : α) : ∀ (l : List (Move p)) n, l.length ≤ n → (plays l (.ret a)).Calls o n
  | [], _, _ => trivial
  | x :: l, n, h => by
    have : (o x).toNat ≤ 1 := Bool.toNat_le _
    rw [List.length_cons] at h
    exact ⟨by omega, fun _ => plays_calls o a l _ (by omega)⟩
theorem plays_frames {v : Bytes → ℕ} {B : ℕ} (hv : ∀ b, b.length < 2 ^ 62 → v b ≤ B) (a : α) (l : List (Move p)) :
    ∀ n, (∀ x ∈ l, Short x) → l.length * B ≤ n → Frames v (plays l (.ret a)) n := by
  induction l with
  | nil => exact fun _ _ _ => trivial
  | cons x l ih =>
    intro n s h
    rw [List.length_cons, Nat.succ_mul] at h
    replace ih (m) := ih m fun y hy => s y (List.mem_cons_of_mem _ hy)
    have := s x List.mem_cons_self
    cases x
    case deliver => have := hv _ this; exact ⟨by omega, fun _ => ih _ (by omega)⟩
    all_goals exact fun _ => ih _ (by omega)
theorem parsed_le : ∀ n b, parsed n b ≤ n
  | 0, _ => by simp [parsed]
  | _ + 1, [] => by simp [parsed]
  | n + 1, _ :: _ => by
    rw [parsed]; split
    · omega
    · rw [add_comm]; exact Nat.succ_le_succ (parsed_le ..)
theorem script_bounded {l : List (Move p)} (s : ∀ x ∈ l, Short x) (h : l.length ≤ 2 ^ 30) (out) :
    Bounded (script l out) (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) := fun _ =>
  ⟨plays_calls _ _ _ _ (by omega), plays_calls _ _ _ _ (by omega), plays_frames (B := 2 ^ 62) (fun _ _ => by omega) _ _ _ s (by omega),
    plays_frames (B := 2 ^ 62) (fun b _ => (parsed_le ..).trans (by omega)) _ _ _ s (by omega)⟩
end

/-! ## Reached states -/
variable (w : Cast) (wide : Bool) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
abbrev Cast.St := State w.p Member Share
/-- A state with nothing erased or approved, and no move toward an unfit committee. -/
abbrev Cast.st (seeds : List (Fin w.p.N × Bytes)) (procs : List (Proc w.p Member)) (disk : List (Entry w.p Share)) : w.St :=
  ⟨seeds, procs, disk, [], [], []⟩
abbrev Cast.answer (x : Move w.p) (s : w.St) : Prog Empty (fun _ => Unit) (x.Reply × w.St) :=
  Many.answer w.κ w.K w.ids w.g (machine w.O H E Ends w.dec) w.links wide x s
/-- The moves can lead to the state, on the draws of the cast. -/
inductive Reach : List (Move w.p) → w.St → Prop
  | start : Reach [] (w.st [] [] [])
  | move {l s} (x : Move w.p) (y : x.Reply × w.St) : Reach l s → Short x → y ∈ (Env.closed.law (w.answer wide H E Ends x s)).support →
      Reach (l ++ [x]) y.2
/-- At most `n` moves can lead to the state. -/
def Played (n : ℕ) (s : w.St) : Prop := ∃ l, l.length ≤ n ∧ Reach w wide H E Ends l s
/-- The chance that the draws are those of the cast, and that the output and the last state meet `φ`. -/
def odds (𝒜 : Adversary w.p) (φ : Bytes × Bytes × Sig → w.St → Prop) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin w.p.N → Seed)); let links ← sample (unif (Fin w.K → Seed))
  let r ← (𝒜 (keys w.κ ids)).serve (answer w.κ w.K ids g (machine (oracles w.κ g) H E Ends w.dec) links wide) (w.st [] [] [])
  pure ((g, ids, links) = (w.g, w.ids, w.links) ∧ φ r.1 r.2)
variable {w wide H E Ends} {l : List (Move w.p)} {s : w.St} {n : ℕ}
theorem Reach.short (h : Reach w wide H E Ends l s) : ∀ x ∈ l, Short x := by
  induction h with
  | start => nofun
  | move x y _ s _ ih => exact fun z hz => (List.mem_append.1 hz).elim (ih z) fun e => List.mem_singleton.1 e ▸ s
theorem Reach.led (h : Reach w wide H E Ends l s) {α : Type} : ∀ (k : Prog (Move w.p) Move.Reply α) r,
    r ∈ (lawWith (fun x u => Env.closed.law (w.answer wide H E Ends x u)) k s).support →
    r ∈ (lawWith (fun x u => Env.closed.law (w.answer wide H E Ends x u)) (plays l k) (w.st [] [] [])).support := by
  induction h with
  | start => exact fun _ _ h => h
  | move x y _ _ hy ih =>
    intro k r h
    rw [plays, List.foldr_append]
    exact ih (.ask x fun _ => k) r ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, h⟩)
theorem pr_pos {c : Prog Empty (fun _ => Unit) Prop} {P : Prop} (h : P ∈ (Env.closed.law c).support) (hP : P) : 0 < Env.closed.Pr c :=
  ENNReal.toReal_pos (eq_true hP ▸ h) (PMF.apply_ne_top _ _)
/-- A test after the moves passes with a positive chance if it can pass in the reached state. -/
theorem Reach.pos (h : Reach w wide H E Ends l s) (out)
    {k : Table → (Fin w.p.N → Seed) → (Fin w.K → Seed) → (Bytes × Bytes × Sig) × w.St → Prog Empty (fun _ => Unit) Prop} {P : Prop}
    (hk : P ∈ (Env.closed.law (k w.g w.ids w.links (out, s))).support) (hP : P) : 0 < Env.closed.Pr (do
      let g ← sample (unif Table); let ids ← sample (unif (Fin w.p.N → Seed)); let links ← sample (unif (Fin w.K → Seed))
      let r ← (script l out (keys w.κ ids)).serve (answer w.κ w.K ids g (machine (oracles w.κ g) H E Ends w.dec) links wide) (w.st [] [] [])
      k g ids links r) := by
  refine pr_pos ?_ hP
  simp only [Env.law_sample_seq, Seeds.closed_bind, PMF.mem_support_bind_iff]
  exact ⟨w.g, PMF.mem_support_uniformOfFintype _, w.ids, PMF.mem_support_uniformOfFintype _, w.links, PMF.mem_support_uniformOfFintype _,
    (out, s), (Seeds.closed_serve ..).symm ▸ h.led _ _ ((PMF.mem_support_pure_iff ..).2 rfl), hk⟩
theorem Reach.odds_pos (h : Reach w wide H E Ends l s) {out φ} (hφ : φ out s) : 0 < odds w wide H E Ends (script l out) φ :=
  h.pos out (k := fun g ids links r => pure ((g, ids, links) = (w.g, w.ids, w.links) ∧ φ r.1 r.2)) (mem_pure _) ⟨rfl, hφ⟩
theorem Played.mono (h : Played w wide H E Ends n s) {m} (e : n ≤ m) : Played w wide H E Ends m s := h.imp fun _ x => ⟨x.1.trans e, x.2⟩
theorem Played.move (h : Played w wide H E Ends n s) {x : Move w.p} {s'} {r : x.Reply}
    (hy : (r, s') ∈ (Env.closed.law (w.answer wide H E Ends x s)).support) (t : Short x) : Played w wide H E Ends (n + 1) s' :=
  let ⟨l, a, b⟩ := h; ⟨l ++ [x], by simpa using a, .move x (r, s') b t hy⟩

/-! ## Single moves -/
variable {seeds : List (Fin w.p.N × Bytes)} {procs : List (Proc w.p Member)} {disk : List (Entry w.p Share)}
theorem held_eq (a : ℕ) : (w.st seeds procs disk).held a = disk.find? (·.slot = a) := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 disk, List.find?_map]
  simp [State.held, Function.comp_def]
theorem of_eq {β : Type} {a b : β} (e : a = b) : b ∈ (Env.closed.law (pure a : Prog Empty (fun _ => Unit) β)).support := e ▸ mem_pure _
theorem can_link {j c} {old : Option Committee} (hj : j ∉ w.p.C) (form : Formed w.p c) (key : (identity w.κ w.ids j []).vk ∈ c.keys)
    (par : c.parent = old.elim (zeros 64) (·.name w.O)) (ho : ∀ o ∈ old, Formed w.p o ∧ o.Valid w.O) (new : (j, c.purpose w.O) ∉ seeds)
    (room : seeds.length < w.K) : ∃ r, (r, w.st (seeds ++ [(j, c.purpose w.O)]) procs disk) ∈
      (Env.closed.law (w.answer wide H E Ends (.link j c old) (w.st seeds procs disk))).support := by
  simp only [Cast.answer, answer]
  rw [if_pos ⟨hj, form, key, par, ho, List.idxOf?_eq_none_iff.2 new, room⟩]
  exact ⟨_, mem_of_eq _ 0 rfl⟩
theorem can_join {j c job a x z} {held : Option (Entry w.p Share)} (slot : seeds.idxOf? (j, c.purpose w.O) = some a)
    (hh : disk.find? (·.slot = a) = held) (task : Job.task c wide (held.map (·.held.sharing)) job = x) (room : procs.length < w.p.procs)
    (form : Formed w.p c) (next : ∀ d ∈ x.target, Formed w.p d ∧ Fit w.κ w.ids d)
    (name : job.name = held.map (·.held.sharing.name))
    (e : join w.O (identity w.κ w.ids j []) x (place w.κ w.ids j c) (w.link a) (held.map (·.held)) (List.ofFn (0 : Seed)) = some z) :
    ∃ r, (r, w.st seeds (procs ++ [⟨j, a, c, job, z.1⟩]) disk) ∈
      (Env.closed.law (w.answer wide H E Ends (.join j c job) (w.st seeds procs disk))).support := by
  subst task
  simp only [Cast.answer, answer, State.slot, slot, Option.elim_some, held_eq, hh, machine]
  rw [if_pos ⟨room, form, fun d hd => (next d hd).1, name⟩]
  refine ⟨pure z.2, mem_of_eq _ 0 ?_⟩
  erw [e, Option.elim_some, if_neg fun ⟨_, _, d, hd, _, no⟩ => no (next d hd).2]
  rfl
theorem can_deliver {x : Proc w.p Member} (hx : procs[n]? = some x) {b : Bytes} (short : b.length < 2 ^ 62) {y}
    (hy : (x.member.step w.O H E Ends (some (identity w.κ w.ids x.party [])) b).2 = y)
    (free : y.stored.isSome → ∀ h ∈ disk, h.slot ≠ x.slot ∧ h.party ≠ x.party) :
    ∃ r, (r, w.st seeds (procs.set n { x with member := { y with stored := none } })
        (disk ++ y.stored.toList.map fun h => ⟨x.party, x.slot, h.1, x.record, h.1.sharing.name, Fit w.κ w.ids x.record⟩)) ∈
      (Env.closed.law (w.answer wide H E Ends (.deliver n b) (w.st seeds procs disk))).support := by
  simp only [Cast.answer, answer, machine]
  rw [if_neg (by simpa using short)]
  erw [hx]
  simp only [Option.elim_some, held_eq, hy, Member.takeShare]
  cases e : y.stored with
  | none => exact ⟨(x.member.step w.O H E Ends (some (identity w.κ w.ids x.party [])) b).1, of_eq (by simp; exact List.append_nil _)⟩
  | some h =>
    have := free (by simp [e])
    have no : disk.find? (·.slot = x.slot) = none := List.find?_eq_none.2 fun k hk => by simpa using (this k hk).1
    have fresh : ¬ (w.st seeds procs disk).had (·.sharing) x.party h.1.sharing.name := fun ⟨k, hk, a, _⟩ => (this k hk).2 a
    exact ⟨pure h.2, of_eq (by simp [no, Option.filter, fresh]; rfl)⟩
theorem can_receive {j c old next a y} {b : Bytes} (slot : seeds.idxOf? (j, Committee.purpose w.O next) = some a) (free : ∀ h ∈ disk, h.slot ≠ a)
    (len : 128 ≤ b.length ∧ b.length < 2 ^ 62) (form : Formed w.p c ∧ Formed w.p next) (fit : Fit w.κ w.ids c) (ends : Ends old.rho)
    (fresh : ∀ h ∈ disk, h.party = j → h.held.sharing.name ≠ (made w.O (b.take 64) (cut b 64 64) old.rho old.t).name)
    (e : receive w.O w.dec (identity w.κ w.ids j (List.ofFn (0 : Seed))) ((Job.reshare old.name next 0).task c wide (some old)) (place w.κ w.ids j next)
      (w.link a) none b = .ok y) : let k := disk.find? (·.held.sharing = old)
    ∃ r, (r, w.st seeds procs (disk ++ [⟨j, a, y.1, next, k.elim old.name (·.root), k.elim True (·.fit) ∧ Fit w.κ w.ids next⟩])) ∈
      (Env.closed.law (w.answer wide H E Ends (.receive j c old next b 0) (w.st seeds procs disk))).support := by
  have no : disk.find? (·.slot = a) = none := List.find?_eq_none.2 fun k hk => by simpa using free k hk
  simp only [Cast.answer, answer, State.slot, slot, Option.elim_some, held_eq, no, machine, Option.map_none]
  rw [if_pos ⟨len.2, len.1, form.1, form.2, fit, ends, fun ⟨k, hk, u, v⟩ => fresh k hk u v⟩]
  refine ⟨pure y.2, mem_of_eq _ 0 ?_⟩
  erw [e]
  rfl
theorem receive_ok {O dec me x j link held b y old next} (h₁ : x.sharing = some old) (h₂ : x.target = some next)
    (e : receive O dec me x j link held b = .ok y) : y.1.sharing = made O (b.take 64) (cut b 64 64) old.rho old.t ∧
      y.1.committee = next.name O ∧ y.1.party = j := by
  unfold receive at e
  simp only [bind, Except.bind, h₁, h₂] at e
  repeat' split at e
  all_goals cases e
  simp_all
end Gyre.Party.Many.Witness
