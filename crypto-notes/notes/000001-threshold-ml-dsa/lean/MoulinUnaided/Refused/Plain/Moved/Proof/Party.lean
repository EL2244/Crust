import MoulinUnaided.Statement.Scheme
import Common.Threshold.Proof.Simulate
/-! # A party notes a key only in a session whose task is fit -/
noncomputable section
namespace MoulinUnaided.Plain.Moved
open Common Common.Threshold Common.Channels Moulin Classical Function

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop}
/-- The results meet `P` if the answers meet `ok`. -/
def Under (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Under ok P (k b)
  | .ask x k => ∀ r, ok x r → Under ok P (k r)
theorem Under.bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (u : Under ok P p) (h : ∀ a, P a → Under ok P' (f a)) :
    Under ok P' (p >>= f) := by
  induction p with
  | ret a => exact h a u
  | draw d k ih => exact fun b => ih b (u b)
  | ask x k ih => exact fun r e => ih r (u r e)
theorem Under.all (p : Prog Q R α) : Under ok (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact fun r _ => ih r
theorem Under.seq {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Under ok P (f a)) : Under ok P (p >>= f) := (Under.all p).bind fun a _ => h a
theorem Under.via {P : α → Prop} {p : Prog Q R α} (u : Under ok P p) {g : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Under ok' (ok x) (g x)) :
    Under ok' P (p.via g) := by
  induction p with
  | ret a => exact u
  | draw d k ih => exact fun b => ih b (u b)
  | ask x k ih => exact (h x).bind fun r e => ih r (u r e)
theorem Under.serve {P : α → Prop} {I : σ → Prop} {p : Prog Q R α} (u : Under ok P p) {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (h : ∀ x s, I s → Under ok' (fun r => ok x r.1 ∧ I r.2) (g x s)) (s) (i : I s) : Under ok' (fun r => P r.1 ∧ I r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact ⟨u, i⟩
  | draw d k ih => exact fun b => ih b (u b) s i
  | ask x k ih => exact (h x s i).bind fun r e => ih r.1 (u r.1 e.1) r.2 e.2
theorem under_leaves {P : α → Prop} {p : Prog Q R α} : Under (fun _ _ => True) P p ↔ Leaves P p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' fun r => (forall_true_left _).trans (ih r)
end
/-- A fetch that gets an answer names a fit task. -/
def fits (bad : ℕ → Prop) : (x : (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds Val F) → Two (Two IdealSigner.Oracle.Answer Ask.Ans) (Act.Ans rounds) x → Prop
  | .inl (.inr (.fetch _ t _)), r => r.isSome → t.Fit bad
  | .inl (.inr (.name ..)), _ | .inl (.inl _), _ | .inr _, _ => True
variable {bad : ℕ → Prop}
/-- What a run must keep, where `aim n c` says that the run `n` was started toward the committee `c`. -/
def Keeps (bad : ℕ → Prop) (aim : Committee τ → Prop) : Run → Prop
  | .keying _ t _ => ∀ c, t = .keygen c → aim c ∧ Fit bad c
  | .joining _ t h listed => aim h.com ∧ (t.Fit bad → Fit bad h.com) ∧ (listed → Fit bad h.com)
  | _ => True
def Good (bad : ℕ → Prop) (aim : ℕ → Committee τ → Prop) (m : Machine) : Prop := ∀ n, ∀ r ∈ m.runs n, Keeps bad (aim n) r
variable {aim : ℕ → Committee τ → Prop} {i n : ℕ} {m : Machine}
/-- The state stays good, and a key is noted only toward a fit committee. -/
abbrev Ends (bad : ℕ → Prop) (aim : ℕ → Committee τ → Prop) (n : ℕ) : Machine.Result → Prop :=
  Under (fits bad) fun r => Good bad aim r.2 ∧ ∀ k, .key k ∈ r.1.2 → ∃ c, aim n c ∧ Fit bad c
theorem Good.set (h : Good bad aim m) {r} (k : ∀ x ∈ r, Keeps bad (aim n) x) : Good bad aim (m.set n r) := fun n' x e => by
  by_cases c : n' = n
  · subst c; exact k x (by simpa [Machine.set] using e)
  · exact h n' x (by simpa [Machine.set, update_of_ne c] using e)
theorem quiet (h : Good bad aim m) : Ends bad aim n m.quiet := ⟨h, nofun⟩
theorem given (h : Good bad aim m) {x k} (hk : Ends bad aim n k) : Ends bad aim n (m.given x k) :=
  .seq _ fun _ => by split_ifs; exacts [hk, quiet h]
theorem fetch {sid t new} {k : Option Machine → Machine.Result} (h₀ : Ends bad aim n (k none))
    (h : ∀ m', m'.runs = m.runs → t.Fit bad → Ends bad aim n (k (some m'))) : Ends bad aim n (m.fetch sid t new >>= k) := fun r fit => by
  cases r; exacts [h₀, h _ rfl (fit rfl)]
theorem Good.same (h : Good bad aim m) {m' : Machine} (e : m'.runs = m.runs) : Good bad aim m' := fun n => e ▸ h n
theorem keying (h : Good bad aim m) {sid t} (L) (k : ∀ c, t = .keygen c → aim n c ∧ Fit bad c) : Ends bad aim n (m.keying i n sid t L) := by
  have nx : Good bad aim (m.set n (Run.keying sid t L)) := h.set (by rintro _ ⟨⟩; exact k)
  have off : Good bad aim (m.set n none) := h.set nofun
  unfold Machine.keying; dsimp only
  split
  iterate 3 exact .seq _ fun _ => quiet nx
  · exact given h (quiet nx)
  · exact given h (.seq _ fun _ => .seq _ fun _ => .seq _ fun _ => ⟨nx, nofun⟩)
  · exact .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => quiet nx
  · split
    · refine given h (.seq _ fun _ => ?_)
      split_ifs
      exacts [⟨off.same rfl, fun _ _ => ⟨_, k _ rfl⟩⟩, quiet h]
    · exact given h (quiet off)
  · exact quiet h
theorem join (h : Good bad aim m) {sid t x listed} (L) (k : Keeps bad (aim n) (.joining sid t x listed)) :
    Ends bad aim n (m.join n sid t x listed L) := by
  unfold Machine.join
  split
  · exact given h (fetch (quiet h) fun m' e fit => .seq _ fun _ =>
      ⟨(h.same e).set (by rintro _ ⟨⟩; exact ⟨k.1, k.2.1, fun _ => k.2.1 fit⟩), nofun⟩)
  · refine given h (.seq _ fun _ => ?_)
    split_ifs
    exacts [⟨(h.set (r := none) nofun).same rfl, fun _ _ => ⟨_, k.1, k.2.2 rfl⟩⟩, quiet h]
  · exact quiet h
theorem batch (h : Good bad aim m) (sid t old x L) : Ends bad aim n (m.batch i n sid t old x L) := by
  have nx : Good bad aim (m.set n (Run.batch sid t old x L)) := h.set (by rintro _ ⟨⟩; trivial)
  unfold Machine.batch; dsimp only
  split
  · exact .seq _ fun _ => .seq _ fun _ => quiet nx
  · exact .seq _ fun _ => quiet nx
  · exact given h (quiet nx)
  · exact given h (quiet ((h.set (r := none) nofun).same rfl))
  · exact quiet h
attribute [local irreducible] pick digest assemble Attempt.openV
theorem online (h : Good bad aim m) (sid a msg c L) : Ends bad aim n (m.online i n sid a msg c L) := by
  have nx (c) : Good bad aim (m.set n (Run.online sid a msg c L)) := h.set (by rintro _ ⟨⟩; trivial)
  have off : Good bad aim (m.set n none) := h.set nofun
  unfold Machine.online
  cases m.loaded sid
  · exact quiet h
  refine .seq _ fun _ => ?_
  dsimp only
  split
  · exact .seq _ fun _ => .seq _ fun _ => ⟨nx _, by simp⟩
  · refine .seq _ fun _ => .seq _ fun _ => ?_
    split
    exacts [.seq _ fun _ => quiet (nx _), quiet off]
  · exact .seq _ fun _ => quiet (nx _)
  · exact .seq _ fun _ => quiet off
  · exact quiet h
theorem gather (h : Good bad aim m) (key msg k pub W Z) : Ends bad aim n (m.gather n key msg k pub W Z) := by
  refine .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => ?_
  split
  exacts [.seq _ fun _ => ⟨h.set nofun, by simp⟩, quiet h]
/-- The committee toward which a command starts a run. -/
def target : Command τ → Option (Committee τ) | .keygen c _ | .reshare _ c _ => some c | _ => none
theorem step (h : Good bad aim m) (x) (new : ∀ cmd, x = .inl cmd → ∀ c ∈ target cmd, aim n c) : Ends bad aim n (m.step i n x) := by
  rcases x with cmd | x
  · show Ends bad aim n (m.start i n cmd)
    unfold Machine.start
    split
    · exact fetch (quiet h) fun m' e fit => keying (h.same e) _ (by rintro _ ⟨⟩; exact ⟨new _ rfl _ rfl, fit⟩)
    · exact quiet (h.set (by rintro _ ⟨⟩; exact ⟨new _ rfl _ rfl, fun fit => fit.2.2.2, nofun⟩))
    · split_ifs
      exacts [fetch (quiet h) fun m' e _ => keying (h.same e) _ nofun, quiet h]
    · cases m.stored _
      exacts [quiet h, fetch (quiet h) fun m' e _ => batch (h.same e) ..]
    · split_ifs
      exacts [online (by exact h) .., quiet h]
    · exact quiet (h.set (by rintro _ ⟨⟩; trivial))
    · exact quiet h
  · unfold Machine.step; dsimp only
    split
    · rename_i e; exact keying h _ (h n _ e)
    · rename_i e; exact join h _ (h n _ e)
    exacts [batch h .., online h .., gather h _ _ _ _ _ _, quiet h]
end MoulinUnaided.Plain.Moved
