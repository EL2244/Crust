import Block.Plain.Statement
import Block.Proof.Core.Local
/-! # A party notes a key only in a session that the resource has named -/
noncomputable section
namespace Block.Plain
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical Function
open MoulinTracked.Signer (Kit)
set_option linter.unusedSectionVars false
variable [kit : Kit] (bad : ℕ → Prop) {α β : Type}

/-- The results meet `P` if each fetch that gets an answer names a fit task. -/
def Under (P : α → Prop) : Party α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Under P (k b)
  | .ask (.inl (.inr (.fetch _ t _))) k => ∀ r, (r.isSome → t.Fit bad) → Under P (k r)
  | .ask (.inl (.inr (.name ..))) k | .ask (.inl (.inr (.join _))) k | .ask (.inl (.inr (.coin _))) k | .ask (.inl (.inl _)) k
  | .ask (.inr _) k => ∀ r, Under P (k r)
variable {bad}
theorem Under.seq {P : β → Prop} (p : Party α) {f : α → Party β} (h : ∀ a, Under bad P (f a)) : Under bad P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact ih
  | ask x k ih => rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact ih | exact fun r _ => ih r
/-- What a run must keep, where `aim n c` says that the run `n` was started toward the committee `c`. -/
def Keeps (bad : ℕ → Prop) (aim : Committee τ → Prop) : Run → Prop
  | .keying _ t _ => ∀ c, t = .keygen c → aim c ∧ Fit bad c
  | .joining _ t h listed => aim h.com ∧ (t.Fit bad → Fit bad h.com) ∧ (listed → Fit bad h.com)
  | _ => True
def Good (bad : ℕ → Prop) (aim : ℕ → Committee τ → Prop) (m : Machine) : Prop := ∀ n, ∀ r ∈ m.runs n, Keeps bad (aim n) r
variable {aim : ℕ → Committee τ → Prop} {i n : ℕ} {m : Machine}
/-- The state stays good, and a key is noted only toward a fit committee. -/
abbrev Ends (bad : ℕ → Prop) (aim : ℕ → Committee τ → Prop) (n : ℕ) : Machine.Result → Prop :=
  Under bad fun r => Good bad aim r.2 ∧ ∀ k, .key k ∈ r.1.2 → ∃ c, aim n c ∧ Fit bad c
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
theorem gather (h : Good bad aim m) (key msg pub W Z) : Ends bad aim n (m.gather n key msg pub W Z) := by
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
    · split_ifs
      exacts [.seq _ fun _ => ⟨h, by simp⟩, quiet h]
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
    exacts [batch h .., online h .., gather h _ _ _ _ _, quiet h]
end Block.Plain
