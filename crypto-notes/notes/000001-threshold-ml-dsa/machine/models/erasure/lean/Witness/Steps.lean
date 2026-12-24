import LcModel
/-! What single steps change and when they can be taken, so that the model has no fewer runs than the text. -/
set_option linter.unusedSectionVars false
namespace Lc.Ex
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable (S : Setting H D K R) (o : Opts) (s : St H D K R)

/-- The memory of a host: batches, runs and approvals. -/
def memory (s : St H D K R) (h : H) := (s.batch h, s.nal h, s.apN h, s.oal h, s.apO h)

/-- Ending runs, storing a key file and a crash touch the memory of their own host alone. -/
theorem local_steps {h x : H} (ne : x ≠ h) (c : D) (q : R) :
    memory (endOn S s h c) x = memory s x ∧ memory (endAgain S o s h c) x = memory s x ∧ memory (endToward S o s h c) x = memory s x ∧
    memory (putFile S o s h q) x = memory s x ∧ memory (crashH s h) x = memory s x ∧ memory (eff S o s (.endOnly h c q)) x = memory s x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [memory, endOn, endAgain, endToward, putFile, crashH, eff, Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (funext y; simp [up2, ne])

/-- A crash leaves no memory and no step of retiring or giving up. -/
theorem crash_clears (h : H) : memory (crashH s h) h = (fun _ => none, fun _ => false, fun _ => false, fun _ => false, fun _ => false) ∧
    ∀ c, (crashH s h).rpc h c = 0 ∧ (crashH s h).gpc h c = 0 := by
  simp [memory, crashH]

/-- Ending on c ends all that has c as its new or old description, and leaves the rest. -/
theorem ends_on (h : H) (c : D) (r : R) : let t := endOn S s h c
    t.batch h c = none ∧ (∀ d, d ≠ c → t.batch h d = s.batch h d) ∧
    (t.nal h r = (s.nal h r && S.tgt r != c)) ∧ (t.apN h r = (s.apN h r && S.tgt r != c)) ∧
    (t.oal h r = (s.oal h r && sd S r != some c)) ∧ (t.apO h r = (s.apO h r && sd S r != some c)) := by
  simp only [endOn, up2]; grind

/-- The second ending is the first under rEnd and nothing otherwise. A give-up also ends the old side's runs toward c. -/
theorem ends_again (h : H) (c : D) (r : R) :
    memory (endAgain S o s h c) h = memory (if o.rEnd then endOn S s h c else s) h ∧
    (S.tgt r = c → (endToward S o s h c).oal h r = false ∧ (endToward S o s h c).apO h r = false) ∧
    (S.tgt r ≠ c → o.gEnd = false → (endToward S o s h c).oal h r = s.oal h r ∧ (endToward S o s h c).apO h r = s.apO h r) := by
  refine ⟨?_, by simp +contextual [endToward], by simp +contextual [endToward]⟩
  cases e : o.rEnd <;> simp only [memory, endAgain, endOn, e, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext y <;> simp [up2]

/-- A key file ends no run of another key. -/
theorem other_keys (h : H) (q r : R) (ne : S.key r ≠ S.key q) : let t := putFile S o s h q
    t.nal h r = s.nal h r ∧ t.apN h r = s.apN h r ∧ t.oal h r = s.oal h r := by
  simp [putFile, ne]

/-- Beside a share of another key, a key file ends on c all of its own key, and leaves the rest. -/
theorem ends_only (h : H) (c d : D) (q r : R) : let t := eff S o s (.endOnly h c q); let k := S.key r == S.key q
    (t.batch h d = if d = c ∧ keyIs S (s.batch h d) (S.key q) then none else s.batch h d) ∧
    (t.nal h r = (s.nal h r && !(S.tgt r == c && k))) ∧ (t.apN h r = (s.apN h r && !(S.tgt r == c && k))) ∧
    (t.oal h r = (s.oal h r && !(sd S r == some c && k))) ∧ (t.apO h r = (s.apO h r && !(sd S r == some c && k))) := by
  simp only [eff]; grind

/-- A disk that loses a share leaves an empty slot, and excuses its own host for this share alone. -/
theorem loses (h x : H) (c : D) (r : R) : let t := eff S o s (.lose h c)
    t.share h c = none ∧ t.dmg h c = false ∧ (t.lost x r = (s.lost x r || (x == h && s.share h c == some r))) := by
  simp only [eff, up2]; grind

/-- A live run or an approval of a resharing, or a live key generation from the write on, is enough to start retiring. A party that may
mark may also report with no mark. -/
theorem may_step (h : H) (r : R) :
    (S.src r ≠ none → s.nal h r = true ∨ s.apN h r = true → holdsFor S s h (S.tgt r) (S.key r)) ∧
    (s.nal h r = true → s.npc h r = 3 → holdsFor S s h (S.tgt r) (S.key r)) ∧
    (guard S o s (.mark h r) → guard S o s (.reportOnly h r)) := by
  refine ⟨fun a b => .inr ⟨r, rfl, by simp [a, b]⟩, fun a b => .inr ⟨r, rfl, by simp [a, b]⟩, by simp +contextual [guard]⟩

end Lc.Ex
