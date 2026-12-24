import Cost.Proof.StepCase
import Moulin.Counted.PhiKept
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace Cost.Chain
open Classical Function Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {E : Library} {δ : ℝ≥0∞} {v : Val} {c : Code} {m g ρ a b : ℕ}

variable {b₀ j : ℕ}
variable {m₁ m₂ m₃ n i : ℕ}
instance : Sized (.num true.toNat) 2 := ⟨le_rfl⟩
instance : Sized (.num false.toNat) 1 := ⟨le_rfl⟩

section
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {r : Rep α} {r' : Rep β} {c' c'' : Code} {n' n'' : ℕ}
theorem Ex.next {p : Prog Q R α} {k : α → Prog Q R β} (h : Ex E δ J v p r c n) (h' : ∀ a w, r a w → Ex E δ J (pair v w) (k a) r' c' n') :
    Ex E δ J v (p >>= k) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.bind (f := fun _ => r') (h := h) (h' := fun z => h' z.a z.w z.ok)
theorem Ex.some {o : Option α} {p : Prog Q R β} (h : Ev E v o (maybe r) c n) (h' : o = none → Ex E δ J v p r' c' n')
    (h'' : ∀ a w, o = Option.some a → r a w → Ex E δ J (pair v w) p r' c'' n'') : Ex E δ J v p r' (orElse c c'' c') (n + max n' n'' + 11) := by
  cases o with
  | none => exact Ex.caseOption (α := α) (o := none) (r := never) (fun _ => p) (h.as fun _ => id) (h' rfl) fun z => z.ok.elim
  | some a =>
    obtain ⟨w, j, e, q, q'⟩ := h.out
    refine ⟨?_⟩
    rw [run, run]
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run E c v) _) _)
    rw [e]
    change Sim _ _ _ _ (Prog.bind (Prog.bind (if w = num 0 then _ else _) _) _)
    rw [if_neg (by rintro rfl; exact absurd q.1 (by simp [Val.fst]))]
    refine ((((h'' a w.snd rfl q.2).out.right' _).right' _).right _ ?_)
    rintro b _ g' ⟨_, ⟨y, ⟨h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨h1, by simp only; omega⟩
theorem Ex.when {P : Prop} {d : Decidable P} {p : P → Prog Q R β} {p' : ¬ P → Prog Q R β} (h : Ev E v P (sized b) c n)
    (h' : ∀ e, Ex E δ J v (p e) r' c' n') (h'' : ∀ e, Ex E δ J v (p' e) r' c'' n'') :
    Ex E δ J v (@dite _ P d p p') r' (.ite c c' c'') (n + max n' n'' + 1) :=
  Ex.dite (f := fun _ => r') (f' := fun _ => r') (h := h) (h' := fun e => h' e.down) (h'' := fun e => h'' e.down)
theorem Ex.if {P : Prop} {d : Decidable P} {p p' : Prog Q R β} (h : Ev E v P (sized b) c n)
    (h' : P → Ex E δ J v p r' c' n') (h'' : ¬ P → Ex E δ J v p' r' c'' n'') :
    Ex E δ J v (@ite _ P d p p') r' (.ite c c' c'') (n + max n' n'' + 1) := Ex.when (p := fun _ => p) (p' := fun _ => p') h h' h''
theorem Ex.gain {x : α} {p : Prog Q R β} (h : Ev E v x r c n) (h' : ∀ w, r x w → Ex E δ J (pair v w) p r' c' n') :
    Ex E δ J v p r' (.comp c' (.pair .id c)) (n + n' + 3) := by
  obtain ⟨w, j, e, q, q'⟩ := h.out
  exact ((h' w q).after (k := 1 + j + 1) (by rw [run, e]; rfl)).mono (fun _ _ => id) (by omega)
theorem Ex.done {a : α} (h : Ev E v a r c n) : Ex E δ J v (pure a) r c n := Ex.pure (h := h)
end
end Cost.Chain
