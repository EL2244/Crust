import Cost.Proof.Judge
/-! # A match on a tag

pick runs the code that a tag names. A proof names one code for each constructor, splits the cases, and applies the
rule of its judgement in each. -/
noncomputable section
namespace Cost
open Classical Common Val
open scoped ENNReal
variable {Q α : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {tag c : Code} {k m n : ℕ} {r : Rep α}

/-- The code at place k - i of the list, where tag gives k. -/
def pick (tag : Code) : List Code → ℕ → Code
  | [], _ => .num 0
  | c :: cs, i => .ite (.comp (.op .eq) (.pair tag (.num i))) c (pick tag cs (i + 1))
theorem bind_pure' (p : Run α) : p.bind .ret = p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem bind_assoc' {β γ : Type} (p : Run α) (f : α → Run β) (g : β → Run γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem run_pick (h : run E tag v = pure (num k, m)) : ∀ (cs : List Code) (i j : ℕ), i + j = k → cs[j]? = some c →
    ∃ d ≤ (j + 1) * (m + 3 * k.size + 6), run E (pick tag cs i) v = (run E c v).bind fun y => .ret (y.1, y.2 + d)
  | [], _, _, _, e => by simp at e
  | c' :: cs, i, j, hk, e => by
    have hi := Nat.size_le_size (show i ≤ k by omega)
    have step : run E (pick tag (c' :: cs) i) v = (if num (if num k = num i then 1 else 0) = num 0 then
        run E (pick tag cs (i + 1)) v else run E c' v).bind fun y =>
          .ret (y.1, m + (i.size + 1) + 1 + (k.size + 1 + (i.size + 1)) + 1 + y.2 + 1) := by
      simp only [pick, run, h]; rfl
    cases j with
    | zero =>
      obtain rfl : c' = c := by simpa using e
      obtain rfl : i = k := by omega
      refine ⟨m + 3 * i.size + 6, by omega, ?_⟩
      rw [step, if_neg (by simp)]
      exact congrArg _ (funext fun y => congrArg Prog.ret (Prod.ext rfl (by simp only; omega)))
    | succ j =>
      obtain ⟨d, hd, e'⟩ := run_pick h cs (i + 1) j (by omega) (by simpa using e)
      refine ⟨d + (m + 2 * i.size + k.size + 6), by rw [Nat.add_mul (j + 1)]; omega, ?_⟩
      rw [step, if_pos (by simp; omega), e', bind_assoc']
      exact congrArg _ (funext fun y => congrArg Prog.ret (Prod.ext rfl (by simp only; omega)))
theorem Ev.pick {e : α} {cs : List Code} (h : run E tag v = pure (num k, m)) (hc : cs[k]? = some c) (H : Ev E v e r c n) :
    Ev E v e r (pick tag cs 0) (n + (k + 1) * (m + 3 * k.size + 6)) := by
  obtain ⟨d, hd, e'⟩ := run_pick h cs 0 k (by omega) hc
  obtain ⟨w, j, h1, h2, h3⟩ := H.out
  exact ⟨w, j + d, by rw [e', h1]; rfl, h2, by omega⟩
instance : Sized (pick tag [] k) 1 := ⟨le_rfl⟩
instance {cs : List Code} {a b s : ℕ} [h : Sized tag a] [h' : Sized c b] [h'' : Sized (pick tag cs (k + 1)) s] :
    Sized (pick tag (c :: cs) k) (a + b + s + k.size + 5) :=
  ⟨by have := h.out; have := h'.out; have := h''.out; simp only [pick, Code.size] at *; omega⟩
/-- A family of codes of at most s bits each. -/
theorem size_pick {a s b : ℕ} (h : tag.size ≤ a) : ∀ (cs : List Code) (i : ℕ), (∀ c ∈ cs, c.size ≤ s) →
    (i + cs.length).size ≤ b → (pick tag cs i).size ≤ cs.length * (a + s + b + 5) + 1
  | [], _, _, _ => by simp [pick, Code.size]
  | c :: cs, i, hs, hb => by
    have h1 := size_pick (b := b) h cs (i + 1) (fun c hc => hs c (List.mem_cons_of_mem _ hc))
      (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hb)
    have h2 := hs c List.mem_cons_self
    have h3 := (Nat.size_le_size (Nat.le_add_right i (c :: cs).length)).trans hb
    rw [List.length_cons, Nat.add_mul, pick]
    simp only [Code.size]; omega
/-- The rule for any relation on runs, which gives those for Ex and St. -/
theorem Sim.pick {p : Prog Q R α} {P P' : α → Val × ℕ → ℕ → Prop} {cs : List Code} (h : run E tag v = pure (num k, m))
    (hc : cs[k]? = some c) (bind : ∀ f : Val × ℕ → Val × ℕ, (∀ a y g, P a y g → P' a (f y) g) →
      Sim δ J P' p ((run E c v).bind fun y => .ret (f y)))
    (H : ∀ a y g d, d ≤ (k + 1) * (m + 3 * k.size + 6) → P a y g → P' a (y.1, y.2 + d) g) :
    Sim δ J P' p (run E (Cost.pick tag cs 0) v) := by
  obtain ⟨d, hd, e⟩ := run_pick h cs 0 k (by omega) hc
  rw [e]; exact bind _ fun a y g => H a y g d hd
end Cost
