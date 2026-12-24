import RimeCapped.Proof.Front.LinkRel
import RimeCapped.Proof.Basics
/-! # Open, in the middle game and at the front -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β : Type} {A : Mat} {x : Pair}

theorem holds_mono (h1 : 0 ≤ ρ.η * ρ.V1) (h2 : 0 ≤ ρ.η * ρ.VB) (hP : 0 ≤ ρ.P) {b b' : Books ρ} {n n' : ℕ} (h : b.Holds n)
    (e : b'.charged = b.charged) (l : #b'.slots + n' ≤ #b.slots + n) : b'.Holds n' := by
  have l' : (#b'.slots + n' : ℝ) ≤ #b.slots + n := by exact_mod_cast l
  have r1 : 0 ≤ Books.reserve1 ρ := by unfold Books.reserve1; positivity
  have r2 : 0 ≤ Books.reserve2 ρ := by unfold Books.reserve2; positivity
  have en {m : ℕ} (v : Fin m → ℝ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun v => le_trans ?_ (h.1 v), fun v => le_trans ?_ (h.2 v)⟩ <;> rw [e]
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l' r1) (en v)) _
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l' r2) (en v)) _
theorem opened_succ (b : Books ρ) (m : ℕ) : (b.opened m).opened 1 = b.opened (m + 1) := by
  simp only [Books.opened, union_assoc, ← Nat.add_assoc, Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_succ _)]
variable (T : Table D) (f : Front.State D) {c : Core.State ρ}
theorem after_slots (h1 : 0 ≤ ρ.η * ρ.V1) (h2 : 0 ≤ ρ.η * ρ.VB) (hP : 0 ≤ ρ.P) {n : ℕ} (l : c.books.next + n ≤ ρ.Qa) (h : c.books.Holds n)
    (Φ : (Fin n → Unit) → World D → ℝ≥0∞) : after A x (each n fun _ => Front.core D .slot) (world T f c) Φ =
      Φ (fun _ => ()) (world T f { c with books := c.books.opened n }) := by
  have keep (j : Fin n) (s : Core.State ρ) (e : s = { c with books := c.books.opened j }) :
      { s with books := s.books.opened 1 } = { c with books := c.books.opened (j + 1) } := by subst e; simp only [opened_succ]
  have zero : c = { c with books := c.books.opened 0 } := by simp [Books.opened]
  rw [after_each _ (fun _ => pure ()) (fun _ _ => ()) (fun _ _ s => { s with books := s.books.opened 1 })
    (fun m s => s = { c with books := c.books.opened m }) f (fun j s e T Φ => ?_) (fun j s _ => keep j s) zero, each_pure, mean_run_pure,
    folds_inv (fun m s => s = { c with books := c.books.opened m }) keep zero]
  have : s.books.MayOpen := by
    have := j.2
    subst e
    refine ⟨by simp only [Books.opened]; omega, holds_mono h1 h2 hP h rfl ?_⟩
    have := card_union_le c.books.slots (Ico c.books.next (c.books.next + j))
    simp only [Nat.card_Ico, Books.opened] at this ⊢; omega
  rw [after_core, mean_run_pure]
  simp only [world, Core.answer, this, if_true, mean_lawWith_pure]
theorem mean_each_pair {n : ℕ} (p : PMF α) (q : PMF β) (g : (Fin n → α × β) → ℝ≥0∞) :
    mean (each n fun _ => p.bind fun a => q.map (a, ·)) g =
      mean (each n fun _ => p) fun u => mean (each n fun _ => q) fun v => g fun j => (u j, v j) := by
  induction n with
  | zero => simp only [each_zero, mean_pure']; exact congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [mean_each_succ, mean_bind, mean_map, ih]
    refine congrArg _ (funext fun a => (mean_comm _ _ _).trans (congrArg _ (funext fun u => congrArg _ (funext fun b => ?_))))
    exact congrArg _ (funext fun v => congrArg g (funext fun j => Fin.cases rfl (fun _ => rfl) j))
/-- The core's draws for one session. -/
theorem after_draws {n : ℕ} (ℓ : Fin n → ℕ) (base : Fin n → Option ρ.Low) (hk : c.key.isSome) (l : c.books.att + n ≤ ρ.Qa)
    (hℓ : ∀ j, ℓ j ∈ c.books.slots) (F : (Fin n → Pair) → (Fin n → ρ.Keys) → ℝ≥0∞) (Φ : (Fin n → Option (ρ.Low × ρ.Keys)) → World D → ℝ≥0∞)
    (h : ∀ y keys att, (∀ j : Fin n, att (c.books.att + j) = some ⟨ℓ j, base j, keys j, y j, .drawn⟩) →
      (∀ m, m < c.books.att ∨ c.books.att + n ≤ m → att m = c.attempts m) →
      F y keys ≤ Φ (fun j => some (low (idx A (y j)), keys j)) (world T f { c with books := c.books.drawn n, attempts := att })) :
    mean (each n fun _ => D.laws.nonce A) (fun y => mean (unif (Fin n → ρ.Keys)) (F y)) ≤
      after A x (each n fun j => Front.core D (.draw (ℓ j) (base j))) (world T f c) Φ := by
  let I (m : ℕ) (s : Core.State ρ) : Prop := s = { c with books := c.books.drawn m, attempts := s.attempts }
  let g (j : Fin n) (v : Pair × ρ.Keys) (s : Core.State ρ) : Core.State ρ :=
    { s with books := s.books.drawn 1, attempts := update s.attempts s.books.att (some ⟨ℓ j, base j, v.2, v.1, .drawn⟩) }
  have keep (j : Fin n) (s : Core.State ρ) (v) (e : I j s) : I (j + 1) (g j v s) := by
    simp only [I, g] at e ⊢; rw [e]; simp only [Books.drawn, Nat.add_assoc]
  rw [after_each _ (fun _ => sample ((D.laws.nonce A).bind fun y => (unif ρ.Keys).map (y, ·))) (fun _ v => some (low (idx A v.1), v.2)) g I f
    (fun j s e T Φ => ?_) keep (s := c) rfl, mean_run_samples, mean_each_pair, unif_pi]
  · refine mean_mono _ fun y _ => mean_mono _ fun keys _ => ?_
    have a := folds_attempts (b := c.books.att) (g := fun j => g j (y j, keys j)) (new := fun j => some ⟨ℓ j, base j, keys j, y j, .drawn⟩) I
      (fun j s => keep j s _) (fun j s e => by simp only [g]; rw [e]; rfl) (s := c) rfl
    rw [folds_inv I (fun j s => keep j s _) (s := c) rfl]
    exact h y keys _ a.1 a.2
  · have : s.key.isSome ∧ s.books.MayDraw (ℓ j) := by
      have := j.2
      rw [e]; exact ⟨hk, by simp only [Books.drawn]; omega, hℓ j⟩
    rw [after_core, mean_run_sample]
    simp only [world, Core.answer, this, and_self, if_true, mean_lawWith_sample_seq, mean_lawWith_pure, mean_bind, mean_map]
    rfl
theorem after_writes {n : ℕ} (z : Fin n → Cell ρ) (v : ∀ j, (z j).Ans D) (Φ : (Fin n → Unit) → World D → ℝ≥0∞) :
    after A x (each n fun j => Front.write D (z j) (v j)) (world T f c) Φ =
      Φ (fun _ => ()) (world (puts n (fun j => cell (z j)) v T) f c) := by
  induction n generalizing T with
  | zero => exact (after_pure _ _ _).trans (congrArg (Φ · _) (Subsingleton.elim _ _))
  | succ n ih => simp only [each_succ, after_bind, after_write, ih, after_pure]; exact congrArg (Φ · _) (Subsingleton.elim _ _)

theorem Mirrors.each {n : ℕ} {c : Fin n → Front.Code D α} {d : Fin n → Code D α} (h : ∀ j, Mirrors A x (c j) (d j)) :
    Mirrors A x (each n c) (each n d) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .pure _
theorem after_books (Φ : Books ρ → World D → ℝ≥0∞) : after A x (Front.core D .books) (world T f c) Φ = Φ c.books (world T f c) :=
  (after_core _ _ _).trans (mean_pure _ _)

variable {t : St ρ} {f}
theorem open_sim (hn : 1 ≤ ρ.ns) (hK : ρ.ns ≤ ρ.K) (h1 : 0 ≤ ρ.η * ρ.V1) (h2 : 0 ≤ ρ.η * ρ.VB) (hP : 0 ≤ ρ.P) (i : Fin ρ.T) (a : Rho × Mat)
    (x : Pair) (L : Tied t f c) (T : Table D) (h : ℕ) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) :
    Sim a.2 x (Mid.answer D i a x (.open h list S) (t, T)) (Front.answer D i a (.open h list S)) (world T f c) Moved := by
  refine take_sim hn L T h 1 _ _ (fun k sh g hk hs hst hg => ?_) (fun k hk hs => ?_)
  swap
  · have m := L.recs h k hk
    rcases e : f.sessions.getD h none with _ | sh <;> rw [e] at m <;> cases hl : t.log k <;> rw [hl] at m <;> try rfl
    · exact m.elim
    · exact absurd m.1 (hs sh e)
  have m := L.recs h k hk
  rw [hs] at m
  cases hl : t.log k <;> rw [hl] at m <;> try exact absurd (hst.symm.trans m.1) (by decide)
  swap; · exact m.elim
  obtain ⟨-, rfl, rfl, rfl⟩ := m
  intro F Φ hF
  simp only [hg, Option.elim_some, Option.elim_none, «open», after_obind, after_lift, after_test, after_fresh, after_oget, after_odiscard,
    after_need, after_opure, Option.map_some]
  rw [after_books, L.books]
  split_ifs with q
  swap; · rw [mean_pure']; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨-, q1, q2⟩ := q
  have nx := L.next
  rw [Mirrors.look, mean_bind']
  refine mean_mono _ fun r _ => ?_
  rw [mean_bind']
  refine mean_mono _ fun sd _ => ?_
  rw [after_slots _ _ h1 h2 hP (by rw [L.books]; omega) (L.books ▸ q2)]
  simp only [mean_bind', mean_pure']
  refine after_draws _ _ _ _ (L.key' ▸ L.keyed (by simp [hg])) (by simpa [Books.opened, L.books] using q1) (fun j => ?_) _ _ fun y keys att a1 a2 => ?_
  · have := Nat.mod_lt j.val hn
    simp only [Books.opened, L.books, mem_union, mem_Ico]; omega
  simp only [every_some, Option.elim_some, after_write]
  have tied : Tied (opened i a t r.2 k g sh.cm sh.cm' sh.sent list S r.1 sd y keys).1 { f with sessions := f.sessions.set h (some { sh with
      stage := 2, first := t.books.next, start := t.books.att, list := list, S := S, seeds := Option.map (fun o l => (o l).1)
        (Front.found i sd fun l x p => Table.low r.2 g l x = some ((list l).1, some p)) }) }
      { c with books := (c.books.opened ρ.ns).drawn ρ.K, attempts := att } := by
    simp only [Books.opened, L.books] at a1 a2
    refine L.set hn hk (L.far_new h) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by rw [L.books]; rfl) ⟨le_self_add, le_self_add, fun ℓ l m => ?_⟩
      (Nat.add_le_add nx hK) L.aimed L.flagged a2 ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, a1⟩ ?_
    · exact (mem_union.1 m).resolve_right fun z => (mem_Ico.1 z).1.not_gt l
    · rintro _ ⟨⟩; exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => rfl⟩
  refine (hF _ _ _ (.inr ⟨sd, _, _, _, rfl, rfl, rfl, tied⟩)).trans_eq ?_
  simp only [opened]
  show _ = after a.2 x (each ρ.K fun j => (Option.map (fun o l => (o l).1) (Front.found i sd fun l x p =>
    Table.low r.2 g l x = some ((list l).1, some p))).elim (pure ()) fun sds => Front.write D (.order r.1 sds j) (keys j)) _ fun _ s => Φ (some
      (sd, { sh with
        stage := 2, first := t.books.next, start := t.books.att, list := list, S := S, seeds := Option.map (fun o l => (o l).1)
          (Front.found i sd fun l x p => Table.low r.2 g l x = some ((list l).1, some p)) })) s
  generalize (Front.found i sd fun l x p => Table.low r.2 g l x = some ((list l).1, some p)) = others
  rcases others with _ | o
  · exact ((Mirrors.each fun _ => Mirrors.pure ()) _ _ _ _).trans (by rw [each_pure, mean_run_pure]; rfl) |>.symm
  · simp only [Option.map_some, Option.elim_some]
    rw [after_writes _ _ (fun j => .order r.1 (fun l => (o l).1) j) keys]; rfl
end RimeCapped.Mid
