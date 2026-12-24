import Gyre.Engine.Proof.ProgressTrail
import Gyre.Engine.Proof.StrongFed
/-! # The trail after the lock of a signing batch -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Witness Strong
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

theorem finish_shape (A t) (s1 : Vec 5 Fq) (r : Ready Fq) (mu) : ∃ o₁ o₂ : List Fq, o₁.length = 308 ∧ o₂.length = 2816 ∧
    ((finish H A t s1 r mu).run = ([o₁, o₂], none) ∨ ∃ o₃ σ, o₃.length = 640 ∧ (finish H A t s1 r mu).run = ([o₁, o₂, o₃], some σ)) := by
  have one {γ : Type} (b : ℕ) (v : ℕ → Fq) (k : (ℕ → Fq) → Circ Fq γ) : ∃ o : List Fq, o.length = b ∧
      (opens 0 0 b v >>= k).run = (o :: (k (o.getD · 0)).run.1, (k (o.getD · 0)).run.2) :=
    ⟨(List.range b).map v, by simp, rfl⟩
  unfold finish
  obtain ⟨o₁, l₁, e₁⟩ := one 308 (pack 5 16 (r.e - 1)) _
  rw [e₁]
  dsimp only
  obtain ⟨o₂, l₂, e₂⟩ := one 2816 _ _
  rw [e₂]
  refine ⟨o₁, o₂, l₁, l₂, ?_⟩
  dsimp only
  split
  · obtain ⟨o₃, l₃, e₃⟩ := one 640 _ _
    rw [e₃]; exact .inr ⟨o₃, _, l₃, rfl⟩
  · exact .inl rfl
theorem publicPart_of (name : Name p) (s1 : Vec 5 Fq) (r : Ready Fq) (m : Bytes) : publicPart H E name (gyre.pub r, m) =
    (finish H (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m)).image (fun _ => ⟨⟩) id := by
  have := (Main.natural Fq PUnit 0 rfl).2.2.2 H (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m)
  unfold publicPart
  dsimp only
  rw [gyre_back r]
  exact this
attribute [local irreducible] finish publicPart accepted in
/-- The accepted attempt of a set, read from its two joint openings. -/
theorem set_sig (name : Name p) (s1 : Vec 5 Fq) (cs : List (Ready Fq)) (m : Bytes) :
    let run (r : Ready Fq) := (finish H (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m)).run
    let os := cs.map fun r => (run r).1; let note : Note := cs.map fun r => (List.ofFn r.d, m)
    let o₁ := os.flatMap (·.getD 0 []); let o₂ := os.flatMap (·.getD 1 [])
    (os.find? (2 < ·.length) = none ∧ accepted H E name note o₁ o₂ = none) ∨
    ∃ i r o₃ σ, cs[i]? = some r ∧ (run r).2 = some σ ∧ o₃.length = 640 ∧ (os.find? (2 < ·.length)).map (·.getD 2 []) = some o₃ ∧
      accepted H E name note o₁ o₂ = some i ∧
      fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i ++ [o₃]) = .ret (some σ) := by
  intro run os note o₁ o₂
  have pc (i) (hi : i < cs.length) : pieces o₁ o₂ i = (run cs[i]).1.take 2 := by
    have all (n L : ℕ) (h : ∀ a b : List Fq, ∀ l, a.length = 308 → b.length = 2816 → ((a :: b :: l).getD n []).length = L) :
        ∀ o ∈ os, (o.getD n []).length = L := fun o ho => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 ho
      obtain ⟨a, b, la, lb, e | ⟨c, σ, -, e⟩⟩ := finish_shape (H := H) (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m) <;>
        simp only [run, e] <;> exact h _ _ _ la lb
    have hi' : i < os.length := by simpa [os] using hi
    unfold pieces
    rw [slice_flatMap _ 308 os (all 0 308 fun _ _ _ h _ => h) i hi', slice_flatMap _ 2816 os (all 1 2816 fun _ _ _ _ h => h) i hi']
    simp only [os, List.getElem_map]
    obtain ⟨a, b, -, -, e | ⟨c, σ, -, e⟩⟩ := finish_shape (H := H) (E name.rho) name.t s1 cs[i] (muOf H (.of (name.rho, E name.rho) name.t) m) <;>
      simp only [run, e] <;> rfl
  have nt (i) (hi : i < cs.length) : note.getD i ([], []) = (gyre.pub cs[i], m) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [note, List.length_map] using hi), gyre_pub]; simp only [note, List.getElem_map]
  have one (i) (hi : i < cs.length) : isAsk (fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i)) =
      decide (2 < (run cs[i]).1.length) := by
    rw [nt i hi, publicPart_of name s1, pc i hi]; exact fed_take _ _ 2
  have key := find_range os (2 < ·.length) (fun i => isAsk (fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i)))
    fun i hi => by rw [one i (by simpa [os] using hi)]; simp only [os, List.getElem_map]
  rw [show os.length = note.length by simp only [os, note, List.length_map], ← accepted_eq] at key
  cases h : accepted H E name note o₁ o₂ with
  | none => exact .inl ⟨by rw [key, h]; rfl, rfl⟩
  | some i =>
    have h' := h
    rw [accepted_eq] at h'
    have hi : i < cs.length := by simpa only [note, List.length_map] using List.mem_range.1 (List.mem_of_find?_eq_some h')
    have hp := List.find?_some h'
    rw [one i hi] at hp
    obtain ⟨a, b, -, -, e | ⟨c, σ, lc, e⟩⟩ := finish_shape (H := H) (E name.rho) name.t s1 cs[i] (muOf H (.of (name.rho, E name.rho) name.t) m)
    · simp [run, e] at hp
    refine .inr ⟨i, cs[i], c, σ, List.getElem?_eq_getElem hi, congrArg Prod.snd e, lc, ?_, rfl, ?_⟩
    · rw [key, h]; simp [os, run, e, hi]
    · have := fed_run (fun _ => ⟨⟩) (finish H (E name.rho) name.t s1 cs[i] (muOf H (.of (name.rho, E name.rho) name.t) m))
      rw [nt i hi, publicPart_of name s1, pc i hi]
      simp only [run, e] at this ⊢
      exact this

theorem event_show {r : View p → Ext Fq} {m U} {c : Plan Fq} {o n} (h : c.front = (3, o, n)) : nextEvent r m U c = some (.shown o) := by
  cases c <;> simp only [Plan.front, Prod.mk.injEq, Nat.reduceEqDiff, false_and, reduceCtorEq] at h
  obtain ⟨-, rfl, -⟩ := h; rfl
/-- The sets of a message, up to the first accepted attempt or the end of the list. -/
theorem trail_spend {Γ : Suite} (G : Γ.Good) (hj : Γ.joint = 2) (r : View p → Ext Fq) (m : Bytes) (pk t) (s1 : Vec 5 Fq) (w : ℕ) (n : ℕ) (rs : List (Γ.Ready Fq)) (hn : rs.length ≤ n)
    (F : ℕ) (hF : 2 * rs.length + 1 ≤ F) (U : View p) :
    let c := spend Γ H pk t s1 w n (some m) rs
    (rs = [] ∧ trail r m F c U = (U, [])) ∨ ∃ W n' rs', rs' ≠ [] ∧ rs' <:+ rs ∧
      (c.run W).1 = spend Γ H pk t s1 w (n' + 1) (some m) rs' ∧
      let os := setRuns Γ H pk t s1 w m rs'
      (trail r m F c U).1 = U ++ W ++ joined os 2 ∧ (trail r m F c U).2 = ((os.find? (2 < ·.length)).map (·.getD 2 [])).getD [] ∧
      (os.find? (2 < ·.length) = none → notesBefore c (W ++ joined os 2) = rs.length) := by
  induction n generalizing rs F U with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    obtain ⟨F, rfl⟩ : ∃ k, F = k + 1 := ⟨F - 1, by omega⟩
    exact .inl ⟨rfl, by rw [spend_zero]; rfl⟩
  | succ n ih =>
    by_cases h : rs = []
    · subst h
      obtain ⟨F, rfl⟩ : ∃ k, F = k + 1 := ⟨F - 1, by omega⟩
      exact .inl ⟨rfl, by rw [spend_nil]; rfl⟩
    right
    have hl := List.length_pos_iff.2 h
    obtain ⟨F, rfl⟩ : ∃ k, F = k + 1 + 1 + 1 := ⟨F - 3, by omega⟩
    obtain ⟨t1, t2⟩ := set_true (p := p) G H pk t s1 w n m h
    simp only [hj] at t1 t2
    generalize hos : setRuns Γ H pk t s1 w m rs = os at t1 t2
    generalize hc : spend Γ H pk t s1 w (n + 1) (some m) rs = c at t1 t2
    have f0 := (t1 0 (by omega)).2; have f1 := (t1 1 (by omega)).2
    have j1 : (joined os 1 : View p) = [.shown (os.flatMap (·.getD 0 []))] := by simp [joined]
    have j2 : (joined os 2 : View p) = [.shown (os.flatMap (·.getD 0 [])), .shown (os.flatMap (·.getD 1 []))] := by
      simp [joined, List.range_succ]
    rw [show (joined os 0 : View p) = [] from rfl, Plan.run_nil] at f0
    rw [j1] at f1
    simp only [Plan.run_cons, Plan.run_nil] at f1
    have e : trail r m (F + 1 + 1 + 1) c U = trail r m (F + 1) (c.run (joined os 2 : View p)).1 (U ++ joined os 2) := by
      rw [trail_some r m (event_show f0), trail_some r m (event_show f1), j2]; simp [Plan.run_cons, Plan.run_nil]
    have nb : notesBefore c (joined os 2 : View p) = (rs.take (w + 1)).length := by
      rw [j2]; simp only [notesBefore, f1, show c.front = _ from f0]; simp
    rw [e, t2]
    cases hf : os.find? (2 < ·.length) with
    | some o =>
      refine ⟨[], n, rs, h, List.suffix_refl _, hc.symm, ?_⟩
      simp only [hos, hf, Option.elim_some, List.append_nil, reduceCtorEq, false_imp_iff, and_true]
      exact ⟨rfl, rfl⟩
    | none =>
      rw [hf] at t2
      rcases ih (rs.drop (w + 1)) (by simp; omega) (F + 1) (by simp; omega) (U ++ joined os 2) with ⟨h1, h2⟩ | ⟨W, n', rs', h1, h2, h3, h4, h5, h6⟩
      · refine ⟨[], n, rs, h, List.suffix_refl _, hc.symm, ?_⟩
        simp only [hos, hf, Option.elim_none, List.append_nil, h2, List.nil_append, nb, Option.map_none, Option.getD_none, true_and]
        have := congrArg List.length h1
        simp at this ⊢; omega
      · refine ⟨joined os 2 ++ W, n', rs', h1, h2.trans (List.drop_suffix _ _), by rw [Plan.run_append, t2]; exact h3, ?_⟩
        refine ⟨by simpa using h4, h5, fun x => ?_⟩
        rw [List.append_assoc, notesBefore_append, nb, t2]
        simp only [Option.elim_none, h6 x]; simp; omega
end Gyre.Engine.Progress
