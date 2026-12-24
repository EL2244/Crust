import Ogive.Proof.Three.BaseHop
import Common.Tools.Given
/-! # Tables inside the supports of their laws, and the draws of a group on them -/
noncomputable section
namespace Ogive.Three.Proof.Directing
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
open Rime (Challenge)
variable {Γ : Setting}

/-- A bound on each table whose values lie in the supports is a bound. -/
theorem lazy_le_of_support {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  let m (z : Z) (y : V z) : V z := if y ∈ (ν z).support then y else (ν z).support_nonempty.choose
  have law (z : Z) : (ν z).map (m z) = ν z := by
    conv_rhs => rw [← PMF.map_id (ν z)]
    exact bind_congr_support _ fun y hy => congrArg PMF.pure (if_pos hy)
  have k (q : Prog Z V Bool) := Hop.tables.1 Z Z Bool V V ν ν id m q injective_id law
  rw [← k p, ← k p']
  refine lazy_le_of_fixed ν fun g => ?_
  have nd (z : Z) : NoDraw (m z <$> call (id z) : Prog Z V (V z)) := noDraw_map _ (noDraw_call _)
  rw [fixed_via g nd, fixed_via g nd]
  refine h _ fun z => ?_
  show m z (g z) ∈ _
  simp only [m]; split_ifs with c
  exacts [c, (ν z).support_nonempty.choose_spec]
/-- The cells of a hidden group fit the cell that says whether a draw fails. -/
def Sane (g : Table Γ) : Prop := ∀ A y, (g (.fail A y) = false → (Γ.D.nonce A (g (.coins A y))).isSome ∧ (g (.noise y)).isSome) ∧
  (g (.fail A y) = true → (Γ.D.nonce A (g (.junk A y)).1).isNone ∨ (g (.junk A y)).2.isNone)
theorem sane_of_support {even : Bool} {g : Table Γ} (h : ∀ z, g z ∈ (Cell.law even z).support) : Sane g := by
  intro A y
  have hf := h (.fail A y)
  simp only [Cell.law, Ogive.Front.failLaw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, true_and] at hf
  obtain ⟨c, hc, n, hn, e⟩ := hf
  refine ⟨fun f => ?_, fun f => ?_⟩ <;> rw [f] at e
  · have e := of_decide_eq_false e.symm
    rw [not_or, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at e
    exact ⟨given_passes (test := fun x => (Γ.D.nonce A x).isSome) (event_ne_zero_iff.2 ⟨c, Option.isSome_iff_ne_none.2 e.1, hc⟩) (h (.coins A y)),
      given_passes (test := fun x : Option Γ.D.Noise => x.isSome) (event_ne_zero_iff.2 ⟨n, Option.isSome_iff_ne_none.2 e.2, hn⟩) (h (.noise y))⟩
  · have e := of_decide_eq_true e.symm
    refine given_passes (test := fun x : Γ.D.Coins × Option Γ.D.Noise => (Γ.D.nonce A x.1).isNone ∨ x.2.isNone) (event_ne_zero_iff.2 ⟨(c, n), e, ?_⟩) (h (.junk A y))
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨c, hc, n, hn, rfl⟩
theorem hop_sane {v v' : Way} (ev : v.even = v'.even) (B : Caller Γ) (Rel : Table Γ → All Γ → All Γ → Prop) (start : ∀ g a x, Rel g (first a x) (first a x))
    (last : ∀ g o s t, Rel g s t → ¬ Lost v s → fixed g (final v o s) true ≤ fixed g (final v' o t) true)
    (step : ∀ g x s t F F', Sane g → Rel g s t → ¬ Lost v s → Worth (Lost v) (Won v') (Rel g) F F' → avg (fixed g (host v x s)) F ≤ avg (fixed g (host v' x t)) F') :
    (vaultGame Γ v).chance B ≤ (vaultGame Γ v').chance B := by
  refine hop_after fun a x => ?_
  rw [← ev]
  refine lazy_le_of_support _ fun g sup => ?_
  rw [after, after, fixed_run, fixed_run]
  refine val_sim (Lost v) (Won v') (Rel g) (fun _ _ => PMF.coe_le_one _ _) (fun y s d r hr => ?_) (fun o s d => ?_) (fun y s d r hr => ?_) (fun o s d => ?_)
    (fun o s t r a _ => last g o s t r a) (fun y s t F F' r a _ => step g y s t F F' (sane_of_support sup) r a) _ _ _ (start g a x)
  · rw [host_dead v y (not_fine_of_lost d), fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ d
  · rw [final_lost v o d, fixed_pure]; simp
  · rw [host_dead v' y (not_fine_of_won d), fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ d
  · rw [final_won v' o d, fixed_pure]; simp

/-! ## Draws -/
variable (g : Table Γ) (A : Mat) (w : Written Γ) (S : Seats Γ)
abbrev tab : (z : Ora .three Γ) → z.Ans := seen .split A g w
section
variable (pid toss : Hash) (j : ℕ) (c : Fin 3)
/-- No draw of the group fails, if it is hidden. -/
def Whole : Prop := Hidden S c → g (.fail A (pid, S.group c, toss, j)) = false
def nonceV : Pair := if Hidden S c then (Γ.D.nonce A (g (.coins A (pid, S.group c, toss, j)))).getD 0 else (Hop.eval (tab g A w) (nonce A pid S toss j c)).getD 0
def valueV : Γ.ρ.Value := if Hidden S c then Γ.ρ.value (Common.image A (nonceV g A w S pid toss j c)) else (Hop.eval (tab g A w) (drawn A pid S toss j c).run).getD 0
/-- Whether a draw fails. -/
def failV : Prop := if Hidden S c then g (.fail A (pid, S.group c, toss, j)) = true else Hop.eval (tab g A w) (drawn A pid S toss j c).run = none
variable {g A w S pid toss j c}
theorem nonce_hidden (h : Hidden S c) : Hop.eval (tab g A w) (nonce A pid S toss j c) =
    Γ.D.nonce A (if g (.fail A (pid, S.group c, toss, j)) then (g (.junk A (pid, S.group c, toss, j))).1 else g (.coins A (pid, S.group c, toss, j))) := by
  rw [eval_nonce, seen_stream_hidden _ _ _ _ h]; congr 1
  refine (eval_bind ..).trans ((eval_ite ..).trans ?_); exact congrArg (ite _ · _) (eval_map ..)
theorem noise_hidden (h : Hidden S c) : Hop.eval (tab g A w) (stream pid S c (.noise toss j)) =
    if g (.fail A (pid, S.group c, toss, j)) then (g (.junk A (pid, S.group c, toss, j))).2 else g (.noise (pid, S.group c, toss, j)) := by
  rw [seen_stream_hidden _ _ _ _ h]
  refine (eval_bind ..).trans ((eval_ite ..).trans ?_); exact congrArg (ite _ · _) (eval_map ..)
variable {v : Way}
theorem on_nonce (h : v.direct ∨ Whole g A S pid toss j c) : onG .split A g w (nonceOf v A S pid toss j c) = .pure (nonceV g A w S pid toss j c, w) := by
  unfold nonceOf nonceV
  by_cases d : v.direct ∧ Hidden S c
  · rw [if_pos d, if_pos d.2, onG_map, onG_cell, PMF.pure_map]
  · rw [if_neg d, onG_map, onG_run _ _ _ _ (noDraw_nonce A pid S toss j c), PMF.pure_map]
    split_ifs with hc
    · rw [nonce_hidden hc, (h.resolve_left fun x => d ⟨x, hc⟩) hc]; rfl
    · rfl
theorem drawn_hidden (s : Sane g) (h : Hidden S c) : Hop.eval (tab g A w) (drawn A pid S toss j c).run =
    if g (.fail A (pid, S.group c, toss, j)) then none else some (Γ.ρ.value (Common.image A (nonceV g A w S pid toss j c))) := by
  rw [eval_drawn, nonce_hidden h, noise_hidden h, nonceV, if_pos h]
  rcases f : g (.fail A (pid, S.group c, toss, j))
  · obtain ⟨a, b⟩ := (s A _).1 f
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 a; obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 b
    simp [hy, hn]
  · rcases (s A _).2 f with a | a <;> simp [Option.isNone_iff_eq_none.1 a]
theorem on_value (s : Sane g) (h : v.direct ∨ Whole g A S pid toss j c) : onG .split A g w (valueOf v A S pid toss j c) = .pure (valueV g A w S pid toss j c, w) := by
  unfold valueOf valueV
  by_cases d : v.direct ∧ Hidden S c
  · rw [if_pos d, if_pos d.2, onG_map, on_nonce h, PMF.pure_map]
  · rw [if_neg d, onG_map, onG_run _ _ _ _ (noDraw_drawn A pid S toss j c), PMF.pure_map]
    split_ifs with hc
    · rw [drawn_hidden s hc, (h.resolve_left fun x => d ⟨x, hc⟩) hc]; rfl
    · rfl
theorem on_drawn (s : Sane g) : ∃ y, onG .split A g w (drawnOf v A S pid toss j c) = .pure (y, w) ∧ (y = none ↔ failV g A w S pid toss j c) := by
  unfold drawnOf failV
  by_cases d : v.direct ∧ Hidden S c
  · exact ⟨_, by rw [if_pos d, onG_map, onG_cell, PMF.pure_map], by rw [if_pos d.2]; cases g (.fail A (pid, S.group c, toss, j)) <;> simp⟩
  · refine ⟨_, by rw [if_neg d, onG_run _ _ _ _ (noDraw_drawn A pid S toss j c)], ?_⟩
    split_ifs with hc
    · rw [drawn_hidden s hc]; cases g (.fail A (pid, S.group c, toss, j)) <;> simp
    · rfl
end
variable (s : Γ.Party → Pair) (x : Attempt) (c : Challenge)
def countV (q : Fin 3) : ℤ := if Hidden S q then (g (.noise (x.pid, S.group q, x.toss, x.j))).elim 0 fun ξ => Γ.D.count ξ (nonceV g A w S x.pid x.toss x.j q) c (triple s S q)
  else Hop.eval (tab g A w) (count A s S x c q)
def verdictV (E : ℕ) : ZMod 2 := Γ.ρ.verdict E 0 ((∑ q, countV g A w S s x c q : ℤ) + Γ.ρ.lo)
variable {g A w S s x c} {v : Way}
theorem on_count {q : Fin 3} (h : v.direct ∨ Whole g A S x.pid x.toss x.j q) : onG .split A g w (countOf v A s S x c q) = .pure (countV g A w S s x c q, w) := by
  unfold countOf countV
  have nd : NoDraw (count A s S x c q) := (only_count (U := fun _ => True) ⟨trivial, fun _ => trivial⟩ ⟨trivial, fun _ => trivial⟩).noDraw
  by_cases d : v.direct ∧ Hidden S q
  · rw [if_pos d, if_pos d.2]; simp only [onG_bind, on_nonce h, PMF.pure_bind, onG_cell, onG_pure]
  · rw [if_neg d, onG_run _ _ _ _ nd]
    split_ifs with hc
    · have f := (h.resolve_left fun x => d ⟨x, hc⟩) hc
      simp only [count, eval_bind, eval_pure, nonce_hidden hc, noise_hidden hc, f, nonceV, if_pos hc]; rfl
    · rfl
theorem on_verdict (h : v.direct ∨ ∀ q, Whole g A S x.pid x.toss x.j q) (d k) :
    onG .split A g w (verdictOf v A s S x c (sec (.cell (.num d k)))) = .pure (verdictV g A w S s x c (g (.num d k)), w) := by
  simp only [verdictOf, onG_bind, onG_each _ _ _ _ fun q => on_count (h.imp_right fun h => h q), PMF.pure_bind, onG_cell, onG_pure, verdictV]
end Ogive.Three.Proof.Directing
