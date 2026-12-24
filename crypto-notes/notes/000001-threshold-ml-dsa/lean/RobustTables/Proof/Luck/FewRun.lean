import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # Few attempts that are not clean: whole runs -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (bits)
open scoped ENNReal
namespace Whole
variable {p : Profile} {X : Firm p}

/-! ## Many steps -/
/-- One step of the coordinator. -/
def turn (k : Public) (Q : ℕ) (next : Books p → Turn p) (B : Books p) : X.Office (Books p) :=
  if B.Admits X Q (next B) then match next B with
    | .batch b size => B.afterBatch X b <$> (prepare k.1.2 b size).run
    | .list l plan => B.afterList l <$> serve k B.sum l plan
    | .rest => pure B
  else pure B
theorem session_succ (k : Public) (Q : ℕ) (next : Books p → Turn p) (n : ℕ) (B : Books p) :
    session (X := X) k Q next (n + 1) B = turn k Q next B >>= session k Q next n := by
  rw [session, turn]
  split
  · cases next B <;> rfl
  · rfl
/-- Facts and a potential that each step keeps stay over many steps. -/
theorem session_le {σ : Type} {net : (x : Bytes ⊕ X.Order) → σ → PMF (Two (fun _ => Out) Order.Reply x × σ)} {k : Public} {Q : ℕ} {next : Books p → Turn p}
    {I : Books p → σ → Prop} {Ψ : Books p → σ → ℝ≥0∞}
    (h : ∀ B s, I B s → (∀ r ∈ (lawWith net (turn k Q next B) s).support, I r.1 r.2) ∧ mean (lawWith net (turn k Q next B) s) (fun r => Ψ r.1 r.2) ≤ Ψ B s)
    (n : ℕ) : ∀ B s, I B s → (∀ r ∈ (lawWith net (session k Q next n B) s).support, I r.1 r.2) ∧
      mean (lawWith net (session k Q next n B) s) (fun r => Ψ r.1 r.2) ≤ Ψ B s := by
  induction n with
  | zero =>
    intro B s i
    refine ⟨fun r hr => ?_, (mean_lawWith_pure ..).le⟩
    rw [show r = (B, s) from mem_lawWith_pure.1 hr]; exact i
  | succ n ih =>
    intro B s i
    rw [session_succ]
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      exact (ih _ _ ((h B s i).1 x hx)).1 r hr
    · rw [mean_lawWith_seq]
      exact (mean_mono _ fun x hx => (ih _ _ ((h B s i).1 x hx)).2).trans (h B s i).2

/-! ## The Commits of honest code -/
section Honest
variable {C' : Finset p.Party} {key : Key} {g : X.Fixed}
theorem mem_early {z : X.Early} {b} : b ∈ (fixed g (early z)).support ↔ b = g.early z := mem_fixed_own
theorem mem_noise {a j η c b} : b ∈ (fixed (α := Pair) g (early (.noise a j η c))).support ↔ b = g.early (.noise a j η c) := mem_early
theorem mem_pad {a e k b} : b ∈ (fixed (α := Vec 5 Fq × Vec 6 Fq) g (early (.pad a e k))).support ↔ b = g.early (.pad a e k) := mem_early
theorem mem_keysOf {a : Name} {b} : b ∈ (fixed g (keysOf a)).support ↔ b = g.keys a := mem_fixed_own
theorem mem_remake {A : Mat} {a : Name} {j : p.Party} {c : X.Claimed} {b} :
    b ∈ (fixed g (remake early A a j c)).support ↔ b = g.remade A a j c := by
  have e (l : p.Party) (y) : y ∈ (fixed g (if l ∈ (members a).erase j then early (.pad a s(j, l) (c.keys l)) else pure 0)).support ↔
      y = if l ∈ (members a).erase j then g.early (.pad a s(j, l) (c.keys l)) else 0 := by
    split
    exacts [mem_pad, mem_fixed_pure]
  simp only [remake, mem_fixed_bind, mem_fixed_pure, mem_noise, mem_fixed_each, e, exists_eq_left, ← funext_iff]
  rfl
theorem mem_truth {F : X.Front} {V : Vault p} {a : Name} {j : p.Party} {b} :
    b ∈ (fixed g (truth C' F V a j)).support ↔ b = g.truth C' F V a j := by
  simp only [truth, mem_fixed_map, mem_keysOf, exists_eq_left]; rfl
theorem mem_fold {F : X.Front} {V : Vault p} (l : List Name) (m₀ m : Name → p.Party → Sent)
    (hm : m ∈ (fixed g (l.foldlM (fun m a => update m a <$> each p.N fun j => do remake early key.1.2 a j (← truth C' F V a j)) m₀)).support) (a : Name)
    (ha : a ∈ l ∨ m₀ a = g.honest C' key F V a) : m a = g.honest C' key F V a := by
  induction l generalizing m₀ with
  | nil => rw [mem_fixed_pure.1 hm]; simpa using ha
  | cons b l ih =>
    simp only [List.foldlM_cons, mem_fixed_bind, mem_fixed_map, mem_fixed_each, mem_truth, mem_remake, exists_eq_left] at hm
    obtain ⟨_, ⟨v, hv, rfl⟩, hm⟩ := hm
    refine ih _ hm ?_
    by_cases e : a = b
    · subst e; exact .inr (by rw [update_self]; exact funext hv)
    · rw [update_of_ne e]; exact ha.imp_left fun h => (List.mem_cons.1 h).resolve_left e
/-- These Commits read fixed cells alone. -/
theorem honest_laid (T : Tabs X) (F : X.Front) (V : Vault p) (a : Name) : Fixed.honest (laid Firmly g T) C' key F V a = g.honest C' key F V a := by
  have e₁ (a : Name) : Fixed.keys (laid Firmly g T) a = g.keys a := if_pos trivial
  have e₂ (a j η c) : Fixed.early (laid Firmly g T) (.noise a j η c) = g.early (.noise a j η c) := if_pos trivial
  have e₃ (a e k) : Fixed.early (laid Firmly g T) (.pad a e k) = g.early (.pad a e k) := if_pos trivial
  funext j
  have r (c) : Fixed.remade (laid Firmly g T) key.1.2 a j c = g.remade key.1.2 a j c := by
    unfold Fixed.remade
    rw [e₂]
    refine congrArg (fun π => X.cut (X.commitTerms _ _ _ _ _ π)) (funext fun l => ?_)
    split
    exacts [e₃ .., rfl]
  rw [Fixed.honest, r, Fixed.truth, e₁]; rfl
theorem mem_honestly {H ν} {F : X.Front} {V : Vault p} {l : List Name} {T : Tabs X} {r}
    (hr : r ∈ (lawWith (ahead H ν g) (honestly C' key F V l) T).support) : ∀ a ∈ l, r.1 a = g.honest C' key F V a := fun a ha =>
  (mem_fold l 0 r.1 (mem_fixed_laid hr (Grown.refl _)) a (.inl ha)).trans (honest_laid ..)
end Honest

/-! ## The end of a run -/
variable {C C' : Finset p.Party} {Z : X.Cheats} {Q : ℕ} {H : Bytes → Out} {ν : Shares → PMF Pair} {key : Key} {next : Books p → Turn p} {n : ℕ}
/-- The first state. -/
abbrev first (Z : X.Cheats) : St Z := ({ own := Z.start }, ({}, {}, {}), fun _ => none)
/-- A bound on the runs of the coordinator, for each choice of the fixed cells, is a bound on the ends. -/
theorem ends_le {F : (Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent) → ℝ≥0∞} {φ : X.Fixed → Books p × St Z → ℝ≥0∞} {b : ℝ≥0∞}
    (hφ : ∀ g, ∀ r ∈ (lawWith (ahead H ν g) (played C C' Q key (together C Z Q next n)) fun _ => none).support, ∀ m,
      (∀ y ∈ r.1.1.1.given, m y.attempt = g.honest C' key r.1.2.1 r.1.2.2.2 y.attempt) → F (r.1.1, r.1.2, m) ≤ φ g (r.1.1.1, r.1.1.2, r.1.2, r.2))
    (hb : ∀ g, mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) (coordinator X Q next n) (first Z)) (φ g) ≤ b) :
    mean (ends C Z C' Q H ν key next n) F ≤ b := by
  rw [ends, flat]
  refine lazy_le_mixed _ Firmly _ _ fun g => le_trans ?_ (hb g)
  rw [mean_onOrder, mean_onMove, ← played_eq, mean_lawWith_seq]
  refine mean_mono _ fun r hr => mean_le _ fun y hy => ?_
  obtain ⟨m, hm, hy⟩ := mem_lawWith_seq.1 hy
  rw [show y = _ from mem_lawWith_pure.1 hy]
  exact hφ g r hr _ fun z hz => mem_honestly hm _ (List.mem_map_of_mem hz)
end Whole

end RobustTables.Luck
