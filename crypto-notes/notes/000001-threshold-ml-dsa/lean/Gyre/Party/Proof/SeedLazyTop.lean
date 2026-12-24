import Gyre.Party.Proof.SeedLazyTab
/-! # Lazily -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed)

def Cons (s : Pt → Seed32) (τ : Tab) : Prop := ∀ y v, τ y = some v → v = s y
theorem fill_cons {s : Pt → Seed32} {τ : Tab} (h : Cons s τ) : fill τ s = s := funext fun y => by
  simp only [fill]; cases e : τ y; rfl; exact (h y _ e)
theorem cons_keep {s : Pt → Seed32} {τ : Tab} (h : Cons s τ) (A : Set Pt) : Cons s (keep τ s A) := fun y v e => by
  simp only [keep] at e; split at e; cases e; rfl; exact h y v e
theorem cons_touch {s : Pt → Seed32} {τ : Tab} (h : Cons s τ) (x : Label × Input) : Cons s (touch τ s x) := by
  unfold touch; cases tagOf x.1; exact h; exact cons_keep h _
/-- The left game, and the same with the places read marked. -/
theorem left_mid {α} (s : Pt → Seed32) (𝒜 : Prog Move Move.Reply α) (l : Drawn.State p × Ghost) (u : Lazy p) (e : l = (u.st, u.gh)) (c : Cons s u.τ)
    (φ : α → Drawn.State p → Prop) :
    mean (lawWith (left κ g H E Ends wide ids links s) 𝒜 l) (fun r => ind (φ r.1 r.2.1)) ≤
      mean (lawWith (mid κ g H E Ends wide ids links s) 𝒜 u) fun r => ind (φ r.1 r.2.st ∨ r.2.dead) := by
  refine mean_le_of_coupled (runs_rel (Inv := fun (l : Drawn.State p × Ghost) (u : Lazy p) => l = (u.st, u.gh) ∧ Cons s u.τ) (fun x l u h => ?_) 𝒜 ⟨e, c⟩) (fun _ => ind_le_one _)
    fun a b h => ind_mono fun w => Or.inl (by rw [h.1, show a.2.1 = b.2.st from congrArg Prod.fst h.2.1] at w; exact w)
  obtain ⟨rfl, c⟩ := h
  have f := fill_cons c
  cases x with
  | hash y =>
    simp only [left, mid, both, hashAt, f]
    exact Coupled.pure ⟨rfl, rfl, cons_touch c y⟩
  | _ =>
    simp only [left, mid, both, f]
    refine Coupled.map ((Coupled.refl _).mono (fun a b e => ?_) le_rfl le_rfl)
    subst e; exact ⟨rfl, rfl, cons_keep c _⟩
theorem lo_of_glue (a b : Seed32) : lo (glue a b) = a := funext fun k => by simp [lo, glue]
theorem hi_of_glue (a b : Seed32) : hi (glue a b) = b := funext fun k => by simp [hi, glue]
theorem glue_lo_hi (v : Seed) : glue (lo v) (hi v) = v := funext fun k => by
  simp only [glue, lo, hi]; split
  · rfl
  · congr 1; ext; simp; omega
def kemOf (s : Pt → Seed32) : Fin p.N → Seed := fun i => whole s .kem (inp (List.ofFn (links i)))
def kemSet : Set Pt := {y | ∃ i b, y = (.kem, inp (List.ofFn (links i)), b)}
theorem cons_kem (s : Pt → Seed32) : Cons s (kemTab links (kemOf links s)) := fun y v e => by
  simp only [kemTab] at e; split at e
  · rename_i h; cases e
    obtain ⟨h1, h2⟩ := h.choose_spec
    obtain ⟨t, b, c⟩ := y; simp only at h1 h2; subst h1
    conv_rhs => rw [h2]
    cases c <;> simp [kemOf, whole, lo_of_glue, hi_of_glue]
  · cases e
theorem kem_dom (kem : Fin p.N → Seed) : kemSet links ⊆ dom (kemTab links kem) := by
  rintro _ ⟨i, b, rfl⟩; simp only [dom, kemTab, Set.mem_ofPred_eq]; split
  · simp
  · rename_i h; exact absurd ⟨i, trivial, rfl⟩ h
theorem kemOf_pw (a b : Pt → Seed32) : kemOf links ((kemSet links).piecewise a b) = kemOf links a := funext fun i => by
  have m1 : ((Tag.kem, inp (List.ofFn (links i)), false) : Pt) ∈ kemSet links := ⟨i, false, rfl⟩
  have m2 : ((Tag.kem, inp (List.ofFn (links i)), true) : Pt) ∈ kemSet links := ⟨i, true, rfl⟩
  simp only [kemOf, whole]; rw [Set.piecewise_eq_of_mem (kemSet links) a b m1, Set.piecewise_eq_of_mem (kemSet links) a b m2]
theorem mid_pw {α} (𝒜 : Prog Move Move.Reply α) (a b : Pt → Seed32) {u : Lazy p} (hu : kemSet links ⊆ dom u.τ) :
    lawWith (mid κ g H E Ends wide ids links ((kemSet links).piecewise a b)) 𝒜 u = lawWith (mid κ g H E Ends wide ids links b) 𝒜 u := by
  refine lawWith_congr (Inv := fun u : Lazy p => kemSet links ⊆ dom u.τ) (fun x u h => ?_) (fun x u h r hr => ?_) 𝒜 hu
  · have f : fill u.τ ((kemSet links).piecewise a b) = fill u.τ b := funext fun y => by
      simp only [fill]; by_cases m : y ∈ kemSet links
      · have := h m; simp only [dom, Set.mem_ofPred_eq] at this; obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 this; rw [e]; rfl
      · rw [Set.piecewise_eq_of_notMem _ _ _ m]
    cases x <;> simp only [mid, both, f]
  · refine h.trans ?_
    cases x with
    | hash y => cases (PMF.mem_support_pure_iff ..).1 hr; exact keep_dom_touch _ _ _
    | _ => obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact keep_dom _ _ _
theorem inp_eq {b b' : Bytes} (h : b.length < 2 ^ 64) (h' : b'.length < 2 ^ 64) (e : inp b = inp b') : b = b' := by
  simp only [inp, dif_pos h, dif_pos h'] at e; exact congrArg Subtype.val e
theorem kem_unif (hl : Injective links) (G : (Fin p.N → Seed) → ℝ≥0∞) :
    mean (unif (Pt → Seed32)) (fun a => G (kemOf links a)) = mean (unif (Fin p.N → Seed)) G := by
  have hf : Injective fun y : Fin p.N × Bool => ((.kem, inp (List.ofFn (links y.1)), y.2) : Pt) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, e1, e2⟩ := e
    have := inp_eq (by simp) (by simp) e1
    exact Prod.ext (hl (List.ofFn_injective this)) e2
  let eq : (Fin p.N × Bool → Seed32) ≃ (Fin p.N → Seed) :=
    ⟨fun w i => glue (w (i, false)) (w (i, true)), fun k y => if y.2 then hi (k y.1) else lo (k y.1),
      fun w => funext fun ⟨i, b⟩ => by cases b <;> simp [lo_of_glue, hi_of_glue], fun k => funext fun i => by simp [glue_lo_hi]⟩
  have := mean_unif_comp (I := Fin p.N × Bool) (P := Pt) (V := Seed32) hf fun w => G (eq w)
  simp only [comp_def] at this
  exact this.trans (mean_unif_congr eq G)
theorem lazily : Lazily := by
  intro p κ H E Ends wide NG N 𝒜 Q n g _ _ _ ids links hl
  set A := 𝒜 (keysOf κ ids)
  let u0 (kem : Fin p.N → Seed) : Lazy p := ⟨blank kem, [], kemTab links kem, 0, False⟩
  let G : (Bytes × Bytes × Sig) × Lazy p → ℝ≥0∞ := fun r => ind (Won H E NG N r.1 r.2.st ∨ r.2.dead)
  calc _ ≤ mean (unif (Pt → Seed32)) (fun s => mean (lawWith (mid κ g H E Ends wide ids links s) A (u0 (kemOf links s))) G) :=
        mean_mono _ fun s _ => left_mid κ g H E Ends wide ids links s A _ (u0 (kemOf links s)) rfl (cons_kem links s) (Won H E NG N)
    _ = mean (unif (Pt → Seed32)) (fun a => mean (unif (Pt → Seed32)) fun b =>
          mean (lawWith (mid κ g H E Ends wide ids links b) A (u0 (kemOf links a))) G) := by
        rw [Gyre.Links.mean_piecewise (kemSet links)]
        refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
        rw [kemOf_pw, mid_pw κ g H E Ends wide ids links A a b (kem_dom links _)]
    _ = mean (unif (Pt → Seed32)) (fun a => mean (lawWith (mlazy κ g H E Ends wide ids links) A (u0 (kemOf links a))) G) :=
        congrArg _ (funext fun a => (mid_late κ g H E Ends wide ids links A _ G).symm)
    _ ≤ mean (unif (Pt → Seed32)) (fun a => mean (lawWith (zero κ g H E Ends wide ids links) A (u0 (kemOf links a))) G) :=
        mean_mono _ fun a _ => mlazy_le κ g H E Ends wide ids links A _ (Won H E NG N)
    _ = mean (unif (Pt → Seed32)) (fun a => mean (unif (Early p n)) fun k =>
          mean (lawWith (lazyLeft κ g H E Ends wide ids links k) A (u0 (kemOf links a))) G) :=
        congrArg _ (funext fun a => zero_early κ g H E Ends wide ids links A _ G)
    _ = _ := kem_unif links hl fun kem => mean (unif (Early p n)) fun k =>
          mean (lawWith (lazyLeft κ g H E Ends wide ids links k) A (u0 kem)) G
end Gyre.Party.Seeds
