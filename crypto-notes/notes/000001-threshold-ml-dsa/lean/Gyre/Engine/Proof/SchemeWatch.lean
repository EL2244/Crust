import Gyre.Engine.Statement.Scheme
import Gyre.Engine.Proof.Top
import Gyre.Engine.Proof.Other
import Gyre.Engine.Proof.Release
/-! # The engine's theorem for an adversary that also sees the public state -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Gyre.Circuit Classical Finset
open scoped ENNReal
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

abbrev Watcher (p : Setup) := Prog (Option (Move p)) (fun _ => Seen p) (Bytes × Sig)
abbrev plainHook : Hook p Empty (fun _ => Unit) Unit := fun _ _ _ _ _ v u => pure (v, u)
abbrev start : State p := ⟨[], [], [], [], []⟩
def realW (H : Bytes → Out) (E : Rho → Mat) {α : Type} (𝒲 : Prog (Option (Move p)) (fun _ => Seen p) α) (ω : Coins p) :
    Prog Empty (fun _ => Unit) (α × State p × Unit) :=
  aside Ask.law (𝒲.serve (watch E H plainHook ω) (start, ()))
def middleW (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (𝒲 : Watcher p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → gyreGood.Draw) :=
  aside Ask.law (𝒲.serve (watch E H (eager gyreGood H E g N k (fun j => if h : j < N then δ ⟨j, h⟩ else gyreGood.inh.some) ω) ω)
    (start, ([], 0), 0, []))
def WonW (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (ω : Coins p) (y : (Bytes × Sig) × State p × Unit) : Prop := ∃ name, Won gyre H E g N ω ((name, y.1), y.2)

theorem watch_next (ω : Coins p) (x : Option (Move p)) (s : State p) :
    Leaves (fun y => Later gyre H E ω s y.2.1) (watch E H plainHook ω x (s, ())) := by
  cases x with
  | none => exact Relation.ReflTransGen.refl
  | some mv =>
    have := leaves_mono (P' := fun y => Later gyre H E ω s y.2.1) (fun y h => .single ⟨mv, y.1, h⟩)
      (leaves_self (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv (s, ())))
    revert this
    simp only [watch]
    generalize answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv (s, ()) = c
    intro h
    induction c with
    | ret a => exact h
    | draw l k ih => exact fun b => ih b (h b)
    | ask x k ih => exact fun r => ih r (h r)
theorem realW_reached {α : Type} (𝒲 : Prog (Option (Move p)) (fun _ => Seen p) α) (ω : Coins p) :
    ∀ y ∈ (Env.closed.law (realW H E 𝒲 ω)).support, Reached gyre H E ω y.2.1 := by
  intro y hy
  rw [realW, law_aside, PMF.mem_support_map_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  refine lawWith_serve_inv (Inv := fun (s : State p × Unit) _ => Reached gyre H E ω s.1) (fun x s t hs r hr => ?_) 𝒲
    Relation.ReflTransGen.refl r hr
  exact hs.trans (lawWith_leaves (watch_next (H := H) (E := E) ω x s.1) t r hr)
theorem blank_eq {s s' : State p} {f : Party p × Name p × Vec 5 Fq → Vec 5 Fq}
    (h : s' = { s with disk := s.disk.map fun x => (x.1, x.2.1, f x) }) : blank s = blank s' := by
  subst h; simp [blank, List.map_map, Function.comp_def]

theorem carriesW (hp : p.Ok) (𝒲 : Watcher p) (g N : ℕ) (π : Record p) :
    ∃ Θ : Coins p × KeyDraw × (Fin N → gyreGood.Draw) ≃ Coins p × KeyDraw × (Fin N → gyreGood.Draw), ∀ x,
    Env.closed.Pr ((fun y => WonW H E g N (Θ x).1 y ∧ record gyre H E g y.2.1 = π) <$> realW H E 𝒲 (Θ x).1) ≤
    Env.closed.Pr ((fun y => (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.1 y.1.2 ∧
      y.1.1 ∉ y.2.2.2.2) ∧ record gyre H E g y.2.1 = π) <$> middleW H E g N 𝒲 x.1 x.2.1 x.2.2) := by
  have hope : ∀ ω y, Reached gyre H E ω y.2.1 → WonW H E g N ω y ∧ record gyre H E g y.2.1 = π →
      Hopeful (Γ := gyre) H E g N π ω y.2.1 := fun ω y hy ⟨⟨_, h⟩, h'⟩ =>
    ⟨hy, y.2.1, .refl, h.2.2.2.2.2, h', by rw [h.2.2.2.1]; rfl, h.2.2.2.2.1⟩
  by_cases hf : π.Formed (Γ := gyre) H E N
  swap
  · refine ⟨.refl _, fun x => le_trans (le_of_eq ?_) (Env.pr_nonneg _ _)⟩
    rw [closed_pr_map, (mean_ind_eq_zero _ _).2 fun y hy h =>
      hf (hopefulFormed p gyre gyreGood H E g N π _ _ hp (hope _ y (realW_reached 𝒲 _ y hy) h))]
    rfl
  obtain ⟨Θ, hΘ⟩ := thetaExists p gyre gyreGood H E N π hp hf
  refine ⟨Θ, fun x => ?_⟩
  have hL := hΘ x
  generalize (Θ x).1 = ω₁ at hL ⊢
  obtain ⟨ω₂, k, δ⟩ := x
  let f : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x) := fun
    | .inl e => e.elim
    | .inr z => shifted (Γ := gyre) H E π ω₁ ω₂ z <$> call (R := Two (fun _ : Empty => Unit) Ask.Reply) (.inr z)
  have e : Env.closed.law (realW H E 𝒲 ω₁) =
      Env.closed.law (aside Ask.law (𝒲.serve (fun x s => (watch E H plainHook ω₁ x s).via f) (start, ()))) := by
    refine (law_aside_via _ (shifted (Γ := gyre) H E π ω₁ ω₂) (shifted_law π ω₁ ω₂) f (fun _ => rfl) _).trans ?_
    rw [via_serve]
  rw [closed_pr_map, e, ← closed_pr_map]
  refine oneSided _ _ _ _ _ _ _ Ask.law (fun x s => (watch E H plainHook ω₁ x s).via f)
    (watch E H (eager gyreGood H E g N k (fun j => if h : j < N then δ ⟨j, h⟩ else gyreGood.inh.some) ω₂) ω₂)
    (fun s s' => Reached gyre H E ω₁ s.1 ∧ Beside (Γ := gyre) H E g ω₁ ω₂ s.1 s'.1 s'.2)
    (fun s => ∃ s', Later gyre H E ω₁ s.1 s' ∧ ¬ Lucky gyre H E ω₁ s' ∧ record gyre H E g s' = π ∧ (s'.born[g]?).isSome ∧
      (s'.first.map (·.2.2)).sum ≤ N) _ _ ?_ ?_ ?_ 𝒲 _ _ ⟨.refl, ?_⟩
  · rintro mv ⟨s, ⟨⟩⟩ hs
    exact leaves_mono (fun y hy ⟨s', h1, h2⟩ => hs ⟨s', hy.trans h1, h2⟩) (leaves_via f (watch_next ω₁ mv s))
  · rintro (_ | mv) ⟨s, ⟨⟩⟩ ⟨s', z⟩ hg ⟨hr, hb⟩
    · exact .ret fun _ => ⟨congrArg _ (blank_eq hb.state), hr, hb⟩
    have tw : Twin (fun y y' => Hopeful (Γ := gyre) H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧
        Beside (Γ := gyre) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)
        (hostReal (Γ := gyre) H E π ω₁ ω₂ mv (s, ())) (hostMiddle gyreGood H E g ω₂ k δ mv (s', z)) := by
      have a := fun h => step_parts_twin p gyre gyreGood H E g N π ω₁ ω₂ k δ hp hL mv h s s' z ⟨hr, hg⟩ hb
      have b := fun h => stepRelease p gyre gyreGood H E g N π ω₁ ω₂ k δ hp hL mv h s s' z ⟨hr, hg⟩ hb
      have c := fun h => stepOther p gyre gyreGood H E g N π ω₁ ω₂ k δ hp hL mv h s s' z ⟨hr, hg⟩ hb
      by_contra hn
      exact hn (c fun h => h.elim (fun h => hn (a (.inl h))) fun h => h.elim (fun h => hn (a (.inr h))) fun h => hn (b h))
    simp only [watch, via_map]
    refine (tw.with_leaves (P' := fun y y' => (Later gyre H E ω₁ s y.2.1) ∧ (Hopeful (Γ := gyre) H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧
        Beside (Γ := gyre) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)) (hostReal_next π ω₁ ω₂ mv s) fun a b hn hab => ⟨.single hn, hab⟩).map
      fun a b hab ha => ?_
    have := hab.2 ⟨hr.trans hab.1, ha⟩
    exact ⟨by rw [this.1, blank_eq this.2.state], hr.trans hab.1, this.2⟩
  · rintro b ⟨s, ⟨⟩⟩ ⟨⟨name, h⟩, h'⟩
    refine ⟨⟨s, .refl, h.2.2.2.2.2, h', by rw [h.2.2.2.1]; rfl, h.2.2.2.2.1⟩, ?_⟩
    rintro ⟨s', z⟩ ⟨hr, hb⟩
    obtain ⟨i, hi⟩ := h.2.1
    obtain ⟨e1, e2, -⟩ := keyIs p gyre gyreGood H E g N π ω₁ ω₂ k δ s i name hp hL (hope ω₁ (b, s, ()) hr ⟨⟨name, h⟩, h'⟩) hi h.2.2.2.1
    refine ⟨⟨?_, fun hm => h.2.2.1 (hb.log _ hm _ h.2.2.2.1 ⟨i, hi⟩)⟩, ?_⟩
    · have := h.1
      rwa [e1, e2] at this
    · have hs : s' = _ := hb.state
      subst hs
      exact h'
  · exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, _, _, _, _, h, _⟩ => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

def middleWinsW (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (𝒲 : Watcher p) : ℝ≥0∞ :=
  letI := gyreGood.fin; letI := gyreGood.inh
  mean (unif (Coins p × KeyDraw × (Fin N → gyreGood.Draw))) fun x => mean (Env.closed.law (middleW H E g N 𝒲 x.1 x.2.1 x.2.2)) fun y =>
    Common.ind (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.1 y.1.2 ∧ y.1.1 ∉ y.2.2.2.2)
theorem wonW_le (hp : p.Ok) (𝒲 : Watcher p) (g N : ℕ) :
    (mean (unif (Coins p)) fun ω => mean (Env.closed.law (realW H E 𝒲 ω)) fun y => Common.ind (WonW H E g N ω y)) ≤
      middleWinsW H E g N 𝒲 := by
  let _ := gyreGood.fin; let _ := gyreGood.inh
  have h1 : (mean (unif (Coins p)) fun ω => mean (Env.closed.law (realW H E 𝒲 ω)) fun y => Common.ind (WonW H E g N ω y)) =
      mean (unif (Coins p × KeyDraw × (Fin N → gyreGood.Draw))) fun x =>
        mean (Env.closed.law (realW H E 𝒲 x.1)) fun y => Common.ind (WonW H E g N x.1 y) := by
    rw [mean_unif_prod]; simp only [mean_const]
  rw [h1, middleWinsW, mean_congr _ fun (x : Coins p × KeyDraw × (Fin N → gyreGood.Draw)) _ =>
      mean_split (Env.closed.law (middleW H E g N 𝒲 x.1 x.2.1 x.2.2)) _ fun y => record gyre H E g y.2.1,
    mean_congr _ fun (x : Coins p × KeyDraw × (Fin N → gyreGood.Draw)) _ =>
      mean_split (Env.closed.law (realW H E 𝒲 x.1)) (fun y => WonW H E g N x.1 y) fun y => record gyre H E g y.2.1,
    mean_tsum, mean_tsum]
  refine ENNReal.tsum_le_tsum fun π => ?_
  obtain ⟨Θ, hΘ⟩ := carriesW (H := H) (E := E) hp 𝒲 g N π
  rw [← mean_unif_equiv Θ]
  refine mean_mono _ fun x _ => ?_
  have := hΘ x
  rw [closed_pr_map, closed_pr_map] at this
  exact (ENNReal.toReal_le_toReal (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)).1 this
/-- A valid signature under a stored name, with no excuse, within the caps. -/
def Beaten (H : Bytes → Out) (E : Rho → Mat) (NG N : ℕ) (y : (Bytes × Sig) × State p × Unit) : Prop := ∃ name : Name p,
  Valid H (name.rho, E name.rho) name.t y.1.1 y.1.2 ∧ (∃ i, (y.2.1.stored i name).isSome) ∧ ¬ y.2.1.Excused name y.1.1 ∧
    y.2.1.born.length ≤ NG ∧ (y.2.1.first.map (·.2.2)).sum ≤ N
theorem beaten_le (hp : p.Ok) (𝒲 : Watcher p) (NG N : ℕ) :
    (mean (unif (Coins p)) fun ω => mean (Env.closed.law (realW H E 𝒲 ω)) fun y => Common.ind (Beaten H E NG N y)) ≤
      ∑ g ∈ range NG, middleWinsW H E g N 𝒲 +
        mean (unif (Coins p)) fun ω => mean (Env.closed.law (realW H E 𝒲 ω)) fun y => Common.ind (Lucky gyre H E ω y.2.1) := by
  refine le_trans ?_ (add_le_add_left (sum_le_sum fun g _ => wonW_le hp 𝒲 g N) _)
  rw [← mean_sum, ← mean_add]
  refine mean_mono _ fun ω _ => ?_
  refine le_trans (mean_ind_mono _ (E' := fun y => (∃ g ∈ range NG, WonW H E g N ω y) ∨ Lucky gyre H E ω y.2.1) ?_)
    ((mean_ind_or_le _ _ _).trans (add_le_add_left (mean_ind_exists_le _ _ _) _))
  rintro y hy ⟨name, hv, ⟨i, hi⟩, hx, hb, hn⟩
  by_cases hL : Lucky gyre H E ω y.2.1
  · exact Or.inr hL
  have inv := (invariant p gyre gyreGood H E ω hp).2 _ (realW_reached 𝒲 ω y hy) hL
  have hmem : name.members ∈ y.2.1.born := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hi
    exact (inv.stored i name v (stored_mem hv)).2.2.1
  obtain ⟨g, hg⟩ := List.getElem?_of_mem hmem
  exact Or.inl ⟨g, mem_range.2 ((List.getElem?_eq_some_iff.1 hg).1.trans_le hb), name, hv, ⟨i, hi⟩, hx, hg, hn, hL⟩
end Gyre.Engine.Scheme
