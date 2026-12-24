import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLoops
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Centred.Game.Proof.Sessions.StepsMasks` at the constants of ML-DSA-87.
/-! # Sessions: reading a table early, and the masks of a response -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section General
variable {Z α β σ Q : Type} {V : Z → Type} {R : Q → Type} (ν : (z : Z) → PMF (V z))
/-- Two reads of the table commute. -/
theorem ro_swap (x z : Z) (T : Tab V) (ψ : V x × Tab V → ℝ≥0∞) :
    mean (ro ν x T) (fun r => mean (ro ν z r.2) fun y => ψ (r.1, y.2)) = mean (ro ν z T) fun y => mean (ro ν x y.2) ψ := by
  by_cases e : x = z
  · subst e
    rcases h : T x with _ | v
    · simp only [ro_none ν h, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [ro_some ν (update_self ..), mean_pure, mean_pure]
    · simp only [ro_some ν h, mean_pure]
  · have e1 (v) : update T x v z = T z := update_of_ne (Ne.symm e) ..
    have e2 (w) : update T z w x = T x := update_of_ne e ..
    rcases h : T x with _ | v <;> rcases h' : T z with _ | w
    · simp only [ro_none ν h, ro_none ν h', fun v => ro_none ν ((e1 v).trans h'), fun w => ro_none ν ((e2 w).trans h), mean_map]
      rw [mean_comm]; simp only [update_comm e]
    · simp only [ro_none ν h, ro_some ν h', fun v => ro_some ν ((e1 v).trans h'), mean_map, mean_pure]
    · simp only [ro_some ν h, ro_none ν h', fun w => ro_some ν ((e2 w).trans h), mean_map, mean_pure]
    · simp only [ro_some ν h, ro_some ν h', mean_pure]
/-- A read after the run may be made before it. -/
theorem ro_before (z : Z) (p : Prog Z V α) (T : Tab V) (φ : α × Tab V → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun r => mean (ro ν z r.2) fun y => φ (r.1, y.2)) =
      mean (ro ν z T) fun y => mean (lawWith (ro ν) p y.2) φ := by
  induction p generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind, ih]; exact mean_comm ..
  | ask x k ih => simp only [lawWith, mean_bind, ih]; exact ro_swap ν x z T fun r => mean (lawWith (ro ν) (k r.1) r.2) φ
/-- A point that the run surely reads may be read first. -/
theorem ro_first (z : Z) (p : Prog Z V α) (T : Tab V) (h : ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z ≠ none) :
    lawWith (ro ν) p T = (ro ν z T).bind fun y => lawWith (ro ν) p y.2 := ext_mean fun φ => by
  rw [mean_bind, ← ro_before]
  refine mean_congr _ fun r hr => ?_
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h r hr)
  rw [ro_some ν hv, mean_pure]
/-- The second table holds the first, and new values at points of `P` alone. -/
def Widens (P : Z → Prop) (T T' : Tab V) : Prop := ∀ z, T' z = T z ∨ T z = none ∧ P z
theorem Widens.refl (P : Z → Prop) (T : Tab V) : Widens P T T := fun _ => .inl rfl
theorem Widens.trans {P : Z → Prop} {T T' T'' : Tab V} (h : Widens P T T') (h' : Widens P T' T'') : Widens P T T'' := fun z => by
  rcases h z with e | e
  · rw [← e]; exact h' z
  · exact .inr e
theorem Widens.mono {P P' : Z → Prop} {T T' : Tab V} (h : Widens P T T') (i : ∀ z, P z → P' z) : Widens P' T T' :=
  fun z => (h z).imp_right fun e => ⟨e.1, i z e.2⟩
theorem Widens.keep {P : Z → Prop} {T T' : Tab V} (h : Widens P T T') {z} (e : T z ≠ none) : T' z = T z := (h z).resolve_right fun c => e c.1
theorem Widens.off {P : Z → Prop} {T T' : Tab V} (h : Widens P T T') {z} (e : ¬ P z) : T' z = T z := (h z).resolve_right fun c => e c.2
theorem widens_ro {z : Z} {T : Tab V} {r} (hr : r ∈ (ro ν z T).support) : Widens (· = z) T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, e'⟩ := mem_ro ν hr
  refine ⟨fun y => ?_, by rw [e, update_self]⟩
  by_cases c : y = z
  · subst c
    rcases h : T y with _ | v
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl (by rw [e, update_self, e' v h])
  · exact .inl (by rw [e, update_of_ne c])
theorem widens_run {P : Z → Prop} {p : Prog Z V α} (hp : Runs P (fun _ => True) p) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, Widens P T r.2 := fun r hr =>
  (hp.law (h := ro ν) (J := Widens P T) (fun _ _ hx hs _ hy => hs.trans ((widens_ro ν hy).1.mono fun _ e => e ▸ hx)) (.refl P T) r hr).2
/-- Points that each run reads may be taken as read. -/
theorem coupled_first {Rel : α × Tab V → β → Prop} {q : PMF β} (p : Prog Z V α) (l : List Z)
    (hp : ∀ z ∈ l, ∀ T, ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z ≠ none) (T : Tab V)
    (c : ∀ T', Widens (· ∈ l) T T' → (∀ z ∈ l, T' z ≠ none) → Coupled Rel 1 0 (lawWith (ro ν) p T') q) :
    Coupled Rel 1 0 (lawWith (ro ν) p T) q := by
  induction l generalizing T with
  | nil => exact c T (.refl _ T) nofun
  | cons z l ih =>
    rw [ro_first ν z p T (hp z (by simp) T)]
    refine coupled_draw_left _ fun y hy => ih (fun x hx => hp x (by simp [hx])) _ fun T' f s => c T' ?_ fun x hx => ?_
    · exact ((widens_ro ν hy).1.mono fun _ e => by simp [e]).trans (f.mono fun _ e => by simp [e])
    · rcases List.mem_cons.1 hx with rfl | hx
      · have : y.2 x ≠ none := by rw [(widens_ro ν hy).2]; nofun
        rwa [f.keep this]
      · exact s x hx
/-- What holds of each pass and is kept by the host holds of all passes at the end. -/
theorem each_kept {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} (f : Fin n → Prog Q R α) (P : Fin n → α → σ → Prop)
    (keep : ∀ m v x s, P m v s → ∀ r ∈ (h x s).support, P m v r.2)
    (step : ∀ m s, ∀ r ∈ (lawWith h (f m) s).support, P m r.1 r.2) (s : σ) :
    ∀ r ∈ (lawWith h (each n f) s).support, ∀ m, P m (r.1 m) r.2 := by
  induction n generalizing s with
  | zero => exact fun _ _ m => m.elim0
  | succ n ih =>
    intro r hr m
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine Fin.cases ?_ (fun m => ?_) m
    · exact lawWith_inv (Inv := P 0 x.1) (keep 0 x.1) _ (step 0 s x hx) y hy
    · exact ih (fun m => f m.succ) (fun m => P m.succ) (fun m => keep m.succ) (fun m => step m.succ) x.2 y hy m
theorem coupled_equiv {G : Type} [Fintype G] [Nonempty G] (e : G ≃ G) :
    Coupled (fun a b => b = e a) 1 0 (Common.unif G) (Common.unif G) := by
  have := coupled_map_right (f := e) (Rel := fun a b => b = e a) ((Coupled.refl (Common.unif G)).mono (fun a b h => by rw [h]) le_rfl le_rfl)
  rwa [unif_map_equiv] at this
/-- The second table is the first without the points of `Sec`. -/
def Shows (Sec : Z → Prop) (T T' : Tab V) : Prop := ∀ z, T' z = if Sec z then none else T z
theorem Shows.widens {Sec P : Z → Prop} {T T₁ T' : Tab V} (h : Shows Sec T T') (f : Widens P T T₁) (i : ∀ z, P z → Sec z) : Shows Sec T₁ T' :=
  fun z => by
    rw [h z]; split_ifs with c; exacts [rfl, (f.off fun e => c (i z e)).symm]
/-- One read at an open point, on both tables. -/
theorem coupled_ro {Sec : Z → Prop} {T T' : Tab V} (h : Shows Sec T T') {z : Z} (hz : ¬ Sec z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Shows Sec r.2 r'.2) 1 0 (ro ν z T) (ro ν z T') := by
  have e : T' z = T z := by rw [h z, if_neg hz]
  rcases c : T z with _ | v
  · rw [ro_none ν c, ro_none ν (e.trans c)]
    refine Coupled.map ((Coupled.refl _).mono (fun v v' e => ⟨e, fun y => ?_⟩) le_rfl le_rfl)
    subst e
    by_cases c : y = z
    · subst c; simp [hz]
    · simp only [update_of_ne c]; exact h y
  · rw [ro_some ν c, ro_some ν (e.trans c)]; exact Coupled.pure ⟨rfl, h⟩
end General

variable {Γ : Setting} (key key' : Party Γ.ρ → B32) (ct : Dig) (n : ℕ) (i : Party Γ.ρ)
/-- The reads of the masks that `i` adds for the members of `S`. -/
def maskRun (S : Finset (Party Γ.ρ)) : Table Γ → PMF (Response × Table Γ) :=
  lawWith (ro Ora.law) (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask (key l) ct n)) S i)
/-- The signed sum of the masks over `H`, read off a table. -/
def maskSum (H : Finset (Party Γ.ρ)) (T : Table Γ) : Response :=
  ∑ l ∈ H, if i < l then (T (.mask (key l) ct n)).getD 0 else -(T (.mask (key l) ct n)).getD 0
theorem mem_maskRun {S T r} (hr : r ∈ (maskRun key ct n i S T).support) :
    Widens (fun z => ∃ l ∈ S.erase i, z = .mask (key l) ct n) T r.2 ∧ (∀ l ∈ S.erase i, r.2 (.mask (key l) ct n) ≠ none) ∧
      r.1 = maskSum key ct n i (S.erase i) r.2 := by
  refine ⟨widens_run _ ?_ T r hr, ?_⟩
  · unfold masks forMembers
    refine Runs.bind (Runs.each (P := fun _ _ => True) fun l => Runs.ite (fun e => ?_) fun _ => trivial) fun _ _ => trivial
    exact ⟨⟨l, e, rfl⟩, fun _ => trivial⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  have := each_kept _ (fun l v (T : Table Γ) => l ∈ S.erase i → T (.mask (key l) ct n) = some v)
    (fun l v z T h y hy e => ((widens_ro _ hy).1.keep (by rw [h e]; nofun)).trans (h e)) (fun l T y hy e => by
      rw [if_pos e, lawWith_call] at hy; exact (widens_ro _ hy).2) T x hx
  exact ⟨fun l e => by rw [this l e]; nofun, sum_congr rfl fun l e => by rw [this l e]; rfl⟩
theorem maskSum_widens {P H} {T T' : Table Γ} (f : Widens P T T') (h : ∀ l ∈ H, T (.mask (key l) ct n) ≠ none) :
    maskSum key ct n i H T' = maskSum key ct n i H T := sum_congr rfl fun l e => by rw [f.keep (h l e)]
variable {key key' ct n i} {Sec : Ora Γ → Prop} {S C : Finset (Party Γ.ρ)} {T T' : Table Γ}
/-- All masks outside `C` were read before. -/
theorem masks_read (h : Shows Sec T T') (same : ∀ l ∈ C, key' l = key l ∧ ¬ Sec (.mask (key l) ct n))
    (read : ∀ l ∈ (S \ C).erase i, T (.mask (key l) ct n) ≠ none) :
    Coupled (fun r r' => Shows Sec r.2 r'.2) 1 0 (maskRun key ct n i S T) (maskRun key' ct n i (S ∩ C) T') := by
  simp only [maskRun, masks, forMembers, lawWith_seq]
  refine coupled_bind (coupled_each _ _ (fun _ T T' => Shows Sec T T' ∧ ∀ l ∈ (S \ C).erase i, T (.mask (key l) ct n) ≠ none)
    (fun l _ T T' _ h => ?_) ⟨h, read⟩) fun r r' e => Coupled.pure e.1
  by_cases e : l ∈ S.erase i
  · by_cases c : l ∈ C
    · rw [if_pos e, if_pos (by simp_all), lawWith_call, lawWith_call, (same l c).1]
      exact (coupled_left (coupled_ro _ h.1 (same l c).2) fun _ hr => (widens_ro _ hr).1).mono
        (fun r r' x => ⟨x.1.2, fun l' e' => by rw [x.2.keep (h.2 l' e')]; exact h.2 l' e'⟩) le_rfl le_rfl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h.2 l (by simp_all))
      rw [if_pos e, if_neg (by simp_all), lawWith_call, ro_some _ hv]
      exact Coupled.pure h
  · rw [if_neg e, if_neg (by simp only [mem_erase, mem_inter] at e ⊢; tauto)]
    exact Coupled.pure h
/-- One mask outside `C` is new, so the sum of these masks is uniform. -/
theorem masks_fresh (h : Shows Sec T T') (same : ∀ l ∈ C, key' l = key l ∧ ¬ Sec (.mask (key l) ct n))
    (hid : ∀ l ∈ (S \ C).erase i, Sec (.mask (key l) ct n)) {l₀} (h₀ : l₀ ∈ (S \ C).erase i) (new : T (.mask (key l₀) ct n) = none)
    (lone : ∀ l ∈ (S \ C).erase i, key l = key l₀ → l = l₀) (c : Response) :
    Coupled (fun r r' => Shows Sec r.2 r'.1.2 ∧ r'.2 = c + maskSum key ct n i ((S \ C).erase i) r.2) 1 0 (maskRun key ct n i S T)
      ((maskRun key' ct n i (S ∩ C) T').bind fun r' => (Common.unif Response).map (r', ·)) := by
  have sub {l} (e : l ∈ (S \ C).erase i) : l ∈ S.erase i := by simp_all
  refine coupled_first _ _ ((((S \ C).erase i).erase l₀).toList.map fun l => .mask (key l) ct n) (fun z hz T r hr => ?_) T fun T₁ f s => ?_
  · obtain ⟨l, e, rfl⟩ := List.mem_map.1 hz
    exact (mem_maskRun _ _ _ _ hr).2.1 l (sub (mem_of_mem_erase (mem_toList.1 e)))
  have ne (l) (e : l ∈ ((S \ C).erase i).erase l₀) : (Ora.mask (key l) ct n : Ora Γ) ≠ .mask (key l₀) ct n := fun x =>
    ne_of_mem_erase e (lone l (mem_of_mem_erase e) (by injection x))
  have new₁ : T₁ (.mask (key l₀) ct n) = none := (f.off fun hz => by
    obtain ⟨l, e, x⟩ := List.mem_map.1 hz; exact ne l (mem_toList.1 e) x).trans new
  have h₁ : Shows Sec T₁ T' := h.widens f fun z hz => by
    obtain ⟨l, e, rfl⟩ := List.mem_map.1 hz; exact hid l (mem_of_mem_erase (mem_toList.1 e))
  rw [ro_first _ (.mask (key l₀) ct n) _ T₁ fun r hr => (mem_maskRun _ _ _ _ hr).2.1 l₀ (sub h₀), ro_none _ new₁, PMF.bind_map]
  have swap : ((maskRun key' ct n i (S ∩ C) T').bind fun r' => (Common.unif Response).map (r', ·)) =
      (Common.unif Response).bind fun z => (maskRun key' ct n i (S ∩ C) T').map (·, z) := PMF.bind_comm ..
  rw [swap]
  let c' := c + maskSum key ct n i (((S \ C).erase i).erase l₀) T₁
  refine coupled_bind (coupled_equiv ((if i < l₀ then Equiv.refl _ else Equiv.neg Response).trans (Equiv.addLeft c'))) fun v z e => ?_
  have f₂ : Widens (· = .mask (key l₀) ct n) T₁ (update T₁ (.mask (key l₀) ct n) (some v)) := fun y => by
    by_cases x : y = .mask (key l₀) ct n
    · exact .inr ⟨x ▸ new₁, x⟩
    · exact .inl (update_of_ne x ..)
  have s₁ (l) (x : l ∈ ((S \ C).erase i).erase l₀) : T₁ (.mask (key l) ct n) ≠ none := s _ (List.mem_map.2 ⟨l, mem_toList.2 x, rfl⟩)
  have read (l) (x : l ∈ (S \ C).erase i) : update T₁ (.mask (key l₀) ct n) (some v) (.mask (key l) ct n) ≠ none := by
    by_cases y : l = l₀
    · subst y; simp
    · rw [f₂.keep (s₁ l (mem_erase.2 ⟨y, x⟩))]; exact s₁ l (mem_erase.2 ⟨y, x⟩)
  refine coupled_map_right ((coupled_left (masks_read (h₁.widens f₂ fun _ x => x ▸ hid l₀ h₀) same read)
    fun r hr => (mem_maskRun _ _ _ _ hr).1).mono (fun r r' x => ⟨x.1, ?_⟩) le_rfl le_rfl)
  rw [maskSum_widens _ _ _ _ x.2 read, maskSum, ← add_sum_erase _ _ h₀, update_self, ← maskSum, maskSum_widens _ _ _ _ f₂ s₁, e]
  simp only [c']
  split_ifs <;> simp <;> abel

end Glaze.Game.Sess
