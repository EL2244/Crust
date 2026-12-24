import Gyre.Keyed.Quantum.Proof.HideStep
import Gyre.Keyed.Quantum.Proof.ConcealTop
import Gyre.Keyed.Quantum.Proof.Lazy
/-! # A whole run of world false on the tables and on the shifted tables

The two runs give a player the same replies until the shifted run meets a clash or shows a moved value, and such a run stays
so. Hence a player names a hidden value on the shifted tables at most as often as it names that value plus the offset on the
tables. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

section General
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → Prog Z V (R x × σ)} {g' g : (z : Z) → V z}
  {L : σ → σ → Prop} {D : σ → Prop}
theorem serve_stays (stay : ∀ x s, D s → ∀ y ∈ (fixed g' (h x s)).support, D y.2) (P : Prog Q R α) :
    ∀ s, D s → ∀ r ∈ (fixed g' (P.serve h s)).support, D r.2 := by
  induction P with
  | ret a => intro s hs r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
  | draw q k ih => intro s hs r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s hs r hb
  | ask x k ih =>
    intro s hs r hr
    rw [Prog.serve, Common.fixed_bind'] at hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 y.2 (stay x s hs y hy) r hb
/-- One host on two tables serves a program alike until the first run is given up. -/
theorem serve_coupled (stay : ∀ x s, D s → ∀ y ∈ (fixed g' (h x s)).support, D y.2)
    (step : ∀ x s' s, L s' s → Coupled (fun y' y => (y'.1 = y.1 ∧ L y'.2 y.2) ∨ D y'.2) 1 0 (fixed g' (h x s')) (fixed g (h x s)))
    (P : Prog Q R α) : ∀ s' s, L s' s →
    Coupled (fun r' r => (r'.1 = r.1 ∧ L r'.2 r.2) ∨ D r'.2) 1 0 (fixed g' (P.serve h s')) (fixed g (P.serve h s)) := by
  induction P with
  | ret a => exact fun s' s hs => Coupled.pure (.inl ⟨rfl, hs⟩)
  | draw q k ih =>
    exact fun s' s hs => (Coupled.bind (k₂ := 1) (ε₂ := 0) (Coupled.refl q) fun a b e => e ▸ ih a s' s hs).mono
      (fun _ _ => id) (by simp) (by simp)
  | ask x k ih =>
    intro s' s hs
    rw [Prog.serve, Prog.serve, Common.fixed_bind', Common.fixed_bind']
    refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (step x s' s hs) fun y' y e => ?_).mono (fun _ _ => id) (by simp) (by simp)
    rcases e with ⟨e, l⟩ | d
    · rw [e]; exact ih y.1 y'.2 y.2 l
    · exact Coupled.of_supports fun r' hr _ _ => .inr (serve_stays stay _ _ d r' hr)
end General

variable (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The invariant at a state of the host. -/
def SoundH (T : Table p π) (s : HState p π) : Prop := Sound T (withU z s.1) (nth ω.2) ((1 : Stage) = 3) enc s.2.1 s.2.2
/-- The shifted run is at the shifted state, and the shift moves nothing shown. -/
def Beside (δ : Shift p) (T : Table p π) (s' s : HState p π) : Prop :=
  s' = δ.hst s ∧ ¬ Clash s.2.2 ∧ SoundH z ω enc T s ∧ SoundH z ω enc (δ.table z T) s' ∧ δ.Live s.2.1
/-- The run has met a clash, or it shows a moved value. -/
def Gone (δ : Shift p) (T : Table p π) (s : HState p π) : Prop := Clash s.2.2 ∨ SoundH z ω enc T s ∧ ¬ δ.Live s.2.1
/-- The state of the host after a move. -/
def wrap (s : HState p π) (y : Sent p π × Mem p π × Log p π) : Sent p π × HState p π :=
  if Clash y.2.2 then ({}, s.1, s.2.1, y.2.2) else (y.1, s.1, y.2)
theorem hsend_clash (mv : Move p π) {s : HState p π} (hc : Clash s.2.2) : hsend z ω enc mat Γ H E mv s = pure ({}, s) := by
  unfold hsend host
  dsimp only
  rw [if_pos hc]; rfl
theorem hsend_move (mv : Move p π) {s : HState p π} (hc : ¬ Clash s.2.2) :
    hsend z ω enc mat Γ H E mv s = wrap s <$> moveAt 1 (withU z s.1) ω enc mat Γ H E mv s.2.1 s.2.2 := by
  unfold hsend host
  dsimp only
  rw [if_neg hc, Functor.map_map]
  refine congrArg (· <$> _) (funext fun y => ?_)
  unfold wrap
  split <;> rfl
theorem fixed_read (T : Table p π) (s : HState p π) (x : In p π) :
    fixed T ((·, s) <$> hread z false s x) = PMF.pure (evalT T (hread z false s x), s) := by
  rw [fixed_map, fixed_evalT T (noDraw_hread ..), PMF.pure_map]

variable {enc ω} (he : Function.Injective enc) (hω : Function.Injective ω.2) (δ : Shift p)
include he hω
theorem gone_stays (T : Table p π) (x) (s : HState p π) (hs : Gone z ω enc δ T s) :
    ∀ y ∈ (fixed T ((hostH z ω enc mat Γ H E).answer false x s)).support, Gone z ω enc δ T y.2 := by
  have read (x : In p π) : ∀ y ∈ (fixed T ((·, s) <$> hread z false s x)).support, Gone z ω enc δ T y.2 := fun y hy => by
    rw [fixed_read] at hy; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact hs
  cases x with
  | ask x => exact read x
  | look x => exact read x
  | send mv =>
    intro y hy
    change y ∈ (fixed T (hsend z ω enc mat Γ H E mv s)).support at hy
    by_cases hc : Clash s.2.2
    · rw [hsend_clash z ω enc mat Γ H E mv hc] at hy
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact hs
    obtain ⟨S, hL⟩ := hs.resolve_left hc
    rw [hsend_move z ω enc mat Γ H E mv hc, fixed_map] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    unfold wrap
    split
    · exact .inl ‹_›
    · exact .inr ⟨(support_of_onT (move_kept S he (apart_of hω) mat Γ H E mv) hw).resolve_left ‹_›,
        fun h => hL (((support_of_onT (move_keeps mat Γ H E S he (apart_of hω) mv) hw).resolve_left ‹_›).live h)⟩
theorem beside_step (hd : DriveSim) (hl : DealSim) (T : Table p π) (x) (s' s : HState p π) (hs : Beside z ω enc δ T s' s) :
    Coupled (fun y' y => (y'.1 = y.1 ∧ Beside z ω enc δ T y'.2 y.2) ∨ Gone z ω enc δ (δ.table z T) y'.2) 1 0
      (fixed (δ.table z T) ((hostH z ω enc mat Γ H E).answer false x s')) (fixed T ((hostH z ω enc mat Γ H E).answer false x s)) := by
  have read (x : In p π) : Coupled (fun y' y => (y'.1 = y.1 ∧ Beside z ω enc δ T y'.2 y.2) ∨ Gone z ω enc δ (δ.table z T) y'.2) 1 0
      (fixed (δ.table z T) ((·, s') <$> hread z false s' x)) (fixed T ((·, s) <$> hread z false s x)) := by
    rw [fixed_read, fixed_read]
    refine Coupled.pure (.inl ⟨?_, hs⟩)
    obtain ⟨rfl, -, -, -, hL⟩ := hs
    have e := adv_read δ z T s.1 0 (all := false = true ∧ ¬ Clash s.2.2) (fun h => by cases h.1) hL.quiet x
    cases x <;> first | exact e | rfl
  cases x with
  | ask x => exact read x
  | look x => exact read x
  | send mv =>
    obtain ⟨rfl, hc, S, S', hL⟩ := hs
    change Coupled _ 1 0 (fixed _ (hsend z ω enc mat Γ H E mv _)) (fixed T (hsend z ω enc mat Γ H E mv s))
    rw [hsend_move z ω enc mat Γ H E mv (s := δ.hst s) hc, hsend_move z ω enc mat Γ H E mv hc, fixed_map, fixed_map]
    refine Coupled.map ((Coupled.on_supports (move_coupled mat Γ H E hd hl δ z s.1 he S hL mv)).mono ?_ le_rfl le_rfl)
    rintro y' y ⟨r, hy', hy⟩
    by_cases c' : Clash y'.2.2
    · exact .inr (.inl (by unfold wrap; rw [if_pos c']; exact c'))
    have K' : SoundH z ω enc (δ.table z T) (δ.uni s.1, y'.2) :=
      (support_of_onT (move_kept S' he (apart_of hω) mat Γ H E mv) hy').resolve_left c'
    have w' : wrap (δ.hst s) y' = (y'.1, δ.uni s.1, y'.2) := if_neg c'
    rw [w']
    by_cases l' : δ.Live y'.2.1
    swap
    · exact .inr (.inr ⟨K', l'⟩)
    obtain ⟨e₁, e₂, e₃⟩ := r.resolve_right fun h => h.elim c' fun h => h l'
    have c : ¬ Clash y.2.2 := e₃ ▸ c'
    have w : wrap s y = (y.1, s.1, y.2) := if_neg c
    rw [w]
    exact .inl ⟨e₁, Prod.ext rfl (Prod.ext e₂ e₃), c, (support_of_onT (move_kept S he (apart_of hω) mat Γ H E mv) hy).resolve_left c,
      K', (δ.live_mem _).1 (e₂ ▸ l')⟩
/-- The two runs from the start. -/
theorem run_coupled (hd : DriveSim) (hl : DealSim) (T : Table p π) (u : Party p → Party p → Key)
    (P : Hide.Player (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π)) α) :
    Coupled (fun r' r => (r'.1 = r.1 ∧ Beside z ω enc δ T r'.2 r.2) ∨ Gone z ω enc δ (δ.table z T) r'.2) 1 0
      (fixed (δ.table z T) (P.serve ((hostH z ω enc mat Γ H E).answer false) (δ.uni u, .empty, [])))
      (fixed T (P.serve ((hostH z ω enc mat Γ H E).answer false) (u, .empty, []))) := by
  by_cases hL : δ.Live (Mem.empty (p := p) (π := π))
  · exact serve_coupled (gone_stays z mat Γ H E he hω δ _) (beside_step z mat Γ H E he hω δ hd hl T) P _ _
      ⟨rfl, by simp [Clash], sound_empty .., sound_empty .., hL⟩
  · exact Coupled.of_supports fun r' hr _ _ => .inr
      (serve_stays (gone_stays z mat Γ H E he hω δ _) P (δ.uni u, .empty, []) (.inr ⟨sound_empty .., hL⟩) r' hr)
end Gyre.Keyed.Typed.Lifted
