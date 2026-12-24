import MoulinTables.Proof.Swap.Ratio
import LargeTables.Proof.Signer.Plan

/-! # The response first: the walk along one list -/
noncomputable section
namespace LargeTables.Signer.Swap
open MoulinTables MoulinTables.Swap
open Common Common.KeyOnly Function Classical
open MoulinCores (Chal redraw redraw_redraw redraw_comm)
open scoped ENNReal
variable {F : Form} {p : Profile} (ball : Seed → Out) (k : Public)

abbrev Plans (F : Form) := Name → Option (Name × Chal × F.M × Option Pair)
abbrev Shifts (p : Profile) := p.Toss × Listing p × ℕ → Option Plus
/-- The reply of a pass, given the smoothed value. -/
def cell (s : Seen F p) (a : Name) (c : Chal) (z : Pair) : PMF (Vec 5 Fq) := let y := s.commit a
  (fun Z => modq Z.1 - y.2.1) <$> given (y.1.rest F.row z) (image k.1.2 · = y.2.2 + k.1.2.app y.2.1 + scale c k.2)
/-- The same before the test. -/
def mix (s : Seen F p) (a : Name) (c : Chal) : PMF (Vec 5 Fq) := (prior F.row (s.commit a).1).bind (cell k s a c)
def chal (u : Early F p) (a : Name) : Option Chal := if u.seen.commits a = none then none else pickOf ball (u.values a)
def forget (plans : Plans F) (κ : Name) : Option (Name × Chal × F.M × Bool) := (plans κ).map fun π => (π.1, π.2.1, π.2.2.1, π.2.2.2.isSome)
/-- The state of the simulator, for the responses `m`. -/
def mk (u : Early F p) (m : Name → Vec 5 Fq) (T : Shifts p) (P : Name → Option (Name × Chal × F.M × Bool)) : Blind F p :=
  ⟨u.seen.cover, u.seen.face, fun a => ⟨u.values a, chal ball u a, m a⟩, P, T⟩
def fill (κ : p.Toss) (l : Listing p) : Shifts p → ℕ → Drawn → Shifts p
  | T, _, [] => T
  | T, i, d :: o => fill κ l (update T (κ, l, i) (some d.1)) (i + 1) o
theorem fill_eq (κ : p.Toss) (l : Listing p) (o : Drawn) : ∀ (T : Shifts p) i z, fill κ l T i o z =
    if z.1 = κ ∧ z.2.1 = l ∧ i ≤ z.2.2 then (o[z.2.2 - i]?.map (·.1)).or (T z) else T z := by
  induction o with
  | nil => intro T i z; simp [fill]
  | cons d o ih =>
    rintro T i ⟨κ', l', j⟩
    rw [fill, ih]
    by_cases h : κ' = κ ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := h
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h.ne, h.not_ge, show ¬ i + 1 ≤ j by omega]
      · simp
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
        simp [show i + n + 1 - (i + 1) = n by omega, show i + n + 1 - i = n + 1 by omega, show i ≤ i + n + 1 by omega,
          show i + n + 1 ≠ i by omega]
    · have e : ¬ (κ' = κ ∧ l' = l ∧ j = i) := fun e => h ⟨e.1, e.2.1⟩
      simp only [← and_assoc, h, false_and, if_false]
      exact update_of_ne (by simpa using e) ..
theorem forget_update (plans : Plans F) (κ a c D z) : forget (update plans κ (some (a, c, D, z))) = update (forget plans) κ (some (a, c, D, z.isSome)) :=
  funext fun κ' => by by_cases h : κ' = κ <;> simp [forget, h]
theorem mean_redraw {ι β : Type} (a : ι) (P : PMF β) (μ : PMF (ι → β)) (g : (ι → β) → ℝ≥0∞) :
    mean (redraw a P μ) g = mean μ fun m => mean P fun y => g (update m a y) := by simp only [redraw, mean_bind, mean_map]
theorem mean_redraw_bind {ι β γ : Type} (a : ι) (P : PMF γ) (c : γ → PMF β) (μ : PMF (ι → β)) (g : (ι → β) → ℝ≥0∞) :
    mean P (fun z => mean (redraw a (c z) μ) g) = mean (redraw a (P.bind c) μ) g := by
  simp only [mean_redraw, mean_bind]; exact mean_comm _ _ _

/-- The outcome that a plan holds. -/
abbrev outcome (plans : Plans F) (κ : Name) : Option Pair := (plans κ).bind (·.2.2.2)
/-- What a walk leaves. -/
structure Walked (u : Early F p) (rest : List Position) (live : Bool) (plans : Plans F) (μ : PMF (Name → Vec 5 Fq)) (o : Drawn) (plans' : Plans F)
    (μ' : PMF (Name → Vec 5 Fq)) : Prop where
  off : ∀ κ ∉ rest.map (·.kit), plans' κ = plans κ
  inside : ∀ (j : ℕ) (x : Position) π, rest[j]? = some x → plans' x.kit = some π → live = true ∧ π.1 = x.attempt ∧ (o.map (·.2))[j]? = some (some π.2.1) ∧
    (∀ j' < j, ∀ y : Position, rest[j']? = some y → outcome plans' y.kit = none) ∧ ∀ z, π.2.2.2 = some z → redraw π.1 (cell k u.seen π.1 π.2.1 z) μ' = μ'
  keeps : ∀ a P, (∀ x ∈ rest, plans' x.kit ≠ none → x.attempt ≠ a) → redraw a P μ = μ → redraw a P μ' = μ'

variable {ball k}
theorem walk_le (u : Early F p) (l : Listing p) (κ : p.Toss) (W : ℝ≥0∞) : ∀ (rest : List Position) (i : ℕ) (live : Bool) (plans : Plans F) (T : Shifts p)
    (μ : PMF (Name → Vec 5 Fq)), (∀ j, i ≤ j → T (κ, l, j) = none) → (rest.map (·.attempt)).Nodup → (rest.map (·.kit)).Nodup →
    (∀ x ∈ rest, u.seen.commits x.attempt ≠ none ∧ plans x.kit = none ∧
      ∀ c, chal ball u x.attempt = some c → redraw x.attempt (mix k u.seen x.attempt c) μ = μ) →
    ∀ (f : Option (Writes × Drawn × Plans F) → ℝ≥0∞) (G : Writes × Blind F p → ℝ≥0∞),
    f none = 0 → (∀ w μ', Walked k u rest live plans μ w.2.1 w.2.2 μ' →
      f (some w) ≤ W * mean μ' fun m => G (w.1, mk ball u m (fill κ l T i w.2.1) (forget w.2.2))) →
    mean (earlyWalk ball k (coinTest F) True u l rest live plans) f ≤
      W * mean μ fun m => mean (blindWalk k.1.2 l κ rest i live (mk ball u m T (forget plans))) G
  | [], i, live, plans, T, μ, _, _, _, _, f, G, _, h => by
    simp only [earlyWalk, blindWalk, pure, mean_pure]
    exact h ([], [], plans) μ ⟨fun _ _ => rfl, by simp, fun _ _ _ e => e⟩
  | x :: rest, i, live, plans, T, μ, hT, na, nk, hx, f, G, f0, h => by
    simp only [List.map_cons, List.nodup_cons] at na nk
    obtain ⟨xc, xp, xm⟩ := hx x (.head _)
    have hc : chal ball u x.attempt = pickOf ball (u.values x.attempt) := if_neg xc
    have look (y : Plus) (j) (hj : i + 1 ≤ j) : update T (κ, l, i) (some y) (κ, l, j) = none := by
      rw [update_of_ne (by simp; omega)]; exact hT j (by omega)
    have next (y : Plus) (o : Fin 16 → Out) (live' : Bool) (plans' : Plans F) (μ' : PMF (Name → Vec 5 Fq)) (hp : ∀ z ∈ rest, plans' z.kit = none)
        (hm : ∀ a P, a ≠ x.attempt → redraw a P μ = μ → redraw a P μ' = μ')
        (lv : ∀ (w : Writes × Drawn × Plans F) μ'', Walked k u rest live' plans' μ' w.2.1 w.2.2 μ'' → Walked k u (x :: rest) live plans μ ((y, pickOf ball o) :: w.2.1) w.2.2 μ'') :
        mean (Option.map (fun w => (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2)) <$>
          earlyWalk ball k (coinTest F) True u l rest live' plans') f ≤ W * mean μ' fun m =>
          mean (blindWalk k.1.2 l κ rest (i + 1) live' (mk ball u m (update T (κ, l, i) (some y)) (forget plans'))) fun w =>
            G (opened k.1.2 l x y o :: w.1, w.2) := by
      rw [PMF.monad_map_eq_map, mean_map]
      refine walk_le u l κ W rest (i + 1) live' plans' _ μ' (look y) na.2 nk.2 (fun z hz => ⟨(hx z (.tail _ hz)).1, hp z hz, fun c e =>
        hm _ _ (fun e => na.1 (e ▸ List.mem_map_of_mem hz)) ((hx z (.tail _ hz)).2.2 c e)⟩) _ _ f0 fun w μ'' lw => h _ μ'' (lv w μ'' lw)
    have look0 : lookUp T (κ, l, i) = (fun y => (y, update T (κ, l, i) (some y))) <$> unif Plus := by
      simp only [lookUp, hT i le_rfl, Option.elim]; congr!
    have dead (y : Plus) (o : Fin 16 → Out) := next y o false plans μ (fun z hz => (hx z (.tail _ hz)).2.1) (fun _ _ _ e => e) fun w μ'' lw =>
      ⟨fun κ' hκ => lw.off κ' fun m => hκ (.tail _ m), fun j z π hz hπ => by
        cases j with
        | zero => obtain rfl : x = z := Option.some.inj hz; rw [lw.off _ nk.1, xp] at hπ; cases hπ
        | succ j => exact absurd (lw.inside j z π hz hπ).1 (by simp), fun a P ha => lw.keeps a P fun z hz => ha z (.tail _ hz)⟩
    simp only [earlyWalk, blindWalk]
    dsimp only [mk] at dead ⊢
    rw [look0]
    cases live
    · simp only [bind, pure, mean_bind, mean_pure, PMF.monad_map_eq_map, mean_map, Bool.false_eq_true, if_false, Option.elim, Bool.false_and,
        mean_const] at dead ⊢
      rw [mean_comm μ, ← mean_mul]
      refine mean_mono _ fun y _ => ?_
      rw [mean_comm μ, ← mean_mul]
      exact mean_mono _ fun o _ => dead y o
    simp only [bind, pure, mean_bind, mean_pure, PMF.monad_map_eq_map, mean_map, if_true, hc, Bool.true_and] at dead ⊢
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun y _ => ?_
    cases e' : pickOf ball (u.values x.attempt) with
    | none =>
      have := dead y (u.values x.attempt)
      simpa only [e', Option.elim, Option.isSome_none, Bool.false_eq_true, if_false, Bool.false_and, mean_const, mean_map] using this
    | some c =>
      simp only [Option.elim, true_and, Option.isSome_some, if_true, Option.getD_some, Bool.true_and]
      split_ifs
      swap
      · simp only [mean_pure, f0, zero_le]
      simp only [mean_bind, coinTest, bind]
      rw [mean_comm μ, ← mean_mul]
      refine mean_mono _ fun D _ => ?_
      rw [mean_comm μ, ← mean_mul]
      refine mean_mono _ fun b _ => ?_
      have lv (z : Option Pair) (μ' : PMF (Name → Vec 5 Fq)) (hm : ∀ a P, a ≠ x.attempt → redraw a P μ = μ → redraw a P μ' = μ')
          (hz : ∀ z', z = some z' → redraw x.attempt (cell k u.seen x.attempt c z') μ' = μ') (w : Writes × Drawn × Plans F) μ''
          (lw : Walked k u rest z.isNone (update plans x.kit (some (x.attempt, c, D, z))) μ' w.2.1 w.2.2 μ'') :
          Walked k u (x :: rest) true plans μ ((y, pickOf ball (u.values x.attempt)) :: w.2.1) w.2.2 μ'' := by
        have hd : w.2.2 x.kit = some (x.attempt, c, D, z) := by rw [lw.off _ nk.1, update_self]
        refine ⟨fun κ' hκ => ?_, fun j v π hv hπ => ?_, fun a P ha e => lw.keeps a P (fun v hv => ha v (.tail _ hv))
          (hm a P (ha x (.head _) (by simp [hd])).symm e)⟩
        · rw [lw.off κ' fun m => hκ (.tail _ m), update_of_ne fun e : κ' = x.kit => hκ (by simp [e])]
        · cases j with
          | zero =>
            obtain rfl : x = v := Option.some.inj hv
            obtain rfl := Option.some.inj (hd.symm.trans hπ)
            exact ⟨rfl, rfl, by simp [e'], by simp, fun z' e => lw.keeps _ _ (fun v hv _ (e : v.attempt = x.attempt) => na.1 (e ▸ List.mem_map_of_mem hv)) (hz z' e)⟩
          | succ j =>
            obtain ⟨a1, a2, a3, a4, a5⟩ := lw.inside j v π hv hπ
            refine ⟨rfl, a2, by simpa using a3, fun j' hj t ht => ?_, a5⟩
            cases j' with
            | zero => obtain rfl : x = t := Option.some.inj ht; simpa [outcome, hd] using a1
            | succ j' => exact a4 j' (by omega) t ht
      have hp (z) (v) (hv : v ∈ rest) : update plans x.kit (some (x.attempt, c, D, z)) v.kit = none := by
        rw [update_of_ne fun e : v.kit = x.kit => nk.1 (e ▸ List.mem_map_of_mem hv)]; exact (hx v (.tail _ hv)).2.1
      cases b
      · simp only [Bool.false_eq_true, if_false, pure, mean_pure]
        have := next y _ true _ μ (hp none) (fun _ _ _ e => e) (lv none μ (fun _ _ _ e => e) nofun)
        simpa only [forget_update, mk, e', PMF.monad_map_eq_map, mean_map, Option.isNone_none, Option.isSome_none, Bool.not_false] using this
      · have := fun z => next y _ false _ (redraw x.attempt (cell k u.seen x.attempt c z) μ) (hp (some z))
          (fun a P ha e => by rw [redraw_comm ha, e]) (lv (some z) _ (fun a P ha e => by rw [redraw_comm ha, e])
            fun z' e => by rw [← Option.some.inj e, redraw_redraw])
        have s := mean_mono (prior F.row (u.seen.commit x.attempt).1) fun z _ => this z
        simp only [forget_update, Option.isSome_some] at s
        rw [mean_mul, mean_redraw_bind, ← mix, xm c (hc.trans e')] at s
        simpa only [prior, mk, e', if_true, mean_bind, PMF.monad_map_eq_map, mean_map, Option.isNone_some, Bool.not_true] using s

end LargeTables.Signer.Swap
