import RangeKeys.Proof.OuterEuf
import Common.OracleGames.Proof.Mean
import Common.Tools.Encoding
/-! # The verifier under a fixed hash function, and two signatures at one point -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function MeasureTheory
open scoped ENNReal
variable {G : Setting} {Z α β : Type} {V : Z → Type}

/-- A bound by a sum of means that holds at each fixed oracle holds for drawn oracles. -/
theorem averaged_sum [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {ι : Type} (s : Finset ι) (p : Prog Z V Prop)
    (q : ι → Prog Z V Prop) (p' : Prog Z V Prop) (p'' : Prog Z V Bool)
    (h : ∀ g, mean (fixed g p) ind ≤ ∑ i ∈ s, mean (fixed g (q i)) ind + mean (fixed g p') ind +
      mean (fixed g p'') fun b => ind (b = true)) :
    lazy ν p (fun _ => none) True ≤ ∑ i ∈ s, lazy ν (q i) (fun _ => none) True + lazy ν p' (fun _ => none) True +
      lazy ν p'' (fun _ => none) true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e {α : Type} (p : Prog Z V α) (φ) : mean (lazy ν p fun _ => none) φ = ∫⁻ g, mean (fixed g p) φ ∂whole ν :=
    lazy_eq_integral ν p φ _
  have m {α : Type} (p : Prog Z V α) (φ) : Measurable fun g => mean (fixed g p) φ := measurable_fixed p φ
  simp only [← mean_ind_true, ← mean_ind_eq _ true, e]
  rw [← lintegral_finsetSum _ fun i _ => m (q i) _, ← lintegral_add_right _ (m p' _), ← lintegral_add_right _ (m p'' _)]
  exact lintegral_mono h
theorem fixed_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ x ∈ (fixed g p).support, P x := by
  induction p with
  | ret a => intro x hx; simp only [fixed, PMF.support_pure, Set.mem_singleton_iff] at hx; exact hx ▸ h
  | draw p k ih => intro x hx; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx; exact ih b (h b) x hb
  | ask z k ih => exact ih _ (h _)
theorem fixed_each' (g : (z : Z) → V z) {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, fixed_bind, ih, fixed_pure]; rfl
theorem fixed_mapM (g : (z : Z) → V z) {F : α → Prog Z V β} {φ : α → β} (h : ∀ x, fixed g (F x) = .pure (φ x)) (l : List α) :
    fixed g (l.mapM F) = .pure (l.map φ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, fixed_bind, h, ih, PMF.pure_bind, fixed_pure, List.map_cons]
theorem mean_fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) (φ) :
    mean (fixed g (p >>= f)) φ = mean (fixed g p) fun a => mean (fixed g (f a)) φ := by rw [fixed_bind, mean_bind]
theorem mean_fixed_map (g : (z : Z) → V z) (p : Prog Z V α) (f : α → β) (φ) :
    mean (fixed g (f <$> p)) φ = mean (fixed g p) fun a => φ (f a) := by rw [fixed_map, mean_map]
theorem mean_fixed_sample (g : (z : Z) → V z) (p : PMF α) (φ) : mean (fixed g (sample p)) φ = mean p φ :=
  congrArg (mean · φ) (PMF.bind_pure p)
theorem mean_coord {n : ℕ} (p : Fin n → PMF α) (i : Fin n) (φ : α → ℝ≥0∞) : mean (each n p) (fun x => φ (x i)) = mean (p i) φ := by
  rw [mean_each_update p i]; simp
/-- `H` among the fixed oracles. -/
def hashOf (g : (z : Point G) → z.Ans) : (x : Bytes) → Out := fun x => g (.h x)
theorem fixed_hash (g : (z : Point G) → z.Ans) (p : P α) : fixed g (p.via hash) = fixed (V := fun _ => Out) (hashOf g) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _

variable (H : Bytes → Out) (a : Rho × Mat) (pub : Keys G) (f : Forgery G)
def muAt (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))
def Valid (pk : PK) (msg : Bytes) (s : Sig) : Prop := (size (centred s.z) < 524288 - 196 ∧
  s.ct = take 48 (H (muAt H pk msg ++ w1Encode (w1At pk s (H s.ct))))) ∧ weight s.h ≤ 55
/-- The verdicts on the vouches of a card. -/
def verdict (n : Fin G.D) : PMF Prop :=
  fixed (V := fun _ => Out) H (G.Γ.verify (pub (f.who n)) (G.str f.pk f.terms) (f.vouches n))
def Ok (card : Fin G.D → Prop) : Prop := (∀ i, f.who i ∉ G.C → card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧
  ∀ b ∈ f.sigs.map (Valid H f.pk f.msg), b
def pointsAt : List (Vec 6 (ZMod 16)) := f.sigs.map fun s => w1At f.pk s (H s.ct)
theorem mean_passes (φ) : mean (fixed (V := fun _ => Out) H (passes a pub f)) φ =
    mean (each G.D (verdict H pub f)) fun card => φ (Ok H a f card) := by
  rw [passes, mean_fixed_bind, fixed_each']
  refine congrArg _ (funext fun card => ?_)
  rw [mean_fixed_bind, fixed_mapM (φ := Valid H f.pk f.msg) _ (fun _ => rfl), mean_pure]; exact mean_pure _ _
theorem mean_facts (φ) : mean (fixed (V := fun _ => Out) H (facts a pub f)) φ =
    mean (each G.D (verdict H pub f)) fun card => φ ⟨Ok H a f card, pointsAt H f, muAt H f.pk f.msg⟩ := by
  rw [facts, mean_fixed_bind, mean_passes]
  refine congrArg _ (funext fun card => ?_)
  rw [mean_fixed_bind, points, fixed_mapM (φ := fun s => w1At f.pk s (H s.ct)) _ (fun _ => rfl), mean_pure]
  exact mean_pure _ _

/-! ## Two signatures at one point -/
def pick2 (w : List (Vec 5 Fq × Vec 6 (ZMod 16))) : Vec 5 Fq :=
  epsilon fun x => ∃ y ∈ w, ∃ y' ∈ w, y.1 ≠ y'.1 ∧ y.2 = y'.2 ∧ x = y.1 - y'.1
def Short (A : Mat) (x : Vec 5 Fq) : Prop :=
  (x, -A.app x) ≠ 0 ∧ A.app x + -A.app x = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred (-A.app x)) ≤ 1047554
theorem short_of_twice {card} (ok : Ok H a f card) (hA : f.pk.A = a.2) (h : ¬ (pointsAt H f).Nodup) :
    Short a.2 (pick2 (f.sigs.map fun s => (s.z, w1At f.pk s (H s.ct)))) := by
  have valid : ∀ s ∈ f.sigs, Valid H f.pk f.msg s := fun s hs => ok.2.2.2 _ (List.mem_map_of_mem hs)
  have ct : ∀ s ∈ f.sigs, ∀ s' ∈ f.sigs, w1At f.pk s (H s.ct) = w1At f.pk s' (H s'.ct) → s.ct = s'.ct := fun s hs s' hs' e => by
    refine (valid s hs).1.2.trans ?_
    rewrite [e]; exact (valid s' hs').1.2.symm
  have ex : ∃ x, ∃ y ∈ f.sigs.map fun s => (s.z, w1At f.pk s (H s.ct)), ∃ y' ∈ f.sigs.map fun s => (s.z, w1At f.pk s (H s.ct)),
      y.1 ≠ y'.1 ∧ y.2 = y'.2 ∧ x = y.1 - y'.1 := by
    by_contra hn
    refine h (ok.2.2.1.map_on fun s hs s' hs' e => ?_)
    have hz : s.z = s'.z := by
      by_contra hz; exact hn ⟨_, _, List.mem_map_of_mem hs, _, List.mem_map_of_mem hs', hz, e, rfl⟩
    have hc := ct s hs s' hs' e
    have hh : s.h = s'.h := hints_eq (o := H s.ct) hz (e.trans (by rw [hc]))
    cases s; cases s'; simp_all
  obtain ⟨y, hy, y', hy', hz, e, hx⟩ := epsilon_spec ex
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
  obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hy'
  rw [pick2, hx, ← hA]
  exact two_signatures (o := H s.ct) (e.trans (by rw [ct s hs s' hs' e])) (valid s hs).1.1 (valid s' hs').1.1 hz
/-- The game of MSIS, on the oracles of the protocol. -/
def msisGame (𝒜 : Adversary G) : O G Prop := do
  let a ← sample (unif (Rho × Mat)); let e ← play a 𝒜
  (fun w => Short a.2 (pick2 w)) <$>
    (e.f.sigs.mapM fun σ => do pure (σ.z, (← recompute call e.f.pk e.f.msg σ).2.1) : P _).via hash
theorem msis_eq (𝒜 : Adversary G) :
    World.rom.msis65 (toMsis 𝒜) = (lazy Point.law (msisGame 𝒜) (fun _ => none) True).toReal := by
  rw [← lazy_down]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  have run (a : Rho × Mat) : toMsis 𝒜 a = (Prod.fst <$> down (play a 𝒜) fun _ => none) >>= fun e =>
      (e.f.sigs.mapM fun σ => do pure (σ.z, (← recompute call e.f.pk e.f.msg σ).2.1) : P _) >>= fun w =>
        pure (pick2 w, -a.2.app (pick2 w)) := rfl
  show (sample (unif (Rho × Mat)) >>= fun a => (toMsis 𝒜 a : P _) >>= fun x => pure (x ≠ 0 ∧ a.2.app x.1 + x.2 = 0 ∧
    size (centred x.1) ≤ 1048182 ∧ size (centred x.2) ≤ 1047554) : P Prop) = _
  simp only [run, msisGame, down_bind, down_hash, down_sample, down_map, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc,
    Functor.map_map, pure_bind]
  simp only [bind_pure_comp]
  rfl
end RangeKeys
