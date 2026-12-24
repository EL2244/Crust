import MoulinTables.Proof.Honest.Often
import MoulinTables.Proof.Honest.Guided
import MoulinCores.Proof.Rate.Whole

/-! # A fresh challenge, a fresh shift, and the values of one attempt -/
noncomputable section
namespace MoulinTables.Rate
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open MoulinCores (Chal bits commitment)
open MoulinCores.Rate (law_fresh)
open scoped ENNReal
variable {p : Profile} {α Z : Type}

/-! ## The challenge -/
def atPoint (mu : Bytes) (w : High) : P Chal := .ask (mu ++ w1Encode w) fun o => .ask (take 48 o) fun o' => .ret (sampleInBall o')
def atMessage (pk : PK) (msg : Bytes) (w : High) : P Chal := .ask pk.encode fun o => .ask (take 64 o ++ msg) fun o' => atPoint (take 64 o') w
theorem point_fresh {mu : Bytes} (hm : mu.length = 64) (w : High) {T : Bytes → Option Out} (h : T (mu ++ w1Encode w) = none)
    (h' : ∀ x : Bytes, x.length = 48 → T x = none) (φ : Chal → ℝ≥0∞) : mean (law (atPoint mu w) T) φ = mean ballLaw φ := by
  rw [atPoint, law_fresh h, mean_bind, ← mean_const (unif Out) (mean ballLaw φ)]
  refine mean_congr _ fun o _ => (congrArg (mean · φ) (law_fresh ?_ _)).trans ?_
  · have l := length_take48 o
    rw [update_of_ne fun e => by have := congrArg List.length e; simp [l, hm, length_w1Encode] at this]
    exact h' _ l
  · rw [mean_bind, ballLaw, mean_map']
    simp only [law, mean_pure]
theorem message_fresh (pk : PK) (msg : Bytes) (w : High) {φ : Chal → ℝ≥0∞} (h1 : ∀ c, φ c ≤ 1) :
    mean ballLaw φ ≤ mean (law (atMessage pk msg w) fun _ => none) φ + 1 / 2 ^ 60 := by
  suffices ∀ k : Bytes, k.length = 1952 → mean ballLaw φ ≤ mean (law (.ask k fun o => .ask (take 64 o ++ msg) fun o' =>
    atPoint (take 64 o') w) fun _ => none) φ + 1 / 2 ^ 60 from this _ pk.length_encode
  intro k a
  refine le_of_le_of_eq ?_ (congrArg (mean · φ + 1 / 2 ^ 60) (law_fresh (x := k) rfl _).symm)
  simp only [mean_bind]
  rw [← mean_add_const]
  refine le_mean _ fun o _ => ?_
  have far (x : Bytes) (h : x.length ≠ 1952) : x ≠ k := fun e => h (e ▸ a)
  rw [law]
  split
  · next o' _ =>
    exact le_add_right (point_fresh (length_take64 _) w (update_of_ne (far _ (by simp [length_take64, length_w1Encode])) ..)
      (fun x l => update_of_ne (far x (by omega)) ..) φ).ge
  · rw [mean_bind, ← mean_const (unif Out) (mean ballLaw φ)]
    refine (mean_le_add_bad (B := fun o' => take 64 o' ∈ ({take 64 o} : Set Bytes)) _ (fun _ => mean_le_one _ h1) fun o' _ n => ?_).trans
      (add_le_add_right ((mean_take_set 64 (by norm_num) _ 1 (by simp)).trans ?_) _)
    · refine (point_fresh (length_take64 _) w ?_ (fun x l => ?_) φ).ge
      · rw [update_of_ne fun e => n (List.append_inj_left e (by simp [length_take64])),
          update_of_ne (far _ (by simp [length_take64, length_w1Encode]))]
      · rw [update_of_ne fun e => by have := congrArg List.length e; simp [l, length_take64] at this; omega, update_of_ne (far x (by omega))]
    · rw [Nat.cast_one]; exact ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by norm_num)) _
/-- Values are drawn, and then the challenge at their candidate. -/
def probe (pk : PK) (msg : Bytes) (ν : PMF Z) (w : Z → High) : P (Z × Chal) := .draw ν fun z => (z, ·) <$> atMessage pk msg (w z)
theorem fixed_probe (H : Bytes → Out) (pk : PK) (msg : Bytes) (ν : PMF Z) (w : Z → High) (φ : Z × Chal → ℝ≥0∞) :
    mean (fixed H (probe pk msg ν w)) φ = mean ν fun z => φ (z, sampleInBall (H (commitment H pk msg (w z)))) :=
  (mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure _ _)
theorem law_map (f : α → Z) (c : P α) (T) (φ : Z → ℝ≥0∞) : mean (law (f <$> c) T) φ = mean (law c T) fun a => φ (f a) := by
  simp only [law_eq_lazy, lazy_eq_lawWith, mean_map]; exact mean_lawWith_map ..
theorem probe_fresh (pk : PK) (msg : Bytes) (ν : PMF Z) (w : Z → High) {φ : Z × Chal → ℝ≥0∞} (h1 : ∀ c, φ c ≤ 1) :
    mean ballLaw (fun c => mean ν fun z => φ (z, c)) ≤ mean (law (probe pk msg ν w) fun _ => none) φ + 1 / 2 ^ 60 := by
  rw [mean_comm, probe, law, mean_bind, ← mean_add_const]
  exact mean_mono _ fun z _ => (message_fresh pk msg (w z) fun _ => h1 _).trans_eq (by rw [law_map])

/-! ## The shift -/
variable {H : Bytes → Out} {key : Key}
/-- A bound under each function for the shifts that reads one new value of it holds in the mean over this value. -/
theorem one_shift {c : Code p α} {V : Vault p} {x} (hx : V.shifts x = none) {φ : α × Vault p → ℝ≥0∞} {ψ : Plus → ℝ≥0∞}
    (h : ∀ G, Ext G V → ∀ r ∈ (lawWith (guided H key G) c V).support, ψ (G x) ≤ φ r) : mean (unif Plus) ψ ≤ mean (lawWith (beside H key) c V) φ := by
  induction c generalizing V with
  | ret a =>
    refine (mean_le _ fun y _ => ?_).trans (Eq.ge (mean_pure _ _))
    have := h (update (fun z => (V.shifts z).getD 0) x y) (fun z u e => by rw [update_of_ne (by rintro rfl; simp [hx] at e)]; simp [e]) (a, V)
      ((PMF.mem_support_pure_iff _ _).2 rfl)
    rwa [update_self] at this
  | draw l k ih =>
    exact (le_mean _ fun b hb => ih b hx fun G e r hr => h G e r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)).trans (mean_bind ..).ge
  | ask y k ih =>
    have step (z) (hz : z ∈ (beside H key y V).support) (G) (e : Ext G z.2) (r) (hr : r ∈ (lawWith (guided H key G) (k z.1) z.2).support) :
        ψ (G x) ≤ φ r := by
      rcases plus_or (H := H) (key := key) y with ⟨κ, l, i, rfl⟩ | o
      · obtain ⟨a, b⟩ := plus_mem.1 hz
        have g : G (κ, l, i) = z.1 := e _ _ (by rw [b]; simp [enter_apply])
        refine h G (fun w u hw => ?_) r ((PMF.mem_support_bind_iff _ _ _).2 ⟨z, (PMF.mem_support_pure_iff _ _).2 (Prod.ext g.symm (by rw [b, draw, g])), hr⟩)
        by_cases e' : w = (κ, l, i)
        · subst e'; exact g.trans (a u hw)
        · exact e w u (by rw [b]; simpa [enter_apply, e'] using hw)
      · exact h G (fun w u hw => e w u ((o V).2 z hz ▸ hw)) r ((PMF.mem_support_bind_iff _ _ _).2 ⟨z, ((o V).1 G).symm ▸ hz, hr⟩)
    refine le_trans ?_ (mean_bind ..).ge
    by_cases hit : y = .inr (.plus x.1 x.2.1 x.2.2)
    · subst hit
      have e : beside H key (.inr (.plus x.1 x.2.1 x.2.2)) V = (unif Plus).map fun u => (u, { V with shifts := enter V.shifts x u }) := by
        show PMF.map _ (lookUp V.shifts x) = _
        rw [lookUp, hx]; exact PMF.map_comp ..
      have step' (u : Plus) := step (u, { V with shifts := enter V.shifts x u }) (e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨u, PMF.mem_support_uniformOfFintype _, rfl⟩)
      rw [e, mean_map]
      refine mean_mono _ fun u _ => le_mean _ fun r hr => ?_
      obtain ⟨G, g, hr⟩ := mem_guided.1 hr
      have := step' u G g r hr
      rwa [g x u (by simp [enter_apply])] at this
    · refine le_mean _ fun z hz => ih z.1 ?_ (step z hz)
      rcases plus_or (H := H) (key := key) y with ⟨κ, l, i, rfl⟩ | o
      · rw [(plus_mem.1 hz).2]; simp only [enter_apply, hx]; exact if_neg fun e => hit (by rw [e])
      · rw [(o V).2 z hz, hx]

/-! ## The values -/
variable (C : Finset p.Party) (v : Choices p) (key)
/-- The vault after two coins, two kits and a nonce. -/
def filled : PMF (Vault p) := do
  let V ← Vault.answer key (.coin 0) {}; let V ← Vault.answer key (.coin 1) V.2
  let V ← Vault.answer key (.kit 0 (v.pool 0)) V.2; let V ← Vault.answer key (.kit 1 (v.pool 1)) V.2
  (·.2) <$> Vault.answer key (.nonce 0 (v.cover 0)) V.2
/-- The vault, the sum of all noises and the shift. -/
def values : PMF (Vault p × Pair × Plus) := joint (filled key v) fun V => joint (whole C (v.points 0) (V.nonces 0).x) fun _ => unif Plus
theorem mean_three {β γ δ : Type} (a : PMF α) (b : PMF β) (c : PMF γ) (d : PMF δ) (F : α → β → γ → δ → ℝ≥0∞) :
    (mean a fun x => mean b fun y => mean c fun z => mean d (F x y z)) = mean d fun w => mean a fun x => mean b fun y => mean c fun z => F x y z w := by
  rw [← mean_comm a d]
  refine congrArg _ (funext fun x => ?_)
  rw [← mean_comm b d]
  exact congrArg _ (funext fun y => mean_comm ..)
theorem filled_nonce (φ : Pair → ℝ≥0∞) : mean (filled key v) (fun V => φ (V.nonces 0).x) = mean Row.three.table φ := by
  simp only [filled, Vault.answer, mean_bind', mean_map', mean_pure', update_self, mean_const]
theorem filled_passes (pass : PassRate) (ok : p.Ok) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (hk : KeyTest key.2) {c : Chal} (hc : Fit c) :
    .ofReal 0.56 ≤ mean (filled key v) fun V => ind (V.Passes key ⟨0, 0, 0⟩ c) := by
  have := pass p key c (v.cover 0) (v.pool 0) ok h1 h2 hk hc
  rw [← mean_ind] at this
  simp only [filled, Vault.answer, mean_bind', mean_map', mean_pure', Vault.Passes, update_self, mean_const,
    update_of_ne (show (0 : Name) ≠ 1 from zero_ne_one)] at this ⊢
  refine this.trans_eq ?_
  iterate 4 refine (mean_three ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem values_good (pass : PassRate) (ok : p.Ok) (sums : (v.points 0).Sums C 0) (sh : (v.points 0).Shared C) (pr : p.Priced v.digits)
    (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (hk : KeyTest key.2) {c : Chal} (hc : Fit c) :
    .ofReal 0.538 ≤ mean (values key C v) (fun z => ind (z.1.Passes key ⟨0, 0, 0⟩ c ∧ Brief z.2.1 ∧ Close key.pub.2 c z.2.1)) +
      mean (drawn C (v.points 0)) fun z => ind ¬ Close key.pub.2 c z.2 := by
  have of (φ : Pair → ℝ≥0∞) : mean (values key C v) (fun z => φ z.2.1) = mean (drawn C (v.points 0)) fun z => φ z.2 := by
    simp only [values, mean_joint, mean_const]
    exact filled_nonce key v fun x => mean (whole C (v.points 0) x) φ
  have a : .ofReal 0.56 ≤ mean (values key C v) fun z => ind (z.1.Passes key ⟨0, 0, 0⟩ c) := by
    simp only [values, mean_joint, mean_const]; exact filled_passes key v pass ok h1 h2 hk hc
  have b := brief_often ok sums sh pr
  rw [← of fun Y => ind ¬ Brief Y] at b
  rw [← of fun Y => ind ¬ Close key.pub.2 c Y, ← mean_add]
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans ?_ (add_le_add_right b _))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← mean_add]
  refine (ENNReal.ofReal_le_ofReal (by norm_num)).trans (a.trans (mean_mono _ fun z _ => ?_))
  refine (ind_mono fun h => ?_).trans ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _))
  exact (Classical.em _).elim (fun b => .inl ((Classical.em _).imp_left fun g => ⟨h, b, g⟩)) .inr

end MoulinTables.Rate
