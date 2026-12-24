import QuantumRewinding.ClockOracleRead
import QuantumRewinding.DataFillGames
/-! The main theorem with the clock. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Clock
variable {T : Type} [Fintype T] (c : Clock T) {n k : ℕ}
theorem rd_fix {ι : E →ₗ[ℂ] F} {P : E →ₗ[ℂ] E} (h : ι ∘ₗ P = ι) (g : ℝ) (Mk : T → F →ₗ[ℂ] F) (η μ : ℝ) (m : ℕ) :
    c.rd g Mk ι η μ n m k ∘ₗ P = c.rd g Mk ι η μ n m k := by
  rw [rd, comp_assoc]; congr 1
  ext1 x; ext1 j; simp only [pre, comp_apply, col_ap, LinearMap.smul_apply, show ι (P x) = ι x from LinearMap.congr_fun h x]
theorem a3_mul (X Y : F →ₗ[ℂ] F) : c.a3 n k X * c.a3 n k Y = c.a3 n k (X * Y) := rfl
theorem a3_zero : c.a3 n k (0 : F →ₗ[ℂ] F) = 0 := rfl
theorem ft_pos (g : ℝ) (Mk : T → F →ₗ[ℂ] F) (ι : E →ₗ[ℂ] F) (μ : ℝ) : Pos (c.ft g Mk ι μ n) := test_pos.conj _
theorem ft_Pi (g : ℝ) (Mk : T → E →ₗ[ℂ] E) {P : E →ₗ[ℂ] E} (h : Proj P) (μ : ℝ) (x : E) :
    ev (c.ft g Mk P μ n) (P x) = ev (c.ft g Mk P μ n) x := by simp only [ft, ev_conj, comp_apply, h.ap]
end Clock
theorem Proj.piso {P : E →ₗ[ℂ] E} (h : Proj P) : PIso P := piso_of (Θ := P) (by rw [sym_adj h.sym]; exact h.idem) h.idem

/-- Parameters of the clock: n segments, vertices v, bb = 2^(b̄/2), and the parameters of Tests and reads. -/
structure CPar (M : Data) (𝒜 : Adv M.A M.Pt M.Val) where
  hr : 0 < M.rb
  ψ : AddChar M.K ℂ
  (δ εh bb q' : ℝ)
  n : ℕ
  v : Fin (𝒜.q + 1) → Fin (n + 1)
  (sT sR μT μR : M.Pt → ℝ)
  (nT nR : M.Pt → ℕ)
  (n' m k' : ℕ)

namespace CPar
open Classical
variable {M : Data} {𝒜 : Adv M.A M.Pt M.Val} (P : CPar M 𝒜)
def τ0 : ℝ := P.δ / (10 * Lam 𝒜.q M.rb ^ 2)
def η' : ℝ := P.δ / (36 * M.d)
def τT (z : M.Pt) : ℝ := P.τ0 / (dens M.ok z * P.sT z)
def τR (z : M.Pt) : ℝ := P.τ0 / (dens M.ok z * P.sR z)
/-- g₀ with ϖ = 1/32 at test sites and ϖ = 1 at read sites. -/
def gT (z : M.Pt) : ℝ := g0 (dens M.ok z) (1 / 32) (Lam 𝒜.q M.rb) P.n P.q'
def gR (z : M.Pt) : ℝ := g0 (dens M.ok z) 1 (Lam 𝒜.q M.rb) P.n P.q'
abbrev c : Clock (Fin (𝒜.q + 1)) := 𝒜.clock P.hr P.n P.v
def mk' (z : M.Pt) (t : Fin (𝒜.q + 1)) : M.Hs →ₗ[ℂ] M.Hs := fr ((𝒜.frames P.hr).A t) (cell z (avg (M.ok z)))
/-- The assumptions of the clock form on segments, sites and q'. -/
structure Base : Prop where
  d1 : 1 ≤ M.d
  q1 : 1 ≤ 𝒜.q
  δ0 : 0 < P.δ
  δ1 : P.δ ≤ 1
  n : 2 * √𝒜.q + √M.rb ≤ P.n
  mono : Monotone P.v
  top : ∀ t, P.v t = Fin.last P.n ↔ t = Fin.last 𝒜.q
  seg : ∀ j, ((univ.filter fun t => P.v t = j).card : ℝ) ≤ 2 * 𝒜.q / P.n + 2
  r1 : 1 ≤ M.rb
  b1 : 1 ≤ P.bb
  bb : ∀ z, 1 ≤ P.bb * √(dens M.ok z)
  q' : 𝒜.q + 8 * P.bb * M.rb ≤ P.q'
  q'' : 1250 * M.d ^ 2 * P.bb / P.δ ≤ P.q'
  sT : ∀ z, 1 ≤ P.sT z
  sR : ∀ z, 1 ≤ P.sR z
  siteT : ∀ z, ((univ.filter fun β : M.TS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showT β b.1).card : ℝ) ≤ P.sT z
  siteR : ∀ z, ((univ.filter fun β : M.RS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showR β b.1).card : ℝ) ≤ P.sR z
  εh0 : 0 ≤ P.εh
  εh : ∀ z, P.sT z * dens M.ok z * M.eps z ≤ P.εh
structure Hyp : Prop extends P.Base where
  char : P.ψ ≠ 1
  testT : ∀ z, TestPar (P.gT z * P.τT z / (P.n + 1)) (P.μT z) (P.nT z)
  testR : ∀ z, TestPar (P.gR z * P.τR z / (P.n + 1)) (P.μR z) (P.nR z)
  read : ∀ z, ReadPar (P.τR z) (P.gR z * P.τR z / (P.n + 1)) P.η' (P.μR z) P.n' P.m P.k'

section gen
variable (ι : M.Lab → M.Hs →ₗ[ℂ] F) (hι : ∀ l, ι l ∘ₗ pj (M.hasL l) = ι l)
  (Q : M.Pt → (Fin M.k → M.K) → Fin (𝒜.q + 1) → F →ₗ[ℂ] F) (L : (M.Bs → Prop) → F →ₗ[ℂ] F)
/-- Filters and reads with the clock.  A top label runs the same circuit with no marks. -/
def gen : APar M where
  F0 := P.c.Tg F P.n' P.k'
  α := 1 + P.εh / P.τ0
  η := 6 * P.η' + 5 / (Fintype.card M.K - 1) + 5 * (P.δ / (500 * M.d))
  FT β := P.c.ft (P.gT β.1) (P.mk' β.1) (pj fun b => M.acc b ∧ M.showT β b.1) (P.μT β.1) (P.nT β.1)
  FR β := P.c.ft (P.gR β.1) (P.mk' β.1) (pj fun b => M.acc b ∧ M.showR β b.1) (P.μR β.1) (P.nR β.1)
  rd := Sum.elim
    (fun l => P.c.rd (P.gR l.1.1) (fun t => ∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, Q l.1.1 Ω t) (ι (.inl l)) P.η' (P.μR l.1.1)
      P.n' P.m P.k')
    fun t => P.c.rd (P.gR (M.pt t.1 0)) (fun _ => 0) (ι (.inr t)) P.η' (P.μR (M.pt t.1 0)) P.n' P.m P.k'
  Qw z Ω := P.c.V (Q z Ω) (P.μR z) P.n' P.k'
  lift q := P.c.a3 P.n' P.k' (L q)
  FT_pos _ := P.c.ft_pos _ _ _ _
  FR_pos _ := P.c.ft_pos _ _ _ _
  FT_Pi _ := P.c.ft_Pi _ _ (pj_proj _) _
  FR_Pi _ := P.c.ft_Pi _ _ (pj_proj _) _
  rd_pj l := by cases l <;> exact P.c.rd_fix (hι _) _ _ _ _ _
end gen
variable {P} (h : M.Hyp)
include h
theorem Base.pos (b : P.Base) (z : M.Pt) : 0 < P.τ0 ∧ 0 < P.τT z ∧ 0 < P.τR z ∧ 0 < P.gT z ∧ 0 < P.gR z := by
  have L := Lam_pos 𝒜.q P.hr
  have d := dens_pos (h.ok_ne z)
  have δ := b.δ0
  have s1 := one_pos.trans_le (b.sT z)
  have s2 := one_pos.trans_le (b.sR z)
  have b0 := one_pos.trans_le b.b1
  have r := P.hr
  have q : 0 < P.q' := lt_of_lt_of_le (by positivity) b.q'
  unfold τT τR τ0 gT gR g0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
theorem Base.load (b : P.Base) (z : M.Pt) : (∀ j, P.gT z * P.c.load j ≤ 1 / 2) ∧ ∀ j, P.gR z * P.c.load j ≤ 1 / 2 := by
  have : Nonempty M.Val := ⟨(h.ok_ne z).choose⟩
  have cv : (0 : ℝ) < Fintype.card M.Val := by exact_mod_cast Fintype.card_pos
  have d1 : dens M.ok z ≤ 1 := (div_le_one cv).2 (by exact_mod_cast Finset.card_le_univ _)
  constructor <;> exact fun j => (load_le b.q1 b.r1 P.c (fun _ => rfl) b.n b.top b.seg d1 (by norm_num) (by norm_num)
    b.b1 b.q' j).trans (by split_ifs <;> norm_num)
theorem Base.side (b : P.Base) (z : M.Pt) : 5 * M.d * ((P.n + 1) * √(P.gR z * P.τR z / (P.n + 1))) ≤ P.δ / 100 ∧
    4 * (P.n + 1) * √(P.gR z * P.τR z / (P.n + 1)) ≤ 1 ∧ P.gR z * P.τR z / (P.n + 1) ≤ P.η' ∧ P.η' ≤ 1 / 8 :=
  clock_side b.δ0 b.δ1 (by exact_mod_cast b.d1) (Lam_pos _ P.hr) (dens_pos (h.ok_ne z)) (b.sR z) (b.bb z) b.q'' rfl
theorem mk_proj (z : M.Pt) (t : Fin (𝒜.q + 1)) : Proj (P.mk' z t) := fr_proj ((𝒜.frames P.hr).uni t) (avg_proj z (h.ok_ne z))
omit h in
theorem mk_cv {z z' : M.Pt} (ne : z' ≠ z) (u : M.Val) (t : Fin (𝒜.q + 1)) : cv z' u * P.mk' z t = P.mk' z t * cv z' u :=
  fr_comm ((𝒜.frames P.hr).uni t) (Frames.Diag.cv (𝒜.frames_comm P.hr) z' u t) (cv_cell ne u _)
theorem Hyp.bT (b : P.Hyp) (p : M.Bs → Prop) (z : M.Pt) (x : M.Hs) :
    ev (𝒜.cfilt P.hr P.n P.v p z (M.ok z) (P.gT z) (P.τT z)) x ≤ ev (P.c.ft (P.gT z) (P.mk' z) (pj p) (P.μT z) (P.nT z)) x ∧
    ev (P.c.ft (P.gT z) (P.mk' z) (pj p) (P.μT z) (P.nT z)) x
      ≤ 1.03 * ev (𝒜.cfilt P.hr P.n P.v p z (M.ok z) (P.gT z) (P.τT z)) x := by
  obtain ⟨-, a, -, g, -⟩ := b.pos h z
  exact P.c.ft_bounds (pj_proj p).piso (mk_proj h z) g.le (b.load h z).1 (by positivity) (b.testT z) x
theorem Hyp.bR (b : P.Hyp) (p : M.Bs → Prop) (z : M.Pt) (x : M.Hs) :
    ev (𝒜.cfilt P.hr P.n P.v p z (M.ok z) (P.gR z) (P.τR z)) x ≤ ev (P.c.ft (P.gR z) (P.mk' z) (pj p) (P.μR z) (P.nR z)) x ∧
    ev (P.c.ft (P.gR z) (P.mk' z) (pj p) (P.μR z) (P.nR z)) x
      ≤ 1.03 * ev (𝒜.cfilt P.hr P.n P.v p z (M.ok z) (P.gR z) (P.τR z)) x :=
  P.c.ft_bounds (pj_proj p).piso (mk_proj h z) (b.pos h z).2.2.2.2.le (b.load h z).2 (b.read z).τ0 (b.testR z) x
theorem gen_hyp (b : P.Hyp) {ι : M.Lab → M.Hs →ₗ[ℂ] F} (hι : ∀ l, ι l ∘ₗ pj (M.hasL l) = ι l)
    {Q : M.Pt → (Fin M.k → M.K) → Fin (𝒜.q + 1) → F →ₗ[ℂ] F} {L : (M.Bs → Prop) → F →ₗ[ℂ] F}
    (nι : ∀ l x, ‖ι l x‖ ^ 2 = ‖pj (M.hasL l) x‖ ^ 2) (iι : ∀ l q, L q ∘ₗ ι l = ι l ∘ₗ pj q) (Ls : ∀ q, (L q).IsSymmetric)
    (Lm : ∀ q q', L q * L q' = L fun b => q b ∧ q' b) (L0 : ∀ q, (∀ b, ¬ q b) → L q = 0) (o : ∀ z t, Orth fun Ω => Q z Ω t)
    (Qc : ∀ z z', z' ≠ z → ∀ v Ω t, L (fun b => b.2 z' = v) * Q z Ω t = Q z Ω t * L fun b => b.2 z' = v)
    (rd : ∀ l : M.RL, ∀ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1,
      pj (fun b => APar.ysym (M.owner l) b = (b.2 l.1.1).1 ⬝ᵥ Ω) * pj (M.hasL (.inl l)) ≼
      ∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, P.c.eff (P.gR l.1.1) (M.valid l.1.1 l.1.2.1 l.2.1) (Q l.1.1) (ι (.inl l)) P.η'
        (P.μR l.1.1) P.n' P.m P.k' Ω
      + pj (M.hasL (.inl l)) * 𝒜.cfilt P.hr P.n P.v (fun b => M.acc b ∧ M.showR l.1 b.1) l.1.1 (M.ok l.1.1) (P.gR l.1.1)
        (P.τR l.1.1) * pj (M.hasL (.inl l))
      + ((6 * P.η' + 5 / (Fintype.card M.K - 1) + 5 * (P.n + 1) * √(P.gR l.1.1 * P.τR l.1.1 / (P.n + 1)) : ℝ) : ℂ)
        • pj (M.hasL (.inl l))) : (P.gen ι hι Q L).Hyp := by
  have pι : ∀ l, PIso (ι l) := fun l => piso_of (gram_eq (pj_proj _) (nι l)) (hι l)
  have δ0 := b.δ0
  have τ0 : 0 < P.τ0 := by have := Lam_pos 𝒜.q P.hr; unfold CPar.τ0; positivity
  have α0 : 0 ≤ 1 + P.εh / P.τ0 := add_nonneg one_pos.le (div_nonneg b.εh0 τ0.le)
  have d0 : (0 : ℝ) < M.d := by exact_mod_cast b.d1
  refine
    { α_pos := α0
      η0 := ?_
      FT1 := fun β x => (P.c.ft_le (pj_proj _).piso (mk_proj h _) (b.pos h _).2.2.2.1.le (b.load h _).1
        (b.testT _).pos.le x).trans ((pj_proj _).le x)
      FR1 := fun β x => (P.c.ft_le (pj_proj _).piso (mk_proj h _) (b.pos h _).2.2.2.2.le (b.load h _).2
        (b.testR _).pos.le x).trans ((pj_proj _).le x)
      FT_cv := fun β z ne v => P.c.ft_comm (pj_proj _).sym (pj_proj _).sym (pj_comm _ _) (mk_cv ne v)
      FR_cv := fun β z ne v => P.c.ft_comm (pj_proj _).sym (pj_proj _).sym (pj_comm _ _) (mk_cv ne v)
      lift_proj := fun q => ⟨P.c.a3_sym (Ls q), (P.c.a3_mul _ _).trans (by rw [Lm]; simp only [and_self]; rfl)⟩
      lift_mul := fun q q' => (P.c.a3_mul _ _).trans (congrArg _ (Lm q q'))
      lift_false := fun {q} k => (congrArg (P.c.a3 P.n' P.k') (L0 q k)).trans P.c.a3_zero
      rd_norm := fun l x => ?_
      rd_cv := fun l z ne v => P.c.rd_inter (pj_proj _).sym (Ls _) (iι _ _) fun t =>
        Commute.sum_right _ _ _ fun Ω _ => Qc _ _ ne v Ω t
      top := fun t q => P.c.rd_inter (pj_proj _).sym (Ls _) (iι _ _) fun _ => Commute.zero_right _
      orth := fun z => P.c.V_orth (b.read z).μ0 (b.read z).n0 (o z)
      Q_cv := fun ne v Ω => P.c.V_comm (Ls _) (Qc _ _ ne v Ω)
      bad := fun β S hS x => ?_
      read := fun l Ω hΩ x => ?_ }
  · have := kappa_pos (K := M.K)
    show 0 ≤ 6 * (P.δ / (36 * M.d)) + 5 / (Fintype.card M.K - 1) + 5 * (P.δ / (500 * M.d))
    positivity
  · rw [← nι]
    cases l with
    | inl l => exact P.c.rd_norm (pι _) (fun t => (o _ t).sum _) (b.pos h _).2.2.2.2 (b.load h _).2 (b.read _) x
    | inr t => exact P.c.rd_norm (pι _) (fun _ => Proj.zero) (b.pos h _).2.2.2.2 (b.load h _).2 (b.read _) x
  · obtain ⟨-, t, -, g, -⟩ := b.pos h β.1
    refine (clock_bad 𝒜 P.hr P.n P.v β.1 (h.ok_ne _) S g t hS _ x).trans ?_
    rw [ev_smul, ev_smul]
    refine mul_le_mul ?_ (b.bT h _ _ x).1 ((P.c.filt_pos _ _ (by positivity)).nonneg x) α0
    have := b.εh β.1
    rw [τT, div_div_eq_mul_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) τ0.le)
  · refine (rd l Ω hΩ x).trans ?_
    simp only [ev_add, ev_smul, ev_sandwich (pj_proj (M.hasL (.inl l))).sym]
    refine add_le_add (add_le_add (le_of_eq ?_) (b.bR h _ _ _).1)
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) ((pj_proj _).pos.nonneg x))
    · rw [P.c.eff_sum, ← P.c.V_sum, APar.El, Prog.ev_pull, APar.rdP, Prog.ex_one]; rfl
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith [(b.side h l.1.1).1]
omit h in
variable (P) in
/-- The filters and reads of the clock form. -/
def apar : APar M := P.gen (fun l => iota0 P.ψ (l.elim (fun l => APar.ysym (M.owner l)) fun _ _ => 0) (M.hasL l))
  (fun _ => iota_pj _ _) (Qt (𝒜.frames P.hr) P.ψ) fun q => blk fun _ => pj q
theorem Hyp.apar (b : P.Hyp) : P.apar.Hyp :=
  have d : (𝒜.frames P.hr).Diag := 𝒜.frames_comm P.hr
  gen_hyp h b _ (fun _ => iota_norm _ _) (fun _ => iota_inter _ _) (fun q => blk_sym fun _ => (pj_proj q).sym)
    (fun q q' => by rw [blk_mul, pj_mul]) (fun q k => by rw [pj_false k, blk_zero]) (Qt_orth d b.char)
    (fun _ _ ne => Qt_comm d ne) fun l Ω hΩ => clock_read d b.char h.card P.c _
      (fun b (hb : M.hasL (.inl l) b) => ⟨hb.1, (h.hasL_owner hb).2.2.1⟩) l.1.1 (h.ok_ne _) (h.ok_a _) hΩ
      (b.pos h _).2.2.2.2 (b.load h _).2 (b.read _) (b.side h _).2.1
theorem Base.live (b : P.Base) {ϖ : ℝ} (hϖ : 0 < ϖ) {Site : Type} [Fintype Site] (pt : Site → M.Pt) (s : M.Pt → ℝ)
    (shows : Site → M.A → Prop)
    (hs : ∀ z, ((univ.filter fun β => pt β = z ∧ ∃ b, M.acc b ∧ shows β b.1).card : ℝ) ≤ s z)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ M.rb)
    (hz : ∀ β b, M.acc b → shows β b.1 → b.2 (pt β) ∈ M.ok (pt β)) :
    ∑ β, ev (𝒜.cfilt P.hr P.n P.v (fun b => M.acc b ∧ shows β b.1) (pt β) (M.ok (pt β))
      (g0 (dens M.ok (pt β)) ϖ (Lam 𝒜.q M.rb) P.n P.q') (P.τ0 / (dens M.ok (pt β) * s (pt β)))) 𝒜.φ
      ≤ (1 + ϖ) * P.τ0 * Lam 𝒜.q M.rb ^ 2 := by
  have τ0 : 0 < P.τ0 := by have := Lam_pos 𝒜.q P.hr; have := b.δ0; unfold CPar.τ0; positivity
  rw [← Fintype.sum_subtype_add_sum_subtype fun β => ∃ b, M.acc b ∧ shows β b.1,
    Finset.sum_eq_zero (s := (univ : Finset {β // ¬ ∃ b, M.acc b ∧ shows β b.1})) fun β _ => by
      rw [Adv.cfilt, Clock.ev_filt, pj_false (not_exists.1 β.2)]; simp, add_zero]
  refine clock_forks 𝒜 P.hr b.r1 τ0 hϖ P.n b.mono M.ok h.ok_ne b.b1 b.bb b.q'
    (Site := {β // ∃ b, M.acc b ∧ shows β b.1}) (fun β => pt β.1) s (fun z => le_trans ?_ (hs z)) M.acc
    (fun β => shows β.1) (fun a => le_trans ?_ (hshow a)) fun β => hz β.1
  · exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun β hβ => by simpa using ⟨by simpa using hβ, by simpa using β.2⟩) Subtype.val_injective.injOn
  · exact_mod_cast Finset.card_le_card_of_injOn Subtype.val (fun β hβ => by simpa using hβ)
      Subtype.val_injective.injOn
/-- The main theorem with the clock: the error. -/
theorem main_clock (b : P.Hyp) (Φ : FP M) (hΦ : Φ.Hyp P.apar.ν) (e1 : Φ.ζ = P.δ / 4) (e2 : Φ.ζ' = P.δ / 4 / M.d)
    {lb Cdg Ctr Cnm Col : ℝ} (g : APar.Games (b.apar h) h Φ 𝒜.φ lb Cdg Ctr Cnm Col) :
    ‖pj M.acc 𝒜.φ‖ ^ 2 - (APar.extractor (b.apar h) h Φ).pr (fun o => APar.wit o.1 o.2.1 o.2.2) 𝒜.φ ≤
      1.07 * Lam 𝒜.q M.rb ^ 2 * P.εh + P.δ + 5 * M.d / (Fintype.card M.K - 1)
        + (M.d + 1) * (Φ.Jmax / 2 * (M.r * Cdg + lb * Ctr) + Col + (3 + M.r * (1 + P.εh / P.τ0)) * Cnm) := by
  have d0 : (0 : ℝ) < M.d := by exact_mod_cast b.d1
  have k1 := b.live h (ϖ := 1 / 32) (by norm_num) Prod.fst P.sT M.showT b.siteT h.showT_card (by
    rintro β b ac ⟨j, hj, i, hi, rfl⟩; exact h.AOk b ac j hj i hi)
  have k2 := b.live h one_pos Prod.fst P.sR M.showR b.siteR h.showR_card (by
    rintro β b ac ⟨j, hj, rfl⟩; exact h.AOk b ac (j + 1) hj _ (h.io_lt' ac hj))
  have t := APar.main_reads (b.apar h) h Φ hΦ 𝒜.φ 𝒜.φ_norm
    (le_trans ((Finset.sum_le_sum fun β _ => (b.bT h _ _ _).2).trans_eq (Finset.mul_sum _ _ _).symm)
      (mul_le_mul_of_nonneg_left k1 (by norm_num)))
    (le_trans ((Finset.sum_le_sum fun β _ => (b.bR h _ _ _).2).trans_eq (Finset.mul_sum _ _ _).symm)
      (mul_le_mul_of_nonneg_left k2 (by norm_num))) g
  have s := clock_sum (κ := Fintype.card M.K - 1) (x := P.δ / (500 * M.d)) b.δ0 d0 (pow_pos (Lam_pos 𝒜.q P.hr) 2) b.εh0
    (le_of_eq (by field_simp; ring))
  rw [e1, e2, show P.apar.α = 1 + P.εh / P.τ0 from rfl, show P.apar.η = 6 * (P.δ / (36 * M.d))
    + 5 / (Fintype.card M.K - 1) + 5 * (P.δ / (500 * M.d)) from rfl] at t
  rw [← τ0] at s
  linarith [s.1, s.2, b.δ0]
/-- The parameters of Tests and reads exist. -/
theorem Base.ex (b : P.Base) : ∃ ψ μT μR nT nR n' m k',
    Hyp { P with ψ := ψ, μT := μT, μR := μR, nT := nT, nR := nR, n' := n', m := m, k' := k' } := by
  have := ZMod.algebra M.K 2
  obtain ⟨ψ, -, hψ⟩ := trace_char M.K
  have p := b.pos h
  have tR : ∀ z, 0 < P.gR z * P.τR z / (P.n + 1) := fun z => div_pos (mul_pos (p z).2.2.2.2 (p z).2.2.1) (by positivity)
  choose μT nT hT using fun z => test_calls (div_pos (mul_pos (p z).2.2.2.1 (p z).2.1) (show (0 : ℝ) < P.n + 1 by positivity))
  choose μR nR hR using fun z => test_calls (tR z)
  have η0 : 0 < P.η' := div_pos b.δ0 (by have : (0 : ℝ) < M.d := by exact_mod_cast b.d1
                                         positivity)
  obtain ⟨L, hL⟩ := (Set.finite_range fun z => Real.log (1 / (P.τR z * P.η'))).bddAbove
  obtain ⟨_, _, m, k, r⟩ := readPar_ex (τβ := Real.exp (-L) * 8) (τ := 1 / 8) (η := 1 / 8) (by positivity) (by norm_num)
    le_rfl le_rfl
  have o := r.odd
  rw [mul_assoc, show (8 : ℝ) * (1 / 8) = 1 by norm_num, mul_one, one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at o
  have s := sig0_pos m
  have k0 : (0 : ℝ) < ⌈(1 + 3 * P.η') / (sig0 m * P.η')⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
  choose n hn using fun z => exists_pow_lt_of_lt_one
    (show 0 < P.η' / (7 * √(⌈(1 + 3 * P.η') / (sig0 m * P.η')⌉₊ * P.η')) by positivity) (hR z).1.lt
  exact ⟨ψ, μT, μR, nT, nR, univ.sup n, m, _, { b with
    char := hψ, testT := fun z => (hT z).1, testR := fun z => (hR z).1
    read := fun z => ⟨(p z).2.2.1, tR z, (b.side h z).2.2.1, (b.side h z).2.2.2, (hR z).1.pos, (hR z).1.lt, (hR z).1.eq,
      (hL ⟨z, rfl⟩).trans o, rfl, (pow_le_pow_of_le_one (hR z).1.pos.le (hR z).1.lt.le
        (Finset.le_sup (mem_univ z))).trans (hn z).le⟩ }⟩
end CPar

open Classical in
/-- Monotone segments with at most 2q/n + 2 queries each exist for every q, n ≥ 1, and only the last time lies in the last segment. -/
theorem segments {q n : ℕ} (q1 : 1 ≤ q) (n1 : 1 ≤ n) : ∃ v : Fin (q + 1) → Fin (n + 1), Monotone v ∧
    (∀ t, v t = Fin.last n ↔ t = Fin.last q) ∧ ∀ j, ((univ.filter fun t => v t = j).card : ℝ) ≤ 2 * q / n + 2 := by
  refine ⟨fun t => ⟨t * n / q, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (Nat.mul_le_mul_right n (Nat.le_of_lt_succ t.2)))⟩,
    fun t t' l => Nat.div_le_div_right (Nat.mul_le_mul_right n l), fun t => ⟨fun e => ?_, fun e => ?_⟩, fun j => ?_⟩
  · have a : n ≤ t * n / q := (congrArg Fin.val e).ge
    rw [Nat.le_div_iff_mul_le q1, mul_comm] at a
    exact Fin.ext (le_antisymm (Nat.le_of_lt_succ t.2) (Nat.le_of_mul_le_mul_right a n1))
  · subst e; exact Fin.ext (Nat.mul_div_cancel_left n q1)
  · refine (Nat.cast_le.2 (Finset.card_le_card_of_injOn (t := Icc (j * q / n) (j * q / n + q / n + 1)) Fin.val
      (fun t ht => ?_) Fin.val_injective.injOn)).trans ?_
    · have e : t * n / q = j := congrArg Fin.val (mem_filter.1 ht).2
      have a := (Nat.le_div_iff_mul_le q1).1 e.ge
      have b := (Nat.div_lt_iff_lt_mul q1).1 (Nat.lt_succ_of_le e.le)
      have c := (Nat.le_div_iff_mul_le n1).2 b.le
      rw [Nat.succ_mul, Nat.add_div n1] at c
      exact mem_coe.2 (mem_Icc.2 ⟨Nat.div_le_of_le_mul (by rwa [mul_comm n]), by split_ifs at c <;> omega⟩)
    · rw [Nat.card_Icc, show j * q / n + q / n + 1 + 1 - j * q / n = q / n + 2 by
        generalize j * q / n = a; generalize q / n = b; omega]
      have := Nat.cast_div_le (α := ℝ) (m := q) (n := n)
      have p : (0 : ℝ) ≤ q / n := by positivity
      push_cast; rw [mul_div_assoc]; linarith
/-- q ≥ 1250 r d² 2^(b̄/2)/δ lets q' = 2q. -/
theorem two_q {q r d bb δ : ℝ} (r1 : 1 ≤ r) (d1 : 1 ≤ d) (b1 : 1 ≤ bb) (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (h : 1250 * r * d ^ 2 * bb / δ ≤ q) : q + 8 * bb * (r * (d + 1)) ≤ 2 * q ∧ 1250 * d ^ 2 * bb / δ ≤ 2 * q := by
  have a : 1250 * r * d ^ 2 * bb ≤ q := (le_div_self (by positivity) δ0 δ1).trans h
  have b : 1250 * d ^ 2 * bb / δ ≤ 1250 * r * d ^ 2 * bb / δ := by gcongr; linarith
  have c := mul_le_mul_of_nonneg_left (show 8 * (d + 1) ≤ 1250 * d ^ 2 by nlinarith) (show 0 ≤ r * bb by positivity)
  have e : 0 ≤ 1250 * d ^ 2 * bb / δ := by positivity
  constructor <;> linarith

end QuantumRewinding
