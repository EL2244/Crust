import QuantumRewinding.WiderFills
import QuantumRewinding.ClassicalMainTheorem
/-! The cancelling sum, the node extractor with later strings, and the extractor for paths whose bottom is a node. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Data
open Classical
variable {M : Data}
theorem Hyp.showT_card (h : M.Hyp) (a : M.A) : ((univ.filter fun β => M.showT β a).card : ℝ) ≤ M.rb := by
  have : (univ.filter fun β => M.showT β a) ⊆ (range M.r ×ˢ range (M.d + 1)).image
      fun x => (M.pt (M.rc a x.2) x.1, M.sl a x.2) := fun β hβ => by
    obtain ⟨j, hj, i, hi, e⟩ := (mem_filter.1 hβ).2
    exact mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 (hi.trans_le (h.rd_le _)),
      mem_range.2 (Nat.lt_succ_of_le (hj.trans (h.dep_le a)))⟩, e⟩
  have c := (Finset.card_le_card this).trans Finset.card_image_le
  rw [Finset.card_product, card_range, card_range] at c
  rw [rb]; exact_mod_cast c
theorem Hyp.showR_card (h : M.Hyp) (a : M.A) : ((univ.filter fun β => M.showR β a).card : ℝ) ≤ M.rb := by
  have c := QuantumRewinding.Par.card_img (p := fun β => M.showR β a) (n := M.d + 1) (M.rs a) fun β ⟨j, hj, _, e⟩ =>
    ⟨j, Nat.lt_succ_of_le (hj.trans (h.dep_le a)), e⟩
  have r : (1 : ℝ) ≤ M.r := by exact_mod_cast (h.rd_pos (M.pt (M.rc a 0) 0)).trans_le (h.rd_le _)
  refine c.trans ?_
  rw [rb]; push_cast; exact le_mul_of_one_le_left (by positivity) r
/-- The hypotheses make the games of the name bound valid: the content is a preimage of the name in the point. -/
theorem Hyp.name_valid (h : M.Hyp) {u : M.Item} {b : M.Bs} (hu : M.hasI u b) : M.hnm u.2.2 = M.name u.1 u.2.1 := by
  obtain ⟨ac, j, hj, rfl⟩ := hu
  exact (h.AName b ac j hj).symm
end Data

namespace Par
open Classical
variable {M : Data} {P : Par M}
variable (P) in
/-- The test-site game, times r̄: Test after measuring the content, and Test without measuring it. -/
def nameT1 (φ : M.Hs) : ℝ := ∑ β : M.TS, ∑ R, ev (P.FT β) (pj (M.hasI (M.low β.1 0, β.2, R)) φ)
variable (P) in
def nameT2 (φ : M.Hs) : ℝ := ∑ β, ev (P.FT β) φ
variable (P) in
/-- The two games at read sites, times d: nothing, R, then R and R' measured. -/
def nameR0 (φ : M.Hs) : ℝ := ∑ β, ev (P.FR β) φ
variable (P) in
def nameR1 (φ : M.Hs) : ℝ := ∑ β : M.RS, ∑ R, ev (P.FR β) (pj (fun b => ∃ R', M.hasO (β, R, R') b) φ)
variable (P) in
def nameR2 (φ : M.Hs) : ℝ := ∑ l : M.RL, ev (P.FR l.1) (pj (M.hasO l) φ)
theorem Fu_sum (φ : M.Hs) : ∑ u, ∑ j ∈ range (M.rd u.1), ev (P.Fu u j) (pj (M.hasI u) φ) ≤ P.nameT1 φ := by
  have a : ∀ u : M.Item, ∑ j ∈ range (M.rd u.1), ev (P.Fu u j) (pj (M.hasI u) φ)
      ≤ ∑ z, if M.low z 0 = u.1 then ev (P.FT (z, u.2.1)) (pj (M.hasI u) φ) else 0 := fun u => by
    simp only [Fu, ev_sum, ev_sandwich (pj_proj (M.hasI u)).sym, (pj_proj (M.hasI u)).ap]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      ((sum_ite_le (range (M.rd u.1)) (M.low z 0 = u.1) (M.lvl z) (((P.f _).ft_pos _ _).nonneg _)).trans (le_of_eq (by congr)))
    exact if_congr ⟨fun k => ⟨k.2, k.1.symm⟩, fun k => ⟨k.2.symm, k.1⟩⟩ rfl rfl
  refine (Finset.sum_le_sum fun u _ => a u).trans (le_of_eq ?_)
  rw [Finset.sum_comm, nameT1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (M.low z 0) (fun z' _ ne => by simp [ne.symm]) (by simp),
    Fintype.sum_prod_type]
  simp only [if_true]
variable (P) in
/-- The conclusion of the fork bound at test sites and at read sites. -/
structure Forks (φ : M.Hs) (B : ℝ) : Prop where
  test : ∑ β : M.TS, ev ((P.f β.1).filt (pj fun b => M.acc b ∧ M.showT β b.1) (cell β.1 (avg (M.ok β.1))) (P.τT β.1)) φ
    ≤ P.τ0 * B
  read : ∑ β : M.RS, ev ((P.f β.1).filt (pj fun b => M.acc b ∧ M.showR β b.1) (cell β.1 (avg (M.ok β.1))) (P.τR β.1)) φ
    ≤ P.τ0 * B
theorem Forks.nameT2 (hP : P.Hyp) (h : M.Hyp) {φ : M.Hs} {B : ℝ} (k : P.Forks φ B) : P.nameT2 φ ≤ 1.03 * (P.τ0 * B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k.test (by norm_num))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun β _ =>
    ((P.f _).ft_bounds (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.τT_pos h _) (hP.testT _) φ).2
theorem Forks.nameR0 (hP : P.Hyp) (h : M.Hyp) {φ : M.Hs} {B : ℝ} (k : P.Forks φ B) : P.nameR0 φ ≤ 1.03 * (P.τ0 * B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k.read (by norm_num))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun β _ =>
    ((P.f _).ft_bounds (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.τR_pos h _) (hP.testR _) φ).2

variable (P) in
/-- s_β bounds the number of sites of its kind at z. -/
structure Sites : Prop where
  test : ∀ z, ((univ.filter fun β : M.TS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showT β b.1).card : ℝ) ≤ P.sT z
  read : ∀ z, ((univ.filter fun β : M.RS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showR β b.1).card : ℝ) ≤ P.sR z
theorem forks_of (h : M.Hyp) (s : P.Sites) (φ : M.Hs) {B : ℝ}
    (L3 : ∀ {Site : Type} [Fintype Site] (pt : Site → M.Pt) (s : M.Pt → ℝ)
      (_ : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z) (acc : M.Bs → Prop) (shows : Site → M.A → Prop)
      (_ : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ M.rb)
      (_ : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ M.ok (pt β)),
      ∑ β, ev ((P.f (pt β)).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (M.ok (pt β))))
        (P.τ0 / (dens M.ok (pt β) * s (pt β)))) φ ≤ P.τ0 * B) : P.Forks φ B :=
  ⟨forks_live P.f φ M.ok L3 Prod.fst P.sT M.acc M.showT s.test h.showT_card (by
      rintro β b ac ⟨j, hj, i, hi, rfl⟩; exact h.AOk b ac j hj i hi),
   forks_live P.f φ M.ok L3 Prod.fst P.sR M.acc M.showR s.read h.showR_card (by
      rintro β b ac ⟨j, hj, nd, rfl⟩; exact h.AOk b ac j hj _ ((Nat.lt_succ_self _).trans (h.io_lt _ nd)))⟩

/-- The parameters P with the frames of the adversary 𝒜. -/
def on (P : Par M) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) : Par M :=
  { T := Fin (𝒜.q + 1), f := fun _ => 𝒜.frames hr, ψ := P.ψ, τ0 := P.τ0, εh := P.εh, sT := P.sT, sR := P.sR, μT := P.μT,
    μR := P.μR, nT := P.nT, nR := P.nR, n := P.n, C := P.C }
theorem forks_on (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) (hτ : 0 < P.τ0) (s : (P.on 𝒜 hr).Sites) :
    (P.on 𝒜 hr).Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) :=
  forks_of h s _ fun pt s a acc shows b c => forks 𝒜 hr hτ M.ok h.ok_ne pt s a acc shows b c
variable (P)
/-- The test-site game: measure the test site, B is the content of the slot, then Test. -/
def nameG : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.rb (fun (β : M.TS) b => M.acc b ∧ M.showT β b.1) (fun β => M.name (M.low β.1 0) β.2)
    (fun β R => M.hasI (M.low β.1 0, β.2, R)) P.FT
/-- The two games at read sites: B is R; then R is measured and B is R'. -/
def nameG1 : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.dn (fun (β : M.RS) b => M.acc b ∧ M.showR β b.1) (fun β => M.name (M.low β.1 0) β.2.1)
    (fun β R b => ∃ R', M.hasO (β, R, R') b) P.FR
def nameG2 : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.dn (fun (x : M.RS × M.Cont) b => ∃ R', M.hasO (x.1, x.2, R') b)
    (fun x => M.name (if M.has x.2 x.1.2.2.1 then M.pt (M.ent x.2 x.1.2.2.1) 0 else M.low x.1.1 0) x.1.2.2.2)
    (fun x R' => M.hasO (x.1, x.2, R')) fun x => P.FR x.1
variable {P}
theorem rb_nonneg : 0 ≤ M.rb := by rw [Data.rb]; positivity
theorem cntT (h : M.Hyp) (b : M.Bs) :
    ((@Finset.filter _ (fun β : M.TS => M.acc b ∧ M.showT β b.1) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.rb :=
  le_trans (Nat.cast_le.2 (Finset.card_le_card fun β a => by
    simp only [mem_filter, mem_univ, true_and] at a ⊢; exact a.2)) (h.showT_card b.1)
theorem cnt1 (h : M.Hyp) (b : M.Bs) :
    ((@Finset.filter _ (fun β : M.RS => M.acc b ∧ M.showR β b.1) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.dn :=
  QuantumRewinding.Par.card_img (fun k => M.rs b.1 (M.d - k)) fun _ ⟨ac, j, hj, nd, e⟩ => by
    obtain ⟨k, a, rfl⟩ := h.node_idx ac hj nd
    exact ⟨k, a, e⟩
theorem cnt2 (h : M.Hyp) (b : M.Bs) : ((@Finset.filter _
    (fun x : M.RS × M.Cont => ∃ R', M.hasO (x.1, x.2, R') b) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.dn :=
  QuantumRewinding.Par.card_img (fun j => (M.rs b.1 (M.d - j), M.ct b.1 (M.d - j))) fun x ⟨_, ac, j, hj, nd, e⟩ => by
    obtain ⟨k, a, rfl⟩ := h.node_idx ac hj nd
    exact ⟨k, a, Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e)⟩
theorem first_uniq (h : M.Hyp) {u u' : M.Item} {b : M.Bs} (a : M.hasI u b) (a' : M.hasI u' b) (e : u.1 = u'.1) :
    u = u' := by
  obtain ⟨ac, j, hj, rfl⟩ := a
  obtain ⟨_, j', hj', rfl⟩ := a'
  rw [h.ADistinct b ac j hj j' hj' e]
theorem site_uniq (h : M.Hyp) {β : M.RS} {x x' : M.Cont × M.Cont} {b : M.Bs} (a : M.hasO (β, x) b)
    (a' : M.hasO (β, x') b) : x = x' :=
  congrArg (·.2) (h.owner_uniq a a' rfl)
theorem Hyp.FT_le (hP : P.Hyp) (h : M.Hyp) (β : M.TS) : P.FT β ≼ 1 := fun x =>
  (((P.f _).ft_le (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.testT _).pos.le _ _).trans ((pj_proj _).le _)).trans
    (ev_one x).ge
theorem Hyp.FR_le (hP : P.Hyp) (h : M.Hyp) (β : M.RS) : P.FR β ≼ 1 := fun x =>
  (((P.f _).ft_le (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.testR _).pos.le _ _).trans ((pj_proj _).le _)).trans
    (ev_one x).ge
theorem nameG_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG.Valid M.hnm :=
  diagG_valid rb_nonneg (cntT h) (fun β R R' b a a' => congrArg (·.2.2) (first_uniq h a a' rfl)) (by
    rintro β b ⟨ac, j, hj, i, hi, rfl⟩
    have k : M.hasI (M.low (M.pt (M.rc b.1 j) i) 0, M.sl b.1 j, M.ct b.1 j) b :=
      ⟨ac, j, hj, by rw [h.low_pt _ _ 0 (Nat.zero_le _) hi]; rfl⟩
    exact ⟨_, h.name_valid k, k⟩) (fun β => (P.f _).ft_pos _ _) (hP.FT_le h)
theorem nameG1_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG1.Valid M.hnm :=
  diagG_valid (Nat.cast_nonneg _) (cnt1 h) (fun β R R' b ⟨_, a⟩ ⟨_, a'⟩ => congrArg (·.1) (site_uniq h a a')) (by
    rintro β b ⟨ac, j, hj, nd, rfl⟩
    have k : M.hasO (M.rl b.1 j) b := ⟨ac, j, hj, nd, rfl⟩
    exact ⟨_, h.name_valid (h.hasO_owner k).1, _, k⟩) (fun β => (P.f _).ft_pos _ _) (hP.FR_le h)
theorem nameG2_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG2.Valid M.hnm :=
  diagG_valid (Nat.cast_nonneg _) (cnt2 h) (fun β R R' b a a' => congrArg (·.2) (site_uniq h a a'))
    (fun x b ⟨R', k⟩ => ⟨R', by
      split_ifs with c
      · exact h.name_valid (h.hasL_child ((h.hasL_iff (l := (x.1, x.2, R'))).2 ⟨c, k⟩)).1
      · have v := h.name_valid (h.hasO_owner k).1
        obtain ⟨ac, _ | j, hj, nd, e⟩ := k
        · obtain ⟨β, R⟩ := x
          cases e; exact v
        · exact absurd (h.hasL_iff.1 (Data.hasL_inl.2 ⟨ac, j, hj, e⟩)).1 c, k⟩)
    (fun β => (P.f _).ft_pos _ _) fun x => hP.FR_le h x.1
theorem nameG_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG.adv φ ≤ C) : P.nameT1 φ - P.nameT2 φ ≤ M.rb * C := by
  have := diagG_le rb_nonneg (cntT h) φ a
  simpa only [nameT1, nameT2, FT, Frames.ft_Pi _ (pj_proj _)] using this
theorem nameG1_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG1.adv φ ≤ C) : P.nameR1 φ - P.nameR0 φ ≤ M.dn * C := by
  have := diagG_le (Nat.cast_nonneg _) (cnt1 h) φ a
  simpa only [nameR1, nameR0, FR, Frames.ft_Pi _ (pj_proj _)] using this
theorem nameG2_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG2.adv φ ≤ C) : P.nameR2 φ - P.nameR1 φ ≤ M.dn * C := by
  have := diagG_le (Nat.cast_nonneg _) (cnt2 h) φ a
  have e : ∀ (β : M.RS) R R', pj (fun b => ∃ R', M.hasO (β, R, R') b) (pj (M.hasO (β, R, R')) φ)
      = pj (M.hasO (β, R, R')) φ := fun β R R' => LinearMap.congr_fun (pj_mul_of' fun b hb => ⟨R', hb⟩) φ
  simp only [e] at this
  simpa only [nameR1, nameR2, Fintype.sum_prod_type] using this
theorem top_iff {t : M.Rec × M.Slot × M.Cont} {b : M.Bs} : M.hasL (.inr t) b ↔
    M.acc b ∧ (M.rc b.1 (M.dep b.1), M.sl b.1 (M.dep b.1), M.ct b.1 (M.dep b.1)) = t := by
  refine and_congr_right' ⟨fun ⟨j, hj, e⟩ => ?_, fun e => ⟨_, le_rfl, by rw [Data.lab, if_neg (lt_irrefl _), e]⟩⟩
  unfold Data.lab at e; split_ifs at e with l
  obtain rfl : j = M.dep b.1 := by omega
  exact Sum.inr.inj e
variable (P) in
/-- E↑_u. -/
def Up (u : M.Item) : M.Hs →ₗ[ℂ] M.Hs := ∑ ω, (P.run True u).V ω
variable (P) in
/-- α Σ_i F_(u,i) + F°_u. -/
def Fb (u : M.Item) : M.Hs →ₗ[ℂ] M.Hs := (P.α : ℂ) • ∑ i ∈ range (M.rd u.1), P.Fu u i + P.Fo u
theorem Hyp.cancel_up (hP : P.Hyp) (h : M.Hyp) (g : M.Item → Prop) (φ : M.Hs) :
    ∑ u, (if g u then ev (P.Up u) (pj (M.hasI u) φ) else 0)
      = ∑ l, (if g (M.child (.inl l)) ∧ M.kid l then ev (P.El l) φ else 0)
        + ‖pj (fun b => M.acc b ∧ g (M.item b.1 (M.dep b.1))) φ‖ ^ 2 := by
  have eV : ∀ ω, ∑ u, (if g u then ev ((P.run True u).V ω) (pj (M.hasI u) φ) else 0)
      = if g (M.child (labS ω)) then ev ((P.rdP (labS ω)).pull (P.Q ω)) φ else 0 := fun ω => by
    rw [Finset.sum_eq_single (M.child (labS ω)) (fun u _ ne => by rw [hP.Vc_eq, if_neg ne.symm, ev_zero, ite_self])
      (by simp), hP.Vc_eq, if_pos rfl, ← pull_sand _ (hP.Q_proj ω), ev_sandwich (pj_proj _).sym,
      ev_sandwich (pj_proj _).sym, ← Module.End.mul_apply, pj_mul_of fun b hb => (h.hasL_child hb).1]
  simp only [Up, ev_sum, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  simp only [eV, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ∑ Ω, (if g (M.child (.inl l)) then ev ((P.rdP (.inl l)).pull (P.Q (.inl (l, Ω)))) φ else 0) = _
    by_cases c : g (M.child (.inl l))
    swap; · simp [c]
    by_cases k : M.kid l
    · have e : M.hasL (.inl l) = M.hasO l := funext fun b => propext (h.hasL_iff.trans (and_iff_right k))
      simp only [c, k, and_self, if_true, El, rdO, rdP, e, Prog.ev_pull, ev_sum, ← Prog.ex_sum]
      congr 1; funext _ x
      simp only [Q, apply_ite (ev · x), ev_zero, Finset.sum_ite_mem, univ_inter]
    · rw [if_neg fun a => k a.2]
      refine Finset.sum_eq_zero fun Ω _ => ?_
      rw [← pull_sand _ (hP.Q_proj _), pj_false fun b hb => k (h.hasL_iff.1 hb).1]; simp
  · have e : ∀ x : (M.Rec × M.Slot × M.Cont) × M.Body,
        (if g (M.child (labS (.inr x))) then ev ((P.rdP (labS (.inr x))).pull (P.Q (.inr x))) φ else 0)
        = ‖pj (fun b => g (M.child (.inr x.1)) ∧ M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2) φ‖ ^ 2 := fun x => by
      split_ifs with c
      · rw [Prog.ev_pull, pj_congr fun b => and_iff_right (show g (M.child (.inr x.1)) from c)]
        refine (Prog.ex_one _ _ _ _).trans ?_
        rw [(hP.Q_proj _).ev_eq, Q, ← comp_apply, iota_inter, comp_apply, iota_norm, ← Module.End.mul_apply,
          pj_mul_of' fun b hb => hb.1]
      · rw [pj_false fun b hb => c hb.1]; simp
    have uq : ∀ (x x' : (M.Rec × M.Slot × M.Cont) × M.Body) b,
        (g (M.child (.inr x.1)) ∧ M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2) →
        (g (M.child (.inr x'.1)) ∧ M.hasL (.inr x'.1) b ∧ M.bd b.1 = x'.2) → x = x' := fun x x' b k k' =>
      Prod.ext ((top_iff.1 k.2.1).2.symm.trans (top_iff.1 k'.2.1).2) (k.2.2.symm.trans k'.2.2)
    simp only [e]
    rw [← (pj_orth uq).norm_sum, pj_sum _ fun x _ x' _ => uq x x',
      pj_congr (q := fun b => M.acc b ∧ g (M.item b.1 (M.dep b.1))) fun b =>
      ⟨fun ⟨_, _, k⟩ => ⟨k.2.1.1, by have := k.1; rwa [← (top_iff.1 k.2.1).2] at this⟩,
       fun k => ⟨((M.rc b.1 (M.dep b.1), M.sl b.1 (M.dep b.1), M.ct b.1 (M.dep b.1)), _), mem_univ _, k.2, top_iff.2 ⟨k.1, rfl⟩, rfl⟩⟩]
theorem own_pj (h : M.Hyp) (l : M.RL) (φ : M.Hs) : pj (M.hasO l) (pj (M.hasI (M.owner l)) φ) = pj (M.hasO l) φ :=
  LinearMap.congr_fun (pj_mul_of fun b hb => (h.hasO_owner hb).1) φ
theorem Hyp.cancel_Eo (hP : P.Hyp) (h : M.Hyp) (g : M.Item → Prop) (φ : M.Hs) :
    ∑ u, (if g u then ev (P.Eo u) (pj (M.hasI u) φ) else 0) = ∑ l, if g (M.owner l) then ev (P.El l) φ else 0 := by
  rw [← Finset.sum_fiberwise univ M.owner]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Eo, ev_sum, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain rfl := (mem_filter.1 hl).2
  rw [← hP.El_sand, ev_sandwich (pj_proj _).sym, ev_sandwich (pj_proj _).sym, own_pj h]
theorem Hyp.Fb_sum (hP : P.Hyp) (h : M.Hyp) (φ : M.Hs) :
    ∑ u, ev (P.Fb u) (pj (M.hasI u) φ) ≤ P.α * P.nameT1 φ + P.nameR2 φ := by
  simp only [Fb, ev_add, ev_smul, ev_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (Fu_sum φ) hP.α_pos) (le_of_eq ?_)
  rw [nameR2, ← Finset.sum_fiberwise univ M.owner]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fo, ev_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain rfl := (mem_filter.1 hl).2
  rw [ev_sandwich (pj_proj _).sym, own_pj h]
theorem weight (h : M.Hyp) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (φ : M.Hs) :
    ∑ u : M.Item, (if M.node u.1 then a else b) * ‖pj (M.hasI u) φ‖ ^ 2
      ≤ (M.dn * a + (if M.bot then 0 else 1 : ℕ) * b) * ‖φ‖ ^ 2 := by
  have n := pj_count (fun (u : M.Item) b => M.node u.1 ∧ M.hasI u b) (c := M.dn) (fun b =>
    QuantumRewinding.Par.card_img (fun k => M.item b.1 (M.d - k)) (by
      rintro u ⟨nd, ac, j, hj, rfl⟩
      obtain ⟨k, a, rfl⟩ := h.node_idx ac hj nd
      exact ⟨k, a, rfl⟩)) φ
  have l := pj_count (fun (u : M.Item) b => ¬ M.node u.1 ∧ M.hasI u b) (c := (if M.bot then 0 else 1 : ℕ)) (fun b =>
    QuantumRewinding.Par.card_img (M.item b.1) (by
      rintro u ⟨nd, ac, _ | j, hj, rfl⟩
      · exact ⟨0, by rw [if_neg fun k => nd ((h.ALeaf b ac).2 k)]; exact Nat.one_pos, rfl⟩
      · exact absurd (h.ANode b ac j hj) nd)) φ
  refine le_trans (le_of_eq ?_) ((add_le_add (mul_le_mul_of_nonneg_left n ha) (mul_le_mul_of_nonneg_left l hb)).trans
    (le_of_eq (by ring)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases nd : M.node u.1 <;> simp [nd, pj_false fun _ => not_false]

/-- The run of the node extractor. -/
def md1 (M : Data) : Mode M := ⟨True, fun _ => 0⟩
theorem md1_ok (hP : P.Hyp) (h : M.Hyp) {ν : ℝ} (hν : P.ν ≤ ν) : (md1 M).Ok P ν :=
  ⟨fun u i tb => ((hP.run_ok h True u).H_pos i tb).add Pos.zero, fun u i tb x => by
    rw [ev_add, md1, ev_zero, add_zero]
    exact (hP.H_le h i tb x).trans (mul_le_mul_of_nonneg_right hν (sq_nonneg _)),
   fun _ => by simp [md1], fun _ _ _ _ => by simp [md1]⟩
theorem ev_H0 (o : Prop) (u : M.Item) (x : M.Hs) : ev ((P.run o u).H 0 fun _ _ => none) x
    = ‖x‖ ^ 2 - ev (P.Up u) x + ∑ j ∈ range (M.rd u.1), ev ((P.run o u).G j) x := by
  rw [Run.H, ev_add, ev_sub, ev_one, ev_sum (Ico _ _), show (P.run o u).cov 0 (fun _ _ => none) = univ by simp [Run.cov],
    Finset.range_eq_Ico]; rfl
/-- The experiment. -/
def exper (M : Data) : Prog M.Hs M.Hs M.Item := pick (M.d + 1) M.hasI
theorem exper_prior (h : M.Hyp) : Prior (exper M) :=
  ⟨pick_wt (by positivity) fun b => by
    exact_mod_cast QuantumRewinding.Par.card_img (p := fun u => M.hasI u b) (n := M.d + 1) (M.item b.1) fun u ⟨_, j, hj, e⟩ =>
      ⟨j, Nat.lt_succ_of_le (hj.trans (h.dep_le _)), e⟩, fun u x => by
    show pj (M.hasI u) ((_ : ℂ) • pj (M.hasI u) x) = (_ : ℂ) • pj (M.hasI u) x
    rw [map_smul, (pj_proj _).ap]⟩
variable (P) in
/-- For a path whose bottom is a node: measure Π and the label without child, read, and measure the word. -/
def reader : Prog M.Hs P.F0 (M.RL × (Fin M.k → M.K)) :=
  (Prog.meas (fun l => l) fun l => if M.kid l then 0 else pj (M.hasO l)).bind fun l =>
    (P.rdO l).bind fun _ => Prog.meas (fun Ω => (l, Ω)) (Qop (P.f l.1.1) P.ψ l.1.1)
theorem reader_pr (hP : P.Hyp) (φ : M.Hs) : P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) φ
    = ∑ l, if M.kid l then 0 else ev (P.El l) φ := by
  simp only [reader, Prog.pr, Prog.ex_bind, Prog.ex_meas]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases k : M.kid l
  · simp [k, Prog.ex]
  · rw [if_neg k, if_neg k, ← hP.El_sand, ev_sandwich (pj_proj _).sym, El, Prog.ev_pull]
    congr 1; funext _ y
    rw [(hP.Y_proj l).ev_eq, (Qop_orth (hP.diag _) hP.char _).norm_sum]
    exact (Finset.sum_congr rfl fun _ _ => by congr).trans ((Finset.sum_ite_mem univ _ _).trans (by rw [Finset.univ_inter]))
theorem reader_wt (hP : P.Hyp) (h : M.Hyp) (x : M.Hs) : P.reader.wt x ≤ ‖pj M.acc x‖ ^ 2 := by
  simp only [reader, Prog.wt, Prog.ex_bind, Prog.ex_meas]
  have z : ∀ l b, (¬ M.kid l ∧ M.hasO l b) → l = M.rl b.1 0 := by
    rintro l b ⟨k, ac, _ | j, hj, nd, rfl⟩
    exacts [rfl, absurd (h.AEnt b ac j hj).1 k]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_)
    ((pj_orth fun l l' b k k' => (z l b k).trans (z l' b k').symm).sum_le univ (pj M.acc x))
  refine (Prog.ex_mono (g := fun _ y => ‖y‖ ^ 2) _ _ fun a => (Qop_orth (hP.diag _) hP.char _).sum_le _ _).trans ?_
  refine (readP_wt _ _ _ _ (hP.diag _) hP.char (hP.npos _) _).trans_le ?_
  by_cases k : M.kid l
  · simp [k]
  · rw [if_neg k, (pj_proj _).ap, ← Module.End.mul_apply, pj_mul_of fun b hb => hb.2.1,
      pj_congr fun b => and_iff_right k]

variable [Fintype M.Msg] (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) {t : Tree M}
/-- The extractor: measure Π and the leaf's item, then run. -/
def extractor : Prog M.Hs M.Hs (M.Item × (ℕ → Tb M) × (ℕ → Ms M)) :=
  (Prog.meas (fun u => u) fun u => if M.node u.1 then 0 else pj (M.hasI u)).bind fun u =>
    (whole hP h Φ (md1 M) u).bind fun s => Prog.one (u, s) 1
theorem extractor_pr (φ : M.Hs) : (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ
    = ∑ u, (whole hP h Φ (md1 M) u).pr (fun s => wit u s.1 s.2) (pj (M.hasI u) φ) := by
  simp only [extractor, Prog.pr, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases n : M.node u.1
  · simp only [fun tb ms => eq_false fun w : wit u tb ms => w.1 n, if_false, Prog.ex_zero]
  · rw [if_neg n]
variable {Φ} (hΦ : Φ.Hyp) (hν : P.ν ≤ Φ.ν) (ht : t.Hyp) {φ : M.Hs} {Cdg Ctr Cnm Xdg Xtr : ℝ}
include hΦ hν
/-- The extractor runs on Π only, and its final state still shows the item. -/
theorem extractor_wt (x : M.Hs) : (extractor hP h Φ).wt x ≤ ‖pj M.acc x‖ ^ 2 := by
  simp only [extractor, Prog.wt, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine le_trans (Finset.sum_le_sum fun u _ => (upto_wt hP h hΦ (md1_ok hP h hν) u _ _).trans (le_of_eq ?_))
    ((weight h le_rfl one_pos.le (pj M.acc x)).trans (by split_ifs <;> simp))
  split_ifs
  · simp
  · rw [one_mul, ← Module.End.mul_apply, pj_mul_of fun b hb => hb.1]
theorem extractor_on (a : (extractor hP h Φ).H) (x : M.Hs) (b : M.Bs) (ne : (extractor hP h Φ).K a x b ≠ 0) :
    M.hasI ((extractor hP h Φ).out a).1 b := by
  obtain ⟨u, a, _⟩ := a
  change M.Item at u
  change (whole hP h Φ (md1 M) u).K a ((if M.node u.1 then 0 else pj (M.hasI u)) x) b ≠ 0 at ne
  exact (K_facts (whole_inv hP h hΦ (md1_ok hP h hν) (by split_ifs; exacts [by simp, (pj_proj _).ap x]) a
    fun z => ne (congrArg (fun y : M.Hs => y b) z)).1 ne).1
include ht
/-- The node run on the output of any program. -/
theorem node_run {p₀ : Prog M.Hs M.Hs M.Item} (hp : Prior p₀) (a : AdvF hP h Φ t (md1 M) p₀ φ Cdg Ctr Xdg Xtr) :
    p₀.ex (fun u x => ev (P.Up u) x - (whole hP h Φ (md1 M) u).pr (fun s => wit u s.1 s.2) x - ev (P.Fb u) x
      - ev (P.Eo u) x - (if M.node u.1 then eta M.K P.C + Φ.ζ' else Φ.ζ) * ‖x‖ ^ 2) φ ≤ HF Φ t Cdg Ctr Xdg Xtr := by
  refine le_trans (Prog.ex_mono _ _ fun k => ?_) (level hP h hΦ (md1_ok hP h hν) hp ht a
    (fun u s y => if wit u s.1 s.2 then ‖y‖ ^ 2 else 0) fun u tb ms x hx => ?_)
  · have g := hP.G_sum (u := p₀.out k) (o := True) (range (M.rd (p₀.out k).1)) (p₀.K k φ)
    simp only [md1, ev_add, ev_H0, ev_zero, Fb, ev_smul, ev_sum, Own, Prog.pr] at g ⊢
    linarith
  · have o := hP.run_ok h True u
    have h1 := (o.H_pos (M.rd u.1) tb).nonneg x
    have h2 : 0 ≤ ev ((P.run True u).Vne tb) x := (Pos.sum _ fun ω _ => o.Vpos ω).nonneg x
    have h3 := sq_nonneg ‖x‖
    split_ifs with c w <;> simp only [md1, add_zero] <;> try linarith
    have : ev ((P.run True u).H (M.rd u.1) tb) x + _ = _ := Run.end_eq o c hx fun k => w (k.2.wit h fun n => k.1 ⟨trivial, n⟩)
    linarith
/-- The cancelling sum. -/
theorem total (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B) (a : AdvF hP h Φ t (md1 M) (exper M) φ Cdg Ctr Xdg Xtr)
    (n0 : P.nameG.adv φ ≤ Cnm) (n1 : P.nameG1.adv φ ≤ Cnm) (n2 : P.nameG2.adv φ ≤ Cnm) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ
      - P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) φ ≤ 1.03 * B * (P.εh + 2 * P.τ0)
      + (M.dn * (eta M.K P.C + Φ.ζ') + (if M.bot then 0 else 1 : ℕ) * Φ.ζ)
      + (M.d + 1) * (HF Φ t Cdg Ctr Xdg Xtr + (3 + M.r * P.α) * Cnm) := by
  have s := node_run hP h hΦ hν ht (exper_prior h) a
  have d : (0 : ℝ) < M.d + 1 := by positivity
  have hom : ∀ u (c : ℝ) x, (whole hP h Φ (md1 M) u).pr (fun s => wit u s.1 s.2) ((c : ℂ) • x)
      = c ^ 2 * (whole hP h Φ (md1 M) u).pr (fun s => wit u s.1 s.2) x := fun u c x => by
    simp only [Prog.pr, Prog.ex, map_smul, nsmul, Finset.mul_sum, mul_ite, mul_zero]
  simp only [exper, pick, Prog.ex_meas, LinearMap.smul_apply, hom, ev_vsmul, nsmul, inv_sqrt_sq' d.le,
    mul_left_comm _ (M.d + 1 : ℝ)⁻¹, ← mul_sub, ← Finset.mul_sum, Finset.sum_sub_distrib] at s
  rw [inv_mul_le_iff₀ d, ← extractor_pr] at s
  have c1 := hP.cancel_up h (fun _ => True) φ
  have c2 := hP.cancel_Eo h (fun _ => True) φ
  simp only [if_true, true_and, and_true] at c1 c2
  have c3 : ∑ l, ev (P.El l) φ = ∑ l, (if M.kid l then ev (P.El l) φ else 0) + ∑ l, if M.kid l then 0 else ev (P.El l) φ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  have w := weight h (add_nonneg (eta_nonneg h P.C) hΦ.ζ0') hΦ.ζ0 φ
  have a1 := mul_le_mul_of_nonneg_left (show P.nameT1 φ ≤ 1.03 * (P.τ0 * B) + M.rb * Cnm by
    linarith [k.nameT2 hP h, nameG_le h n0]) hP.α_pos
  have e : P.α * P.τ0 = P.τ0 + P.εh := by have := hP.τ0.ne'; rw [α]; field_simp
  have e2 : P.α * (1.03 * (P.τ0 * B) + M.rb * Cnm) = 1.03 * B * (P.τ0 + P.εh) + (M.d + 1) * (M.r * P.α * Cnm) := by
    rw [← e, Data.rb]; ring
  have c0 : 0 ≤ Cnm := (abs_nonneg _).trans n0
  have dn : M.dn * Cnm ≤ (M.d + 1) * Cnm :=
    mul_le_mul_of_nonneg_right (by rw [Data.dn]; split_ifs <;> simp) c0
  rw [hφ] at w
  rw [reader_pr hP]
  linarith [hP.Fb_sum h φ, k.nameR0 hP h, nameG1_le h n1, nameG2_le h n2, mul_nonneg d.le c0]
theorem main_adv (lf : ¬ M.bot) (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B)
    (a : AdvF hP h Φ t (md1 M) (exper M) φ Cdg Ctr Xdg Xtr)
    (n0 : P.nameG.adv φ ≤ Cnm) (n1 : P.nameG1.adv φ ≤ Cnm) (n2 : P.nameG2.adv φ ≤ Cnm) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤ 1.03 * B * (P.εh + 2 * P.τ0)
      + Φ.ζ + M.d * (eta M.K P.C + Φ.ζ') + (M.d + 1) * (HF Φ t Cdg Ctr Xdg Xtr + (3 + M.r * P.α) * Cnm) := by
  have s := total hP h hΦ hν ht hφ k a n0 n1 n2
  rw [reader_pr hP, Finset.sum_eq_zero fun l _ => by
    split_ifs with c
    · rfl
    · rw [← hP.El_sand, pj_false (p := M.hasO l) (by
        rintro b ⟨ac, _ | j, hj, nd, rfl⟩
        exacts [lf ((h.ALeaf b ac).1 nd), c (h.AEnt b ac j hj).1])]; simp, Data.dn, if_neg lf, if_neg lf] at s
  push_cast at s
  linarith
theorem node_bottom_read_bound (bt : M.bot) (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B)
    (a : AdvF hP h Φ t (md1 M) (exper M) φ Cdg Ctr Xdg Xtr)
    (n0 : P.nameG.adv φ ≤ Cnm) (n1 : P.nameG1.adv φ ≤ Cnm) (n2 : P.nameG2.adv φ ≤ Cnm) :
    ‖pj M.acc φ‖ ^ 2 - P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) φ ≤ 1.03 * B * (P.εh + 2 * P.τ0)
      + Φ.ζ' + M.d * (eta M.K P.C + Φ.ζ') + (M.d + 1) * (HF Φ t Cdg Ctr Xdg Xtr + (3 + M.r * P.α) * Cnm)
      + eta M.K P.C := by
  have s := total hP h hΦ hν ht hφ k a n0 n1 n2
  rw [extractor_pr, Finset.sum_eq_zero fun u _ => by
    by_cases n : M.node u.1
    · simp only [Prog.pr, fun tb ms => eq_false fun w : wit u tb ms => w.1 n, if_false, Prog.ex_zero]
    · rw [pj_false (p := M.hasI u) (by
        rintro b ⟨ac, _ | j, hj, rfl⟩
        exacts [n ((h.ALeaf b ac).2 bt), n (h.ANode b ac j hj)])]
      simp [Prog.pr, Prog.ex], Data.dn, if_pos bt, if_pos bt] at s
  push_cast at s
  linarith
end Par

end QuantumRewinding.WideBottomModel
