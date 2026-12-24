import OracleKit.Round
/-! The amplitude of a bad database, split into groups: one for the challenger's steps, and one for each round or each value of the counter. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

variable (H' : X → Y) (Bad : C → DB X Y → Prop)
theorem wt_camp (c : Cfg X Y M C n T) (E : St Y M n T → DB X Y → Prop) :
    compressed (c.ψ · H') E = wt (fun b => E b.1 b.2) (c.camp H') := by rw [compressed_eq, wt_eq]; rfl
theorem wt_mono {W : Type} [Fintype W] {E E' : W → Prop} (h : ∀ w, E w → E' w) (v : W → ℂ) : wt E v ≤ wt E' v := by
  rw [wt_eq, wt_eq]; exact pow_le_pow_left₀ (nm_nonneg _) (cut_mono fun b _ => h b) 2
theorem On.add {W : Type} {Q : W → Prop} {u v : W → ℂ} (a : On Q u) (b : On Q v) : On Q (u + v) := fun w k =>
  by_contra fun n => k (by
    rw [Pi.add_apply, show u w = 0 from by_contra fun z => n (a w z), show v w = 0 from by_contra fun z => n (b w z), add_zero])
theorem on_cut {W : Type} {Q P : W → Prop} {v : W → ℂ} (a : On Q v) : On (fun b => P b ∧ Q b) (cut P v) := fun w k =>
  have p : P w := by_contra fun n => k (if_neg n)
  ⟨p, a w (by simpa [cut, p] using k)⟩

/-- A step keeps the splitting of the bad part into groups γ, which lie in L and have potentials ‖·‖² + Φ. -/
def Keeps {ι : Type} (I : Finset ι) (L : Cfg X Y M C n T → ι → CSt X Y M n T → Prop) (Φ : ι → Cfg X Y M C n T → ℝ)
    (cost : ι → ℝ) (c : Cfg X Y M C n T) (o : Op X Y M C n T) : Prop :=
  ∃ (V : o.Out → (CSt X Y M n T → ℂ) →+ (CSt X Y M n T → ℂ)) (z : o.Out → ι → CSt X Y M n T → ℂ),
    (∀ e, cut (fun b => Bad (c.next o e).lab b.2) ((c.next o e).camp H')
      = V e (cut (fun b => Bad c.lab b.2) (c.camp H')) + ∑ γ ∈ I, z e γ) ∧
    ∀ γ ∈ I, ∀ v, On (L c γ) v → (∀ e, On (L (c.next o e) γ) (V e v + z e γ)) ∧
      ∑ e, nm (V e v + z e γ) ^ 2 + ∑ e, Φ γ (c.next o e) ≤ nm v ^ 2 + Φ γ c + cost γ

theorem parts [Inhabited M] [Inhabited C] {ι : Type} (I : Finset ι) (L : Cfg X Y M C n T → ι → CSt X Y M n T → Prop)
    (Φ : ι → Cfg X Y M C n T → ℝ) (Φ0 : ∀ γ c, 0 ≤ Φ γ c) (cost : ι → Cfg X Y M C n T → Op X Y M C n T → ℝ)
    (c0 : ∀ γ c o, 0 ≤ cost γ c o) {q : Cfg X Y M C n T → Op X Y M C n T → Prop}
    (step : ∀ c o, q c o → c.Small → Keeps H' Bad I L Φ (cost · c o) c o) (start : ¬ Bad default fun _ => none)
    (P : Prog X Y M C n T) (all : P.All q .start) :
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ ∑ γ ∈ I, √(Φ γ .start + P.nodes (cost γ)) := by
  refine Prog.groups I (fun c b => c.Small ∧ ∃ y : ι → CSt X Y M n T → ℂ,
      cut (fun b => Bad c.lab b.2) (c.camp H') = ∑ γ ∈ I, y γ ∧ ∀ γ ∈ I, On (L c γ) (y γ) ∧ nm (y γ) ^ 2 + Φ γ c ≤ b γ)
    cost c0 (fun c => ?_) (fun c b ⟨_, y, _, k⟩ γ m => le_trans (add_nonneg (sq_nonneg _) (Φ0 _ _)) (k γ m).2)
    (fun c b ⟨_, y, e, k⟩ => ?_) (fun c o b hq ⟨s, y, e, k⟩ => ?_) P _ _ all ⟨small_start, fun _ => 0, ?_, fun γ _ =>
      ⟨fun _ z => absurd rfl z, by simp [nm_zero]⟩⟩
  · rw [wt_camp]; exact wt_nonneg _ _
  · rw [wt_camp, wt_eq, Real.sqrt_sq (nm_nonneg _), e]
    exact (nm_sum I y).trans (sum_le_sum fun γ m => Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_right (Φ0 _ _)) (k γ m).2))
  · obtain ⟨V, z, h1, h2⟩ := step c o hq s
    refine ⟨fun e γ => nm (V e (y γ) + z e γ) ^ 2 + Φ γ (c.next o e), fun e' => ⟨s.next o e', fun γ => V e' (y γ) + z e' γ,
      by rw [h1, e, map_sum, sum_add_distrib], fun γ m => ⟨(h2 γ m _ (k γ m).1).1 e', le_rfl⟩⟩, fun γ m => ?_⟩
    rw [sum_add_distrib]
    linarith [(h2 γ m _ (k γ m).1).2, (k γ m).2]
  · funext b
    by_contra ne
    rw [sum_const_zero] at ne
    have o : On (fun b => b.2 = fun _ => none) ((Cfg.start : Cfg X Y M C n T).camp H') := fun b h =>
      amp_const (i := fun w : St Y M n T => if w = (0, default, 0) then 1 else 0) (w := b.1) (Γ := b.2) h
    have a := on_cut o b ne
    exact start (a.2 ▸ a.1)

variable (c : Cfg X Y M C n T) (o : Op X Y M C n T)
/-- The step, followed by the projector on B. -/
def Cfg.cutStep (e : o.Out) (B : DB X Y → Prop) : (CSt X Y M n T → ℂ) →+ (CSt X Y M n T → ℂ) :=
  AddMonoidHom.mk' (fun v => cut (fun b => B b.2) (c.cstep H' o e v)) fun u v => by rw [cstep_add, cut_add]
theorem cutStep_eq (e : o.Out) (B : DB X Y → Prop) (v) :
    c.cutStep H' o e B v = cut (fun b => B b.2) (c.cstep H' o e v) := rfl
theorem cutStep_le (B : DB X Y → Prop) (v : CSt X Y M n T → ℂ) : ∑ e, nm (c.cutStep H' o e B v) ^ 2 ≤ nm v ^ 2 :=
  (sum_le_sum fun e _ => pow_le_pow_left₀ (nm_nonneg _) (by rw [cutStep_eq]; exact cut_le _ _) 2).trans_eq (cstep_iso c H' o v)
theorem cutStep_split (e : o.Out) (B B' : DB X Y → Prop) : cut (fun b => B' b.2) ((c.next o e).camp H')
    = c.cutStep H' o e B' (cut (fun b => B b.2) (c.camp H')) + c.cutStep H' o e B' (cut (fun b => ¬ B b.2) (c.camp H')) := by
  rw [← map_add, cut_split, camp_next]; rfl
/-- The weight on small values of the counter does not grow. -/
theorem low_step (k : ℕ) : ∑ e, wt (fun b => (b.1.1 : ℕ) ≤ k) ((c.next o e).camp H') ≤ wt (fun b => (b.1.1 : ℕ) ≤ k) (c.camp H') := by
  simp only [wt_eq, camp_next]
  refine le_trans (sum_le_sum fun e _ => pow_le_pow_left₀ (nm_nonneg _) ?_ 2) (cstep_iso c H' o _).le
  conv_lhs => rw [← cut_split (fun b => (b.1.1 : ℕ) ≤ k) (c.camp H'), cstep_add, cut_add]
  have : cut (fun b => (b.1.1 : ℕ) ≤ k) (c.cstep H' o e (cut (fun b => ¬ (b.1.1 : ℕ) ≤ k) (c.camp H'))) = 0 := funext fun b =>
    by_contra fun ne => by
      have := on_cut (cstep_cnt c H' o e (k := k + 1) fun b z => not_le.1 (cut_on (fun b : CSt X Y M n T => ¬ (b.1.1 : ℕ) ≤ k) _ b z)) b ne
      omega
  rw [this, add_zero]; exact cut_le _ _

/-- The groups: none for the challenger's steps, and some k for k < N. -/
def grp (N : ℕ) : Finset (Option ℕ) := insertNone (range N)
/-- dn c k j says that group k has begun, at the node c and counter j. -/
def Lies (dn : Cfg X Y M C n T → ℕ → ℕ → Prop) (c : Cfg X Y M C n T) (γ : Option ℕ) (b : CSt X Y M n T) : Prop :=
  Bad c.lab b.2 ∧ ∀ k, γ = some k → dn c k b.1.1
/-- A group that has begun stays so. -/
def Stays (dn : Cfg X Y M C n T → ℕ → ℕ → Prop) : Prop :=
  ∀ k e v, On (fun b => dn c k b.1.1) v → On (fun b => dn (c.next o e) k b.1.1) (c.cstep H' o e v)
theorem stays_cnt : Stays H' c o fun _ k j => k < j := fun k e _ h => cstep_cnt c H' o e (k := k + 1) h
theorem stays_node {dn : Cfg X Y M C n T → ℕ → Prop} (h : ∀ k e, dn c k → dn (c.next o e) k) :
    Stays H' c o fun c k _ => dn c k := fun k e v hv b ne => by
  by_cases z : v = 0
  · rw [z, show c.cstep H' o e 0 = 0 from by simpa using cstep_add c H' o e 0 0] at ne; exact absurd rfl ne
  · exact h k e (hv _ (Function.ne_iff.1 z).choose_spec)
def lowPot (a : ℕ → ℝ) (γ : Option ℕ) (c : Cfg X Y M C n T) : ℝ := γ.elim 0 fun k => a k * wt (fun b => (b.1.1 : ℕ) ≤ k) (c.camp H')
def gain : ℝ := compressed (c.ψ · H') fun _ Γ => ¬ Bad c.lab Γ ∧ ∃ l, o = .note l ∧ Bad l Γ
theorem gain_nonneg : 0 ≤ gain H' Bad c o := by rw [gain, wt_camp]; exact wt_nonneg _ _
theorem lowPot_step {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k) (γ : Option ℕ) : ∑ e, lowPot H' a γ (c.next o e) ≤ lowPot H' a γ c := by
  cases γ with
  | none => simp [lowPot]
  | some k => simp only [lowPot, Option.elim, ← mul_sum]; exact mul_le_mul_of_nonneg_left (low_step H' c o k) (a0 k)
variable {dn : Cfg X Y M C n T → ℕ → ℕ → Prop}
theorem lay_step (t : Stays H' c o dn) (γ : Option ℕ) (e : o.Out) {v : CSt X Y M n T → ℂ} (h : On (Lies Bad dn c γ) v) :
    On (Lies Bad dn (c.next o e) γ) (c.cutStep H' o e (Bad (c.next o e).lab) v) := fun b ne => by
  refine ⟨cut_on (fun b : CSt X Y M n T => Bad (c.next o e).lab b.2) _ b ne, fun k hk => ?_⟩
  rw [cutStep_eq] at ne
  exact (on_cut (t k e v fun b z => (h b z).2 k hk) b ne).2

theorem keeps_other (h : ¬ o.IsRound) (t : Stays H' c o dn) (N : ℕ) {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k) {cst : ℕ → ℝ} (c0 : ∀ k, 0 ≤ cst k) :
    Keeps H' Bad (grp N) (Lies Bad dn) (lowPot H' a) (·.elim (gain H' Bad c o) cst) c o := by
  obtain ⟨l, hl, nl⟩ : ∃ l, (∀ e, (c.next o e).lab = l) ∧ (l = c.lab ∨ o = .note l) := by
    cases o <;> first | exact ⟨_, fun _ => rfl, Or.inl rfl⟩ | exact ⟨_, fun _ => rfl, Or.inr rfl⟩
  have ls := fun γ e v (hv : On (Lies Bad dn c γ) v) => lay_step H' Bad c o t γ e hv
  simp only [hl] at ls
  have fr := fun e => cstep_free c H' o e (free_of_not_round H' o h e)
  have on : ∀ e (B : DB X Y → Prop) (v : CSt X Y M n T → ℂ), On (fun b => B b.2) v →
      On (fun b => B b.2) (c.cutStep H' o e (Bad l) v) := fun e B v hv b ne => by
    rw [cutStep_eq] at ne
    refine (on_cut (Q := fun b => B b.2) ?_ b ne).2
    rw [fr, ← cut_of_on hv, lift_cut]; exact cut_on _ _
  refine ⟨fun e => c.cutStep H' o e (Bad l), fun e γ =>
    γ.elim (c.cutStep H' o e (Bad l) (cut (fun b => ¬ Bad c.lab b.2) (c.camp H'))) fun _ => 0, fun e => ?_, fun γ _ v hv => ?_⟩
  · rw [hl, cutStep_split H' c o e (Bad c.lab), grp, sum_insertNone]; simp
  have p := lowPot_step H' c o a0 γ
  cases γ with
  | some k =>
    simp only [Option.elim, add_zero]
    exact ⟨fun e => ls _ e _ hv, by linarith [cutStep_le H' c o (Bad l) v, c0 k]⟩
  | none =>
    simp only [Option.elim]
    refine ⟨fun e => On.add (ls _ e _ hv) fun b ne =>
      ⟨hl e ▸ cut_on (fun b : CSt X Y M n T => Bad l b.2) _ b ne, nofun⟩, ?_⟩
    have d : ∀ e, nm (c.cutStep H' o e (Bad l) v + c.cutStep H' o e (Bad l) (cut (fun b => ¬ Bad c.lab b.2) (c.camp H'))) ^ 2 = _ :=
      fun e => nm_disj (Q := fun b => ¬ Bad c.lab b.2) (fun b z => not_not.2 (on e _ v (fun b z => (hv b z).1) b z))
        (on e (¬ Bad c.lab ·) _ (cut_on _ _))
    have g : ∑ e, nm (c.cutStep H' o e (Bad l) (cut (fun b => ¬ Bad c.lab b.2) (c.camp H'))) ^ 2 ≤ gain H' Bad c o := by
      have : ∀ e u, c.cutStep H' o e (Bad l) u = c.cstep H' o e (cut (fun b => Bad l b.2) u) := fun e u => by
        rw [fr, lift_cut, ← fr]; rfl
      simp only [this]
      rw [cstep_iso, gain, wt_camp, wt_eq]
      refine pow_le_pow_left₀ (nm_nonneg _) (nm_mono fun b => ?_) 2
      by_cases k : Bad l b.2 ∧ ¬ Bad c.lab b.2
      · have : ∃ l, o = .note l ∧ Bad l b.2 := ⟨l, nl.resolve_left fun e => k.2 (e ▸ k.1), k.1⟩
        simp [cut, k.1, k.2, this]
      · have : cut (fun b => Bad l b.2) (cut (fun b => ¬ Bad c.lab b.2) (c.camp H')) b = 0 :=
          by_contra fun ne => k (on_cut (cut_on _ _) b ne)
        rw [this, norm_zero]; exact norm_nonneg _
    simp only [d, sum_add_distrib]
    linarith [cutStep_le H' c o (Bad l) v]

theorem leak_nonneg : 0 ≤ c.leak H' Bad o := sum_nonneg fun _ _ => wt_nonneg _ _
theorem keeps_round (h : o.IsRound) (t : Stays H' c o dn) {D g : ℕ} (lt : g < D) (old : ∀ j, ¬ dn c g j)
    (new : ∀ e j, dn (c.next o e) g j) : Keeps H' Bad (grp D) (Lies Bad dn) (lowPot H' 0)
    (·.elim (gain H' Bad c o) fun s => if o.IsRound ∧ g = s then c.leak H' Bad o else 0) c o := by
  obtain ⟨inp, rfl⟩ : ∃ inp, o = .round inp := by cases o <;> first | exact ⟨_, rfl⟩ | exact h.elim
  refine ⟨fun e => c.cutStep H' (.round inp) e (Bad c.lab), fun e γ => if γ = some g then
    c.cutStep H' (.round inp) e (Bad c.lab) (cut (fun b => ¬ Bad c.lab b.2) (c.camp H')) else 0, fun e => ?_, fun γ _ v hv => ?_⟩
  · rw [sum_ite_eq', if_pos (by simpa [grp] using lt)]; exact cutStep_split H' c _ e _ _
  have p := lowPot_step H' c (.round inp) (a := 0) (fun _ => le_rfl) γ
  by_cases k : γ = some g
  · obtain rfl : v = 0 := funext fun b => by_contra fun z => old _ ((hv b z).2 _ k)
    subst k
    simp only [if_true, map_zero, zero_add, Option.elim, h, true_and]
    refine ⟨fun e b ne => ⟨cut_on (fun b : CSt X Y M n T => Bad c.lab b.2) _ b ne, fun k hk => ?_⟩, ?_⟩
    · obtain rfl := Option.some.inj hk; exact new e _
    · have : ∑ e, nm (c.cutStep H' (.round inp) e (Bad c.lab) (cut (fun b => ¬ Bad c.lab b.2) (c.camp H'))) ^ 2
          = c.leak H' Bad (.round inp) := sum_congr rfl fun e _ => (wt_eq _ _).symm
      rw [this]; linarith [sq_nonneg (nm (0 : CSt X Y M n T → ℂ))]
  · simp only [k, if_false, add_zero]
    refine ⟨fun e => lay_step H' Bad c _ t _ e hv, ?_⟩
    have : 0 ≤ γ.elim (gain H' Bad c (.round inp)) fun s =>
        if (Op.round inp : Op X Y M C n T).IsRound ∧ g = s then c.leak H' Bad (.round inp) else 0 := by
      cases γ
      exacts [gain_nonneg .., ite_nonneg (leak_nonneg ..) le_rfl]
    linarith [cutStep_le H' c (.round inp) (Bad c.lab) v]

theorem wt_fst {W Δ : Type} [Fintype W] [Fintype Δ] (E : W → Prop) (v : W × Δ → ℂ) :
    wt (fun b => E b.1) v = ∑ w, if E w then nm (fun Γ => v (w, Γ)) ^ 2 else 0 := by
  rw [wt, Fintype.sum_prod_type]
  exact sum_congr rfl fun w _ => by split_ifs with k <;> simp [k, nm_sq]
theorem onSnd_wt {W Δ : Type} [Fintype W] [Fintype Δ] {U : W → Matrix Δ Δ ℂ} (h : ∀ w, Con (U w)) (E : W → Prop) (v : W × Δ → ℂ) :
    wt (fun b => E b.1) (onSnd U v) ≤ wt (fun b => E b.1) v := by
  rw [wt_fst, wt_fst]
  refine sum_le_sum fun w _ => ?_
  split_ifs
  exacts [pow_le_pow_left₀ (nm_nonneg _) (h w fun Γ => v (w, Γ)) 2, le_rfl]
theorem hat_wt (E : Fin (T + 1) → M → Prop) (v : CSt X Y M n T → ℂ) :
    wt (fun b => E b.1.1 b.1.2.1) (hat v) = wt (fun b => E b.1.1 b.1.2.1) v := by
  have := hat_sq (fun k m _ => if E k m then 1 else 0) v
  simp only [ite_mul, one_mul, zero_mul] at this
  exact this
theorem post_wt (inp : M → Fin n → Option X) (E : ℕ → Prop) (v : CSt X Y M n T → ℂ) : wt (fun b => E b.1.1) (c.post H' inp v)
    = wt (fun b => Fits inp b.1 ∧ E (b.1.1 + wid (inp b.1.2.1))) v := by
  have := post_sq c H' inp (fun j => if E j then 1 else 0) v
  simp only [ite_mul, one_mul, zero_mul] at this
  refine this.trans (sum_congr rfl fun b _ => ?_)
  by_cases f : Fits inp b.1 <;> simp [f]
theorem post_nm (inp : M → Fin n → Option X) (v : CSt X Y M n T → ℂ) :
    nm (c.post H' inp v) ^ 2 = wt (fun b => Fits inp b.1) v := by
  have := post_sq c H' inp (fun _ => 1) v
  simp only [one_mul] at this
  rw [nm_sq]; exact this

/-- The inputs of a block, one at a time. The error made when the database may hold k entries is z k. -/
theorem one_by_one {B : DB X Y → Prop} {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k)
    (one : ∀ k < T, ∀ x χ, Lk B (block {x} χ) (fun Γ => ¬ B Γ ∧ entries Γ ≤ k) √(a k)) (χ : X → AddChar Y ℂ) (A : Finset X) :
    ∃ V : Matrix (DB X Y) (DB X Y) ℂ, Con V ∧ (∀ v, On B (V *ᵥ v)) ∧ ∀ (s : ℕ) v, ∃ z : ℕ → DB X Y → ℂ,
      (s + #A ≤ T → On (entries · ≤ s) v → cut B (block A χ *ᵥ v) = V *ᵥ cut B v + ∑ k ∈ range T, z k) ∧
      ∀ k, On B (z k) ∧ nm (z k) ^ 2 ≤ a k * nm v ^ 2 ∧ (z k ≠ 0 → s ≤ k ∧ k < s + #A) := by
  have con : ∀ A : Finset X, Con (block A χ) := fun A => con_bat fun x _ => (good_cellU _).con
  have mk : ∀ (U : Matrix (DB X Y) (DB X Y) ℂ) v, mask B U (fun _ => True) *ᵥ v = cut B (U *ᵥ v) := fun U v => by
    rw [mask_ap, cut_of_on (Q := fun _ => True) fun _ _ => trivial]
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨mask B (block ∅ χ) fun _ => True, fun v => mk _ v ▸ (cut_le _ _).trans (con _ v), fun v => mk _ v ▸ cut_on _ _,
      fun s v => ⟨0, fun _ _ => ?_, fun k => ⟨fun _ z => absurd rfl z, ?_, fun z => absurd rfl z⟩⟩⟩
    · rw [mk, block, bat_empty]; simp [cut_of_on (cut_on B v)]
    · simpa [nm_zero] using mul_nonneg (a0 k) (sq_nonneg _)
  | insert x A hx ih =>
    obtain ⟨V, cV, oV, ih⟩ := ih
    have cm : Con (mask B (block {x} χ) fun _ => True) := fun v => mk _ v ▸ (cut_le _ _).trans (con _ v)
    refine ⟨mask B (block {x} χ) (fun _ => True) * V, cm.mul cV, fun v => by rw [← mulVec_mulVec, mk]; exact cut_on _ _,
      fun s v => ?_⟩
    obtain ⟨z, e, k⟩ := ih s v
    by_cases ok : s + #A < T ∧ On (entries · ≤ s) v
    swap
    · exact ⟨0, fun a b => absurd ⟨by rw [card_insert_of_notMem hx] at a; omega, b⟩ ok, fun k =>
        ⟨fun _ z => absurd rfl z, by simpa [nm_zero] using mul_nonneg (a0 k) (sq_nonneg _), fun z => absurd rfl z⟩⟩
    refine ⟨fun j => if j = s + #A then cut B (block {x} χ *ᵥ cut (¬ B ·) (block A χ *ᵥ v)) else cut B (block {x} χ *ᵥ z j),
      fun _ _ => ?_, fun j => ?_⟩
    · have z0 : z (s + #A) = 0 := by_contra fun n => lt_irrefl _ ((k _).2.2 n).2
      have u : block (insert x A) χ = block {x} χ * block A χ := by
        rw [insert_eq]; exact bat_union (disjoint_singleton_left.2 hx)
      conv_lhs => rw [u, ← mulVec_mulVec, ← cut_split B (block A χ *ᵥ v), e ok.1.le ok.2, mulVec_add, cut_add, ← mk, mulVec_add,
        add_assoc, mulVec_sum]
      rw [← mulVec_mulVec]
      congr 1
      rw [← add_sum_erase _ _ (mem_range.2 ok.1), ← add_sum_erase _ _ (mem_range.2 ok.1), if_pos rfl, z0, mulVec_zero, zero_add,
        add_comm]
      congr 1
      exact sum_congr rfl fun j m => by rw [if_neg (ne_of_mem_erase m), mk]
    rw [card_insert_of_notMem hx]
    by_cases hj : j = s + #A
    · simp only [if_pos hj]
      refine ⟨cut_on _ _, (nm_sq_le (a0 j) (one j (hj ▸ ok.1) x χ _ (on_cut (ok.2.mulVec fun Γ Γ' ne h => ?_)))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nm_nonneg _) ((cut_le _ _).trans (con _ _)) 2) (a0 j)), fun _ => by omega⟩
      have := entries_bat ne
      omega
    · simp only [if_neg hj]
      refine ⟨cut_on _ _, (pow_le_pow_left₀ (nm_nonneg _) ((cut_le _ _).trans (con _ _)) 2).trans (k j).2.1, fun ne => ?_⟩
      have := (k j).2.2 fun z0 => ne (by rw [z0, ← mk, mulVec_zero])
      omega

theorem keeps_seq (inp : M → Fin n → Option X) (small : c.Small) {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k)
    (one : ∀ k < T, ∀ x χ, Lk (Bad c.lab) (block {x} χ) (fun Γ => ¬ Bad c.lab Γ ∧ entries Γ ≤ k) √(a k)) :
    Keeps H' Bad (grp T) (Lies Bad fun _ k j => k < j) (lowPot H' a) (·.elim (gain H' Bad c (.round inp)) 0) c (.round inp) := by
  choose V cV oV z hz using fun w : St Y M n T => one_by_one a0 one (chars inp w) (c.ask inp w.2.1)
  set u := hat (c.camp H') with hu
  let Z : ℕ → CSt X Y M n T → ℂ := fun k b => z b.1 b.1.1 (fun Γ => u (b.1, Γ)) k b.2
  let post : (CSt X Y M n T → ℂ) →+ (CSt X Y M n T → ℂ) := AddMonoidHom.mk' _ (post_add c H' inp)
  let ht : (CSt X Y M n T → ℂ) →+ (CSt X Y M n T → ℂ) := AddMonoidHom.mk' hat (lift_add _)
  have fit : ∀ v, post v = post (cut (fun b => Fits inp b.1) v) := fun v => by
    conv_lhs => rw [← cut_split (fun b => Fits inp b.1) v, map_add]
    have := post_sq c H' inp (fun _ => 1) (cut (fun b => ¬ Fits inp b.1) v)
    rw [sum_eq_zero (s := univ) (f := fun b : CSt X Y M n T => if Fits inp b.1 then _ else 0) fun b _ => by
      by_cases f : Fits inp b.1 <;> simp [cut, f]] at this
    rw [show post (cut (fun b => ¬ Fits inp b.1) v) = 0 from funext fun b => show c.post H' inp _ b = 0 by
      simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 this b (mem_univ b), add_zero]
  have sq : ∀ v, nm (post v) ^ 2 = wt (fun b => Fits inp b.1) v := post_nm H' c inp
  have cnt : ∀ (k : ℕ) (v : CSt X Y M n T → ℂ), On (fun b => k < b.1.1) v → On (fun b => k < b.1.1) (onSnd V (hat v)) := fun k v hv b ne => by
    obtain ⟨Γ, -, ne⟩ := onSnd_ne ne
    obtain ⟨η, ne⟩ := onResp_ne ne
    have := hv _ ne
    exact this
  have old : ∀ v, nm (c.cutStep H' (.round inp) false (Bad c.lab) v) ^ 2 + wt (fun b => Fits inp b.1) (onSnd V (hat v))
      ≤ nm v ^ 2 := fun v => by
    have a := (onSnd_wt cV (Fits inp) (hat v)).trans_eq (hat_wt (fun k m => k + wid (inp m) ≤ T) v)
    change _ ≤ wt (fun b => Fits inp b.1) v at a
    rw [cutStep_eq, cstep_refused, ← cut_pyth (fun b => Fits inp b.1) v, ← wt_eq _ v]
    linarith [pow_le_pow_left₀ (nm_nonneg _) (cut_le (fun b => Bad c.lab b.2) (cut (fun b => ¬ Fits inp b.1) v)) 2]
  have onB : ∀ v : CSt X Y M n T → ℂ, On (fun b => Bad c.lab b.2) v → On (fun b => Bad c.lab b.2) (post v) := fun v hv b ne =>
    (post_ne c H' inp ne).elim fun w k => hv (w, b.2) k.2
  refine ⟨fun e => match e with
      | true => post.comp ((onSnd V).comp ht) | false => c.cutStep H' (.round inp) false (Bad c.lab),
    fun e γ => match e with | true => γ.elim 0 fun k => post (Z k) | false => 0, fun e => ?_, fun γ _ v hv => ?_⟩
  · cases e
    · rw [cutStep_split H' c _ _ (Bad c.lab)]
      simp only [sum_const_zero]
      congr 1
      rw [cutStep_eq, cstep_refused]
      exact funext fun b => by_contra fun ne => (on_cut (on_cut (cut_on _ _)) b ne).elim fun a b => b.2 a
    · show cut (fun b => Bad c.lab b.2) _ = post (onSnd V (hat _)) + _
      rw [camp_next, cstep_round, ← post_cut, grp, sum_insertNone]
      simp only [Option.elim, zero_add, ← map_sum, ← map_add]
      refine (fit _).trans (Eq.trans (congrArg post (funext fun ⟨w, Γ⟩ => ?_)) (fit _).symm)
      by_cases f : Fits inp w
      · refine (if_pos f).trans (Eq.trans ?_ (if_pos f).symm)
        rw [Pi.add_apply, Finset.sum_apply, show hat (cut (fun b => Bad c.lab b.2) (c.camp H')) = _ from lift_cut ..]
        have := congrFun ((hz w w.1 fun Γ => u (w, Γ)).1 (le_trans (Nat.add_le_add_left (ask_le c inp _) _) f) fun Γ ne =>
          (onResp_ne ne).elim fun η k => small H' _ k) Γ
        rwa [Pi.add_apply, Finset.sum_apply] at this
      · exact (if_neg f).trans (if_neg f).symm
  have oB : On (fun b => Bad c.lab b.2) (onSnd V (hat v)) := fun b => oV b.1 _ b.2
  rw [Fintype.sum_bool]
  cases γ with
  | none =>
    simp only [Option.elim, add_zero, lowPot, sum_const_zero]
    refine ⟨fun e => ?_, ?_⟩
    · cases e
      exacts [(add_zero (c.cutStep H' (.round inp) false (Bad c.lab) v)).symm ▸ lay_step H' Bad c (.round inp) (stays_cnt H' c _) _ false hv,
        (add_zero (post (onSnd V (hat v)))).symm ▸ fun b ne => ⟨onB _ oB b ne, nofun⟩]
    · linarith [old v, sq (onSnd V (hat v)), gain_nonneg H' Bad c (.round inp),
        show nm ((post.comp ((onSnd V).comp ht)) v) ^ 2 = nm (post (onSnd V (hat v))) ^ 2 from rfl]
  | some k =>
    have hv' : On (fun b => k < b.1.1) v := fun b ne => (hv b ne).2 k rfl
    have zk : On (fun b => (b.1.1 : ℕ) ≤ k ∧ k < b.1.1 + wid (inp b.1.2.1)) (Z k) := fun b ne => by
      have := ((hz b.1 b.1.1 fun Γ => u (b.1, Γ)).2 k).2.2 fun e => ne (congrFun e b.2)
      have := ask_le c inp b.1.2.1
      omega
    have e : (post.comp ((onSnd V).comp ht)) v + post (Z k) = post (onSnd V (hat v) + Z k) := (map_add post _ _).symm
    simp only [Option.elim, add_zero, lowPot, e, Pi.zero_apply, Fintype.sum_bool]
    refine ⟨fun e' => ?_, ?_⟩
    · cases e'
      · exact (add_zero (c.cutStep H' (.round inp) false (Bad c.lab) v)).symm ▸ lay_step H' Bad c (.round inp) (stays_cnt H' c _) _ false hv
      · refine e ▸ fun b ne => ⟨onB _ (On.add oB fun b => ((hz b.1 b.1.1 fun Γ => u (b.1, Γ)).2 k).1 b.2) b ne, fun _ hk => ?_⟩
        obtain rfl := Option.some.inj hk
        obtain ⟨w, s, ne⟩ := post_ne c H' inp ne
        have := On.add (Q := fun b => k < b.1.1 + wid (inp b.1.2.1))
          (fun b ne => lt_of_lt_of_le (cnt k v hv' b ne) (Nat.le_add_right _ _)) (fun b ne => (zk b ne).2) _ ne
        exact s ▸ this
    have d : wt (fun b => Fits inp b.1) (onSnd V (hat v) + Z k)
        = wt (fun b => Fits inp b.1) (onSnd V (hat v)) + wt (fun b => Fits inp b.1) (Z k) := by
      rw [wt_eq, wt_eq, wt_eq, cut_add]
      exact nm_disj (Q := fun b => (b.1.1 : ℕ) ≤ k) (fun b ne => not_le.2 (on_cut (cnt k v hv') b ne).2)
        fun b ne => (on_cut zk b ne).2.1
    have z1 : wt (fun b => Fits inp b.1) (Z k)
        ≤ a k * wt (fun b => Fits inp b.1 ∧ (b.1.1 : ℕ) ≤ k ∧ k < b.1.1 + wid (inp b.1.2.1)) (c.camp H') := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (hat_wt (fun j m => j + wid (inp m) ≤ T ∧ (j : ℕ) ≤ k ∧ k < j + wid (inp m)) _).le (a0 k))
      rw [wt_fst (Fits inp), wt_fst fun w : St Y M n T => w.1 + wid (inp w.2.1) ≤ T ∧ (w.1 : ℕ) ≤ k ∧ k < w.1 + wid (inp w.2.1), mul_sum]
      refine sum_le_sum fun w _ => ?_
      have n : ∀ (p : Prop) (d : Decidable p), 0 ≤ a k * if p then nm (fun Γ => u (w, Γ)) ^ 2 else 0 := fun p _ =>
        mul_nonneg (a0 k) (by split_ifs <;> positivity)
      by_cases f : Fits inp w
      · by_cases z0 : (fun Γ => Z k (w, Γ)) = 0
        · rw [if_pos f, z0, nm_zero, zero_pow two_ne_zero]; exact n _ _
        · obtain ⟨Γ, ne⟩ := Function.ne_iff.1 z0
          rw [if_pos f, if_pos ⟨f, zk _ ne⟩]
          exact ((hz w w.1 fun Γ => u (w, Γ)).2 k).2.1
      · rw [if_neg f]; exact n _ _
    have t : wt (fun b => (b.1.1 : ℕ) ≤ k) ((c.next (.round inp) true).camp H')
        ≤ wt (fun b => Fits inp b.1 ∧ b.1.1 + wid (inp b.1.2.1) ≤ k) (c.camp H') := by
      rw [camp_next, cstep_round, post_wt H' c inp (· ≤ k)]
      exact (onSnd_wt (fun _ => con_bat fun x _ => (good_cellU _).con) (fun w => Fits inp w ∧ w.1 + wid (inp w.2.1) ≤ k) _).trans_eq
        (hat_wt (fun j m => j + wid (inp m) ≤ T ∧ j + wid (inp m) ≤ k) _)
    have all : wt (fun b => Fits inp b.1 ∧ (b.1.1 : ℕ) ≤ k ∧ k < b.1.1 + wid (inp b.1.2.1)) (c.camp H')
        + (wt (fun b => Fits inp b.1 ∧ b.1.1 + wid (inp b.1.2.1) ≤ k) (c.camp H')
        + wt (fun b => (b.1.1 : ℕ) ≤ k) ((c.next (.round inp) false).camp H')) ≤ wt (fun b => (b.1.1 : ℕ) ≤ k) (c.camp H') := by
      rw [camp_next, cstep_refused]
      simp only [wt, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      by_cases f : Fits inp b.1 <;> by_cases p : (b.1.1 : ℕ) ≤ k <;> by_cases q : k < b.1.1 + wid (inp b.1.2.1) <;>
        simp [cut, f, p, q, not_le.2, not_lt.1] <;> omega
    rw [sq, d]
    nlinarith [old v, mul_le_mul_of_nonneg_left t (a0 k), mul_le_mul_of_nonneg_left all (a0 k)]

end OracleKit
