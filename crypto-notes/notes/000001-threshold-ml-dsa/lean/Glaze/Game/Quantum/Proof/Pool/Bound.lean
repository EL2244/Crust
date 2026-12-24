import Glaze.Game.Quantum.Proof.Pool.BoundLog
/-! # Commitments bind -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Binding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Paid)
open Sides (Hosts Obeys)
open scoped ENNReal
open Databases.Proof (played played_after played_act played_layer)
section General
variable {P Q X T Y α σ τ : Type} {RP : P → Type} {R : Q → Type} {S : Regs} [Fintype X] [LinearOrder X] [Fintype Y] [Inhabited Y]
/-- Two verdicts that cover a third, on one run. -/
theorem played_or (mark : X → Y → T) (host : (x : Q) → τ → PMF (R x × τ)) {β : Type} (h : (x : P) → σ → Extract.Code X T Y R (RP x × σ))
    (l : α → σ → Extract.Code X T Y R β) {f f₁ f₂ : σ → β → Prop} (cover : ∀ s b, f s b → f₁ s b ∨ f₂ s b) (t : Tree S P RP α) (s u) :
    Common.mean (played mark host (t.serve h (fun a s => f s <$> l a s) s) u) (fun r => ind r.1) ≤
      Common.mean (played mark host (t.serve h (fun a s => f₁ s <$> l a s) s) u) (fun r => ind r.1) +
      Common.mean (played mark host (t.serve h (fun a s => f₂ s <$> l a s) s) u) fun r => ind r.1 := by
  induction t generalizing s u with
  | ret a =>
    simp only [Tree.serve, played_after, Common.mean_bind, mean_lawWith_map]
    simp only [played, Extract.compress, Tree.shadow, lawWith, Common.mean_pure]
    exact (mean_ind_mono _ fun r _ => cover s r.1).trans (mean_ind_or_le ..)
  | draw p k ih =>
    refine ((Common.mean_bind p _ _).trans_le ?_).trans (add_le_add (Common.mean_bind p _ _).ge (Common.mean_bind p _ _).ge)
    rw [← Common.mean_add]; exact Common.mean_mono _ fun b _ => ih b s u
  | ask x k ih =>
    simp only [Tree.serve, played_after, Common.mean_bind]
    rw [← Common.mean_add]; exact Common.mean_mono _ fun r _ => ih ..
  | act m op k ih =>
    obtain ⟨μ, e⟩ := played_act mark host m op u
    simp only [Tree.serve, e, Common.mean_bind]
    rw [← Common.mean_add]; exact Common.mean_mono _ fun r _ => ih ..
  | layer j g k ih =>
    obtain ⟨μ, e⟩ := played_layer mark host j (fun x => Prod.fst <$> (g x).serve h s) u
    simp only [Tree.serve, e, Common.mean_bind]
    rw [← Common.mean_add]; exact Common.mean_mono _ fun r _ => ih ..
/-- A new entry spoils the database only if its value is the honest commitment, the value of another entry or a measured mark. -/
theorem graded {L : Type} (lab : X → L) (T : L → Dig) (n k l : ℕ) : Databases.Graded (X := Empty) (W := Unit) (fun c (y : Dig) => (lab c, y))
    (fun E D => (∃ c, D c = some (T (lab c))) ∨ (∃ c c' y, c ≠ c' ∧ D c = some y ∧ D c' = some y) ∨ ∃ e ∈ E, Extract.first (fun c y => (lab c, y)) e.1 D ≠ e.2)
    (fun _ _ _ => False) n k l ((1 + n + l) / 2 ^ 512) 0 := by
  refine ⟨⟨by positivity, le_rfl⟩, ?_, fun τ E D => .imp_right (.imp_right ?_), nofun, fun E c D N hl hc hn _ => ?_⟩
  · rintro (⟨_, u⟩ | ⟨_, _, _, _, u, _⟩ | ⟨_, u, _⟩) <;> cases u
  · rintro ⟨e, m, u⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [absurd rfl u, ⟨e, m, u⟩]
  let A : Finset Dig := insert (T (lab c)) (((univ.filter fun c => D c ≠ none).image fun c => (D c).getD 0) ∪ (E.map (·.1.2)).toFinset)
  refine ⟨(· ∈ (A : Set Dig)), ?_, fun y hy => ⟨?_, nofun⟩⟩
  · have card : #A ≤ 1 + n + l := (card_insert_le ..).trans (by
      have := (card_union_le ..).trans (Nat.add_le_add ((card_image_le (f := fun c => (D c).getD 0)).trans hn)
        ((List.toFinset_card_le (E.map (·.1.2))).trans ((List.length_map _).trans_le hl)))
      omega)
    have := mean_unif_set (A : Set Dig) (1 + n + l) (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card)
    rw [mean_ind, card_Dig] at this
    refine (ENNReal.toReal_mono (by finiteness) this).trans_eq ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast]; simp
  simp only [A, mem_coe, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and] at hy
  have new (c') : D c' ≠ some y := fun e => hy.2.1 c' (by simp [e]) (by simp [e])
  have old {c' v} (e : D c' = some v) : update D c (some y) c' = some v := by rwa [update_of_ne (fun s => by simp [s, hc] at e)]
  have back {c' v} (e : update D c (some y) c' = some v) : c' = c ∧ v = y ∨ c' ≠ c ∧ D c' = some v := by
    by_cases s : c' = c
    · subst s; exact .inl ⟨rfl, (Option.some.inj ((update_self c' _ D).symm.trans e)).symm⟩
    · exact .inr ⟨s, (update_of_ne s ..).symm.trans e⟩
  refine or_congr ⟨fun ⟨c', e⟩ => ?_, fun ⟨c', e⟩ => ⟨c', old e⟩⟩ (or_congr ⟨fun ⟨a, b, v, ne, e, e'⟩ => ?_, fun ⟨a, b, v, ne, e, e'⟩ => ⟨a, b, v, ne, old e, old e'⟩⟩
    (exists_congr fun e => and_congr_right fun m => iff_of_eq (congrArg (· ≠ e.2) (first_congr fun c' => ?_))))
  · rcases back e with ⟨rfl, s⟩ | ⟨-, s⟩
    exacts [absurd s.symm hy.1, ⟨c', s⟩]
  · rcases back e with ⟨rfl, rfl⟩ | ⟨-, s⟩ <;> rcases back e' with ⟨rfl, s'⟩ | ⟨-, s'⟩
    exacts [absurd rfl ne, absurd s' (new _), absurd (s' ▸ s) (new _), ⟨a, b, v, ne, s, s'⟩]
  · refine ⟨fun ⟨v, u, w⟩ => ?_, fun ⟨v, u, w⟩ => ⟨v, old u, w⟩⟩
    rcases back u with ⟨rfl, rfl⟩ | ⟨-, s⟩
    exacts [absurd (Prod.ext_iff.1 w).2.symm (hy.2.2 e m), ⟨v, s, w⟩]
theorem at_same (t : Tab R) (z v) : update t z (some v) z = some v := update_self ..
theorem at_other (t : Tab R) {z y} (s : z ≠ y) (v) : update t y (some v) z = t z := update_of_ne s ..
end General
variable {Γ : Setting} {Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr q d h M : ℕ} {𝒜 : Quantal (scheme₂ Γ) V}

theorem odds_eq {Q σ : Type} {R : Q → Type} (D : Desk Γ V R) (b fin u) (host : (x : Q) → σ → PMF (R x × σ)) (t : σ) : D.odds C Qa Qs Qr b fin u 𝒜 host t =
    Common.mean (lawWith host (Extract.simulated mark₂ ((D.world C Qa Qs Qr b fin u).player 𝒜 (handed C u)) 𝒜.start) t) fun r => ind r.1 := by
  unfold Desk.odds; rw [played_start]
theorem odds_abs {Q σ : Type} {R : Q → Type} {D D' : Desk Γ V R} {abs} (a : D.Abs D' abs) (b : D.β) {b' fin fin'} (s : abs b = b') (e : ∀ r b, fin r b = fin' r (abs b)) (u)
    (host : (x : Q) → σ → PMF (R x × σ)) (t : σ) : D.odds C Qa Qs Qr b fin u 𝒜 host t = D'.odds C Qa Qs Qr b' fin' u 𝒜 host t := by
  unfold Desk.odds; rw [a.player e, s]
theorem odds_le_one {Q σ : Type} {R : Q → Type} (D : Desk Γ V R) (b fin u) (host : (x : Q) → σ → PMF (R x × σ)) (t : σ) :
    D.odds C Qa Qs Qr b fin u 𝒜 host t ≤ 1 := mean_ind_le_one _ _
theorem odds_or {Q σ : Type} {R : Q → Type} (D : Desk Γ V R) (b u) {f f₁ f₂ : Prop → D.β → Prop} (cover : ∀ r b, f r b → f₁ r b ∨ f₂ r b)
    (host : (x : Q) → σ → PMF (R x × σ)) (t : σ) :
    D.odds C Qa Qs Qr b f u 𝒜 host t ≤ D.odds C Qa Qs Qr b f₁ u 𝒜 host t + D.odds C Qa Qs Qr b f₂ u 𝒜 host t :=
  played_or mark₂ host (D.world C Qa Qs Qr b f u).host _ (f := fun s (r : Prop × _) => f r.1 s.2.2.2) (f₁ := fun s r => f₁ r.1 s.2.2.2)
    (f₂ := fun s r => f₂ r.1 s.2.2.2) (fun _ _ => cover _ _) _ _ _
/-- The price of the flag. -/
def price (q c : ℝ) : ℝ := 72 * (q + c) ^ 3 / 2 ^ 512
abbrev Void : Empty ⊕ Empty → Type := Two Nothing fun _ => Unit
def void : (x : Empty ⊕ Empty) → Tab (fun _ : Empty => Unit) × Unit → PMF (Void x × Tab (fun _ : Empty => Unit) × Unit) :=
  Common.under (fun x => x.elim) (keeps fun _ => Common.unif Unit)
theorem flag_fixed (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) (T : Label Γ → Dig) (G : (y : Base Γ Z) → Ground V y) (u : Setup Γ) :
    ((fixedAt C Void T G).odds C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u 𝒜 void (fun _ => none, ())).toReal ≤ price q (poolReads h M) := by
  have hN := (Hybrid.Count.rows_le row).1
  have := (Databases.rarely _ _ Empty Empty Dig Unit Prop Unit Nothing 𝒜.S mark₂
    (((fixedAt C Void T G).world C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u).player 𝒜 (handed C u)) 𝒜.start (fun _ => true) q d
    (h + (2 ^ 6 * 1 + 2 ^ 6 * 0 + 2 ^ 21 * 0) * (M + 1)) (h + (2 ^ 6 * 0 + 2 ^ 6 * 0 + 2 ^ 21 * 0) * (M + 1)) (h + (2 ^ 6 * 0 + 2 ^ 6 * 1 + 2 ^ 21 * 0) * (M + 1))
    (Spoilt T) (fun _ _ _ => False) _ 0 (fun x => x.elim) () id cnt.1.1
    ⟨(priced hN T G _ (fun _ => le_rfl) fun _ => le_rfl).caps row cnt .., (priced hN T G _ (fun _ => le_rfl) fun _ => le_rfl).caps row cnt ..⟩
    ((priced hN T G _ (fun _ => le_rfl) fun _ => le_rfl).caps row cnt ..) nofun (graded Prod.fst T ..)
    (ends_imp (ends_flag u 𝒜 _) fun _ e b _ D held => .inl (e b D held))).1
  rw [Extract.chance, Textbook.pr, ← mean_ind, aside, mean_lawWith_map, mean_lawWith_serve] at this
  refine (congrArg ENNReal.toReal (odds_eq ..)).trans_le (this.trans ?_)
  simp only [mul_zero, Real.sqrt_zero, add_zero, zero_add, mul_pow, price, poolReads]
  rw [Real.sq_sqrt (by positivity), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  have hq : (0 : ℝ) ≤ q := by positivity
  have hh : (0 : ℝ) ≤ h := by positivity
  have hM : (0 : ℝ) ≤ M := by positivity
  calc _ ≤ 6 ^ 2 * (q + (h + 2 ^ 25 * (M + 1)) : ℝ) ^ 2 * (2 * (q + (h + 2 ^ 25 * (M + 1)))) := by gcongr <;> linarith
    _ = _ := by ring
variable (ν : (z : Z) → PMF (V z))
/-- The oracles below, and a table of honest commitments. -/
abbrev Wide (V : Z → Type) : Base Γ Z ⊕ Label Γ → Type := Two (Ground V) fun _ => Dig
def wide : (y : Base Γ Z ⊕ Label Γ) → PMF (Wide V y) | .inl y => laws ν y | .inr _ => Common.unif Dig
abbrev listing (C : Finset (Party Γ.ρ)) : Desk Γ V (Wide (Γ := Γ) V) :=
  noting C (fun h => call (R := Call.Reply Dig (Wide V)) (.other (.inr h))) fun y => call (R := Wide V) (.inl y)
theorem flag_table (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) (u : Setup Γ) :
    ((listing C).odds C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u 𝒜 (ro (wide ν)) fun _ => none).toReal ≤ price q (poolReads h M) := by
  let p := Extract.simulated mark₂ (((listing (V := V) C).world C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u).player 𝒜 (handed C u)) 𝒜.start
  have := (Extract.transfers _ _ _ (fun _ => true) _ p p id _ (Lifting.tabled_random (wide ν) _) (show 0 ≤ price q (poolReads h M) by unfold price; positivity)).1
    fun σ host s still => by
      choose a e using fun y => still y s rfl
      rw [Extract.chance, Textbook.pr, ← mean_ind]
      refine (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (odds_le_one ..)) ((odds_eq ..).ge.trans ?_)).trans (flag_fixed (C := C) (Qa := Qa) (Qs := Qs) (Qr := Qr) row cnt (fun h => a (.inr h)) (fun y => a (.inl y)) u)
      refine ((match_noting (C := C) (Qr := Qr) (H := .plain host void) (fun _ t _ => t = s) ?_ ?_).le row cnt (fun _ _ _ _ b _ b' _ j => (show b = b' from j.1) ▸ id)
        (e := 0) ⟨rfl, rfl⟩ u).trans_eq (add_zero _)
      · rintro y _ _ _ _ rfl; exact .sure_left (e (.inl y)) (.pure ⟨rfl, rfl⟩)
      · rintro y _ _ _ _ _ rfl; exact .sure_left (e (.inr y)) (.pure ⟨rfl, rfl⟩)
  rw [Textbook.pr, ← mean_ind, Env.mean_law] at this
  exact (congrArg ENNReal.toReal ((odds_eq ..).trans (Common.mean_pure (fun _ => none)
    fun s : Tab (Wide V) => Common.mean (lawWith (ro (wide ν)) p s) fun r => ind r.1).symm)).trans_le this
theorem flag_drawn (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) (u : Setup Γ) :
    (noting C (fun _ => sample (Common.unif Dig)) call).odds C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u 𝒜 (ro (laws ν)) (fun _ => none) ≤
      (listing C).odds C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u 𝒜 (ro (wide ν)) fun _ => none := by
  refine ((match_noting (C := C) (Qr := Qr) (H := .plain (ro (laws ν)) (ro (wide ν)))
    (fun m t t' => (∀ y, t' (.inl y) = t y) ∧ ∀ h, m h = none → t' (.inr h) = none) ?_ ?_).le row cnt (fun _ _ _ _ b _ b' _ j => (show b = b' from j.1) ▸ id)
    (e := 0) (t := fun _ => none) (t' := fun _ => none) ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩ u).trans_eq (add_zero _)
  · intro y e m t t' k
    rcases c : t y with _ | v
    · refine .both (μ := laws ν y) (.call (ro_none _ c) _) (.call (ro_none (wide ν) (z := .inl y) ((k.1 y).trans c)) _) fun v _ => .pure ⟨rfl, fun z => ?_, fun h u => ?_⟩
      · by_cases s : z = y
        · subst s; exact (update_self (Sum.inl z) _ t').trans (at_same t z v).symm
        · exact (update_of_ne (Sum.inl_injective.ne s) _ t').trans ((k.1 z).trans (at_other t s v).symm)
      · exact (update_of_ne Sum.inr_ne_inl _ t').trans (k.2 h u)
    · exact .sure_left (ro_some _ c) (.sure_right (ro_some (wide ν) (z := .inl y) ((k.1 y).trans c)) (.pure ⟨rfl, k⟩))
  · intro l e m t t' c k
    refine .both (.draw _ _) (.call (ro_none (wide ν) (z := .inr l) (k.2 l c)) _) fun v _ => .pure ⟨rfl, fun z => (update_of_ne Sum.inl_ne_inr _ t').trans (k.1 z), fun h u => ?_⟩
    have s : h ≠ l := fun s => by simp [s] at u
    exact (update_of_ne (Sum.inr_injective.ne s) _ t').trans (k.2 h ((update_of_ne s _ m).symm.trans u))
end Glaze.Game.Quantum.Pool.Seeds.Binding
namespace Glaze.Game.Quantum.Pool
open Common _root_.Quantum Seeds Seeds.Binding
theorem bound : Bound := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row _ cnt
  have pos : 0 ≤ price q (poolReads h M) := by unfold price; positivity
  rw [deeply_eq, deeply_eq]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => odds_le_one ..) pos ?_
  rw [← mean_add_const]
  refine Common.mean_mono _ fun u _ => ?_
  refine (odds_abs abs_erase (opens C 4 u) (fin := fun r _ => r) (congrArg (fun p => ({ K := u.2.2, bad := p } : Bureau Γ)) (propext ⟨False.elim, fun c => absurd c.1 (by decide)⟩)) (fun r b => propext ⟨fun c => ⟨c, id⟩, And.left⟩) ..).ge.trans ?_
  refine (odds_or (desk C 4) _ u (f₁ := clean) (f₂ := fun _ b => Bureau.bad b) (fun r b c => (em _).symm.imp_left fun n => ⟨c, n⟩) _ _).trans (add_le_add le_rfl ?_)
  have top {x : ENNReal} (l : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top l
  refine (ENNReal.le_ofReal_iff_toReal_le (top (odds_le_one ..)) pos).2 (.trans (ENNReal.toReal_mono (top (odds_le_one ..)) ?_) 
    (flag_table (C := C) (Qa := n.Qa) (Qs := n.Qs) (Qr := Qr) ν row cnt u))
  exact (odds_abs abs_noting (opens C 4 u) rfl (fun _ _ => rfl) ..).trans_le (flag_drawn ν row cnt u)
end Glaze.Game.Quantum.Pool
