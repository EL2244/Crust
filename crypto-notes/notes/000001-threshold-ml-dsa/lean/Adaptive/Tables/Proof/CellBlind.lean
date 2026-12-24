import Adaptive.Tables.Proof.CellFinds
import Adaptive.Tables.Proof.CellFrame
/-! # A reduction for a cell with uniform keys -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (pr pr_nonneg)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {cl : Bool} (C : M.Cells) (γ : C.Γ)

def tangledC (s : M.State) : Prop := (∃ e₁ e₂, C.cell e₁ ≠ γ ∧ C.cell e₂ ≠ γ ∧ e₂ ≠ e₁ ∧ s.key e₂ = s.key e₁) ∨ ¬ Distinct s.pub
def InvC (k : C.In γ → K) (s : M.State) : Prop :=
  (∀ i : C.In γ, s.key i = k i) ∧ ¬ C.Clashes γ s ∧ ∀ e, C.cell e = γ → e ∉ (C.whole s).seen
/-- The two games, with the secrets of the cell unread. -/
def entryC (s : M.State) : (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X :=
  ({ s with seen := {e | e ∈ (C.whole s).seen ∧ C.cell e ≠ γ} } : M.State).entry
def symbolsC (s : M.State) : (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X :=
  if tangledC C γ s then entryC C γ s else ({ s with seen := {e | C.cell e ≠ γ} } : M.State).entry
def holdsC (k : C.In γ → K) (s : M.State) (c : M.Call G) : Prop := ¬ tangledC C γ s ∧ ∃ i : C.In γ, HoldsAs (k i) i.1 (C.whole s) c
def otherC (s : M.State) (c : M.Call G) : Prop := ¬ tangledC C γ s ∧ ∃ e, C.cell e ≠ γ ∧ (C.whole s).Holds e c

variable {C γ}
theorem tangledC_keys (s : M.State) (k) : tangledC C γ (withKeys C s γ k) ↔ tangledC C γ s := by
  unfold tangledC
  refine or_congr (exists_congr fun a => exists_congr fun b => and_congr_right fun ha => and_congr_right fun hb => ?_) .rfl
  simp only [withKeys, patch_out C _ _ ha, patch_out C _ _ hb]
theorem entry_keys (s : M.State) (k) (T : Set M.E) (hT : ∀ e ∈ T, C.cell e ≠ γ) :
    ({ withKeys C s γ k with seen := T } : M.State).entry = ({ s with seen := T } : M.State).entry := by
  funext p x
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [State.entry]
  cases p j with
  | str k' =>
    simp only [State.symbol]
    rw [pick_congr fun e => and_congr_right fun m => ?_]
    simp only [withKeys, patch_out C _ _ (hT e m)]
  | _ => rfl
theorem entryC_keys (s : M.State) (k) : entryC C γ (withKeys C s γ k) = entryC C γ s := entry_keys s k _ fun _ m => m.2
theorem symbolsC_keys (s : M.State) (k) : symbolsC C γ (withKeys C s γ k) = symbolsC C γ s := by
  unfold symbolsC
  rw [propext (tangledC_keys s k), entryC_keys, entry_keys s k {e | C.cell e ≠ γ} fun _ m => m]
theorem host_keys {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (k : C.In γ → K)
    (hpt : ∀ s, pt (withKeys C s γ k) = pt s) (c : M.Call G) (s : M.State) :
    plain pt RG c (withKeys C s γ k) = Prod.map id (withKeys C · γ k) <$> plain pt RG c s := by
  cases c with
  | hash p x =>
    by_cases al : s.Allows p x
    · simp only [host]
      rw [if_pos (show (withKeys C s γ k).Allows p x from al), if_pos al, hpt]
      simp only [Law.map_eq]; rfl
    · simp only [host]
      rw [if_neg (show ¬ (withKeys C s γ k).Allows p x from al), if_neg al]
      rfl
  | «open» b c =>
    simp only [host]
    change (pickOne fun e' => M.dest e' = b ∧ s.pub.2 e' = c).elim _ _ = _
    cases pickOne fun e' => M.dest e' = b ∧ s.pub.2 e' = c with
    | none => rfl
    | some e' => rfl
  | sender e' => rfl
  | receiver b => rfl
  | other y => simp only [host, Law.map_eq, Law.bind_assoc]; rfl
theorem tangledC_iff {k} {s : M.State} (hs : InvC C γ k s) : s.Tangled ↔ tangledC C γ s := by
  unfold State.Tangled tangledC
  refine or_congr ⟨fun ⟨a, b, hab, w⟩ => ?_, fun ⟨a, b, _, _, hab, w⟩ => ⟨a, b, hab, w⟩⟩ .rfl
  exact ⟨a, b, fun u => hs.2.1 ⟨a, u, b, hab, w⟩, fun u => hs.2.1 ⟨b, u, a, hab.symm, w.symm⟩, hab, w⟩
theorem holdsAs_iff {k} {s : M.State} (hs : InvC C γ k s) (i : C.In γ) (c : M.Call G) :
    HoldsAs (k i) i.1 (C.whole s) c ↔ (C.whole s).Holds i c := by
  cases c <;> simp [HoldsAs, State.Holds, Cells.whole, hs.1 i]
theorem invC_keeps {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {k} {s : M.State} (hs : InvC C γ k s)
    (c : M.Call G) (hc : ¬ C.exposes γ s c) : Leaves (fun r => InvC C γ k r.2) (plain pt RG c s) := by
  cases c with
  | hash p x => simp only [host]; split_ifs; exacts [fun _ => hs, hs]
  | «open» b c =>
    simp only [host]
    cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
    | none => exact hs
    | some e => exact hs
  | sender e' =>
    refine ⟨hs.1, hs.2.1, fun e he ⟨a, m, w⟩ => ?_⟩
    rcases Set.mem_insert_iff.1 m with rfl | m
    · exact hc (.inl ⟨a, w.trans he, rfl⟩)
    · exact hs.2.2 e he ⟨a, m, w⟩
  | receiver b =>
    refine ⟨hs.1, hs.2.1, fun e he ⟨a, m, w⟩ => ?_⟩
    rcases m with m | m
    · exact hs.2.2 e he ⟨a, m, w⟩
    · exact hc (.inr (congrArg _ (m.symm.trans ((C.dest_cell a).trans (congrArg C.home (w.trans he))))))
  | other y => exact fun _ => hs
theorem entryC_eq {k} {s : M.State} (hs : InvC C γ k s) : entryC C γ s = (C.whole s).entry :=
  regular_entry _ _ rfl rfl (Set.ext fun e => ⟨And.left, fun m => ⟨m, fun u => hs.2.2 e u m⟩⟩)
theorem entryC_agrees {k} {s : M.State} (hs : InvC C γ k s) (c : M.Call G) :
    plain (entryC C γ) RG c s = plain (fun s => (C.whole s).entry) RG c s := by
  cases c with
  | hash p x => simp only [host]; rw [entryC_eq hs]
  | _ => rfl
theorem symbolsC_agrees {k} {s : M.State} (hs : InvC C γ k s) (c : M.Call G) (hc : ¬ holdsC C γ k s c) :
    plain (symbolsC C γ) RG c s = plain (fun s => symbols (C.whole s)) RG c s := by
  cases c with
  | hash p x =>
    have pe : symbolsC C γ s p x = symbols (C.whole s) p x := by
      unfold symbols symbolsC
      rw [show (C.whole s).Tangled = tangledC C γ s from propext (tangledC_iff (s := s) hs)]
      split_ifs with tg
      · rw [entryC_eq hs]
      · refine Prod.ext (funext fun j => ?_) rfl
        simp only [State.entry]
        cases hj : p j with
        | str k' =>
          simp only [State.symbol]
          rw [pick_congr fun e => ?_]
          refine ⟨fun u => ⟨trivial, u.2⟩, fun u => ⟨fun w => ?_, u.2⟩⟩
          exact hc ⟨tg, ⟨e, w⟩, (holdsAs_iff hs ⟨e, w⟩ _).2 ⟨hs.2.2 e w, j, by rw [hj]; exact congrArg _ u.2.2.symm, u.2.1⟩⟩
        | _ => rfl
    simp only [host]; rw [pe]
  | _ => rfl
theorem frameC {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (k : C.In γ → K)
    (hpt : ∀ s, pt₀ (withKeys C s γ k) = pt₀ s) (ag : ∀ s c, InvC C γ k s → ¬ holdsC C γ k s c → plain pt₀ RG c s = plain pt RG c s) :
    Frame (plain pt RG) (plain pt₀ RG) (InvC C γ k) C.covered (C.exposes γ) (holdsC C γ k) (otherC C γ) (withKeys C · γ k) (C.wins γ) where
  keep _ c i u := invC_keeps i c u
  keep₀ _ c i u := invC_keeps i c u
  ag := ag
  hid s c i := by
    have t : (C.whole s).Tangled ↔ tangledC C γ s := tangledC_iff (s := s) i
    simp only [Cells.covered, hiddenCall, holdsC, otherC, t, holdsAs_iff i]
    constructor
    · rintro ⟨u, e, h⟩
      by_cases m : C.cell e = γ
      · exact .inl ⟨u, ⟨e, m⟩, h⟩
      · exact .inr ⟨u, e, m, h⟩
    · rintro (⟨u, e, h⟩ | ⟨u, e, -, h⟩); exacts [⟨u, e, h⟩, ⟨u, e, h⟩]
  comm := host_keys k hpt
  mW s c := and_congr (not_congr (tangledC_keys s k)) (exists_congr fun i => by
    cases c <;> simp [HoldsAs, State.Holds, Cells.whole, withKeys])
  mO s c := and_congr (not_congr (tangledC_keys s k)) (exists_congr fun e => and_congr_right fun m => by
    cases c <;> simp [State.Holds, Cells.whole, withKeys, patch_out C _ _ m])
  mS _ _ := .rfl
  none := id
  some X s i := fun ⟨x, _, hh⟩ => by
    have nt : ¬ tangledC C γ s := fun u => hh.1 ((tangledC_iff i).2 u)
    constructor
    · rintro (u | ⟨c, hc, e, m, w⟩)
      · exact (i.2.1 u).elim
      · exact ⟨c, hc, nt, ⟨e, m⟩, (holdsAs_iff i ⟨e, m⟩ c).2 w⟩
    · rintro ⟨c, hc, -, j, w⟩; exact .inr ⟨c, hc, j.1, j.2, (holdsAs_iff i j c).1 w⟩
theorem invC_start (k : C.In γ → K) (z : M.Coins) (hu : ¬ C.Clashes γ (withKeys C (start z) γ k)) : InvC C γ k (withKeys C (start z) γ k) :=
  ⟨fun i => patch_in C γ _ _ i, hu, fun _ _ ⟨_, m, _⟩ => m⟩

variable [Fintype K] [Nonempty K]
theorem funs_at {ι : Type} [Fintype ι] (i : ι) (φ : (ι → K) → ℝ≥0∞) :
    ∑' u, funs ι K u * φ u = ∑' u, funs ι K u * ∑' v, unif K v * φ (update u i v) := (sum_update i φ).symm.trans (wswap _ _ _)
theorem ind_exists {ι β : Type} [Fintype ι] (P : ι → β → Prop) (b : β) :
    Textbook.ind (fun b => ∃ i, P i b) b ≤ ∑ i, Textbook.ind (P i) b := by
  by_cases u : ∃ i, P i b
  · obtain ⟨i, u⟩ := u
    exact (Textbook.ind_le _ _).trans ((if_pos u).ge.trans
      (Finset.single_le_sum (f := fun i => Textbook.ind (P i) b) (fun _ _ => zero_le) (Finset.mem_univ i)))
  · exact (if_neg u).le.trans zero_le
theorem funs_share {ι : Type} [Fintype ι] (P : ι → (ι → K) → Prop) {c : ℝ≥0∞}
    (h : ∀ i (u : ι → K) (f : K → ι → K), (∀ v, f v i = v) → (∀ v j, j ≠ i → f v j = u j) →
      ∑' v, unif K v * Textbook.ind (P i) (f v) ≤ c) :
    ∑' u, funs ι K u * Textbook.ind (fun u => ∃ i, P i u) u ≤ Fintype.card ι * c := by
  refine (wsum_le fun u _ => ind_exists P u).trans ((wsum_fin _ _).trans_le ?_)
  refine (Finset.sum_le_sum fun i _ => (funs_at i _).trans_le ((wsum_le fun u _ => h i u _ (fun _ => update_self ..)
    fun _ _ t => update_of_ne t ..).trans (psum_const _ c).le)).trans (by simp)
theorem share_holdsC (s : M.State) (c : M.Call G) : ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => holdsC C γ u s c) u ≤
    Fintype.card (C.In γ) * ((Fintype.card K : ℝ≥0∞)⁻¹ * M.ν) := by
  refine le_trans (wsum_le fun u _ => ?_) (funs_share (fun i u => HoldsAs (u i) i.1 (C.whole s) c) fun i u f f1 _ => ?_)
  · unfold Textbook.ind; split_ifs with a b
    exacts [le_rfl, (b a.2).elim, zero_le, le_rfl]
  · refine le_trans (le_of_eq (tsum_congr fun v => ?_)) ((holds_share i.1 (C.whole s) c).trans
      (by gcongr; exact_mod_cast places_le i.1 (C.whole s) c))
    simp only [Textbook.ind, f1]
theorem share_clashC (s : M.State) : ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => C.Clashes γ (withKeys C s γ u)) u ≤
    Fintype.card (C.In γ) * .ofReal ((Fintype.card M.E - 1) / Fintype.card K) := by
  refine le_trans (wsum_le fun u _ => ?_) (funs_share (fun i u => ∃ e' ≠ i.1, C.patch γ u s.key e' = u i) fun i u f f1 f2 => ?_)
  · unfold Textbook.ind; split_ifs with a b
    · exact le_rfl
    · obtain ⟨e, m, e', ne, w⟩ := a
      exact (b ⟨⟨e, m⟩, e', ne, w.trans (patch_in C γ u s.key ⟨e, m⟩)⟩).elim
    · exact zero_le
    · exact le_rfl
  · refine (share_le (Finset.univ.erase i.1) (fun e' v => C.patch γ u s.key e' = v) (fun _ _ _ w w' => w.symm.trans w')
      (fun v => ∃ e' ≠ i.1, C.patch γ (f v) s.key e' = f v i) fun v ⟨e', ne, w⟩ => ⟨e', by simp [ne], ?_⟩).trans
      (le_of_eq ?_)
    · rw [f1] at w
      rw [← w]; unfold Cells.patch; split_ifs with m
      · rw [f2 v _ fun t => ne (congrArg Subtype.val t)]
      · rfl
    · have : 1 ≤ Fintype.card M.E := Fintype.card_pos_iff.2 ⟨i.1⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub this,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm,
        div_eq_mul_inv]

variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ}
theorem cblind_share (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a) {m : ℕ} (hm : ∀ s (c : M.Call G),
      ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => holdsC C γ u s c) u ≤ m * ((Fintype.card K : ℝ≥0∞)⁻¹ * M.ν))
    {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (hb : ∀ (E' : Env G RG) g x₀ (z : M.Coins) u, InvC C γ u (withKeys C (start z) γ u) →
      fm (tab E' g) (sure E' g) (Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w (A.tree (start z).pub)
        (withKeys C (start z) γ u)) (Textbook.ind (C.wins γ)) A.start x₀ ≤
      .ofReal ca * Weak.wt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (fun s x => otherC C γ s x ∨ C.exposes γ s x)
        w (A.tree (start z).pub) A.start (start z) x₀ +
      .ofReal cb * Weak.cnt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (fun s x => otherC C γ s x ∨ C.exposes γ s x)
        w (A.tree (start z).pub) A.start (start z) x₀) :
    C.accepts pt E A γ cl w false ≤ Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K) +
      m * (ca * (q * (M.ν / Fintype.card K)) + cb * (n * (M.ν / Fintype.card K))) := by
  set r : ℕ := Fintype.card (C.In γ)
  set μK : ℝ≥0∞ := m * ((Fintype.card K : ℝ≥0∞)⁻¹ * M.ν)
  have hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 (plain (fun s => pt (C.whole s)) RG) :=
    host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩
  have coin (z : M.Coins) : ∑ u, funs (C.In γ) K u * (if C.Clashes γ (withKeys C (start z) γ u) then 0 else
      cval C E A pt γ cl w (withKeys C (start z) γ u)) ≤ .ofReal ca * (μK * q) + .ofReal cb * (μK * n) := by
    let P (u : C.In γ → K) := (Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w (A.tree (start z).pub)
      (withKeys C (start z) γ u)).shadow A.start
    let co (u : C.In γ → K) : ℝ≥0∞ := if C.Clashes γ (withKeys C (start z) γ u) then 0 else funs (C.In γ) K u
    let T (u : C.In γ → K) : Term RG (fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) := ⟨P u, fun r => co u * Textbook.ind (C.wins γ) r⟩
    have eqv (u) : funs (C.In γ) K u * (if C.Clashes γ (withKeys C (start z) γ u) then 0 else
        cval C E A pt γ cl w (withKeys C (start z) γ u)) = (T u).val E (fun _ => unif M.Y) := by
      rw [val_smul (P u) (co u)]
      simp only [co]; split_ifs
      · rw [mul_zero, zero_mul]
      · rfl
    rw [Finset.sum_congr rfl fun u _ => eqv u]
    refine (mix₂ (fun _ => unif M.Y) hE T T 0 _ fun E' hs g x₀ => ?_).trans (le_of_eq (by rw [zero_mul, zero_add]))
    rw [zero_mul, zero_add]
    have M1 : Textbook.M A.start = 1 := by rw [Textbook.M, hA.1, ENNReal.ofReal_one]
    set Aw := fun u => Weak.wt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ)
      (fun s x => otherC C γ s x ∨ C.exposes γ s x) w (A.tree (start z).pub) A.start (start z) x₀
    set Bw := fun u => Weak.cnt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ)
      (fun s x => otherC C γ s x ∨ C.exposes γ s x) w (A.tree (start z).pub) A.start (start z) x₀
    have one (u) : (T u).at E' g x₀ ≤ funs (C.In γ) K u * (.ofReal ca * Aw u + .ofReal cb * Bw u) := by
      rw [at_smul (P u) (co u)]
      simp only [co]
      split_ifs with ck
      · simp
      · refine mul_le_mul_right ?_ _
        exact (at_wreport hA hs hp _ _ h0 h1 _ _ _ g x₀).trans_le (hb E' g x₀ z u (invC_start u z ck))
    refine (Finset.sum_le_sum fun u _ => one u).trans ?_
    have sA : ∑ u, funs (C.In γ) K u * Aw u ≤ μK * q := by
      refine le_of_eq_of_le (tsum_fintype (L := .unconditional _) _).symm ?_
      refine (Weak.wt2_apart (tab E' g) (sure E' g) (plain pt₀ RG) (ω := funs (C.In γ) K) (W := fun u => holdsC C γ u)
        hm h0 h1 (hA.2 _) A.start (start z) x₀).trans (le_of_eq ?_)
      rw [M1, mul_one]
    have sB : ∑ u, funs (C.In γ) K u * Bw u ≤ μK * n := by
      refine le_of_eq_of_le (tsum_fintype (L := .unconditional _) _).symm ?_
      refine (Weak.cnt2_apart (tab E' g) (sure E' g) (plain pt₀ RG) (ω := funs (C.In γ) K) (W := fun u => holdsC C γ u)
        hm (fun u s c w => w.2.elim fun _ v => holds_string v) h0 h1 (hA.2 _) A.start (start z) x₀).trans
        (le_of_eq ?_)
      rw [M1, mul_one]
    calc ∑ u, funs (C.In γ) K u * (.ofReal ca * Aw u + .ofReal cb * Bw u)
        = .ofReal ca * ∑ u, funs (C.In γ) K u * Aw u + .ofReal cb * ∑ u, funs (C.In γ) K u * Bw u := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          all_goals exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ _ := by gcongr
  have k0 : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have p0 : (0 : ℝ) ≤ r * ((Fintype.card M.E - 1) / Fintype.card K) := by
    rcases Nat.eq_zero_or_pos r with z | z
    · simp [z]
    · obtain ⟨i⟩ := Fintype.card_pos_iff.1 z
      have n1 : (1 : ℝ) ≤ Fintype.card M.E := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i.1⟩ : 0 < Fintype.card M.E)
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) k0.le)
  have mu (l : ℕ) : μK * l = .ofReal (m * (l * (M.ν / Fintype.card K))) := by
    simp only [μK]
    rw [inv_card, ← ENNReal.ofReal_natCast M.ν, ← ENNReal.ofReal_natCast l, ← ENNReal.ofReal_natCast m,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [show (m : ℝ) * (ca * (q * (M.ν / Fintype.card K)) + cb * (n * (M.ν / Fintype.card K))) =
    ca * (m * (q * (M.ν / Fintype.card K))) + cb * (m * (n * (M.ν / Fintype.card K))) by ring, ← ENNReal.ofReal_le_ofReal_iff (by positivity), caccepts_eq C hA hE hpt h0 h1, ENNReal.ofReal_add p0 (by positivity),
    ← psum_const (unif M.Coins) (_ + _)]
  refine wsum_le fun z _ => ?_
  have cb' := coin z
  rw [mu, mu, ← ENNReal.ofReal_mul ca0, ← ENNReal.ofReal_mul cb0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← tsum_fintype (L := .unconditional _)] at cb'
  have sc := share_clashC (C := C) (γ := γ) (start z)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at sc
  refine le_trans ?_ (add_le_add sc cb')
  rw [← wsum_add]
  refine wsum_le fun u _ => ?_
  simp only [Bool.false_eq_true, if_false, Textbook.ind]
  split_ifs <;> simp
theorem cblind_linear (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (hb : ∀ (E' : Env G RG) g x₀ (z : M.Coins) u, InvC C γ u (withKeys C (start z) γ u) →
      fm (tab E' g) (sure E' g) (Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w (A.tree (start z).pub)
        (withKeys C (start z) γ u)) (Textbook.ind (C.wins γ)) A.start x₀ ≤
      .ofReal ca * Weak.wt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (fun s x => otherC C γ s x ∨ C.exposes γ s x)
        w (A.tree (start z).pub) A.start (start z) x₀ +
      .ofReal cb * Weak.cnt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (fun s x => otherC C γ s x ∨ C.exposes γ s x)
        w (A.tree (start z).pub) A.start (start z) x₀) :
    C.accepts pt E A γ cl w false ≤ Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K +
      (ca * (q * (M.ν / Fintype.card K)) + cb * (n * (M.ν / Fintype.card K)))) :=
  (cblind_share hA hE (fun s c => share_holdsC s c) hpt h0 h1 ca0 cb0 hb).trans_eq (mul_add _ _ _).symm
end Adaptive.Tables
