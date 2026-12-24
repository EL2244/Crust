import ExactSeeds.Statement.Dealings
import ExactSeeds.Proof.BatchDraw
import ExactSeeds.Proof.BatchDealt
import ExactSeeds.Proof.LinesLeaders
/-! # The draws of a batch in the order of its lines, and what real dealers must show -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal
variable {N : ℕ} (G : Program N) (r : BatchReq N)

theorem spread_zero {α : Type} [Zero α] {n : ℕ} : spread (0 : α) (0 : Fin n → α) = 0 := funext fun i => by simp [spread]
theorem spread_add {α : Type} [AddZeroClass α] {n : ℕ} (v w : Fin n → α) (i : ℕ) :
    spread 0 (v + w) i = spread 0 v i + spread 0 w i := by
  unfold spread
  split_ifs <;> simp
theorem spread_of_le {α : Type} {n i : ℕ} (d : α) (v : Fin n → α) (h : n ≤ i) : spread d v i = d := dif_neg (not_lt.2 h)
theorem spread_of_lt {α : Type} {n i : ℕ} (d : α) (v : Fin n → α) (h : i < n) : spread d v i = v ⟨i, h⟩ := dif_pos h
theorem mean_surjective {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] (φ : A →+ B)
    (h : Surjective φ) (g : B → ℝ≥0∞) : (mean (unif A) fun a => g (φ a)) = mean (unif B) g := by
  rw [← unif_map_surjective φ h 0, mean_map]
  simp only [zero_add]
/-- Independent uniform draws pass through a bijection at each index. -/
theorem mean_many_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (n : ℕ) (e : ℕ → α ≃ β) (d : α) (d' : β)
    (g : (ℕ → β) → ℝ≥0∞) :
    (mean (many n (unif α) d) fun v => g fun i => if i < n then e i (v i) else d') = mean (many n (unif β) d') g := by
  rw [mean_many_unif, mean_many_unif, ← mean_unif_congr (Equiv.piCongrRight fun i : Fin n => e i)]
  refine congrArg _ (funext fun v => congrArg g (funext fun i => ?_))
  unfold spread
  split_ifs <;> rfl

/-! ## Gates -/

section Gates
variable {f : ℕ} {S : Sets N f} (hS : S.Valid) {ℓ : Fin f ↪ Fin N}
include hS
theorem hides_none (h : S.hides ℓ = none) : S.H = univ.map ℓ := by_contra fun c => by
  obtain ⟨j, hj⟩ := (hS.2.2.2 ℓ).2 _ hS.2.1 c
  simpa [hj] using List.find?_eq_none.1 h j (List.mem_finRange j)
theorem hides_some {j : Fin f} (h : S.hides ℓ = some j) : S.H ∈ S.family ℓ j ∧ ℓ j ∉ S.H :=
  have : S.H ∈ S.family ℓ j := by simpa using List.find?_some h
  ⟨this, (hS.2.2.2 ℓ).1 j _ this⟩
/-- The hidden summand is the number of some known bits plus the piece. -/
theorem gate_hides (p : Gates N f) (g k) : ∃ c : Fin 10 → Bit, ∀ x, S.gate (p.add S.H x) g k (S.hides (p.lead g k)) =
    numberEquiv 10 (c + x g k (S.hides (p.lead g k))) := by
  have same (y : Fin 10 → Bit) : Fin.ofNat 1024 (number y) = numberEquiv 10 y := Fin.ext (Nat.mod_eq_of_lt (number_lt y))
  cases h : S.hides (p.lead g k) with
  | none => exact ⟨_, fun x => (same _).trans (congrArg _ (congrArg (p.bits g k none (univ.map (p.lead g k)) + ·)
      (if_pos (hides_none hS h).symm)))⟩
  | some j =>
    refine ⟨∑ T ∈ S.family (p.lead g k) j, p.bits g k (some j) T, fun x => (same _).trans (congrArg _ ?_)⟩
    refine (if_neg (hides_some hS h).2).trans ?_
    simp only [Gates.add, sum_add_distrib, sum_ite_eq', if_pos (hides_some hS h).1]
theorem mean_hidden (p : Gates N f) (n : ℕ) (φ : (ℕ → Gate) → ℝ≥0∞) :
    (mean (many n (unif (Vec 6 (Fin 10 → Bit))) 0) fun b => φ fun i k =>
      if i < n then S.gate (p.add S.H fun i k _ => b i k) i k (S.hides (p.lead i k)) else 0) = mean (many n (unif Gate) 0) φ := by
  choose c hc using gate_hides hS p
  rw [← mean_many_equiv (β := Gate) n (fun i => Equiv.piCongrRight fun k => (Equiv.addLeft (c i k)).trans (numberEquiv 10)) 0 0]
  refine congrArg _ (funext fun b => congrArg φ (funext fun i => funext fun k => ?_))
  split_ifs
  exacts [hc .., rfl]
omit hS in
theorem gate_congr (p : Gates N f) {x y g k o} (h : x g k o = y g k o) : S.gate (p.add S.H x) g k o = S.gate (p.add S.H y) g k o := by
  cases o <;> simp only [Sets.gate, Gates.add, h]
  rfl
theorem mean_gates (p : Gates N f) (n : ℕ) (φ : (ℕ → Vec 6 (Option (Fin f) → Fin 1024)) → ℝ≥0∞) :
    let X := many n (unif (Vec 6 (Option (Fin f) → Fin 10 → Bit))) 0
    (mean X fun x => φ (S.gate (p.add S.H x))) = mean X fun x => mean (many n (unif Gate) 0) fun h => φ fun g k =>
      if g < n then update (S.gate (p.add S.H x) g k) (S.hides (p.lead g k)) (h g k) else S.gate (p.add S.H x) g k := by
  intro X
  let one (b : ℕ → Vec 6 (Fin 10 → Bit)) (g k) : Option (Fin f) → Fin 10 → Bit := Pi.single (S.hides (p.lead g k)) (b g k)
  trans mean (many n (unif (Vec 6 (Fin 10 → Bit))) 0) fun b => mean X fun x =>
    φ (S.gate (p.add S.H fun g => if g < n then x g + one b g else 0))
  · exact (mean_const ..).symm.trans (congrArg _ (funext fun b =>
      (mean_many_equiv n (fun g => Equiv.addRight (one b g)) 0 0 fun x => φ (S.gate (p.add S.H x))).symm))
  refine (mean_comm ..).trans (mean_congr _ fun x hx => ?_)
  rw [← mean_hidden hS (p.add S.H x)]
  refine congrArg _ (funext fun b => congrArg φ (funext fun g => funext fun k => funext fun o => ?_))
  by_cases hg : g < n
  · simp only [if_pos hg]
    by_cases e : o = S.hides (p.lead g k)
    · have : (p.add S.H x).add S.H (fun i k _ => b i k) = p.add S.H (x + fun i k _ => b i k) := by
        simp only [Gates.add, add_assoc, Pi.add_apply, ite_add_ite, add_zero]
      rw [e, update_self, this]
      exact gate_congr p (by simp [one, hg])
    · rw [update_of_ne e]
      exact gate_congr p (by simp [one, hg, e])
  · rw [if_neg hg]
    exact gate_congr p (by rw [if_neg hg, many_support hx (not_lt.1 hg)])
end Gates

/-! ## Lines -/

/-- The residues of the rounding, from one vector in the order of the lines. -/
theorem mean_round (n : ℕ) (g : (ℕ → Vec 6 Fq) → ℝ≥0∞) : mean (many n (unif (Vec 6 Fq)) 0) g =
    mean (unif (Fin (1536 * n) → Fq)) fun y => g fun a k => spread 0 y (1536 * a + k) := by
  let φ : (Fin (1536 * n) → Fq) →+ (Fin n → Vec 6 Fq) :=
    { toFun := fun y a k => spread 0 y (1536 * a + k), map_zero' := by simp only [spread_zero]; rfl
      map_add' := fun _ _ => funext fun _ => funext fun _ => spread_add .. }
  have hφ : Surjective φ := fun z => ⟨fun l => z ⟨l / 1536, by have := l.2; omega⟩ (.ofNat _ l), funext fun a => funext fun k => by
    have := a.2; have := k.2
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [spread_of_lt _ _ (by omega)]
    congr 1
    · exact Fin.ext (by show (1536 * a.val + k.val) / 1536 = _; omega)
    · exact Fin.ext (by show (1536 * a.val + k.val) % (6 * 256) = _; omega)⟩
  rw [mean_many_unif, ← mean_surjective φ hφ]
  refine congrArg _ (funext fun y => congrArg g (funext fun a => funext fun k => ?_))
  by_cases h : a < n
  · rw [spread_of_lt _ _ h]; rfl
  · rw [spread_of_le _ _ (not_lt.1 h), spread_of_le _ _ (by omega)]; rfl

theorem mean_each_unif {α β : Type} [Fintype α] [Nonempty α] {n : ℕ} (f : Fin n → α → β) (g : (Fin n → β) → ℝ≥0∞) :
    mean (each n fun i => (unif α).map (f i)) g = mean (unif (Fin n → α)) fun v => g fun i => f i (v i) := by
  induction n with
  | zero =>
    rw [each_zero, mean_pure', mean_congr _ (g' := fun _ => g Fin.elim0) fun v _ => congrArg g (Subsingleton.elim _ _), mean_const]
  | succ n ih =>
    rw [mean_each_succ, mean_unif_succ, mean_map]
    refine congrArg _ (funext fun a => (ih _ _).trans (congrArg _ (funext fun v => congrArg g (funext fun i => ?_))))
    cases i using Fin.cases <;> rfl
theorem slots_same {Q : Type} {R : Q → Type} (σ : Slots) (c : Part → Prop) : (uniformSlots σ c : Prog Q R _).Same
    (sample ((unif ((P : Part) → Fin (σ.count P) → Fp)).map fun v P => if c P then spread 0 (v P) else 0)) := by
  let e : ((P : Part) → Fin (σ.count P) → Fp) ≃ (Fin σ.low.slots → Fp) × (Fin σ.kept.slots → Fp) × (Fin σ.fresh.slots → Fp) :=
    { toFun := fun v => (v .low, v .kept, v .fresh), invFun := fun v => fun | .low => v.1 | .kept => v.2.1 | .fresh => v.2.2
      left_inv := fun v => funext fun P => by cases P <;> rfl, right_inv := fun _ => rfl }
  refine (same_bind (several_same _ _ _) fun _ => same_bind (several_same _ _ _) fun _ =>
    same_bind (several_same _ _ _) fun _ => same_pure _).trans (.of_eq (congrArg _ (ext_mean fun g => ?_)))
  simp only [mean_bind, mean_many_unif, mean_pure, mean_map]
  rw [← mean_unif_congr e.symm, mean_unif_prod]
  simp only [mean_unif_prod]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg g (funext fun P => ?_))))
  cases P <;> rfl
/-- The masks, from one vector for each kind of part in the order of the lines. -/
theorem mean_masks (g : (ℕ → PerSlot Fp) → ℝ≥0∞) : mean (law (masks G.slots r)) g =
    mean (unif ((P : Part) → Fin ((G.lay P).slots * made r P) → Fp)) fun y =>
      g fun i P j => if j < (G.lay P).slots then spread 0 (y P) ((G.lay P).slots * i + j) else 0 := by
  have hc (P : Part) : G.slots.count P = (G.lay P).slots := by cases P <;> rfl
  have hn (P : Part) : made r P ≤ max r.attempts.length (max r.kept r.fresh) := by cases P <;> simp [made]
  let φ : (Fin (max r.attempts.length (max r.kept r.fresh)) → (P : Part) → Fin (G.slots.count P) → Fp) →+
      ((P : Part) → Fin ((G.lay P).slots * made r P) → Fp) :=
    { toFun := fun v P l => spread 0 (spread 0 v (l / (G.lay P).slots) P) (l % (G.lay P).slots)
      map_zero' := by simp only [spread_zero, Pi.zero_apply]; rfl
      map_add' := fun _ _ => funext fun _ => funext fun _ => by simp only [spread_add, Pi.add_apply] }
  have hφ : Surjective φ := fun z => ⟨fun i P j => spread 0 (z P) ((G.lay P).slots * i + j), funext fun P => funext fun l => by
    have a : l / (G.lay P).slots < made r P := Nat.div_lt_of_lt_mul l.2
    have b : l % (G.lay P).slots < G.slots.count P := (Nat.mod_lt _ (G.lay P).pos).trans_eq (hc P).symm
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [spread_of_lt _ _ (a.trans_le (hn P)), spread_of_lt _ _ b]
    simp only [Nat.div_add_mod, spread_of_lt _ _ l.2]⟩
  rw [law_of_same (p := masks G.slots r) (same_map (same_each fun _ => slots_same _ _) _), mean_map, mean_each_unif, ← mean_surjective φ hφ]
  refine congrArg _ (funext fun v => congrArg g (funext fun i => funext fun P => funext fun j => ?_))
  by_cases hi : i < made r P
  · rw [dif_pos (hi.trans_le (hn P))]
    refine (congrFun (if_pos (by cases P <;> exact hi)) j).trans ?_
    split_ifs with hj
    · have : (G.lay P).slots * i + j < (G.lay P).slots * made r P := by nlinarith
      rw [spread_of_lt _ _ this]
      show _ = spread 0 (spread 0 v (((G.lay P).slots * i + j) / _) P) (((G.lay P).slots * i + j) % _)
      rw [Nat.mul_add_div (G.lay P).pos, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero,
        spread_of_lt _ v (hi.trans_le (hn P))]
    · exact spread_of_le _ _ ((hc P).trans_le (not_lt.1 hj))
  · have : (G.lay P).slots * made r P ≤ (G.lay P).slots * i + j := by nlinarith [not_lt.1 hi]
    rw [spread_of_le _ (φ v P) this, ite_self]
    split_ifs with h
    exacts [congrFun (if_neg fun c => hi (by cases P <;> exact c)) j, rfl]

/-- Uniform residues on the lines in use. -/
def lines : PMF PerLine := (unif ((s : Pool) → Fin (s.count G r) → ZMod s.m)).map fun y s => spread 0 (y s)
theorem mean_draw (g : Residues → ℝ≥0∞) : mean (draw G r) g = mean (lines G r) fun y =>
    mean (many r.gates (unif (Vec 6 Fq)) 0) fun μ => mean (many r.gates (unif Gate) 0) fun h => g (.of G y μ h) := by
  let e : ((s : Pool) → Fin (s.count G r) → ZMod s.m) ≃ (Fin (G.lines r) → Fq) × (Fin (1536 * r.attempts.length) → Fq) ×
      ((u : Use) → Fin (G.digits r u) → Fp) × ((P : Part) → Fin ((G.lay P).slots * made r P) → Fp) :=
    { toFun := fun y => (y .nonce, y .round, fun u => y (.digit u), fun P => y (.mask P))
      invFun := fun v => fun | .nonce => v.1 | .round => v.2.1 | .digit u => v.2.2.1 u | .mask P => v.2.2.2 P
      left_inv := fun v => funext fun s => by cases s <;> rfl, right_inv := fun _ => rfl }
  rw [draw_eq, lines, mean_map, ← mean_unif_congr e.symm]
  simp only [mean_bind, mean_pure, mean_unif_prod, mean_masks]
  rw [mean_many_unif]
  simp only [mean_round r.attempts.length]
  rfl
theorem line_of (y : PerLine) (μ : ℕ → Vec 6 Fq) (h : ℕ → Gate) : (Residues.of G y μ h).line G = y := funext fun s => by
  cases s with
  | nonce => rfl
  | digit u => rfl
  | round => exact funext fun l => congrArg (y .round) (Nat.div_add_mod l 1536)
  | mask P => exact funext fun l => (if_pos (Nat.mod_lt _ (G.lay P).pos)).trans (congrArg (y (.mask P)) (Nat.div_add_mod l _))

variable {G}
theorem mean_deal_raw (X : Dealers G) (S : Sets N G.f) (p : X.Known × Gates N G.f) (g : Cells X.ι × Residues → ℝ≥0∞) :
    mean (X.deal S r p) g = mean (uniform X.ι (X.groups r)) fun x => mean (many r.gates (unif (Vec 6 Fq)) 0) fun μ =>
      mean (many r.gates (unif (Vec 6 (Fin 10 → Bit))) 0) fun b => g (x, .of G (X.line r p.1 x) μ fun i k =>
        if i < r.gates then S.gate (p.2.add S.H fun i k _ => b i k) i k (S.hides (p.2.lead i k)) else 0) := by
  rw [Dealers.deal, law_of_same (same_bind (Prog.Same.refl _) fun _ => same_bind (several_same _ _ _) fun _ =>
    same_bind (several_same _ _ _) fun _ => same_pure _)]
  simp only [mean_bind, mean_pure]
  refine congrArg _ (funext fun x => ?_)
  symm
  rw [← mean_many_equiv r.gates (fun i => Equiv.addLeft (p.2.drawn i)) 0 0]
  rfl
theorem mean_deal (X : Dealers G) {S : Sets N G.f} (hS : S.Valid) (p : X.Known × Gates N G.f) (g : Cells X.ι × Residues → ℝ≥0∞) :
    mean (X.deal S r p) g = mean (uniform X.ι (X.groups r)) fun x => mean (many r.gates (unif (Vec 6 Fq)) 0) fun μ =>
      mean (many r.gates (unif Gate) 0) fun h => g (x, .of G (X.line r p.1 x) μ h) := by
  rw [mean_deal_raw]
  exact congrArg _ (funext fun x => congrArg _ (funext fun μ => mean_hidden hS p.2 _ fun h => g (x, .of G _ μ h)))
/-- Dealers give the draws of the model if the residues of their lines are uniform and independent of the rest, and the two
give the pieces back. -/
theorem give_of {X : Dealers G} (S : Sets N G.f) (hS : S.Valid) (h : X.Sound)
    (split : ∀ r p (g : PerLine → Cells X.ι → ℝ≥0∞), (mean (uniform X.ι (X.groups r)) fun x => g (X.line r p x) (X.clear r x)) =
      mean (lines G r) fun y => mean (uniform X.ι (X.groups r)) fun x => g y (X.clear r x))
    (back : ∀ r p, ∀ x ∈ (uniform X.ι (X.groups r)).support, X.fit r p (X.clear r x) (X.line r p x) = x) : X.Give S h := by
  intro r p
  have key (g : Residues → Cells X.ι → ℝ≥0∞) : (mean (X.deal S r p) fun v => g v.2 (X.clear r v.1)) =
      mean (draw G r) fun ξ => mean ((X.dealing S h).rest r) (g ξ) := by
    rw [mean_deal _ _ hS, mean_draw, split r p.1 fun y κ => mean _ fun μ => mean _ fun h => g (.of G y μ h) κ]
    refine congrArg _ (funext fun y => ?_)
    simp only [Dealers.dealing, mean_map]
    rw [mean_comm]
    exact congrArg _ (funext fun μ => mean_comm ..)
  have two : ∀ v ∈ (X.deal S r p).support, X.fit r p.1 (X.clear r v.1) (v.2.line G) = v.1 := by
    refine fun v hv => by_contra fun c => (mean_ind_eq_zero _ fun v : Cells X.ι × Residues =>
      X.fit r p.1 (X.clear r v.1) (v.2.line G) ≠ v.1).1 ?_ v hv c
    rw [mean_deal _ _ hS]
    simp only [line_of, mean_const]
    exact (mean_ind_eq_zero _ _).2 fun x hx c => c (back r p.1 x hx)
  refine ⟨ext_mean fun g => ?_, two, ext_mean fun g => ?_⟩
  · simp only [mean_map, mean_bind', mean_pure']
    exact key fun ξ κ => g (ξ, κ)
  · simp only [mean_map, mean_bind', mean_pure']
    refine .trans (mean_congr _ fun v hv => ?_) (key fun ξ κ => g (ξ, (X.dealing S h).entries r p κ ξ))
    simp only [Dealers.dealing, two v hv]
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Classical Finset Function Common Matrix ExactSeeds.Lines ExactSeeds.Batch Batch
theorem inverses : Inverses := by
  intro m f N _ P κ ι _ _ c party H hc hH
  have := (hides_iff m f c).1 hc (H.preimage party party.injective.injOn)
    ((card_le_card_of_injOn party (fun d h => by simpa using h) party.injective.injOn).trans hH)
  choose R h0 hR using fun i : κ => this (Pi.single i 1)
  refine ⟨of fun d i => R i d, ext fun i j => ?_, fun d hd => funext fun i => h0 i d (by simpa using hd)⟩
  rw [one_apply, ← Pi.single_apply j (1 : ZMod m) i, ← hR]
  rfl
theorem gatesDealt : GatesDealt := by
  intro N f n S p hS pieces
  refine ⟨fun ℓ => ⟨hides_none hS, fun j h => (hides_some hS h).2⟩, ext_mean fun φ => ?_⟩
  simp only [mean_map, mean_bind', mean_pure']
  exact mean_gates hS p n φ
end ExactSeeds.Proof
