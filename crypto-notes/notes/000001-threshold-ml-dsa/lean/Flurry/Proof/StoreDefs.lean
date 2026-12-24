import Flurry.Proof.Base
import Flurry.Proof.LineProof
import Flurry.Proof.Base.Ring
import Common.MLDSA
import Common.Basic
import Common.Tools.Ring
import Common.Tools.RingRot
import Common.Dist
import Common.Tools.Mean
import Common.Oracle
/-! # Stores: the relation between the game with Gaussian draws and the game that finds the last answer ahead -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting}

/-! ## Algebra -/
theorem modq_add {n : ℕ} (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := by funext i; simp [modq]
theorem modq_zero {n : ℕ} : modq (0 : Vec n ℤ) = 0 := by funext i; simp [modq]
theorem modq_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → Vec n ℤ) : modq (∑ i ∈ s, f i) = ∑ i ∈ s, modq (f i) := by
  funext k; simp [modq, Finset.sum_apply]
theorem scale_smul {n : ℕ} (c : Fin 256 → ℤ) (a : Fq) (v : Vec n Fq) : scale c (a • v) = a • scale c v := by
  funext i
  simp only [scale, ringMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring
theorem scale_zero {n : ℕ} (c : Fin 256 → ℤ) : scale c (0 : Vec n Fq) = 0 := by
  funext i; simp [scale, ringMul]
theorem scale_sum {n : ℕ} {ι : Type} (c : Fin 256 → ℤ) (s : Finset ι) (f : ι → Vec n Fq) :
    scale c (∑ i ∈ s, f i) = ∑ i ∈ s, scale c (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using scale_zero c
  | insert a s h ih => rw [sum_insert h, sum_insert h, Common.scale_add, ih]
theorem rot_add {n : ℕ} (r : ZMod 512) (u v : Vec n Fq) : rot r (u + v) = rot r u + rot r v := Common.scale_add _ u v
theorem rot_smul {n : ℕ} (r : ZMod 512) (a : Fq) (v : Vec n Fq) : rot r (a • v) = a • rot r v := scale_smul _ a v
theorem image_rot (A : Mat) (r : ZMod 512) (x : Pair) : image A (rot₂ r x) = rot r (image A x) := by
  simp only [image, rot₂, modq_rot, rot_add]
  rw [Negacyclic.rot_eq r (modq x.1), Common.app_scale, ← Negacyclic.rot_eq]
theorem unturn (A : Mat) (r : ZMod 512) (x : Pair) : rot (-r) (image A (rot₂ r x)) = image A x := by
  rw [image_rot, Common.rot_neg_rot]
/-- A Gaussian draw may be turned. -/
theorem mean_turn (s1 s2 : ℝ) (r : ZMod 512) (F : Pair → ℝ≥0∞) :
    mean (gauss₂ s1 s2) (fun x => F (rot₂ r x)) = mean (gauss₂ s1 s2) F := by
  conv_rhs => rw [← rotLaw s1 s2 r, mean_map]
  rfl

/-! ## The oracles' values -/
abbrev Oracle (G : Setting) := (z : Bytes ⊕ Own G) → Plain G z
variable (g : Oracle G) (A : Mat)
def gF (y : Bytes) : Out := g (.inl y)
def gP (st : Label G) (d : Dig) : Cover := g (.inr (.pad st d))
def turnAt (D : Finset (Party G)) (kid : Dig) : Party G → ZMod 512 := byPlace D (g (.inr (.g (.turn kid))))
def spinAt (ct : Request G) : Party G → ZMod 512 := byPlace ct.S (g (.inr (.g (.spin ct.kid ct.mu ct.salt ct.S ct.L))))
def stem (_grp : Bytes) (_D : Finset (Party G)) (kid : Dig) (j : Party G) : Label G := .token kid j
/-- The clipped challenge of a request on the table's pads at corrupt parties and the pads W at honest ones. -/
def chal (grp : Bytes) (D : Finset (Party G)) (ct : Request G) (W : Party G → Cover) : Fin 256 → ℤ :=
  G.clip (sampleInBall (gF g (take 48 (gF g (point A (G.row #D) ct (spinAt g ct)
    fun j => if j ∈ G.C then gP g (stem grp D ct.kid j) (ct.L j) else W j)))))
theorem point_congr (ρ : Row) (ct : Request G) (r : Party G → ZMod 512) {p p' : Party G → Cover}
    (h : ∀ j ∈ ct.S, p j = p' j) : point A ρ ct r p = point A ρ ct r p' := by
  unfold point; rw [Finset.sum_congr rfl fun j hj => by rw [h j hj]]

/-! ## The relation -/
/-- The fields that both games share come from K, and the others from P. -/
def mix (K P : Mid G) : Mid G := { P with
  cells := K.cells, log := K.log, fresh := K.fresh, dead := K.dead, points := K.points, base := K.base, kept := K.kept }
/-- Some party opened kid on grp and D. -/
def Has (m : Mem G) (kid : Dig) (grp : Bytes) (D : Finset (Party G)) : Prop :=
  ∃ i e, (i, kid, e) ∈ m.opened ∧ e.grp = grp ∧ e.D = D
def Full (m : Mem G) (kid : Dig) (D : Finset (Party G)) : Prop := ∀ j ∈ D \ G.C, m.Opened kid j
def Done (m : Mem G) (ct : Request G) : Prop := ∀ j ∈ ct.S \ G.C, m.Bound ct j
/-- What an honest party's answer holds beyond the answer of the second game. -/
def extra (c : Fin 256 → ℤ) (ct : Request G) (y s : Pair) (j : Party G) : Share :=
  modq y.1 + scale c (weight ct.S j • line G.C j • modq s.1)
/-- K is the state of the first game and K' of the second. W holds the pads written at Reveal, and Y the turned
nonces. -/
structure Match (m : Mem G) (K K' : Mid G) (W : Request G → Party G → Cover) (Y : Request G → Party G → Pair) : Prop where
  same : mix K K' = K'
  points : ∀ kid j, (K'.pieces kid j).1 = (K.pieces kid j).1
  plain : ∀ kid, K'.plant kid = none → ∀ j, (K'.pieces kid j).2 = (K.pieces kid j).2
  lead : ∀ kid p, K'.plant kid = some p → p.1 < K'.count ∧ ∃ grp D, Has m kid grp D ∧ Full m kid D ∧ ∃ L ∈ D \ G.C,
    K'.secret p.1 = rot₂ (turnAt g D kid L) (K.pieces kid L).2 ∧ (K'.pieces kid L).2 = 0 ∧
    ∀ j ≠ L, (K'.pieces kid j).2 = (K.pieces kid j).2
  planted : ∀ kid grp D, Has m kid grp D → Full m kid D → K'.plant kid ≠ none
  nonce : ∀ τ a ct k, m.tokens τ = some a → a.bound = some ct → m.keys a.key = some k →
    Y ct k.i = rot₂ (spinAt g ct k.i) (K.x τ)
  cell : ∀ ct grp D j, Has m ct.kid grp D → m.Bound ct j → ∃ sd, K.cells (stem grp D ct.kid j, sd) = some (ct.L j, W ct j)
  logged : ∀ st sd v, K.cells (st, sd) = some v → (.inl (.commit st sd), v.1) ∈ K.log
  clean : ∀ kid j sd, j ∈ G.C → K.cells (.token kid j, sd) = none
  part : ∀ ct, ¬ Done m ct → (∀ j, m.Bound ct j → K'.pads ct j = W ct j) ∧
    K'.sum ct = ∑ j ∈ ct.S \ G.C with m.Bound ct j, Y ct j
  full : ∀ ct grp D, Has m ct.kid grp D → (∃ j, m.Bound ct j) → Done m ct → ∃ p, K'.plant ct.kid = some p ∧
    K'.z ct = modq (scale₂ (chal g A grp D ct (W ct)) (K'.secret p.1) + ∑ j ∈ ct.S \ G.C, Y ct j).1
  quiet : ∀ ct, (∀ j, (j, ct) ∉ m.answered) → K.debt ct = K'.debt ct
  seen : ∀ ct grp D j, Has m ct.kid grp D → (j, ct) ∈ m.answered → ∀ l ∈ ct.S,
    ∃ sd, (.inl (.commit (stem grp D ct.kid l) sd), ct.L l) ∈ K.log
  owed : ∀ ct grp D p, Has m ct.kid grp D → K'.plant ct.kid = some p → Done m ct → (∃ j ∈ ct.S \ G.C, (j, ct) ∉ m.answered) →
    K.debt ct = K'.debt ct + ∑ j ∈ ct.S \ G.C with (j, ct) ∈ m.answered,
      extra (chal g A grp D ct (W ct)) ct (Y ct j) (K'.secret p.1) j
  fixed : ∀ ct c, K'.chal ct = some c → (∃ j, m.Bound ct j) ∧ Done m ct ∧
    ∀ grp D, Has m ct.kid grp D → c = chal g A grp D ct (W ct)
/-- K₂ comes after K: the log and the digests grew, and a dead run stays dead. -/
def Grows (K K₂ : Mid G) : Prop := K.log ⊆ K₂.log ∧ K.fresh <:+ K₂.fresh ∧ (K.dead → K₂.dead)
/-- The same, and the cells, pieces, nonces and debts stayed. -/
def Calm (K K₂ : Mid G) : Prop :=
  Grows K K₂ ∧ K₂.cells = K.cells ∧ K₂.pieces = K.pieces ∧ K₂.x = K.x ∧ K₂.debt = K.debt
/-- The parts of the history that the relation reads stayed. -/
def Still (m m₂ : Mem G) : Prop := m₂.opened = m.opened ∧ m₂.revealed = m.revealed ∧ m₂.answered = m.answered ∧
  ∀ τ a ct k, m₂.tokens τ = some a → a.bound = some ct → m₂.keys a.key = some k →
    m.tokens τ = some a ∧ ∃ k₀, m.keys a.key = some k₀ ∧ k₀.i = k.i
theorem Grows.refl (K : Mid G) : Grows K K := ⟨fun _ h => h, List.suffix_rfl, id⟩
theorem Grows.trans {K K₂ K₃ : Mid G} (h : Grows K K₂) (h' : Grows K₂ K₃) : Grows K K₃ :=
  ⟨fun _ x => h'.1 (h.1 x), h.2.1.trans h'.2.1, h'.2.2 ∘ h.2.2⟩
theorem Grows.good {K K₂ : Mid G} (h : Grows K K₂) (h₂ : K₂.Good) : K.Good :=
  ⟨fun a ha b hb => h₂.1 a (h.1 ha) b (h.1 hb), h₂.2.1.sublist h.2.1.sublist, fun d => h₂.2.2 (h.2.2 d)⟩
theorem Calm.refl (K : Mid G) : Calm K K := ⟨.refl K, rfl, rfl, rfl, rfl⟩
theorem Calm.trans {K K₂ K₃ : Mid G} (h : Calm K K₂) (h' : Calm K₂ K₃) : Calm K K₃ :=
  ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩
variable {g A} {m m₂ : Mem G} {K K' K₂ : Mid G} {W : Request G → Party G → Cover} {Y : Request G → Party G → Pair}
theorem Match.calm (h : Match g A m K K' W Y) (s : Still m m₂) (c : Calm K K₂) : Match g A m₂ K₂ (mix K₂ K') W Y := by
  obtain ⟨o, r, a, t⟩ := s; obtain ⟨⟨l, -, -⟩, hc, hp, hx, hd⟩ := c
  have e1 : Has m₂ = Has m := by funext; simp only [Has, o]
  have e2 : Full m₂ = Full m := by funext; simp only [Full, Mem.Opened, o]
  have e3 : m₂.Bound = m.Bound := by funext; simp only [Mem.Bound, r]
  have e4 : Done m₂ = Done m := by funext; simp only [Done, e3]
  refine ⟨rfl, hp ▸ h.points, hp ▸ h.plain, ?_, ?_, fun τ b ct k h1 h2 h3 => ?_, ?_, ?_, hc ▸ h.clean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2, hp]; exact h.lead
  · rw [e1, e2]; exact h.planted
  · obtain ⟨h4, k₀, h5, h6⟩ := t τ b ct k h1 h2 h3
    rw [hx, ← h6]; exact h.nonce τ b ct k₀ h4 h2 h5
  · rw [e1, e3, hc]; exact h.cell
  · rw [hc]; exact fun st sd v hv => l (h.logged st sd v hv)
  · rw [e3, e4]; exact h.part
  · rw [e1, e3, e4]; exact h.full
  · rw [a, hd]; exact h.quiet
  · rw [e1, a]; exact fun ct grp D j h1 h2 i hi => (h.seen ct grp D j h1 h2 i hi).imp fun _ => fun x => l x
  · rw [e1, e4, a, hd]; exact h.owed
  · rw [e1, e3, e4]; exact h.fixed
theorem match_start : Match g A (.empty : Mem G) (.empty 0) (.empty 0) 0 0 := by
  refine ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => ?_, ?_, fun _ _ _ _ h => ?_, ?_, fun _ _ _ h => ?_,
    fun _ _ _ _ => rfl, fun _ _ => ⟨?_, ?_⟩, ?_, fun _ _ => rfl, ?_, ?_, fun _ _ h => nomatch h⟩
  · cases h
  · rintro _ _ _ ⟨_, _, h, -⟩; cases h
  · cases h
  · rintro _ _ _ _ ⟨_, _, h, -⟩; cases h
  · cases h
  · rintro _ ⟨_, _, h⟩; cases h
  · simp [Mid.empty]
  · rintro _ _ _ ⟨_, _, h, -⟩; cases h
  · rintro _ _ _ _ ⟨_, _, h, -⟩; cases h
  · rintro _ _ _ _ ⟨_, _, h, -⟩; cases h

/-! ## Facts on the history -/
theorem reserve_pos (peak : 0 < G.P) (h : ℕ) : 0 < charge (G.P * 2 ^ 32) (h + 1) :=
  Nat.div_pos (by have := Nat.mul_pos peak (Nat.two_pow_pos 32); omega) (by positivity)
theorem has_one (I : m.Inv) {kid grp D grp' D'} (h : Has m kid grp D) (h' : Has m kid grp' D') : grp = grp' ∧ D = D' := by
  obtain ⟨i, e, h, rfl, rfl⟩ := h; obtain ⟨i', e', h', rfl, rfl⟩ := h'
  obtain rfl : e = e' := I.opened.2.2.1 _ h _ h' rfl
  exact ⟨rfl, rfl⟩
theorem has_key (I : m.Inv) {κ k} (h : m.keys κ = some k) : Has m k.kid k.grp k.D := by
  obtain ⟨e, h1, h2, -⟩ := (I.keys κ k h).2.2.2.2.2.2.1
  exact ⟨_, e, h1, h2.1, h2.2.1⟩
theorem of_bound (I : m.Inv) {ct j} (h : m.Bound ct j) :
    j ∈ ct.S \ G.C ∧ ∃ grp D, Has m ct.kid grp D ∧ Full m ct.kid D := by
  obtain ⟨r, msg, h⟩ := h
  obtain ⟨h1, -, -, h2, h3, ⟨grp, ds, h4⟩, h5⟩ := I.revealed.2 j r msg ct h
  obtain ⟨e, h6, h7⟩ := I.finished _ _ _ _ h4
  exact ⟨mem_sdiff.2 ⟨h2, h3⟩, grp, r.D, ⟨j, e, h1 ▸ h6, h7.1, h7.2.1⟩, h1 ▸ h5⟩
end Flurry.Store
