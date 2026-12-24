import Refine.RimeEarned.Proof.Laws
import Refine.RimeEarned.Proof.Math.Rows
/-! # Readings and facts that the proofs share -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
abbrev Grid := RimeCapped.Grid
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

/-! ## Rows -/
omit [rime_earned.Ext] in section
theorem IsRow.number (h : IsRow x ρ) : x.number.val = ρ.number := by rw [h.2.1]
theorem IsRow.t (h : IsRow x ρ) : x.t.val = ρ.T := by rw [h.2.1]
theorem IsRow.b1 (h : IsRow x ρ) : x.b1.val = ρ.b1 := by rw [h.2.1]
theorem IsRow.ba (h : IsRow x ρ) : x.ba.val = ρ.bA := by rw [h.2.1]
theorem IsRow.bb (h : IsRow x ρ) : x.bb.val = ρ.bB := by rw [h.2.1]
theorem IsRow.l (h : IsRow x ρ) : x.l.val = ρ.L := by rw [h.2.1]
theorem IsRow.ratio (h : IsRow x ρ) : x.ratio.val = ρ.L' := by rw [h.2.1]
theorem IsRow.fine (h : IsRow x ρ) : x.fine.val = ρ.L'' := by rw [h.2.1]
theorem IsRow.m (h : IsRow x ρ) : x.m.val = ρ.m := by rw [h.2.1]
theorem IsRow.ha (h : IsRow x ρ) : x.ha.val = ρ.hA := by rw [h.2.1]
theorem IsRow.hb (h : IsRow x ρ) : x.hb.val = ρ.hB := by rw [h.2.1]
theorem IsRow.ca (h : IsRow x ρ) : x.ca.val = ρ.cA := by rw [h.2.1]
theorem IsRow.cb (h : IsRow x ρ) : x.cb.val = ρ.cB := by rw [h.2.1]
theorem IsRow.d0 (h : IsRow x ρ) : x.d0.val = ρ.d0 := by rw [h.2.1]
theorem IsRow.cap (h : IsRow x ρ) : x.cap.val = ρ.cap := by rw [h.2.1]
theorem IsRow.s0 (h : IsRow x ρ) : x.s0.val = ρ.S0 := by rw [h.2.1]
theorem IsRow.k (h : IsRow x ρ) : x.k.val = ρ.K := by rw [h.2.1]
theorem IsRow.x1 (h : IsRow x ρ) : x.x1.val = ρ.X1 := by rw [h.2.1]
theorem IsRow.x2 (h : IsRow x ρ) : x.x2.val = ρ.X2 := by rw [h.2.1]
theorem IsRow.nb1 (h : IsRow x ρ) : x.nb1.val = ρ.nb1 := by rw [h.2.1]
theorem IsRow.nb2 (h : IsRow x ρ) : x.nb2.val = ρ.nb2 := by rw [h.2.1]
theorem IsRow.lm (h : IsRow x ρ) : x.lm.val = ρ.lm := by rw [h.2.1]
theorem IsRow.chi (h : IsRow x ρ) : x.chi.val = ρ.chi := by rw [h.2.1]
theorem IsRow.a1 (h : IsRow x ρ) : x.a1.val = ρ.a1 := by rw [h.2.1]
theorem IsRow.a2 (h : IsRow x ρ) : x.a2.val = ρ.a2 := by rw [h.2.1]
theorem IsRow.nr (h : IsRow x ρ) : x.nr.val = ρ.nr := by rw [h.2.1]
theorem IsRow.fm (h : IsRow x ρ) : x.fm.val = ρ.fm := by rw [h.2.1]
theorem IsRow.fe (h : IsRow x ρ) : x.fe.val = ρ.fe := by rw [h.2.1]
theorem IsRow.nc (h : IsRow x ρ) : x.nc.val = ρ.nc := by rw [h.2.1]
theorem IsRow.lv (h : IsRow x ρ) : x.lv.val = ρ.lv := by rw [h.2.1]
theorem IsRow.dl (h : IsRow x ρ) : x.dl.val = ρ.dl := by rw [h.2.1]
theorem IsRow.n (h : IsRow x ρ) : x.n.val = ρ.N := by rw [h.2.1]
theorem IsRow.bw (h : IsRow x ρ) : x.bw.val = ρ.bW := by rw [h.2.1]
theorem IsRow.l0 (h : IsRow x ρ) : x.l0.val = ρ.L0 := by rw [h.2.1]
theorem IsRow.hw (h : IsRow x ρ) : x.hw.val = ρ.hW := by rw [h.2.1]
theorem IsRow.cw (h : IsRow x ρ) : x.cw.val = ρ.cW := by rw [h.2.1]
theorem IsRow.ng (h : IsRow x ρ) : x.ng.val = ρ.ng := by rw [h.2.1]
theorem IsRow.nk (h : IsRow x ρ) : x.nk.val = ρ.nk := by rw [h.2.1]
theorem IsRow.h (h : IsRow x ρ) : x.h.val = ρ.h := by rw [h.2.1]
theorem IsRow.listed (h : IsRow x ρ) : x.listed.val = ρ.nl := by rw [h.2.1]
theorem IsRow.peak (h : IsRow x ρ) : x.peak.val = ρ.peak := by rw [h.2.1]
theorem IsRow.squares (h : IsRow x ρ) : x.squares.val = ρ.sq := by rw [h.2.1]
theorem IsRow.price (h : IsRow x ρ) : x.price.val = ρ.D := by rw [h.2.1]
theorem IsRow.ceiling (h : IsRow x ρ) : x.ceiling.val = ρ.C := by rw [h.2.1]
theorem IsRow.p1 (h : IsRow x ρ) : x.p1.val = ρ.P1 := by rw [h.2.1]
theorem IsRow.p2 (h : IsRow x ρ) : x.p2.val = ρ.P2 := by rw [h.2.1]
theorem IsRow.gam (h : IsRow x ρ) : x.gam.val = ρ.gam := by rw [h.2.1]
theorem IsRow.counts (h : IsRow x ρ) : nats x.counts.val = ρ.counts := by rw [h.2.1]
theorem IsRow.kind (h : IsRow x ρ) : kind x.kind = ρ.kind := by rw [h.2.1]
theorem IsRow.set (h : IsRow x ρ) : Mldsa.par x.set = ρ.P := by rw [h.2.1]
theorem IsRow.sizes (h : IsRow x ρ) : ρ.Sizes := rows_sizes ρ h.1

/-! ## Challenges and places -/
/-- n coefficients are 1 or -1, and the others are zero. -/
def Ternary (n : ℕ) (z : R) : Prop := (∀ i < 256, co z i = -1 ∨ co z i = 0 ∨ co z i = 1) ∧ ∑ i ∈ range 256, (co z i).natAbs = n
/-- The shape of c': at most 59 terms. -/
def Ball (z : R) : Prop := (∀ i < 256, co z i = -1 ∨ co z i = 0 ∨ co z i = 1) ∧ ∑ i ∈ range 256, (co z i).natAbs ≤ 59
def IsBall (c : Poly) (z : R) : Prop := Red c ∧ rq c = toRq z ∧ Ball z
structure IsSparse (s : spectrum.Sparse) (z : R) : Prop where
  (ball : Ball z) (len : Ternary s.len.val z) (places : (nats s.at.val).take s.len.val = (List.range 256).filter (co z · ≠ 0))
  (back : ∀ y < 512, (s.back.val[y]!).val = if y < 256 then co z (255 - y) else -co z (511 - y))
/-- The words hold the first n values of f. -/
def NatsAre {ty : UScalarTy} (n : ℕ) (l : List (UScalar ty)) (f : ℕ → ℕ) : Prop := nats l = (List.range n).map f
def IntsAre' {ty : IScalarTy} (n : ℕ) (l : List (IScalar ty)) (f : ℕ → ℤ) : Prop := ints l = (List.range n).map f
def IsFit (ρ : Row) (u : pick.Fit) (z : R) : Prop := IsBall u.c z ∧ NatsAre 128 u.spec.val (Spec z) ∧ co z 0 = 0 ∧ Passes ρ z
structure IsPick (φ : Fns) (ρ : Row) (u : pick.Pick) (y : Challenge) : Prop where
  (w₁ : u.w1.length = ρ.k ∧ ∀ p < ρ.nP, (((u.w1.val[p / 256]!).val[p % 256]!).val : ℤ) = y.w₁ p ∧ y.w₁ p < 16)
  (ctilde : bytes u.ctilde.val = y.ctilde ∧ y.ctilde.length = ρ.P.lambda / 4) (fit : IsFit ρ u.fit y.c ∧ fit φ ρ y.ctilde = some y.c)
/-- I lists m places in each scored row, in increasing order, and x holds them. -/
def IsPlaces (ρ : Row) (x : params.Places) (I : List ℕ) : Prop := x.m.val = ρ.m ∧ nats x.at.val = I.map (· % 256) ∧
  I.length = ρ.nR ∧ I.Pairwise (· < ·) ∧ ∀ i < ρ.nR, I[i]! / 256 = 1 + i / ρ.m

/-! ## Nonces -/
def Within (n b : ℕ) (v : ℕ → ℤ) : Prop := ∀ p < n, |v p| ≤ b
/-- The ranges of a nonce as it is drawn. -/
structure Fresh (ρ : Row) (a : Nonce) : Prop where
  (y : Within (256 * ρ.l) (2 ^ 20) a.y) (n : ∀ p < ρ.nP, |a.n p| ≤ ((ρ.grid p).hA * (ρ.grid p).dA + 1 : ℕ))
  (k : ∀ p < ρ.nP, -((ρ.grid p).hA : ℤ) ≤ a.k p ∧ a.k p < 16 * ρ.steps p + (ρ.grid p).hA)
  (u : ∀ p < ρ.nP, 0 ≤ (ρ.grid p).gA (a.k p) - a.n p ∧ (ρ.grid p).gA (a.k p) - a.n p < q)
def IsNonce (ρ : Row) (v : nonce.Nonce) (a : Nonce) : Prop :=
  Holds ρ.l v.y.val a.y ∧ Holds ρ.k v.n.val a.n ∧ Holds ρ.k v.k.val a.k ∧ Fresh ρ a
/-- n values, each below 16 L* of its place in an attempt. -/
def Coarse (ρ : Row) (n : ℕ) (v : List ℕ) : Prop := v.length = n ∧ ∀ p < n, v[p]! < 16 * ρ.steps (p % ρ.nP)

/-! ## Files -/
structure IsFile (f : file.File) (F : File) : Prop where
  (names : bytes f.gid.val = F.gid ∧ bytes f.fd.val = F.fd)
  (dual : f.dual.length = 512 ∧ ∀ j < 512, ∀ p < 256, (((f.dual.val[j]!).val[p]!).val : ℤ) = F.dual j p)
  (mu : f.mu.length = 192 ∧ ∀ j < 192, ∀ i < 512, ((f.mu.val[j]!).val[i]!).val = if j < i then F.mu j i else 0)
  (y : f.y.length = 512 ∧ ∀ j < 512, ∀ p < 256, ((f.y.val[j]!).val[p]!).val = F.y j p)
  (v0 : ∀ p < 256, (f.v0.val[p]!).val = F.v0 p)
  (high : AllRed f.high.val F.k ∧ f.high.length = F.k ∧ ∀ p < 256 * F.k, (((f.high.val[p / 256]!).val[p % 256]!).val : ℤ) = F.high p)
/-- The words hold the image o. -/
def IsImage (ρ : Row) (v : List U32) (o : ℕ → ℕ) : Prop := NatsAre ρ.nP v o ∧ ∀ p < ρ.nP, o p < q
/-- x holds u = (u₀, X^b, 0, …, 0) and o. -/
structure IsOffset (ρ : Row) (x : file.Offset) (u : ℕ → ℤ) (o : ℕ → ℕ) : Prop where
  (b : x.b.val < 128) (u : ∃ u₀, u = RimeCappedLevers.File.lift u₀ x.b.val ∧ ∀ p < 256, (x.u0.val[p]!).val = u₀ p ∧ |u₀ p| ≤ 2 ^ 23 + 2 ^ 19)
  (o : IsImage ρ x.o.val o)

/-! ## Sums and samples -/
/-- The least number from 1 to k that fails P, or zero. -/
def least (P : ℕ → Prop) (k : ℕ) : ℕ := ((List.range' 1 k).find? (¬ P ·)).getD 0
/-- The top sums are held mod 16, and the fine sums whole. -/
def IsHighs (ρ : Row) (u : view.Highs) (z : (ℕ → ℤ) × (ℕ → ℤ)) : Prop :=
  (u.top.length = ρ.nP * ρ.K ∧ ∀ p < ρ.nP * ρ.K, ((u.top.val[p]!).val : ℤ) = z.1 p % 16) ∧
  u.fine.length = ρ.nR * ρ.K ∧ ∀ i < ρ.nR * ρ.K, ((u.fine.val[i]!).val : ℤ) = z.2 i ∧ z.2 i ≤ 17 * ρ.L''
/-- The places of the scored rows that a sample holds. -/
def placesOf (m k : ℕ) (s : List U8) : List ℕ := (List.range k).flatMap fun r => (List.range m).map fun n => 256 * (r + 1) + (s[m * r + n]!).val
structure IsSample (ρ : Row) (u : samples.Sample) (y : R × List ℕ) : Prop where
  (c : IsSparse u.c y.1 ∧ u.c.len.val = ρ.P.tau - 1) (auto : IntsAre' 128 u.auto.val (auto y.1))
  (sets : y.2 = placesOf ρ.m (ρ.k - 1) u.sets.val ∧ y.2.Nodup ∧ ∀ p ∈ y.2, 256 ≤ p ∧ p < ρ.nP)

/-! ## Results -/
@[simp] theorem gives_ok {α β : Type} {P : α → β → Prop} {a b} : Gives P (.Ok a) (.ok b) ↔ P a b := Iff.rfl
@[simp] theorem gives_err {α β : Type} {P : α → β → Prop} {e w} : Gives P (.Err e) (.error w) ↔ why e = w := Iff.rfl
@[simp] theorem gives_ok_err {α β : Type} {P : α → β → Prop} {a w} : Gives P (.Ok a) (.error w) ↔ False := Iff.rfl
@[simp] theorem gives_err_ok {α β : Type} {P : α → β → Prop} {e b} : Gives P (.Err e) (.ok b) ↔ False := Iff.rfl
theorem need_pos {p : Prop} {w} (h : p) : need p w = .ok () := if_pos h
theorem need_neg {p : Prop} {w} (h : ¬ p) : need p w = .error w := if_neg h
@[simp] theorem must_some {α : Type} {w} {a : α} : must w (some a) = .ok a := rfl
@[simp] theorem must_none {α : Type} {w} : must w (none : Option α) = .error w := rfl
@[simp] theorem first_length (o : ℕ → Fin 256) (n : ℕ) : (first o n).length = n := by simp [first]
theorem decode_some {α : Type} {ok : α → Prop} {enc : α → Bytes} {b : Bytes} {v : α} (hv : ok v) (e : enc v = b)
    (inj : ∀ u, ok u → enc u = b → u = v) : decode ok enc b = some v := by
  have h : ∃ v, ok v ∧ enc v = b := ⟨v, hv, e⟩
  rw [decode, dif_pos h, inj _ h.choose_spec.1 h.choose_spec.2]
theorem decode_none {α : Type} {ok : α → Prop} {enc : α → Bytes} {b : Bytes} (h : ∀ v, ok v → enc v ≠ b) :
    decode ok enc b = none := dif_neg fun ⟨v, hv, e⟩ => h v hv e
theorem of_decode {α : Type} {ok : α → Prop} {enc : α → Bytes} {b : Bytes} {v : α} (h : decode ok enc b = some v) :
    ok v ∧ enc v = b := by
  unfold decode at h; split at h
  · next e => cases h; exact e.choose_spec
  · cases h
end
end Refine.RimeEarned
