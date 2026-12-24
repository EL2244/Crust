import Refine.Freshet.Proof.Game.Dealt.Layout
import Refine.Freshet.Proof.Table
import Refine.Nilas.Proof.Game.Tables
/-! # A dealt holding votes as the model's party does -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet Dealt
open scoped ENNReal
variable [Lock] {Y : Setting}
variable {a : Rho × Mat} {m : Views.State Y.St} {T : Table} {i : Party Y} {o : Offsets Y} {O : Oracles} {g : Y.Table}

/-- The holding with its marks. -/
def holds (m : Views.State Y.St) (i : Party Y) (o : Offsets Y) (T : Table) (marks : Bool → List Bytes) : Holding :=
  ⟨i + 1, T.tab, dealt m i o T, marks false, marks true⟩
theorem Laid.load (h : Laid a m T) : (dealt m i o T).length < 2 ^ 32 - 1 ∧
    load T (dealt m i o T) = .ok (holds m i o T fun _ => .replicate Y.views (zeros 64)) := by
  obtain ⟨-, c1, c2, -⟩ := count_ok h.ok.1 h.ok.2.2.2.2
  have hn := h.ok.1.2
  have hi := i.isLt
  have hs : Y.s.shareLen ≤ 2208 := by
    have := h.ok.1.sizes.2.2.2.2.2.2.2.2.2.2.2.1
    unfold Spec.Setting.shareLen; omega
  have hr : Y.s.recordLen ≤ 15624 := by unfold Spec.Setting.recordLen; omega
  have e : (dealt m i o T)[0]!.val = i + 1 := by
    have : (dealt m i o T)[0]! = Fin.ofNat 256 (i + 1) := by simp [dealt, holdingHead, le]
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · have := Nat.mul_le_mul hs c2
    have := Nat.mul_le_mul hr c1
    rw [h.dealt_length, h.recordAt]; omega
  · rw [Spec.load, if_neg, if_neg (not_not.2 h.tab_eq), e, h.views]
    · rfl
    · rw [h.views, e, h.s, h.dealt_length]
      exact not_or.2 ⟨not_not.2 rfl, not_or.2 ⟨fun c => (by rw [c] at e; cases e), by omega⟩⟩
theorem Laid.across (h : Laid a m T) (ψ) (y : F) (x : ℕ) :
    T.across (T.base.map fun b : ℕ => Views.poly2 (St := Y.St) ψ b y) x = Views.poly2 (St := Y.St) ψ x y := by
  obtain ⟨P, hP, e⟩ := poly2_column (St := Y.St) ψ y
  simp only [e]
  exact carry_eval (h.s ▸ h.table.2.1) h.ok.1 P (by rw [h.base_length]; exact hP) x
/-- The ballot on any row and the column of a polynomial of the dealt form. -/
theorem Laid.ballot (h : Laid a m T) (ht : ∀ z, Encodable z → ans Y O z = g z) (marks : Bool → List Bytes) (final : Bool) (d : Dig)
    {Ψ : F → F → F} (hΨ : ∃ ψ, Ψ = Views.poly2 (St := Y.St) ψ) (row : F → F) :
    (holds m i o T marks).ballot O T final.toNat (.ofFn d) (coeffs Y row) (T.base.map fun b : ℕ => Ψ b (Y.St.x i)) =
      ballotBytes O i final d (check O (.ofFn d) final.toNat (i + 1) (Ψ 0 (Y.St.x i))) row
        fun j => g (.g (.tag d final i j (Ψ (Y.St.x j) (Y.St.x i)))) := by
  obtain ⟨ψ, rfl⟩ := hΨ
  have e : T.s.parties = .ofFn fun j : Party Y => j.val + 1 := by
    rw [h.s]
    exact List.ext_getElem (by simp [Spec.Setting.parties]) fun k _ _ => by simp [Spec.Setting.parties, Nat.add_comm]
  simp only [Holding.ballot, holds, ballotBytes, h.seed_eq, h.across, Nat.cast_zero, e, List.flatMap_def, List.map_ofFn]
  congr 3
  funext j
  rw [← ht (.g (.tag d final i j _)) trivial]
  exact (ofFn_bytesG ..).symm
theorem Laid.mix_rows (h : Laid a m T) (ψ : Fin 4 → _) {Φ : Fin 4 → F → F → F} (hΦ : ∀ k, Φ k = Views.poly2 (St := Y.St) (ψ k))
    (p : ℕ) {dig : Bytes} {α : Fin 2 → F} (h0 : multiplier O dig 0 = α 0) (h1 : multiplier O dig 1 = α 1) :
    mix O (rowAt Φ o p i 0 ++ rowAt Φ o p i 1 ++ rowAt Φ o p i 2) (T.s.f + 1) dig = coeffs Y (Views.firstLock (St := Y.St) Φ α (Y.St.x i) +
      Views.firstLock (St := Y.St) (fun k _ => Locks.evalRow (o.row p k)) α 0) := by
  obtain rfl : Φ = fun k => Views.poly2 (St := Y.St) (ψ k) := funext hΦ
  rw [h.s, rowAt, rowAt, mix_append O (coeffs_length _) (coeffs_length _), poly2_mix, h0, h1, row_mix]
  simp only [rowAt, poly2_row, row_add, coeffs_row h.ok.1]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < Y.s.f + 1 := by simpa using h1
  rw [List.getElem_ofFn, Pi.add_apply, rowOf_mix]
  simp only [List.getElem_map, List.getElem_range, getElem!_pos, List.length_ofFn, hk, List.getElem_ofFn, Pi.add_apply]
  ring
theorem Laid.mix_columns (h : Laid a m T) (Φ : Fin 4 → F → F → F) {dig : Bytes} {α : Fin 2 → F} (h0 : multiplier O dig 0 = α 0)
    (h1 : multiplier O dig 1 = α 1) : mix O (columnAt T Φ i 0 ++ columnAt T Φ i 1 ++ columnAt T Φ i 2) T.s.t dig =
      T.base.map fun b : ℕ => Views.firstLock (St := Y.St) Φ α b (Y.St.x i) := by
  rw [h.s, mix_append O (h.column_length _ _) (h.column_length _ _), h0, h1]
  refine List.ext_getElem (by simp [h.base_length]) fun k h1 h2 => ?_
  have hk : k < T.base.length := by simpa using h2
  simp [hk, columnAt, Views.firstLock, mul_comm (α _)]
/-- The notarize vote of the model's party with the offsets, on bytes. -/
def firstVote (O : Oracles) (g : Y.Table) (Φ : Fin 4 → F → F → F) (o : Offsets Y) (p : ℕ) (i : Party Y) (d : Dig) : Bytes :=
  let Ψ := Views.firstLock (St := Y.St) Φ (g (.g (.mult d)))
  ballotBytes O i false d (.ofFn (g (.g (.check d i (Ψ 0 (Y.St.x i))))))
    (Ψ (Y.St.x i) + Views.firstLock (St := Y.St) (fun k _ => Locks.evalRow (o.row p k)) (g (.g (.mult d))) 0)
    fun j => g (.g (.tag d false i j (Ψ (Y.St.x j) (Y.St.x i))))
theorem Laid.notarize (h : Laid a m T) (ht : ∀ z, Encodable z → ans Y O z = g z) (marks : Bool → List Bytes) {M : Bytes} {p : ℕ}
    (e : T.placeOf M = .ok p) {Φ} (hΦ : m.locks p = some Φ) :
    let d : Dig := g (.g (.digest (T.tab ++ M)))
    (holds m i o T marks).notarize O T M = (mark (marks false) p (.ofFn d)).map fun l =>
      (firstVote O g Φ o p i d, holds m i o T (update marks false l)) := by
  intro d
  have hd : Spec.digest O T.tab M = .ofFn d := by
    rw [show d = ans Y O (.g (.digest (T.tab ++ M))) from (ht (.g (.digest _)) trivial).symm]
    exact (ofFn_bytesG ..).symm
  clear_value d
  have hα (k : Fin 2) : multiplier O (.ofFn d) k = g (.g (.mult d)) k := congrFun (ht (.g (.mult d)) trivial) k
  choose ψ hψ using h.shaped.locks p Φ hΦ
  have hrow := h.mix_rows (i := i) (o := o) ψ hψ p (hα 0) (hα 1)
  have hcol := h.mix_columns (i := i) Φ (hα 0) (hα 1)
  have hb := h.ballot (i := i) (o := o) ht marks false d (Ψ := Views.firstLock (St := Y.St) Φ (g (.g (.mult d))))
    ⟨_, by rw [funext hψ]; exact poly2_mix ..⟩ (Views.firstLock (St := Y.St) Φ (g (.g (.mult d))) (Y.St.x i) +
      Views.firstLock (St := Y.St) (fun k _ => Locks.evalRow (o.row p k)) (g (.g (.mult d))) 0)
  have hc (y : F) : check O (.ofFn d) false.toNat (i + 1) y = .ofFn (g (.g (.check d i y))) := by
    rw [← ht (.g (.check d i y)) trivial]
    exact (ofFn_bytesG ..).symm
  rw [hc] at hb
  have h1 : (holds m i o T marks).on T = .ok () := if_pos rfl
  have h2 : (holds m i o T marks).tab = T.tab := rfl
  have h3 : (holds m i o T marks).first = marks false := rfl
  simp only [Holding.notarize, h1, e, (h.parts (h.place e).2.1 hΦ (x := holds m i o T marks) rfl).1, h2, h3, hd, Bind.bind,
    Except.bind, hrow, hcol]
  cases mark (marks false) p (.ofFn d) with
  | error _ => rfl
  | ok l => exact congrArg (fun v => Except.ok (v, holds m i o T (update marks false l))) hb
/-- The finalize vote of the model's party with the offsets, on bytes. -/
def secondVote (O : Oracles) (g : Y.Table) (m : Views.State Y.St) (T : Table) (o : Offsets Y) (Φ : Fin 4 → F → F → F) (i : Party Y)
    (p : ℕ) (d : Dig) (c : Fin 256 → ℤ) : Bytes :=
  ballotBytes O i true d (.ofFn (g (.g (.key d i (Φ 3 0 (Y.St.x i)))))) (Φ 3 (Y.St.x i) + Locks.evalRow (o.row p 3))
    (fun j => g (.g (.tag d true i j (Φ 3 (Y.St.x j) (Y.St.x i))))) ++
  pack (.ofFn (nonceShare m i o T.bytes p + scale c (keyShare m i o (p / Y.S.cap)) + (g (.g (.pad d i (Φ 3 0 (Y.St.x i)))) : Share Y)))
theorem Laid.finalize (h : Laid a m T) (ht : ∀ z, Encodable z → ans Y O z = g z) (marks : Bool → List Bytes) {M : Bytes} {p : ℕ}
    (e : T.placeOf M = .ok p) {Φ} (hΦ : m.locks p = some Φ) (d : Dig) (salt : Core.Salt) {k} (hk : m.keys (p / Y.S.cap) = some k) :
    let H (x : Bytes) : Out := g (.h x)
    let mu := take 64 (H (take 64 (H (PK.of a k.t).encode) ++ Core.formatted salt M))
    let c := sampleInBall (H (take 48 (H (mu ++ w1Encode (T.entry p).w1))))
    (holds m i o T marks).finalize O T M ⟨T.tab, .ofFn d, .ofFn salt, M⟩ = (mark (marks true) p mu).map fun l =>
      (secondVote O g m T o Φ i p d c, holds m i o T (update marks true l)) := by
  intro H mu c
  obtain ⟨-, hp, hκ, -⟩ := h.place e
  obtain ⟨k', hk', hkey⟩ := h.key hp
  obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
  have hH (x : Bytes) (hx : Hashed x) : O.h x = H x := ht (.h x) hx
  have len := Refine.Nilas.Code.take_length
  have hch : Opened.challenge O ⟨T.tab, .ofFn d, .ofFn salt, M⟩ T =
      .ok ⟨p, T.entry p, mu, take 64 (H (mu ++ w1Encode (T.entry p).w1)), c⟩ := by
    have e1 : O.h (take 64 (O.h (T.terms.keyFor p)) ++ Nilas.formatted [] (.ofFn salt ++ M)) =
        H (take 64 (H (PK.of a k'.t).encode) ++ Core.formatted salt M) := by
      rw [hH _ (Refine.Nilas.Code.hashed_message ..), hkey, hH _ (Refine.Nilas.Code.hashed_key _)]; rfl
    have e2 : O.h (mu ++ w1Encode (T.entry p).w1) = H (mu ++ w1Encode (T.entry p).w1) := hH _ (.inl (by
      rw [List.length_append, len 64 (by omega), w1Encode_form, bitPack, List.length_ofFn]; omega))
    have e3 (y : Out) : O.h (take 48 y) = H (take 48 y) := hH _ (.inl (by rw [len 48 (by omega)]; omega))
    simp only [Opened.challenge, ne_eq, not_true, if_false, e, Bind.bind, Except.bind, e1, e3]
    rw [e2]; rfl
  have hs := h.shaped.locks p Φ hΦ 3
  have hb := h.ballot (i := i) (o := o) ht marks true d hs (Φ 3 (Y.St.x i) + Locks.evalRow (o.row p 3))
  have hc (y : F) : check O (.ofFn d) true.toNat (i + 1) y = .ofFn (g (.g (.key d i y))) := by
    rw [← ht (.g (.key d i y)) trivial]
    exact (ofFn_bytesG ..).symm
  rw [hc] at hb
  have h0 : T.across (columnAt T Φ i 3) 0 = Φ 3 0 (Y.St.x i) := by
    obtain ⟨ψ, hψ⟩ := hs
    rw [columnAt, hψ, h.across, Nat.cast_zero]
  have hz : (List.ofFn fun j => (pad O (.ofFn d) (i + 1) (Φ 3 0 (Y.St.x i)) T.s.width)[j.val]! +
      ((holds m i o T marks).nonceShare T p + scale c ((holds m i o T marks).keyShare T p)) j) =
      .ofFn (nonceShare m i o T.bytes p + scale c (keyShare m i o (p / Y.S.cap)) + (g (.g (.pad d i (Φ 3 0 (Y.St.x i)))) : Share Y)) := by
    have e1 := h.nonce_share (i := i) (o := o) hp
    have e2 := h.key_share (i := i) (o := o) hκ
    have e3 := h.span
    obtain ⟨s, tab, τ, base, x, en⟩ := T
    obtain rfl : s = Y.s := h.s
    have e4 : @Eq (Share Y) ((holds m i o ⟨Y.s, tab, τ, base, x, en⟩ marks).nonceShare ⟨Y.s, tab, τ, base, x, en⟩ p)
      (nonceShare m i o x p) := funext e1
    have e5 : @Eq (Share Y) ((holds m i o ⟨Y.s, tab, τ, base, x, en⟩ marks).keyShare ⟨Y.s, tab, τ, base, x, en⟩ p)
        (keyShare m i o (p / Y.S.cap)) := by
      rw [Holding.keyShare, e3]; exact funext e2
    rw [← e4, ← e5, ← ht (.g (.pad d i _)) trivial]
    exact congrArg List.ofFn (funext fun j => add_comm ..)
  have h1 : (holds m i o T marks).on T = .ok () := if_pos rfl
  have h2 : (holds m i o T marks).me = i + 1 := rfl
  have h3 : (holds m i o T marks).second = marks true := rfl
  simp only [Holding.finalize, h1, hch, (h.parts hp hΦ (x := holds m i o T marks) rfl).2, h2, h3, Bind.bind, Except.bind, ne_eq,
    not_true, if_false, h0, hz]
  cases mark (marks true) p mu with
  | error _ => rfl
  | ok l => exact congrArg (fun v => Except.ok (v ++ _, holds m i o T (update marks true l))) hb

end Refine.Freshet.Code
