import Refine.Freshet.Witness.Calls.Bodies
import Refine.Nilas.Witness.Calls
/-! # Outside calls that answer from the model's tables -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64)
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Nilas (label first)
open Refine.Nilas.Code (Answers Hashed sigOf flow fix_first peel)
open Refine.RangeKeys.Witness (quiet quiet_lengths)
open Refine.RangeKeys.Code (Lengths)
open _root_.Freshet
variable [Lock] {Y : Setting}

/-- The label and the input under which the crate asks for a point, if each spice is zero. H takes no label. -/
def asked (Y : Setting) : Views.Point Y.St → Bytes × Bytes
  | .h x => ([], x)
  | .g (.table x _) => (label "freshet/table", le 1 Y.s.n ++ x)
  | .g (.digest x) => (label "freshet/digest", x)
  | .g (.mult d) => (label "freshet/multipliers", .ofFn d)
  | .g (.tag d b i j y) => (label "freshet/tag", .ofFn d ++ le 1 b.toNat ++ zeros 16 ++ le 1 (i + 1) ++ le 1 (j + 1) ++ enc y)
  | .g (.check d i y) => (label "freshet/check", .ofFn d ++ le 1 (i + 1) ++ enc y)
  | .g (.key d i y) => (label "freshet/key", .ofFn d ++ le 1 (i + 1) ++ enc y)
  | .g (.salt d φ) => (label "freshet/salt", .ofFn d ++ encs (.ofFn φ))
  | .g (.pad d i y) => (label "freshet/pad", .ofFn d ++ le 1 (i + 1) ++ enc y)
omit [Lock] in
theorem peel_one {x x' : ℕ} {y y' : Bytes} (hx : x < 256) (hx' : x' < 256) (e : le 1 x ++ y = le 1 x' ++ y') : x = x' ∧ y = y' := by
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have := congrArg number e1
  rw [number_le, number_le] at this
  exact ⟨by omega, e2⟩
omit [Lock] in
theorem peel_party (ok : Y.s.Ok) {i j : Party Y} {y y' : Bytes} (e : le 1 (i + 1) ++ y = le 1 (j + 1) ++ y') : i = j ∧ y = y' := by
  have := ok.2
  have := peel_one (by omega) (by omega) e
  exact ⟨Fin.ext (by omega), this.2⟩
theorem enc_inj {y y' : F} (e : enc y = enc y') : y = y' :=
  List.singleton_injective (encs_injective (a₁ := [y]) (a₂ := [y']) (by simpa [encs] using e))
/-- The byte forms are one to one. -/
theorem asked_inj (ok : Y.s.Ok) {z z' : Views.Point Y.St} (h : Encodable z) (h' : Encodable z') (e : asked Y z = asked Y z') :
    z = z' := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  clear e
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rcases z' with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [asked, List.append_assoc] at e1 e2 <;> try exact absurd e1 (by decide)
  · rw [e2]
  · obtain rfl := List.append_cancel_left e2
    rw [show _ = Y.entries _ from h, show _ = Y.entries _ from h']
  · rw [e2]
  · rw [List.ofFn_injective e2]
  · next b _ _ _ _ b' _ _ _ =>
    obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨e4, e5⟩ := peel_one (by cases b <;> decide) (by cases b' <;> decide) e3
    obtain ⟨rfl, e6⟩ := peel_party ok (List.append_cancel_left e5)
    obtain ⟨rfl, e7⟩ := peel_party ok e6
    rw [enc_inj e7, show b = b' by cases b <;> cases b' <;> simp_all]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_party ok e3
    rw [enc_inj e4]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_party ok e3
    rw [enc_inj e4]
  · obtain ⟨rfl, e3⟩ := peel e2
    rw [List.ofFn_injective (encs_injective e3)]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_party ok e3
    rw [enc_inj e4]

/-- The point that the crate asks for under a label and an input, if there is one. -/
def point (Y : Setting) (y : Bytes × Bytes) : Option (Views.Point Y.St) :=
  if h : ∃ z, Encodable z ∧ asked Y z = y then some h.choose else none
theorem point_asked (ok : Y.s.Ok) {z : Views.Point Y.St} (h : Encodable z) : point Y (asked Y z) = some z := by
  have e : ∃ z', Encodable z' ∧ asked Y z' = asked Y z := ⟨z, h, rfl⟩
  rw [point, dif_pos e, asked_inj ok e.choose_spec.1 h e.choose_spec.2]
theorem point_none {l : String} (hl : l ∈ ["freshet/spice", "freshet/members"]) (x : Bytes) : point Y (label l, x) = none := by
  refine dif_neg fun ⟨z, _, e⟩ => ?_
  have e1 := congrArg Prod.fst e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rcases hl with rfl | rfl <;> simp only [asked] at e1 <;>
    exact absurd e1 (by decide)
variable (g : Y.Table)
def answered : Views.Point Y.St → ℕ → Fin 256
  | .g (.table x e) => flow (.ofFn (g (.g (.table x e))))
  | .g (.digest x) => flow (.ofFn (g (.g (.digest x))))
  | .g (.tag d b i j y) => flow (.ofFn (g (.g (.tag d b i j y))))
  | .g (.check d i y) => flow (.ofFn (g (.g (.check d i y))))
  | .g (.key d i y) => flow (.ofFn (g (.g (.key d i y))))
  | .g (.salt d φ) => flow (.ofFn (g (.g (.salt d φ))))
  | _ => 0
def wordOf (y : F) (j : ℕ) : ℕ := (Lock.onto y).choose.val[j]!.val
def valued : Views.Point Y.St → ℕ → Fq
  | .g (.mult d), k => wordOf (g (.g (.mult d)) (.ofNat 2 (k / 9))) (k % 9)
  | .g (.pad d i y), k => (List.ofFn (g (.g (.pad d i y))))[k]!
  | _, _ => 0
variable (A : Answers)
/-- The oracles whose labelled streams answer from the table, and whose calls of H and ML-DSA are those of A. -/
def oraclesWith : Oracles where
  g l x := (point Y (l, x)).elim 0 (answered g)
  gq _ _ := 0
  h := A.h
  mat := A.mat
  keygen := A.keygen
  sign := A.sign
  verify := A.verify
  domain := 0
  values l x _ := (point Y (l, x)).elim 0 (valued g)
  kemKey := quiet.kemKey
  kemValid := quiet.kemValid
  encaps := quiet.encaps
  decaps := quiet.decaps
  score _ _ := 0
theorem oracles_g (ok : Y.s.Ok) {z : Views.Point Y.St} (h : Encodable z) :
    (oraclesWith g A).g (asked Y z).1 (asked Y z).2 = answered g z ∧
      ∀ n, (oraclesWith g A).values (asked Y z).1 (asked Y z).2 n = valued g z :=
  ⟨congrArg (·.elim 0 (answered g)) (point_asked ok h), fun _ => congrArg (·.elim 0 (valued g)) (point_asked ok h)⟩
theorem oracles_spice (seed lock dig) : spice (oraclesWith g A) seed lock dig = zeros 16 := by
  rw [spice, bytesG, oraclesWith]
  dsimp only
  rw [point_none (by simp)]; rfl
theorem oracles_tables (ok : Y.s.Ok) (hh : ∀ x, Hashed x → A.h x = g (.h x)) (z : Views.Point Y.St) (h : Encodable z) :
    ans Y (oraclesWith g A) z = g z := by
  obtain ⟨e, v⟩ := oracles_g g A ok h
  have cutOf (n : ℕ) {s : ℕ → Fin 256} {f : Fin n → Fin 256} (e : s = flow (.ofFn f)) : fix n (first s n) = f :=
    e ▸ (fix_first ..).trans (fix_ofFn _)
  rcases z with x | ⟨x, en⟩ | x | d | ⟨d, b, i, j, y⟩ | ⟨d, i, y⟩ | ⟨d, i, y⟩ | ⟨d, φ⟩ | ⟨d, i, y⟩
  · exact hh x h
  · exact cutOf 64 e
  · exact cutOf 64 e
  · funext k
    have c := (Lock.onto (g (.g (.mult d)) k)).choose_spec
    rw [← c.2]
    show ofVals (valsG _ _ _ _ _) _ = _
    rw [ofVals, Refine.QuorumLock.elem]
    simp only [asked] at v
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have hk := k.isLt
    have := c.1 j hj
    rw [valsG, Refine.RangeKeys.range_map_get _ (by omega), v 0, valued,
      show Fin.ofNat 2 ((9 * k.val + j) / 9) = k from Fin.ext (by simp only [Fin.val_ofNat]; omega),
      show (9 * k.val + j) % 9 = j by omega, wordOf, ZMod.val_natCast, Nat.mod_eq_of_lt this]
  · rw [ans, oracles_spice]; exact cutOf 10 e
  · exact cutOf 32 e
  · exact cutOf 24 e
  · exact cutOf 48 e
  · funext k
    have hk : k.val < Y.s.width := k.isLt.trans_eq (Nat.mul_comm _ _)
    simp only [asked] at v
    show (valsG _ _ _ _ _)[k.val]! = _
    rw [valsG, Refine.RangeKeys.range_map_get _ hk, v 0, valued,
      getElem!_pos _ _ (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn]

/-- The lengths of keys and signatures. -/
structure Sized (A : Answers) : Prop where
  (keys : ∀ set s, ∀ k ∈ A.keygen set s, k.1.length ≤ 2592 ∧ k.2.length ≤ 4896)
  (once : ∀ s, ∀ k ∈ A.keygen 87 s, k.1.length = 2592 ∧ k.2.length ≠ 64) (made : ∀ set k m r, ∀ σ ∈ A.sign set k m r, σ.length ≤ 4627)
  (full : ∀ k m r, k.length ≠ 64 → ∀ σ ∈ A.sign 87 k m r, σ.length = 4627)
  (taken : ∀ set k m σ, A.verify set k m σ = true → σ.length ≤ 4627)
/-- Calls from any answers that meet the tables where the protocol hashes, and that verify as the identity keys do. -/
def callsWith (ok : Y.s.Ok) (A : Y.Table → Rho × Mat → Answers) (hs : ∀ g a, Sized (A g a))
    (hh : ∀ g a x, Hashed x → (A g a).h x = g (.h x))
    (hv : ∀ g a pk m σ, Common.fixed g (onH (Y.K.check a pk m σ)) = PMF.pure ((A g a).verify 65 pk m σ = true))
    (hw : ∀ g a pk m σ, (A g a).verify 65 pk m σ = true → (A g a).verify 0 pk m σ = true)
    (ht : ∀ g a t M σ, (A g a).verify 0 (PK.of a t).encode (Nilas.formatted [] M) σ = true →
      Common.fixed g (accepts Views.hashH 55 (PK.of a t) (Nilas.formatted [] M) (sigOf σ)) = PMF.pure True) : Calls Y where
  O g a := oraclesWith g (A g a)
  X := calls
  base := ⟨quiet, fun _ _ => 0⟩
  runs g a := calls_run _ ⟨quiet_lengths.kemKey, quiet_lengths.encaps, quiet_lengths.decaps, (hs g a).keys, (hs g a).once,
    (hs g a).made, (hs g a).full, (hs g a).taken⟩ fun _ _ => by norm_num [oraclesWith]
  tables g a := oracles_tables g _ ok (hh g a)
  apart g a l hl := funext fun x => congrArg (·.elim 0 (answered g)) (point_none hl x)
  verify := hv
  wider := hw
  stock := ht

end Refine.Freshet.Code
