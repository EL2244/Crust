import Refine.Nilas.Statement.Game
import Refine.Nilas.Witness
import Refine.Nilas.Witness.RunBytes
import Refine.Nilas.Proof.Strings
/-!
# The laws on the crate's outside calls can be met

The game on the translated calls takes outside calls that answer from the model's tables. This file builds such calls for
every table and matrix, from any functions for `H`, ExpandA, KeyGen, Sign and Verify that meet the tables where the protocol reads.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function

/-- The label and the input under which the crate asks for a point. H takes no label. -/
def asked (set : ℕ) {b : ℕ} : Nilas.Point Bytes b → Bytes × Bytes
  | .h x => ([], x)
  | .list L => (label "nilas/list", encodeList set L)
  | .share h i op => (label "nilas/share", List.ofFn h ++ Nilas.le 1 i ++ List.ofFn op)
  | .key h S ds salt τ => (label "nilas/key",
      List.ofFn h ++ Nilas.le 1 S.length ++ byteList S ++ joined ds ++ List.ofFn salt ++ τ.bytes)
  | .turn kid => (label "nilas/turn", List.ofFn kid)
  | .nonce kid i op => (label "nilas/nonce", List.ofFn kid ++ Nilas.le 1 i ++ List.ofFn op)
  | .spin kid mu salt ds => (label "nilas/spin", List.ofFn kid ++ mu ++ List.ofFn salt ++ joined ds)
/-- **The byte forms are one to one** on the points that fit them. -/
def FormsApart : Prop := ∀ (set b : ℕ) (z z' : Nilas.Point Bytes b), Encodable set z → Encodable set z' →
  asked set z = asked set z' → z = z'
/-! ## One to one -/
theorem le_len (k n : ℕ) : (Nilas.le k n).length = k := List.length_ofFn
theorem le_inj {k x y : ℕ} (hx : x < 256 ^ k) (hy : y < 256 ^ k) (e : Nilas.le k x = Nilas.le k y) : x = y := by
  have := congrArg number e
  rwa [le_eq, le_eq, number_le, number_le, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem flatten_inj {α : Type} {k : ℕ} : ∀ {l l' : List (List α)}, l.length = l'.length → (∀ x ∈ l, x.length = k) →
    (∀ x ∈ l', x.length = k) → l.flatten = l'.flatten → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | x :: l, y :: l', h, h1, h2, e => by
    obtain ⟨e1, e2⟩ := List.append_inj e ((h1 x (by simp)).trans (h2 y (by simp)).symm)
    rw [e1, flatten_inj (by simpa using h) (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) e2]
theorem joined_len (ds : List Dig) : (joined ds).length = 64 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [joined, List.map_cons, List.flatten_cons, List.length_append, List.length_ofFn, ← joined, ih, List.length_cons]
    omega
theorem joined_inj {ds ds' : List Dig} (e : joined ds = joined ds') : ds = ds' := by
  have l := congrArg List.length e
  rw [joined_len, joined_len] at l
  have all (ds : List Dig) : ∀ x ∈ ds.map List.ofFn, x.length = 64 := fun x hx => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx; exact List.length_ofFn
  exact (List.map_injective_iff.2 List.ofFn_injective)
    (flatten_inj (by rw [List.length_map, List.length_map]; omega) (all ds) (all ds') e)
theorem byteList_inj {S S' : List ℕ} (h : ∀ j ∈ S, j < 256) (h' : ∀ j ∈ S', j < 256) (e : byteList S = byteList S') :
    S = S' := by
  have back (S : List ℕ) (h : ∀ j ∈ S, j < 256) : (byteList S).map Fin.val = S := by
    rw [byteList, List.map_map]
    exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (h j hj)).trans (List.map_id _)
  rw [← back S h, e, back S' h']
theorem peel {n : ℕ} {f f' : Fin n → Fin 256} {y y' : Bytes} (e : List.ofFn f ++ y = List.ofFn f' ++ y') : f = f' ∧ y = y' :=
  have := List.append_inj e (List.length_ofFn.trans List.length_ofFn.symm)
  ⟨List.ofFn_injective this.1, this.2⟩
theorem peel_le {k x x' : ℕ} {y y' : Bytes} (hx : x < 256 ^ k) (hx' : x' < 256 ^ k)
    (e : Nilas.le k x ++ y = Nilas.le k x' ++ y') : x = x' ∧ y = y' :=
  have := List.append_inj e ((le_len ..).trans (le_len ..).symm)
  ⟨le_inj hx hx' this.1, this.2⟩

theorem formsApart : FormsApart := by
  intro set b z z' h h' e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  clear e
  cases z <;> cases z' <;> simp only [asked] at e1 e2 <;> try exact absurd e1 (by decide)
  · rw [e2]
  · next L L' =>
    obtain ⟨t, n, last, keys⟩ := L
    obtain ⟨t', n', last', keys'⟩ := L'
    obtain ⟨⟨-, a2, a3, a4, a5⟩, k⟩ := h
    obtain ⟨⟨-, b2, b3, b4, b5⟩, k'⟩ := h'
    simp only [encodeList, List.append_assoc] at e2 a2 a3 a4 a5 b2 b3 b4 b5 k k'
    obtain ⟨rfl, e3⟩ := peel_le (by omega) (by omega) (List.append_cancel_left e2)
    obtain ⟨rfl, e4⟩ := peel_le (by omega) (by omega) e3
    obtain ⟨rfl, e5⟩ := peel_le (by omega) (by omega) e4
    rw [flatten_inj (a5.trans b5.symm) k k' e5]
  · simp only [List.append_assoc] at e2
    obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_le (k := 1) h h' e3
    rw [List.ofFn_injective e4]
  · next d S ds salt τ d' S' ds' salt' τ' =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
    obtain ⟨nb, na, free⟩ := τ
    obtain ⟨nb', na', free'⟩ := τ'
    simp only [Nilas.Terms.bytes, List.append_assoc] at e2 a4 a5 a6 b4 b5 b6
    obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨l, e4⟩ := peel_le (k := 1) a1 b1 e3
    obtain ⟨e5, e6⟩ := List.append_inj e4 (by rw [byteList, byteList, List.length_map, List.length_map, l])
    obtain ⟨e7, e8⟩ := List.append_inj e6 (by rw [joined_len, joined_len, a2, b2, l])
    obtain ⟨rfl, e9⟩ := peel e8
    obtain ⟨rfl, e10⟩ := peel_le (by omega) (by omega) e9
    obtain ⟨rfl, e11⟩ := peel_le (by omega) (by omega) e10
    obtain ⟨-, rfl⟩ := peel_le (k := 1) (by omega) (by omega) e11
    rw [byteList_inj a3 b3 e5, joined_inj e7]
  · rw [List.ofFn_injective e2]
  · simp only [List.append_assoc] at e2
    obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_le (k := 1) h h' e3
    rw [List.ofFn_injective e4]
  · simp only [List.append_assoc] at e2
    obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := List.append_inj e3 (h.trans (Eq.symm h'))
    obtain ⟨rfl, e5⟩ := peel e4
    rw [joined_inj e5]

/-! ## Streams that give each answer -/
/-- The bytes `y`, and then zeros. -/
def flow (y : Bytes) : ℕ → Fin 256 := fun i => y.getD i 0
theorem first_flow (y : Bytes) {n : ℕ} (h : y.length = n) : first (flow y) n = y := ofFn_fix n y h
theorem fix_first (y : Bytes) (n : ℕ) : fix n (first (flow y) n) = fix n y := fix_ofFn _
/-- Each rotation in two bytes. -/
def twice (v : Fin 128 → ZMod 512) : ℕ → Fin 256 := fun i =>
  .ofNat 256 (if i % 2 = 0 then (v (.ofNat 128 (i / 2))).val else (v (.ofNat 128 (i / 2))).val / 256)
theorem words_twice (v : Fin 128 → ZMod 512) : words (twice v) = v := funext fun j => by
  have h1 : Fin.ofNat 128 (2 * j.val / 2) = j := Fin.ext (by have := j.isLt; simp only [Fin.val_ofNat]; omega)
  have h2 : Fin.ofNat 128 ((2 * j.val + 1) / 2) = j := Fin.ext (by have := j.isLt; simp only [Fin.val_ofNat]; omega)
  have hv : (v j).val < 512 := ZMod.val_lt _
  rw [words, twice, twice, h1, h2, if_pos (by omega), if_neg (by omega), Fin.val_ofNat, Fin.val_ofNat,
    show (v j).val % 256 + 256 * ((v j).val / 256 % 256) = (v j).val by omega, ZMod.natCast_zmod_val]
theorem fix_append {n : ℕ} (f : Fin n → Fin 256) (y : Bytes) : fix n (List.ofFn f ++ y) = f := funext fun i => by
  rw [fix, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt)]
  exact congrFun (fix_ofFn f) i
theorem padOf_flow {b : ℕ} (d : Dig) (v : Pad b) : padOf b (flow (List.ofFn d ++ padBytes v)) = v := funext fun i => by
  rw [padOf, first_flow _ (by rw [List.length_append, List.length_ofFn, Witness.pad_length]),
    List.drop_left' List.length_ofFn, ← List.append_nil (padBytes v), Witness.pad_field v [] i i.isLt, ZMod.natCast_zmod_val]

variable (Y : Setting) (g : Y.Table) (a : Rho × Mat)
/-- The point that the crate asks for under a label and an input, if there is one. -/
def point (y : Bytes × Bytes) : Option (Nilas.Point Bytes Y.row.b) :=
  if h : ∃ z, Encodable Y.set z ∧ asked Y.set z = y then some h.choose else none
theorem point_asked {z : Nilas.Point Bytes Y.row.b} (h : Encodable Y.set z) : point Y (asked Y.set z) = some z := by
  have e : ∃ z', Encodable Y.set z' ∧ asked Y.set z' = asked Y.set z := ⟨z, h, rfl⟩
  rw [point, dif_pos e, formsApart _ _ _ _ e.choose_spec.1 h e.choose_spec.2]
def answered : Nilas.Point Bytes Y.row.b → ℕ → Fin 256
  | .list L => flow (List.ofFn (g (.list L)))
  | .key h S ds salt τ => flow (List.ofFn (g (.key h S ds salt τ)))
  | .turn kid => twice (g (.turn kid))
  | .nonce kid i op => flow (List.ofFn (g (.nonce kid i op)).1 ++ padBytes (g (.nonce kid i op)).2)
  | .spin kid mu salt ds => twice (g (.spin kid mu salt ds))
  | _ => 0
def share : Nilas.Point Bytes Y.row.b → Dig × Vec 6 Fq
  | .share h i op => g (.share h i op)
  | _ => 0
/-- The answers of the calls of `ext.rs` and of `H` and ExpandA, for the parameter set's number. -/
structure Answers where
  (h : Bytes → Out) (mat : Rho → Mat) (keygen : ℕ → (Fin 32 → Fin 256) → Option (Bytes × Bytes))
  (sign : ℕ → Bytes → Bytes → (Fin 32 → Fin 256) → Option Bytes) (verify : ℕ → Bytes → Bytes → Bytes → Bool)
variable (F : Answers)
/-- The oracles whose labelled streams answer from the table, and whose other calls are `F`'s. -/
def oraclesWith : Oracles where
  g l x := if l = label "nilas/rho" then flow (List.ofFn a.1) else (point Y (l, x)).elim 0 (answered Y g)
  gq l x := (point Y (l, x)).elim 0 (share Y g)
  h := F.h
  mat := F.mat
  keygen := F.keygen
  sign := F.sign
  verify := F.verify
  domain := 0
theorem oracles_g {z : Nilas.Point Bytes Y.row.b} (h : Encodable Y.set z) (hl : (asked Y.set z).1 ≠ label "nilas/rho") :
    (oraclesWith Y g a F).g (asked Y.set z).1 (asked Y.set z).2 = answered Y g z :=
  (if_neg hl).trans (by rw [point_asked Y h]; rfl)
theorem oracles_tables (hh : ∀ x, Hashed x → F.h x = g (.h x)) (z : Nilas.Point Bytes Y.row.b) (h : Encodable Y.set z) :
    ans (oraclesWith Y g a F) Y.set Y.row.b z = g z := by
  cases z with
  | h x => exact hh x h
  | list L =>
    exact (congrArg (fun s => fix 64 (first s 64)) (oracles_g Y g a F h (by simp only [asked]; decide))).trans
      ((fix_first ..).trans (fix_ofFn _))
  | share d i op => exact congrArg (·.elim 0 (share Y g)) (point_asked Y h)
  | key d S ds salt τ =>
    exact (congrArg (fun s => fix 64 (first s 64)) (oracles_g Y g a F h (by simp only [asked]; decide))).trans
      ((fix_first ..).trans (fix_ofFn _))
  | turn kid => exact (congrArg words (oracles_g Y g a F h (by simp only [asked]; decide))).trans (words_twice _)
  | nonce kid i op =>
    exact (congrArg (fun s => (fix 64 (first s 64), padOf Y.row.b s))
      (oracles_g Y g a F h (by simp only [asked]; decide))).trans
      (Prod.ext ((fix_first ..).trans (fix_append ..)) (padOf_flow ..))
  | spin kid mu salt ds =>
    exact (congrArg words (oracles_g Y g a F h (by simp only [asked]; decide))).trans (words_twice _)
theorem oracles_matrix (hm : F.mat a.1 = a.2) : aOf (oraclesWith Y g a F) = a := by
  have e : fix 32 (first ((oraclesWith Y g a F).g (label "nilas/rho") (List.ofFn (oraclesWith Y g a F).domain)) 32) = a.1 :=
    (congrArg (fun s => fix 32 (first s 32)) (show (oraclesWith Y g a F).g _ _ = flow (List.ofFn a.1) from if_pos rfl)).trans
      ((fix_first ..).trans (fix_ofFn _))
  exact Prod.ext e ((congrArg F.mat e).trans hm)

/-- Outside calls from answers for each table and matrix, which meet the tables at the inputs of `H` that the protocol hashes,
give the game's matrix at its seed, and give keys and signatures that fit a vector. -/
def outsideWith (F : Y.Table → Rho × Mat → Answers) (hh : ∀ g a x, Hashed x → (F g a).h x = g (.h x))
    (hm : ∀ g a, (F g a).mat a.1 = a.2) (hs : ∀ g a, Refine.Nilas.Short (oraclesWith Y g a (F g a))) : Outside Y where
  O g a := oraclesWith Y g a (F g a)
  X := Witness.calls
  runs g a := ⟨Witness.calls_run _ (hs g a), fun _ _ => Witness.calls_run _ (hs g a)⟩
  tables g a := oracles_tables Y g a (F g a) (hh g a)
  matrix g a := oracles_matrix Y g a (F g a) (hm g a)
end Refine.Nilas.Code
