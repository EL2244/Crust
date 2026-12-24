import MoulinHelped.Model.Bytes.Game
open Common Moulin MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def EncodeInj : Prop := ∀ l l' : List Bytes, (encode l).length < 2 ^ 2037 → encode l = encode l' → l = l'
def DecodeEncode : Prop := ∀ l : List Bytes, (encode l).length < 2 ^ 2037 → decodeParts (encode l) = some l
def DecodeSound : Prop := ∀ d l, decodeParts d = some l → encode l = d

def Form.span (f : Form) : ℕ × ℕ := (f.map MoulinHelped.span).sum
def PackLength : Prop := ∀ f v, (pack f v).length = Form.size f
def UnpackPack : Prop := ∀ f v, unpack f (pack f v) = cut (Form.span f) v
def PackInj : Prop := ∀ f v v', cut (Form.span f) v = v → cut (Form.span f) v' = v' → pack f v = pack f v' → v = v'
def CutSound : Prop := ∀ l d p, cutBy l d = some p → p.flatten = d ∧
  List.Forall₂ (fun x y => y.length = Form.size x.1 + x.2 ∧ y = pack x.1 (unpack x.1 y) ++ y.drop (Form.size x.1)) l p
def CutComplete : Prop := ∀ (l : List (Form × ℕ)) (p : List Bytes),
  List.Forall₂ (fun x y => ∃ v e, y = pack x.1 v ++ e ∧ e.length = x.2) l p → cutBy l p.flatten = some p

def labels : List String := ["rid", "view", "keys", "task", "key", "image", "cohort", "sign", "seed", "dither", "audit",
  "draw", "point", "deal", "show pad", "round pad", "field pad", "tie", "source", "echo", "pair", "run", "pad", "mask"]
def LabelsApart : Prop := (labels.map label).Nodup
def InputsApart : Prop := ∀ (x x' : StreamId) (y y' : String × List Bytes), x.input = some y → x'.input = some y' →
  label y.1 = label y'.1 → encode y.2 = encode y'.2 → x = x'
def TieApart : Prop := ∀ x x' : Dig × Omega × Fin 21,
  encode [List.ofFn x.1, pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2] = encode [List.ofFn x'.1, pack [(false, 12)] (ofP (nth x'.2.1)), le 2 x'.2.2] → x = x'

def Stream.Spent (m : ℕ) (s : Stream) : Prop := (s.kept m 0).length < 2 ^ 21
def SpentRare : Prop := ∀ m ∈ [Moulin.P, q], (unif Stream).toOuterMeasure {s | s.Spent m} ≤ .ofReal (1 / 2 ^ 3000)
def DrawsLaw : Prop := ∀ m ∈ [Moulin.P, q], ∀ v : Fin (2 ^ 21) → Fin m,
  (unif Stream).toOuterMeasure {s | ¬ s.Spent m ∧ ∀ k : Fin (2 ^ 21), s.draw m k = (v k : ℕ)} = (unif Stream).toOuterMeasure {s | ¬ s.Spent m} / m ^ 2 ^ 21
def DitherLaw : Prop := ∀ r : Row, r.d1.1 ≤ 20 ∧ r.d2.1 ≤ 20 → (unif (Fin 8 → Stream)).map (fun s => ditherOf r (nth s)) = dither r
def WideLaw : Prop := (unif (Fin 4 → Stream)).map wideOf = (each 1301 fun _ => Sampler.wide (13, 0)).map fun v k => ((nth v k : ℤ) : Twin)
end MoulinHelped
