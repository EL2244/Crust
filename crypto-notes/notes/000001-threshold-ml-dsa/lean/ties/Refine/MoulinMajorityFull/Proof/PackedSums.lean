import Refine.MoulinMajorityFull.Proof.PackedSumsCoordinator4
import Refine.MoulinMajorityFull.Proof.PackedSumsTellF
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset

variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

@[step] theorem layout_new_spec (hw64 : System.Platform.numBits = 64) (dealers seats : Slice U8) (degree width count : Usize)
    (hf : Fits (dealers.val.map (·.val)) (seats.val.map (·.val)) width.val count.val) (hw : 0 < width.val)
    (hdg : degree.val ≤ 255) (hne : seats.val ≠ []) :
    packed.sums.Layout.new dealers seats degree width count ⦃ l =>
      SumsIs l (dealers.val.map (·.val)) (seats.val.map (·.val)) degree.val width.val count.val ⦄ :=
  layout_new_proof hw64 dealers seats degree width count hf hw hdg hne

@[step] theorem layout_entries_spec (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (dealer : U8) :
    lay.entries dealer ⦃ r => r.val = if dealer.val ∈ ds then
      (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * ds.idxOf dealer.val + ss.length) 0 -
        (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * ds.idxOf dealer.val) 0 else 0 ⦄ :=
  layout_entries_proof h hf dealer

variable {F : Type} {I : field.Scalar F} {m : ℕ}

@[step] theorem layout_output_weights_spec [Fact m.Prime] (L : Laws I m) (h : SumsIs lay ds ss dg wd ct)
    (_hf : Fits ds ss wd ct) (_hm : Distinct m ds) (_hdg : dg ≤ 255) :
    lay.output_weights I ⦃ w => w.val.length = wd ∧ ∀ r (hr : r < w.val.length), (∀ x ∈ (w.val[r]).val, L.good x) ∧
      (w.val[r]).val.map L.val = ds.map (fun x => (x : ZMod m) ^ r) ⦄ :=
  layout_output_weights_proof L h

@[step] theorem layout_tell_spec [Fact m.Prime] (hw64 : System.Platform.numBits = 64) (L : Laws I m)
    (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (hm : Distinct m ds) (hdg : dg ≤ 255)
    (dealer : U8) (streams «at» : Slice F) (hs : ∀ x ∈ streams.val, L.good x) (ha : ∀ x ∈ «at».val, L.good x)
    (hsl : dealingsN wd ct * (othersN ss dealer.val).length ≤ streams.val.length)
    (hal : «at».val.length ≤ 256) (hr0 : 0 < ss.length) :
    lay.tell I dealer streams «at» ⦃ res =>
      let D := dealingsN wd ct; let d := dealer.val
      let z : ℕ → ℕ → ZMod m := fun o g => (streams.val.map L.val).getD (D * o + g) 0
      if d ∈ ds then
        (∀ x ∈ res.own.val, L.good x) ∧ (∀ x ∈ res.entries.val, L.good x) ∧ (∀ x ∈ res.at.val, L.good x) ∧
        res.own.val.map L.val = (List.range D).map (fun g => polyZ ss dg d z g (if d ∈ ss then (d : ZMod m) else 0)) ∧
        res.entries.val.map L.val = entriesZ ss dg d D z ∧
        res.at.val.map L.val = (List.range D).flatMap (fun g => («at».val.map L.val).map (polyZ ss dg d z g))
      else res.own.val = [] ∧ res.entries.val = [] ∧ res.at.val = [] ⦄ :=
  layout_tell_proof hw64 L h hf hm hdg dealer streams «at» hs ha hsl hal hr0

@[step] theorem layout_sums_spec [Fact m.Prime] (L : Laws I m) (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct)
    (_hm : Distinct m ds) (hdg : dg ≤ 255) (hw : 0 < wd) (seat : U8) (told_all : Slice F) (hg : ∀ x ∈ told_all.val, L.good x)
    (hl : ∀ i < ds.length, ∀ g < dealingsN wd ct, seat.val ∈ toldN ss dg (ds.getD i 0) g →
      (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * i + ss.idxOf seat.val) 0 +
        ((List.range g).filter (fun g' => decide (seat.val ∈ toldN ss dg (ds.getD i 0) g'))).length < told_all.val.length)
    (hout : ((openD ss dg (dealingsN wd ct) seat.val).map (servedN wd ct)).sum < 2 ^ 32) :
    lay.sums I seat told_all ⦃ v =>
      let D := dealingsN wd ct; let j := seat.val
      let E : ℕ → ℕ → ZMod m := fun i g => (told_all.val.map L.val).getD ((startsN ds ss dg D).getD ((ss.length + 1) * i + ss.idxOf j) 0 +
        ((List.range g).filter (fun g' => decide (j ∈ toldN ss dg (ds.getD i 0) g'))).length) 0
      (∀ x ∈ v.val, L.good x) ∧
      v.val.map L.val = (openD ss dg D j).flatMap (fun g => (List.range (servedN wd ct g)).map (fun r =>
        ∑ i ∈ range ds.length, ((ds.getD i 0 : ZMod m) ^ r) * (if j ∈ toldN ss dg (ds.getD i 0) g then E i g else 0))) ⦄ :=
  layout_sums_proof L h hf hdg hw seat told_all hg hl hout

@[step] theorem layout_points_spec [X : Rust.Ext] [Fact m.Prime] (hw64 : System.Platform.numBits = 64) (L : Laws I m)
    (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (_hm : Distinct m ds) (hdg : dg ≤ 255)
    (seat : U8) (own streams sums : Slice F) (ho : ∀ x ∈ own.val, L.good x) (hs : ∀ x ∈ streams.val, L.good x)
    (hu : ∀ x ∈ sums.val, L.good x) (hol : dealingsN wd ct ≤ own.val.length)
    (hsl : dealingsN wd ct * (ds.length - 1) ≤ streams.val.length)
    (hul : ((openD ss dg (dealingsN wd ct) seat.val).map (servedN wd ct)).sum ≤ sums.val.length) (hw : 0 < wd) (hc0 : 0 < ct) :
    lay.points I seat own streams sums ⦃ v =>
      let D := dealingsN wd ct; let j := seat.val
      let held : ℕ → ℕ → ZMod m := fun i g => if ds.getD i 0 = j then (own.val.map L.val).getD g 0 else
        (streams.val.map L.val).getD (D * (if i < ds.idxOf j then i else i - 1) + g) 0
      let before : ℕ → ℕ := fun g => (((openD ss dg D j).filter (· < g)).map (servedN wd ct)).sum
      (∀ x ∈ v.val, L.good x) ∧ v.val.length = ct ∧
      ∀ n < ct, (v.val.map L.val).getD n 0 = if j ∈ ss then
        (∑ i ∈ range ds.length, ((ds.getD i 0 : ZMod m) ^ (n % wd)) * held i (n / wd)) +
          (if n / wd ∈ openD ss dg D j then (sums.val.map L.val).getD (before (n / wd) + n % wd) 0 else 0)
        else 0 ⦄ :=
  layout_points_proof hw64 L h hf hdg seat own streams sums ho hs hu hol hsl hul hw hc0

@[step] theorem cover_sums_part_spec [X : Rust.Ext] [Fact m.Prime] (hw64 : System.Platform.numBits = 64) (L : Laws I m)
    (dealers : Slice U8) (width count slots : Usize) (told_all : Slice F) (part parts : Usize)
    (hf : Fits (dealers.val.map (·.val)) (dealers.val.map (·.val)) width.val count.val) (hne : dealers.val ≠ [])
    (hw : 0 < width.val) (hc0 : 0 < count.val) (hk : 2 ≤ slots.val) (hks : slots.val ≤ 64) (hp : part.val < parts.val)
    (hg : ∀ x ∈ told_all.val, L.good x)
    (hl : dealers.val.length * ((slots.val - 1) * dealingsN width.val count.val) ≤ told_all.val.length) :
    packed.sums.cover_sums_part I dealers width count slots told_all part parts ⦃ v =>
      let D := dealingsN width.val count.val; let ds := dealers.val.map (·.val); let k := slots.val
      (∀ x ∈ v.val, L.good x) ∧ v.val.length = k * count.val ∧
      ∀ n < k * count.val, (v.val.map L.val).getD n 0 = if n % k = 0 then 0 else
        ∑ i ∈ (range ds.length).filter (· % parts.val = part.val), ((ds.getD i 0 : ZMod m) ^ (n / k % width.val)) *
          (told_all.val.map L.val).getD ((k - 1) * D * i + (k - 1) * (n / k / width.val) + n % k - 1) 0 ⦄ :=
  cover_sums_part_proof hw64 L dealers width count slots told_all part parts hf hne hw hc0 hk hks hp hg hl
end Refine.MoulinMajorityFull.Packed
