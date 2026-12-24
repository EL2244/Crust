import Gyre.Async.Quantum.Proof.Attackers.LazyStreams
open Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} {c : C L} {s : Sd L} {u w μ₀ μ n m : ℕ}

def drawn (c d : C L) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List (V L))) : List (List (V L)) :=
  (nextOut s i N :: s.members).map fun l => (Val.mask 60 :: c.layout s prev).map fun v => (tab c d).strPt s i prev keys v l
section
variable {d d' : C L} {i prev N keys} (sh : Share (V L)) (hN : ∀ j ∈ N, j ∈ s.members)
  (e : drawn c d s i prev N keys = drawn c d' s i prev N keys) {v : Val} (hv : v ∈ Val.mask 60 :: c.layout s prev)
include e hv
theorem drawn_str {l} (hl : l ∈ nextOut s i N :: s.members) :
    (tab c d).strPt s i prev keys v l = (tab c d').strPt s i prev keys v l :=
  List.map_inj_left.1 (List.map_inj_left.1 e l hl) v hv
include hN
theorem drawn_free (x) : (tab c d).freePt s i prev N keys v x = (tab c d').freePt s i prev N keys v x := by
  refine congrFun (interp_congr c.I fun l hl => drawn_str e hv ?_) x
  unfold strPositions at hl
  split at hl
  · rcases List.mem_append.1 hl with a | a
    · exact .tail _ (hN l a)
    · rw [List.mem_singleton.1 a]; exact .head _
  · exact .tail _ (hN l hl)
theorem drawn_tot : (tab c d).dealTot s i prev N keys sh v = (tab c d').dealTot s i prev N keys sh v := by
  cases v with
  | share k => rfl
  | opn k => rfl
  | a r => exact drawn_free hN e hv 0
  | mask k => exact drawn_free hN e hv 0
theorem drawn_pt (x) : (tab c d).dealPt s i prev N keys sh v x = (tab c d').dealPt s i prev N keys sh v x := by
  unfold Ctx.dealPt
  split
  · exact drawn_free hN e hv x
  · refine congrFun (interp_congr c.I fun l hl => ?_) x
    split
    · exact drawn_tot sh hN e hv
    · rename_i h0
      exact drawn_str e hv (.tail _ (hN l ((List.mem_cons.1 hl).resolve_left h0)))
omit hv in
theorem drawn_item {l} (hl : l ∈ s.members) : (tab c d).mkItem s i prev N keys sh l = (tab c d').mkItem s i prev N keys sh l :=
  List.map_congr_left fun v hv => by
    have hv : v ∈ Val.mask 60 :: c.layout s prev := .tail _ (List.mem_filter.1 hv).1
    rw [drawn_pt sh hN e hv, drawn_str e hv (.tail _ hl)]
end

def header (c d : C L) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List (V L)))
    (item : ℕ → List (V L)) (tot : Val → V L) (pt : ℕ → Val → V L) : Header ℕ (V L) :=
  let ro := s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then c.mkRoot s i prev N l (keyOf keys l) (item l) else []
  let W := d.colW s i prev N ro
  let roots := ro ++ [s.members.map fun l =>
    if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else
      totLeaf s (prev.length + 1) i l (c.total W s prev (c.itemAt s i prev N l (item l)))]
  let ms := d.masked s i prev N roots tot
  ⟨prev, N, roots, ms, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun x =>
    (d.forms s i prev N roots ms k).ev (pt x)) ++
      [(List.range (s.f + 1)).map fun x => weighted (d.coefW s i prev N roots) (c.total W s prev (pt x))]⟩

namespace Rds
variable {ok : Sd L → Prop} {o : ((i : ι) → X i) → C L} (h : Rds ok c μ₀ μ o)
include h
theorem drawn (hz : Sized c u w s) (i prev N keys) : Rd (129 * u) fun t => Lazy.drawn c (o t) s i prev N keys :=
  Rd.map (fun l _ => by
    simpa using Rd.map (k := u) (n := 1) (f := fun t v => (tab c (o t)).strPt s i prev keys v l)
      (fun v _ => h.strm _ _ _ _ _ _) (sup_le hz prev)) (Nat.succ_le_succ (members_le hz))
theorem header (hs : ok s) (i prev N keys item tot pt) (hN : N.length ≤ 128) (le : μ₀ ≤ μ) :
    Rd (3 * μ₀ + 3 * μ) fun t => Lazy.header c (o t) s i prev N keys item tot pt := by
  have top : (if c.honest s i then μ else μ₀) ≤ μ := by split <;> omega
  let ro := s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then c.mkRoot s i prev N l (keyOf keys l) (item l) else []
  let roots (W : ℕ → V L →ₗ[Fq] V L) := ro ++ [s.members.map fun l =>
    if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else
      totLeaf s (prev.length + 1) i l (c.total W s prev (c.itemAt s i prev N l (item l)))]
  let hd (t) (W : ℕ → V L →ₗ[Fq] V L) (ms : List (V L)) : Header ℕ (V L) :=
    ⟨prev, N, roots W, ms, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun x =>
      ((o t).forms s i prev N (roots W) ms k).ev (pt x)) ++
        [(List.range (s.f + 1)).map fun x => weighted ((o t).coefW s i prev N (roots W)) (c.total W s prev (pt x))]⟩
  have last (W ms) : Rd (3 * μ + μ₀) fun t => hd t W ms :=
    Rd.comp₂ (fun (a : List (Form Fq (V L) Val)) (g : ℕ → V L) => (⟨prev, N, roots W, ms,
        (a.map fun φ => (List.range (s.f + 1)).map fun x => φ.ev (pt x)) ++
          [(List.range (s.f + 1)).map fun x => weighted g (c.total W s prev (pt x))]⟩ : Header ℕ (V L)))
      (Rd.map (L := List.range 3) (fun k _ => (h.forms s i prev N (roots W) ms k hs hN).mono top) (by simp))
      (h.coefW s i prev N (roots W)) |>.factor fun t t' e => by simpa only [hd, List.map_map, Function.comp_def] using e
  have mid (W) := Rd.app (fun t ms => hd t W ms) (h.masked s i prev N (roots W) tot hs) fun _ => last W _
  exact (Rd.app (fun t W => hd t W ((o t).masked s i prev N (roots W) tot)) (h.colW s i prev N ro) fun _ => mid _).mono (by omega)
theorem header_eq {i prev N keys} (sh) (hN : ∀ j ∈ N, j ∈ s.members) {t t₀}
    (e : Lazy.drawn c (o t) s i prev N keys = Lazy.drawn c (o t₀) s i prev N keys) :
    (tab c (o t)).mkHeader s i prev N keys sh = Lazy.header c (o t) s i prev N keys ((tab c (o t₀)).mkItem s i prev N keys sh)
      ((tab c (o t₀)).dealTot s i prev N keys sh) fun x v => (tab c (o t₀)).dealPt s i prev N keys sh v x := by
  have e1 : (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then
      c.mkRoot s i prev N l (keyOf keys l) ((tab c (o t)).mkItem s i prev N keys sh l) else []) =
      s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then
      c.mkRoot s i prev N l (keyOf keys l) ((tab c (o t₀)).mkItem s i prev N keys sh l) else [] :=
    List.map_congr_left fun l _ => by
      split
      · rename_i hl; rw [drawn_item sh hN e hl.1]
      · rfl
  have e2 (W : ℕ → V L →ₗ[Fq] V L) : (s.members.map fun l =>
      if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else totLeaf s (prev.length + 1) i l
        (c.total W s prev (c.itemAt s i prev N l ((tab c (o t)).mkItem s i prev N keys sh l)))) = s.members.map fun l =>
      if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else totLeaf s (prev.length + 1) i l
        (c.total W s prev (c.itemAt s i prev N l ((tab c (o t₀)).mkItem s i prev N keys sh l))) :=
    List.map_congr_left fun l hl => by rw [drawn_item sh hN e hl]
  have e3 (ro) := h.maskedDealt t s i prev N ro _ _ fun v hv => drawn_tot sh hN e hv
  have e4 (ro ms k x) : ((o t).forms s i prev N ro ms k).ev (fun v => (tab c (o t)).dealPt s i prev N keys sh v x) =
      ((o t).forms s i prev N ro ms k).ev fun v => (tab c (o t₀)).dealPt s i prev N keys sh v x := by
    rw [Form.ev, Form.ev, h.formsDealt t s i prev N ro ms k _ _ fun v hv => drawn_pt sh hN e hv x]
  have e5 (W x) : c.total W s prev (fun v => (tab c (o t)).dealPt s i prev N keys sh v x) =
      c.total W s prev fun v => (tab c (o t₀)).dealPt s i prev N keys sh v x :=
    total_congr fun v hv => drawn_pt sh hN e (.tail _ hv) x
  show Lazy.header c (o t) s i prev N keys ((tab c (o t)).mkItem s i prev N keys sh)
    ((tab c (o t)).dealTot s i prev N keys sh) (fun x v => (tab c (o t)).dealPt s i prev N keys sh v x) = _
  simp only [Lazy.header, e1, e2, e3, e4, e5]
theorem dealt (hs : ok s) (hz : Sized c u w s) (le : μ₀ ≤ μ) {i N} (hn : nOk s i N = true) (prev keys sh) :
    Rd (129 * u + (3 * μ₀ + 3 * μ)) fun t => (Lazy.drawn c (o t) s i prev N keys, (tab c (o t)).mkHeader s i prev N keys sh) :=
  Rd.given (fun t₀ t => (Lazy.drawn c (o t₀) s i prev N keys, Lazy.header c (o t) s i prev N keys
      ((tab c (o t₀)).mkItem s i prev N keys sh) ((tab c (o t₀)).dealTot s i prev N keys sh)
      fun x v => (tab c (o t₀)).dealPt s i prev N keys sh v x)) (h.drawn hz i prev N keys)
    (fun _ => (h.header hs i prev N keys _ _ _ (by have := (nOk_spec hn).2; have := hz.f; omega) le).comp _)
    fun _ _ e => Prod.ext e (h.header_eq sh (nOk_spec hn).1 e)
end Rds
end Gyre.Async.Quantum.Lazy
