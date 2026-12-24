import Refine.FrazilRobust.Proof.Draw.Same
/-! # Invariants of the draw -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)
open Refine.Mldsa (read)
open Rust.Scalar Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)

/-- The keys serve a robust row. -/
structure Good (σ : Source) (p : Profile) : Prop where
  words : Words64
  fit : Seeded σ.keys
  row : Robust p
  serves : Serves σ.keys.terms p
theorem Good.sizes {σ : Source} {p : Profile} (h : Good σ p) : 2 ≤ lanes p ∧ lanes p ≤ 11 ∧ σ.keys.sets.val.length ≤ 2 ^ 22 ∧ Degree σ.deg ∧ σ.deg ≤ 8 ∧
    ∀ a < σ.keys.sets.val.length, σ.set a < 2 ^ σ.keys.terms.n.val := by
  have d : σ.deg = deg p := h.serves.deg
  refine ⟨h.row.tabled.lanes_le.1, h.row.tabled.lanes_le.2, h.fit.seeds.2, d ▸ (degree_le h.row).1, d ▸ (degree_le h.row).2.1, fun a ha => ?_⟩
  exact (h.fit.sets _ (by rw [Source.set, getElem!_pos _ _ (by simpa using ha)]; exact List.getElem_mem _)).1

variable (σ : Source) (p : Profile)
structure Ready (t : draw.Task) : Prop where
  lanes : t.lanes.val = lanes p
  pieces : Opens t.pieces σ.keys σ.title
  m : IsModulus t.m P
  q : t.q.val.length = Frazil.lanes p + 1 ∧ ∀ s (h : s < t.q.val.length), WeighsQ σ.keys s t.q.val[s]
  large : WeighsP σ.keys t.p
  x : t.x.val.length = 640
/-- The weights of set number a in a slot, with count of them modulo q. -/
structure IsWeights (slot a count : ℕ) (w : draw.Weights) : Prop where
  ring : (∀ c, σ.deg ≤ c → nth w.ring.val c = 0) ∧
    ∀ n ≤ 32, along (genG σ.deg n) σ.deg (nth w.ring.val) = weightOf σ σ.set (pointG σ.deg n) (slotG σ.keys.terms n slot) a
  q : ∀ s < count, IsQ w.q.val[s]! (weightOf σ σ.set pointQ (-(s : Fq)) a)
  large : w.p.val < P ∧ (w.p.val : ZMod P) = weightOf σ σ.set (Draw.pointM P) 0 a
  halves : let whole := w.p.val * (P / 2 ^ 17) % P
    nats w.halves.val = [whole % 2 ^ 25, whole / 2 ^ 25, w.p.val % 2 ^ 25, w.p.val / 2 ^ 25]
/-- The sum at the point -s of the strings number k of attempt y, over the first a sets. -/
abbrev muTo (y s k a : ℕ) : Fq := formTo σ σ.set pointQ (-(s : Fq)) 0 (σ.residue · (4 * attemptAt y + k)) a
/-- μ after a sets, c of them since the last fold. Both vectors lie lane by lane. -/
structure SumMu (y a c : ℕ) (mask lane : List U64) : Prop where
  mask : mask.length = 1280 ∧ ∀ k < 1280, Near (nth mask k) (muTo σ y 0 k a) (q + c * q ^ 2)
  lane : lane.length = 1280 ∧ ∀ s < lanes p, ∀ t < ceilDiv (1280 - s) (lanes p),
    Near (nth lane (laneStart (lanes p) s + t)) (muTo σ y (s + 1) (laneStart (lanes p) s + t) a) (q + c * q ^ 2)
structure SumR (slot y a c : ℕ) (ring : List U32) (low high : List U64) : Prop where
  ring : ring.length = σ.deg * 256 ∧ ∀ i < 256, along (genG σ.deg 17) σ.deg (fun d => nth ring (256 * d + i)) =
    formTo σ σ.set (pointG σ.deg 17) (slotG σ.keys.terms 17 slot) 0 (σ.r y i) a
  halves : low.length = 256 ∧ high.length = 256 ∧ ∀ i < 256, ((nth low i + 2 ^ 25 * nth high i : ℕ) : ZMod P) =
    formTo σ σ.set (Draw.pointM P) 0 0 (fun b => near P (σ.r y i b : ZMod (2 ^ 17))) a ∧ nth low i ≤ 2 ^ 49 + c * 2 ^ 44 ∧ nth high i ≤ c * 2 ^ 44
/-- The sums of attempt y after a sets, c of them since the last fold. -/
structure Summed (slot y a c : ℕ) (s : draw.Sums) : Prop where
  mu : SumMu σ p y a c s.mask.val s.lanes.val
  r : SumR σ slot y a c s.ring.val s.low.val s.high.val
/-- The sums of the kits B hold the sets under a i at place i. -/
structure Kitted (slot : ℕ) (B : List ℕ) (a : ℕ → ℕ) (k : draw.Kits) : Prop where
  masks : k.masks.val.length = B.length ∧ ∀ i < B.length, Near (nth k.masks.val i)
    (formTo σ σ.set (Draw.pointM P) 0 0 (σ.value P · (4 * kitAt B[i]!)) (a i)) (a i * 2 ^ 98)
  scaled : k.scaled.val.length = B.length ∧ ∀ i < B.length, (∀ c, σ.deg ≤ c → nth (k.scaled.val[i]!).val c = 0) ∧
    along (genG σ.deg 32) σ.deg (nth (k.scaled.val[i]!).val) =
      formTo σ σ.set (pointG σ.deg 32) (slotG σ.keys.terms 32 slot) 0 (σ.piece P (2 ^ 22) (4 * kitAt B[i]!) (4 * kitAt B[i]! + 2)) (a i)
/-- The runs of blocks of the attempts A and the kits B. -/
def slotRuns (A B : List ℕ) : List (ℕ × ℕ) := A.map (attemptAt ·, 384) ++ B.map (kitAt ·, 1)
/-- A slot with the attempts A at the places T and the kits B at the places U, after a sets. -/
structure InSlot (slot : ℕ) (T A U B : List ℕ) (a : ℕ) (x : draw.Slot) : Prop where
  weights : WeighsG σ.keys slot x.«over»
  places : nats x.these.val = T ∧ nats x.those.val = U ∧ T.length = A.length ∧ U.length = B.length
  sums : x.sums.val.length = A.length ∧ ∀ i (h : i < x.sums.val.length), Summed σ p slot A[i]! a (a % 2 ^ 14) x.sums.val[i]
  kits : Kitted σ slot B (fun _ => a) x.kits
  runs : runsOf x.runs.val = slotRuns A B
  words : x.words.val.length = 2 * (384 * A.length + B.length)
/-- Up to 1,024 numbers under 2^20. -/
def Few (A B : List ℕ) : Prop := A.length + B.length ≤ 1024 ∧ (∀ i < A.length, A[i]! < 2 ^ 20) ∧ ∀ i < B.length, B[i]! < 2 ^ 20
/-- The places in a list of the numbers that lie in a slot. -/
def placesIn (l : List ℕ) (κ s : ℕ) : List ℕ := (List.range l.length).filter (l[·]! % κ = s)

end Refine.FrazilRobust.Proof.Values
