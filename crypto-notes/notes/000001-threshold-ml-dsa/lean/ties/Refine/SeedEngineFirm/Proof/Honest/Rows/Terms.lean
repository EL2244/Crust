import Refine.SeedEngineFirm.Proof.Honest.Rows.Inside
import Refine.SeedEngineFirm.Proof.Honest.Rows.Past
import Refine.SeedEngineFirm.Proof.Plans.OnFirm
/-! # The term of a vector of a run, lane by lane -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
open Refine.SeedEngine.Batch.Check (upto)
open Vectors (IsBundle Pointed)
variable {R : Type} [CommRing R] {P Q : Plan} {X G H : ℕ → Vec} {l : Load} {j r p : ℕ} {s : Step} {m : ℕ} {ring : Ring}

/-- The lanes of a place, and the weight of j on a slot of a vector. -/
def cnt (P : Plan) (p : ℕ) : ℕ := (step P p).count.val
def factorOf (P : Plan) (l : Load) (j s : ℕ) : Weights := if l.Packed then indicatorAt P.terms l.slots j s else weightsAt P.terms l.senders j s
/-- The term of j in a vector, and its point i on the lanes M of the places. -/
def termAll (Q : Plan) (X : ℕ → Vec) (l : Load) (j : ℕ) : Vec := match l.carry with
  | .bare p => masked X (step Q p) .none
  | _ => termOf Q X l j
def sumAt (A : Flat m ring R) (P : Plan) (X : ℕ → Vec) (l : Load) (j : ℕ) (M : ℕ → ℕ → R) (i : ℕ) : R := match l.carry with
  | .bare p => M p i
  | .plain p => spread A l.count (cnt P) (factorOf P l j) (l.places P) M i + partsAt A P X l.count j p i
  | _ => spread A l.count (cnt P) (factorOf P l j) (l.places P) M i
theorem term_all (F : FirmOk P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (A : Flat (deg Q) l.ring R) {M : ℕ → ℕ → R}
    (e : Q.terms = P.terms ∧ node Q = node P) (h : ∀ a ∈ l.places P, ((step Q a.1).slot = (step P a.1).slot ∧ (step Q a.1).senders = (step P a.1).senders ∧
      (step Q a.1).parts = (step P a.1).parts) ∧ A.At (cnt P a.1) (masked X (step Q a.1) .none) (M a.1) ∧
      ∀ u ∈ (step P a.1).parts.val, (X u.val).Has l.ring (cnt P a.1)) : A.At l.count (termAll Q X l j) (sumAt A P X l j M) := by
  unfold termAll sumAt factorOf
  unfold Load.places at h ⊢
  rcases load_run F run h1 h2 hl with ⟨s, most, B, -⟩ | ⟨p, -, -, a1, a2, -, a3, ⟨b, c, -⟩ | ⟨-, c, -⟩⟩
  · simp only [B.carry, show l.Packed from ⟨_, B.carry⟩, if_true, ← e.1] at h ⊢
    exact term_packed B.carry (fun a ha => ⟨(B.places a ha).2.2.2.1, (B.places a ha).2.2.2.2.1⟩) B.lanes fun a ha => (h a ha).2.1
  · simp only [c] at h ⊢
    rw [a3, ((online_of F run).bare p b).2.2.1]
    exact (h _ (List.mem_singleton_self _)).2.1
  · have np : ¬ l.Packed := fun ⟨_, q⟩ => nomatch c.symm.trans q
    simp only [c, np, if_false] at h ⊢
    obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := h _ (List.mem_singleton_self _)
    have := term_plain (j := j) c (by rw [a3, a1, deg, deg, e.1]; rfl) b4 (b3 ▸ b5)
    simpa only [partsAt, b1, b2, b3, e.1, e.2, a2] using this
/-- All points are of the ring and count of their wires. -/
def Typed (P : Plan) (X : ℕ → Vec) : Prop := ∀ w < P.nodes.val.length, (X w).There → (X w).Has (heldAs P w) (node P w).count.val
theorem Typed.has (h : Typed P X) (F : FirmOk P) {w c} (W : IsWire P w ring c) (t : (X w).There) (z : ∀ n, ring = .Z n → n.val = 17 ∧ firmBits P = 17) :
    (X w).Has ring c := by
  have := h w W.1 t
  rw [W.2.2] at this
  by_cases q : ∃ n, ring = .Z n
  · obtain ⟨n, rfl⟩ := q
    obtain ⟨a, b⟩ := z n rfl
    have e : heldBits P w = n.val := by
      simp only [heldBits, held, checkBits, W.2.1, F.kind.2.2.2.1, List.map_nil, List.foldr_nil, a, show P.firm.elim 0 (·.wide.val) = 17 from b]
      split <;> simp
    simp only [heldAs, W.2.1, e, ← Mirror.word_eq (x := n) rfl] at this
    exact this
  · rwa [heldAs_plain (W.2.1 ▸ not_exists.1 q), W.2.1] at this
theorem place_feeds (F : FirmOk P) (run : P.run = true) (T : Typed P X) (hp : p < P.steps.val.length) (f : (step P p).form.isSome)
    (t : ∀ a ∈ wiresOf (step P p), (X a).There) : Feeds (ring := (step P p).ring) X (step P p) ∧
      ∀ a ∈ (step P p).form.bind (·.star), ∃ c, (X a.2.val).Has (step P p).ring (256 * c) ∧ IsWire P a.2.val (step P p).ring (256 * c) ∧
        (X a.1.val).Has (step P p).ring (c * cnt P p) ∧ IsWire P a.1.val (step P p).ring (c * cnt P p) ∧ 256 ∣ cnt P p := by
  obtain ⟨⟨-, -, a1, -⟩, z⟩ := (online_of F run).places p hp
  have ⟨_, _, _, _, _, _, _, _, d, e, pa, _, ma, _, _, fo, _⟩ := F.steps p hp
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 f
  have has {w c} (W : IsWire P w (step P p).ring c) (m : w ∈ wiresOf (step P p)) := T.has F W (t w m) fun n e => (z n e).2
  have st (a) (ha : f.star = some a) : ∃ c, IsWire P a.2.val (step P p).ring (256 * c) ∧ (∃ n, (step P p).ring = .Z n) ∧ 256 ∣ cnt P p ∧
      IsWire P a.1.val (step P p).ring (c * cnt P p) := by
    obtain ⟨c, b1, b2⟩ := (fo f hf).1.1 a ha
    refine ⟨c, b1, b2.resolve_right fun q => ?_⟩
    have := (F.places _ (step_mem hp)).1
    rcases q.1 with q | q <;> simp [q, FirmRing, PlainRing, ShortRing] at this
  refine ⟨⟨⟨rfl, f, hf, (a1 f hf).1, fun a ha => ?_, fun h => ?_⟩, fun a ha => has (ma a ha).1 (by simp [wiresOf, nats, show _ = some a from ha]),
    fun a ha => has (pa.2 a ha).2.2.2.2.1 (List.mem_append_right _ (List.mem_map_of_mem ha)), fun u hu => ⟨(d u hu).1.1, (d u hu).2.1, fun a ha => ?_⟩⟩,
    fun a ha => ?_⟩
  · have m : a.val ∈ formWires f := by simp [formWires, show f.linear = some a from ha]
    exact has ((fo f hf).1.2.2 _ m) (by simp [wiresOf, hf, reads, m])
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
    exact (st a ha).choose_spec.2.1
  · have m : a ∈ wiresOf (step P p) := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))
    refine ⟨_, has ⟨wires_lt F.toFramed hp m, ?_, rfl⟩ m⟩
    simp only [dotWires, show (step P p).dot = some u from hu, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (d u hu).1.2.2.2.2.2.1
    cases q : (step P p).inner <;> simp only [q, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at ha
    · exact ha ▸ ((d u hu).2.2.2 q).2.1
    · rw [(e _ q).2.1]
      rcases ha with rfl | rfl
      exacts [(e _ q).2.2.1.2.2.2.2.2.1, (e _ q).2.2.2.2.1]
  · rw [hf, Option.bind_some] at ha
    obtain ⟨c, b1, -, b2, b3⟩ := st a ha
    exact ⟨c, has b1 (by simp [wiresOf, hf, reads, starWires, show f.star = some a from ha]), b1,
      has b3 (by simp [wiresOf, hf, reads, starWires, show f.star = some a from ha]), b3, b2⟩
/-- The plan with no dots. -/
def flatPlan (P : Plan) : Plan := { P with steps := Build.vec (P.steps.val.map fun s => { s with dot := none, inner := none }) }
theorem step_flat (hp : p < P.steps.val.length) : step (flatPlan P) p = { step P p with dot := none, inner := none } := by
  have := P.steps.property
  simp [step, flatPlan, Mirror.vec_val (l := P.steps.val.map fun s => { s with dot := none, inner := none }) (by simp), hp]
theorem masked_flat (A : Flat m ring R) (h : Feeds (ring := ring) X s) :
    A.At s.count.val (masked X { s with dot := none, inner := none } .none) (flatAt A X s) :=
  (masked_at (s := { s with dot := none, inner := none }) ⟨h.form, h.mask, h.parts, nofun⟩).congr fun _ _ => add_zero _
/-- The linear part of the term, and the whole term. -/
theorem terms_at (F : FirmOk P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (A : Flat (deg P) l.ring R)
    (h : ∀ a ∈ l.places P, Feeds (ring := l.ring) X (step P a.1)) :
    A.At l.count (termAll (flatPlan P) X l j) (sumAt A P X l j fun p => flatAt A X (step P p)) ∧
      A.At l.count (termAll P X l j) (sumAt A P X l j fun p i => flatAt A X (step P p) i + (dotOf A X (step P p)).getD i 0) :=
  ⟨term_all (Q := flatPlan P) F run h1 h2 hl A ⟨rfl, rfl⟩ fun a ha => by
    rw [step_flat (load_places F run h1 h2 hl ha).2.1]; exact ⟨⟨rfl, rfl, rfl⟩, masked_flat A (h a ha), (h a ha).parts⟩,
  term_all F run h1 h2 hl A ⟨rfl, rfl⟩ fun a ha => ⟨⟨rfl, rfl, rfl⟩, masked_at (h a ha), (h a ha).parts⟩⟩
theorem sumAt_dot (A : Flat m ring R) (M N : ℕ → ℕ → R) (h : ∀ p, l.carry = .bare p → ∀ i, N p i = 0) (i) :
    sumAt A P X l j (fun p n => M p n + N p n) i = sumAt A P X l j M i + spread A l.count (cnt P) (factorOf P l j) (l.places P) N i := by
  unfold sumAt
  split
  · simp [spread, inRange, Load.places, h _ ‹_›, *]
  all_goals simp only [spread_add]
  ring
theorem flat_add (A : Flat m ring R) (a : Feeds (ring := ring) G s) (b : Feeds (ring := ring) H s) (e : ∀ w ∈ wiresOf s, (G w).add (H w) = X w)
    (st : s.form.bind (·.star) = none) (i) : flatAt A X s i = flatAt A G s i + flatAt A H s i := by
  obtain ⟨-, f, hf, -, a1, -⟩ := a.form
  obtain ⟨-, f', hf', -, b1, -⟩ := b.form
  obtain rfl := Option.mem_unique hf hf'
  have l : f.linear.elim 0 (fun u => A.get (X u.val) i) = f.linear.elim 0 (fun u => A.get (G u.val) i) + f.linear.elim 0 fun u => A.get (H u.val) i := by
    cases q : f.linear
    · simp
    · rename_i u
      simp only [Option.elim, ← Lane.get_add (a1 _ q) (b1 _ q), e u.val (by simp [wiresOf, show s.form = some f from hf, reads, formWires, q])]
  have k : s.mask.elim 0 (fun u => A.get (X u.val) i) = s.mask.elim 0 (fun u => A.get (G u.val) i) + s.mask.elim 0 fun u => A.get (H u.val) i := by
    cases q : s.mask
    · simp
    · rename_i u
      simp only [Option.elim, ← Lane.get_add (a.mask _ q) (b.mask _ q), e u.val (by simp [wiresOf, nats, q])]
  simp only [flatAt, st, Option.elim_none]
  simp only [show s.form = some f from hf, Option.bind_some, l, k]
  ring
theorem sumAt_add (A : Flat m ring R) (h : ∀ a ∈ l.places P, Feeds (ring := ring) G (step P a.1) ∧ Feeds (ring := ring) H (step P a.1) ∧
    (∀ w ∈ wiresOf (step P a.1), (G w).add (H w) = X w) ∧ (step P a.1).form.bind (·.star) = none) (i) :
    sumAt A P X l j (fun p => flatAt A X (step P p)) i =
      sumAt A P G l j (fun p => flatAt A G (step P p)) i + sumAt A P H l j (fun p => flatAt A H (step P p)) i := by
  have f (a) (ha : a ∈ l.places P) := flat_add A (h a ha).1 (h a ha).2.1 (h a ha).2.2.1 (h a ha).2.2.2
  have sp := (spread_congr (A := A) (c := l.count) (cnt := cnt P) (w := factorOf P l j) (M := fun p => flatAt A X (step P p))
    (N := fun p n => flatAt A G (step P p) n + flatAt A H (step P p) n) (fun a ha n _ => f a ha n) i).trans (spread_add ..)
  unfold sumAt
  split <;> rename_i q
  · exact f (_, _, _) (by rw [Load.places, q]; exact List.mem_singleton_self _) i
  · obtain ⟨a, b, c, -⟩ := h (_, _, _) (by rw [Load.places, q]; exact List.mem_singleton_self _)
    rw [sp, add_add_add_comm]
    simp only [partsAt, ← List.sum_map_add, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (congrArg _ (List.map_congr_left fun u hu => ?_))
    simp only [← Lane.get_add (a.parts u hu) (b.parts u hu), c _ (List.mem_append_right _ (List.mem_map_of_mem hu))]
  · exact sp
theorem factor_mem (A : Point (deg P) ring R) (s) : A.ρ (factorOf P l j s) ∈ A.S := by
  unfold factorOf
  split
  exacts [A.indicator_mem rfl .., A.weight_mem rfl ..]
theorem sumAt_mem (A : Point (deg P) ring R) (h : ∀ a ∈ l.places P, ∀ w ∈ wiresOf (step P a.1), ∀ y ∈ A.un (X w), y ∈ A.S) (i) :
    sumAt A.toFlat P X l j (fun p i => flatAt A.toFlat X (step P p) i + (dotOf A.toFlat X (step P p)).getD i 0) i ∈ A.S := by
  have el {α : Type} {o : Option α} {f : α → R} (h : ∀ a ∈ o, f a ∈ A.S) : o.elim 0 f ∈ A.S := by
    cases o
    exacts [zero_mem _, h _ rfl]
  have f (a) (ha : a ∈ l.places P) (n) : flatAt A.toFlat X (step P a.1) n + (dotOf A.toFlat X (step P a.1)).getD n 0 ∈ A.S := by
    have h := h a ha
    refine add_mem (sub_mem (add_mem (el fun u hu => getD_mem _ (h _ ?_) _) (el fun u hu => getD_mem _ (star_mem _ (h _ ?_) (h _ ?_) _) _))
      (el fun u hu => getD_mem _ (h _ (by simp [wiresOf, nats, show _ = some u from hu])) _)) (getD_mem _ ?_ _)
    iterate 3
      obtain ⟨f, q, z⟩ := Option.bind_eq_some_iff.1 hu
      simp [wiresOf, q, reads, formWires, starWires, z]
    unfold dotOf
    cases q : (step P a.1).dot with
    | none => simp
    | some d =>
      refine dot_mem _ (h _ (by simp [wiresOf, dotWires, q])) ?_ d
      cases z : (step P a.1).inner
      · exact h _ (by simp [wiresOf, dotWires, q, z])
      · exact dot_mem _ (h _ (by simp [wiresOf, dotWires, q, z])) (h _ (by simp [wiresOf, dotWires, q, z])) _
  unfold sumAt
  split <;> rename_i q
  · exact f (_, _, _) (by rw [Load.places, q]; exact List.mem_singleton_self _) i
  · refine add_mem (spread_mem A (factor_mem A) f i) (list_sum_mem fun y hy => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact mul_mem (A.weight_mem rfl ..) (sum_mem fun _ _ => mul_mem (pow_mem A.root _) (getD_mem _ (h (_, _, _)
      (by rw [Load.places, q]; exact List.mem_singleton_self _) _ (List.mem_append_right _ (List.mem_map_of_mem hu))) _))
  · exact spread_mem A (factor_mem A) f i

end Refine.SeedEngineFirm.Honest.Rows
