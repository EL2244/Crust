import Refine.LargeEngine.Proof.Run
import Refine.LargeEngine.Witness.Plan
/-! # A start that gives a party, and runs that have ended -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Code)
open Common (Bytes)
open Proof
open Start (valuesOf filter_le round_lt)

/-! ## No stream of bits runs dry -/
theorem fold_some {σ ι : Type} {f : σ → ι → Option σ} (Q : σ → Prop) : ∀ (l : List ι), (∀ z, ∀ x ∈ l, Q z → ∃ y, f z x = some y ∧ Q y) →
    ∀ z, Q z → ∃ y, l.foldlM f z = some y ∧ Q y
  | [], _, z, h => ⟨z, rfl, h⟩
  | x :: l, k, z, h => by
    obtain ⟨y, e, h⟩ := k z x (by simp) h
    rw [List.foldlM_cons, e]
    exact fold_some Q l (fun z x hx => k z x (by simp [hx])) y h
theorem map_some {α β : Type} {f : α → Option β} (h : ∀ x, ∃ y, f x = some y) : ∀ l : List α, ∃ m, l.mapM f = some m
  | [] => ⟨[], rfl⟩
  | x :: l => by
    obtain ⟨y, e⟩ := h x
    obtain ⟨m, e'⟩ := map_some h l
    exact ⟨y :: m, by simp [e, e']⟩
theorem each_some (a b : ℕ → ℕ) (l : List Source) : ∃ y, drawEach .Bit a b l = some y := map_some (fun x => by
  obtain ⟨y, e, -⟩ := fold_some (f := fun (z : List (List ℕ) × Source) (_ : ℕ) =>
    (fun y => (z.1 ++ [y.1], y.2)) <$> drawPlane .Bit (bitsOf .Bit) (b x.2) z.2) (fun _ => True) (List.range (a x.2))
    (fun _ _ _ _ => ⟨_, rfl, trivial⟩) ([], x.1) trivial
  exact ⟨_, by rw [drawGrid, e]; rfl⟩) _
theorem read_some (t count first me) (s : Taps) : ∃ y, Pool.read ⟨t, .Bit, count, first⟩ me s = some y ∧ y.2.2.trio = s.trio := by
  unfold Pool.read
  dsimp only
  generalize e : drawEach _ _ _ s.out = a
  generalize e' : drawEach _ _ _ s.inn = b
  obtain ⟨_, rfl⟩ := e ▸ each_some ..
  obtain ⟨_, rfl⟩ := e' ▸ each_some ..
  exact ⟨_, rfl, rfl⟩
theorem deal_some (t me count first) {code : Code} (h : ringOf code = .Bit) {s : Taps} (hs : s.trio = []) :
    ∃ y, deal t me code count first s = some y ∧ y.2.2.trio = [] := by
  obtain ⟨x, e, a⟩ := read_some t count first me s
  obtain ⟨c, e', b⟩ := read_some t count first me x.2.2
  rw [deal, if_neg (by simp [hs]), h, Pool.onPairs, e]
  cases code <;> simp [Pool.zeroCover, e', a, b, hs]
theorem choose_some (t me shape runs values s) : ∃ y, choose t .Bit me shape runs values s = some y := by
  unfold choose
  dsimp only
  generalize e : drawEach _ _ _ s.out = a
  generalize e' : drawEach _ _ _ s.inn = b
  obtain ⟨_, rfl⟩ := e ▸ each_some ..
  obtain ⟨_, rfl⟩ := e' ▸ each_some ..
  exact ⟨_, rfl⟩
theorem start_some {k : Keys} {P : Plan} {q : Request} {salt : Salt} {G C : List Vector} (h : OnBits P) (fresh : Bytes)
    (hn : Names k P.terms q salt) (hs : Supplies P G C) (full : ¬ Unfilled fresh) : ∃ y, (Party.start k P q salt G C fresh).run = some (.ok y) ∧
      y.1.plan = P ∧ y.1.me = k.me.val ∧ y.1.round = 1 ∧ storedOf k = y.1.keys := by
  obtain ⟨a, ea, -⟩ := fold_some (f := Start.poolTurn P k.me.val (ridOf q P)) (·.2.2.trio = []) (List.range P.pools.val.length) (fun z i hi hz => by
    obtain ⟨y, e, hy⟩ := deal_some P.terms k.me.val (poolAt P i).2.val (firstOf P.terms (ridOf q P) P.pools.val i) (code := (poolAt P i).1)
      (h.2.1 _ (Build.poolAt_lt (List.mem_range.1 hi) ▸ List.getElem_mem _)) hz
    exact ⟨_, by rw [Start.poolTurn, e]; rfl, hy⟩) ([], [], tapsFor k P (ridOf q P) fresh) (by simp [tapsFor, h.2.2])
  obtain ⟨b, eb, -⟩ := fold_some (f := Start.chosenTurn P k.me.val) (fun _ => True) ((chosenAt P).zip C) (fun z v hv _ => by
    have : v.1 < P.nodes.val.length := List.mem_range.1 (List.mem_filter.1 (List.of_mem_zip hv).1).1
    obtain ⟨y, e⟩ := choose_some P.terms k.me.val (nodeAt P v.1).shape ((List.range P.terms.n.val).map (dealtBy P v.1)) v.2.grid z.2.2
    exact ⟨_, by rw [Start.chosenTurn, h.1 _ (Build.nodeAt_mem this), e]; rfl, trivial⟩) ([], [], a.2.2) trivial
  rw [Party.start, Start.need_run, if_pos ⟨hn, hs, by simp [h.2.2], full⟩]
  simp only [Start.drawn_run, show dealPools _ _ _ _ = _ from ea, show dealChosen _ _ _ _ = _ from eb, Option.bind_some]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

variable [W : Fact Words64]
/-- Vectors of zeros. -/
theorem zeros_some (a b : ℕ → ℕ) (l : List ℕ) (h : ∀ i ∈ l, a i < 2 ^ 16 ∧ b i < 2 ^ 44) (hl : l.length < 2 ^ 64) :
    ∃ d : alloc.vec.Vec base.Data, AreData d.val (l.map fun i => some (.Bit, .zero (a i) (b i))) := by
  have : ∃ d, AreData d (l.map fun i => some (.Bit, .zero (a i) (b i))) := by
    clear hl
    induction l with
    | nil => exact ⟨_, .nil⟩
    | cons i l ih =>
      obtain ⟨d, hd⟩ := ih fun j hj => h j (by simp [hj])
      have := h i (by simp)
      have va := Build.word_val (show a i < 2 ^ 64 by omega)
      have vb := Build.word_val (show b i < 2 ^ 64 by omega)
      obtain ⟨x, -, hx⟩ := spec_imp_exists (Calls.Planes.new_spec onBit.BaseInst (word (a i)) (word (b i)) (by omega) (by omega))
      exact ⟨.Bit x :: d, .cons (by rwa [va, vb] at hx) hd⟩
  obtain ⟨d, hd⟩ := this
  exact ⟨vec d, by rwa [Build.vec_val (by rw [hd.length_eq]; simpa using hl)]⟩
omit W in
theorem sized_zeros {P : Plan} (h : OnBits P) (a : ℕ → ℕ) {l : List ℕ} (hl : ∀ i ∈ l, i < P.nodes.val.length) :
    List.Forall₂ (fun i v => Sized v (nodeAt P i).ring (a i) (nodeAt P i).count.val) l
      (l.map fun i => some (.Bit, .zero (a i) (nodeAt P i).count.val)) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i hi => ⟨_, by rw [h.1 _ (Build.nodeAt_mem (hl i hi))], rfl, rfl⟩)

/-- Keys, a plan with a given and a chosen vector, a request and values on which the start gives a party. -/
theorem started : ∃ k P q salt given chosen G C fresh r s m, Fit k ∧ Formed P ∧ (OnBits P ∧ mass P < 2 ^ 18 ∧ P.terms.n.val = 25 ∧ ∃ w, Open P w) ∧
    q.body.val.length < 2 ^ 56 ∧
    q.salts.val.length = P.terms.n.val ∧ AreData given.val G ∧ AreData chosen.val C ∧ G ≠ [] ∧ C ≠ [] ∧
    (Party.start k P q salt G C (bytes fresh.val)).run = some (.ok (s, bytes m.val)) ∧
    run.Run.start k P q salt (given, chosen) fresh = .ok (.Ok (r, m)) ∧ IsParty r s ∧ s.Ready ∧ ¬ s.Passed ∧ s.Owns k ∧ s.plan = P ∧
    s.round = 1 ∧ storedOf k = s.keys ∧ ¬ Unfilled (bytes fresh.val) := by
  obtain ⟨P, hP, bits, low, ⟨n, whole, op⟩, ⟨i, hi, ei⟩, j, hj, ej⟩ := planned
  have small := hP.terms.small
  have := hP.mass
  have := Build.nodes_le P
  let z : Digest := Array.repeat 64#usize 0#u8
  let k : Keys := ⟨P.terms, 0#usize, z, z, vec (List.replicate 25 (Array.repeat 32#usize 0#u8)), .new _⟩
  let q : Request := ⟨z, z, .new _, vec (List.replicate 25 z)⟩
  have hk : Fit k := ⟨hP.terms, by simp [k, n], by simp [k, n, Build.vec_val], .inl rfl, .inl whole⟩
  have hq : q.salts.val.length = P.terms.n.val := by simp [q, n, Build.vec_val]
  have names : Names k P.terms q ⟨z, z, z⟩ := ⟨rfl, rfl, rfl, rfl, hq, by simp [q, k, Build.vec_val]⟩
  have caps : ∀ i, coords (nodeAt P i).ring < 2 ^ 16 ∧ valuesOf P (nodeAt P i) < 2 ^ 16 ∧ (nodeAt P i).count.val < 2 ^ 44 := fun i => by
    have := Build.count_le P i
    unfold valuesOf
    cases (nodeAt P i).ring <;> split <;> simp only [coords, lanes] <;> omega
  obtain ⟨given, hg⟩ := zeros_some _ _ (givenAt P) (fun i _ => ⟨(caps i).1, (caps i).2.2⟩)
    ((filter_le _ _).trans_lt (by omega))
  obtain ⟨chosen, hc⟩ := zeros_some _ _ (chosenAt P) (fun i _ => (caps i).2) ((filter_le _ _).trans_lt (by omega))
  have inside : ∀ p : ℕ → Bool, ∀ i ∈ (List.range P.nodes.val.length).filter p, i < P.nodes.val.length := fun _ _ h =>
    List.mem_range.1 (List.mem_filter.1 h).1
  obtain ⟨⟨s, b⟩, e, s1, s2, s3, s4⟩ := start_some bits (bytes (Array.repeat 32#usize 1#u8).val) names
    ⟨sized_zeros bits _ (inside _), sized_zeros bits (fun i => valuesOf P (nodeAt P i)) (inside _)⟩ (Pairs.filled_ones _ (by simp))
  obtain ⟨o, eo, ho⟩ := spec_imp_exists ((starts_holds W.out k P q _ given chosen _ hk hP (by simp [q])).1 _ _ hg hc _ e)
  rcases o with ⟨r, m⟩ | _
  swap
  · exact ho.elim
  obtain ⟨h1, h2, rfl⟩ := ho
  refine ⟨k, P, q, _, given, chosen, _, _, _, r, s, m, hk, hP, ⟨bits, low, n, op⟩, by simp [q], hq, hg, hc, ?_, ?_, e, eo, h1, h2, fun c => ?_,
    ⟨hk, fun _ => ⟨by rw [s1], s2.symm⟩⟩, s1, s3, s4, Pairs.filled_ones _ (by simp)⟩
  · simpa [givenAt] using ⟨i, hi, ei⟩
  · simpa [chosenAt] using ⟨j, hj, ej⟩
  · have := stage_over.1 c
    dsimp only at s3
    unfold rounds at this; omega

/-- A party that has passed, and a run that a refusal has ended. -/
theorem ended : (∃ r s, IsParty r s ∧ s.Ready ∧ s.Passed) ∧ ∃ r, Dropped r := by
  obtain ⟨k, P, -, -, -, -, -, -, -, r, s, -, -, hP, ⟨bits, -⟩, -, -, -, -, -, -, -, -, h, hs, -, -, rfl, -⟩ := started
  have := hP.mass
  have := Build.nodes_le s.plan
  have := Build.last_le s.plan
  have := levels_ok hP
  have lt := round_lt hs
  have big : rounds s.plan + 1 < 2 ^ 64 := by unfold rounds; omega
  obtain ⟨d, hd⟩ := zeros_some (fun i => coords (nodeAt s.plan i).ring) (fun i => (nodeAt s.plan i).count.val) (List.range s.plan.nodes.val.length)
    (fun i _ => ⟨by cases (nodeAt s.plan i).ring <;> simp [coords], by have := Build.count_le s.plan i; omega⟩) (by simp; omega)
  have fin : stage s.plan (rounds s.plan + 1) = .Over := stage_over.2 (by omega)
  refine ⟨⟨{ r with points := d, drafts := .new _, turns := .new _, round := word (rounds s.plan + 1), prover := none, listed := .new _ },
    { s with points := _, drafts := [], round := rounds s.plan + 1, prover := none, listed := [] },
    ⟨⟨h.names.1, h.names.2.1, h.names.2.2.1, Build.word_val big, h.names.2.2.2.2⟩, h.bytes, hd, .nil, ⟨by simp [TurnsOk], by simp⟩, trivial,
      .nil, h.lists.2⟩, ⟨⟨hP, hs.plan.2.1, by simp, le_rfl⟩, hs.bytes, ⟨by simp, fun i hi => .inr ?_⟩, fun c => (c fin).elim,
      by simp [Party.Passed, fin], by simp [Light], fun c => by simp [fin] at c⟩, fin⟩,
    { r with points := .new _, drafts := .new _, listed := .new _, last := .new _, prover := none, stopped := true },
    ⟨rfl, h.names.1 ▸ hP, by rw [h.names.2.2.2.1]; omega⟩, rfl, rfl, rfl, rfl, rfl⟩
  have := forall₂_at (sized_zeros bits (fun i => coords (nodeAt s.plan i).ring) fun _ => List.mem_range.1) (i := i) (by simpa using hi) none
  rw [List.getElem_range] at this
  exact this

end Refine.LargeEngine.Reached
