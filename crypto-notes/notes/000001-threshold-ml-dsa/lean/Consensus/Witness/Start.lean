import Consensus.Witness.Side
import Consensus.Proof.Start
/-! # Runs for trust from a checkpoint -/
noncomputable section
namespace Consensus.Witness.Start
open Common Control Side Finset Classical

/-- The first term ends in a turn while it has few faulty members, nobody erases, and two of its keys leak. The honest
second term then finalizes a block. -/
def before : Log := List.reverse (draws 8 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 z1 ++
  accepts T0 z1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ attests T0 0 [0, 1, 2] z1 ++
  accepts T0 z1 (.attested (cert T0 [0, 1, 2])) ++ leaks [0, 1] ++ round T1 4 [0, 1, 2] [0, 1, 2] 1 1 0 z1 new2)
def run : Log := accepts T1 new2 (.finalized 1 1 0 (cert T1 [0, 1, 2])) ++ before

def quiet : Call × Option Bytes → Bool | (.erase _, _) => false | (.fetch .., _) => false | _ => true
theorem allQuiet : run.all quiet = true := by decide +kernel
theorem noErase {i} : ¬ Did run (.erase i) := fun ⟨r, m⟩ => by
  have := List.all_eq_true.1 allQuiet _ m; simp [quiet] at this
theorem noFetch {x y} : ¬ Did run (.fetch x y) := fun ⟨r, m⟩ => by
  have := List.all_eq_true.1 allQuiet _ m; simp [quiet] at this
open Classical in
theorem noSettled {early T} (he : early <:+ run) : ¬ Settled early T := by
  rintro ⟨e, hee, -, h⟩
  obtain ⟨j, hj⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h)
  obtain ⟨-, i, -, d, -⟩ := mem_filter.1 hj
  exact noErase (d.mono (hee.trans he))

theorem notTurn : ¬ Trusted run z1 := by
  intro h
  generalize e : z1 = x at h
  cases h with
  | genesis d => subst e; revert d; decide +kernel
  | @few T h _ a f =>
    subst e
    have all : ∀ x ∈ taken run, x.2 = z1 → x.1 = T0 := by decide +kernel
    have := all _ (mem_taken a) rfl
    cases this
    exact many (by decide +kernel) f
  | settled _ _ _ s => exact noSettled List.suffix_rfl s
  | parent _ d => exact noFetch d

/-- The first notion of trust does not reach the block of the second term at any time. -/
theorem uncovered : goodB real run 2 b0 inputs = true ∧ Once run z1 ∧ Few run T1 ∧ Accepted run T1 new2 ∧
    ¬ Once run new2 := by
  refine ⟨by decide +kernel, ⟨run.drop 9, List.drop_suffix _ _,
    .few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (v := real) (by decide +kernel))⟩,
    few (v := real) (by decide +kernel), by decide +kernel, ?_⟩
  rintro ⟨early, he, h⟩
  generalize e : new2 = x at h
  cases h with
  | genesis d => subst e; have := d.mono he; revert this; decide +kernel
  | @few T h t a f =>
    subst e
    rcases List.suffix_cons_iff.1 he with rfl | he'
    · have all : ∀ x ∈ taken run, x.2 = new2 → x.1 = T1 := by decide +kernel
      have := all _ (mem_taken a) rfl
      cases this
      exact notTurn t
    · have none : ∀ x ∈ taken before, x.2 ≠ new2 := by decide +kernel
      obtain ⟨w, d⟩ := a
      exact none _ (mem_taken ⟨w, d.mono he'⟩) rfl
  | settled _ _ _ s => exact noSettled he s
  | parent _ d => exact noFetch (d.mono he)

/-- Trust from genesis, with each step at its own time, and trust from the turn both reach it. -/
theorem reached : From run b0 new2 ∧ From run z1 new2 := by
  have top : From run z1 new2 → From run b0 z1 → From run b0 new2 := fun _ t =>
    .few (T := T1) t List.suffix_rfl uncovered.2.2.2.1 uncovered.2.2.1
  have a : From run z1 new2 := .few (T := T1) .start List.suffix_rfl uncovered.2.2.2.1 uncovered.2.2.1
  exact ⟨top a (.few (T := T0) (early := run.drop 9) .start (List.drop_suffix _ _) (by decide +kernel)
    (few (v := real) (by decide +kernel))), a⟩

/-- A start at height 5 that no honest validator voted for, and a block on it. -/
def z5 := header 5 8 8 (names 5 7) 10
def new6 := header 6 10 10 nothing 11
def T5 : Term := ⟨z5, K1⟩
def anyRun : Log := List.reverse (draws 8 ++ [(.launch b0, none)] ++ leaks [0, 1, 2] ++
  accepts T0 z5 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ round T5 4 [0, 1, 2] [0, 1, 2] 3 1 0 z5 new6 ++
  accepts T5 new6 (.finalized 3 1 0 (cert T5 [0, 1, 2])))
/-- **A start at any height.** The adversary has any turn accepted under keys that it holds, an honest committee goes on
from it, and the next block is trusted and covered from that turn. -/
theorem anyHeight : goodB real anyRun 2 b0 [hd b0, hd z5, hd new6, cd K0, cd K1] = true ∧ From anyRun z5 new6 ∧
    FinalFrom (chain 2 b0) anyRun z5 new6 := by
  have g : goodB real anyRun 2 b0 [hd b0, hd z5, hd new6, cd K0, cd K1] = true := by decide +kernel
  have t : From anyRun z5 new6 :=
    .few (T := T5) .start List.suffix_rfl (by decide +kernel) (few (v := real) (by decide +kernel))
  refine ⟨g, t, ?_⟩
  simp only [goodB, Bool.and_eq_true] at g
  exact (t.line (sound_real _ _ ▸ sound g.1.1) (clean_real _ _ ▸ clean g.1.2) (apart _ g.2) le_rfl).final le_rfl

/-- A header whose digest stands in the parent field of the start, at the same height. -/
def y5 := header 5 0 0 nothing 8
/-- **A control.** The parent of the start is not trusted from it: a run with no forgery and no collision takes a parent
of z that lies on no chain with z. -/
theorem belowStart : ∃ (G : Setting) (log : Log) (z y : Header), 2 ≤ G.length ∧ Sound G log ∧ Clean G log ∧ Apart G log ∧
    Did log (.fetch z y) ∧ ¬ Above G log z y ∧ ¬ Above G log y z := by
  have g : goodB real [(.fetch z5 y5, none)] 2 b0 [hd z5, hd y5] = true := by decide +kernel
  simp only [goodB, Bool.and_eq_true] at g
  refine ⟨chain 2 b0, _, z5, y5, le_rfl, sound_real _ _ ▸ sound g.1.1, clean_real _ _ ▸ clean g.1.2, apart _ g.2,
    by decide +kernel, fun c => ?_, fun c => ?_⟩
  all_goals rcases above_height c with e | e
  all_goals revert e; decide +kernel

/-- **A control.** With f + 1 leaked keys in the term above the start, two rivals are accepted there. -/
theorem tooMany : goodB real oneMoreFaultyRun 2 b0 inputs = true ∧ Accepted oneMoreFaultyRun T0 b1 ∧
    Accepted oneMoreFaultyRun T0 b1' ∧ ¬ Few oneMoreFaultyRun T0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, many (by decide +kernel)⟩

/-- **A control.** With no finalize vote in the log, the start is the only header that is covered. -/
theorem unfinalized (G : Setting) (log : Log) (h0 : ∀ i K j p g, ¬ Did log (.vote i K j (.finalize p) g)) (z h : Header)
    (hf : FinalFrom G log z h) : h = z := by
  cases hf with
  | start => rfl
  | @under K early x _ p A _ hfit hs hF _ hq hA hv _ _ _ =>
    exfalso
    have hgood : ∃ j ∈ A, ∃ i, Holds early K j i ∧ ¬ Did early (.corrupt i) ∧ ¬ Twice early K p.epoch j i := by
      by_contra hno
      have hsub : A ⊆ {j ∈ range K.size | ¬ ∃ i, Holds early K j i ∧ ¬ Did early (.corrupt i) ∧
          ¬ Twice early K p.epoch j i} := fun j hj =>
        mem_filter.2 ⟨mem_range.2 (hA j hj), fun ⟨i, h⟩ => hno ⟨j, hj, i, h⟩⟩
      have hc := card_le_card hsub
      have hfew := hF p.epoch
      have h1 : 1 ≤ K.size := hfit.2.2.1
      unfold quorum faults at *
      omega
    obtain ⟨j, hj, i, h1, h2, -⟩ := hgood
    obtain ⟨g, hg⟩ := hv j hj i (Holds.mono hs h1) h2
    exact h0 _ _ _ _ _ (Did.mono hs hg)

/-- A block that gets no vote, and is accepted on the attestation of the one leaked key. -/
def b2 := header 2 1 0 nothing 20
def weak : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ leaks [3] ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1 ++ accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++
  accepts T0 b2 (.attested (cert T0 [3])))
theorem only_b1 {K : Term} {early x p} {A : Finset ℕ} (fit : K.Fits toy) (hs : early <:+ weak) (hF : Few early K)
    (pay : p.payload = (digest toy x).1) (hq : quorum K.size ≤ A.card) (hA : ∀ j ∈ A, j < K.size)
    (hv : ∀ j ∈ A, ∀ i, Holds weak K j i → ¬ Did early (.corrupt i) → ∃ g, Did early (.vote i K j (.finalize p) g))
    (hx : Shown weak x) : x = b1 := by
  have hgood : ∃ j ∈ A, ∃ i, Holds early K j i ∧ ¬ Did early (.corrupt i) ∧ ¬ Twice early K p.epoch j i := by
    by_contra hno
    have hsub : A ⊆ {j ∈ range K.size | ¬ ∃ i, Holds early K j i ∧ ¬ Did early (.corrupt i) ∧
        ¬ Twice early K p.epoch j i} := fun j hj =>
      mem_filter.2 ⟨mem_range.2 (hA j hj), fun ⟨i, h⟩ => hno ⟨j, hj, i, h⟩⟩
    have hc := card_le_card hsub
    have hfew := hF p.epoch
    have h1 : 1 ≤ K.size := fit.2.2.1
    unfold quorum faults at *
    omega
  obtain ⟨j, hj, i, h1, h2, -⟩ := hgood
  obtain ⟨g, r, m⟩ := (hv j hj i (Holds.mono hs h1) h2).imp fun _ d => Did.mono hs d
  have fin : ∀ y ∈ weak, (match y.1 with | .vote _ _ _ (.finalize q) _ => q.payload == b1.body.1 | _ => true) = true := by
    decide +kernel
  have pb : p.payload = b1.body.1 := by simpa using fin _ m
  have seen : ∀ u ∈ hashed weak, u ∈ [hd b0, hd b1, hd b2, cd K0] := by decide +kernel
  have := seen _ hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h
  · cases Header.input_inj (congrArg Prod.snd h); rw [pb] at pay; revert pay; decide +kernel
  · exact Header.input_inj (congrArg Prod.snd h)
  · cases Header.input_inj (congrArg Prod.snd h); rw [pb] at pay; revert pay; decide +kernel
  · exact absurd (congrArg Prod.fst h)
      (show ascii "simplex-lists/header" ≠ ascii "simplex-lists/committee" by decide +kernel)
/-- **A control.** If f attestations suffice, a block with no vote is accepted above a finalized one, with no forgery and
no collision. Neither notion of finality covers it, though the toy hash has unseen preimages above it. -/
theorem unvoted : goodB { shortAttest := 1 } weak 2 b0 [hd b0, hd b1, hd b2, cd K0] = true ∧ From weak b0 b2 ∧
    ¬ FinalFrom (chain 2 b0) weak b0 b2 ∧ ¬ FinalUnder (chain 2 b0) weak b2 := by
  refine ⟨by decide +kernel, .few (T := T0) .start List.suffix_rfl (by decide +kernel)
    (few (v := real) (by decide +kernel)), fun c => ?_, fun c => ?_⟩
  · generalize e : b2 = y at c
    cases c with
    | start => revert e; decide +kernel
    | under _ fit hs hF pay hq hA hv hx _ up =>
      cases only_b1 fit hs hF pay hq hA hv hx
      subst e
      rcases above_height up with h | h <;> revert h <;> decide +kernel
  · cases c with
    | launch d => revert d; decide +kernel
    | under _ fit hs hF pay hq hA hv hx up =>
      cases only_b1 fit hs hF pay hq hA hv hx
      rcases above_height up with h | h <;> revert h <;> decide +kernel

theorem parent_one {G : Setting} {L : Log} (hA : Apart G L) {a a' b : Header} (l : Link G a b) (l' : Link G a' b)
    (s : Shown L a) (s' : Shown L a') : a = a' := by
  have e : digest (S G) a = digest (S G) a' := l.1.2.1.symm.trans l'.1.2.1
  exact Header.input_inj (congrArg Prod.snd (hA _ s _ s' e))
/-- With no collision among hashed inputs, a header has one ancestor at each height, at any distance. -/
theorem ancestor_one {G : Setting} {L : Log} (hA : Apart G L) {x y y' : Header} (h : Above G L y x) (h' : Above G L y' x)
    (e : y.height = y'.height) : y = y' := by
  induction h generalizing y' with
  | refl =>
    rcases above_height h' with r | r
    · exact r.symm
    · exact absurd r (by rw [e]; exact lt_irrefl _)
  | @tail b c up l ih =>
    rcases Relation.ReflTransGen.cases_tail h' with r | ⟨b', up', l'⟩
    · subst r
      have : Above G L y c := .tail up l
      rcases above_height this with r | r
      · exact r
      · exact absurd r (by rw [e]; exact lt_irrefl _)
    · cases parent_one hA l.1 l'.1 l.2.1 l'.2.1
      exact ih up' e

def top := header 3 3 0 nothing 30
def far : Log := [(.fetch top b2', none), (.fetch b2' b1', none), (.fetch b1 b0, none)]
/-- **A control.** A header two heights above a rival branch lies on no chain with the other branch, though the toy hash
has an unseen header that links them. -/
theorem farFork : ¬ Above (chain 2 b0) far b1 top ∧ ¬ Above (chain 2 b0) far top b1 := by
  have ap : Apart (chain 2 b0) far := apart [hd top, hd b2', hd b1', hd b1, hd b0] (by decide +kernel)
  have sh (x) (h : hd x ∈ hashed far) : Shown far x := h
  have l1 : Link (chain 2 b0) b1' b2' := by decide +kernel
  have l2 : Link (chain 2 b0) b2' top := by decide +kernel
  have up : Above (chain 2 b0) far b1' top :=
    .tail (.single ⟨l1, sh _ (by decide +kernel), sh _ (by decide +kernel)⟩) ⟨l2, sh _ (by decide +kernel), sh _ (by decide +kernel)⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ancestor_one ap h up (by decide +kernel); revert this; decide +kernel
  · rcases above_height h with h | h <;> revert h <;> decide +kernel

end Consensus.Witness.Start
