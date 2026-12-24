import NistP.Small.Extra.Portable
import NistP.Small.Extra.Calls
import NistP.Small.Extra.Decompress
/-! # The further calls over the portable machine (statements) -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms Sig RTree Poly DT)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- Call a with digests of n bytes answers as the specification says. -/
def CalledPlain (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (G : Form) (a n : ℕ) : Prop :=
  ∀ ι d k h x y r, Strings C D.consts ι n d k h x y r a → AnswersPlain C X P G (given D a n) ι (Answer C n d k h x y a)
/-- fastp_decompress on count points -/
def UnpacksPlain (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (count : ℕ) : Prop :=
  ∀ ι cs, cs.length = count → Packed C ι 200 cs → AnswersPlain C X P (unpacking D count) (packedGiven D count) ι (Decompressed C cs)

section
variable {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le} {A : Atoms} {K : Key} {means inl laws early late} (hl : le = X.le)
  (hb : ∀ F, SmallBase.Words.Modulus.Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
include ok hl hb U L S

/-- STATUS: if the checks on paths pass, the call over the portable machine answers as the specification says. -/
theorem called_plain {a n} {G : Form} (e : (trees (K.consts true) a n).bt A true = early ∧ (trees (K.consts true) a n).bt A false = late)
    (h : (decide (D.key = K) && fits C a n && G.bytes == outBytes C.bytes a n) = true)
    (c : Covered inl P rules (taken (a != 7) (jobs.map (·.sum))) G.entry late.paths (context A le means laws .nil (numbered [])) (given D a n)
      (plainAims G.bytes D.form.size (D.constant 4) (secrets a) early late)) : CalledPlain C D X P G a n := fun ι d k h' x y r I => by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, f⟩, b⟩ := h
  rw [← D.consts_key] at e
  exact plain_covered hl hb U L S e (by unfold secrets; split_ifs <;> decide) c (b ▸ decided ok true f I)

/-- STATUS: the same for fastp_decompress. -/
theorem unpacks_plain {count} (r : Rooted C) (e : (decompressing (K.consts true) count (lotsOf D count)).bt A false = late) (h : (decide (D.key = K) && dealt count (lotsOf D count)) = true)
    (c : Covered inl P rules (taken true (jobs.map (·.sum))) (unpacking D count).entry late.paths (context A le means laws .nil (numbered [])) (packedGiven D count)
      (plainAims (unpacking D count).bytes D.form.size (D.constant 4) [] late late)) : UnpacksPlain C D X P count := fun ι cs l p => by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, d⟩ := h
  subst l
  rw [← D.consts_key] at e
  exact plain_covered hl hb U L S ⟨e, e⟩ rfl c (decided' (ok.of true) r p d)
end

/-- What the checks are given, found on samples (a search) -/
def plainSurvey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (D : Dump)
    (l : List (Program × Form × Trees × List Small.Given × Bool × List (ℕ × Side))) (runs : List (Program × ℕ × ℕ)) : Stocks :=
  let c := context {} le means .nil .nil .nil
  let sums := jobs.map (·.sum)
  Text.survey <| l.map (fun (P, G, E, given, setting, secrets) =>
    let tree (look) (S : Sig (Option Poly) (Option DT)) (e) := BT.of look (E.tree e (Expect.lift (Expect.cap S)))
    .mk hunt c (·.ok inl 4 means) given (pathEnv P rules (taken setting sums) G.entry) G.entry
      fun look S => ((tree look S false).paths, plainAims G.bytes D.form.size (D.constant 4) secrets (tree look S true) (tree look S false))) ++
    runs.map fun (P, i, j) => .mk hunt c (·.ok inl 4 means) (D.run i).given (pathEnv P rules sums (roomy (D.run i) j 0)) (roomy (D.run i) j 0) fun look S =>
      ([[]], runAims8 (D.run i).want (Text.plain look (Expect.program S (D.consts true) i)) (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []) (inRows i) D.form.size (D.constant 4))

end NistP.Small.Extra
