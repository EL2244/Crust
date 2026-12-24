import NistP.Small.Text.Across
import NistP.Small.Dump.Images
/-! # Two properties of the formats: a refused key or peer may hold any words, and results show one residue -/
namespace NistP.Small
open Isa (W)
variable {C : Curve} {D : Dump} {X : Format C.p} {ι : ℕ → List ℕ} {d k h x y r s : Bytes} {n : ℕ}

/-- All words hold a table without entries. -/
def Format.Lax {p : ℕ} (X : Format p) : Prop := ∀ k l, X.is k l []

/-- STATUS: in all formats, all words hold a table without entries. -/
theorem lax {dg} : format384.Lax ∧ format521.Lax ∧ X86.formatIfma384.Lax ∧ X86.formatIfma521.Lax ∧ Avx2.format384.Lax ∧ (Avx2.format521 dg).Lax ∧ X86.formatMulx521.Lax ∧
    Small.neon384.Lax ∧ Small.neon521.Lax ∧ Small.sve384.Lax ∧ Small.sve521.Lax ∧ words384.Lax ∧ formatMulx384.Lax := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ _ => ⟨Nat.zero_le _, nofun⟩

theorem Format.Lax.flat (l : X.Lax) (L) : (Seam.flat X L).Lax := fun k w => by
  simp only [Seam.flat]; split
  exacts [⟨Nat.zero_le _, nofun⟩, l k w]

def emptied (b : ℕ) (ι : ℕ → List ℕ) (j : ℕ) : List ℕ := if j < b then ι j else []
/-- The inputs from b on are tables. -/
def tablesFrom (b : ℕ) (l : List Given) : Bool := l.all fun g => match g with | .data k _ j => j < b || k != 0 | .num .. => true | _ => g.input < b

theorem given_emptied (l : X.Lax) {b gs w} (t : tablesFrom b gs) (G : ∀ g ∈ gs, g.input < b → g.Holds X ι w) (b0 : 0 < b) : ∀ g ∈ gs, g.Holds X (emptied b ι) w := fun g hg => by
  have t := List.all_eq_true.1 t g hg
  have G := G g hg
  cases g <;> simp only [Given.input, Given.Holds, emptied, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at t G ⊢
  · have t := of_decide_eq_true t; rw [if_pos t]; exact G t
  · split <;> rename_i c
    · exact G c
    · rw [Format.has, if_neg (t.resolve_left c)]; exact l _ _
  · have t := of_decide_eq_true t; rw [if_pos t]; exact G t
  · exact G b0

theorem Strings.emptied {K : Consts} {a} (ha : a = 4 ∨ a = 5) (few : (K.shape 0).count < 50) (I : Strings C K ι n d k h x y r s 0 a) : Strings C K (Small.emptied (if a = 4 then 400 else 100) ι) n d k h x y r s 0 a := by
  have e (j) (hj : j < 100) : Small.emptied (if a = 4 then 400 else 100) ι j = ι j := if_pos (by split <;> omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c => by simp at c; omega, fun c => ?_, fun _ z => absurd rfl z, fun _ z => absurd rfl z, ?_⟩ <;>
    try simp only [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]
  exacts [I.scalar, I.nonce, I.digest, I.point, I.signature, I.bound, by
    obtain rfl : a = 4 := by simp at c; omega
    obtain ⟨t, p, q⟩ := I.public' c
    refine ⟨t, p, fun m hm => ?_⟩
    simp only [Small.emptied, if_true]
    rw [if_pos (by omega), if_pos (by omega)]; exact q m hm, I.seed]

open Edge Edge.Sym Text in
/-- STATUS: where the key or peer is refused (valid = 0), `AnswersWith` needs no premise on its tables: the call refuses whatever they hold. -/
theorem refused_any (l : X.Lax) {Y P a} (ha : a = 4 ∨ a = 5) (few : (D.consts.shape 0).count < 50) (A : AnswersWith Y C D X P a n)
    (t : tablesFrom (if a = 4 then 400 else 100) (givenOver D a (min n D.form.size))) (I : Strings C D.consts ι (min n D.form.size) d k h x y r s 0 a)
    {m args w} (ld : P.Loaded m) (i : Sym.Ins m (entry D a n).objs (entry D a n).params args w) (pw : ((entry D a n).params.zip args).Pairwise (PairOk (entry D a n)))
    (G : ∀ g ∈ givenOver D a (min n D.form.size), g.input < (if a = 4 then 400 else 100) → g.Holds (Seam.flat X D.form.limbs) ι w) :
    ∃ o, Edge.Call P Y (entry D a n).name args m ((entry D a n).Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) (refusal (outBytes C.bytes a)) := by
  obtain ⟨o, out, c, sh, an⟩ := A _ d k h x y r s 0 (I.emptied ha few) m args w ld i pw (given_emptied (l.flat _) t G (by split <;> omega))
  refine ⟨o, c, ?_⟩
  rcases ha with rfl | rfl <;> simp [Answer] at an <;> simpa [an, outBytes, refusal] using sh

/-- Words hold at most one residue in the classes that inputs and results of runs have. -/
def Format.Single {p : ℕ} (X : Format p) : Prop := ∀ c < 200, ∀ l v v', X.rep c l v → X.rep c l v' → v = v'

/-- STATUS: in all formats, words hold at most one residue, so `Shows` leaves no choice of an element. -/
theorem single {dg} : format384.Single ∧ format521.Single ∧ X86.formatIfma384.Single ∧ X86.formatIfma521.Single ∧ Avx2.format384.Single ∧ (Avx2.format521 dg).Single ∧ X86.formatMulx521.Single ∧
    Small.neon384.Single ∧ Small.neon521.Single ∧ Small.sve384.Single ∧ Small.sve521.Single ∧ words384.Single ∧ formatMulx384.Single := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro c hc l v v' a b <;>
    first
    | exact a.2.symm.trans b.2
    | (simp only [X86.formatIfma384, X86.formatIfma521, X86.raised, Avx2.format384, Avx2.format521, Avx2.formatOf, X86.formatMulx521, if_pos hc, if_neg hc.ne] at a b; exact a.2.symm.trans b.2)
    | (simp only [Small.neon521] at a b; split_ifs at a b <;> first | exact a.2.symm.trans b.2 | exact a.2.2.symm.trans b.2.2)
    | (simp only [words384] at a b; split_ifs at a b <;> exact a.2.symm.trans b.2)

def Dump.refusable (D : Dump) : Bool := (D.consts.shape 0).count < 50 && [0, 32, D.form.size].all fun n =>
  tablesFrom 400 (Text.givenOver D 4 n) && tablesFrom 100 (Text.givenOver D 5 n) && tablesFrom 400 (Text.given D 4 n) && tablesFrom 100 (Text.given D 5 n)
/-- The classes of the elements that the runs are given and show -/
def Dump.low (D : Dump) : Bool := (List.range 19).all fun i => (D.run i).want.all (fun | .elem c _ => c < 200 | .data k _ => k == 0 | .bits .. => true | _ => false)

/-- STATUS: the dumps meet the conditions, for digests of 0 and 32 bytes and of the size of n, over the assembly and in the portable C. -/
theorem dumps_formats : [Dumps.avx2384, Dumps.avx2521, Dumps.ifma384, Dumps.ifma521, Dumps.ifma128384, Dumps.ifma128521, Dumps.mulx384, Dumps.mulx521, Dumps.neon384, Dumps.neon521, Dumps.portable384, Dumps.portable521, Dumps.sve384, Dumps.sve521, Dumps.words384].all (fun D => D.refusable && D.low) = true := by decide +kernel

end NistP.Small
