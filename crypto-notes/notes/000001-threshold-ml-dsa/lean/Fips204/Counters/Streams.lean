import Fips204.Main
import Fips204.Streams
import Common.Hops.Main
import Common.Hops.ExpandA
/-! # ExpandA at other bounds than 448 turns

The games on streams read each entry of the matrix from 1,344 bytes, which are 448 turns of RejNTTPoly, and fill in zeros if these
hold fewer than 256 values. The standard sets no bound on the loop, and its Appendix C allows a bound of 298 turns or more. A
stream is *short* at m if its first m turns do not suffice. This file shows that code with any bound, or with none, gets the games'
matrix unless one of the 30 streams is short at its bound or at 448, whatever it does when its bound is passed. It then gives the
chance that the calls of a game meet a short stream, for classical and for quantum adversaries of a random oracle. The step from
these facts to the bound of one game is not taken here, and for a fixed hash no chance is stated. -/
noncomputable section
namespace Fips204.LongStreams
open Common ExpandA
open scoped ENNReal

/-- The streams on whose first m turns RejNTTPoly does not end. -/
def shortAt (m : ℕ) : Set ExpandA.Stream := {x | rejNTTPoly ⟨fun _ => stream x, fun _ => stream x⟩ ⟨0, 0, m, 0⟩ [] = none}

/-- The streams that are short at 448 are those on which the games fill in zeros. -/
def RunsOut : Prop := ∀ x, x ∈ shortAt 448 ↔ (taken x).length < 256

/-- At each bound the standard's ExpandA gives the games' matrix, unless a stream is short at this bound or at 448. -/
def SameMatrix : Prop := ∀ (X : Xof) (rho : Rho) (b : Bound), (∀ r s, Streams.stream X (rho, r, s) ∉ shortAt (min b.ntt 448)) →
  ∃ M ∈ Fips204.expandA ml65 X b (List.ofFn rho),
    (ExpandA.expandA (fun p => pure (Streams.stream X p)) rho : Closed Mat) = pure fun r s k => (Fips204.intt M[r][s])[k]

/-- Let a game on random oracles answer an oracle call by at most k calls, and make at most n watched calls of its own. These meet a short stream with at most the
gain of a search, at the rate 2^-1400 for 448 turns and 2^-256 for 298 to 448. read takes the 1,344 bytes from the value of a watched call. -/
def InGames : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o watch (A : I → Prog Q R α) (v : Gains) (k n : ℕ)
  (read : (z : Γ.Z) → Γ.V z → ExpandA.Stream), (∀ z, watch z → (Γ.ν z).map (read z) = unif ExpandA.Stream) →
  Γ.Profile o (fun _ => false) (fun _ => k) → v.Bounds o A → Γ.Own o (onSide watch) A n →
  let met (m : ℕ) := (Γ.logged o watch fun _ _ l => ∃ a ∈ l, read a.1 a.2 ∈ shortAt m).chance A
  met 448 ≤ max 0 (v.search k n (1 / 2 ^ 1400)) ∧ ∀ m, 298 ≤ m → m ≤ 448 → met m ≤ max 0 (v.search k n (1 / 2 ^ 256))

theorem rej_at (X : Xof) (b : Bound) (y : Bytes) {m : ℕ} (hm : m ≤ 448) :
    rejNTTPoly X { b with ntt := m } y =
      rejNTTPoly ⟨fun _ => stream (Streams.cut X y), fun _ => stream (Streams.cut X y)⟩ ⟨0, 0, m, 0⟩ [] := by
  have h (i : ℕ) (hi : i < 1344) : stream (Streams.cut X y) i = X.G y i := by simp only [stream, dif_pos hi, Streams.cut]
  unfold rejNTTPoly
  refine congrArg first256 (List.filterMap_congr fun t ht => ?_)
  have := List.mem_range.1 ht
  dsimp only at this ⊢
  rw [h _ (by omega), h _ (by omega), h _ (by omega)]

theorem runsOut : RunsOut := by
  intro x
  have e : Streams.cut ⟨fun _ => stream x, fun _ => stream x⟩ [] = x := funext fun i => by simp only [Streams.cut, stream, dif_pos i.2]
  have t := Streams.tie ⟨fun _ => stream x, fun _ => stream x⟩ [] 0 0 0
  rw [e] at t
  refine ⟨fun h => ?_, t.2⟩
  by_contra n
  obtain ⟨v, hv, -⟩ := t.1 (by omega)
  exact absurd (h.symm.trans hv) nofun

theorem sameMatrix : SameMatrix := by
  intro X rho b h
  have hm : min b.ntt 448 ≤ 448 := min_le_right _ _
  have each (r : Fin 6) (s : Fin 5) : ∃ v, rejNTTPoly X { b with ntt := min b.ntt 448 } (Streams.input (rho, r, s)) = some v :=
    Option.ne_none_iff_exists'.1 (by rw [rej_at X b _ hm]; exact h r s)
  choose v hv using each
  have hM : Fips204.expandA ml65 X { b with ntt := min b.ntt 448 } (List.ofFn rho) = some (.ofFn fun r => .ofFn (v r)) :=
    (every_eq_some _ _).2 fun r => (every_eq_some _ _).2 fun s => (hv r s).trans (by simp only [Fin.getElem_fin, Vector.getElem_ofFn])
  have full := (Streams.bounded X rho _ hm _ hM).1
  obtain ⟨M, h1, h2⟩ := (Streams.agrees.2 X rho { b with ntt := 448 }).1 full le_rfl
  have up := expandA_keeps (p := ml65) (X := X) (List.ofFn rho) { b with ntt := min b.ntt 448 } { b with ntt := 448 }
    ⟨le_rfl, le_rfl, hm, le_rfl⟩ _ hM
  obtain rfl := Option.some.inj (up.symm.trans h1)
  exact ⟨_, expandA_keeps (p := ml65) (X := X) (List.ofFn rho) { b with ntt := min b.ntt 448 } b
    ⟨le_rfl, le_rfl, min_le_left _ _, le_rfl⟩ _ hM, h2⟩

theorem shortAt_mass {m : ℕ} (hm : m ≤ 448) :
    (unif ExpandA.Stream).toOuterMeasure (shortAt m) = missRate (2 ^ 24) (fun _ => 2 ^ 24 - 2 * q) m 0 256 := by
  refine Eq.trans ?_ (Main.nttExact ⟨0, 0, m, 0⟩ 1344 [] (by dsimp only; omega)).1
  rw [← PMF.toOuterMeasure_apply_singleton]
  unfold nttOn onBytes
  rw [show ∀ (f : ExpandA.Stream → Option (Fin 256 → Fq)) (p : PMF ExpandA.Stream), f <$> p = p.map f from fun _ _ => rfl,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext o
  simp [shortAt]

theorem inGames : InGames := by
  intro I Q α R Γ o watch A v k n read law hP hv hn
  have step (m e : ℕ) (h : (unif ExpandA.Stream).toOuterMeasure (shortAt m) ≤ .ofReal (1 / 2 ^ e)) :=
    ((Hop.collides I Q α R Γ o watch A).2 v k n hP hv).2 (fun z => read z ⁻¹' shortAt m) (1 / 2 ^ e) (by positivity)
      (fun z hz => by rw [← PMF.toOuterMeasure_map_apply, law z hz]; exact h) hn
  refine ⟨step 448 1400 ?_, fun m h1 h2 => step m 256 ?_⟩
  · rw [show shortAt 448 = {x | (taken x).length < 256} from Set.ext runsOut]
    exact ExpandA.facts.2.2
  · refine ((shortAt_mass h2).trans_le (Main.rare.2.2.1 m h1)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num)]
    simp

end Fips204.LongStreams
