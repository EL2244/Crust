import Sylvanite.Spec.Lemmas.Math.Quantum.ChainViewMore
import Sylvanite.Spec.Lemmas.Math.Sample.Small
/-!
Bounds on the probability that one fresh uniform hash or stream entry in a partial table changes `Good`, plus a
uniform-membership bound and the accessors `XQ.seed` and `HQ.index`.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy Quantum Function
variable {St Wit Coins Msg Part Leaf X D Lk : Type} [Fintype X] [Nonempty X]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}
  {r : Rbr P Rel ε a} {A : St → Prop} [DecidableEq (QL St Msg Leaf D Lk)]

theorem Pr_U_mem {α : Type} [Fintype α] [Nonempty α] (F : Finset α) :
    Pr (U α) (· ∈ F) ≤ F.card / (Fintype.card α : ℝ≥0∞) := by
  classical
  refine le_trans (Pr_mono _ fun x _ h => (⟨x, h, rfl⟩ : ∃ y ∈ F, x = y))
    ((Pr_exists_mem_le_card _ _ _ (ε := (Fintype.card α : ℝ≥0∞)⁻¹) fun y _ => ?_).trans
      (by rw [div_eq_mul_inv]))
  simp [Pr, PMF.toOuterMeasure_apply_singleton]

theorem upd_H (p : PL St Msg Leaf D X Lk) (c : XQ D) (o) :
    PL.H (update p (.inr c) o) = p.H := funext fun q => update_of_ne (by simp) ..
theorem upd_S (p : PL St Msg Leaf D X Lk) (c) (o) :
    PL.S (update p (.inl c) o) = p.S := funext fun q => update_of_ne (by simp) ..

def XQ.seed : XQ D → D | .chal _ h => h | .query h _ => h

/-- A new hash entry changes goodness only for the digests that the table already mentions. -/
theorem good_hash [Fintype D] [Nonempty D] {p : PL St Msg Leaf D X Lk}
    (KH : Finset (HQ St (Lk × Msg) Leaf D)) (KS : Finset (XQ D))
    (hH : ∀ q, p.H q ≠ none → q ∈ KH) (hS : ∀ q, p.S q ≠ none → q ∈ KS)
    {c} (hc : p (.inl c) = none) :
    Pr (U D) (fun d => ¬ (Good r A (update p (.inl c) (some d)) ↔ Good r A p))
      ≤ (3 * KH.card + KS.card + 2 : ℕ) / (Fintype.card D : ℝ≥0∞) := by
  classical
  set F : Finset D := c.refs.toFinset ∪ (KH.biUnion fun q => ((p.H q).toList ++ q.refs).toFinset)
    ∪ KS.image XQ.seed with hF
  have hcard : F.card ≤ 3 * KH.card + KS.card + 2 := by
    have h1 := (List.toFinset_card_le c.refs).trans (length_refs c)
    have h2 : (KH.biUnion fun q => ((p.H q).toList ++ q.refs).toFinset).card ≤ KH.card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun q _ => (List.toFinset_card_le _).trans (by
        have := length_refs q
        cases p.H q <;> simp <;> omega)
    have h3 := Finset.card_image_le (s := KS) (f := XQ.seed)
    have h4 := Finset.card_union_le (c.refs.toFinset ∪
      KH.biUnion fun q => ((p.H q).toList ++ q.refs).toFinset) (KS.image XQ.seed)
    have h5 := Finset.card_union_le c.refs.toFinset
      (KH.biUnion fun q => ((p.H q).toList ++ q.refs).toFinset)
    rw [hF]; omega
  refine le_trans (Pr_mono _ fun d _ h => ?_) ((Pr_U_mem F).trans (by gcongr))
  by_contra hd
  apply h
  simp only [hF, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_image,
    List.mem_append, Option.mem_toList, not_or, not_exists, not_and] at hd
  obtain ⟨⟨d1, d2⟩, d3⟩ := hd
  set p' := update p (.inl c) (some d)
  have hself : PL.H p' c = some d := update_self ..
  have hne : ∀ q, q ≠ c → PL.H p' q = p.H q := fun q h => update_of_ne (by simpa using h) ..
  have G : Grows p.H (PL.H p') d := by
    refine ⟨fun q e h1 => ?_, fun q e h hd => ?_, fun q e h => ?_⟩
    · rwa [hne q fun e' => by subst e'; cases hc.symm.trans h1]
    · by_cases hq : q = c
      · rw [hq, hself] at h; cases h; exact absurd rfl hd
      · rwa [hne q hq] at h
    · by_cases hq : q = c
      · rwa [hq]
      · rw [hne q hq] at h; exact (d2 q (hH q (by simp [h]))).2
  have hval : ∀ q, p.H q ≠ some d := fun q h => (d2 q (hH q (by simp [h]))).1 h
  have hseed : ∀ q o, p.S q = some o → q.seed ≠ d := fun q o h => d3 q (hS q (by simp [h]))
  unfold Good
  rw [upd_S]
  refine and_congr ⟨fun h q q' e h1 h2 => h q q' e (G.old _ _ h1) (G.old _ _ h2),
    fun h q q' e h1 h2 => ?_⟩ (forall₃_congr fun q o ho => not_congr ⟨fun b => ?_, fun b => ?_⟩)
  · by_cases e1 : e = d
    · subst e1
      by_cases hq : q = c <;> by_cases hq' : q' = c
      · rw [hq, hq']
      · exact absurd (hne _ hq' ▸ h2) (hval _)
      · exact absurd (hne _ hq ▸ h1) (hval _)
      · exact absurd (hne _ hq ▸ h1) (hval _)
    · exact h _ _ _ (G.new _ _ h1 e1) (G.new _ _ h2 e1)
  · refine b.imp fun st rt ms xs ch => ⟨ch.grows G ?_, (G.committed (ch.root_ne G)).symm⟩
    have := hseed q o ho
    cases q <;> exact this
  · refine b.imp fun st rt ms xs ch => ?_
    have ch' := ch.mono G.old fun _ _ h => h
    exact ⟨ch', G.committed (ch'.root_ne G)⟩

/-- A new stream entry changes `Good` with at most the chance that it is a bad challenge or that its
link was absorbed before. -/
theorem good_stream [Fintype Lk] [Nonempty Lk] {l g : ℕ} {εm}
    (hp : PosOk P.grind P.pos P.logN l g) (hε : ∀ i < P.n, ε i ≤ εm)
    (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) {p : PL St Msg Leaf D X Lk}
    (KH : Finset (HQ St (Lk × Msg) Leaf D)) (hH : ∀ q, p.H q ≠ none → q ∈ KH)
    {c} (hc : p (.inr c) = none) :
    Pr (U (X × Lk)) (fun o => ¬ (Good r A (update p (.inr c) (some o)) ↔ Good r A p))
      ≤ εm + KH.card / (Fintype.card Lk : ℝ≥0∞) := by
  classical
  have hold : ∀ o q v, p.S q = some v → PL.S (update p (.inr c) (some o)) q = some v :=
    fun o q v h => (update_of_ne (by rintro ⟨⟩; simp [hc] at h) ..).trans h
  by_cases hg : Good r A p
  swap
  · refine (Pr_mono _ fun o _ h => ?_).trans ((Pr_false _).trans_le (zero_le))
    refine h ⟨fun h' => absurd ?_ hg, fun h' => absurd h' hg⟩
    unfold Good at h'
    rw [upd_H] at h'
    exact ⟨h'.1, fun q v hv b => h'.2 q v (hold _ _ _ hv)
      (b.imp fun _ _ _ _ ch => ⟨ch.mono (fun _ _ h => h) (hold o), rfl⟩)⟩
  set F : Finset Lk := KH.image fun q => match q with
    | .absorb _ _ m => m.1 | _ => Classical.arbitrary Lk with hF
  have h1 : Pr (U (X × Lk)) (fun o => BadAt r A p.H p.S c o.1) ≤ εm := by
    have := badAt_le (r := r) (A := A) hp hε hq hg.1 p.S c
    rwa [← show (U (X × Lk)).map Prod.fst = U X from Sample.uniform_map_fst, Pr_map] at this
  have h2 : Pr (U (X × Lk)) (fun o => o.2 ∈ F) ≤ KH.card / (Fintype.card Lk : ℝ≥0∞) := by
    have := (Pr_U_mem F).trans (b := _) (c := KH.card / (Fintype.card Lk : ℝ≥0∞))
      (by gcongr; exact Finset.card_image_le)
    rwa [← show (U (X × Lk)).map Prod.snd = U Lk from by
      unfold U
      rw [← Sample.uniform_map_fst (α := Lk) (β := X), ← Sample.uniform_map_equiv (Equiv.prodComm X Lk),
        PMF.map_comp]; rfl, Pr_map] at this
  refine le_trans (Pr_mono _ fun o _ h => ?_) ((Pr_or _ _ _).trans (add_le_add h1 h2))
  by_contra hn
  rw [not_or] at hn
  refine h ⟨fun _ => hg, fun _ => ?_⟩
  have hk : ∀ i h m, p.H (.absorb i h (o.2, m)) = none := fun i h m => by
    by_contra e
    exact hn.2 (Finset.mem_image.2 ⟨_, hH _ e, rfl⟩)
  have hnew : ∀ q v, PL.S (update p (.inr c) (some o)) q = some v →
      p.S q = some v ∨ (q = c ∧ v = o) := fun q v h => by
    by_cases e : q = c
    · subst e
      exact .inr ⟨rfl, (Option.some.inj ((update_self (β := fun q => Option (AL St Msg Leaf D X Lk q)) (.inr q) (some o) p).symm.trans h)).symm⟩
    · exact .inl ((update_of_ne (β := fun q => Option (AL St Msg Leaf D X Lk q))
        (a := .inr q) (a' := .inr c) (by simpa using e) (some o) p).symm.trans h)
  unfold Good
  rw [upd_H]
  refine ⟨hg.1, fun q v hv b => ?_⟩
  have b' : BadAt r A p.H p.S q v.1 := b.imp fun _ _ _ _ ch =>
    ⟨ch.fresh (c₀ := c) (fun q v h => (hnew q v h).imp id fun e => ⟨e.1, by rw [e.2]⟩) hk, rfl⟩
  rcases hnew q v hv with e | ⟨rfl, rfl⟩
  · exact hg.2 q v e b'
  · exact hn.1 b'

/-- The heap index of a tree entry. -/
def HQ.index : HQ St Msg Leaf D → ℕ
  | .leaf i _ => i
  | .node i _ _ => i
  | _ => 0

end Sylvanite.Nizk
