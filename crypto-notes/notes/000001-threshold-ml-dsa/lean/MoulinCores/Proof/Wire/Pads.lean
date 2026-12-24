import MoulinCores.Proof.Wire.Pads.Message

/-! # Pads, and the sums of weighted points -/
noncomputable section
namespace MoulinCores.Wire
namespace Pads
open Common Common.KeyOnly SeedEngine MoulinCores.Wire.Sums Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

def pairs (j : p.Party) : List (Sym2 p.Party) := univ.toList.filter fun s => @decide (j ∈ s) (propDecidable _)
theorem mem_pairs {j : p.Party} {s : Sym2 p.Party} : s ∈ pairs j ↔ j ∈ s := by simp [pairs]
abbrev secrets (l : Label) : Prog (Z R) (V R) (R.Secrets × R.Weights) := secretsOf l
abbrev covered (σ : Setting R) (s : R.Secrets) (j : p.Party) (l : Label) (m : l.Msg R) : Prog (Z R) (V R) (l.Msg R) := cover C' σ s j l m
theorem secrets_split (l : Label) : (secrets (R := R) l).via split = (secrets l).via up := by cases l <;> rfl
theorem covered_split (σ : Setting R) (s j l m) : (covered C' σ s j l m).via split = (covered C' σ s j l m).via up := by
  cases l with
  | release a v => simp only [covered, cover]; split <;> rfl
  | _ => rfl

/-- The real board, where a signer reads its own pads alone. -/
def few : (x : Bytes ⊕ Post R) → Board R → Prog (Z' R) (V' R) (Two (fun _ => Out) Post.Reply x × Board R)
  | .inr (.send j l J), B => if B.Allows C (.send j l J) then do
      let sχ ← (secrets l).via up; let w ← readList l (pairs j)
      let m ← (covered C' J.setting sχ.1 j l (plain C C' J sχ j l w)).via up
      pure (m, { B with toNotes := { B.toNotes with who := update B.who l (insert j (B.who l)) }, jobs := update B.jobs l (some J) })
    else pure (0, B)
  | .inl z, B => (host (realBoard C C') (.inl z) B).via split
  | .inr (.fix a y), B => (host (realBoard C C') (.inr (.fix a y)) B).via split
  | .inr (.hash z), B => (host (realBoard C C') (.inr (.hash z)) B).via split
theorem blur_few (x : Bytes ⊕ Post R) (B : Board R) : Blur (ν' R) ((host (realBoard C C') x B).via split) (few C C' x B) := by
  rcases x with z | ⟨a, y⟩ | z | ⟨j, l, J⟩
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · simp only [host, realBoard, board, few]
    split_ifs
    · simp only [send, look, map_bind, via_bind, via_map, via_call, Functor.map_map, secrets_split, covered_split, split]
      refine Blur.right _ fun sχ => ?_
      refine (blur_read l (j ∈ ·) _ _ fun w w' e => ?_).trans ?_
      · exact congrArg (fun m => _ <$> (covered C' J.setting sχ.1 j l m).via up) (plain_congr J sχ j l e)
      · simp only [← bind_pure_comp]; exact .refl _
    · exact .refl _

/-- The table holds the secrets and the weights of the label. -/
def Has (T : Tab (V R)) : Label → R.Secrets × R.Weights → Prop
  | .release a v, s => T (.inr (.secrets a v)) = some s.1 ∧ T (.inr (.hash (.weights a v))) = some s.2
  | _, s => s = (0, Classical.arbitrary _)
theorem Has.grow {T U : Tab (V R)} {l s} (h : Has T l s) (g : ∀ z v, T z = some v → U z = some v) : Has U l s := by
  cases l with
  | release a v => exact ⟨g _ _ h.1, g _ _ h.2⟩
  | _ => exact h
theorem Has.unique {T : Tab (V R)} {l s s'} (h : Has T l s) (h' : Has T l s') : s = s' := by
  cases l with
  | release a v => exact Prod.ext (Option.some.inj (h.1.symm.trans h'.1)) (Option.some.inj (h.2.symm.trans h'.2))
  | _ => exact h.trans h'.symm
theorem has_secrets (l : Label) (T : Tab (V R)) : ∀ r ∈ (lawWith (ro (ν R)) (secrets l) T).support, Has r.2 l r.1 := by
  intro r hr
  cases l with
  | release a v =>
    simp only [secrets, secretsOf, look, mem_lawWith_seq, lawWith_call, ro_eq, PMF.mem_support_map_iff, mem_lawWith_pure] at hr
    obtain ⟨_, ⟨s, -, rfl⟩, _, ⟨χ, -, rfl⟩, rfl⟩ := hr
    dsimp only [Has]
    rw [update_of_ne (by simp), update_self, update_self]
    exact ⟨rfl, rfl⟩
  | _ => rw [mem_lawWith_pure.1 hr]; rfl

/-- The two boards agree but for the notes on what was sent, which are the messages on the pads that were drawn. -/
structure Inv (B : Board R) (T' : Tab (V' R)) (B' : Board R) (T : Tab (V R)) : Prop where
  who : B.who = B'.who
  fixed : B.fixed = B'.fixed
  jobs : B.jobs = B'.jobs
  set : B.set = B'.set
  inl : ∀ z, T' (.inl z) = T z
  cells : ∀ l s, T' (.inr (l, s)) ≠ none → ∃ i ∈ s, i ∈ B.who l
  sent : ∀ l, ∀ i ∈ B.who l, ∃ J sχ, B.jobs l = some J ∧ Has T l sχ ∧ i ∈ p.signers J.setting.crew ∧
    (∀ s, i ∈ s → T' (.inr (l, s)) ≠ none) ∧ B'.sent l i = plain C C' J sχ i l fun s => (T' (.inr (l, s))).getD 0
variable {C C'}
theorem Inv.grow {B B' : Board R} {T' U' : Tab (V' R)} {T U : Tab (V R)} (h : Inv C C' B T' B' T) (k : Lifted T T' U' U) :
    Inv C C' B U' B' U := by
  refine ⟨h.who, h.fixed, h.jobs, h.set, k.1, fun l s e => h.cells l s (by rwa [k.2.1] at e), fun l i hi => ?_⟩
  obtain ⟨J, sχ, a, b, c, d, e⟩ := h.sent l i hi
  exact ⟨J, sχ, a, b.grow k.2.2, c, fun s m => by rw [k.2.1]; exact d s m, e.trans (congrArg _ (funext fun s => by rw [k.2.1]))⟩
theorem Inv.allows {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) (x : Post R) :
    B.Allows C x ↔ B'.Allows C x := by
  have a : B.who = B'.who := h.who
  have b : B.fixed = B'.fixed := h.fixed
  have c : B.jobs = B'.jobs := h.jobs
  rcases x with _ | z | _
  · simp only [Board.Allows, b]
  · cases z <;> simp only [Board.Allows, b]
  · simp only [Board.Allows, a, b, c]
/-- The invariant after a message. -/
theorem Inv.send {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) {j l J}
    (ok : B.Allows C (.send j l J)) {sχ} (has : Has T l sχ) (ω : Sym2 p.Party → l.Msg R) :
    Inv C C' { B with toNotes := { B.toNotes with who := update B.who l (insert j (B.who l)) }, jobs := update B.jobs l (some J) }
      (fill l ω (pairs j) T')
      { B' with
        toNotes := { B'.toNotes with
          who := update B'.who l (insert j (B'.who l))
          sent := update B'.sent l (update (B'.sent l) j (plain C C' J sχ j l (got l ω (pairs j) T'))) }
        jobs := update B'.jobs l (some J) } T := by
  have a : B.who = B'.who := h.who
  have c : B.jobs = B'.jobs := h.jobs
  refine ⟨by simp only [a], h.fixed, by simp only [c], h.set, fun z => (fill_other _ _ _ _ (by simp)).trans (h.inl z),
    fun l' s e => ?_, fun l' i hi => ?_⟩
  · by_cases k : l' = l
    · subst k
      dsimp only
      rw [fill_cell] at e
      rw [update_self]
      split_ifs at e with m
      · exact ⟨j, mem_pairs.1 m, mem_insert_self _ _⟩
      · obtain ⟨i, hi, w⟩ := h.cells _ s e
        exact ⟨i, hi, mem_insert_of_mem w⟩
    · dsimp only
      rw [fill_other _ _ _ _ (by simp [k])] at e
      rw [update_of_ne k]; exact h.cells l' s e
  · by_cases k : l' = l
    · subst k
      dsimp only at hi ⊢
      rw [update_self] at hi
      simp only [update_self]
      by_cases e : i = j
      · subst e
        refine ⟨J, sχ, rfl, has, (mem_sdiff.1 ok.1).1, fun s m => by simp [fill_cell, mem_pairs, m], ?_⟩
        rw [update_self]
        exact plain_congr J sχ i l' fun s m => by simp [got, fill_cell, mem_pairs, m]
      · obtain ⟨J', sχ', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i ((mem_insert.1 hi).resolve_left e)
        obtain rfl : J' = J := by
          rcases ok.2.2.2.2 with z | z <;> rw [z] at a₁
          · cases a₁
          · exact (Option.some.inj a₁).symm
        have same (s) (m : i ∈ s) : fill l' ω (pairs j) T' (.inr (l', s)) = T' (.inr (l', s)) := by
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a₄ s m)
          rw [fill_cell, hv]; simp
        refine ⟨J', sχ', rfl, a₂, a₃, fun s m => by rw [same s m]; exact a₄ s m, ?_⟩
        rw [update_of_ne e]
        exact a₅.trans (plain_congr J' sχ' i l' fun s m => by rw [same s m])
    · dsimp only at hi ⊢
      rw [update_of_ne k] at hi
      obtain ⟨J', sχ', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i hi
      have same (s) : fill l ω (pairs j) T' (.inr (l', s)) = T' (.inr (l', s)) := fill_other _ _ _ _ (by simp [k])
      simp only [update_of_ne k, same]
      exact ⟨J', sχ', a₁, a₂, a₃, a₄, a₅⟩

/-- A step that runs one piece of code with no pad on both sides. -/
theorem quiet {β : Type} {B B' B₁ B₁' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T)
    (k : ∀ U' U, Inv C C' B U' B' U → Inv C C' B₁ U' B₁' U) (q : Prog (Z R) (V R) β) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv C C' r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith (ro (ν' R)) ((·, B₁) <$> q.via up) T') (lawWith (ro (ν R)) ((·, B₁') <$> q) T) := by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((lift q h.inl).mono (fun _ _ e => ⟨e.1, k _ _ (h.grow e.2)⟩) le_rfl le_rfl)

theorem few_sim {ε : ℝ} (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) :
    Sim (fun u u' => Inv C C' u.1 u.2 u'.1 u'.2) (under (ro (ν' R)) (few C C')) (under (ro (ν R)) (host (padBoard C C'))) := by
  rintro x ⟨B, T'⟩ ⟨B', T⟩ h
  refine Coupled.map ?_
  dsimp only at h ⊢
  rcases x with z | ⟨a, y⟩ | z | ⟨j, l, J⟩
  · exact quiet h (fun _ _ e => e) (call (R := V R) (.inl z))
  · simp only [few, host, realBoard, padBoard, board, ← h.allows]
    split_ifs
    · refine Coupled.pure ⟨trivial, h.who, ?_, h.jobs, h.set, h.inl, h.cells, h.sent⟩
      exact congrArg (update · a (some y)) h.fixed
    · exact Coupled.pure ⟨trivial, h⟩
  · have s : B.set = B'.set := h.set
    simp only [few, host, realBoard, padBoard, board, ← h.allows, ← s]
    split_ifs
    · rcases B.set z with _ | v
      · exact quiet h (fun _ _ e => e) (some <$> call (R := V R) (.inr (.hash z)))
      · exact Coupled.pure ⟨rfl, h⟩
    · exact Coupled.pure ⟨rfl, h⟩
  · simp only [few, host, padBoard, board, ← h.allows]
    split_ifs with ok
    swap
    · exact Coupled.pure ⟨rfl, h⟩
    simp only [map_bind, map_pure]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (coupled_and (lift (secrets l) h.inl) (has_secrets l T)) ?_
    rintro ⟨sχ, U'⟩ ⟨_, U⟩ ⟨⟨rfl, k⟩, has⟩
    dsimp only at k has ⊢
    replace h := h.grow k
    have w : B.who = B'.who := h.who
    rw [lawWith_seq, read_law, PMF.bind_map, lawWith_sample_seq]
    refine coupled_seq (coupled_of_law (fun ω => plain C C' J sχ j l (got l ω (pairs j) U'))
      (fun u => l.gather J.setting.crew j fun O => if (O \ C).erase j ⊆ B'.who l then
        J.total C C' sχ l - ∑ i ∈ O ∩ C, term C' J.setting 0 0 sχ i l O - ∑ i ∈ (O \ C).erase j, B'.sent l i else u) fun G => ?_) ?_
    · refine Eq.trans (mean_congr _ fun ω _ => congrArg G (plain_congr J sχ j l (w' := fun s => (U' (.inr (l, s))).getD (ω s)) fun s m => if_pos (mem_pairs.2 m)))
        ((message_law (C := C) (mem_sdiff.1 ok.1).1 l (B'.who l) (fun s => U' (.inr (l, s)))
          (fun O => term C' J.setting J.values (J.noise j) sχ j l O) _ (fun i hi => ?_) (fun O hO sub ω => ?_) G).trans
          (congrArg (mean · _) (by cases l <;> exact congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _))))
      · by_contra e
        obtain ⟨i', m, n⟩ := h.cells l _ e
        rcases Sym2.mem_iff.1 m with rfl | rfl
        exacts [ok.2.1 n, hi (w ▸ n)]
      · have each (i) (hi : i ∈ (O \ C).erase j) : (∀ s, i ∈ s → U' (.inr (l, s)) ≠ none) ∧ i ∈ p.signers J.setting.crew ∧
            B'.sent l i = plain C C' J sχ i l fun s => (U' (.inr (l, s))).getD 0 := by
          obtain ⟨J', sχ', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l i (w.symm ▸ sub hi)
          obtain rfl : J' = J := by
            rcases ok.2.2.2.2 with z | z <;> rw [z] at a₁
            · cases a₁
            · exact (Option.some.inj a₁).symm
          obtain rfl := a₂.unique has
          exact ⟨a₄, a₃, a₅⟩
        rw [← completes hp hR hC hf J ok.2.2.2.1 sχ l (mem_sdiff.2 ⟨hO, (mem_sdiff.1 ok.1).2⟩) _ _ fun i hi => (each i hi).2]
        refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((each i hi).1 s(j, i) (Sym2.mem_mk_right _ _))
        simp only [hv, Option.getD_some]
    · intro ω u e
      dsimp only [Function.comp]
      rw [← e, bind_pure_comp, bind_pure_comp]
      exact quiet (h.send ok has ω) (fun _ _ e => e) _

end Pads
open Common Finset in
theorem stepPads : StepPads := fun p R C C' ε D hp hR hC hf => by
  rw [Pads.pr_run, Pads.pr_run]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  refine (((Pads.under_split _ _).trans (Blur.run (Pads.blur_few C C') _ _)).trans
    ((Pads.few_sim hp hR hC hf).under ?_)) Prop D ind ind_le_one
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ e => (e rfl).elim, fun _ _ e => by cases e⟩

end MoulinCores.Wire
