import MoulinTables.Proof.Two.Wire.Pads.Ahead

/-! # Pads, and the sums of weighted points -/
noncomputable section
namespace MoulinTables.Two.Wire
namespace Pads
open Common Common.KeyOnly SeedEngine MoulinTables.Two.Wire.Sums Finset Function Classical
open MoulinCores (Under Blur coupled_maps coupled_seq coupled_right)
open MoulinCores.Wire.Pads (ro_eq coupled_and coupled_of_law)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

def pairs (j : p.Party) : List (Sym2 p.Party) := univ.toList.filter fun s => @decide (j ∈ s) (propDecidable _)
theorem mem_pairs {j : p.Party} {s : Sym2 p.Party} : s ∈ pairs j ↔ j ∈ s := by simp [pairs]
theorem secrets_split (l : Label p) : (secrets (R := R) l).via split = (secrets l).via up := by
  cases l with
  | step v => simp only [secrets, secretsOf, hidden, look, via_bind, via_call, via_each, via_pure, split]
  | commit a => simp only [secrets, secretsOf, hidden, look, via_bind, via_map, via_call, via_pure, split]
  | list l => rfl
theorem covered_split (J : Job R) (s j l m) : (early C C' J s j l m).via split = (early C C' J s j l m).via up := by
  cases l with
  | step v => simp only [early, covered, ahead, bare, streams, look, via_bind, via_map, via_call, via_each, via_ite, via_pure, split]
  | commit a => simp only [early, covered, ahead, bare, streams, garble, all, look, via_bind, via_map, via_call, via_each, via_ite, via_pure, split]
  | list l => rfl

/-- The board with rows drawn ahead, where a party reads its own pads alone. -/
def few : (x : Probe R) → Board R → Prog (Z' R) (V' R) (x.Reply × Board R)
  | some (.inr (.send j l J)), B => if B.Allows C (.send j l J) ∧ ¬ B.broken then do
      let s ← (secrets l).via up; let w ← readList l (pairs j)
      let m ← (early C C' J s j l (plain C C' J s j l w)).via up
      pure (m, B.note C { B.toNotes with who := update B.who l (insert j (B.who l)) } j l J)
    else pure (0, { B with broken := True })
  | none, B => (host (aheadBoard C C') none B).via split
  | some (.inl z), B => (host (aheadBoard C C') (some (.inl z)) B).via split
  | some (.inr (.hash z)), B => (host (aheadBoard C C') (some (.inr (.hash z))) B).via split
  | some (.inr (.show j a k)), B => (host (aheadBoard C C') (some (.inr (.show j a k))) B).via split
theorem blur_few (x : Probe R) (B : Board R) : Blur (ν' R) ((host (aheadBoard C C') x B).via split) (few C C' x B) := by
  rcases x with _ | z | z | ⟨j, l, J⟩ | ⟨j, a, k⟩
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · simp only [host, inner, aheadBoard, board, few]
    split_ifs
    · simp only [look, map_bind, via_bind, via_map, via_call, Functor.map_map, secrets_split, covered_split, split]
      refine Blur.right _ fun s => ?_
      refine (blur_read l (j ∈ ·) _ _ fun w w' e => ?_).trans ?_
      · exact congrArg (fun m => _ <$> (early C C' J s j l m).via up) (plain_congr J s j l e)
      · simp only [← bind_pure_comp]; exact .refl _
    · exact .refl _
  · exact .refl _

variable {C C'}
variable (C C') in
/-- The two boards agree but for the notes on what was sent, which are the messages on the pads that were drawn. -/
structure Inv (B : Board R) (T' : Tab (V' R)) (B' : Board R) (T : Tab (V R)) : Prop where
  same : B' = { B with toNotes := { B.toNotes with sent := B'.sent } }
  sound : Sound B
  inl : ∀ z, T' (.inl z) = T z
  cells : ∀ l s, T' (.inr (l, s)) ≠ none → ∃ i ∈ s, i ∈ B.who l
  sent : ∀ l, ∀ i ∈ B.who l, ∃ J s, B.jobs l = some J ∧ Has T l s ∧ Sender i l ∧
    (∀ e, i ∈ e → T' (.inr (l, e)) ≠ none) ∧ B'.sent l i = plain C C' J s i l fun e => (T' (.inr (l, e))).getD 0
theorem Inv.who {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) : B.who = B'.who := by rw [h.same]
theorem Inv.grow {B B' : Board R} {T' U' : Tab (V' R)} {T U : Tab (V R)} (h : Inv C C' B T' B' T) (k : Lifted T T' U' U) :
    Inv C C' B U' B' U := by
  refine ⟨h.same, h.sound, k.1, fun l s e => h.cells l s (by rwa [k.2.1] at e), fun l i hi => ?_⟩
  obtain ⟨J, s, a, b, c, d, e⟩ := h.sent l i hi
  exact ⟨J, s, a, b.grow k.2.2, c, fun s m => by rw [k.2.1]; exact d s m, e.trans (congrArg _ (funext fun s => by rw [k.2.1]))⟩
theorem Inv.allows {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) (x : Post R) :
    B.Allows C x ↔ B'.Allows C x := by
  rw [h.same]
  rcases x with _ | ⟨_, l, _⟩ | _
  · rfl
  · cases l <;> rfl
  · rfl
theorem Inv.live {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) (x : Post R) :
    B.Allows C x ∧ ¬ B.broken ↔ B'.Allows C x ∧ ¬ B'.broken := and_congr (h.allows x) (by rw [h.same])
theorem Inv.breaks {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) :
    Inv C C' { B with broken := True } T' { B' with broken := True } T := ⟨by rw [h.same], h.sound, h.inl, h.cells, h.sent⟩
/-- The invariant after a message. -/
theorem Inv.send {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) {j l J}
    (ok : B.Allows C (.send j l J)) {s} (has : Has T l s) (ω : Sym2 p.Party → l.Msg R) :
    Inv C C' (B.note C { B.toNotes with who := update B.who l (insert j (B.who l)) } j l J) (fill l ω (pairs j) T')
      (B'.note C { B'.toNotes with
          who := update B'.who l (insert j (B'.who l))
          sent := update B'.sent l (update (B'.sent l) j (plain C C' J s j l (got l ω (pairs j) T'))) } j l J) T := by
  obtain ⟨snd, -, sound⟩ := h.sound.facts ok
  refine ⟨?_, sound _, fun z => (fill_other _ _ _ _ (by simp)).trans (h.inl z), fun l' e z => ?_, fun l' i hi => ?_⟩
  · obtain ⟨X, e⟩ : ∃ X, B' = { B with toNotes := { B.toNotes with sent := X } } := ⟨_, h.same⟩
    subst e
    cases l <;> rfl
  · rw [note_notes]
    by_cases k : l' = l
    · subst k
      dsimp only
      rw [fill_cell] at z
      rw [update_self]
      split_ifs at z with m
      · exact ⟨j, mem_pairs.1 m, mem_insert_self _ _⟩
      · obtain ⟨i, hi, w⟩ := h.cells _ e z
        exact ⟨i, hi, mem_insert_of_mem w⟩
    · dsimp only
      rw [fill_other _ _ _ _ (by simp [k])] at z
      rw [update_of_ne k]; exact h.cells l' e z
  · rw [note_notes] at hi
    rw [note_notes, note_jobs]
    by_cases k : l' = l
    · subst k
      dsimp only at hi ⊢
      rw [update_self] at hi
      simp only [update_self]
      by_cases e : i = j
      · subst e
        refine ⟨J, s, rfl, has, snd, fun s m => by simp [fill_cell, mem_pairs, m], ?_⟩
        rw [update_self]
        exact plain_congr J s i l' fun s m => by simp [got, fill_cell, mem_pairs, m]
      · obtain ⟨J', s', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i ((mem_insert.1 hi).resolve_left e)
        obtain rfl : J' = J := by
          rcases ok.2.2.1 with z | z <;> rw [z] at a₁
          · cases a₁
          · exact (Option.some.inj a₁).symm
        have same (s) (m : i ∈ s) : fill l' ω (pairs j) T' (.inr (l', s)) = T' (.inr (l', s)) := by
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a₄ s m)
          rw [fill_cell, hv]; simp
        refine ⟨J', s', rfl, a₂, a₃, fun s m => by rw [same s m]; exact a₄ s m, ?_⟩
        rw [update_of_ne e]
        exact a₅.trans (plain_congr J' s' i l' fun s m => by rw [same s m])
    · dsimp only at hi ⊢
      rw [update_of_ne k] at hi
      obtain ⟨J', s', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i hi
      have same (s) : fill l ω (pairs j) T' (.inr (l', s)) = T' (.inr (l', s)) := fill_other _ _ _ _ (by simp [k])
      simp only [update_of_ne k, same]
      exact ⟨J', s', a₁, a₂, a₃, a₄, a₅⟩

/-- A step that runs one piece of code with no pad on both sides. -/
theorem quiet {β γ : Type} {B B' B₁ B₁' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T)
    (k : ∀ U' U, Inv C C' B U' B' U → Inv C C' B₁ U' B₁' U) (q : Prog (Z R) (V R) β) (f : β → γ) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv C C' r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith (ro (ν' R)) ((fun b => (f b, B₁)) <$> q.via up) T') (lawWith (ro (ν R)) ((fun b => (f b, B₁')) <$> q) T) := by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((lift q h.inl).mono (fun _ _ e => ⟨congrArg f e.1, k _ _ (h.grow e.2)⟩) le_rfl le_rfl)

theorem few_sim {ε : ℝ} (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) :
    MoulinCores.Sim (fun u u' => Inv C C' u.1 u.2 u'.1 u'.2) (under (ro (ν' R)) (few C C')) (under (ro (ν R)) (host (padBoard C C'))) := by
  rintro x ⟨B, T'⟩ ⟨B', T⟩ h
  refine Coupled.map ?_
  dsimp only at h ⊢
  rcases x with _ | z | z | ⟨j, l, J⟩ | ⟨j, a, k⟩
  · exact Coupled.pure ⟨by rw [h.same], h⟩
  · exact quiet h (fun _ _ e => e) (call (R := V R) (.inl z)) id
  · have s : B.set = B'.set := by rw [h.same]
    simp only [few, host, inner, aheadBoard, padBoard, board, ← h.live, ← s]
    split_ifs
    · rcases B.set z with _ | v
      · exact quiet h (fun _ _ e => e) (call (R := V R) (.inr (.hash z))) id
      · exact Coupled.pure ⟨rfl, h⟩
    · exact Coupled.pure ⟨rfl, h.breaks⟩
  · simp only [few, host, inner, padBoard, board, ← h.live]
    split_ifs with ok
    swap
    · exact Coupled.pure ⟨rfl, h.breaks⟩
    replace ok := ok.1
    obtain ⟨snd, ready, -⟩ := h.sound.facts ok
    simp only [map_bind, map_pure]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (coupled_and (lift (secrets l) h.inl) (has_secrets l T)) ?_
    rintro ⟨s, U'⟩ ⟨_, U⟩ ⟨⟨rfl, k⟩, has⟩
    dsimp only at k has ⊢
    replace h := h.grow k
    have w : B.who = B'.who := h.who
    rw [lawWith_seq, read_law, PMF.bind_map, lawWith_sample_seq]
    refine coupled_seq (coupled_of_law (fun ω => plain C C' J s j l (got l ω (pairs j) U'))
      (fun u => l.gather j fun O => if (O \ C).erase j ⊆ B'.who l then
        J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O - ∑ i ∈ (O \ C).erase j, B'.sent l i else u) fun G => ?_) ?_
    · refine Eq.trans (mean_congr _ fun ω _ => congrArg G (plain_congr J s j l (w' := fun e => (U' (.inr (l, e))).getD (ω e)) fun e m => if_pos (mem_pairs.2 m)))
        ((message_law (C := C) l snd (B'.who l) (fun e => U' (.inr (l, e)))
          (fun O => term C' J.setting J.values (J.noise j) s j l O) _ (fun i hi => ?_) (fun O hO sub ω => ?_) G).trans
          (congrArg (mean · _) (by cases l <;> exact congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _))))
      · by_contra e
        obtain ⟨i', m, n⟩ := h.cells l _ e
        rcases Sym2.mem_iff.1 m with rfl | rfl
        exacts [ok.2.1 n, hi (w ▸ n)]
      · have each (i) (hi : i ∈ (O \ C).erase j) : (∀ e, i ∈ e → U' (.inr (l, e)) ≠ none) ∧ Sender i l ∧
            B'.sent l i = plain C C' J s i l fun e => (U' (.inr (l, e))).getD 0 := by
          obtain ⟨J', s', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l i (w.symm ▸ sub hi)
          obtain rfl : J' = J := by
            rcases ok.2.2.1 with z | z <;> rw [z] at a₁
            · cases a₁
            · exact (Option.some.inj a₁).symm
          obtain rfl := a₂.unique has
          exact ⟨a₄, a₃, a₅⟩
        rw [← completes hp hR hC hf J s l ready (mem_sdiff.2 ⟨hO, ok.1⟩) _ _ fun i hi => (each i hi).2]
        refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((each i hi).1 s(j, i) (Sym2.mem_mk_right _ _))
        simp only [hv, Option.getD_some]
    · intro ω u e
      dsimp only [Function.comp]
      have e' (m) (X : Board R) : (do
          pure ((← ahead C C' J s j l m, ← bare C C' J.setting J.values s j l) + (← streams C C' J.setting s j l), X) : Prog (Z R) (V R) _) =
          (·, X) <$> early C C' J s j l m := by simp only [early, covered, map_bind, map_pure]
      rw [← e, bind_pure_comp]
      exact (congrArg (fun q => Coupled _ 1 0 _ (lawWith (ro (ν R)) q U)) (e' _ _)).mpr (quiet (h.send ok has ω) (fun _ _ e => e) _ id)
  · have s : B.fixed = B'.fixed := by rw [h.same]
    have e : (hidden (R := R) a : Prog (Z R) (V R) _).via split = (hidden a).via up := by
      simp only [hidden, look, via_bind, via_call, via_pure, split]
    simp only [few, host, inner, aheadBoard, padBoard, board, ← h.live]
    split_ifs
    · rw [via_map, e, ← s]; exact quiet h (fun _ _ e => e) (hidden a) _
    · exact Coupled.pure ⟨rfl, h.breaks⟩

end Pads
open Common Finset in
theorem stepPads : StepPads := fun p R C C' ε D hp hR hC hf => by
  rw [Pads.pr_run, Pads.pr_run]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  refine ((((Pads.ahead_sim hp hR hC hf).under ?_).trans (Pads.under_split _ {})).trans (MoulinCores.Blur.run (Pads.blur_few C C') _ _)).trans
    ((Pads.few_sim hp hR hC hf).under ?_) Prop (Pads.probing D) ind ind_le_one
  · exact ⟨rfl, ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, fun _ _ => rfl, fun _ => .inl ⟨rfl, rfl, fun _ => rfl⟩⟩
  exact ⟨rfl, ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, fun _ => rfl, fun _ _ e => (e rfl).elim, fun _ _ e => by cases e⟩

end MoulinTables.Two.Wire
