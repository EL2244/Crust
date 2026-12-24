import MoulinTables.Proof.Wire.Pads.Message

/-! # Pads, and the sums of weighted points -/
noncomputable section
namespace MoulinTables.Wire
namespace Pads
open Common Common.KeyOnly SeedEngine MoulinTables.Wire.Sums Finset Function Classical
open MoulinCores (Under Blur coupled_maps coupled_seq coupled_right)
open MoulinCores.Wire.Pads (ro_eq coupled_and coupled_of_law)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

def pairs (j : p.Party) : List (Sym2 p.Party) := univ.toList.filter fun s => @decide (j ∈ s) (propDecidable _)
theorem mem_pairs {j : p.Party} {s : Sym2 p.Party} : s ∈ pairs j ↔ j ∈ s := by simp [pairs]
abbrev secrets (l : Label p) : Prog (Z R) (V R) (Secrets R) := secretsOf l
/-- Locks and streams over a message. -/
def covered (J : Job R) (s : Secrets R) (j : p.Party) (l : Label p) (m : l.Msg R) : Prog (Z R) (V R) (l.Msg R × (Fin 16 → Vec 5 Fq)) := do
  pure ((m, ← locked C' J.setting J.values s j l) + (← streams C' J.setting s j l))
theorem secrets_split (l : Label p) : (secrets (R := R) l).via split = (secrets l).via up := by
  cases l with
  | step v => simp only [secrets, secretsOf, look, via_bind, via_call, via_each, via_pure, split]
  | _ => rfl
theorem covered_split (J : Job R) (s j l m) : (covered C' J s j l m).via split = (covered C' J s j l m).via up := by
  cases l with
  | step v => simp only [covered, locked, streams, look, via_bind, via_map, via_call, via_each, via_ite, via_pure, split]
  | _ => rfl

/-- The real board, where a party reads its own pads alone. -/
def few : (x : Bytes ⊕ Post R) → Board R → Prog (Z' R) (V' R) (Two (fun _ => Out) Post.Reply x × Board R)
  | .inr (.send j l J), B => if B.Allows C (.send j l J) then do
      let s ← (secrets l).via up; let w ← readList l (pairs j)
      let m ← (covered C' J s j l (plain C C' J s j l w)).via up
      pure (m, B.note { B.toNotes with who := update B.who l (insert j (B.who l)) } j l J)
    else pure (0, B)
  | .inl z, B => (host (realBoard C C') (.inl z) B).via split
  | .inr (.hash z), B => (host (realBoard C C') (.inr (.hash z)) B).via split
  | .inr (.show j v i k), B => (host (realBoard C C') (.inr (.show j v i k)) B).via split
theorem send_eq (J : Job R) (j l) : send C C' J.setting J.values (J.noise j) j l =
    secrets l >>= fun s => look (.pads l) >>= fun w => covered C' J s j l (plain C C' J s j l w) := rfl
theorem blur_few (x : Bytes ⊕ Post R) (B : Board R) : Blur (ν' R) ((host (realBoard C C') x B).via split) (few C C' x B) := by
  rcases x with z | z | ⟨j, l, J⟩ | ⟨j, v, i, k⟩
  · exact .refl _
  · exact .refl _
  · simp only [host, realBoard, board, few]
    split_ifs
    · simp only [send_eq, look, map_bind, via_bind, via_map, via_call, Functor.map_map, secrets_split, covered_split, split]
      refine Blur.right _ fun s => ?_
      refine (blur_read l (j ∈ ·) _ _ fun w w' e => ?_).trans ?_
      · exact congrArg (fun m => _ <$> (covered C' J s j l m).via up) (plain_congr J s j l e)
      · simp only [← bind_pure_comp]; exact .refl _
    · exact .refl _
  · exact .refl _

/-- The table holds the secrets of the label. -/
def Has (T : Tab (V R)) : Label p → Secrets R → Prop
  | .step v, s => T (.inr (.coinKeys v.list.coin)) = some s.1 ∧ ∀ i : Fin 16, T (.inr (.kitKeys (position v i).kit)) = some (s.2 i)
  | _, s => s = 0
theorem Has.grow {T U : Tab (V R)} {l s} (h : Has T l s) (g : ∀ z v, T z = some v → U z = some v) : Has U l s := by
  cases l with
  | step v => exact ⟨g _ _ h.1, fun i => g _ _ (h.2 i)⟩
  | _ => exact h
theorem Has.unique {T : Tab (V R)} {l s s'} (h : Has T l s) (h' : Has T l s') : s = s' := by
  cases l with
  | step v => exact Prod.ext (Option.some.inj (h.1.symm.trans h'.1)) (funext fun i => Option.some.inj ((h.2 i).symm.trans (h'.2 i)))
  | _ => exact h.trans h'.symm
theorem read_one (z : Z R) (T : Tab (V R)) : ∀ r ∈ (ro (ν R) z T).support, r.2 z = some r.1 ∧ ∀ y v, T y = some v → r.2 y = some v := by
  intro r hr
  rw [ro_eq, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  refine ⟨by simp, fun y v e => ?_⟩
  by_cases a : y = z
  · subst a; rw [e] at hw; simpa using hw
  · dsimp only; rw [update_of_ne a, e]
theorem read_kits {n : ℕ} (κ : Fin n → Name) (T : Tab (V R)) :
    ∀ r ∈ (lawWith (ro (ν R)) (each n fun i => (look (.kitKeys (κ i)) : Prog (Z R) (V R) (KitKeys R))) T).support,
      (∀ i, r.2 (.inr (.kitKeys (κ i))) = some (r.1 i)) ∧ ∀ y v, T y = some v → r.2 y = some v := by
  induction n generalizing T with
  | zero => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨fun i => i.elim0, fun _ _ e => e⟩
  | succ n ih =>
    intro r hr
    simp only [each, look, mem_lawWith_seq, lawWith_call, mem_lawWith_pure] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    obtain ⟨a₁, a₂⟩ := read_one (.inr (.kitKeys (κ 0))) T a ha
    obtain ⟨b₁, b₂⟩ := ih _ _ b hb
    exact ⟨fun i => Fin.cases (b₂ _ _ a₁) b₁ i, fun y v e => b₂ _ _ (a₂ _ _ e)⟩
theorem has_secrets (l : Label p) (T : Tab (V R)) : ∀ r ∈ (lawWith (ro (ν R)) (secrets l) T).support, Has r.2 l r.1 := by
  intro r hr
  cases l with
  | step v =>
    simp only [secrets, secretsOf, mem_lawWith_seq, mem_lawWith_pure] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    rw [look, lawWith_call] at ha
    obtain ⟨b₁, b₂⟩ := read_kits _ _ b hb
    exact ⟨b₂ _ _ (read_one (.inr (.coinKeys v.list.coin)) T a ha).1, b₁⟩
  | _ => rw [mem_lawWith_pure.1 hr]; rfl

/-! ## What the rules of the board give -/
/-- The last view of a party is on a list that it signs, and the job of a list has the values of a coin and of bits. -/
def Sound (B : Board R) : Prop := (∀ j n v, B.last j n = some v → j ∈ v.list.signers ∧ #v.list.signers = p.T ∧ v.list.items.Nodup) ∧
  ∀ l J, B.bases l = some J → J.Fine l
theorem before_list (v : View p) : (before v).list = v.list := by unfold before; split_ifs <;> rfl
variable {C C'}
theorem Sound.facts {B : Board R} (h : Sound B) {j l J} (ok : B.Allows C (.send j l J)) :
    Sender j l ∧ Ready J l ∧ ∀ M, Sound (B.note M j l J) := by
  cases l with
  | commit a => exact ⟨trivial, trivial, fun _ => h⟩
  | list l =>
    obtain ⟨-, -, -, a, b, -, c, -, -, d, -⟩ := ok
    refine ⟨a, ⟨b, d⟩, fun M => ⟨fun i n v e => ?_, fun l' J' e => ?_⟩⟩
    · by_cases k : i = j ∧ n = l.coin
      · obtain ⟨rfl, rfl⟩ := k
        simp only [Board.note, update_self, Option.some.injEq] at e
        subst e; exact ⟨a, b, c⟩
      · refine h.1 i n v (e ▸ ?_)
        by_cases k' : i = j
        · subst k'; simp only [Board.note, update_self]; rw [update_of_ne fun e => k ⟨rfl, e⟩]
        · simp only [Board.note, update_of_ne k']
    · by_cases k : l' = l
      · subst k
        simp only [Board.note, update_self, Option.some.injEq] at e
        exact e ▸ d
      · exact h.2 l' J' (by simpa only [Board.note, update_of_ne k] using e)
  | step v =>
    obtain ⟨-, -, -, -, a, -, b, c, -⟩ := ok
    have k := h.1 _ _ _ a
    rw [before_list] at k
    refine ⟨k.1, ⟨k.2.1, h.2 _ J.base b, k.2.2, c⟩, fun M => ⟨fun i n w e => ?_, h.2⟩⟩
    by_cases k₀ : i = j ∧ n = v.list.coin
    · obtain ⟨rfl, rfl⟩ := k₀
      simp only [Board.note, update_self, Option.some.injEq] at e
      subst e; exact k
    · refine h.1 i n w (e ▸ ?_)
      by_cases k' : i = j
      · subst k'; simp only [Board.note, update_self]; rw [update_of_ne fun e => k₀ ⟨rfl, e⟩]
      · simp only [Board.note, update_of_ne k']
theorem note_notes (B : Board R) (M j l J) : (B.note M j l J).toNotes = M := by cases l <;> rfl
theorem note_jobs (B : Board R) (M j l J) : (B.note M j l J).jobs = update B.jobs l (some J) := by cases l <;> rfl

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
/-- The invariant after a message. -/
theorem Inv.send {B B' : Board R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' B' T) {j l J}
    (ok : B.Allows C (.send j l J)) {s} (has : Has T l s) (ω : Sym2 p.Party → l.Msg R) :
    Inv C C' (B.note { B.toNotes with who := update B.who l (insert j (B.who l)) } j l J) (fill l ω (pairs j) T')
      (B'.note { B'.toNotes with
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
  rcases x with z | z | ⟨j, l, J⟩ | ⟨j, v, i, k⟩
  · exact quiet h (fun _ _ e => e) (call (R := V R) (.inl z)) id
  · have s : B.set = B'.set := by rw [h.same]
    simp only [few, host, realBoard, padBoard, board, ← h.allows, ← s]
    split_ifs
    · rcases B.set z with _ | v
      · exact quiet h (fun _ _ e => e) (call (R := V R) (.inr (.hash z))) id
      · exact Coupled.pure ⟨rfl, h⟩
    · exact Coupled.pure ⟨rfl, h⟩
  · simp only [few, host, padBoard, board, ← h.allows]
    split_ifs with ok
    swap
    · exact Coupled.pure ⟨rfl, h⟩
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
          pure ((m, ← locked C' J.setting J.values s j l) + (← streams C' J.setting s j l), X) : Prog (Z R) (V R) _) =
          (·, X) <$> covered C' J s j l m := by simp only [covered, map_bind, map_pure]
      rw [← e, bind_pure_comp]
      exact (congrArg (fun q => Coupled _ 1 0 _ (lawWith (ro (ν R)) q U)) (e' _ _)).mpr (quiet (h.send ok has ω) (fun _ _ e => e) _ id)
  · have s : B.jobs = B'.jobs := by rw [h.same]
    simp only [few, host, realBoard, padBoard, board, ← h.allows, ← s]
    split_ifs
    · exact quiet h (fun _ _ e => e) (call (R := V R) (.inr (.kitKeys (position v i).kit))) _
    · exact Coupled.pure ⟨rfl, h⟩

end Pads
open Common Finset in
theorem stepPads : StepPads := fun p R C C' ε D hp hR hC hf => by
  rw [Pads.pr_run, Pads.pr_run]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  refine (((Pads.under_split _ _).trans (MoulinCores.Blur.run (Pads.blur_few C C') _ _)).trans
    ((Pads.few_sim hp hR hC hf).under ?_)) Prop D ind ind_le_one
  exact ⟨rfl, ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, fun _ => rfl, fun _ _ e => (e rfl).elim, fun _ _ e => by cases e⟩

end MoulinTables.Wire
