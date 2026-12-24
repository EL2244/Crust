import MoulinTables.Proof.Two.Wire.Locks.Tables.Unlock

/-! # Tables, bundles and the rows of the garbler apart may be drawn ahead and set late -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Tables
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur coupled_binds coupled_seq coupled_maps)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {S : Side R} {K K' : Cells R} {Φ : Name → Option (Fixed R)} {ε : ℝ}

/-- The key is shown by the answer at position `i`. -/
def ShownAt (J : Job R) (v : View p) (i : Fin 16) : Key p → Prop := Key.Shown (R := R) (attemptAt v i) (residues (J.number v i)) (J.answer v i).isSome
theorem unlock_list (F : Fine (R := R) C C' ε) {σ₀} (h : Pair C C' ω Φ σ₀ K K') (J : Job R) (v : View p) (l : List (Fin 16)) (M : Notes R) (σ : Sets R)
    (hA : ∀ i, ∀ y ∈ M.answers v i, y = (J.number v i, J.answer v i) ∧ Φ (attemptAt v i) = some (J.fixes (attemptAt v i))) :
    ∃ N σ', Gives ω S K (l.foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlockO C C' before' J.setting v i z.1 z.2 M) M) N ∧
      Gives ω S K' (l.foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlockO C C' after' J.setting v i z.1 z.2 M) (withSet M σ)) (withSet N σ') ∧
      (N.answers = M.answers ∧ N.who = M.who ∧ N.set = M.set) ∧
      (∀ z, ∀ y ∈ σ' z, y ∈ σ z ∨ Good C C' ω K (fun c => ∃ i, M.answers v i ≠ none ∧ ShownAt J v i c) z y) ∧ (∀ z, σ z ≠ none → σ' z ≠ none) ∧
      ∀ i ∈ l, M.answers v i ≠ none → ∀ y, Settable R C' y → ShownAt J v i (keyOf y) → σ' (pt C C' ω y) ≠ none := by
  induction l generalizing M σ with
  | nil => exact ⟨M, σ, rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ _ => .inl, fun _ => id, nofun⟩
  | cons i l ih =>
    simp only [List.foldlM_cons]
    rcases e : M.answers v i with _ | y
    · obtain ⟨N, σ', a, b, c, d, f, g⟩ := ih M σ hA
      refine ⟨N, σ', Gives.seq (a := M) rfl a, Gives.seq (a := withSet M σ) ?_ b, c, d, f, fun k m n => ?_⟩
      · rw [show (withSet M σ).answers v i = none from e]; rfl
      · exact g k ((List.mem_cons.1 m).resolve_left fun x => n (x ▸ e)) n
    · obtain ⟨rfl, hF⟩ := hA i y e
      obtain ⟨M', u, x, s⟩ := unlock_after (S := S) F h J v i hF (withSet M σ)
      have q : ∀ M : Notes R, let N := passing (attemptAt v i) (J.answer v i) M; N.answers = M.answers ∧ N.who = M.who ∧ N.set = M.set := fun M => by
        cases J.answer v i <;> exact ⟨rfl, rfl, rfl⟩
      have w : passing (attemptAt v i) (J.answer v i) M' = withSet (passing (attemptAt v i) (J.answer v i) M) M'.set := by
        rw [x.rest]; cases J.answer v i <;> rfl
      obtain ⟨N, σ', a, b, c, d, f, g⟩ := ih (passing (attemptAt v i) (J.answer v i) M) M'.set (by rw [(q M).1]; exact hA)
      rw [(q M).1] at c d g
      refine ⟨N, σ', (unlock_before ..).seq a, Gives.seq (a := _) ?_ b, ⟨c.1, c.2.1.trans (q M).2.1, c.2.2.trans (q M).2.2⟩, fun z y hy => ?_,
        fun z hz => f z (x.stay z hz), fun k m n y hy t => ?_⟩
      · rw [show (withSet M σ).answers v i = some _ from e, ← w]; exact u
      · refine (d z y hy).elim (fun hy => (x.new z y hy).imp_right fun c => ⟨c.1, i, by rw [e]; nofun, c.2⟩) .inr
      · rcases List.mem_cons.1 m with rfl | m
        exacts [f _ (s y hy t), g k m n y hy t]

/-- The attempts that a label reads. -/
def readList : Label p → List Name | .commit a => [a] | .list l => l.positions.map (·.attempt) | .step v => v.list.positions.map (·.attempt)
theorem mem_readList {l : Label p} {a : Name} : a ∈ readList l ↔ l.Reads a := by cases l <;> simp [readList, Label.Reads]
theorem naming_named (S : Side R) (J : Job R) (l : Label p) :
    (S.naming J l).opened = S.opened ∧ (S.naming J l).log = S.log ∧ ∀ a, (S.naming J l).named a ≠ none ↔ S.named a ≠ none ∨ l.Reads a := by
  have one (S : Side R) (b m a) : (S.name b m).named a ≠ none ↔ S.named a ≠ none ∨ a = b := by
    by_cases c : a = b
    · subst c; simp [Side.name]
    · simp [Side.name, update_of_ne c, c]
  have key (L : List Position) (S : Side R) : let S' := L.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S
      S'.opened = S.opened ∧ S'.log = S.log ∧ ∀ a, S'.named a ≠ none ↔ S.named a ≠ none ∨ ∃ x ∈ L, x.attempt = a := by
    induction L generalizing S with
    | nil => simp
    | cons x L ih =>
      obtain ⟨a, b, c⟩ := ih (S.name x.attempt (J.setting.named (.attempt x.attempt)))
      exact ⟨a, b, fun n => by rw [List.foldl_cons, c, one]; simp [or_assoc, eq_comm]⟩
  cases l
  exacts [⟨rfl, rfl, one _ _ _⟩, key _ S, key _ S]
theorem knows_mono {S S' : Side R} (h : ∀ a, S.named a ≠ none → S'.named a ≠ none) {c : Key p} (k : S.Knows c) : S'.Knows c := by
  cases c <;> first | trivial | exact h _ k
theorem note_fixed (B : Board R) (M j l J) : (B.note C M j l J).fixed = fun a => if l.Reads a then some (J.fixes a) else B.fixed a := by
  cases l <;> rfl

def onSet (B : Board R) (σ : Sets R) : Board R := { B with toNotes := withSet B.toNotes σ }
variable (C C' ω) in
def Rel (s t : (Board R × Side R) × Cells R) : Prop := ∃ σ, t.1 = (onSet s.1.1 σ, s.1.2) ∧ (s.1.1.set = fun _ => none) ∧
  Pair C C' ω s.1.1.fixed σ s.2 t.2 ∧ Keys C C' ω s.1.1.fixed σ s.1.2
theorem couple_send (F : Fine (R := R) C C' ε) {B : Board R} {σ j l J} (a : B.Allows C (.send j l J)) (z : B.set = fun _ => none)
    (h : Pair C C' ω (fun a => if l.Reads a then some (J.fixes a) else B.fixed a) σ K K') (k : Keys C C' ω B.fixed σ S) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel C C' ω (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (lawWith (ro Slot.law) (sendC C C' ω before' j l J B S) K)
      (lawWith (ro Slot.law) (sendC C C' ω after' j l J (onSet B σ) S) K') := by
  obtain ⟨o₁, -, o₂⟩ := naming_named S J l
  have k₁ : Keys C C' ω (fun a => if l.Reads a then some (J.fixes a) else B.fixed a) σ (S.naming J l) :=
    ⟨fun z e => o₁ ▸ k.opened z e, fun y s e => k.set y s (o₁ ▸ e), fun b e => by
      split_ifs with c; exacts [nofun, k.named b (((o₂ b).1 e).resolve_right c)],
      fun c e => knows_mono (fun b x => (o₂ b).2 (.inl x)) (k.knows c (o₁ ▸ e))⟩
  have op' : opening C J (onSet B σ).toNotes j l = withSet (opening C J B.toNotes j l) σ := by cases l <;> rfl
  simp only [sendC, op', lawWith_seq, lawWith_sample, PMF.bind_map, comp_def]
  refine coupled_binds _ fun u _ => coupled_binds _ fun w _ => ?_
  rw [show terms C C' ω after' J (withSet (opening C J B.toNotes j l) σ) j l u = terms C C' ω before' J (opening C J B.toNotes j l) j l u from rfl]
  generalize terms C C' ω before' J (opening C J B.toNotes j l) j l u = m
  refine coupled_seq (couple_dress h J w j l m fun b e => if_pos (by rw [e]; rfl)) ?_
  rintro ⟨r, T⟩ ⟨_, T'⟩ ⟨rfl, h⟩
  dsimp only at h ⊢
  cases l with
  | commit b | list b =>
    simp only [unlocks, via_pure, lawWith_pure, PMF.pure_bind]
    exact Coupled.pure ⟨rfl, σ, rfl, z, h, k₁⟩
  | step v =>
    have fits : v.steps.sum ≤ v.list.positions.length := a.2.2.2.2.2.2.2.2.2.1
    have ans (i) (y) (e : y ∈ (noted (opening C J B.toNotes j (.step v)) j (.step v) m r.2).answers v i) :
        y = (J.number v i, J.answer v i) ∧ J.Opens C B.toNotes j v i := by
      simp only [noted, opening, Job.answered, update_self] at e
      split_ifs at e with c
      exacts [⟨(Option.some.inj e).symm, c⟩, nomatch e]
    have reads {i} (c : J.Opens C B.toNotes j v i) : (Label.step v).Reads (attemptAt v i) := by
      have lt : i < v.list.positions.length := c.1.2.trans_le fits
      exact ⟨v.list.positions[i], List.getElem_mem lt, by simp [attemptAt, List.getD, lt]⟩
    obtain ⟨N, σ', g₁, g₂, ⟨e₁, e₂, e₃⟩, new, stay, all⟩ := unlock_list (S := S.naming J (.step v)) F h J v (List.finRange 16) _ σ
      fun i y e => ⟨(ans i y e).1, if_pos (reads (ans i y e).2)⟩
    have n' : noted (withSet (opening C J B.toNotes j (.step v)) σ) j (.step v) m r.2 =
      withSet (noted (opening C J B.toNotes j (.step v)) j (.step v) m r.2) σ := rfl
    simp only [unlocks, n']
    rw [g₁, g₂, PMF.pure_bind, PMF.pure_bind]
    have some' {i} (n : (noted (opening C J B.toNotes j (.step v)) j (.step v) m r.2).answers v i ≠ none) :
        (J.number v i, J.answer v i) ∈ N.answers v i ∧ J.Opens C B.toNotes j v i := by
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 n
      obtain ⟨rfl, c⟩ := ans i y e
      exact ⟨by rw [e₁]; exact e, c⟩
    refine Coupled.pure ⟨rfl, σ', rfl, e₃.trans z, ⟨h.same, h.new, h.tied, fun x y e => (new x y e).elim (h.value x y) (·.1)⟩, ?_⟩
    show Keys C C' ω (fun a => if (Label.step v).Reads a then some (J.fixes a) else B.fixed a) σ' ((S.naming J (.step v)).closing C J N (.step v))
    have last {i} (c : J.Opens C B.toNotes j v i) : v.list.signers \ C ⊆ N.who (.step v) := fun x hx => by
      rw [e₂]
      show x ∈ update B.who (.step v) (insert j (B.who (.step v))) (.step v)
      rw [update_self, mem_insert, or_iff_not_imp_left]
      exact fun n => c.2.1 (mem_erase.2 ⟨n, hx⟩)
    have old {x} (e : σ' x ≠ none) : σ x ≠ none ∨ ∃ i, (noted (opening C J B.toNotes j (.step v)) j (.step v) m r.2).answers v i ≠ none ∧
        ShownAt J v i (keyOf (spotOf x)) := by
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
      exact (new x y e).imp (fun c => by rw [show σ x = some y from c]; nofun) (·.2)
    simp only [Side.closing]
    split_ifs with c
    · refine ⟨fun x e => ?_, fun y s e => ?_, k₁.named, fun x e => e.elim (k₁.knows x) (·.2)⟩
      · refine (old e).imp (k₁.opened x) ?_
        rintro ⟨i, n, s⟩
        refine ⟨.inr ⟨i, _, (some' n).1, s⟩, ?_⟩
        have := (o₂ _).2 (.inr (reads (some' n).2))
        generalize keyOf (spotOf x) = q at s
        cases q with
        | gate => exact True.intro
        | seed b | tie b | label b | exit b | turn b => obtain rfl : b = attemptAt v i := s.1; exact this
      · rcases e with e | ⟨⟨_, _, e, _⟩ | ⟨i, x, e, t⟩, -⟩
        · exact stay _ (k₁.set y s e)
        · cases y <;> first | exact s.elim | cases e
        · rw [e₁] at e
          obtain ⟨rfl, -⟩ := ans i x e
          exact all i (List.mem_finRange i) (by rw [show _ = some _ from e]; nofun) y s t
    · exact ⟨fun x e => (old e).elim (k₁.opened x) fun ⟨i, n, _⟩ => (c (last (some' n).2)).elim, fun y s e => stay _ (k₁.set y s e), k₁.named, k₁.knows⟩

variable (C) in
/-- Before a message, all cells of the garblers of its attempts are read. -/
def touch (x : Post R) (B : Board R) : Code R Unit := match x with
  | .send _ l _ => if B.Allows C x ∧ ¬ B.broken then grabs (readList l) else pure ()
  | _ => pure ()
variable (C C' ω) in
def eager (g : Stage) (x : Post R) (s : Board R × Side R) : Code R (x.Reply × Board R × Side R) := touch C x s.1 >>= fun _ => full C C' ω g x s
theorem eager_sim (F : Fine (R := R) C C' ε) :
    MoulinCores.Sim (Rel C C' ω) (under (ro Slot.law) (eager C C' ω before')) (under (ro Slot.law) (eager C C' ω after')) := by
  rintro x ⟨⟨B, S⟩, K⟩ ⟨_, K'⟩ ⟨σ, rfl, z, h, k⟩
  refine Coupled.map ?_
  dsimp only at z h k ⊢
  have same : (onSet B σ).Allows C x ∧ ¬ (onSet B σ).broken ↔ B.Allows C x ∧ ¬ B.broken := by cases x <;> rfl
  by_cases a : B.Allows C x ∧ ¬ B.broken
  swap
  · have t (B : Board R) (a : ¬ (B.Allows C x ∧ ¬ B.broken)) : touch C x B = pure () := by cases x <;> first | rfl | exact if_neg a
    simp only [eager, t B a, t _ (same.not.2 a), pure_bind, full_refuse a, full_refuse (same.not.2 a)]
    exact Coupled.pure ⟨rfl, σ, rfl, z, h, k⟩
  cases x with
  | hash y =>
    simp only [eager, touch, pure_bind, full_hash a.2, full_hash (B := onSet B σ) a.2, z, Option.elim_none, lawWith_map]
    have e : ((onSet B σ).set y).elim ((fun r => (r.1, onSet B σ, r.2)) <$> hashC C C' ω y S) (fun v => pure (v, onSet B σ, S)) =
        (fun r => (r.1, onSet B σ, r.2)) <$> (σ y).elim (hashC C C' ω y S) fun v => pure (v, S) := by
      show (σ y).elim _ _ = _
      cases σ y <;> rfl
    rw [e, lawWith_map]
    exact Coupled.map ((couple_hash h k y).mono (fun r r' c => ⟨by rw [c.1], σ, by rw [c.1], z, c.2.1, c.2.2⟩) le_rfl le_rfl)
  | «show» j b q =>
    simp only [eager, touch, pure_bind, full_show a, full_show (same.2 a)]
    refine Coupled.pure ?_
    split_ifs
    · exact ⟨rfl, σ, rfl, z, h, k⟩
    · refine ⟨by simp, σ, rfl, z, h, ?_⟩
      simp only [testC]
      split_ifs <;> exact ⟨k.opened, k.set, k.named, k.knows⟩
  | send j l J =>
    simp only [eager, touch, if_pos a, if_pos (same.2 a), full_send a, full_send (same.2 a), lawWith_seq]
    refine coupled_seq (h.grabs J _ fun b m => a.1.2.2.2.2.1 b (mem_readList.1 m)) fun r r' c => ?_
    simp only [mem_readList] at c
    exact couple_send F a.1 z c k

theorem movesTables : Moves ⟨false, false, false⟩ ⟨true, false, false⟩ := moves_of fun p R C C' ε ω F => by
  have blur (g : Stage) := Rig.le_of_blur (C' := C') (ω := ω) (rig C C' ω g) (eager C C' ω g) fun x s => (Blur.drop _ _).symm
  refine (blur _).1.trans (Rig.Le.trans ?_ (blur _).2)
  refine Rig.le_of_sim (eager_sim F) ⟨fun _ => none, rfl, rfl, ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, nofun, nofun⟩,
    fun _ e => (e rfl).elim, nofun, fun _ e => (e rfl).elim, nofun⟩ ?_
  rintro ⟨⟨B, S⟩, K⟩ ⟨_, K'⟩ ⟨σ, rfl, -⟩
  exact ⟨id, rfl⟩

end MoulinTables.Two.Wire.Locks.Tables
