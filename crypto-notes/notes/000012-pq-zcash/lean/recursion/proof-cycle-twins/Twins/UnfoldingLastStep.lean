import Twins.JudgeOffEvents
import Twins.SetUpBudget
/-! The unfolding theorem with the last-step event. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D E D0 : L T} {k q n Q : ℕ} {I : T.Id → Prop}
/-- the judge never conceded or ran too deep, and each object that it passed unfolds from then on -/
def Upheld (S : Sys T) (D0 : L T) (r : Option (Option (List (L T × Node T)))) (E : L T) : Prop :=
  ∃ l, r = some (some l) ∧ (∀ y ∈ l, D0 <:+ y.1 ∧ y.1 <:+ E) ∧ S.AlwaysLast (fun D u => ∃ G, (G, u) ∈ l ∧ G <:+ D) D0 E
theorem upheld (H : S.SoundL) (hk : S.Adds k) {W : World T} (w : W.Bound q n) (K : S.Keys D0) :
    S.Upto S.EvLast (W.court S (D0, []) []) D0 (S.size D0 + q + n * (k + 1)) ∧
    ∀ r E, Ends (W.court S (D0, []) []) D0 r E → Free S.EvLast E → S.Upheld D0 r E := by
  have c := fun r E x => court_ok (M := []) (l := []) (r := r) (E := E) H hk w K List.suffix_rfl (fun _ => ⟨nofun, nofun⟩) x
  refine ⟨fun r E x => (c r E x).1, fun r E x f => ?_⟩
  obtain ⟨l, e, g⟩ := (c r E x).2 f
  exact ⟨l, e, fun y m => ⟨(g y m).1, (g y m).2.1⟩, .of H.toBase K f fun D u _ h _ ⟨G, m, s⟩ =>
    (g _ m).2.2.later H.toBase (K.mono (h.suffix s) (g _ m).1) h s⟩
theorem descG (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) : S.Desc D (S.AccG D) := fun u x => by
  obtain ⟨W, z, f, c⟩ := x.step H k h
  obtain ⟨o, a⟩ := x.1
  obtain ⟨⟨y, y1, y2⟩, t⟩ := f.out h List.suffix_rfl
  exact ⟨o, W, a.1, f.tab, (stepL H k h a f.tab y1 y2 t).1, fun y m => ⟨(c y m).1, fun w z' p q =>
    f.node.uniq q ▸ ((c y m).2 w p).2⟩⟩
theorem yieldsG (H : S.Base) : S.Yields S.AccG S.EvLast :=
  ⟨fun _ _ _ e => .inl (.inl e), fun D u n k h a l => a.ind H k h (mo := fun n u => ∃ t ∈ S.dt D n u, S.Der (get D) t)
    (fun _ _ _ z f c => let ⟨_, _, va, _, ho⟩ := f.valid
      der_node f.tab va (f.out h List.suffix_rfl).2 ho.allow (fun c m => (ho.kid c m).1)
        (run_mono (h.get_mono (upto_suffix D z)) f.app) c) l⟩
variable [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a : ℕ}
  {α β : Type} {P : P T α}
theorem ex_le_pr {G : Option α → L T → Prop} {F : L T → Prop} (h : ∀ r E, Ends P D r E → F E → G r E) :
    ex (fun r E => if G r E then 0 else 1) P D ≤ pr P D fun E => ¬ F E :=
  ex_mono fun r E x => by
    by_cases c : F E
    · simp [c, h r E x c]
    · simp only [c, not_false_eq_true, ite_true]; split_ifs <;> norm_num
/-- **Unfolding for the judge**: q own calls, n hearings. -/
theorem judge_unfold (H : S.SoundL) (R : S.RareRows fam p ε t εf a) (K : S.Keys D0) (f : Free S.EvLast D0) (hk : S.Adds k)
    {W : World T} (w : W.Bound q n) (hQ : Q = S.size D0 + q + n * (k + 1)) :
    ex (fun r E => if S.Upheld D0 r E then 0 else 1) (W.court S (D0, []) []) D0 ≤ kapRows p ε t εf a Q + Q * p :=
  (ex_le_pr (upheld H hk w K).2).trans (eventLast_le R f (hQ ▸ (upheld H hk w K).1))
/-- the same end for any caller, with the judge's tests as a condition on the log -/
theorem judge_unfold_log (H : S.SoundL) (R : S.RareRows fam p ε t εf a) (K : S.Keys D0) (f : Free S.EvLast D0) (s : S.Upto S.EvLast P D0 Q) :
    pr P D0 (fun E => ¬ S.AlwaysLast S.AccL D0 E) ≤ kapRows p ε t εf a Q + Q * p :=
  (pr_mono fun _ _ _ n g => n (.of H.toBase K g fun _ _ k h _ x => x.accG H k (freeLast h))).trans (eventLast_le R f s)
/-- **Unfolding for objects that TV accepts**, any caller. -/
theorem twin_unfold (H : S.SoundBoth b) (R : S.RareRows fam p ε t εf a) (K : S.Keys D0) (f : Free S.EvLast D0) (s : S.Upto S.EvLast P D0 Q) :
    pr P D0 (fun E => ¬ S.AlwaysLast (S.AccBoth b) D0 E) ≤ kapRows p ε t εf a Q + Q * p :=
  (pr_mono fun _ _ _ n g => n (alwaysLast H K g)).trans (eventLast_le R f s)
theorem twinLast (H : S.SoundBoth b) (R : S.RareRows fam p ε t εf a) : S.Twin (S.AccBoth b) S.EvLast Q (kapRows p ε t εf a Q + Q * p) :=
  ⟨⟨(yieldsG H.toBase).1, fun D u n k h x => (yieldsG H.toBase).2 D u n k h (x.accG H k (freeLast h))⟩,
    fun _ _ _ k h x => (descG H.toBase k h).graph k (freeClash (freeLast h)) fun u m => (x u m).accG H k (freeLast h),
    fun _ _ _ i ⟨M, Rs, M', x, y⟩ => ⟨M, Rs, M', x.mono i, run_mono i y⟩, fun _ _ _ f s =>
    (pr_mono fun r E x n g => n ⟨g, s r E x E List.suffix_rfl (g.suffix (List.tail_suffix E))⟩).trans (eventLast_le R f s)⟩
/-- **Event bound** with set-up; the last term is δ_K. g is any loss that needs an event. -/
theorem setupLast {su : Sys.P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (R : ∀ D, (Sig D).RareRows fam p ε t εf a)
    (A : L T → Sys.P T β) (g : L T → ℝ) (g1 : ∀ D, g D ≤ 1) (h : ∀ r D, Ends su [] r D → (Sig D).Keys D →
      (Sig D).Upto (Sig D).EvLast (A D) D Q ∧ g D ≤ pr (A D) D fun E => ¬ Free (Sig D).EvLast E) :
    ex (fun _ D => g D) su [] ≤ kapRows p ε t εf a Q + Q * p + pr su [] fun D => ¬ (Sig D).Keys D := by
  have p0 := (dens_nonneg _).trans ((R []).dg (Sig []).zero)
  refine le_trans ?_ (add_le_add (add_le_add (budget_setup U R A Q) (ex_const (P := su) (D := []) _).le) le_rfl)
  rw [pr, ← ex_add, ← ex_add]
  refine ex_mono fun r D x => ?_
  by_cases K : (Sig D).Keys D
  · rw [if_neg (not_not.2 K), add_zero]
    obtain ⟨s, l⟩ := h r D x K
    refine l.trans ((pr_mono fun r E e n => Hits.or (ev := (Sig D).EvLast) (fun _ _ _ => id) ((first_event n).imp
      fun D a => ⟨a.1, s r E e D a.1 a.2.1, a.2.2⟩)).trans (pr_or.trans (add_le_add le_rfl (rowLast p0 (R D).ok ?_))))
    have d := x.nodup trivial
    have h := U.plain r D x
    generalize Sig D = S at h
    suffices S.regL D = [] ∧ Free S.LastPair D from this.2
    clear * - d h
    induction D with
    | nil => exact ⟨rfl, trivial⟩
    | cons y D ih =>
      obtain ⟨i, j⟩ := ih d.tail fun z m => h z (List.mem_cons_of_mem _ m)
      exact ⟨by simp [regL, i, endTab, h y List.mem_cons_self], d.1, by simp [LastPair, i], j⟩
  · rw [if_pos K]
    exact (g1 D).trans (le_add_of_nonneg_left (add_nonneg pr_nonneg (by positivity)))
omit [Fintype T.V] [Nonempty T.V] in
theorem Upto.le {ev} {Q'} (h : S.Upto ev P D Q) (l : Q ≤ Q') : S.Upto ev P D Q' := fun r E x G s f => (h r E x G s f).trans l
/-- **Unfolding for the judge** with set-up. -/
theorem judge_unfold_setup {su : Sys.P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (A : L T → World T) {s0 : ℕ}
    (hyp : ∀ D, (Sig D).SoundL ∧ (Sig D).RareRows fam p ε t εf a ∧ (Sig D).Adds k ∧ (A D).Bound q n)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).size D ≤ s0) (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => ex (fun r E => if (Sig D0).Upheld D0 r E then 0 else 1) ((A D0).court (Sig D0) (D0, []) []) D0) su [] ≤
      kapRows p ε t εf a Q + Q * p + pr su [] fun D => ¬ (Sig D).Keys D :=
  setupLast U (fun D => (hyp D).2.1) _ _ (fun _ => ex_le fun _ _ _ => by split_ifs <;> norm_num) fun r D x K =>
    let ⟨H, _, hk, w⟩ := hyp D
    ⟨(upheld H hk w K).1.le (by have := h0 r D x; omega), ex_le_pr (upheld H hk w K).2⟩
/-- **Unfolding for objects that TV accepts** with set-up; runs of TV, on ids in I, keep a memo. -/
theorem twin_unfold_setup {su : Sys.P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (bd : L T → Com T) (A : L T → WorldMemo T) {s0 : ℕ}
    (hyp : ∀ D, (Sig D).SoundBoth (bd D) ∧ (Sig D).RareRows fam p ε t εf a ∧ (Sig D).AddsOn I k ∧ (A D).Bound q n ∧ (A D).Ids I)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).size D ≤ s0) (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => pr ((A D0).prog (Sig D0) (bd D0) ∅) D0 fun E => ¬ (Sig D0).AlwaysLast ((Sig D0).AccBoth (bd D0)) D0 E) su [] ≤
      kapRows p ε t εf a Q + Q * p + pr su [] fun D => ¬ (Sig D).Keys D :=
  setupLast U (fun D => (hyp D).2.1) _ _ (fun _ => pr_le_one) fun r D x K =>
    let ⟨H, _, hk, w, i⟩ := hyp D
    ⟨(uptoLast H hk w i K).le (by have := h0 r D x; omega), pr_mono fun _ _ _ n g => n (alwaysLast H K g)⟩
/-- the same when runs of TV are interleaved at will -/
theorem twin_unfold_mix {su : Sys.P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (bd : L T → Com T) (A : L T → WorldInterleaved T) {s0 : ℕ}
    (hyp : ∀ D, (Sig D).SoundBoth (bd D) ∧ (Sig D).RareRows fam p ε t εf a ∧ (∀ u, Len ((Sig D).ver (Sig D).reg u) k) ∧
      (A D).Bound q n) (h0 : ∀ r D, Ends su [] r D → (Sig D).size D ≤ s0) (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => pr ((A D0).prog (Sig D0) (bd D0) []) D0 fun E => ¬ (Sig D0).AlwaysLast ((Sig D0).AccBoth (bd D0)) D0 E) su [] ≤
      kapRows p ε t εf a Q + Q * p + pr su [] fun D => ¬ (Sig D).Keys D :=
  setupLast U (fun D => (hyp D).2.1) _ _ (fun _ => pr_le_one) fun r D x K =>
    let ⟨H, _, hk, w⟩ := hyp D
    ⟨(uptoLast_mix H hk w K).le (by have := h0 r D x; omega), pr_mono fun _ _ _ n g => n (alwaysLast H K g)⟩
end LazyTwins.Sys
