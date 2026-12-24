import LowerBounds.Rounds.Statement.Answers
import LowerBounds.Rounds.Proof.Network
/-! The omitted query with answers: a run in which each party reads a row of its own. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

section Mixed
variable {L L' W Y O O' : Type} (ρ : L → W → Y)

/-- The result of a run in which a query with tag `l` reads the row `ρ l`. -/
def mrun : Tree L W Y O → O
  | .ret o => o
  | .ask l x k => mrun (k (ρ l x))
/-- Its queries. -/
def mtr : Tree L W Y O → List (W × L)
  | .ret _ => []
  | .ask l x k => (x, l) :: mtr (k (ρ l x))

theorem mrun_bind (P : Tree L W Y O) (f : O → Tree L W Y O') : mrun ρ (P.bind f) = mrun ρ (f (mrun ρ P)) := by
  induction P with
  | ret o => rfl
  | ask l x k ih => exact ih _
theorem mtr_bind (P : Tree L W Y O) (f : O → Tree L W Y O') : mtr ρ (P.bind f) = mtr ρ P ++ mtr ρ (f (mrun ρ P)) := by
  induction P with
  | ret o => rfl
  | ask l x k ih => simp [Tree.bind, mtr, mrun, ih]
theorem mrun_map (f : O → O') (P : Tree L W Y O) : mrun ρ (P.map f) = f (mrun ρ P) := by
  simp [Oracle.Tree.map, mrun_bind, mrun]
theorem mtr_map (f : O → O') (P : Tree L W Y O) : mtr ρ (P.map f) = mtr ρ P := by
  simp [Oracle.Tree.map, mtr_bind, mtr]
theorem mrun_tag (l : L) (P : Tree L' W Y O) : mrun ρ (P.relabel (fun _ => l) id) = P.run (ρ l) := by
  induction P with
  | ret o => rfl
  | ask l' x k ih => exact ih _
theorem mtr_tag (l : L) (P : Tree L' W Y O) :
    mtr ρ (P.relabel (fun _ => l) id) = (P.tr (ρ l)).map fun e => (e.1, l) := by
  induction P with
  | ret o => rfl
  | ask l' x k ih => simp [Tree.relabel, mtr, Tree.tr, ih]
theorem mrun_all : ∀ (n : ℕ) (f : Fin n → Tree L W Y O), mrun ρ (Tree.all n f) = fun i => mrun ρ (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    rw [Tree.all, mrun_bind, mrun_map, mrun_all n]
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i
theorem mtr_all : ∀ (n : ℕ) (f : Fin n → Tree L W Y O), mtr ρ (Tree.all n f) = (List.ofFn fun i => mtr ρ (f i)).flatten
  | 0, _ => rfl
  | n + 1, f => by rw [Tree.all, mtr_bind, mtr_map, mtr_all n, List.ofFn_succ, List.flatten_cons]

variable (hon : L → Prop) (R : W → Y) (w : W) (y : Y)
/-- Honest parties read `y` at `w`, and corrupt ones the value of `R`. -/
def split : L → W → Y := fun l => if hon l then update R w y else R

theorem pinned_split : ∀ P : Tree L W Y O, pinned hon (update R w y) w (R w) P = mrun (split hon R w y) P
  | .ret _ => rfl
  | .ask l x k => by
    have : (if ¬hon l ∧ x = w then R w else update R w y x) = split hon R w y l x := by
      by_cases hl : hon l <;> by_cases hx : x = w <;> simp [split, hl, hx]
    rw [pinned, this, mrun]
    exact pinned_split _

theorem redirect_split (R' : W → Y) (hw : R' w = R w) : ∀ (P : Tree L W Y O) (q : ℕ),
    (mtr (split hon R w y) P).countP (fun e => ¬hon e.2) ≤ q →
    ∃ t ≤ q, redirect hon (update R w y) R' t P = mrun (split hon R w y) P
  | .ret _, _, _ => ⟨0, Nat.zero_le _, rfl⟩
  | .ask l x k, q, hq => by
    by_cases hl : hon l
    · have e : split hon R w y l x = update R w y x := by simp [split, hl]
      obtain ⟨t, ht, H⟩ := redirect_split R' hw (k (update R w y x)) q (by simpa [mtr, hl, e] using hq)
      refine ⟨t, ht, ?_⟩
      cases t <;> simp only [redirect, if_pos hl, mrun, e] <;> exact H
    · have e : split hon R w y l x = R x := by simp [split, hl]
      by_cases hx : x = w
      · subst hx
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [redirect, if_neg hl, hw, mrun, e]
        exact pinned_split hon R x y _
      · have hq' : (mtr (split hon R w y) (k (R x))).countP (fun e => ¬hon e.2) + 1 ≤ q := by
          simpa [mtr, hl, e] using hq
        obtain ⟨t, ht, H⟩ := redirect_split R' hw (k (R x)) (q - 1) (by omega)
        refine ⟨t + 1, by omega, ?_⟩
        simp only [redirect, if_neg hl, update_of_ne hx, mrun, e]
        exact H
end Mixed

/-- The exchange of two rows at one point, for any event under which the split run equals the true run. -/
theorem omitted_split {L W Y C Z : Type} [Fintype W] [Fintype Y] [Nonempty Y] (F : Format W Y C Z) (hon : L → Prop)
    (P : Tree L W Y (Option (Y × Z))) (q : ℕ) (E : (W → Y) → W → Prop)
    (hE : ∀ R w y, E R w → mrun (split hon R w y) P = P.run R ∧
      (mtr (split hon R w y) P).countP (fun e => ¬hon e.2) ≤ q) :
    pr (fun R : W → Y => ∃ w, F.Lands R (P.run R) w ∧ E R w) ≤
      ∑ t ∈ range (q + 1), pr fun x : (W → Y) × (W → Y) => F.Valid x.2 (redirect hon x.1 x.2 t P) := by
  let sw : W → (W → Y) × (W → Y) → (W → Y) × (W → Y) := fun w x => (update x.1 w (x.2 w), update x.2 w (x.1 w))
  have hsw : ∀ w, Involutive (sw w) := fun w x => by simp [sw]
  let Win : ℕ → W → (W → Y) × (W → Y) → Prop := fun t w x => F.Lands x.2 (redirect hon x.1 x.2 t P) w
  calc pr (fun R : W → Y => ∃ w, F.Lands R (P.run R) w ∧ E R w)
      = pr (fun x : (W → Y) × (W → Y) => ∃ w, F.Lands x.1 (P.run x.1) w ∧ E x.1 w) := by
        rw [pr_eq, pr_eq]
        exact (avg_fst (β := W → Y) fun R => ind (∃ w, F.Lands R (P.run R) w ∧ E R w)).symm
    _ ≤ pr (fun x => ∃ t ∈ range (q + 1), ∃ w ∈ (univ : Finset W), Win t w (sw w x)) := by
        refine pr_mono ?_
        rintro ⟨R, R'⟩ ⟨w, ⟨z, ho, hc⟩, hh⟩
        obtain ⟨h1, h2⟩ := hE R w (R' w) hh
        obtain ⟨t, ht, H⟩ := redirect_split hon R w (R' w) (update R' w (R w)) (update_self ..) P q h2
        refine ⟨t, mem_range.2 (by omega), w, mem_univ _, z, ?_, ?_⟩
        · simp only [sw, update_self]
          rw [H, h1]; exact ho
        · simpa only [sw, update_self] using hc
    _ ≤ ∑ t ∈ range (q + 1), ∑ w, pr (fun x => Win t w (sw w x)) :=
        (pr_exists_le _ _).trans (sum_le_sum fun t _ => pr_exists_le _ _)
    _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        have : ∀ w, pr (fun x => Win t w (sw w x)) = avg fun x => ind (Win t w x) := fun w => by
          rw [pr_eq]; exact avg_bij (hsw w).bijective fun x => ind (Win t w x)
        simp only [this]
        rw [← avg_sum, pr_eq]
        exact avg_mono fun x => sum_ind_le _ _ (fun w _ h => ⟨w, h⟩) fun w _ w' _ h h' => h.unique h'

theorem countP_flatten_congr {α : Type} (p : α → Bool) : ∀ {k : ℕ} {f g : Fin k → List α},
    (∀ i, (f i).countP p = (g i).countP p) → (List.ofFn f).flatten.countP p = (List.ofFn g).flatten.countP p
  | 0, _, _, _ => by simp
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, List.countP_append, List.countP_append,
      h 0, countP_flatten_congr p fun i => h i.succ]

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z) (μ : M)
  (A : ℕ → Fin n → Prop) (st : Fin n → St) (R : W → Y) (F : Fin n → Prop) (w : W) (y : Y)

/-- If no honest host answers `w`, the links deliver in the split run what they deliver in the true run, and corrupt hosts
see no change. -/
theorem split_agree (T : ℕ) (hno : ∀ h, F h → ¬N.Answers μ A st T R h w) : ∀ r ≤ T,
    ((mrun (split F R w y) (N.upTo μ A st r)).st =
        (fun h => if F h then N.alone μ A st R (update R w y) h r else (N.cfg μ R A st r).st h) ∧
      (mrun (split F R w y) (N.upTo μ A st r)).awake = (N.cfg μ R A st r).awake ∧
      ∀ h, N.inbox (mrun (split F R w y) (N.upTo μ A st r)) h = N.inbox (N.cfg μ R A st r) h) ∧
    (mtr (split F R w y) (N.upTo μ A st r)).countP (fun e => ¬F e.2) =
      ((N.upTo μ A st r).tr R).countP (fun e => ¬F e.2)
  | 0, _ => ⟨⟨by simp [upTo, mrun, cfg, Tree.run, alone], rfl, fun _ => rfl⟩, rfl⟩
  | r + 1, hr => by
    obtain ⟨⟨e1, ea, hin⟩, e2⟩ := split_agree T hno r (by omega)
    set x := N.cfg μ R A st r with hx
    set x' := mrun (split F R w y) (N.upTo μ A st r) with hx'
    have hwk : ∀ h, N.wakes x' h = N.wakes x h := fun h => by unfold wakes; rw [ea, hin]
    have one : ∀ h, ∃ o, mrun (split F R w y) (if A r h ∧ N.wakes x' h then
        (N.step μ h (x'.st h) (N.inbox x' h)).relabel (fun _ => h) id else .ret (x'.st h, fun _ => none)) =
        (if F h then N.alone μ A st R (update R w y) h (r + 1) else (N.turn μ R A st r h).1, o) ∧
        ∀ b, N.G.Adj h b → o b = (N.turn μ R A st r h).2 b := fun h => by
      rw [hwk, hin, e1]
      by_cases ha : A r h ∧ N.wakes x h
      · rw [if_pos ha, mrun_tag]
        have ha' : A r h ∧ N.wakes ((N.upTo μ A st r).run R) h := ha
        by_cases hF : F h
        · refine ⟨((N.step μ h (N.alone μ A st R (update R w y) h r) (N.inbox x h)).run (update R w y)).2, ?_,
            fun b hb => ?_⟩
          · simp only [split, if_pos hF, alone, if_pos ha']
            rfl
          · by_contra hne
            refine hno h hF ⟨y, r, by omega, ha, b, hb, ?_⟩
            change _ ≠ (N.cfg μ R A st (r + 1)).sent h b
            rw [cfg_succ]; exact hne
        · exact ⟨(N.turn μ R A st r h).2, by simp only [split, if_neg hF, turn, ← hx, if_pos ha], fun _ _ => rfl⟩
      · have ha' : ¬(A r h ∧ N.wakes ((N.upTo μ A st r).run R) h) := ha
        rw [if_neg ha]
        exact ⟨fun _ => none, by simp only [mrun, turn, ← hx, if_neg ha, alone, if_neg ha'],
          fun _ _ => by simp only [turn, ← hx, if_neg ha]⟩
    choose o ho hadj using one
    constructor
    · rw [upTo, mrun_bind, ← hx', tick, mrun_map, mrun_all, cfg_succ]
      simp only [ho]
      refine ⟨trivial, funext hwk, fun h => funext fun a => ?_⟩
      simp only [inbox]
      split_ifs with hb
      · exact hadj a h hb
      · rfl
    · rw [tr_succ, upTo, mtr_bind, ← hx', tick, mtr_map, mtr_all, List.countP_append, List.countP_append, e2]
      congr 1
      refine countP_flatten_congr _ fun h => ?_
      rw [hwk, hin, e1]
      unfold asks
      rw [← hx]
      split_ifs with ha
      · rw [mtr_tag]
        by_cases hF : F h
        · simp [List.countP_map, comp_def, hF]
        · simp only [split, if_neg hF]
      · rfl

/-- An answer at a tick carries over to a run in which the same hosts act before that tick. -/
theorem answers_mono {A : ℕ → Fin n → Prop} {h : Fin n} {T : ℕ} (H : N.Answers μ A st T R h w) :
    ∃ r < T, A r h ∧ N.G.dist N.coord h ≤ r ∧ ∀ A' : ℕ → Fin n → Prop, (∀ r' < r, ∀ g, A r' g ↔ A' r' g) → A' r h →
      N.Answers μ A' st (r + 1) R h w := by
  obtain ⟨y, r, hr, ha, b, hb, hne⟩ := H
  refine ⟨r, hr, ha.1, N.wakes_le μ R A st r h ha.2, fun A' e ha' => ?_⟩
  have c : ∀ r' ≤ r, N.cfg μ R A st r' = N.cfg μ R A' st r' := by
    intro r' hr'
    induction r' with
    | zero => rfl
    | succ k ih => rw [cfg_succ, cfg_succ]; simp only [turn, ih (by omega), e k (by omega)]
  have al : ∀ r' ≤ r, N.alone μ A st R (update R w y) h r' = N.alone μ A' st R (update R w y) h r' := by
    intro r' hr'
    induction r' with
    | zero => rfl
    | succ k ih =>
      have ck : (N.upTo μ A st k).run R = (N.upTo μ A' st k).run R := c k (by omega)
      simp only [alone, ck, ih (by omega), e k (by omega)]
  have cr : (N.upTo μ A st r).run R = (N.upTo μ A' st r).run R := c r le_rfl
  have hw : N.wakes (N.cfg μ R A' st r) h := c r le_rfl ▸ ha.2
  refine ⟨y, r, by omega, ⟨ha', hw⟩, b, hb, ?_⟩
  rw [← al r le_rfl, ← cr]
  refine fun h1 => hne (h1.trans ?_)
  change (N.cfg μ R A' st (r + 1)).sent h b = (N.cfg μ R A st (r + 1)).sent h b
  rw [cfg_succ, cfg_succ]
  have ha2 : A r h ∧ N.wakes (N.cfg μ R A st r) h := ha
  simp only [turn]
  rw [if_pos ha2, if_pos (And.intro ha' hw), c r le_rfl]

theorem answers_le {h : Fin n} {T T' : ℕ} (hT : T ≤ T') (H : N.Answers μ A st T R h w) : N.Answers μ A st T' R h w :=
  let ⟨y, r, hr, H⟩ := H; ⟨y, r, by omega, H⟩

/-- A host that never queries `w` keeps its states when the value at `w` changes. -/
theorem alone_eq (h : Fin n) (T : ℕ) (hq : (w, h) ∉ (N.upTo μ A st T).tr R) : ∀ r ≤ T,
    N.alone μ A st R (update R w y) h r = (N.cfg μ R A st r).st h ∧ (r < T → A r h ∧ N.wakes (N.cfg μ R A st r) h →
      (N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).run (update R w y) = N.turn μ R A st r h) := by
  have step : ∀ r < T, A r h ∧ N.wakes (N.cfg μ R A st r) h →
      (N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).run (update R w y) =
        N.turn μ R A st r h := fun r hr ha => by
    rw [turn, if_pos ha]
    refine (Tree.run_update R w y _ fun e he hw => hq ((N.mem_tr μ R T).2 ⟨r, hr, ?_⟩)).1
    rw [asks, if_pos ha]
    exact List.mem_map.2 ⟨e, he, by rw [hw]⟩
  intro r hr
  refine ⟨?_, step r⟩
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [cfg_succ, alone, ih (by omega)]
    by_cases ha : A r h ∧ N.wakes (N.cfg μ R A st r) h
    · have ha' : A r h ∧ N.wakes ((N.upTo μ A st r).run R) h := ha
      simp only [if_pos ha']
      exact congrArg Prod.fst (step r (by omega) ha)
    · have ha' : ¬(A r h ∧ N.wakes ((N.upTo μ A st r).run R) h) := ha
      simp only [if_neg ha', turn, if_neg ha]
end Network

theorem omitted_answer_proof : OmittedAnswer := by
  intro n Ω Key St Msg M W Y C Z _ _ _ N Fm μ A st T q F a P ha hq
  refine omitted_split Fm F P q _ fun R w y hno => ?_
  obtain ⟨⟨e1, -⟩, e2⟩ := N.split_agree μ A st R F w y T hno T le_rfl
  refine ⟨?_, ?_⟩
  · simp only [P, mrun_map, e1, if_neg ha, Tree.run_map]; rfl
  · have := hq R
    simp only [P, mtr_map, Tree.tr_map] at this ⊢
    rw [e2]; exact this

theorem answer_queries_proof : AnswerQueries := by
  rintro n Ω Key St Msg M W Y C Z N μ A st T R h w ⟨y, r, hr, ha, b, -, hne⟩
  by_contra hq
  obtain ⟨e1, e2⟩ := N.alone_eq μ A st R w y h T hq r hr.le
  refine hne ?_
  change _ = (N.cfg μ R A st (r + 1)).sent h b
  rw [e1, Network.cfg_succ]
  exact congrFun (congrArg Prod.snd (e2 hr ha)) b

theorem someone_answers_proof : SomeoneAnswers := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N D q F E μ hc hq
  have : Inhabited St := ⟨N.init (Classical.arbitrary Ω) N.coord⟩
  rw [sub_le_iff_le_add]
  simp only [Network.signs, Network.omitted, pr_eq, avg_prod (α := Ω)]
  rw [← avg_sum, ← avg_add]
  refine avg_mono fun ω => ?_
  have om := omitted_answer_proof n Ω Key St Msg M W Y C Z N (N.fmt (N.key ω)) μ (N.Useful D) (N.init ω) (D + 1) q F
    N.coord hc fun R => List.countP_le_length.trans (hq ω R)
  simp only [pr_eq] at om
  refine le_trans ?_ (add_le_add le_rfl om)
  rw [← avg_add]
  refine avg_mono fun R => ?_
  have c1 := (light_cone_proof n Ω Key St Msg M W Y C Z N D F N.coord μ (N.init ω) R).1
  by_cases hs : ∃ w, (N.fmt (N.key ω)).Lands R (N.sig D μ ω R) w ∧ E ω R w
  swap
  · rw [ind_neg hs]; exact add_nonneg ind_nonneg ind_nonneg
  rw [ind_pos hs]
  obtain ⟨w, h1, h2⟩ := hs
  by_cases hg : ∃ g, F g ∧ N.Answers μ (N.Useful D) (N.init ω) (D + 1) R g w
  · rw [ind_pos ⟨w, h1, h2, hg⟩]
    exact le_add_of_nonneg_right ind_nonneg
  · rw [ind_pos (p := ∃ w, _ ∧ ∀ l, F l → _) ⟨w, (show N.sig D μ ω R = _ from c1.symm) ▸ h1, fun l hl hm => hg ⟨l, hl, hm⟩⟩]
    exact le_add_of_nonneg_left ind_nonneg

end LowerBounds.Rounds
