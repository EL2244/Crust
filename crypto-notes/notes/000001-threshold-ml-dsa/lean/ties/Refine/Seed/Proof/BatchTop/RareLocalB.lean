import Refine.Seed.Proof.BatchTop.RareLocalA

/-! # The contexts, the replay and the post of a round follow from few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Refine.Seed.SessionTop.Proof.Cells (flat_le withVals_eq)
open _root_.Seed.Phase (trueId trueRead round round_cases noted_amends split_catchUp)

variable {y : Y G} {h h' : Cell G → Dig} {vk : Holder → Vk} {known : List (Part F (τ G))} {m : Member F (τ G)} {t : Trail}
  {j : F} {b : List ℕ}

/-- The two tables name the same cells L and agree on them. -/
def Kept (L : (Cell G → Dig) → List (Cell G)) (h h' : Cell G → Dig) : Prop := L h' = L h ∧ ∀ a ∈ L h, h' a = h a
theorem Kept.vals {L} (k : Kept L h h') : withVals h' (L h') = withVals h (L h) := by rw [k.1]; exact withVals_eq k.2

variable (y m) in
/-- The two tables give m the same contexts. -/
structure Contexts (h h' : Cell G → Dig) : Prop where
  names : names (qOf y h') m = names (qOf y h) m
  held : Kept (fun h => heldCells (yOf y h) m) h h'
  ctx : Kept (fun h => ctxCells (yOf y h) m) h h'
theorem Contexts.context (c : Contexts y m h h') : context (qOf y h') m = context (qOf y h) m :=
  context_of_names ((family y).same h h') c.names
theorem Contexts.counted (c : Contexts y m h h') : countedOf (qOf y h') m = countedOf (qOf y h) m :=
  congrArg (·.2.1) c.names
theorem Contexts.named (c : Contexts y m h h') : nOf h' (m.batch, m.out) = nOf h (m.batch, m.out) :=
  c.ctx.2 _ List.mem_cons_self

theorem knows_contexts (hm : ∀ i ∉ parties st, m.held i = none) : Knows (2 * st.n.val + 7) (Contexts y m) := by
  refine ((((Knows.of (dec_names (family y) hm)).read (m := st.n.val) (fun h => heldCells (yOf y h) m) (fun h h' w => ?_)
    fun h => ?_).read (m := 4) (fun h => ctxCells (yOf y h) m) (fun h h' w => ?_) fun _ => le_rfl).mono
    fun h h' w => ⟨w.1.1, w.1.2, w.2⟩).le (by rw [parties_len]; omega)
  · have r : runOf (qOf y h') m = runOf (qOf y h) m := congrArg (·.1) w
    simp only [heldCells, r]
  · exact (List.length_filterMap_le ..).trans parties_len.le
  · have r : runOf (qOf y h') m = runOf (qOf y h) m := congrArg (·.1) w.1
    have c : countedOf (qOf y h') m = countedOf (qOf y h) m := congrArg (·.2.1) w.1
    have i : (fun i => (m.held i).map ((qOf y h').id (runOf (qOf y h) m) i)) =
        fun i => (m.held i).map ((qOf y h).id (runOf (qOf y h) m) i) := funext fun i => by
      rcases e : m.held i with _ | d
      · rfl
      · exact congrArg some (w.2.2 (.inl (.id (runOf (qOf y h) m, i, d))) (List.mem_filterMap.2
          ⟨i, by_contra fun k => (by rw [hm i k] at e; cases e), by rw [e]; rfl⟩))
    simp only [ctxCells, r, c, i]
    rfl

theorem active_sub {K : Type} [Field K] {σ : _root_.Seed.Phase.Types} {q : Plan K σ} {m : Member K σ} {i : K}
    (a : i ∈ active q m) : i ∈ q.committee := (Finset.mem_sdiff.1 a).1
theorem seeds_out (x) : ∀ l ∉ parties st, seedsIn (qOf y h) m x l = none := fun l k =>
  if_neg fun a => k (in_parties y h l (active_sub a))

variable (y m) in
/-- The digest of dealer i's noted post in the run r. -/
def notedAt (r : Dig) (h : Cell G → Dig) (i : F) : Option Dig :=
  if i ∈ active (qOf y 0) m then match m.seen .deal i with
    | some (_, .deal d) => some ((qOf y h).id r i d) | some (_, .malformed _ u) => some ((qOf y h).junk r i u)
    | _ => none else none
theorem recorded_eq : recorded (qOf y h) m = h (.inl (.counted (runOf (qOf y h) m, notedIds (yOf y h) m))) := by
  refine congrArg (fun u => h (.inl (.counted (runOf (qOf y h) m, u)))) (funext fun i => ?_)
  unfold notedIds
  dsimp only
  split
  · rcases m.seen .deal i with _ | ⟨_, u⟩
    · rfl
    · cases u <;> rfl
  · rfl
theorem knows_recorded : Knows (2 * st.n.val + 3) fun h h' =>
    recorded (qOf y h') m = recorded (qOf y h) m ∧ Kept (fun h => recCells (yOf y h) m) h h' := by
  refine ((((Knows.of (one (.inl (.run (nameOf (qOf y 0) m, (frameOf (qOf y 0) m).joins))))).next
    (m := (parties st).length * 2) (fun h => runOf (qOf y h) m) (fun _ _ w => w) (notedAt y m) fun h => ?_).read (m := 2)
    (fun h => recCells (yOf y h) m) (fun h h' w => ?_) fun _ => le_rfl).mono fun h h' w => ⟨?_, w.2⟩).le
    (by rw [parties_len]; omega)
  · refine Dec.pi (f := fun i u => notedAt y m (runOf (qOf y h) m) u i) _ (fun i _ => ?_) fun i k _ _ _ _ => ?_
    · unfold notedAt
      split
      · split
        · exact (((family y).id ..).of fun _ _ _ _ w => congrArg some w).le (by omega)
        · exact ((family y).junk ..).of fun _ _ _ _ w => congrArg some w
        · exact .const fun _ _ _ _ => rfl
      · exact .const fun _ _ _ _ => rfl
    · have : i ∉ active (qOf y 0) m := fun a => k (in_parties y 0 i (active_sub a))
      unfold notedAt
      rw [if_neg this, if_neg this]
  · have r : runOf (qOf y h') m = runOf (qOf y h) m := w.1
    have i : notedIds (yOf y h') m = notedIds (yOf y h) m := w.2
    simp only [recCells, r, i]
    rfl
  · have e := (List.cons.inj (List.cons.inj w.2.1).2).1
    rw [recorded_eq, recorded_eq]
    exact (congrArg h' e).trans (w.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem view_same (c : context (qOf y h') m = context (qOf y h) m) (x) : view (qOf y h') m x = view (qOf y h) m x := by
  unfold view; rw [c]
theorem tables_same (c : context (qOf y h') m = context (qOf y h) m) {x} (u : catchUp (qOf y h') m x = catchUp (qOf y h) m x) :
    (host (yOf y h')).tablesOf m x = (host (yOf y h)).tablesOf m x := by
  unfold Host.tablesOf Host.listed
  rw [view_same c, u]
  rfl
theorem filtered_same (mk : Marks (hOf h) (hOf h')) (σ x) : (host (yOf y h')).filtered σ x = (host (yOf y h)).filtered σ x := by
  have : (host (yOf y h')).Counts σ = (host (yOf y h)).Counts σ := by
    funext c s i u
    unfold Host.Counts
    rw [show (host (yOf y h')).parses = (host (yOf y h)).parses from parses_eq mk]
  unfold Host.filtered
  rw [this]
theorem caught (x) : (catchUp (qOf y h) m x).batch = m.batch ∧ (catchUp (qOf y h) m x).out = m.out ∧
    (catchUp (qOf y h) m x).held = m.held := by
  obtain ⟨J, sn, tw, e, -⟩ := split_catchUp (qOf y h) m x
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

variable (y) in
/-- What the shown seeds give in a replay. -/
def replayOf (a : _root_.Seed.Phase.Tables F (τ G) × Member F (τ G) × (F → Option Key)) (h : Cell G → Dig) :=
  (runOf (qOf y h) a.2.1, recorded (qOf y h) a.2.1, trueDeal (qOf y h) a.1 a.2.1 a.2.2,
    trueSlices (qOf y h) a.1 a.2.1 a.2.2, trueId (qOf y h) a.1 a.2.1 a.2.2, trueRead (qOf y h) a.1 a.2.1 a.2.2,
    fun l r => if l ∈ parties st then (qOf y h).slice (trueSlices (qOf y h) a.1 a.2.1 a.2.2 l r) else (qOf y h).slice none)
theorem dec_replayOf {H n sd} (hs : ∀ l ∉ parties st, sd l = none) :
    Dec Set.univ (3 * ((parties st).length + 2) ^ 2) (replayOf y (H, n, sd)) := by
  have := dec_replay (m := n) (family y) (in_parties y) H hs
  refine this.of fun h _ h' _ w => ?_
  simp only [replayOf, Prod.mk.injEq] at w ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := w
  refine ⟨a1, a2, a3, a4, a5, a6, funext fun l => funext fun r => ?_⟩
  have := congrFun (congrFun a7 l) r
  split <;> rename_i c
  · rwa [if_pos c, if_pos c] at this
  · rwa [if_neg c, if_neg c] at this

/-- The cells of a replay on the inbox i, once the contexts, the marks and the late posts are fixed. -/
theorem Knows.replay {n : ℕ} {P} (kn : Knows n P) (i : (Cell G → Dig) → Inbox F (τ G))
    (e : ∀ h h', P h h' → Marks (hOf h) (hOf h') ∧ Contexts y m h h' ∧ i h' = i h ∧
      catchUp (qOf y h') m (i h) = catchUp (qOf y h) m (i h)) :
    Knows (n + 4 * (st.n.val + 2) ^ 2) fun h h' => P h h' ∧ Kept (fun h => replayCells (nOf h) (yOf y h) m (i h)) h h' := by
  refine (((kn.next (m := 3 * ((parties st).length + 2) ^ 2) (fun h => ((host (yOf y h)).tablesOf m (i h),
      catchUp (qOf y h) m (i h), seedsIn (qOf y h) m (view (qOf y h) m (i h)).1)) (fun h h' w => ?_)
    (replayOf y) fun h => dec_replayOf (seeds_out _)).read
    (m := st.n.val * (st.n.val + 3)) (fun h => replayCells (nOf h) (yOf y h) m (i h)) (fun h h' w => ?_) fun h => ?_).mono
    fun h h' w => ⟨w.1.1, w.2⟩).le (by rw [parties_len]; nlinarith)
  · obtain ⟨-, c, ei, u⟩ := e h h' w
    rw [ei, tables_same c.context u, u, view_same c.context]
    rfl
  · obtain ⟨mk, c, ei, u⟩ := e h h' w.1
    have w2 := w.2
    unfold replayCells
    dsimp only [replayOf] at w2 ⊢
    rw [ei, tables_same c.context u, u, view_same c.context] at w2 ⊢
    generalize (host (yOf y h)).tablesOf m (i h) = H at w2 ⊢
    generalize catchUp (qOf y h) m (i h) = n at w2 ⊢
    have es : seedsIn (qOf y h') m (view (qOf y h) m (i h)).1 = seedsIn (qOf y h) m (view (qOf y h) m (i h)).1 := rfl
    rw [es] at w2 ⊢
    generalize seedsIn (qOf y h) m (view (qOf y h) m (i h)).1 = sd at w2 ⊢
    simp only [Prod.mk.injEq] at w2
    obtain ⟨a1, a2, a3, a4, -, -, a7⟩ := w2
    rw [a4] at a7
    rw [a1, a2, a3, a4, c.named, show postCell (yOf y h').2.2.1 = postCell (yOf y h).2.2.1 from postCell_eq mk]
    split
    · refine List.flatMap_congr fun l hl => ?_
      have : spreadHead (yOf y h').2.2.1 (trueSlices (qOf y h) H n sd l) =
          spreadHead (yOf y h).2.2.1 (trueSlices (qOf y h) H n sd l) := by
        unfold spreadHead
        refine congrArg _ (List.flatMap_congr fun r _ => congrArg _ ?_)
        have := congrFun (congrFun a7 l) r
        rw [if_pos hl, if_pos hl] at this
        generalize trueSlices (qOf y h) H n sd l r = o at this
        cases o
        · exact mk.empty
        · exact this
      rw [this]
      rfl
    · rfl
  · unfold replayCells
    dsimp only
    split
    · refine (flat_le (m := st.n.val + 3) fun l => ?_).trans (by rw [parties_len])
      simp only [List.length_append, List.length_map, parties_len]
      have := fun o : Option (Cell G) => o.length_toList_le
      exact (add_le_add (add_le_add (add_le_add le_rfl (this _)) (this _)) (this _)).trans (by omega)
    · exact Nat.zero_le _

variable {T : Posts} {Nm : Names st} {g : Ghost G}
theorem out_of_moves {y : Y G} {m' o} (e : outcome T Nm vk j b y g = .moves m' o) :
    (host y).out (unfiltered g.σ) j (inboxOf T Nm vk j b y g) = some (m', o) := by
  unfold outcome at e
  split_ifs at e
  split at e
  · cases e
  · cases e; assumption
/-- A post of a round carries the name of its batch. -/
theorem post_named {y : Y G} {m' o} (e : outcome T Nm vk j b y g = .moves m' (some o)) :
    ∀ n, o.1 = .name n → n = ((g.σ.mem j).batch, (g.σ.mem j).out) := by
  have e := out_of_moves e
  unfold Host.out at e
  rcases round_cases (Option.ite_none_right_eq_some.1 e).2 with ⟨-, -, k, -⟩ | ⟨k, -⟩ | ⟨n, s, _, _, _, mv, -, k⟩
  · cases k
  · cases k
  obtain rfl := Option.some.inj k
  obtain ⟨a1, a2, -⟩ := mv.basic
  rw [noted_amends] at a1 a2
  intro u w
  cases s <;> cases w <;> exact Prod.ext a1 a2

end Refine.Seed.BatchTop.Proof.Cells
