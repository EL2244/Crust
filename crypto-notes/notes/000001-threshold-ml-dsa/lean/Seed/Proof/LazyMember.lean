import Seed.Proof.LazyReads
import Seed.Proof.SessionDigestsRound
/-! # A round of a member of the session reads few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.Session Seed.Session.Real
variable {D F S U V P β : Type} [Field F] {p : Setup F S U V P} {τ : Types} {cells : Cells D}

/-- The digests, coins and tables that a member reads. -/
structure Sources (p : Setup F S U V P) (τ : Types) where
  run : S → Joins (F := F) τ → τ.Run
  part : Option (Part p τ) → τ.PartD
  id : τ.Run → F → Dealing (F := F) τ → τ.Id
  counted : τ.Run → (F → Option τ.Id) → τ.Counted
  fileId : τ.Counted → F → File p τ → τ.FileId
  echoed : τ.Counted → (F → Option τ.FileId) → τ.Echoed
  slice : Option (Slice (F := F) τ) → τ.SliceD
  root : Table p τ.Run τ.Ct → τ.Root
  dealCoins : τ.Run → F → τ.Cn
  fileCoins : τ.Run → F → τ.Cn
  coinPart : τ.Run → p.Coin
  blind : τ.Run → Blind (F := F) τ
  key : τ.Run → V → F → F → τ.Key → τ.K
  pad : τ.Run → (v : V) → F → F → τ.K → p.Pair v
  stream : τ.Run → F → F → τ.Key → Point p τ
  weigh : τ.Run → F → (F → τ.PartD) → τ.G
abbrev Sources.plan (o : Sources p τ) (q : Plan p τ) : Plan p τ := { q with
  run := o.run, part := o.part, id := o.id, counted := o.counted, fileId := o.fileId, echoed := o.echoed
  slice := o.slice, root := o.root }
abbrev Sources.env (o : Sources p τ) (e : Env p τ) : Env p τ := { e with
  dealCoins := o.dealCoins, fileCoins := o.fileCoins, part := o.coinPart, blind := o.blind, key := o.key, pad := o.pad
  stream := o.stream, weigh := o.weigh }
theorem members_env (o : Sources p τ) (e : Env p τ) (m : Member p τ) : members (o.env e) m = members e m := rfl
/-- Each value of a source costs one read. -/
structure Fed (cells : Cells D) (o : D → Sources p τ) : Prop where
  run : ∀ a b, Knows cells 1 fun d => (o d).run a b
  part : ∀ a, Knows cells 1 fun d => (o d).part a
  id : ∀ a b c, Knows cells 1 fun d => (o d).id a b c
  counted : ∀ a b, Knows cells 1 fun d => (o d).counted a b
  fileId : ∀ a b c, Knows cells 1 fun d => (o d).fileId a b c
  echoed : ∀ a b, Knows cells 1 fun d => (o d).echoed a b
  slice : ∀ a, Knows cells 1 fun d => (o d).slice a
  root : ∀ a, Knows cells 1 fun d => (o d).root a
  dealCoins : ∀ a j, Knows cells 1 fun d => (o d).dealCoins a j
  fileCoins : ∀ a j, Knows cells 1 fun d => (o d).fileCoins a j
  coinPart : ∀ a, Knows cells 1 fun d => (o d).coinPart a
  blind : ∀ a, Knows cells 1 fun d => (o d).blind a
  key : ∀ a v j h κ, Knows cells 1 fun d => (o d).key a v j h κ
  pad : ∀ a v j h κ, Knows cells 1 fun d => (o d).pad a v j h κ
  stream : ∀ a i j κ, Knows cells 1 fun d => (o d).stream a i j κ
  weigh : ∀ a i x, Knows cells 1 fun d => (o d).weigh a i x

variable [Fintype F] [Fintype V]
variable (F V) in
def wide : ℕ := Fintype.card V + Fintype.card F + 1
variable (F V) in
def square : ℕ := (Fintype.card V + Fintype.card F + 1) * (Fintype.card F + 1)
theorem sizes : 1 ≤ wide F V ∧ wide F V ≤ square F V := by
  unfold wide square
  exact ⟨by omega, Nat.le_mul_of_pos_right _ (by omega)⟩
theorem allF {E : F → Type} {g : D → (i : F) → E i} {c : ℕ} (h : ∀ i, Knows cells c (g · i)) :
    Knows cells (c * wide F V) g :=
  (knows_all h).mono (by unfold wide; rw [mul_comm]; gcongr; omega)
theorem allV {E : V → Type} {g : D → (i : V) → E i} {c : ℕ} (h : ∀ i, Knows cells c (g · i)) :
    Knows cells (c * wide F V) g :=
  (knows_all h).mono (by unfold wide; rw [mul_comm]; gcongr; omega)
theorem allFF {E : F → Type} {g : D → (i : F) → E i} {c : ℕ} (h : ∀ i, Knows cells (c * wide F V) (g · i)) :
    Knows cells (c * square F V) g :=
  (knows_all h).mono (by unfold wide square; rw [mul_comm, mul_assoc]; gcongr; omega)

variable {o : D → Sources p τ} (ho : Fed cells o) (q : Plan p τ) (e : Env p τ) (m : Member p τ)
include ho
/-- A value at the name of the run. -/
theorem at_run {c : ℕ} {g : τ.Run → D → β} (h : ∀ r, Knows cells c (g r)) :
    Knows cells (1 + c) fun d => g (runOf ((o d).plan q) ((o d).env e) m) d := (ho.run e.s m.joins).bind h
theorem k_run : Knows cells 1 fun d => runOf ((o d).plan q) ((o d).env e) m := ho.run e.s m.joins
theorem k_pairs (j h κ) : Knows cells (3 * wide F V) fun d => pairs ((o d).plan q) ((o d).env e) m j h κ :=
  allV fun v => at_run ho q e m (g := fun r d => (o d).pad r v j h ((o d).key r v j h κ)) fun r =>
    (ho.key r v j h κ).bind (f := fun k d => (o d).pad r v j h k) fun k => ho.pad r v j h k
theorem k_coins (j) : Knows cells 2 fun d => (o d).dealCoins (runOf ((o d).plan q) ((o d).env e) m) j :=
  at_run ho q e m (ho.dealCoins · j)
theorem k_capsule (j) : Knows cells 2 fun d => capsule ((o d).plan q) ((o d).env e) m j :=
  (k_coins ho q e m j).map fun c => (m.joins j).map fun x : τ.EK × τ.Vk => q.kem.encaps x.1 c
theorem k_streamTo (j) : Knows cells 4 fun d => streamTo ((o d).plan q) ((o d).env e) m j :=
  (k_capsule ho q e m j).bind (b := 2) (f := fun c d =>
    (c.map fun c => (o d).stream (runOf ((o d).plan q) ((o d).env e) m) e.me j c.2).getD 0) fun c => by
    cases c with
    | none => exact knows_const _
    | some c => exact at_run ho q e m fun r => ho.stream r e.me j c.2
theorem k_sharing : Knows cells (11 * wide F V) fun d => sharing ((o d).plan q) ((o d).env e) m :=
  (((k_pairs ho q e m e.me 0 e.own).pair ((at_run ho q e m ho.coinPart).pair ((at_run ho q e m ho.blind).pair
    (allF (V := V) (k_streamTo ho q e m))))).map fun y x => through (nodes q e m e.me)
      (fun j => if j = 0 then ((y.1, y.2.1), y.2.2.1) else y.2.2.2 j) x).mono
    (by have := sizes (F := F) (V := V); omega)
theorem k_parts : Knows cells (17 * wide F V) fun d => parts ((o d).plan q) ((o d).env e) m :=
  (((k_sharing ho q e m).pair ((allF (V := V) (k_capsule ho q e m)).pair (allF (V := V) (k_streamTo ho q e m)))).map
    fun y j => if j ∈ (members e m).erase e.me then (y.2.1 j).map fun c =>
      (c.1, if j ∈ nodes q e m e.me then none else some (y.1 j - y.2.2 j)) else none).mono (by omega)
theorem k_dealing : Knows cells (31 * wide F V) fun d => dealing ((o d).plan q) ((o d).env e) m := by
  have h1 := (k_parts ho q e m).bind (f := fun y d j => (o d).part (y j)) fun y => allF (V := V) fun j => ho.part (y j)
  have h2 := h1.bind (f := fun y d => (y, (o d).weigh (runOf ((o d).plan q) ((o d).env e) m) e.me y)) fun y =>
    (at_run ho q e m fun r => ho.weigh r e.me y).map (y, ·)
  exact ((h2.pair (k_sharing ho q e m)).map fun y => ((y.1.1, fun x => if x ∈ nodes q e m e.me then
    (y.2 x).2 + q.check y.1.2 (y.2 x).1 else 0) : Dealing (F := F) τ)).mono (by have := sizes (F := F) (V := V); omega)
theorem k_checked (i j a κ rest) : Knows cells 4 fun d => checked ((o d).plan q) ((o d).env e) m i j a κ rest :=
  ((at_run ho q e m fun r => ho.stream r i j κ).pair (at_run ho q e m fun r => ho.weigh r i a.1)).map fun y =>
    if (rest = none ↔ j ∈ nodes q e m i) ∧ through (nodes q e m i) a.2 j =
      (y.1 + rest.getD 0).2 + q.check y.2 (y.1 + rest.getD 0).1 then some (y.1 + rest.getD 0).1 else none
theorem k_id (i a) : Knows cells 2 fun d => (o d).id (runOf ((o d).plan q) ((o d).env e) m) i a :=
  at_run ho q e m fun r => ho.id r i a

variable (x : Inbox p τ)
theorem k_receive (i) : Knows cells (11 * wide F V) fun d => receive ((o d).plan q) ((o d).env e) m x i := by
  have := sizes (F := F) (V := V)
  unfold receive
  split
  · rename_i a part _ _
    simp only [members_env]
    refine knows_ite _ (knows_const _) (knows_ite _ ((k_sharing ho q e m).map fun y =>
      some ((a, some (y e.me).1), some true)) ?_)
    cases part with
    | none => exact knows_const _
    | some y =>
      refine (((ho.part (some y)).pair (k_checked ho q e m i e.me a
        (q.kem.decaps (q.kem.keygen e.seed).2 y.1) y.2)).of_fixes fun d d' h => ?_).mono (by omega)
      simp only [Prod.mk.injEq] at h
      simp only [Option.filter, h.1]
      split <;> rename_i c <;> split at c <;> simp_all
  · exact knows_const _
theorem k_said (i a) : Knows cells 2 fun d => said ((o d).plan q) ((o d).env e) m x i a :=
  (k_id ho q e m i a).map fun n b => {j ∈ members e m | ∃ y a c, x j = some (.state y, a, c) ∧ y i = some (b, n)}
theorem k_reopens (i j a) : Knows cells 5 fun d => reopens ((o d).plan q) ((o d).env e) m x i j a := by
  by_cases h : ∃ y a c r k, x i = some (.answer y, a, c) ∧ y j = some r ∧ m.joins j = some k
  · obtain ⟨y, b, c, r, k, h1, h2, h3⟩ := h
    refine ((ho.part (some ((q.kem.encaps k.1 r.1).1, r.2))).pair
      (k_checked ho q e m i j a (q.kem.encaps k.1 r.1).2 r.2)).of_fixes fun d d' h => ?_
    simp only [Prod.mk.injEq] at h
    have key : ∀ d, reopens ((o d).plan q) ((o d).env e) m x i j a ↔
        (o d).part (some ((q.kem.encaps k.1 r.1).1, r.2)) = a.1 j ∧
          (checked ((o d).plan q) ((o d).env e) m i j a (q.kem.encaps k.1 r.1).2 r.2).isSome := fun d =>
      ⟨fun ⟨y', _, _, r', k', g1, g2, g3, g⟩ => by
        obtain rfl : y = y' := by simpa using (congrArg (Option.map Prod.fst) (h1.symm.trans g1) :)
        obtain rfl : r = r' := Option.some.inj (h2.symm.trans g2)
        obtain rfl : k = k' := Option.some.inj (h3.symm.trans g3)
        exact g, fun g => ⟨y, b, c, r, k, h1, h2, h3, g⟩⟩
    rw [eq_iff_iff, key, key, h.1, h.2]
  · exact (knows_const ()).of_fixes fun d d' _ => propext ⟨fun ⟨y, b, c, r, k, h1, h2, h3, _⟩ =>
      (h ⟨y, b, c, r, k, h1, h2, h3⟩).elim, fun ⟨y, b, c, r, k, h1, h2, h3, _⟩ => (h ⟨y, b, c, r, k, h1, h2, h3⟩).elim⟩
theorem k_counted : Knows cells (4 * wide F V) fun d => countedCtx ((o d).plan q) ((o d).env e) m := by
  have := sizes (F := F) (V := V)
  refine ((allF (V := V) (c := 2) (g := fun d i => (m.counted i).map
    ((o d).id (runOf ((o d).plan q) ((o d).env e) m) i)) fun i => ?_).bind
      (f := fun y d => (o d).counted (runOf ((o d).plan q) ((o d).env e) m) y) fun y =>
        at_run ho q e m fun r => ho.counted r y).mono (by omega)
  cases m.counted i with
  | none => exact knows_const _
  | some a => exact (k_id ho q e m i a).map some
theorem k_echoed : Knows cells (6 * wide F V) fun d => echoCtx ((o d).plan q) ((o d).env e) m := by
  have := sizes (F := F) (V := V)
  refine ((k_counted ho q e m).bind (f := fun c d => (o d).echoed c fun h => (m.files h).map ((o d).fileId c h))
    fun c => (allF (V := V) (c := 1) (g := fun d h => (m.files h).map ((o d).fileId c h)) fun h => ?_).bind
      (f := fun y d => (o d).echoed c y) fun y => ho.echoed c y).mono (by omega)
  cases m.files h with
  | none => exact knows_const _
  | some a => exact (ho.fileId c h a).map some
theorem k_context : Knows cells (6 * wide F V) fun d => context ((o d).plan q) ((o d).env e) m := by
  have := sizes (F := F) (V := V)
  unfold context
  split <;> first
    | exact ((k_run ho q e m).map Ctx.run).mono (by omega)
    | exact ((k_counted ho q e m).map Ctx.counted).mono (by omega)
    | exact (k_echoed ho q e m).map Ctx.echoed
    | exact knows_const (Ctx.sid e.s)
theorem k_fileOf : Knows cells (5 * square F V) fun d => fileOf ((o d).plan q) ((o d).env e) m := by
  have := sizes (F := F) (V := V)
  refine allFF fun j => Knows.mono ((at_run ho q e m (ho.fileCoins · j)).bind (f := fun c d =>
    if j ∈ missing e m ∧ Whole e m then some ((q.kem.encaps (q.longKey (p.party e.s j)) c).1, column q e m j -
      pairs ((o d).plan q) ((o d).env e) m j e.me (q.kem.encaps (q.longKey (p.party e.s j)) c).2) else none)
    fun c => (k_pairs ho q e m j e.me _).map fun y => if j ∈ missing e m ∧ Whole e m then
      some ((q.kem.encaps (q.longKey (p.party e.s j)) c).1, column q e m j - y) else none) ?_
  omega
theorem k_settle : Knows cells (15 * square F V) fun d => settle ((o d).plan q) ((o d).env e) m := by
  have := sizes (F := F) (V := V)
  refine Knows.mono (((k_echoed ho q e (fixM e.s m)).pair ((k_counted ho q e (fixM e.s m)).pair
    (k_fileOf ho q e (fixM e.s m)))).map fun y => if #(dealers e (fixM e.s m)) < p.T e.s then none else
      if missing e (fixM e.s m) = ∅ then plain { fixM e.s m with last := some .echo } (.echoed y.1) .echo
      else plain { fixM e.s m with last := some .file } (.counted y.2.1) (.file y.2.2)) ?_
  omega
theorem k_deal : Knows cells (49 * square F V) fun d => deal ((o d).plan q) ((o d).env e) m x := by
  have := sizes (F := F) (V := V)
  refine Knows.mono (((k_run ho q e (dealM e.s m x)).pair ((k_dealing ho q e (dealM e.s m x)).pair
    (k_parts ho q e (dealM e.s m x)))).map fun y => (if p.T e.s ≤ #(members e (dealM e.s m x)) ∧
      (dealM e.s m x).joins e.me = some ((q.kem.keygen e.seed).1, e.vk) then
      some (dealM e.s m x, .run y.1, .deal y.2.1, y.2.2, fun _ => none) else none : Out p τ)) ?_
  omega
theorem k_state : Knows cells (14 * square F V) fun d => state ((o d).plan q) ((o d).env e) m x := by
  have := sizes (F := F) (V := V)
  have h := allFF (V := V) (c := 13) (cells := cells) (g := fun d i =>
      ((receive ((o d).plan q) ((o d).env e) m x i).map (·.1), (receive ((o d).plan q) ((o d).env e) m x i).bind
        fun r => r.2.map (·, (o d).id (runOf ((o d).plan q) ((o d).env e) m) i r.1.1))) fun i => by
    refine Knows.mono ((k_receive ho q e m x i).bind (b := 2) (f := fun a d => (a.map (·.1), a.bind fun r =>
      r.2.map (·, (o d).id (runOf ((o d).plan q) ((o d).env e) m) i r.1.1))) fun a => ?_) (by omega)
    cases a with
    | none => exact knows_const (none, none)
    | some r => exact (k_id ho q e m i r.1.1).map fun n => (some r.1, r.2.map (·, n))
  refine Knows.mono (((k_run ho q e m).pair h).map fun y =>
    plain { m with last := some .state, held := fun i => (y.2 i).1 } (.run y.1) (.state fun i => (y.2 i).2)) ?_
  omega
theorem k_answer : Knows cells (37 * square F V) fun d => answer ((o d).plan q) ((o d).env e) m x := by
  have := sizes (F := F) (V := V)
  have h := allF (V := V) (c := 2) (cells := cells) (g := fun d => (tallyM ((o d).plan q) ((o d).env e) m x).tally)
    fun i => by
      simp only [tallyM]
      cases m.held i with
      | none => exact knows_const _
      | some a => exact (k_said ho q e m x i a.1).map fun s => (#(s true), (s false).erase i)
  refine Knows.mono (h.bind (f := fun t d =>
    @ite _ (∀ i, (t i).2 = ∅) (propDecidable _) (settle ((o d).plan q) ((o d).env e) { m with tally := t }) <|
    plain { m with tally := t, last := some .answer } (.run (runOf ((o d).plan q) ((o d).env e) m)) (.answer fun j =>
      if j ∈ (t e.me).2 ∧ #(t e.me).2 ≤ p.f e.s then (parts ((o d).plan q) ((o d).env e) m j).map fun y =>
        ((o d).dealCoins (runOf ((o d).plan q) ((o d).env e) m) j, y.2) else none)) fun t =>
    ((k_settle ho q e { m with tally := t }).pair ((k_run ho q e m).pair ((k_parts ho q e m).pair
      (allF (V := V) (k_coins ho q e m))))).map fun y => @ite _ (∀ i, (t i).2 = ∅) (propDecidable _) y.1 <|
        plain { m with tally := t, last := some .answer } (.run y.2.1) (.answer fun j =>
          if j ∈ (t e.me).2 ∧ #(t e.me).2 ≤ p.f e.s then (y.2.2.1 j).map fun u => (y.2.2.2 j, u.2) else none)) ?_
  omega
theorem k_file : Knows cells (20 * square F V) fun d => file ((o d).plan q) ((o d).env e) m x := by
  have h := allFF (V := V) (c := 5) (cells := cells) (g := fun d i => ((m.tally i).1, ({j ∈ (m.tally i).2 |
      ¬ ∃ a ∈ m.held i, reopens ((o d).plan q) ((o d).env e) m x i j a.1} : Finset F))) fun i => by
    cases m.held i with
    | none => exact (knows_const ()).of_fixes fun _ _ _ => by simp
    | some a =>
      exact (allF (V := V) fun j => k_reopens ho q e m x i j a.1).of_fixes fun d d' h => by simp [congrFun h]
  refine Knows.mono (h.bind (f := fun t d => settle ((o d).plan q) ((o d).env e) { m with tally := t })
    fun t => k_settle ho q e _) ?_
  omega
theorem k_spread : Knows cells (7 * wide F V) fun d => spread ((o d).plan q) ((o d).env e) m x := by
  simp only [spread_eq]
  cases q.decCoin e.s (coinIn x) with
  | none => exact knows_const _
  | some W =>
    refine Knows.mono (((k_echoed ho q e m).pair (allF (V := V) fun j => ho.slice (slices q e m (W 0) j))).map fun y =>
      (some ({ m with last := some .spread, coin := some (W 0) }, .echoed y.1,
        .spread (if Whole e m then some (y.2, shownOf q e m (W 0)) else none), fun _ => none,
        if Whole e m then slices q e m (W 0) else fun _ => none) : Out p τ)) ?_
    omega
theorem k_gather : Knows cells (7 * wide F V) fun d => gather ((o d).plan q) ((o d).env e) m x := by
  have h := allF (V := V) (c := 1) (cells := cells) (g := fun d => sliceIn ((o d).plan q) ((o d).env e) x) fun h => by
    simp only [sliceIn]
    split
    · rename_i y _ c _
      cases c with
      | none => exact knows_const _
      | some z => exact (ho.slice (some z)).of_fixes fun _ _ h => by simp only [Option.filter, h]
    · exact knows_const _
  refine Knows.mono (((k_echoed ho q e m).pair h).map fun y =>
    (if missing e m = ∅ then some 0 else q.decShown e.s (missing e m) (shownIn x)).bind fun W =>
      plain { m with last := some .gather, shown := W } (.echoed y.1)
        (.gather ((q.decCol e.s (dealers e m) y.2).map (· 0)))) ?_
  omega
theorem k_show : Knows cells 2 fun d => «show» ((o d).plan q) ((o d).env e) m x := by
  let u (W : F → Slice (F := F) τ) (g : p.Coin) (r : τ.Run) :=
    { tableOf q e m g (q.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1))) with run := r }
  show Knows cells 2 fun d => (q.decCol e.s (dealers e m) (gatherIn x)).bind fun W => m.coin.bind fun g =>
    plain { m with last := some .show, table := some (u W g (runOf ((o d).plan q) ((o d).env e) m)) } (.sid e.s)
      (.show ((o d).root (u W g (runOf ((o d).plan q) ((o d).env e) m))))
  cases q.decCol e.s (dealers e m) (gatherIn x) with
  | none => exact knows_const _
  | some W =>
    refine at_run ho q e m (c := 1) (g := fun r d => m.coin.bind fun g =>
      plain { m with last := some .show, table := some (u W g r) } (.sid e.s) (.show ((o d).root (u W g r))))
      fun r => ?_
    rcases hc : m.coin with _ | g
    · exact knows_const none
    · exact (ho.root (u W g r)).of_fixes fun _ _ h => by simp only [Option.bind_some, h]

theorem k_round : Knows cells (49 * square F V) fun d => Session.round ((o d).plan q) ((o d).env e) m x := by
  have := sizes (F := F) (V := V)
  unfold Session.round
  split
  · exact knows_const (Session.join q e m)
  · exact k_deal ho q e m x
  · exact (k_state ho q e m x).mono (by omega)
  · exact (k_answer ho q e m x).mono (by omega)
  · exact (k_file ho q e m x).mono (by omega)
  · refine Knows.mono ((k_echoed ho q e (echoM q e m x)).map fun c =>
      if #(dom (p := p) e.s (wholeIn e m x)) < 2 * p.f e.s + 1 then none
      else plain (echoM q e m x) (.echoed c) .echo) ?_
    omega
  · refine Knows.mono ((k_echoed ho q e m).map fun c =>
      if #{j ∈ members e m | ∃ a, x j = some (.echo, a)} < p.T e.s then none else
      plain { m with last := some .coin, passed := true } (.echoed c)
        (.coin (if Whole e m then some (∑ i ∈ dealers e m, ((Session.share m i).getD 0).2) else none))) ?_
    omega
  · exact (k_spread ho q e m x).mono (by omega)
  · exact (k_gather ho q e m x).mono (by omega)
  · exact (k_show ho q e m x).mono (by omega)
  · exact knows_const _
end Seed.Lz
