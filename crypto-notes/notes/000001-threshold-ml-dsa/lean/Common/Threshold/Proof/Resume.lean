import Common.Threshold.Statement.Resume
import Common.Threshold.Proof.Schnorr
/-! # Proofs on snapshots that resume inside a run -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

/-- With restores, a machine takes a message of the run under which its record holds the inner run. -/
theorem restoring_hear {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {bad : τ.Id → Prop} {i : τ.Id} {run : ℕ}
    {y : S.In} {c : S.Coins} {o : S.Out} {n : List (Note τ)} {s' : S.State} {z : S.Shared}
    (f : S.State → S.State) (keeps : S.State → ℕ → Bool) (hi : ¬ bad i) (s : S.State × (ℕ → Option ℕ))
    (h : τ.Id → List (S.State × (ℕ → Option ℕ))) (held : s.2 run.unpair.1 = some run)
    (e : S.step i run.unpair.1 (.inr y) c s.1 = pure ((o, n), s')) :
    ((S.restoring f keeps).step i run (.inr (.inl y)) c s).serve ((S.restoring f keeps).link bad i) (z, h) =
      .ret (((some o, n), s', s.2), z, update h i (s :: h i)) := by
  simp only [Scheme.restoring, e, held, if_true]
  show Prog.ret (_, z, (Store.serve true bad (some i) (.put s) h).2) = _
  simp only [Store.serve, if_neg hi]

theorem default_closes_runs : DefaultClosesRuns := by
  intro τ O RO S f bad i run run' n c c' s z h p y hi hp
  refine ⟨_, restoring_back f _ hi s h n p hp, rfl, ?_⟩
  simp [Scheme.restoring]
  rfl

theorem resume_breaks : ResumeBreaks := by
  intro F G O _ _ _ RO b D e keys coins E he
  refine breaks_of _ (static_below _) E ∅ _ (leaves_play _ _ keys
    (fun k => (k • b, fun _ => ((k, none), fun _ => none), (), fun _ => [])) rfl fun k => ?_)
  unfold again
  have u0 : (Nat.unpair 0).1 = 0 := congrArg Prod.fst (Nat.unpair_pair 0 0)
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial (fun _ _ _ _ => List.not_mem_nil) ((k, none), fun _ => none) rfl
    (fun c : F => some (some (c • b, 0))) (.inl []) _ _ (fun c _ hi => restoring_start
      (S := twoRounds (O := O) (RO := RO) b e keys coins) (z := ()) id _ hi ((k, none), fun _ => none) _ rfl
      (congrArg pure (if_pos ⟨rfl, rfl⟩))) fun (n : F) => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial nofun _ (upd_self _ _ _)
    (fun _ => some (some (n • b, n + e (n • b + 0) 0 * k))) (.inl [.release ()]) _ _ (fun c _ hi => restoring_hear
      (S := twoRounds (O := O) (RO := RO) b e keys coins) (z := ()) id _ hi _ _ (by simp) (congrArg pure (if_pos rfl))) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial nofun _ (upd_self _ _ _) (fun _ => none) (.inl []) _ _
    (fun _ _ hi => restoring_back (S := twoRounds (O := O) (RO := RO) b e keys coins) (z := ()) id _ hi _ _ 0
      ((k, some ((Nat.unpair 0).1, n, 0)), update (fun _ => none) (Nat.unpair 0).1 (some 0)) (by rw [upd_self]; rfl)) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial nofun _ (upd_self _ _ _)
    (fun _ => some (some (n • b, n + e (n • b + D) 0 * k))) (.inl [.release ()]) _ _ (fun c _ hi => restoring_hear
      (S := twoRounds (O := O) (RO := RO) b e keys coins) (z := ()) id _ hi _ _ (by simp) (congrArg pure (if_pos rfl))) fun _ => ?_
  refine ⟨?_, Or.inl rfl, fit_of_clean _ _ _ Nat.one_pos (fun _ => ⟨false, rfl⟩) ?_, ?_, ?_⟩
  · show Accepts b e (k • b) 1 (signWith b e (((n + e (n • b + 0) 0 * k) - (n + e (n • b + D) 0 * k)) /
      (e (n • b + 0) 0 - e (n • b + D) 0)) 0 1)
    have := sub_ne_zero.mpr (he (n • b))
    rw [show ((n + e (n • b + 0) 0 * k) - (n + e (n • b + D) 0 * k)) / (e (n • b + 0) 0 - e (n • b + D) 0) = k by
      rw [div_eq_iff this]; ring]
    exact accepts_signWith b e k 0 1
  · rintro i (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩)
  · rintro i run h new aux ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩
  · rintro i run q ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩ <;> simp [forge]

theorem lost_count_breaks : LostCountBreaks := by
  intro F G O _ _ _ RO b e keys prf E he
  refine breaks_of _ (static_below _) E ∅ _ (leaves_play _ _ keys
    (fun k => (k • b, fun _ => ((k, 0), fun _ => none), (), fun _ => [])) rfl fun k => ?_)
  unfold restart
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial (fun _ _ _ _ => List.not_mem_nil) ((k, 0), fun _ => none) rfl
    (fun _ => some (some (signWith b e k (prf k false 0) 0))) (.inl [.release ()]) _ _ (fun c _ hi => restoring_start
      (S := counting (O := O) (RO := RO) b e keys prf) (z := ()) _ _ hi ((k, 0), fun _ => none) _ rfl
      (congrArg pure (if_pos ⟨rfl, rfl⟩))) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial nofun _ (upd_self _ _ _) (fun _ => none) (.inl [])
    (fun _ => ((k, 0), fun _ => none)) _ (fun _ _ _ => rfl) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial
    (fun _ t o n h => by rcases h with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) _ (upd_self _ _ _)
    (fun _ => some (some (signWith b e k (prf k false 0) 1))) (.inl [.release ()]) _ _ (fun c _ hi => restoring_start
      (S := counting (O := O) (RO := RO) b e keys prf) (z := ()) _ _ hi ((k, 0), fun _ => none) _ rfl
      (congrArg pure (if_pos ⟨rfl, rfl⟩))) fun _ => ?_
  refine ⟨?_, Or.inl rfl, fit_of_clean _ _ _ Nat.one_pos (fun _ => ⟨false, rfl⟩) ?_, ?_, ?_⟩
  · show Accepts b e (k • b) 2 (signWith b e (extract e (signWith b e k (prf k false 0) 0) (signWith b e k (prf k false 0) 1)) 0 2)
    rw [extract_signWith b e he]; exact accepts_signWith b e k 0 2
  · rintro i (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩)
  · rintro i run h new aux ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩
  · rintro i run q ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ <;> simp [forge]

section
variable {τ : Types} {O β : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The configuration after a step. -/
def stepped (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (o : S.Out) (n : List (Note τ)) (s : S.State)
    (z : S.Shared) : Config S :=
  ⟨g.log.add (.step i run x o n), update g.state i s, z⟩
/-- A property of configurations that the set-up gives and each move keeps holds at the end of each play. -/
theorem always_of {barred : Set S.In} {P : Log S → Prop}
    (idle : ∀ bad c x z, (∀ i ∈ c, bad i) → Leaves (·.2 = z) (S.ideal bad c x z))
    (d : PMF β) (j : β → τ.Pub × (τ.Id → S.State) × S.Shared) (hs : S.setup = j <$> sample d) (I : β → Config S → Prop)
    (first : ∀ k, I k ⟨⟨(j k).1, []⟩, (j k).2.1, (j k).2.2⟩)
    (fall : ∀ k g i, I k g → I k { g with log := g.log.add (.corrupt i) })
    (step : ∀ k g i run x c, I k g → ¬ g.log.Corrupt i → (x.isLeft → ∀ t, ¬ g.log.Started i run t) →
      (∀ y ∈ barred, x ≠ .inr y) → ∃ o n s z,
        (S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared = .ret (((o, n), s), z) ∧
        I k (stepped g i run x o n s z))
    (last : ∀ k g, I k g → P g.log) : Always S barred P := by
  intro M E C α A bars
  refine pr_one E _ (leaves_bind _ _ ?_)
  unfold Model.play
  rw [hs]
  intro k
  have start : ∀ l : List τ.Id, I k ⟨⟨(j k).1, l.map .corrupt⟩, (j k).2.1, (j k).2.2⟩ := fun l => by
    induction l with
    | nil => exact first k
    | cons i l ih => exact fall k _ i ih
  refine leaves_mono _ (leaves_serve M.answer (I k) (fun x g hg => ?_) _ _ (start _)) fun r hr => last k _ hr
  cases x with
  | oracle x => exact fun _ => hg
  | ideal c x =>
    simp only [Model.answer]
    split_ifs with h
    · exact leaves_map _ _ (leaves_mono _ (idle _ c x _ h) fun r (hr : r.2 = _) => by rw [hr]; exact hg)
    · exact hg
  | corrupt i => simp only [Model.answer]; split_ifs; exacts [fall k g i hg, hg]
  | step i run x =>
    simp only [Model.answer]
    split_ifs with h
    · refine leaves_bind _ _ fun c => ?_
      obtain ⟨o, n, s, z, hy, hI⟩ := step k g i run x c hg h.1 h.2.2 fun y hy e => bars _ _ _ y hy (e ▸ h.2.1)
      show Leaves _ ((S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared >>= _)
      rw [hy]
      exact hI
    · exact hg

/-- The store does nothing for the adversary. -/
theorem store_idle (none : S.Ask → False) (f : S.State → S.State) (keeps : S.State → ℕ → Bool) (bad c x z) (h : ∀ i ∈ c, bad i) :
    Leaves (·.2 = z) ((S.restoring f keeps).ideal bad c x z) := by
  rcases x with x | (x | ⟨j, n⟩)
  · exact (none x).elim
  all_goals
    show (z.1, (Store.serve true bad c _ z.2).2) = z
    cases c with
    | none => rfl
    | some i => simp only [Store.serve, h i rfl, true_or, if_true]; rfl

/-- What a step under restores that close each open run does, if the scheme's own step is the function `F`. -/
theorem closing_step {i : τ.Id} {c : S.Coins} (F : ℕ → Command τ ⊕ S.In → S.State → (S.Out × List (Note τ)) × S.State)
    (hF : ∀ run x s, S.step i run x c s = pure (F run x s)) {bad : τ.Id → Prop} (hi : ¬ bad i) (run : ℕ)
    (x : Command τ ⊕ S.In ⊕ ℕ) (s : S.State × (ℕ → Option ℕ)) (z : S.Shared × (τ.Id → List (S.State × (ℕ → Option ℕ)))) :
    ∃ o n s' z', ((S.restoring id).step i run x c s).serve ((S.restoring id).link bad i) z = .ret (((o, n), s'), z') ∧
      ((o = none ∧ n = [] ∧ z' = z ∧ (s' = s ∨ s' = (s.1, fun _ => none) ∨
          (∃ m, x = .inr (.inr (m + 1))) ∧ ∃ p ∈ z.2 i, s' = (p.1, fun _ => none))) ∨
        z'.2 = update z.2 i (s :: z.2 i) ∧ ∃ y m, o = some (F run.unpair.1 y s.1).1.1 ∧ n = (F run.unpair.1 y s.1).1.2 ∧
          s' = ((F run.unpair.1 y s.1).2, m) ∧
          ((∃ t, x = .inl t ∧ y = .inl t ∧ m = update s.2 run.unpair.1 (some run)) ∨
            ∃ v, x = .inr (.inl v) ∧ y = .inr v ∧ m = s.2 ∧ s.2 run.unpair.1 = some run)) := by
  obtain ⟨z, h⟩ := z
  rcases x with t | v | _ | m
  · rcases held : s.2 run.unpair.1 with _ | r
    · exact ⟨_, _, _, _, restoring_start id _ hi s h held (hF _ _ _), .inr ⟨rfl, _, _, rfl, rfl, rfl, .inl ⟨t, rfl, rfl, rfl⟩⟩⟩
    · exact ⟨none, [], s, (z, h), by simp only [Scheme.restoring, held, Option.isSome_some, if_true]; rfl,
        .inl ⟨rfl, rfl, rfl, .inl rfl⟩⟩
  · by_cases held : s.2 run.unpair.1 = some run
    · exact ⟨_, _, _, _, restoring_hear id _ hi s h held (hF _ _ _), .inr ⟨rfl, _, _, rfl, rfl, rfl, .inr ⟨v, rfl, rfl, rfl, held⟩⟩⟩
    · exact ⟨none, [], s, (z, h), by simp only [Scheme.restoring, if_neg held]; rfl, .inl ⟨rfl, rfl, rfl, .inl rfl⟩⟩
  · exact ⟨_, _, _, _, rfl, .inl ⟨rfl, rfl, rfl, .inr (.inl rfl)⟩⟩
  · rcases hp : (h i)[m]? with _ | p
    · refine ⟨none, [], s, (z, h), ?_, .inl ⟨rfl, rfl, rfl, .inl rfl⟩⟩
      have get : Store.serve true bad (some i) (.get i m) h = (none, h) := by simp [Store.serve, hi, hp]
      show Prog.ret (((none, []), ((Store.serve true bad (some i) (.get i m) h).1.map fun p =>
        (id p.1, fun k => if false then p.2 k else none)).getD s), z, (Store.serve true bad (some i) (.get i m) h).2) = _
      rw [get]
      rfl
    · exact ⟨_, _, _, _, restoring_back id _ hi s h m p hp,
        .inl ⟨rfl, rfl, rfl, .inr (.inr ⟨⟨m, rfl⟩, p, List.mem_of_getElem? hp, rfl⟩)⟩⟩

/-- A property of each machine's value after an update. -/
theorem each_update {Y : Type} {Q : τ.Id → Y → Prop} {st : τ.Id → Y} {i : τ.Id} {v : Y} (a : Q i v) (c : ∀ j ≠ i, Q j (st j)) (j) :
    Q j (update st i v j) := by
  by_cases h : j = i
  · rw [h, upd_self]; exact a
  · rw [upd_ne _ h]; exact c j h
end

/-- A property of each event and the events before it passes to a longer list. -/
theorem each_cons {X : Type} {Q : List X → X → Prop} {l : List X} {a : X}
    (h : ∀ y before, y :: before <:+ l → Q before y) (ha : Q l a) : ∀ y before, y :: before <:+ a :: l → Q before y :=
  fun y before e => (List.suffix_cons_iff.1 e).elim (fun e => by cases e; exact ha) (h y before)

theorem count_never_repeats : CountNeverRepeats := by
  intro F G O _ _ _ RO b e keys prf
  let I (k : F) (g : Config (recalling (O := O) (RO := RO) b e keys prf)) : Prop :=
    g.log.pub = k • b ∧ (∀ i, (g.state i).1 = (k, signed b e keys i g.log.events)) ∧
      ∀ y before, y :: before <:+ g.log.events → Counted b e keys prf k before y
  refine always_of (store_idle (fun x : Empty => x.elim) _ _) keys (fun k => (k • b, fun _ => ((k, 0), fun _ => none), (), fun _ => [])) rfl I
    (fun k => ⟨rfl, fun _ => rfl, by simp⟩) (fun k g i h => ⟨h.1, h.2.1, each_cons h.2.2 trivial⟩)
    (fun k g i run x c h hi _ free => ?_) fun k g h => ⟨k, h.1, h.2.2⟩
  obtain ⟨o, n, s, z, does, what⟩ := closing_step (S := counting (O := O) (RO := RO) b e keys prf) (i := i) (c := c) _
    (fun _ _ _ => rfl) hi run x (g.state i) g.shared
  refine ⟨o, n, s, z, does, ?_⟩
  have up (l : List (Event (recalling (O := O) (RO := RO) b e keys prf))) (a : s.1 = (k, signed b e keys i l))
      (a' : ∀ j ≠ i, signed b e keys j l = signed b e keys j g.log.events) (j) :=
    each_update (τ := SchnorrTypes F G Unit) (Q := fun j (v : (recalling (O := O) (RO := RO) b e keys prf).State) =>
      v.1 = (k, signed b e keys j l)) (st := g.state) a (fun j ji => (h.2.1 j).trans (by rw [a' j ji])) j
  have quiet {m} (a : s = ((g.state i).1, m)) : I k (stepped g i run x (some none) [] s z) :=
    ⟨h.1, up _ (by rw [a]; exact h.2.1 i) fun _ _ => rfl, each_cons h.2.2 trivial⟩
  rcases what with ⟨rfl, rfl, -, same⟩ | ⟨-, y, m, rfl, rfl, hs, ⟨t, rfl, rfl, -⟩ | ⟨v, -⟩⟩
  · refine ⟨h.1, up _ ?_ fun _ _ => rfl, each_cons h.2.2 trivial⟩
    rcases same with rfl | rfl | ⟨⟨m, rfl⟩, -⟩
    exacts [h.2.1 i, h.2.1 i, (free _ ⟨m, rfl⟩ rfl).elim]
  · rcases t with _ | _ | r | _ | _
    · exact quiet hs
    · exact quiet hs
    · by_cases o : Own ((g.state i).1.1 • b) r
      · simp only [if_pos o] at hs ⊢
        refine ⟨h.1, up _ ?_ fun j ji => ?_, each_cons h.2.2 ⟨r, rfl, by simpa [h.2.1 i] using o, by simp [h.2.1 i]⟩⟩
        · simp [hs, h.2.1 i, signed, stepped, Log.add]
        · simp [signed, stepped, Log.add, Ne.symm ji]
      · simp only [if_neg o] at hs ⊢
        exact quiet hs
    · exact quiet hs
    · exact quiet hs
  · exact v.elim

theorem one_answer : OneAnswer := by
  intro F G O _ _ _ RO b e keys coins
  let Open (l : List (Event (closing (O := O) (RO := RO) b e keys coins))) (i : Bool)
      (s : (closing (O := O) (RO := RO) b e keys coins).State) : Prop :=
    ∀ run c m, s.1.2 = some (run.unpair.1, c, m) → s.2 run.unpair.1 = some run →
      (∀ y σ n, .step i run (.inr y) (some (some σ)) n ∉ l) ∧
        ∃ r : Request _, .step i run (.inl (.sign r)) (some (some (c • b, 0))) [] ∈ l ∧ r.msg = m
  let I (k : F) (g : Config (closing (O := O) (RO := RO) b e keys coins)) : Prop :=
    g.log.pub = k • b ∧ (∀ i, (g.state i).1.1 = k ∧ Open g.log.events i (g.state i)) ∧ (∀ i, ∀ p ∈ g.shared.2 i, p.1.1 = k) ∧
      ∀ y before, y :: before <:+ g.log.events → Once b e keys coins k before y
  have still {l j s y} (h : Open l j s) (hy : ∀ run v σ n, .step j run (.inr v) (some (some σ)) n ≠ y) : Open (y :: l) j s :=
    fun run c m w w' => ⟨fun v σ n u => (List.mem_cons.1 u).elim (hy run v σ n) ((h run c m w w').1 v σ n),
      (h run c m w w').2.imp fun _ v => ⟨List.mem_cons_of_mem _ v.1, v.2⟩⟩
  refine always_of (store_idle (fun x : Empty => x.elim) _ _) keys (fun k => (k • b, fun _ => ((k, none), fun _ => none), (), fun _ => [])) rfl I
    (fun k => ⟨rfl, fun _ => ⟨rfl, nofun⟩, nofun, by simp⟩)
    (fun k g i h => ⟨h.1, fun j => ⟨(h.2.1 j).1, still (h.2.1 j).2 nofun⟩, h.2.2.1, each_cons h.2.2.2 trivial⟩)
    (fun k g i run x c h hi new _ => ?_) fun k g h => ⟨k, h.1, h.2.2.2⟩
  obtain ⟨o, n, s, z, does, what⟩ := closing_step (S := twoRounds (O := O) (RO := RO) b e keys coins) (i := i) (c := c) _
    (fun _ _ _ => rfl) hi run x (g.state i) g.shared
  refine ⟨o, n, s, z, does, ?_⟩
  have up {o n} (a : s.1.1 = k) (a' : Open (.step i run x o n :: g.log.events) i s) (j) :=
    each_update (τ := SchnorrTypes F G Unit) (Q := fun j (v : (closing (O := O) (RO := RO) b e keys coins).State) =>
      v.1.1 = k ∧ Open (.step i run x o n :: g.log.events) j v) (st := g.state) ⟨a, a'⟩
      (fun j ji => ⟨(h.2.1 j).1, still (h.2.1 j).2 fun _ _ _ _ v => by cases v; exact ji rfl⟩) j
  rcases what with ⟨rfl, rfl, rfl, same⟩ | ⟨hz, y, m, rfl, rfl, hs, how⟩
  · refine ⟨h.1, up ?_ ?_, h.2.2.1, each_cons h.2.2.2 (by cases x <;> trivial)⟩
    · rcases same with rfl | rfl | ⟨-, p, hp, rfl⟩
      exacts [(h.2.1 i).1, (h.2.1 i).1, h.2.2.1 i p hp]
    · rcases same with rfl | rfl | ⟨-, p, hp, rfl⟩
      exacts [still (h.2.1 i).2 nofun, nofun, nofun]
  have kept (j) : ∀ p ∈ z.2 j, p.1.1 = k := by
    rw [hz]
    exact each_update (τ := SchnorrTypes F G Unit) (Q := fun _ (l : List (closing (O := O) (RO := RO) b e keys coins).State) =>
      ∀ p ∈ l, p.1.1 = k) (List.forall_mem_cons.2 ⟨(h.2.1 i).1, h.2.2.1 i⟩) (fun j _ => h.2.2.1 j) j
  have dropped (a : s = (((g.state i).1.1, none), m)) : I k (stepped g i run x (some none) [] s z) :=
    ⟨h.1, up (by rw [a]; exact (h.2.1 i).1) (by rw [a]; exact nofun), kept, each_cons h.2.2.2 (by cases x <;> trivial)⟩
  rcases how with ⟨t, rfl, rfl, rfl⟩ | ⟨D, rfl, rfl, rfl, ran⟩
  · rcases t with _ | _ | r | _ | _
    · exact dropped hs
    · exact dropped hs
    · by_cases o : Own ((g.state i).1.1 • b) r
      · simp only [if_pos o] at hs ⊢
        subst hs
        refine ⟨h.1, up (h.2.1 i).1 fun run' c' m w w' => ?_, kept, each_cons h.2.2.2 ⟨r, c, rfl, (h.2.1 i).1 ▸ o, rfl⟩⟩
        obtain ⟨u, w⟩ := Prod.mk.inj (Option.some.inj w)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj w
        obtain rfl : run = run' := by simpa [← u] using w'
        refine ⟨fun v σ n u => ?_, r, List.mem_cons_self, rfl⟩
        obtain ⟨l, l', s⟩ := List.append_of_mem ((List.mem_cons.1 u).resolve_left nofun)
        obtain ⟨-, D, r', c', -, v', -⟩ := h.2.2.2 _ l' ⟨l, s.symm⟩
        exact new rfl _ ⟨_, _, s ▸ List.mem_append_right _ (List.mem_cons_of_mem _ v')⟩
      · simp only [if_neg o] at hs ⊢
        exact dropped hs
    · exact dropped hs
    · exact dropped hs
  · have quiet (a : s = g.state i) : I k (stepped g i run (.inr (.inl D)) (some none) [] s z) :=
      ⟨h.1, up (by rw [a]; exact (h.2.1 i).1) (by rw [a]; exact still (h.2.1 i).2 nofun), kept, each_cons h.2.2.2 trivial⟩
    rcases held : (g.state i).1.2 with _ | ⟨run', n, m⟩
    · simp only [held] at hs ⊢
      exact quiet hs
    · by_cases same : run.unpair.1 = run'
      · subst same
        simp only [held, if_true] at hs ⊢
        obtain ⟨first, r, v, rfl⟩ := (h.2.1 i).2 run n m held ran
        exact ⟨h.1, up (by rw [hs]; exact (h.2.1 i).1) (by rw [hs]; exact nofun), kept,
          each_cons h.2.2.2 ⟨first, D, r, n, rfl, v, by rw [(h.2.1 i).1]⟩⟩
      · simp only [held, if_neg same] at hs ⊢
        exact quiet hs
end Common.Threshold.Witness
