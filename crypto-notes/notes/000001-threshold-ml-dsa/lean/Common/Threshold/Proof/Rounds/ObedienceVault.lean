import Common.Threshold.Proof.Rounds.Obedience
/-! # The narrow vault tells obedient corrupt parties apart, and the wide one meets the premises -/
noncomputable section
namespace Common.Threshold.Rounds.Vault
open Classical Finset Function Common Common.Threshold.Witness
variable {wide : Bool}

/-- The only oracle function. -/
def g₀ : (x : Empty) → Unit := fun _ => ()
/-- The request that the coordinator sends. -/
def req (s : ℕ) : Input (scheme wide) := (Nat.pair s 0, .inl (.sign ⟨both, univ, (), ()⟩))
theorem machine_eq (p : Unit) (d : Fin 2) : machine (scheme wide) p d = some d :=
  machine_of_sole (S := scheme wide) (w := ⟨p, []⟩) fun _ => Iff.rfl
/-- Each reply is what the vault gives the machine. -/
theorem obeys_said {s : ℕ} {l} {z z' : Stage (scheme wide)} (h : Obeys g₀ (fun _ => some (req s)) l z z') (nd : l.Nodup)
    (bad : ∀ i, z.held i = none ↔ ¬ z.game.log.Corrupt i) :
    ∀ d ∈ l, z'.said d = some (wide || decide (¬ z.game.log.Corrupt d)) := by
  induction h with
  | nil => nofun
  | skip hs => exact hs.elim nofun fun q => nomatch (machine_eq _ _).symm.trans q
  | @honest d l z z' x i y c hx hm hq st o ih =>
    obtain rfl : d = i := Option.some.inj ((machine_eq _ _).symm.trans hm)
    have same : ∀ j, c.log.Corrupt j ↔ z.game.log.Corrupt j := fun j => by
      simp only [Log.Corrupt, st.events, List.mem_cons, reduceCtorEq, false_or]
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [(o.other (List.nodup_cons.1 nd).1).1]
      obtain ⟨a, -, k, -, q, sh, hy, -⟩ := st
      simp [Prog.serve, Scheme.link, vault, a] at hy
      simp [hy, a]
    · rw [ih (List.nodup_cons.1 nd).2 (fun j => (bad j).trans (same j).not.symm) e he]; simp only [same]
  | @corrupt d l z z' x i q k y q' sh hx hm hq _ hy o ih =>
    obtain rfl : d = i := Option.some.inj ((machine_eq _ _).symm.trans hm)
    have a : z.game.log.Corrupt d := not_not.1 fun n => by rw [(bad d).2 n] at hq; cases hq
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [(o.other (List.nodup_cons.1 nd).1).1]
      simp [Prog.serve, Scheme.link, vault, a] at hy
      simp [hy, a]
    · refine ih (List.nodup_cons.1 nd).2 (fun j => ?_) e he
      by_cases e : j = d
      · subst e; simp [a]
      · dsimp only; rw [@update_of_ne _ _ (_) _ _ e]; exact bad j
/-- What holds after the one session. -/
structure Facts (C : Finset (Fin 2)) (s : ℕ) (r : Record (scheme wide)) (w : Log (scheme wide)) : Prop where
  task : r.task = .sign both univ ()
  verdict : r.verdict = { sig := some (decide (∀ d, wide = true ∨ d ∉ C)) }
  bad : ∀ i, w.Corrupt i ↔ i ∈ C
  steps : ∀ i run x o n, .step i run x o n ∈ w.events → (run, x) = req s
  links : ∀ f ∈ r.frames, f.card ∉ C → f.Kept
/-- What holds before and after it. -/
def Inv (C : Finset (Fin 2)) (s : ℕ) : ℕ → Unit → Unit × (Fin 2 → Option Unit) × List (Fin 2) → Mail (scheme wide) →
    List (Record (scheme wide)) → Config (scheme wide) → Prop
  | 0, _, _, _, l, c => ∃ r, l = [r] ∧ Facts C s r c.log
  | 1, _, b, u, l, c => l = [] ∧ u = (fun _ => none) ∧ c.log.events = C.toList.map (Event.corrupt (S := scheme wide)) ∧
      ∀ i, b.2.1 i = none ↔ i ∉ C
  | _, _, _, _, _, _ => False
theorem sent_eq (s : ℕ) :
    sent (coordinator wide) s (.sign both univ ()) [] (fun _ => some (req s)) [] = fun _ => some (req s) := by
  funext d
  refine sent_some.2 ⟨rfl, by simp [Task.parties, Task.old], congrArg Prod.fst (Nat.unpair_pair s 0), fun y e => ⟨?_, nofun⟩⟩
  cases e; exact ⟨rfl, rfl, subset_rfl⟩
theorem wins (C : Finset (Fin 2)) (s : ℕ) (win : ℕ → Goal (scheme wide) (List (Record (scheme wide))))
    (h : ∀ r (c : Config (scheme wide)), Facts C s r c.log → Sure g₀ (win s [r] c)) :
    (coordinator wide).adv (obedient s (task wide)) (model wide) .closed C 1 win = 1 := by
  refine adv_eq_one (g := g₀) (K := coordinator wide) (M := model wide) (obedient s (task wide)) C 1 win (Inv C s)
    (fun r _ => ?_) ?_ ?_
  · refine ⟨rfl, rfl, rfl, fun i => ?_⟩
    simp only [obedient]
    split_ifs <;> simp [*]
  · intro k m ⟨p, held, L⟩ u l c hI y hy
    cases k with
    | succ k => exact hI.elim
    | zero =>
      obtain ⟨rfl, rfl, ev, hb⟩ := hI
      obtain rfl := (guarded_pure _ _ _).1 hy
      intro y hy
      have cor : ∀ i, c.log.Corrupt i ↔ i ∈ C := fun i => by simp [Log.Corrupt, ev]
      have bad : ∀ i, held i = none ↔ ¬ c.log.Corrupt i := fun i => (hb i).trans (cor i).not.symm
      have set : Settled (coordinator wide) s [] (fun _ => none) c :=
        ⟨⟨nofun, nofun, fun i run y _ ⟨o, n, q⟩ => by simp [ev] at q⟩, nofun⟩
      obtain ⟨-, -, ob⟩ := obeys_round (g := g₀) (K := coordinator wide) (s := s) (M := model wide) (fun _ _ _ _ _ => trivial)
        (next := task wide) (t := .sign both univ ()) (l := []) (ask := fun _ => some (req s)) (z := (fun _ => none, [], c))
        set bad hy
      have pl := plays_of_guarded _ _ _ y hy
      have e := sent_eq (wide := wide) s
      dsimp only at ob
      rw [e] at ob
      have all : ∀ d : Fin 2, d ∈ (Task.sign both univ () : Task types).parties.toList := fun d => by
        simp [Task.parties, Task.old]
      have said := obeys_said ob (Finset.nodup_toList _) bad
      refine ⟨_, rfl, rfl, congrArg (fun b => ({ sig := some b } : Verdict types)) (decide_eq_decide.2 (forall_congr' fun d => ?_)),
        fun i => (ob.corrupt_iff i).trans (cor i), fun i run x o n q => ?_, fun f hf hc => ?_⟩
      · obtain ⟨_, -, a, -⟩ := frame_of_sent (said := y.1.1.1) (congrFun e d) pl
        refine (Iff.of_eq (congrArg (· = some true) (a.trans (said d (all d))))).trans ?_
        simp [cor]
      · rcases ob.events _ q with q | ⟨d, -, x, hx, j, -, o', n', q⟩
        · simp [ev] at q
        · cases hx; cases q; rfl
      · obtain ⟨-, a, b⟩ := mem_framesOf.1 ((List.mem_append.1 (show f ∈ _ ++ [] from hf)).resolve_right List.not_mem_nil)
        obtain ⟨z, c₁, c₂⟩ := ((ob.kept (Finset.nodup_toList _) (all f.card)).2 _ rfl _ (machine_eq _ _)).2 ((hb _).2 hc)
        rw [Frame.Kept, show f.step = _ from (Prod.ext_iff.1 (Option.some.inj ((due_sub a).symm.trans c₁))).2, b.trans c₂]
        rfl
  · rintro m b u l c ⟨r, rfl, f⟩
    exact h r c f
theorem sure_pure {P : Prop} (h : P) : Sure g₀ (pure P) := fun v hv => by
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hv
  exact hv ▸ h
theorem bears : Bears (model wide) (task wide) {1} := fun p l c _ hc => by
  obtain rfl : c = both.com := by
    rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, -⟩
    · cases hx; rfl
    · cases hx
  suffices ∀ X : Finset (Fin 2), X = {1} → (model wide).tolerates both.com X from
    ⟨by simp [both], this _ (by ext x; fin_cases x <;> simp [both])⟩
  rintro _ rfl
  simp [model, Model.static, both]

/-! ## The narrow vault -/
theorem signs_none (s : ℕ) : (coordinator false).adv (obedient s (task false)) (model false) .closed ∅ 1 (signs false) = 1 :=
  wins ∅ s _ fun r _ f => sure_pure ⟨r, rfl, by simp [f.verdict]⟩
theorem signs_one (s : ℕ) : (coordinator false).adv (obedient s (task false)) (model false) .closed {1} 1 (signs false) = 0 := by
  have a := wins (wide := false) {1} s (fun s l c => Not <$> signs false s l c) fun r _ f => sure_pure fun ⟨r', a, b⟩ => by
    cases a; simp [f.verdict] at b
  have := Env.pr_not Env.closed ((model false).game {1} (signs false s) ((coordinator false).beside (obedient s (task false)) 1))
  rw [Model.game, map_bind] at this
  have b : 1 = 1 - (coordinator false).adv (obedient s (task false)) (model false) .closed {1} 1 (signs false) := a.symm.trans this
  linarith
theorem signs_seen (s : ℕ) (C : Finset (Fin 2)) :
    (coordinator false).adv (obedient s (task false)) (model false) .closed C 1 (signs false) = Env.closed.Pr
      ((fun y => ∃ r ∈ y.2.head?, r.verdict.sig = some true) <$> seen (coordinator false) (model false) s (task false) 1 C) := by
  rw [seen, Functor.map_map, ← bind_pure_comp]
  refine congrArg (fun k => Env.closed.Pr (_ >>= k)) (funext fun y => congrArg pure (propext ?_))
  obtain ⟨_ | ⟨r, l⟩, c⟩ := y <;> simp [Record.bare]
theorem not_even : ¬ Impartial (scheme false) := fun h => by
  have := h (fun _ => False) (fun _ => True) 0 () ()
  simp [vault] at this
theorem loses : VaultLoses := by
  refine ⟨fun bad bad' i x s a b => by simp [vault, a, b], not_even, fun _ _ _ _ => rfl, bears, fun name =>
    ⟨fun _ _ _ _ _ => trivial, signs_none name, signs_one name, fun e => ?_, fun B C n need => ?_⟩⟩
  · have := signs_one name
    rw [signs_seen, e, ← signs_seen, signs_none] at this
    exact one_ne_zero this
  · refine (Env.Pr_fixed g₀ _).trans ?_
    rw [fixed_false_of_support g₀ fun a ha => leaves_support g₀ (P := fun v => ¬ v) _ ?_ a ha, ENNReal.toReal_zero]
    refine leaves_bind _ _ (leaves_all _ ?_)
    rintro ⟨_ | ⟨r, l⟩, c⟩
    · exact not_false
    · exact leaves_bind _ _ (leaves_all _ fun d q => not_even q.2.2.1)

/-! ## The wide vault -/
theorem even : Impartial (scheme true) := fun _ _ _ _ _ => rfl
theorem served_none (s : ℕ) : (coordinator true).adv (obedient s (task true)) (model true) .closed ∅ 1
    ((coordinator true).servedInOrder (model true) {}) = 1 := by
  refine wins ∅ s _ fun r c f v hv => ?_
  rw [Coordinator.servedInOrder, fixed_map, PMF.mem_support_map_iff] at hv
  obtain ⟨v, hv, rfl⟩ := hv
  have clean : ∀ d : Fin 2, c.log.Clean d := fun d => ⟨⟨d, rfl, trivial⟩, fun ⟨i, _, q⟩ => by simpa using (f.bad i).1 q⟩
  have nore : ∀ i run h new a, ¬ c.log.Started i run (.reshare h new a) := fun i run h new a ⟨o, n, q⟩ => by
    have := f.steps _ _ _ _ _ q; simp [req] at this
  have none : ∀ {P : Fin 2 → Prop} [DecidablePred P], (∀ d, ¬ P d) → (model true).tolerates both.com {d ∈ both.com.parties | P d} :=
    fun n => by rw [Finset.filter_false_of_mem fun d _ => n d]; simp [model, Model.static, both]
  refine ⟨goal_sure ?_ (fun _ x hx q => .inl (f.links x (by simpa using hx) (by simp))) (fun d hd => sure_pure ?_) v hv,
    orderly_of_none (by simp [f.task, Task.new])⟩
  · rw [f.task]
    refine ⟨fun _ _ => id, nofun, fun x hx => ?_⟩
    cases hx
    refine ⟨none fun d => not_not.2 (clean d), ⟨both, rfl, .inl rfl, fun k q => ?_⟩, fun i run h new a q => absurd q (nore _ _ _ _ _)⟩
    cases q with
    | first => exact none fun d => not_not.2 ⟨(clean d).1, fun ⟨i, e, q, _⟩ => (clean d).2 ⟨i, e, q⟩⟩
    | next _ ag => obtain ⟨a, _, -, i, -, run, q⟩ := ag; exact absurd q (nore _ _ _ _ _)
  · simp only [Coordinator.done, f.task, f.verdict, Option.elim_some, Pg.pure_eq, fixed_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    refine ⟨even, ?_, by simp [Task.Has, f.task, Task.old, Task.new, both], by simp [hd], ⟨both, (), f.task⟩, by simp [f.verdict], fun d _ => ⟨(clean d).1, fun q => ⟨q, fun x hx _ => ?_, ?_⟩⟩⟩
    · simp [Coordinator.Due, f.task, Task.old, Task.new, both]
    · rw [f.task] at hx; cases hx
      unfold Record.Had; rw [f.task]; rfl
    · exact fun q => q.2
theorem small (c : Committee types) (B : Finset (Fin 2)) (h : (model true).tolerates c B) : #B < c.T := h.1
theorem wide_served : WideVaultIsServed :=
  ⟨even, fun _ _ _ _ => rfl, small, bears, nofun, fun _ _ => rfl, fun name => ⟨fun _ _ _ _ _ => trivial, served_none name,
    le_antisymm (Env.pr_le_one _ _) ((served_none name).symm.trans_le (served_beside_corrupt _ _ _ .closed name _ 1 {1} {} even
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => rfl) small bears nofun).1)⟩⟩
end Common.Threshold.Rounds.Vault
