import Common.Threshold.Proof.Rounds.Keys.ControlsLose
import Common.Threshold.Proof.Rounds.Twin
/-! # The toy of keys: a share that is bound to one link does not pass on -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G α : Type} [Field F] [AddCommGroup G] [Module F G] {Φ : Setting F G 1} {φ : Flaw} {g : Hash G → F}
  {aside : History F G 1 → List (Input (scheme Φ φ))} {rule : History F G 1 → Task (types F G 1)}
  {t : Task (types F G 1)} {l : List (Record (scheme Φ φ))}

/-- With one honest party, obedient cheaters do what the carrier does when it drops nothing. -/
theorem runs_of_goes {next} {p : Code Φ φ α} {z Q} (h : Goes g (fun _ => False) aside rule t l p z Q) :
    Runs g (coordinator Φ φ) (model Φ φ) t l (obedient 0 next) p ((), fun _ => none, t.parties.toList) z fun a b z =>
      b.2.1 = (fun _ => none) ∧ Q a z := by
  induction p generalizing z with
  | ret a => exact ⟨rfl, h⟩
  | draw p k ih => exact fun a ha => ih a (h a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h
    | net x =>
      simp only [Goes, Runs] at h ⊢
      split_ifs at h ⊢
      exacts [fun r hr => ih _ (h r hr), ih _ h]
    | round ask =>
      intro y hy
      obtain ⟨a, ha, rfl⟩ := (guarded_map (fun y : _ × _ => (y.1, (), y.2, t.parties.toList))
        (t.parties.toList.foldlM (obeyAt (S := scheme Φ φ) () (sent (coordinator Φ φ) 0 t l ask z.2.1)) (fun _ => none, fun _ => none)) _ _).1 hy
      suffices ∃ y' ∈ (guarded g (coordinator Φ φ) 0 (model Φ φ) (z.2.1.flatten ++ l.flatMap (·.frames))
          ((carrier φ (fun _ => False) aside rule).answer (sent (coordinator Φ φ) 0 t l ask z.2.1) ())
          (opened (coordinator Φ φ) 0 t l ask z.2.1 z.1) z.2.2).support,
          a = (((y'.1.1.1, fun _ => none), y'.1.2), y'.2) by
        obtain ⟨y', hy', rfl⟩ := this
        exact ih _ (h y' hy')
      unfold carrier
      dsimp only
      cases e : sent (coordinator Φ φ) 0 t l ask z.2.1 0 with
      | none =>
        have idle : ∀ (L : List (Fin 1)) v, L.foldlM (obeyAt (S := scheme Φ φ) () (sent (coordinator Φ φ) 0 t l ask z.2.1)) v = pure v := by
          intro L v
          induction L with
          | nil => rfl
          | cons d L ih =>
            rw [List.foldlM_cons, obeyAt, dif_neg fun q => by rw [Subsingleton.elim d 0, e] at q; exact nomatch q.1]
            exact ih
        rw [idle, guarded_pure] at ha
        exact ⟨_, (guarded_pure _ _ _).2 rfl, ha⟩
      | some x =>
        rw [all_of_mem (sent_some.1 e).2.1, list_one, List.foldlM_cons, guarded_bind] at ha
        obtain ⟨b, hb, ha⟩ := ha
        obtain rfl := (guarded_pure _ _ _).1 ha
        rw [obeyAt, dif_pos ⟨by rw [e]; rfl, 0, rfl⟩] at hb
        dsimp only at hb
        generalize Exists.choose _ = i at hb
        obtain rfl := Subsingleton.elim i 0
        obtain ⟨r, hr, rfl⟩ := (guarded_map _ _ _ _).1 hb
        generalize hx : Option.get _ _ = x' at hr
        obtain rfl : x' = x := by rw [← hx]; exact Option.get_of_eq_some _ e
        dsimp only
        rw [if_neg id]
        exact ⟨_, (guarded_map _ _ _ _).2 ⟨r, hr, rfl⟩, Prod.ext (Prod.ext (Prod.ext (fun_one (by simp; rfl)) rfl) rfl) rfl⟩
theorem obeys_one {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {g : (x : O) → RO x} {ask d} {z z' : Stage S}
    (o : Obeys g ask [d] z z') {x i} (hx : ask d = some x) (hm : machine S z.game.log.pub d = some i) (hq : z.held i = none) :
    ∃ y, Steps g z.game i x.1 x.2 y z'.game ∧ z'.said d = some y.1 := by
  cases o with
  | skip q => exact q.elim (fun q => nomatch hx.symm.trans q) fun q => nomatch hm.symm.trans q
  | corrupt _ a q => cases hm.symm.trans a; cases hq.symm.trans q
  | honest a b _ st o =>
    cases hx.symm.trans a
    cases hm.symm.trans b
    cases o
    exact ⟨_, st, by simp⟩
theorem boundLoses : BoundLoses := by
  intro F G _ _ _ Φ
  refine ⟨fun i run x a e s h₁ h₂ => ?_, ?_⟩
  · rcases x with (_ | _ | r | _ | v) | x
    exacts [rfl, rfl, by simp [react, h₁ r rfl], rfl, by simp [react, h₂ v rfl], by
      unfold react
      generalize s.job run = y
      rcases x with _ | _ | _ | _ <;> rcases y with _ | (_ | _ | _ | _ | _) <;> first | rfl | simp]
  intro K M
  refine eq_one fun g => Twin.adv_eq_one (K := K) (M := M) (by decide) ∅ 0 _
    (fun k m b u l c => b.2.1 = (fun _ => none) ∧ if k = 0 then l.length = 1 ∧ c.log.Noted 0 (Nat.pair 0 0) (.token (Nat.pair 0 0)) ∧
        (∀ run x o n, .step 0 run x o n ∈ c.log.events → run = Nat.pair 0 0) ∧ ∃ h, Kept h l c
      else k = 1 ∧ m = ⟨0, fun _ => none⟩ ∧ u = (fun _ => none) ∧ l = [] ∧ c = ⟨⟨(), []⟩, fun _ => {}, [], []⟩)
    (fun q k m b u l c => if k = 0 then Sure g (K.failed M {} 1 l c) else k = 1 ∧ m = ⟨0, fun _ => none⟩ ∧ u = (fun _ => none) ∧ l = [] ∧
      b.2.1 = (fun _ => none) ∧ q.length = 1 ∧ c.log.Noted 0 (Nat.pair 0 0) (.token (Nat.pair 0 0)) ∧
        (∀ run x o n, .step 0 run x o n ∈ c.log.events → run = Nat.pair 0 0) ∧ ∃ h, Kept h q c) (fun r hr => ?_) ?_ ?_ ?_
    fun _ _ _ _ _ _ h => h
  · obtain rfl : r = ((), fun _ => {}, [], []) := by simpa using hr
    exact ⟨by simp, rfl, rfl, rfl, rfl, by simp [start]⟩
  · rintro k m ⟨⟨⟩, held, list⟩ u l c ⟨rfl, h⟩
    obtain ⟨hk, rfl, rfl, rfl, rfl⟩ := (if_neg k.succ_ne_zero).mp h
    obtain rfl : k = 0 := by omega
    exact (runs_of_goes (aside := fun _ => []) (rule := fun _ => .keygen (alone 0) univ)
      (goes_keygen (by decide) (fun _ => id) _)).mono fun x b z ⟨e, nt, h, C, kept, _, _, _, only, _⟩ => ⟨e, rfl, nt, only, h, kept⟩
  · rintro m b u q c ⟨e, len, nt, only, h⟩
    exact ⟨rfl, rfl, rfl, rfl, e, len, nt, only, h⟩
  · rintro q k m ⟨⟨⟩, held, list⟩ u l c h
    replace h := (if_neg k.succ_ne_zero).mp h
    obtain ⟨hk, rfl, rfl, rfl, rfl, len, nt, only, h, kept⟩ := h
    obtain rfl : k = 0 := by omega
    have task : home 0 1 (alone 0) 0 (([] ++ q).map fun r : Record (scheme Φ .bound) => (r.task, r.verdict)) = .adopt h univ (Nat.pair 0 0) := by
      rw [home, if_pos (by simpa using len), List.nil_append, ← kept.first]; rfl
    dsimp only
    rw [task]
    have far : ∀ y, ¬ c.log.Started 0 (Nat.pair 1 0) y := fun y ⟨_, _, e⟩ => absurd (only _ _ _ _ e) (by decide)
    have set : Settled K 1 ([] ++ []) (fun _ => none) c := ⟨⟨nofun, nofun, fun i run _ lk ⟨_, _, e⟩ => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := only _ _ _ _ e
      exact absurd lk (show (Nat.pair 0 0).unpair.1 ≠ 1 by simp)⟩, nofun⟩
    show Runs g K M _ [] _ (session true (Nat.pair 1 0) _ (.adopt h univ (Nat.pair 0 0))) _ _ _
    rw [session, if_neg (by simp [kept.com, alone])]
    intro y hy
    let A : Fin 1 → Option (Input (scheme Φ .bound)) := fun d => if d ∈ univ then some (Nat.pair 1 0, .inl (.other (Nat.pair 0 0, ∅))) else none
    have fits : K.Fits 1 (.adopt h univ (Nat.pair 0 0)) ([] ++ []) 0 (Nat.pair 1 0, .inl (.other (Nat.pair 0 0, ∅))) :=
      ⟨by simp [Task.parties, Task.old], by simp [K], fun _ e => by cases e; exact ⟨trivial, nofun⟩⟩
    have snt : sent K 1 (.adopt h univ (Nat.pair 0 0)) [] A [] 0 = some (Nat.pair 1 0, .inl (.other (Nat.pair 0 0, ∅))) :=
      sent_some.2 ⟨if_pos (mem_univ _), fits⟩
    obtain ⟨-, -, ob⟩ := obeys_round (z := (fun _ => none, [], c)) (ask := A) (fun _ _ _ _ _ => trivial) set
      (fun i => iff_of_true rfl (Subsingleton.elim 0 i ▸ kept.clean)) hy
    obtain ⟨-, whole⟩ := obedient_round (z := (fun _ => none, [], c)) (fun _ => rfl) ob
    have pl := plays_of_guarded _ _ _ y hy
    obtain ⟨v, -, hd, -⟩ := frame_of_sent (said := y.1.1.1) snt pl
    rw [all_of_mem fits.1, list_one] at ob
    obtain ⟨a, said, game⟩ : ∃ a, y.1.1.1 0 = some (result Φ .bound g 0 (Nat.pair 1 0) (.inl (.other (Nat.pair 0 0, ∅))) a (c.state 0) c.shared.2).1.1 ∧
        y.2 = stepped c 0 (Nat.pair 1 0) (.inl (.other (Nat.pair 0 0, ∅)))
          (result Φ .bound g 0 (Nat.pair 1 0) (.inl (.other (Nat.pair 0 0, ∅))) a (c.state 0) c.shared.2) := by
      obtain ⟨v, st, e⟩ := obeys_one ob snt (machine_self 0) rfl
      obtain ⟨-, -, a, rfl, e'⟩ := steps_result st
      exact ⟨a, e, e'⟩
    generalize ey : result Φ .bound g 0 (Nat.pair 1 0) (.inl (.other (Nat.pair 0 0, ∅))) a (c.state 0) c.shared.2 = r at said game
    have quiet : r.1 = (.quiet, []) := by
      rw [← ey]; simp only [result, react]; split <;> simp [say]
    have kept' : Kept h q y.2 := game ▸ kept.step (fun _ _ _ e => by cases e) (by simp [quiet])
    have suf : c.log.events <:+ y.2.log.events := game ▸ List.suffix_cons _ _
    have hear : heard K 1 (.adopt h univ (Nat.pair 0 0)) [] A [] y.1.2 y.1.1.1 0 = some .quiet := by rw [hd, said, quiet]
    change Runs g K M _ [] _ (if _ then _ else _) _ _ _
    rw [if_pos (by
      intro e
      have := (List.append_eq_nil_iff.1 e).1
      simp only [silent, List.map_eq_nil_iff, Finset.toList_eq_nil, filter_eq_empty_iff] at this
      exact this (mem_univ 0) fun C s => nomatch hear.symm.trans s.1)]
    have pos : 0 < h.com.T := by rw [kept.com]; exact Nat.one_pos
    have clean : ∀ d, y.2.log.Clean d := fun d => (clean_iff _ d).2 (Subsingleton.elim 0 d ▸ kept'.clean)
    have got : ∀ w : Log (scheme Φ .bound), c.log.events <:+ w.events → Got w h 0 fun i run _ => w.Noted i run (.token (Nat.pair 0 0)) := by
      intro w hw
      obtain ⟨d, -, i, -, run, v, ⟨o, n, st⟩, x₁, o₁, n₁, k, k'⟩ := kept.born.resolve_left id
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := only _ _ _ _ st
      obtain ⟨x₂, o₂, n₂, t₁, t₂⟩ := nt
      exact ⟨0, rfl, _, _, ⟨v, .inl rfl⟩, ⟨o, n, hw.subset st⟩, ⟨x₁, o₁, n₁, hw.subset k, k'⟩, x₂, o₂, n₂, hw.subset t₁, t₂⟩
    refine goal_sure ⟨fun _ _ e => e, nofun, fun x hx => ?_⟩ (fun _ f hf _ => .inl (whole f (by
      simpa only [closing, after, Record.frames, List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] using hf))) fun d hd b hb => ?_
    · cases hx
      refine ⟨fitting_of_clean (fun i => Subsingleton.elim 0 i ▸ kept'.clean) pos, ⟨h, rfl, kept'.born, fun x hx => fit_of_clean kept'.clean ?_⟩,
        fun i run x a v e _ => fit_of_clean kept'.clean (by rw [(kept'.moves run x a v (Subsingleton.elim i 0 ▸ e)).1]; exact pos)⟩
      induction hx with
      | first => exact pos
      | next _ a =>
        obtain ⟨v, d, -, i, -, run, e⟩ := a
        obtain rfl := Subsingleton.elim i 0
        show 0 < Committee.T _
        rw [(kept'.moves run _ _ v e).2.1]; exact Nat.one_pos
    · simp only [Coordinator.done, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd hb
      subst hd hb
      refine ⟨⟨fun x hx => by cases hx; rw [kept.com]; exact subset_rfl, nofun, trivial⟩,
        ⟨fun x hx => by cases hx; simp [kept.com, alone], nofun⟩, fun d _ => ⟨⟨clean d, fun x hx _ => ?_, ?_⟩, ?_⟩, ?_⟩
      · cases hx
        obtain rfl := Subsingleton.elim d 0
        refine ⟨got _ suf, fun f hf _ _ w hw => ?_, nofun⟩
        obtain ⟨u, rfl, su, ⟨i, -, t', st⟩, -⟩ := first_some _ _ _ _ hw
        refine got _ ((List.suffix_or_suffix_of_suffix suf su).resolve_right fun e => ?_)
        have run : f.input.1 = Nat.pair 1 0 := by
          have := (mem_framesOf.1 (show f ∈ framesOf K 1 _ [] A [] y.1.2 y.1.1.1 from
            (List.mem_append.1 hf).resolve_right nofun)).2.1
          obtain ⟨v', e', -⟩ := frame_of_sent (said := y.1.1.1) snt pl
          rw [Subsingleton.elim f.card 0] at this
          exact congrArg (·.1.1) (Option.some.inj ((due_sub this).symm.trans e'))
        exact far t' (run ▸ Subsingleton.elim i 0 ▸ started_suffix _ _ e st)
      · rintro ⟨-, x, hx, -, new, v, ⟨i, run, -, -, e⟩, -, many⟩
        cases hx
        have e' := (kept'.moves run _ _ v (Subsingleton.elim i 0 ▸ e)).2.1
        obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (by rw [e']; exact Nat.one_pos) many)
        obtain ⟨i', -, r, y, -, s, n, rfl⟩ := (mem_filter.1 hj).2 (clean j)
        obtain rfl := Subsingleton.elim i' 0
        exact (kept'.moves r _ _ _ s).2.2 _ n
      · exact fun e => e.elim (fun ⟨f, hf, _, n⟩ => n (whole f (by
          simpa only [after, Record.frames, List.flatten_cons, List.flatten_nil, List.append_nil] using hf))) (·.1)
      · rintro ⟨_, _, ⟨⟨-, e, -⟩, -⟩, -⟩
        cases e
end Common.Threshold.Rounds.Keys
