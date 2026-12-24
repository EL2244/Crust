import Common.Threshold.Proof.Rounds.Keys.ControlsOne
/-! # The toy of keys: three flaws lose the key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G α β : Type} [Field F] [AddCommGroup G] [Module F G] {Φ : Setting F G 1} {φ : Flaw} {g : Hash G → F}
  {drop : Input (scheme Φ φ) → Prop} {aside : History F G 1 → List (Input (scheme Φ φ))} {rule : History F G 1 → Task (types F G 1)}
  {l : List (Record (scheme Φ φ))} {h : Holding (types F G 1)} {c : Config (scheme Φ φ)}

variable (g) in
/-- The three goals are won. -/
def Three (l : List (Record (scheme Φ φ))) (c : Config (scheme Φ φ)) : Prop :=
  Sure g ((coordinator Φ φ).failed (model Φ φ) {} 0 l c) ∧ Sure g ((coordinator Φ φ).unexplained (model Φ φ) {} 2 0 l c) ∧
    Sure g ((coordinator Φ φ).framed (model Φ φ) 2 0 l c)
theorem fit_of_clean {w : Log (scheme Φ φ)} (hw : ¬ w.Corrupt 0) {x : Holding (types F G 1)} (hx : 0 < x.com.T) :
    (model Φ φ).Fit w x := by
  show #(filter _ _) < _ ∧ #(filter _ _) ≤ _
  rw [filter_false_of_mem fun j _ => not_not_intro ⟨⟨j, rfl, trivial⟩, fun ⟨i, _, q, _⟩ => hw (Subsingleton.elim i 0 ▸ q)⟩]
  exact ⟨hx, Nat.zero_le _⟩
/-- A step that starts no move and notes no key keeps what holds. -/
theorem Kept.step (k : Kept h l c) {run x y} (hx : ∀ x' a v, x = .inl (.reshare x' a v) → x' = h ∧ a = alone 1 ∧
    ∀ X, ¬ c.log.Noted 0 run (.key X)) (hy : ∀ X, .key X ∉ y.1.2) : Kept h l (stepped c 0 run x y) := by
  have suf : c.log.events <:+ (stepped c 0 run x y).log.events := List.suffix_cons _ _
  have nt : ∀ r X, (stepped c 0 run x y).log.Noted 0 r (.key X) → c.log.Noted 0 r (.key X) := by
    rintro r X ⟨x', o, n, q, hn⟩
    rcases List.mem_cons.1 q with q | q
    · obtain ⟨-, -, -, -, rfl⟩ := Event.step.inj q; exact absurd hn (hy X)
    · exact ⟨x', o, n, q, hn⟩
  refine ⟨k.com, k.first, fun q => k.clean (by simpa [Log.Corrupt, stepped, afterStep, Log.add] using q), ?_,
    fun r x' a v ⟨o, n, q⟩ => ?_, fun w hw => k.holds w (suf.trans hw), k.links⟩
  · rcases k.born with b | ⟨d, hd, i, e, r, v, ⟨o, n, p⟩, x', o', n', p', q⟩
    exacts [b.elim, .inr ⟨d, hd, i, e, r, v, ⟨o, n, suf.subset p⟩, x', o', n', suf.subset p', q⟩]
  · rcases List.mem_cons.1 q with q | q
    · obtain ⟨-, rfl, e, -⟩ := Event.step.inj q
      exact (hx _ _ _ e.symm).imp_right (.imp_right fun p X q => p X (nt _ _ q))
    · exact (k.moves r x' a v ⟨o, n, q⟩).imp_right (.imp_right fun p X q => p X (nt _ _ q))
/-- A session that asks the party to sign, hears that it cannot, and names it as silent wins the three goals. -/
theorem three_of_kept (k : Kept h l c) {f : Frame (scheme Φ φ)} (hf : f.Kept) :
    Three g (⟨.sign h univ 0, [[f]], { found := silent univ }⟩ :: l) c := by
  have pos : 0 < h.com.T := by rw [k.com]; exact Nat.one_pos
  have clean : ∀ d, c.log.Clean d := fun d => (clean_iff _ d).2 (Subsingleton.elim 0 d ▸ k.clean)
  have safe : (Task.sign h univ 0).Safe (model Φ φ) c.log := by
    refine ⟨fun _ _ e => e, nofun, fun x hx => ?_⟩
    cases hx
    refine ⟨fitting_of_clean (fun i => Subsingleton.elim 0 i ▸ k.clean) pos, ⟨h, rfl, k.born, fun x hx => fit_of_clean k.clean ?_⟩,
      fun i run x a v q _ => fit_of_clean k.clean (by rw [(k.moves run x a v (Subsingleton.elim i 0 ▸ q)).1]; exact pos)⟩
    induction hx with
    | first => exact pos
    | next _ a =>
      obtain ⟨v, d, -, i, -, run, q⟩ := a
      obtain rfl := Subsingleton.elim i 0
      show 0 < Committee.T _
      rw [(k.moves run _ _ v q).2.1]; exact Nat.one_pos
  have links : Authentic c.log (⟨.sign h univ 0, [[f]], { found := silent univ }⟩ :: l) := fun f' hf' _ => by
    rcases List.mem_cons.1 hf' with rfl | q
    exacts [.inl hf, k.links f' q]
  have good : ∀ d, (coordinator Φ φ).Able 0 c.log ⟨.sign h univ 0, [[f]], { found := silent univ }⟩ l d ∧
      ¬ (coordinator Φ φ).Late ⟨.sign h univ 0, [[f]], { found := silent univ }⟩ l d := fun d => by
    refine ⟨⟨clean d, fun x hx _ => ?_, ?_⟩, fun e => e.elim (fun ⟨f', hf', _, n⟩ => n (List.mem_singleton.1 hf' ▸ hf)) (·.1)⟩
    · cases hx; exact Subsingleton.elim 0 d ▸ k.holds _ List.suffix_rfl
    · rintro ⟨-, x, hx, -, new, v, ⟨i, run, -, -, q⟩, -, many⟩
      cases hx
      have e := (k.moves run _ _ v (Subsingleton.elim i 0 ▸ q)).2.1
      obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (by rw [e]; exact Nat.one_pos) many)
      obtain ⟨i', -, r, y, -, s, n, rfl⟩ := (mem_filter.1 hj).2 (clean j)
      obtain rfl := Subsingleton.elim i' 0
      exact (k.moves r _ _ _ s).2.2 _ n
  have none : ∀ x, ¬ (coordinator Φ φ).Stands 0 c.log ⟨.sign h univ 0, [[f]], { found := silent univ }⟩ l 2 x :=
    fun x ⟨_, _, d, _, q⟩ => q.elim (· (clean d)) fun q => q.2 (good d)
  have due : (coordinator Φ φ).Due () (.sign h univ 0) :=
    ⟨fun x hx => by cases hx; rw [k.com]; exact subset_rfl, nofun, trivial⟩
  have has : (Task.sign h univ 0).Has {} fun _ => True := ⟨fun x hx => by cases hx; simp [k.com, alone], nofun⟩
  refine ⟨?_, ?_, ?_⟩ <;> refine goal_sure safe (fun _ => links) fun d hd b hb => ?_ <;>
    simp only [Coordinator.done, Option.elim, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd hb <;> subst hd hb
  · exact ⟨due, has, fun d _ => good d, id⟩
  · exact ⟨due, has, id, fun x _ => none x⟩
  · exact ⟨⟨{0}, true⟩, by simp [silent], none _⟩
/-- The session that signs, when the party has lost its share. -/
theorem goes_sign (k : Kept h l c) {m : Book F G 1} {run old C u} (entry : m.entry h = some (old, C, univ))
    (lost : (c.state 0).held old = none) (hl : run.unpair.1 = 0) (hd : ∀ x, ¬ drop (run, .inl x))
    (past : ∀ f ∈ l.flatMap (·.frames), f.input.1 ≠ run) (fresh : ∀ y, ¬ c.log.Started 0 run y) :
    Goes g drop aside rule (.sign h univ 0) l (session true run m (.sign h univ 0)) (u, [], c) fun x z =>
      Three g (closing (.sign h univ 0) l x.1 z) z.2.2 := by
  rw [session, using', entry]
  dsimp only [Option.getD]
  rw [if_pos ⟨subset_rfl, by simp [k.com, alone]⟩]
  refine goes_ask (by simp) ⟨by simp [Task.parties, Task.old], hl, fun y e => ?_⟩ k.clean (fun _ => fresh) (fun _ a y e => ?_)
    fun q => (hd _ q).elim
  · cases e; exact ⟨⟨rfl, rfl, by rw [k.com]; exact subset_rfl⟩, fun f hf _ q => absurd q (past f hf)⟩
  have ey : y.1 = (.quiet, []) := by rw [e]; simp [result, react, lost, say]
  dsimp only
  rw [if_pos (by simp [ey]), filter_true_of_mem (by simp [ey])]
  exact three_of_kept (k.step (fun _ _ _ q => by cases q) (by simp [ey])) rfl
/-- A rule for the three controls. -/
theorem loses (B : Cheaters (scheme Φ φ)) (hB : B.name = 0) (n : ℕ)
    (Inv : ℕ → Book F G 1 → B.σ → Mail (scheme Φ φ) → List (Record (scheme Φ φ)) → Config (scheme Φ φ) → Prop)
    (init : ∀ b, Inv n ⟨0, fun _ => none⟩ b (fun _ => none) [] ⟨⟨(), []⟩, fun _ => {}, [], []⟩)
    (step : ∀ g k m b u l c, Inv (k + 1) m b u l c →
      ∀ y ∈ (guarded g (coordinator Φ φ) B.name (model Φ φ) (l.flatMap (·.frames)) (B.pick l b) u c).support,
      Runs g (coordinator Φ φ) (model Φ φ) y.1.1.1 l B ((coordinator Φ φ).lead () B.name y.1.1.1 m) y.1.1.2 (y.1.2, [], y.2) fun x b z =>
        if k = 0 then Three g (closing y.1.1.1 l x.1 z) z.2.2 else Inv k x.2 b z.1 (closing y.1.1.1 l x.1 z) z.2.2) (hn : n ≠ 0) :
    Loses φ B n := by
  have one : ∀ win : ℕ → Goal (scheme Φ φ) (List (Record (scheme Φ φ))), (∀ g l c, Three g l c → Sure g (win 0 l c)) →
      FixedAndRandom fun E => (coordinator Φ φ).adv B (model Φ φ) E ∅ n win = 1 := fun win hw => eq_one fun g =>
    adv_eq_one B ∅ n win (fun k m b u l c => if k = 0 then Three g l c else Inv k m b u l c) (fun r hr => by
      obtain rfl : r = ((), fun _ => {}, [], []) := by simpa using hr
      rw [if_neg hn]; simpa [start] using init _)
      (fun k m b u l c q => step g k m b u l c ((if_neg k.succ_ne_zero).mp q)) fun _ _ _ l c q => hB ▸ hw g l c q
  exact (one _ fun _ _ _ q => q.1).and ((one _ fun _ _ _ q => q.2.1).and (one _ fun _ _ _ q => q.2.2))
theorem pick_plain {past u y}
    (hy : y ∈ (guarded g (coordinator Φ φ) 0 (model Φ φ) past ((carrier φ drop aside rule).pick l ()) u c).support)
    (e : aside (l.map fun r => (r.task, r.verdict)) = []) :
    y = (((rule (l.map fun r => (r.task, r.verdict)), ()), u), c) := by
  have : (carrier φ drop aside rule).pick l () = pure (rule (l.map fun r => (r.task, r.verdict)), ()) := by
    unfold carrier; dsimp only; rw [e]; rfl
  rw [this] at hy
  exact (guarded_pure _ _ _).1 hy
/-- After the first session. -/
def Keyed (m : Book F G 1) (l : List (Record (scheme Φ φ))) (c : Config (scheme Φ φ)) : Prop := l.length = 1 ∧ ∃ h C, Kept h l c ∧
  m.count = 1 ∧ m.entry h = some (Nat.pair 0 0, C, univ) ∧ (∀ f ∈ l.flatMap (·.frames), f.input.1 = Nat.pair 0 0) ∧
  (∀ run x o n, .step 0 run x o n ∈ c.log.events → run = Nat.pair 0 0) ∧
  if φ = .forgetful then (c.state 0).held (Nat.pair 0 0) = none else
    (c.state 0).held (Nat.pair 0 0) = some h ∧ ((c.state 0).value (Nat.pair 0 0)).isSome
theorem goes_first {n y}
    (hy : y ∈ (guarded g (coordinator Φ φ) 0 (model Φ φ) [] ((carrier φ drop aside (thenSign n)).pick [] ()) (fun _ => none)
      ⟨⟨(), []⟩, fun _ => {}, [], []⟩).support) (hφ : φ ≠ .mute) (hd : ∀ x, ¬ drop (Nat.pair 0 0, x)) (e : aside [] = []) :
    Goes g drop aside (thenSign n) y.1.1.1 [] ((coordinator Φ φ).lead () 0 y.1.1.1 ⟨0, fun _ => none⟩) (y.1.2, [], y.2) fun x z =>
      Keyed x.2 (closing y.1.1.1 [] x.1 z) z.2.2 := by
  obtain rfl := pick_plain (l := []) hy e
  exact (goes_keygen hφ hd _).mono fun x _ z ⟨_, h, C, a, b, d, e, f⟩ => ⟨rfl, h, C, a, b, d, by simpa [Record.frames] using e, f⟩
theorem task_sign {n} (k : Kept h l c) (hl : l.length = n + 1) : thenSign n (l.map fun r => (r.task, r.verdict)) = .sign h univ 0 := by
  rw [thenSign, if_neg (by rintro q; rw [List.map_eq_nil_iff.1 q] at hl; cases hl), if_neg (by simp [hl]), k.first]

theorem forgetfulLoses : ForgetfulLoses := by
  intro F G _ _ _ Φ
  refine loses _ rfl 2 (fun k m _ u l c => if k = 2 then m = ⟨0, fun _ => none⟩ ∧ u = (fun _ => none) ∧ l = [] ∧
    c = ⟨⟨(), []⟩, fun _ => {}, [], []⟩ else k = 1 ∧ Keyed m l c) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun g k m b u l c q y hy => ?_) (by decide)
  cases b
  split_ifs at q with hk
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := q
    obtain rfl : k = 1 := by omega
    have := goes_first hy (by decide) (fun _ => id) (by simp)
    exact this.mono fun _ _ _ q => ⟨rfl, q⟩
  · obtain ⟨hk, hl, h, C, kept, count, entry, past, only, lost⟩ := q
    obtain rfl : k = 0 := by omega
    obtain rfl := pick_plain hy rfl
    dsimp only
    rw [task_sign kept hl]
    show Goes g _ _ _ _ _ (session true (Nat.pair 0 m.count) _ _) _ _
    rw [count]
    exact goes_sign kept entry lost (by simp) (fun _ => id) (fun f hf => by rw [past f hf]; decide)
      fun y ⟨_, _, q⟩ => absurd (only _ _ _ _ q) (by decide)
theorem eagerLoses : EagerLoses := by
  intro F G _ _ _ Φ
  refine loses _ rfl 3 (fun k m _ u l c => if k = 3 then m = ⟨0, fun _ => none⟩ ∧ u = (fun _ => none) ∧ l = [] ∧
    c = ⟨⟨(), []⟩, fun _ => {}, [], []⟩ else if k = 2 then Keyed m l c else k = 1 ∧ l.length = 2 ∧ ∃ h C, Kept h l c ∧ m.count = 2 ∧
      m.entry h = some (Nat.pair 0 0, C, univ) ∧ (∀ f ∈ l.flatMap (·.frames), f.input.1 ≠ Nat.pair 0 2) ∧
      (∀ y, ¬ c.log.Started 0 (Nat.pair 0 2) y) ∧ (c.state 0).held (Nat.pair 0 0) = none)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun g k m b u l c q y hy => ?_) (by decide)
  cases b
  split_ifs at q with hk hk'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := q
    obtain rfl : k = 2 := by omega
    have := goes_first hy (by decide) (fun _ q => absurd q.1 (show Nat.pair 0 0 ≠ Nat.pair 0 1 by decide)) rfl
    exact this.mono fun _ _ _ q => q
  · obtain ⟨hl, h, C, kept, count, entry, past, only, held, value⟩ := q
    obtain rfl : k = 1 := by omega
    obtain rfl := pick_plain hy rfl
    dsimp only
    have task : thenSign 1 (l.map fun r => (r.task, r.verdict)) = .reshare h univ (alone 1) univ := by
      rw [thenSign, if_neg (by rintro q; rw [List.map_eq_nil_iff.1 q] at hl; cases hl), if_pos (by simp [hl]), kept.first]
    rw [task]
    show Goes g _ _ _ _ _ (session true (Nat.pair 0 m.count) _ _) _ fun x z => 1 = 1 ∧ _
    have fresh : ∀ y, ¬ c.log.Started 0 (Nat.pair 0 1) y := fun y ⟨_, _, q⟩ => absurd (only _ _ _ _ q) (by decide)
    rw [count, session, using']
    dsimp only
    rw [entry]
    dsimp only [Option.getD]
    rw [if_pos ⟨subset_rfl, by simp [kept.com, alone]⟩, if_neg (by simp [alone])]
    refine goes_bind ?_
    unfold move
    refine goes_ask (by simp) ⟨by simp [Task.parties, Task.old], by simp, fun y e => ?_⟩ kept.clean (fun _ => fresh)
      (fun _ a y e => ?_) fun q => by simp at q
    · cases e; exact ⟨⟨rfl, rfl⟩, fun f hf _ q => absurd ((past f hf).symm.trans q) (show Nat.pair 0 0 ≠ Nat.pair 0 1 by decide)⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 value
    have ey : y.1.2 = [.erased h] ∧ y.2.1.held (Nat.pair 0 0) = none := by
      rw [e]; simp [result, react, held, hz, dealing, Store.erase]
    have kept' : Kept h l (stepped c 0 (Nat.pair 0 1) (.inl (.reshare h (alone 1) (Nat.pair 0 0, univ))) y) :=
      kept.step (fun _ _ _ q => by cases q; exact ⟨rfl, rfl, fun X ⟨_, _, _, q, _⟩ => absurd (only _ _ _ _ q) (by decide)⟩) (by simp [ey.1])
    have close : ∀ rs (f : Found F G 1) (c' : Config (scheme Φ .eager)) u',
        c'.log = (stepped c 0 (Nat.pair 0 1) (.inl (.reshare h (alone 1) (Nat.pair 0 0, univ))) y).log →
        c'.state = (stepped c 0 (Nat.pair 0 1) (.inl (.reshare h (alone 1) (Nat.pair 0 0, univ))) y).state →
        (∀ f ∈ List.flatten rs, (Frame.Kept f ∨ f.heard = none) ∧ f.input.1 = Nat.pair 0 1) →
        (fun (x : Verdict (types F G 1) × Book F G 1) (z : Place (scheme Φ .eager)) => 1 = 1 ∧
          (closing (.reshare h univ (alone 1) univ) l x.1 z).length = 2 ∧ ∃ h' C, Kept h' (closing (.reshare h univ (alone 1) univ) l x.1 z) z.2.2 ∧
          x.2.count = 2 ∧ x.2.entry h' = some (Nat.pair 0 0, C, univ) ∧
          (∀ f ∈ (closing (.reshare h univ (alone 1) univ) l x.1 z).flatMap (·.frames), f.input.1 ≠ Nat.pair 0 2) ∧
          (∀ y, ¬ z.2.2.log.Started 0 (Nat.pair 0 2) y) ∧ (z.2.2.state 0).held (Nat.pair 0 0) = none)
          ({ found := f }, ⟨1 + 1, m.entry⟩) (u', rs, c') := by
      intro rs f c' u' e₁ e₂ fr
      refine ⟨rfl, by simp [hl], h, C, ⟨kept.com, ?_, e₁ ▸ kept'.clean, e₁ ▸ kept'.born, e₁ ▸ kept'.moves,
        fun w hw => .inr ⟨fun _ _ ⟨_, q, _⟩ => (by cases q), kept'.holds w (e₁ ▸ hw)⟩, fun f hf => ?_⟩, rfl, entry, fun f hf => ?_,
        fun t ⟨_, _, q⟩ => ?_, by rw [e₂, stepped, afterStep_self]; exact ey.2⟩
      · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 hl
        simpa [firstKey] using kept.first
      · exact (List.mem_append.1 hf).elim (fun q => (fr f q).1) (kept.links f)
      · exact (List.mem_append.1 hf).elim (fun q => by rw [(fr f q).2]; decide) fun q => by rw [past f q]; decide
      · rw [e₁] at q
        rcases List.mem_cons.1 q with q | q
        · exact absurd (Event.step.inj q).2.1 (by decide)
        · exact absurd (only _ _ _ _ q) (by decide)
    dsimp only
    split_ifs with hf
    · show Goes g _ _ _ _ _ (if _ then _ else _) _ _
      rw [if_pos (.inl hf)]
      exact close _ _ _ _ rfl rfl fun f hf => by rw [List.mem_singleton.1 hf]; exact ⟨.inl rfl, rfl⟩
    · refine goes_flush (goes_ask (by simp [alone]) ⟨by simp [Task.parties, Task.old], by simp, nofun⟩ kept'.clean nofun
        (fun q => (q ⟨rfl, rfl⟩).elim) fun _ => ?_)
      have ne : faults (F := F) (G := G) (alone (F := F) (G := G) 1).parties univ (fun _ => none) ≠ [] := by simp [faults, silent, alone]
      dsimp only
      rw [if_pos ne]
      show Goes g _ _ _ _ _ (if _ then _ else _) _ _
      rw [if_pos (.inl ne)]
      exact close _ _ _ _ rfl rfl fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        exacts [⟨.inr rfl, rfl⟩, List.mem_singleton.1 hf ▸ ⟨.inl rfl, rfl⟩]
  · obtain ⟨hk, hl, h, C, kept, count, entry, past, fresh, lost⟩ := q
    obtain rfl : k = 0 := by omega
    obtain rfl := pick_plain hy rfl
    dsimp only
    rw [task_sign kept hl]
    show Goes g _ _ _ _ _ (session true (Nat.pair 0 m.count) _ _) _ _
    rw [count]
    exact goes_sign kept entry lost (by simp) (fun _ q => by simp at q) past fresh
/-- A step in a run of another coordinator runs. -/
theorem guarded_foreign {past u run x y} (hl : run.unpair.1 ≠ 0) (hc : ¬ c.log.Corrupt 0) (fresh : x.isLeft → ∀ t, ¬ c.log.Started 0 run t)
    (hy : y ∈ (guarded g (coordinator Φ φ) 0 (model Φ φ) past (call (Move.step (S := scheme Φ φ) 0 run x)) u c).support) :
    y.1.2 = u ∧ ∃ a, y.2 = stepped c 0 run x (result Φ φ g 0 run x a (c.state 0) c.shared.2) := by
  unfold guarded at hy
  rw [Pg.serve_call] at hy
  simp only [Coordinator.guard] at hy
  rw [if_neg fun q => hl q.1, if_pos (.inl hl), Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  rcases answer_step ha with ⟨-, e⟩ | ⟨-, o, -, st⟩
  · exact absurd ⟨hc, trivial, fresh⟩ e
  · obtain ⟨-, -, k, -, e⟩ := steps_result st; exact ⟨rfl, k, e⟩
theorem trustingLoses : TrustingLoses := by
  intro F G _ _ _ Φ
  refine loses _ rfl 2 (fun k m _ u l c => if k = 2 then m = ⟨0, fun _ => none⟩ ∧ u = (fun _ => none) ∧ l = [] ∧
    c = ⟨⟨(), []⟩, fun _ => {}, [], []⟩ else k = 1 ∧ Keyed m l c) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun g k m b u l c q y hy => ?_) (by decide)
  cases b
  split_ifs at q with hk
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := q
    obtain rfl : k = 1 := by omega
    have := goes_first hy (by decide) (fun _ => id) (by simp)
    exact this.mono fun _ _ _ q => ⟨rfl, q⟩
  · obtain ⟨hk, hl, h, C, kept, count, entry, past, only, held, value⟩ := q
    obtain rfl : k = 0 := by omega
    have pk : ∀ drop rule, (carrier (Φ := Φ) .trusting drop (fun l => if l = [] then [] else
        [(Nat.pair 1 0, .inl (.reshare (firstKey l) (alone 1) (Nat.pair 0 0, univ))), (Nat.pair 1 0, .inr .erase)]) rule).pick l () =
        call (Move.step (S := scheme Φ .trusting) 0 (Nat.pair 1 0) (.inl (.reshare h (alone 1) (Nat.pair 0 0, univ)))) >>= fun _ =>
        call (Move.step (S := scheme Φ .trusting) 0 (Nat.pair 1 0) (.inr .erase)) >>= fun _ =>
        pure (rule (l.map fun r => (r.task, r.verdict)), ()) := fun _ _ => by
      unfold carrier; dsimp only
      rw [if_neg (by rintro q; rw [List.map_eq_nil_iff.1 q] at hl; cases hl), kept.first]; rfl
    rw [pk] at hy
    obtain ⟨y₁, h₁, hy⟩ := (guarded_bind _ _ _ _).1 hy
    obtain ⟨-, a₁, e₁⟩ := guarded_foreign (by simp) kept.clean (fun _ t ⟨_, _, q⟩ => absurd (only _ _ _ _ q) (by decide)) h₁
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 value
    generalize ey : result Φ .trusting g 0 (Nat.pair 1 0) (.inl (.reshare h (alone 1) (Nat.pair 0 0, univ))) a₁ (c.state 0) c.shared.2 = r₁ at e₁
    have f₁ : r₁.1.2 = [] ∧ r₁.2.1.held (Nat.pair 0 0) = some h ∧
        r₁.2.1.job (Nat.pair 1 0) = some (.reshare h (alone 1) (Nat.pair 0 0, univ)) := by
      rw [← ey]; simp [result, react, held, hz, dealing]
    have k₁ : Kept h l y₁.2 := e₁ ▸ kept.step (fun _ _ _ q => by
      cases q; exact ⟨rfl, rfl, fun X ⟨_, _, _, q, _⟩ => absurd (only _ _ _ _ q) (by decide)⟩) (by simp [f₁.1])
    obtain ⟨y₂, h₂, hy⟩ := (guarded_bind _ _ _ _).1 hy
    obtain ⟨-, a₂, e₂⟩ := guarded_foreign (by simp) k₁.clean (fun q => by cases q) h₂
    generalize ez : result Φ .trusting g 0 (Nat.pair 1 0) (.inr .erase) a₂ (y₁.2.state 0) y₁.2.shared.2 = r₂ at e₂
    have s₁ : y₁.2.state 0 = r₁.2.1 := by rw [e₁, stepped, afterStep_self]
    have f₂ : r₂.1.2 = [.erased h] ∧ r₂.2.1.held (Nat.pair 0 0) = none := by
      rw [← ez, s₁]; simp [result, react, f₁.2.1, f₁.2.2, Store.erase]
    have k₂ : Kept h l y₂.2 := e₂ ▸ k₁.step (fun _ _ _ q => by cases q) (by simp [f₂.1])
    obtain rfl := (guarded_pure _ _ _).1 hy
    dsimp only
    rw [task_sign kept hl]
    show Goes g _ _ _ _ _ (session true (Nat.pair 0 m.count) _ _) _ _
    rw [count]
    refine goes_sign k₂ entry (by rw [e₂, stepped, afterStep_self]; exact f₂.2) (by simp) (fun _ => id)
      (fun f hf => by rw [past f hf]; decide) fun t ⟨_, _, q⟩ => ?_
    rw [e₂, stepped, afterStep, e₁] at q
    rcases List.mem_cons.1 q with q | q
    · exact absurd (Event.step.inj q).2.1 (by decide)
    rcases List.mem_cons.1 q with q | q
    · exact absurd (Event.step.inj q).2.1 (by decide)
    · exact absurd (only _ _ _ _ q) (by decide)
end Common.Threshold.Rounds.Keys
