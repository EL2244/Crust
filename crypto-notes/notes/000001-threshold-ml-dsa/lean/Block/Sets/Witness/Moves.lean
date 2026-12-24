import Block.Sets.Witness.Statement
import Block.Witness.Main
import Block.Sets.Proof.First.Ops
/-! # Moves of a relay with one honest party, along one path -/
noncomputable section
namespace Block.Sets.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open BlockSigner (KeySet Rule Params)
open Block.Witness hiding caps
open Block.Witness.Stops (Keeps shows)
open Block.Middle (Table fixed_bind' law_then law_ora fetched put_apply)
open Middle (real real_step)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules] (g : Table)
def Can {α : Type} (p : Relay α) (c : Config (scheme caps)) (P : α → Config (scheme caps) → Prop) : Prop :=
  ∃ r ∈ (fixed g (p.serve (model caps).answer c)).support, P r.1 r.2
abbrev Runs := List (ℕ × Command τ)
/-- The log after party 0 started the runs R and noted notes. Each signature came from the last step on zeros. -/
structure Told (w : Log (scheme caps)) (R : Runs) (notes : List (ℕ × Note τ)) : Prop where
  corrupt : w.Corrupt = bad
  started : ∀ i n c, w.Started i n c ↔ i = 0 ∧ (n, c) ∈ R
  noted : ∀ i n y, w.Noted i n y ↔ i = 0 ∧ (n, y) ∈ notes
  last : ∀ i n y o l σ, .step i n y o l ∈ w.events → .signature σ ∈ l → y = .inr (.last 0 0 0)
structure At (K : Board rounds) (c : Config (scheme caps)) (R : Runs) (notes) (m : Machine) (b : Prep) (B : Board rounds) : Prop where
  told : Told c.log R notes
  state : c.state 0 = m
  shared : c.shared = ((b, 0), B)
  keeps : Keeps K B
def tried (R : Runs) : List (ℕ × Slot) := R.filterMap fun | (_, .sign ⟨_, _, _, .attempt s a⟩) => some (s, a) | _ => none
/-- The step goes on with a run, or starts a new one, within two attempts. -/
def Next (R R' : Runs) (n : ℕ) (x : Command τ ⊕ In) : Prop := (tried R').length ≤ 2 ∧
  (x.isRight ∧ R' = R ∨ ∃ y, x = .inl y ∧ (∀ r ∈ R, r.1 ≠ n) ∧ R' = (n, y) :: R)
variable {g} {α β : Type} {c : Config (scheme caps)} {n : ℕ} {R R' : Runs} {notes : List (ℕ × Note τ)} {m m' : Machine} {b b' : Prep}
  {K B B' : Board rounds}
theorem Next.same {x} (h : (tried R).length ≤ 2) : Next R R n (.inr x) := ⟨h, .inl ⟨rfl, rfl⟩⟩
theorem At.rebase (A : At K c R notes m b B) : At B c R notes m b B := ⟨A.told, A.state, A.shared, fun _ _ => id⟩
omit U in
theorem act_keeps (y) (B : Board rounds) : Keeps B (B.act bad 0 y).2 := fun a v s => by
  cases y <;> simp only [Board.act]
  · split_ifs with h
    · rw [put_apply, if_neg fun q => by rw [q.1, h.2] at s; cases s]; exact s
    · exact s
  · exact s
  · split
    · split_ifs <;> exact s
    · exact s
  · split_ifs <;> exact s
  · exact s
theorem run_keeps {γ : Type} (p : Party γ) (z : Prep × Pair) (B) : ∀ r ∈ (lawWith (real g caps bad 0) p (z, B)).support, Keeps B r.2.2 := by
  induction p generalizing z B with
  | ret => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact fun _ _ => id
  | draw μ k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y z B r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨⟨y, z', B'⟩, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine fun a v s => ih y z' B' r hr a v ?_
    rcases x with (x | x) | x
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact s
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 hy; cases e; exact s
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact act_keeps _ _ a v s
theorem Can.bind {p : Relay α} {f : α → Relay β} {P} (h : Can g p c fun a c' => Can g (f a) c' P) : Can g (p >>= f) c P := by
  obtain ⟨r, hr, r', hr', h⟩ := h
  exact ⟨r', by rw [serve_seq]; exact fixed_bind' g _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, hr'⟩, h⟩
theorem Can.pure {a : α} {P} (h : P a c) : Can g (pure a) c P := ⟨(a, c), mem_pure _, h⟩
theorem Can.mono {p : Relay α} {P P' : α → _ → Prop} (h : Can g p c P) (i : ∀ a c, P a c → P' a c) : Can g p c P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem Can.map {p : Relay α} {f : α → β} {P} (h : Can g p c fun a => P (f a)) : Can g (f <$> p) c P := by
  rw [map_eq_pure_bind]; exact .bind (h.mono fun _ _ => .pure)
theorem step_law (c : Config (scheme caps)) (i n x)
    (h : ¬ c.log.Corrupt i ∧ (model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) :
    fixed g ((model caps).answer (.step i n x) c) =
      (fixed g (((scheme caps).step i n x () (c.state i)).serve ((scheme caps).link c.log.Corrupt i) c.shared)).map
        fun r => (some r.1.1, ⟨c.log.add (.step i n x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩) := by
  refine (congrArg (fixed g) (if_pos h)).trans ?_
  show (PMF.pure ()).bind _ = _
  rw [PMF.pure_bind]
  exact (fixed_bind' g (((scheme caps).step i n x () (c.state i)).serve ((scheme caps).link c.log.Corrupt i) c.shared) _).trans
    (congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ => by show PMF.pure _ = PMF.pure _; congr!))
theorem can_reply (A : At K c R notes m b B) {x o l} (hx : Next R R' n x)
    (h : (((o, l), m'), (b', 0), B') ∈ (lawWith (real g caps bad 0) (step 0 n m x) ((b, 0), B)).support)
    (hs : ∀ σ, .signature σ ∈ l → x = .inr (.last 0 0 0)) :
    Can g (call (Move.step (S := scheme caps) 0 n x)) c fun r c' => r = some (o, l) ∧ At K c' R' (l.map (n, ·) ++ notes) m' b' B' := by
  obtain ⟨T, rfl, hs', kp⟩ := A
  have hon : ¬ bad 0 := by simp [bad]
  have sub (r) (e : r ∈ R) : r ∈ R' := by
    rcases hx.2 with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩; exacts [e, List.mem_cons_of_mem _ e]
  have ok : ¬ c.log.Corrupt 0 ∧ (model caps).allows c.log 0 n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started 0 n t) := by
    refine ⟨T.corrupt ▸ hon, ?_, fun e t s => ?_⟩
    · refine (Set.encard_le_encard (t := (tried R').toFinset) fun y hy => ?_).trans ?_
      · obtain ⟨h, S, msg, e⟩ := hy
        refine Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_filterMap.2 ?_))
        rcases e with e | ⟨i, n', e⟩
        · rcases hx.2 with hx | ⟨y', e', -, rfl⟩
          · rw [e] at hx; cases hx.1
          · cases e.symm.trans e'; exact ⟨_, List.mem_cons_self, rfl⟩
        · exact ⟨_, sub _ ((T.started ..).1 e).2, rfl⟩
      · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans hx.1
    · rcases hx.2 with hx | ⟨_, -, new, -⟩
      · cases x <;> simp_all
      · exact new _ ((T.started ..).1 s).2 rfl
  refine ⟨(some (o, l), ⟨c.log.add (.step 0 n x o l), update c.state 0 m', (b', 0), B'⟩), ?_, rfl, ⟨?_, fun i n' t => ?_, fun i n' y => ?_, ?_⟩,
    update_self 0 m' c.state, rfl, fun a v s => run_keeps _ _ _ _ h a v (kp a v s)⟩
  · rw [serve_call, step_law c 0 n x ok, T.corrupt, real_step g caps hon, hs']
    exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans T.corrupt
  · have := T.started i n' t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    rcases hx.2 with ⟨hx, rfl⟩ | ⟨y, rfl, -, rfl⟩
    · cases x <;> simp_all
    · constructor
      · rintro (⟨_, _, rfl, rfl, e, -⟩ | ⟨rfl, h⟩); exacts [⟨rfl, Sum.inl.inj e ▸ List.mem_cons_self⟩, ⟨rfl, List.mem_cons_of_mem _ h⟩]
      · rintro ⟨rfl, h⟩
        rcases List.mem_cons.1 h with e | h
        · cases e; exact .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
        · exact .inr ⟨rfl, h⟩
  · have := T.noted i n' y
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, e⟩, h'⟩ | ⟨rfl, h'⟩); exacts [⟨rfl, .inl ⟨y, e ▸ h', rfl, rfl⟩⟩, ⟨rfl, .inr h'⟩]
    · rintro ⟨rfl, ⟨y', h', rfl, e⟩ | h'⟩; exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ h'⟩, .inr ⟨rfl, h'⟩]
  · intro i n' y o' l' σ e s
    rcases List.mem_cons.1 e with e | e
    · cases e; exact hs σ s
    · exact T.last _ _ _ _ _ _ e s
theorem can_oracle (z : Oracle) : Can g (oracle z) c fun r c' => r = g z ∧ c' = c := ⟨(g z, c), mem_pure _, rfl, rfl⟩

/-! ## Steps of party 0 -/
section Party
variable {z : Prep × Pair} {γ : Type}
abbrev Run0 (g : Table) (p : Party γ) (z : Prep × Pair) (B : Board rounds) := lawWith (real g caps bad 0) p (z, B)
theorem run_act (y) (k : y.Ans → Party γ) : Run0 g (act y >>= k) z B = Run0 g (k (B.act bad 0 y).1) z (B.act bad 0 y).2 :=
  law_then (H := real g caps bad 0) (p := act y) (s := (z, B)) (PMF.bind_pure _) k
theorem run_send {a x} (v) (e : x = v) (k : Unit → Party γ) : Run0 g (act (.send a x) >>= k) z B = Run0 g (k ()) z (B.act bad 0 (.send a v)).2 :=
  e ▸ run_act ..
theorem run_commit {a x} (e : x = 0) (k : Unit → Party γ) : Run0 g (act (.commit a x) >>= k) z B = Run0 g (k ()) z (B.act bad 0 (.commit a 0)).2 :=
  e ▸ run_act ..
theorem run_ora (y) (k : y.Answer → Party γ) : Run0 g (ora y >>= k) z B = Run0 g (k (g y)) z B := law_then (law_ora (fun _ _ => rfl) ..) k
theorem run_release {a k} (h : (B.act bad 0 (.release a)).1) : Run0 g (m.given (act (.release a)) k) z B = Run0 g k z (B.act bad 0 (.release a)).2 :=
  (run_act ..).trans (congrArg (Run0 g · z _) (if_pos h))
theorem run_passes {a k} (h : (B.act bad 0 (.passes a)).1) : Run0 g (m.given (act (.passes a)) k) z B = Run0 g k z (B.act bad 0 (.passes a)).2 :=
  (run_act ..).trans (congrArg (Run0 g · z _) (if_pos h))
theorem mem_fetch {sid t x r} {k : Option Machine → Party γ} (may : b.may bad 0 sid t false = some named0) (new : b.drawn sid = none)
    (hx : x ∈ (totals sid 0 t).support) (h : r ∈ (Run0 g (k (some (fetched m sid false (deliver bad t named0 x 0 0))))
      (b.give 0 sid false (deliver bad t named0 x 0), 0) B).support) : r ∈ (Run0 g (m.fetch sid t false >>= k) (b, 0) B).support := by
  refine (PMF.mem_support_bind_iff ..).2 ⟨(some (deliver bad t named0 x 0 0), (b.give 0 sid false (deliver bad t named0 x 0), 0), B),
    (PMF.mem_support_map_iff ..).2 ⟨(_, _), ?_, rfl⟩, h⟩
  simp only [prepare, may, new, Option.elim]
  exact mem_bind x hx (mem_bind 0 (mem_bind 0 (mem_unif _) (mem_bind 0 (mem_each fun _ => mem_each fun _ => zero_dither _ _) (mem_pure _))) (mem_pure _))
theorem mem_join {sid old} (st : (m.stored old).isSome) :
    (((none, [.token ()]), m), (b.join sid, 0), B) ∈ (Run0 g (step 0 n m (.inl (.other (.coin sid old)))) (b, 0) B).support := by
  simp only [step, start, if_pos st]
  refine (PMF.mem_support_bind_iff ..).2 ⟨((), (b.join sid, 0), B),
    (PMF.mem_support_map_iff ..).2 ⟨((), b.join sid, 0), ?_, rfl⟩, mem_pure _⟩
  simp only [prepare, if_pos (show ∃ i ∈ some 0, ¬ bad i from ⟨0, rfl, by simp [bad]⟩)]
  exact mem_pure _
end Party

/-! ## Paths on which no reply is missing -/
theorem stopping_bind (p : Relay α) (f : α → Relay β) : stopping (p >>= f) = stopping p >>= (·.elim (pure none) fun a => stopping (f a)) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => by beta_reduce; split_ifs; exacts [rfl, ih r])
variable (g) in
/-- A path on which no reply is missing. -/
def Sure (p : Relay α) (c : Config (scheme caps)) (P : α → Config (scheme caps) → Prop) : Prop :=
  Can g (stopping p) c fun r c' => ∃ a, r = some a ∧ P a c'
theorem Sure.bind {p : Relay α} {f : α → Relay β} {P} (h : Sure g p c fun a c' => Sure g (f a) c' P) : Sure g (p >>= f) c P := by
  rw [Sure, stopping_bind]; exact .bind (Can.mono h fun _ _ ⟨_, e, h⟩ => e ▸ h)
theorem Sure.pure {a : α} {P} (h : P a c) : Sure g (pure a) c P := Can.pure ⟨a, rfl, h⟩
theorem Sure.mono {p : Relay α} {P P' : α → _ → Prop} (h : Sure g p c P) (i : ∀ a c, P a c → P' a c) : Sure g p c P' :=
  Can.mono h fun _ _ ⟨a, e, h⟩ => ⟨a, e, i _ _ h⟩
theorem Sure.map {p : Relay α} {f : α → β} {P} (h : Sure g p c fun a => P (f a)) : Sure g (f <$> p) c P := by
  rw [map_eq_pure_bind]; exact .bind (h.mono fun _ _ => .pure)
theorem Sure.call {x P} (h : Can g (call x) c fun r c' => ¬ Missing x r ∧ P r c') : Sure g (call x) c P :=
  Can.bind (p := Common.call x) (f := fun r => if Missing x r then .ret none else .ret (some r))
    (h.mono fun r _ ⟨e, h⟩ => by rw [if_neg e]; exact .pure ⟨r, rfl, h⟩)
theorem Sure.can {p : Relay α} {P} (h : Sure g p c P) : Can g p c P := by
  induction p generalizing c with
  | ret a => obtain ⟨r, hr, _, e, h⟩ := h; cases (PMF.mem_support_pure_iff ..).1 hr; cases e; exact .pure h
  | draw μ k ih =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', hr', h⟩ := ih y ⟨r, hr, h⟩
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr'⟩, h⟩
  | ask x k ih =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 (fixed_bind' g ((model caps).answer x c) _ ▸ hr :)
    beta_reduce at hr
    by_cases e : Missing x y.1
    · rw [if_pos e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; obtain ⟨_, e, -⟩ := h; cases e
    · rw [if_neg e] at hr
      obtain ⟨r', hr', h⟩ := ih y.1 ⟨r, hr, h⟩
      exact ⟨r', (fixed_bind' g ((model caps).answer x c) _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr'⟩, h⟩
theorem sure_go (A : At K c R notes m b B) {x o l} (hx : Next R R' n x)
    (h : (((o, l), m'), (b', 0), B') ∈ (Run0 g (step 0 n m x) (b, 0) B).support)
    (hs : ∀ σ, .signature σ ∈ l → x = .inr (.last 0 0 0) := by simp) :
    Sure g (go n x) c fun r c' => r = o ∧ At K c' R' (l.map (n, ·) ++ notes) m' b' B' :=
  .map (.call ((can_reply A hx h hs).mono fun _ _ ⟨e, A⟩ => by subst e; exact ⟨nofun, rfl, A⟩))
theorem sure_look (A : At K c R notes m b B) (y) (h : ¬ Missing (.ideal none (.inr (.inr y))) (some (B.look bad y).1)) :
    Sure g (look y) c fun r c' => r = some (B.look bad y).1 ∧ At K c' R notes m b (B.look bad y).2 := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl, kp⟩ := A
  refine .call ⟨(some (B.look bad y).1, ⟨w, st, (b, 0), (B.look bad y).2⟩), ?_, h, rfl, T, rfl, rfl, by cases y <;> exact kp⟩
  rw [serve_call, ← show w.Corrupt = bad from T.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem sure_name (A : At K c R notes m b B) (sid t) :
    Sure g (name sid t) c fun _ c' => At K c' R notes m (b.name caps bad sid t named0) B := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl, kp⟩ := A
  refine .map (.call ⟨(some (), ⟨w, st, (b.name caps bad sid t named0, 0), B⟩), ?_, nofun, T, rfl, rfl, kp⟩)
  rw [serve_call, ← show w.Corrupt = bad from T.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem sure_coin (A : At K c R notes m b B) {sid} (h : Tosses b sid) (x) :
    Sure g (coin sid) c fun r c' => r = x ∧ At K c' R notes m (b.toss sid x) B := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl, kp⟩ := A
  refine .map (.call ⟨(some (some x), ⟨w, st, (b.toss sid x, 0), B⟩), ?_, nofun, rfl, T, rfl, rfl, kp⟩)
  rw [serve_call]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true, prepare, if_pos h]
  exact mem_bind x (mem_unif _) (mem_pure _)
theorem sure_round (A : At K c R notes m b B) {x o l p v j} {B₀ : Board rounds} (hx : Next R R' n x) (hp : Pair01 p) (F : Fresh B₀ j)
    (r : rankOf p = j) (h : (((o, l), m'), (b', 0), (B₀.act bad 0 (.send p.at v)).2) ∈ (Run0 g (step 0 n m x) (b, 0) B).support)
    (hs : ∀ σ, .signature σ ∈ l → x = .inr (.last 0 0 0) := by simp) :
    Sure g (round n x p) c fun y c' => y = (o, v) ∧ ∃ B', (B'.sent p.at 0 = some v ∧ Keeps B₀ B') ∧ Fresh B' (j + 1) ∧
      At K c' R' (l.map (n, ·) ++ notes) m' b' B' := by
  have e : (B₀.act bad 0 (.send p.at v)).2.sent = put B₀.sent p.at 0 v := if_pos ⟨hp.member, (F _ r.ge).1⟩
  refine .bind ((sure_go A hx h hs).mono fun _ _ ⟨e₁, A⟩ => .bind ((sure_look A _ ?_).mono fun _ _ ⟨e', A⟩ =>
    .pure ⟨?_, _, ⟨?_, act_keeps _ _⟩, (sent_sum hp F r v).2, A⟩))
  · rw [(sent_sum hp F r v).1]; nofun
  · rw [e₁, e', (sent_sum hp F r v).1]; rfl
  · exact (congrFun₂ e ..).trans ((put_apply ..).trans (if_pos ⟨rfl, rfl⟩))
theorem sure_vow (A : At K c R notes m b B) (few : (tried R).length ≤ 2) {x p j} {m'' : Machine} (hp : Pair01 p) (F : Fresh B j) (r : rankOf p = j)
    (a : p.attempt = none) (h : Run0 g (step 0 n m (.inr x)) (b, 0) B = Run0 g m'.quiet (b, 0) (B.act bad 0 (.commit p.at 0)).2)
    (h' : step 0 n m' (.inr .committed) = m'.given (act (.release p.at)) m''.quiet) :
    Sure g (vow n x p) c fun _ c' => ∃ B', (B'.act bad 0 (.passes p.at)).1 ∧ Fresh (B'.act bad 0 (.passes p.at)).2 (j + 1) ∧
      At K c' R notes m'' b B' := by
  obtain ⟨f₁, f₂, f₃⟩ := vowed_facts hp F r a
  refine .bind ((sure_go (o := none) (l := []) (m' := m') (b' := b) (B' := (B.act bad 0 (.commit p.at 0)).2) A ⟨few, .inl ⟨rfl, rfl⟩⟩
    ((congrArg (_ ∈ PMF.support ·) h).mpr (mem_pure _))).mono fun _ _ ⟨_, A⟩ =>
    .bind ((sure_look A (.offer ..) (Option.some_ne_none _)).mono fun _ _ ⟨_, A⟩ => .bind ((sure_go (o := none) (l := []) (m' := m'') (b' := b)
      (B' := vowed B p) A ⟨few, .inl ⟨rfl, rfl⟩⟩ ?_).mono fun _ _ ⟨_, A⟩ => .pure ⟨_, f₂, f₃, A⟩)))
  rw [h']; exact (congrArg (_ ∈ PMF.support ·) (run_release f₁)).mpr (mem_pure _)
theorem sure_plain {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Config (scheme caps)) :
    Sure g (p.via oracle) c fun r c' => r = Hop.eval g p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih =>
    exact .bind (p := oracle z) ((Sure.call ((can_oracle z).mono fun _ _ h => ⟨id, h⟩)).mono fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _))
end Block.Sets.Witness
