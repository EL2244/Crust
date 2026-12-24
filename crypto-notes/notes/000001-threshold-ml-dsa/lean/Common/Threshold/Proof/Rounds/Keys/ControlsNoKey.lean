import Common.Threshold.Proof.Rounds.Keys.Counts
import Common.Threshold.Proof.Rounds.Keys.Step
/-! # The toy of keys: a key generation that gives no key fails -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {φ : Flaw} {g : Hash G → F}

theorem react_inbox (i run x a e) (s : Store F G N) : (react Φ φ i run x a e s).2.1.inbox = s.inbox := by
  unfold react
  dsimp only
  repeat' split
  all_goals rfl
theorem react_job (i run x a e) (s : Store F G N) (r y) (h : (react Φ φ i run x a e s).2.1.job r = some y) :
    s.job r = some y ∨ x = .inl y := by
  have up : ∀ y', update s.job run (some y') r = some y → s.job r = some y ∨ (Sum.inl y' : _ ⊕ In G N) = .inl y := fun y' q => by
    rw [update_apply] at q; split_ifs at q
    exacts [.inr (by rw [Option.some.inj q]), .inl q]
  revert h
  unfold react
  dsimp only
  repeat' split
  all_goals first | exact up _ | exact .inl
theorem react_key (i run x a e) (s : Store F G N) (X) (h : .key X ∈ (react Φ φ i run x a e s).1.2) :
    φ ≠ .mute ∧ ∃ y D c k C, s.job run = some y ∧ plan y = some (D, c, k) ∧ ∀ d ∈ c.parties, (d, .echo run C) ∈ s.inbox := by
  revert h
  unfold react
  dsimp only
  split
  case h_6 y hy =>
    split
    · rename_i D c k C z hp _ _
      by_cases q : ∃ d ∈ c.parties, (d, Letter.echo run C) ∉ s.inbox
      · rw [dif_pos q]; nofun
      · rw [dif_neg q]
        push Not at q
        exact fun h => ⟨by rintro rfl; simp at h, y, D, c, k, C, hy, hp, q⟩
    · nofun
  all_goals
    repeat' split
    all_goals simp [say, dealing]

/-- A property that rounds and unmarked calls keep holds at the end of a program with no marked call. -/
theorem runs_inv_calls {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {g : (x : O) → RO x} {K : Coordinator S}
    {M : Model S} {t l} {B : Cheaters S} {I : B.σ → Place S → Prop} (o : Act S → Bool)
    (round : ∀ b z ask, I b z → ∀ y ∈ (guarded g K B.name M (z.2.1.flatten ++ l.flatMap (·.frames))
      (B.answer (sent K B.name t l ask z.2.1) b) (opened K B.name t l ask z.2.1 z.1) z.2.2).support,
      I y.1.1.2 (after K B.name t l ask z.2.1 y.1.2 y.1.1.1 y.2))
    (net : ∀ b z x, o (.net x) = false → I b z → ∀ r ∈ (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared)).support,
      I b (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }))
    (p : Prog (Act S) Act.Reply α) (hp : p.Calls o 0) (b) (z : Place S) (h : I b z) :
    Runs g K M t l B p b z fun _ b z => I b z := by
  induction p generalizing z b with
  | ret a => exact h
  | draw p k ih => exact fun a _ => ih a (hp a) b z h
  | ask x k ih =>
    have hk : ∀ r, (k r).Calls o 0 := fun r => by simpa using hp.2 r
    cases x with
    | oracle x => exact ih _ (hk _) b z h
    | net x =>
      simp only [Runs]
      split_ifs with hb
      exacts [fun r hr => ih _ (hk _) _ _ (net b z x (by simpa using hp.1) h r hr), ih _ (hk _) b z h]
    | round ask => exact fun y hy => ih _ (hk _) _ _ (round b z ask h y hy)

variable (a : Committee (types F G N))
/-- Nobody is corrupt and no key is noted. Unless the flaw is `mute`, no message has been delivered and each job is a key generation for `a`. -/
def Quiet (c : Config (scheme Φ φ)) : Prop := (∀ i, ¬ c.log.Corrupt i) ∧ (∀ i run X, ¬ c.log.Noted i run (.key X)) ∧
  (φ ≠ .mute → c.shared.2 = [] ∧ ∀ i, (c.state i).inbox = [] ∧ ∀ run y, (c.state i).job run = some y → ∃ v, y = .keygen a v)
variable {a}
theorem Quiet.step (ha : a.parties.Nonempty) {c c' : Config (scheme Φ φ)} (h : Quiet a c) {i : Fin N} {run x y}
    (st : Steps g c i run x y c') (hx : ∀ t, x = .inl t → (Task.keygen a a.parties).Covers t) : Quiet a c' := by
  have ev := st.events
  obtain ⟨-, -, k, rfl, rfl⟩ := steps_result st
  refine ⟨fun j q => h.1 j (by simpa [Log.Corrupt, ev] using q), fun j r X ⟨x', o, n, q, hn⟩ => ?_, fun hφ => ?_⟩
  · rw [ev] at q
    rcases List.mem_cons.1 q with q | q
    · obtain ⟨-, -, -, -, rfl⟩ := Event.step.inj q
      obtain ⟨hφ, y, D, b, k', C, h₁, h₂, h₃⟩ := react_key _ _ _ _ _ _ _ hn
      obtain ⟨e, e'⟩ := h.2.2 hφ
      obtain ⟨v, rfl⟩ := (e' i).2 _ _ h₁
      cases h₂
      obtain ⟨d, hd⟩ := ha
      have := h₃ d hd
      rw [(e' i).1, e] at this
      cases this
    · exact h.2.1 j r X ⟨x', o, n, q, hn⟩
  · obtain ⟨e, e'⟩ := h.2.2 hφ
    refine ⟨by show others c.shared.2 i = []; rw [e]; rfl, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [stepped, afterStep_self]
      refine ⟨(react_inbox ..).trans (by rw [(e' j).1, e]; rfl), fun r t q => ?_⟩
      rcases react_job _ _ _ _ _ _ _ _ q with q | rfl
      · exact (e' j).2 _ _ q
      · have := hx t rfl
        cases t with
        | keygen b v => exact ⟨v, by rw [show b = a from this]⟩
        | other v =>
          simp only [result, react] at q
          split at q <;> exact (e' j).2 _ _ q
        | _ => exact this.elim
    · rw [stepped, afterStep_ne _ hj]; exact e' j
theorem Quiet.obeys (ha : a.parties.Nonempty) {ask l} {z z' : Stage (scheme Φ φ)} (o : Obeys g ask l z z')
    (hx : ∀ d x t, ask d = some x → x.2 = .inl t → (Task.keygen a a.parties).Covers t) (held : ∀ i, z.held i = none)
    (h : Quiet a z.game) : Quiet a z'.game := by
  induction o with
  | nil => exact h
  | skip _ _ ih => exact ih held h
  | honest e _ _ st _ ih => exact ih held (h.step ha st fun t => hx _ _ t e)
  | corrupt _ _ e => rw [held] at e; cases e
theorem machine_self (d : Fin N) : machine (scheme Φ φ) () d = some d :=
  machine_of_sole (S := scheme Φ φ) (w := ⟨(), []⟩) fun _ => Iff.rfl

/-- A round beside obedient cheaters with nobody corrupt leaves no open request, and each of its frames is kept. -/
theorem obedient_round {K : Coordinator (scheme Φ φ)} {s t l ask} {z : Place (scheme Φ φ)} {y : Stage (scheme Φ φ)}
    (empty : ∀ d, z.1 d = none)
    (o : Obeys g (sent K s t l ask z.2.1) t.parties.toList ⟨fun _ => none, fun _ => none, opened K s t l ask z.2.1 z.1, z.2.2⟩ y) :
    (∀ d, closed K s t l ask z.2.1 y.mail y.said d = none) ∧ ∀ f ∈ framesOf K s t l ask z.2.1 y.mail y.said, f.Kept := by
  have key : ∀ d, (sent K s t l ask z.2.1 d = none ∧ y.mail d = none) ∨
      ∃ x v, sent K s t l ask z.2.1 d = some x ∧ y.mail d = some (x, some (some v)) ∧ y.said d = some v.1 := fun d => by
    cases q : sent K s t l ask z.2.1 d with
    | none =>
      refine .inl ⟨rfl, Eq.trans ?_ ((opened_none q).trans (empty d))⟩
      by_cases hd : d ∈ t.parties.toList
      · exact ((o.kept (Finset.nodup_toList _) hd).1 q).2
      · exact (o.other hd).2
    | some x =>
      obtain ⟨v, e, e'⟩ := ((o.kept (Finset.nodup_toList _) (Finset.mem_toList.2 (sent_some.1 q).2.1)).2 x q d
        (machine_self d)).2 rfl
      exact .inr ⟨x, v, rfl, e, e'⟩
  refine ⟨fun d => ?_, fun f hf => ?_⟩
  · rcases key d with ⟨-, e⟩ | ⟨x, v, q, e, e'⟩
    · unfold closed; split_ifs; exacts [rfl, e]
    · simp [closed, heard, due_sent q, e, e']
  · obtain ⟨-, hd, hh⟩ := mem_framesOf.1 hf
    rcases key f.card with ⟨-, e⟩ | ⟨x, v, q, e, e'⟩
    · rw [due_sub hd] at e; cases e
    · rw [due_sub hd] at e
      rw [Frame.Kept, show f.step = _ from (Prod.ext_iff.1 (Option.some.inj e)).2, hh, e']; rfl
def isNet : Act (scheme Φ φ) → Bool | .net _ => true | _ => false
theorem no_net (run k) (c : Committee (types F G N)) (Q) : (session (Φ := Φ) (φ := φ) false run k (.keygen c Q)).Calls isNet 0 := by
  have ak (P run x) : (ask (Φ := Φ) (φ := φ) P run x).Calls isNet 0 := Prog.Calls.call_zero rfl 0
  refine Prog.Calls.ite trivial (Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.ite trivial trivial) le_rfl)
  exact (ak ..).bind_le (b := 0) (fun _ => Prog.Calls.ite trivial ((ak ..).bind_le (b := 0) (fun _ => Prog.Calls.ite trivial
    ((ak ..).bind_le (b := 0) (fun _ => trivial) le_rfl)) le_rfl)) le_rfl
theorem fitting_of_clean {w : Log (scheme Φ φ)} (h : ∀ i, ¬ w.Corrupt i) {c : Committee (types F G N)} (hc : 0 < c.T) :
    (model Φ φ).Fitting w c := by
  show #(filter _ _) < _ ∧ #(filter _ _) ≤ _
  rw [filter_false_of_mem fun x _ => not_not_intro ((clean_iff w x).2 (h x))]
  exact ⟨hc, Nat.zero_le _⟩
theorem eq_one {p : Prog (Hash G) (fun _ => F) Prop} (h : ∀ g, (Env.fixed g).Pr p = 1) :
    FixedAndRandom fun E : Env (Hash G) (fun _ => F) => E.Pr p = 1 :=
  (fixedAndRandom_ge p (ε := 0) fun g => by rw [h g]; norm_num).imp fun E q => le_antisymm (E.pr_le_one p) (by simpa using q)
theorem noKeyFails : NoKeyFails := by
  intro F G _ _ _ N Φ name a hT hT' x hx
  have ha : a.parties.Nonempty := card_pos.1 (hT.trans_le hT')
  obtain ⟨φ, timely⟩ := x
  have hφ : φ ≠ .mute → timely = false := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp
  intro K M
  refine eq_one fun g => ?_
  let t : Task (types F G N) := .keygen a a.parties
  let I (b : (following Φ φ name fun _ => t).σ) (z : Place (scheme Φ φ)) : Prop :=
    b = ((), fun _ => none, t.parties.toList) ∧ Settled K name (z.2.1.flatten ++ []) z.1 z.2.2 ∧ (∀ d, z.1 d = none) ∧
      (∀ f ∈ z.2.1.flatten, f.Kept) ∧ Quiet a z.2.2
  refine adv_eq_one (K := K) (M := M) (following Φ φ name fun _ => t) ∅ 1 _ (fun k m b u l c => if k = 0 then
    ∃ rs v, l = [⟨t, rs, v⟩] ∧ (∀ f ∈ rs.flatten, f.Kept) ∧ Quiet a c else
    k = 1 ∧ b.2.1 = (fun _ => none) ∧ l = [] ∧ u = (fun _ => none) ∧ Settled K name [] u c ∧ Quiet a c) ?_ ?_ ?_
  · intro r hr
    obtain rfl : r = ((), fun _ => {}, [], []) := by simpa using hr
    exact ⟨rfl, rfl, rfl, rfl, Settled.start _ _, by simp [Log.Corrupt], by simp [Log.Noted], fun _ => ⟨rfl, fun _ => ⟨rfl, nofun⟩⟩⟩
  · intro k m b u l c h y hy
    replace h := (if_neg k.succ_ne_zero).mp h
    obtain ⟨hk, hb, rfl, rfl, set, q⟩ := h
    obtain rfl : k = 0 := by omega
    obtain rfl := (guarded_pure _ _ _).1 hy
    refine Runs.mono (Q := fun _ b z => I b z) (runs_inv_calls (fun x => if φ = .mute then false else isNet x) ?_ ?_ _ ?_ _ _ ?_) ?_
    · rintro _ z ask ⟨rfl, set, empty, kept, q⟩ y hy
      obtain ⟨e₁, e₂, o⟩ := obeys_round (fun _ _ _ _ _ => trivial) (l := []) set (fun i => iff_of_true rfl (q.1 i)) hy
      obtain ⟨c₁, c₂⟩ := obedient_round empty o
      refine ⟨Prod.ext rfl (Prod.ext (funext fun i => (o.held_iff i).2 rfl) e₂), set.round (plays_of_guarded _ _ _ y hy), c₁,
        fun f hf => (List.mem_append.1 hf).elim (c₂ f) (kept f),
        Quiet.obeys ha o (fun d x t' e e' => ((sent_some.1 e).2.2.2 t' e').1) (fun _ => rfl) q⟩
    · rintro b z x hx ⟨hb, set, empty, kept, q⟩ r -
      refine ⟨hb, ⟨⟨set.1.mail, set.1.frames, set.1.started⟩, set.2⟩, empty, kept, q.1, q.2.1, fun n => ?_⟩
      rw [if_neg n] at hx; cases hx
    · by_cases n : φ = .mute
      · simp only [n, if_true]; exact Prog.Calls.none _ _
      · simp only [n, if_false]
        obtain rfl := hφ n
        exact no_net ..
    · exact ⟨Prod.ext rfl (Prod.ext hb rfl), set, fun _ => rfl, nofun, q⟩
    · rintro x b z ⟨hb, set, empty, kept, q⟩
      exact ⟨_, _, rfl, kept, q⟩
  · rintro m b u l c ⟨rs, v, rfl, kept, q⟩
    have clean : ∀ d, c.log.Clean d := fun d => (clean_iff _ d).2 (q.1 d)
    refine goal_sure ⟨fun _ _ e => e, fun x hx => ?_, nofun⟩ (fun _ f hf _ => .inl (kept f (by simpa [Record.frames] using hf)))
      fun d hd b hb => ?_
    · cases hx; exact fitting_of_clean q.1 hT
    · simp only [Coordinator.done, t, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd hb
      subst hd hb
      refine ⟨⟨nofun, fun x hx => by cases hx; exact subset_rfl, hT, hT'⟩, ⟨nofun, fun x hx => by cases hx; simp⟩,
        fun d _ => ⟨⟨clean d, nofun, fun e => e.2.elim fun _ e => nomatch e.1⟩, fun e => e.elim (fun ⟨f, hf, _, n⟩ => n (kept f hf)) (·.1)⟩, ?_⟩
      rintro ⟨h, D, ⟨⟨⟨P, new, -⟩, -, -, -, many⟩, -⟩, -⟩
      obtain rfl : a = h.com := by
        rcases new with e | ⟨_, e⟩ <;> cases e; rfl
      obtain ⟨d, hd⟩ := card_pos.1 (hT.trans_le many)
      obtain ⟨i, -, run, y, -, -, n, -⟩ := (mem_filter.1 hd).2 (clean d)
      exact q.2.1 _ _ _ n
end Common.Threshold.Rounds.Keys
