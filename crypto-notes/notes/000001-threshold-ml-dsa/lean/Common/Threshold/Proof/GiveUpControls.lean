import Common.Threshold.Statement.GiveUp
import Common.Threshold.Proof.VotesFail
import Common.Threshold.Proof.AverageFrom
import Common.Tools.OracleTable
/-! # Controls for a signer that may give up

A session with one signer is stalled, and its signer framed, whenever the one signature fails. A signer that draws nothing
has no chance of failure strictly between 0 and 1, and a toy that tosses a coin has one. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common
open scoped ENNReal

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {g : (x : Q) → R x} {code : Ballot N → Bytes}
  {π : Policy N Γ} {pub : Fin N → Γ.PK} {sk : Fin N → Γ.SK} {C : Finset (Fin N)} {r : Request (VoteTypes N Γ)}

/-- The signer gives no valid signature, except with its chance to succeed. -/
theorem sign_fails_bnd (m : Bytes) (k : Γ.PK × Γ.SK) :
    Bnd (fixed g (Γ.sign k.2 m)) (fun s => ∀ s', s = some s' → ¬ Sure g (Γ.verify k.1 m s'))
      (fixed g (Γ.sign k.2 m >>= verifyOpt Γ k m) True) := by
  unfold Bnd
  rw [fixed_bind, PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun s => ?_
  by_cases h : ∀ s', s = some s' → ¬ Sure g (Γ.verify k.1 m s')
  · rw [Set.indicator_of_notMem (show s ∉ {s | ¬ ∀ s', s = some s' → ¬ Sure g (Γ.verify k.1 m s')} from fun hn => hn h)]
    exact zero_le
  · rw [Set.indicator_of_mem (show s ∈ {s | ¬ ∀ s', s = some s' → ¬ Sure g (Γ.verify k.1 m s')} from h)]
    push Not at h
    obtain ⟨s', rfl, hv⟩ := h
    rw [show fixed g (verifyOpt Γ k m (some s')) True = 1 from fixed_true_of_support g hv, mul_one]

/-- A signing step gives no valid vote, except with the signer's chance to succeed. -/
theorem sign_answer_fails {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) {j : Fin N}
    {run : ℕ} (hm : May code π pub c.log.events j run (.inl (.sign r))) (hj : j ∈ r.signers) (hr : Sound r) :
    Bnd (fixed g ((voteModel code π).answer (.step j run (.inl (.sign r))) c))
      (fun y => ∃ s : Option Γ.Sig, y.1 = some (s.map fun s => (r.aux, j, ballotOf r, s), [.release ()]) ∧
        ∀ s', s = some s' → ¬ Valid g code pub (j, ballotOf r, s'))
      (fixed g (Γ.sign (sk j) (code (ballotOf r)) >>= verifyOpt Γ (pub j, sk j) (code (ballotOf r))) True) := by
  obtain ⟨⟨p, l⟩, st, sh⟩ := c
  have hp : pub = p := I.pub_eq.symm
  subst hp
  have hs : st j = deskOf g code π pub sk j l := I.state j
  have hm2 := hm
  unfold May at hm2
  simp only [Model.answer]
  rw [if_pos hm2, sample_bind, fixed_draw, PMF.pure_bind, fixed_bind]
  refine Bnd.then (A := fun z => ∃ s : Option Γ.Sig, z.1.1 = (s.map fun s => (r.aux, j, ballotOf r, s), [.release ()]) ∧
    ∀ s', s = some s' → ¬ Valid g code pub (j, ballotOf r, s')) ?_ ?_
  · rw [if_pos (And.intro hj hr), serve_onOracles, fixed_map, bnd_map]
    have e : (st j).sk = sk j := by rw [hs]; exact (desk_pub j l).2
    rw [e]
    exact (sign_fails_bnd (code (ballotOf r)) (pub j, sk j)).mono (fun s _ h => ⟨s, rfl, h⟩) le_rfl
  · rintro ⟨⟨⟨o, n⟩, d⟩, z⟩ - ⟨s, e, hv⟩ y hy
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨s, congrArg some e, hv⟩

variable (g pub r) in
/-- No valid vote on the ballot has reached the coordinator. -/
def NoVote (l : List (Event (votes code π))) : Prop :=
  ∀ c s, some (c, ballotOf r, s) ∈ (Log.mk pub l).got r.aux.1 r.aux.2 → ¬ Valid g code pub (c, ballotOf r, s)

/-- The network carries the vote of the first signer, which is not valid except with the signer's chance to succeed. -/
theorem carry_fails (hD : DetVerifier Γ) (hd : Drivable C r) {c : Config (votes code π)} (I : VoteInv g code π pub sk C c)
    (G : Going g pub r ∅ ∅ c.log.events) {j : Fin N} (hj : j ∈ r.signers \ C) :
    Bnd (fixed g ((carry code π r j).serve (voteModel code π).answer c))
      (fun y => VoteInv g code π pub sk C y.2 ∧ Going g pub r {j} ∅ y.2.log.events ∧ NoVote g pub r y.2.log.events)
      (fixed g (Γ.sign (sk j) (code (ballotOf r)) >>= verifyOpt Γ (pub j, sk j) (code (ballotOf r))) True) := by
  have hj' := mem_sdiff.1 hj
  have m₁ : May code π pub c.log.events j (r.aux.2 + 1) (.inl (.sign r)) := by
    refine ⟨fun h => hj'.2 ((I.bad j).1 h), ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩, fun _ t ht => ?_⟩
    rcases G.only _ _ _ ht with ⟨-, e⟩ | ⟨-, e⟩
    · omega
    · simp at e
  have ev : Bnd (fixed g ((carry code π r j).serve (voteModel code π).answer c)) (fun y => NoVote g pub r y.2.log.events)
      (fixed g (Γ.sign (sk j) (code (ballotOf r)) >>= verifyOpt Γ (pub j, sk j) (code (ballotOf r))) True) := by
    rw [carry, Pg.serve_bind, Pg.serve_call, fixed_bind]
    refine Bnd.then (sign_answer_fails I m₁ hj'.1 hd.1) fun y₁ h₁ ⟨s, e, hv⟩ y hy => ?_
    obtain ⟨I₁, o, n, -, l₁, -⟩ := runs hD I m₁ h₁
    have old : ∀ v, some v ∉ (Log.mk pub y₁.2.log.events).got r.aux.1 r.aux.2 := fun v h => by
      rw [l₁, got_inl] at h; simpa using G.voters v h
    rw [e] at hy
    cases s with
    | none =>
      simp only [Option.map_none, Option.bind] at hy
      rw [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact fun c' s' h => absurd h (old _)
    | some s =>
      simp only [Option.map_some, Option.bind] at hy
      rw [Pg.serve_map, Pg.serve_call, Pg.map_eq, mem_support_fixed_bind] at hy
      obtain ⟨y₂, h₂, hy⟩ := hy
      simp only [fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rcases (answer_step hD I₁ _ _ _ y₂ h₂).2 with ⟨-, rfl⟩ | ⟨o', n', -, l₂⟩
      · exact fun c' s' h => absurd h (old _)
      · intro c' s' h
        dsimp only at h
        rw [l₂, got_inr] at h
        rcases List.mem_append.1 h with h | h
        · simp only [and_self, if_true, List.mem_singleton, Option.some.injEq, Prod.mk.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hv _ rfl
        · exact absurd h (old _)
  refine ev.mono (fun y hy h => ?_) le_rfl
  obtain ⟨I', G', -⟩ := carry_go hD hd I G hj (by simp) hy
  exact ⟨I', by simpa using G', h⟩

/-- With one signer, the network ends at the first tick with no valid vote delivered, except with the chance that one
signature under a fresh key succeeds. -/
theorem solo_ends (hD : DetVerifier Γ) (hd : Drivable ∅ r) {j : Fin N} (hj : r.signers = {j}) :
    Bnd (fixed g ((voteModel code π).play ∅ (network code π ∅ r)))
      (fun y => y.1 = (⟨r.share, r.aux.1, r.aux.2⟩, r) ∧ ∃ pub sk o n u, VoteInv g code π pub sk ∅ y.2 ∧
        y.2.log = ⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: u⟩ ∧ Going g pub r (r.signers \ ∅) ∅ u ∧ NoVote g pub r u)
      (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 (code (ballotOf r)) >>= verifyOpt Γ k (code (ballotOf r))) True) := by
  have e : r.signers \ ∅ = {j} := by rw [sdiff_empty, hj]
  rw [play_fixed, fixed_bind, PMF.bind_apply, ← mean_each g (fun _ : Fin N => Γ.keygen) j]
  refine Bnd.bind_mean fun ks hks => ?_
  have I := start_inv (code := code) (π := π) (C := ∅) ks hks
  rw [network, Pg.serve_bind, Pg.serve_call, fixed_bind, ← zero_add (fixed g _ True)]
  refine (bnd_of_support (P := fun y₁ => VoteInv g code π (fun i => (ks i).1) (fun i => (ks i).2) ∅ y₁.2 ∧
    Going g (fun i => (ks i).1) r ∅ ∅ y₁.2.log.events) fun y₁ h₁ => coord_go hD hd I rfl h₁).bind fun y₁ _ ⟨I₁, G₁⟩ => ?_
  rw [e, toList_singleton, carryAll, carryAll, Pg.bind_assoc, Pg.serve_bind, fixed_bind]
  refine Bnd.then (carry_fails hD hd I₁ G₁ (e ▸ mem_singleton_self j)) fun y₂ _ ⟨I₂, G₂, V₂⟩ y hy => ?_
  rw [Pg.pure_eq, Pg.ret_bind, Pg.serve_bind, Pg.serve_call, mem_support_fixed_bind] at hy
  obtain ⟨y₃, h₃, hy⟩ := hy
  obtain ⟨o', n', I₃, l₃⟩ := tick_go hD hd I₂ G₂ h₃
  simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨rfl, _, _, o', n', _, I₃, l₃, G₂, V₂⟩

/-- A note that the policy gives at a tick alone comes after a tick. -/
theorem tick_of_note {l : List (Event (votes code π))} (h : Tr g code π pub sk l) {i : Fin N} {run : ℕ} {y}
    (hy : y ≠ .release ()) (hπ : ∀ r got, y ∉ π false r got) (a : y ∈ (Log.mk pub l).notes i run) :
    1 ≤ (voteWire code π).ticks ⟨pub, l⟩ i run := by
  induction h with
  | nil => simp [Log.notes] at a
  | corrupt j _ ih => rw [notes_corrupt] at a; unfold Wire.ticks; rw [got_corrupt]; exact ih a
  | @step j k x o n l _ _ sy ih =>
    rw [notes_step] at a; rw [ticks_step]
    rcases List.mem_append.1 a with a | a
    · split_ifs at a with e
      · rcases says_note sy a with e' | ⟨t, r, got, b, c⟩
        · exact absurd e' hy
        · cases t with
          | false => exact absurd b (hπ _ _)
          | true => rw [if_pos ⟨e.1, e.2, (c rfl).1⟩]; omega
      · simp at a
    · have := ih a; omega

/-- With no valid vote delivered, the coordinator holds no vote at any moment up to its tick. -/
theorem no_vote_held {u v : List (Event (votes code π))} {o n} (V : NoVote g pub r u)
    (hv : v <:+ .step r.aux.1 r.aux.2 (.inr none) o n :: u) (c : Fin N) :
    (deskOf g code π pub sk r.aux.1 v).votes r.aux.2 (ballotOf r) c = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun s hs => ?_
  obtain ⟨a, b⟩ := votes_valid _ _ _ _ _ hs
  have : some (c, ballotOf r, s) ∈ (Log.mk (S := votes code π) pub
      (.step r.aux.1 r.aux.2 (.inr none) o n :: u)).got r.aux.1 r.aux.2 := (hv.sublist.filterMap _).subset b
  rw [got_inr] at this
  rcases List.mem_append.1 this with h | h
  · simp at h
  · exact V c s h a

theorem play_map {τ : Types} {S : Scheme τ Q R} (M : Model S) (C : Finset τ.Id) {α β : Type} (f : α → β) (A : Adversary S α) :
    M.play C (fun x => f <$> A x) = (fun y => (f y.1, y.2)) <$> M.play C A := by
  unfold Model.play
  rw [Pg.map_bind]
  exact congrArg (fun k => S.setup >>= k) (funext fun ⟨_, _, _⟩ => Pg.serve_map ..)

theorem fails_le {p q : Prog Q R Prop} (h : Bnd (fixed g q) (fun b => b) (fixed g p True)) :
    (Env.fixed g).Pr (Not <$> p) ≤ ∑ _i ∈ ({()} : Finset Unit), (Env.fixed g).Pr q := by
  rw [sum_singleton, Env.pr_not, Env.Pr_fixed, Env.Pr_fixed]
  have t1 := ENNReal.le_toReal_sub (a := 1) (PMF.apply_ne_top (fixed g p) True)
  have t2 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h.true_ge
  rw [ENNReal.toReal_one] at t1
  exact t1.trans t2

theorem giving_up_loses : GivingUpLoses := by
  intro Q R N Γ code r j hD hd hj M W m
  have hT : 0 < r.share.key.1 := lt_of_le_of_lt (Nat.zero_le _) hd.2.2.2
  have hs : r.share.key.1 ≤ #(r.signers \ ∅) := by simpa using hd.2.1
  refine ((fixedAndRandom_le_sum {()} (Not <$> (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m))
    (fun _ => M.game ∅ (M.stalled W 1) (network code fair ∅ r)) fun g => fails_le ?_).and
    (fixedAndRandom_le_sum {()} (Not <$> (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m))
    (fun _ => M.game ∅ M.framed fun x => (·, j, ()) <$> network code fair ∅ r x) fun g => fails_le ?_)).imp fun E h => ?_
  · rw [Model.game, fixed_bind]
    refine Bnd.then (solo_ends hD hd hj) fun ⟨a, ⟨lg, st, sh⟩⟩ _ ⟨e, pub, sk, o, n, u, I, el, G, V⟩ b hb => ?_
    obtain rfl : a = _ := e
    obtain rfl : lg = _ := el
    simp only [Model.stalled] at hb
    rw [network_first calm_fair I.tr G] at hb
    simp only [] at hb
    rw [mem_support_fixed_bind] at hb
    obtain ⟨s, hs', hb⟩ := hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]
    refine ⟨network_live calm_fair hd I.tr G I.bad (.inr hs), signed_never g _ _ _ (fun s h => ?_) s hs'⟩
    rcases note_from I.tr h with e | ⟨v, hv, t, r', rq, hy⟩
    · cases e
    · obtain rfl : r' = r := by
        have a1 := (request_iff I.tr _ _ r').2 (started_suffix pub _ hv ((request_iff (I.tr.suffix hv) _ _ r').1 rq))
        have a2 := (request_iff I.tr _ _ r).2 (started_tick.2 G.started)
        exact Option.some.inj (a1.symm.trans a2)
      rw [funext (no_vote_held V hv)] at hy
      cases t <;> simp [fair, Nat.not_le.2 hT] at hy
  · rw [Model.game, play_map, Pg.bind_map, fixed_bind]
    refine Bnd.then (solo_ends hD hd hj) fun ⟨a, ⟨lg, st, sh⟩⟩ _ ⟨e, pub, sk, o, n, u, I, el, G, V⟩ b hb => ?_
    obtain rfl : a = _ := e
    obtain rfl : lg = _ := el
    simp only [Model.framed, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]
    obtain ⟨l1, l2, l3, l4, -⟩ := network_live (b := false) calm_fair hd I.tr G I.bad (.inr hs)
    have cl : (Log.mk (S := votes code fair) pub (.step r.aux.1 r.aux.2 (.inr none) o n :: u)).Clean j :=
      ⟨⟨j, rfl, trivial⟩, fun ⟨i, _, h⟩ => by simpa using (I.bad i).1 h⟩
    have hj' : j ∈ r.signers := hj ▸ mem_singleton_self j
    refine ⟨l1, l2, l4, cl, _, first_last _ _ _ _ ?_ fun v hv h => ?_, l3.2.2.1 j hj' cl⟩
    · rw [notes_step, if_pos ⟨rfl, rfl⟩, tick_notes I.tr G.started hd.1,
        funext (no_vote_held (o := o) (n := n) V (List.suffix_cons _ _))]
      simp [fair, Nat.not_le.2 hT, hj']
    · have a := tick_of_note (I.tr.tail.suffix hv) (by simp) (fun r got h => by
        unfold fair at h; split_ifs at h <;> simp_all) h
      have b := ticks_suffix pub u (voteWire code fair) hv r.aux.1 r.aux.2
      rw [G.quiet] at b; omega
  · simp only [sum_singleton, Env.pr_not] at h
    exact h

/-- A run under random oracles keeps each value of its table. -/
theorem ro_keeps {α : Type} (ν : (x : Q) → PMF (R x)) (p : Prog Q R α) (T : Tab R) (x : Q) (v : R x) (h : T x = some v) :
    ∀ r ∈ (lawWith (ro ν) p T).support, r.2 x = some v :=
  lawWith_inv (Inv := fun T' : Tab R => T' x = some v) (fun y T' hT r hr => by
    obtain ⟨e, same⟩ := mem_ro ν hr
    rw [e]
    by_cases hy : x = y
    · subst hy; rw [update_self, same v hT]
    · rw [update_of_ne hy]; exact hT) p h
/-- A program that draws nothing gives the same result again from the table that a run of it left. -/
theorem lazy_again {α : Type} (ν : (x : Q) → PMF (R x)) (p : Prog Q R α) (hp : NoDraw p) (T : Tab R) :
    ∀ r ∈ (lawWith (ro ν) p T).support, lazy ν p r.2 = PMF.pure r.1 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; rfl
  | draw p k ih => exact hp.elim
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have e : r.2 x = some y.1 := ro_keeps ν _ y.2 x y.1 (by rw [(mem_ro ν hy).1, update_self]) r hr
    rw [lazy, e]
    exact ih y.1 (hp _) y.2 r hr

theorem no_draw_no_middle : NoDrawNoMiddle := by
  intro Q R Γ G δ hD hS hδ
  refine ⟨fun g h k hk m => ?_, fun ν c n hc h k hk m T hT => ?_⟩
  swap
  · have nd : NoDraw (Γ.sign k.2 m >>= verifyOpt Γ k m) := noDraw_seq (hS _ _) fun s => by
      cases s; exacts [trivial, hD _ _ _]
    have cl : (Γ.sign k.2 m >>= verifyOpt Γ k m).Calls (fun _ => true) (2 * c) :=
      Prog.Calls.bind_le (b := c) (hc.2.1 _ _) (fun s => by cases s; exacts [trivial, hc.2.2 _ _ _]) (by omega)
    have all : ∀ r ∈ (lawWith (ro ν) (Γ.sign k.2 m >>= verifyOpt Γ k m) T).support, r.1 := fun r hr => by
      have := h k hk m r.2 ((ro_table_grows ν cl.law (fun _ => rfl) T r hr).trans (by push_cast; exact add_le_add hT le_rfl))
      rw [lazy_again ν _ nd T r hr, PMF.pure_apply] at this
      split_ifs at this with e
      · exact e ▸ trivial
      · rw [ENNReal.toReal_zero] at this; linarith
    have one := (mean_congr _ (g' := fun _ => 1) fun r hr => ind_pos (all r hr)).trans (mean_const _ _)
    rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]
    exact (congrArg ENNReal.toReal one).ge.trans' (by simp)
  have h1 := h k hk m
  obtain ⟨s, hs⟩ := fixed_noDraw g _ (hS k.2 m)
  obtain ⟨b, hb⟩ : ∃ b, fixed g (Γ.sign k.2 m >>= verifyOpt Γ k m) = PMF.pure b := by
    rw [fixed_bind, hs, PMF.pure_bind]
    cases s with
    | none => exact ⟨False, rfl⟩
    | some s => exact fixed_noDraw g _ (hD _ _ _)
  rw [hb, PMF.pure_apply] at h1 ⊢
  split_ifs at h1 ⊢ with e
  · simp
  · rw [ENNReal.toReal_zero] at h1; linarith

/-! ## The toy -/
/-- With no oracle, a table changes nothing. -/
theorem lazy_closed {α : Type} (ν : (x : Empty) → PMF Unit) (p : Prog Empty (fun _ => Unit) α) (T) :
    lazy ν p T = fixed (fun _ => ()) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact x.elim
theorem moody_sign (k : Unit × Bool) (m : Bytes) :
    fixed (fun _ => ()) (moody.sign k.2 m >>= verifyOpt moody k m) True = if k.2 then 2⁻¹ else 0 := by
  rw [Pg.bind_map, sample_bind, fixed_draw, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  obtain ⟨u, b⟩ := k
  cases b <;> simp [verifyOpt]
theorem moody_keys (φ : Unit × Bool → PMF Prop) :
    ((fixed (fun _ => ()) moody.keygen).bind φ) True = 4⁻¹ * φ ((), false) True + 3 * (4⁻¹ * φ ((), true) True) := by
  rw [fixed_map, PMF.bind_map, show fixed (fun _ => ()) (sample (unif (Fin 4)) : Prog Empty (fun _ => Unit) _) = unif (Fin 4)
    from PMF.bind_pure _, PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
  simp
  ring
theorem moody_rare : RareOutside moody (.fixed fun _ => ()) (fun k => k.2 = true) (1 / 4) := by
  rw [RareOutside, Env.Pr_fixed, Pg.map_eq, fixed_bind, moody_keys]
  simp
theorem moody_signs : SignsUnder moody (fun _ => ()) (fun k => k.2 = true) (1 / 2) := by
  intro k hk m
  rw [moody_sign, if_pos hk]
  norm_num
theorem moody_once (m : Bytes) :
    (Env.fixed fun _ => ()).Pr (moody.keygen >>= fun k => moody.sign k.2 m >>= verifyOpt moody k m) = 3 / 8 := by
  rw [Env.Pr_fixed, fixed_bind, moody_keys, moody_sign, moody_sign]
  norm_num
/-- The network of the toy gives one command to sign. -/
theorem solo_counts (code : Ballot 1 → Bytes) (m : Bytes) (x) :
    (network code fair ∅ (soloRequest m) x).Calls Move.isSign 1 := by
  have e : (soloRequest m).signers \ ∅ = {0} := by simp [soloRequest]
  rw [network, e, toList_singleton, carryAll, carryAll, carry]
  refine Prog.Calls.bind_le (a := 0) (b := 1) (.call_zero rfl _) (fun _ => .bind_le (a := 1) (b := 0)
    (.bind_le (a := 1) (b := 0) (.bind_le (a := 1) (b := 0) (.call_one _) (fun y => ?_) le_rfl) (fun _ => .pure _ _) le_rfl)
    (fun _ => .bind_le (a := 0) (b := 0) (.call_zero rfl _) (fun _ => .pure _ _) le_rfl) le_rfl) le_rfl
  split
  · exact .map (.call_zero rfl _)
  · exact .pure _ _

theorem moody_meets (h : VotesMeetExcept) : MoodyMeets := by
  unfold MoodyMeets
  intro G g
  have hD : DetVerifier moody := fun _ _ _ => trivial
  refine ⟨hD, ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩, moody_rare, moody_signs,
    fun ν n => ⟨?_, fun k hk m T _ => ?_⟩, fun δ hδ hs => ?_, fun δ hδ hs => ?_, fun code m => ?_⟩
  · have := moody_rare
    rwa [RareOutside, Env.Pr_fixed, ← lazy_closed ν _ fun _ => none, ← Env.law_random] at this
  · rw [lazy_closed]; exact moody_signs k hk m
  · have := hs ((), true) rfl []
    rw [moody_sign] at this
    norm_num at this hδ; linarith
  · have := hs ((), false) trivial []
    rw [moody_sign] at this
    norm_num at this; linarith
  · intro M A
    have hd : Drivable ∅ (soloRequest m) := ⟨⟨rfl, subset_rfl⟩, by simp [soloRequest], by simp, by simp [soloRequest]⟩
    have lo := (giving_up_loses _ _ 1 moody code (soloRequest m) 0 hD hd (by simp [soloRequest])).1 g
    have hi := h _ _ 1 moody code g ∅ G (1 / 4) (1 / 2) 1 hD (by norm_num) moody_rare moody_signs
    have a := hi.1 A (solo_counts code m)
    have b := hi.2 (fun x => (·, 0, ()) <$> A x) fun x => (solo_counts code m x).map
    dsimp only at lo
    rw [moody_once] at lo
    exact ⟨⟨le_of_eq_of_le (by norm_num) lo.1, a.trans_eq (by norm_num)⟩, le_of_eq_of_le (by norm_num) lo.2,
      b.trans_eq (by norm_num)⟩
end Common.Threshold.Witness
