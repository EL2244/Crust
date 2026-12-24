import Refine.Serac.Proof.Joined.Plans
import Refine.Serac.Proof.Joined.Attempts
import Refine.Serac.Proof.Joined.Topped
import Refine.Serac.Proof.Attempts
import Refine.Serac.Proof.Kits
import Refine.Serac.Proof.Nonces
import Refine.Serac.Proof.Once
import Refine.Serac.Proof.Party
import Refine.Serac.Proof.Sources
/-! # A holder runs on -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.party (Party Running)
open seed_engine (keys.Keys)
open Refine.SeedEngine.Batch (Aligns)
open Signing (bind_ok need_ok)
variable [X : serac.Ext] {aes : Cipher} {I : key.Share → keys.Keys → order.Order → Running → Prop} {P P' : Party}

/-- The three kinds together. -/
structure Whole (aes : Cipher) (I : key.Share → keys.Keys → order.Order → Running → Prop) : Prop where
  starts : ∀ P b s q o places (at' : Slice Usize) fresh, FitParty P → admitted P b = .ok (s, q, o, places) →
    nats at'.val = places → ∃ x, begin P s q o at' fresh = .ok x ∧ ∀ a, x = .Ok a → I P.share P.keys o a.1
  flows : ∀ sh k o B b, I sh k o B → Flows aes sh k o b B
  steps : ∀ P o B b out B', I P.share P.keys o B → ¬ Dry aes P.keys (runOf B) b (Turned P.share B) → stepOf P b B = .ok (.Ok out, B') →
    I P.share P.keys o B'
theorem whole_of {a n k} (ha : Sound aes 0 a) (hn : Sound aes 1 n) (hk : Sound aes 2 k) :
    Whole aes fun sh y o B => a sh y o B ∨ n sh y o B ∨ k sh y o B where
  starts P b s q o places at' fresh h e ea := by
    have : kindOf o.task = 0 ∨ kindOf o.task = 1 ∨ kindOf o.task = 2 := by cases o.task <;> simp [kindOf]
    rcases this with c | c | c
    · exact (ha.starts P b s q o places at' fresh h e c ea).imp fun _ x => ⟨x.1, fun y u => .inl (x.2 y u)⟩
    · exact (hn.starts P b s q o places at' fresh h e c ea).imp fun _ x => ⟨x.1, fun y u => .inr (.inl (x.2 y u))⟩
    · exact (hk.starts P b s q o places at' fresh h e c ea).imp fun _ x => ⟨x.1, fun y u => .inr (.inr (x.2 y u))⟩
  flows sh y o B b h := h.elim (ha.flows _ _ _ _ b) (·.elim (hn.flows _ _ _ _ b) (hk.flows _ _ _ _ b))
  steps P o B b out B' h d e := h.imp (ha.steps P o B b out B' · d e) (·.imp (hn.steps P o B b out B' · d e) (hk.steps P o B b out B' · d e))

/-- The party fits, and its batch has I. -/
def Going (I : key.Share → keys.Keys → order.Order → Running → Prop) (P : Party) : Prop :=
  FitParty P ∧ (∀ w ∈ P.work, I P.share P.keys w.2 w.1) ∧ Topped P.share.group.profile (memory flying P.pool)
abbrev Neat (P : Party) : Prop := Tidy P.share.me.val (memory id P.pool) (P.work.map (·.2))
/-- What a call leaves. -/
def Left (I : key.Share → keys.Keys → order.Order → Running → Prop) (P : Party) (new : Prop) (P' : Party) : Prop :=
  Going I P' ∧ (new → Neat P → Neat P')
omit X in
theorem Left.same (h : Going I P) {new} : Left I P new P := ⟨h, fun _ t => t⟩
omit X in
theorem left_idle {new m} (g : Going I P) (h : With { P with work := none } P' m) (o : Older (memory id P.pool) m)
    (t : new → Neat P → Tidy P.share.me.val m none) : Left I P new P' := by
  obtain ⟨e, hm, f⟩ := h
  refine ⟨⟨f, fun w hw => (by rw [e] at hw; cases hw), ?_⟩, fun a b => ?_⟩
  · have := topped_older (hm ▸ o) g.2.2
    rw [e]; exact this
  have := t a b
  rw [← hm] at this
  rw [e]; exact this
omit X in
theorem left_failed {new} (g : Going I P) (h : Failed P P') : Left I P new P' := left_idle g h (Sub.older (fail_sub _)) fun _ t => t.fail
omit X in
theorem map_of {α β : Type} (f : α → β) (x : α) : f <$> (ok x : Result α) = ok (f x) := by simp [map_eq_pure_bind, pure]
omit X in
theorem second {α : Type} {m : Result (α × Party)} {Q : Party → Prop} (h : m ⦃ r => Q r.2 ⦄) : ∃ P', (·.2) <$> m = .ok P' ∧ Q P' := by
  obtain ⟨r, e, q⟩ := spec_imp_exists h
  exact ⟨r.2, by rw [e, map_of], q⟩

theorem salted_returns (P : Party) (fresh) : ∃ y, salted P fresh = .ok y := by
  obtain ⟨s, es, -⟩ := spec_imp_exists (Refine.SeedEngine.Proof.drawSalt_spec P.keys P.share.group.kid fresh)
  obtain ⟨y, ey, -⟩ := spec_imp_exists (NunatakCores.Proof.sealed_salt P.keys P.share.group.kid P.share.keys fresh)
  unfold salted; split
  exacts [⟨y, ey⟩, ⟨_, by rw [es, map_of]⟩]
theorem places_slice (W : Words64) (h : FitParty P) {b s q o places} (e : admitted P b = .ok (s, q, o, places)) :
    ∃ at' : Slice Usize, nats at'.val = places := by
  have ep := Once.admitted_ok e
  have ho : Ordered P.share.group.profile o := by
    unfold admitted at e
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, c, e⟩ := bind_ok e
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    exact (orderOf_ok c).1
  obtain ⟨r, -, m⟩ := spec_imp_exists (places_spec W h ho)
  rw [ep] at m
  cases r with
  | Ok v => exact ⟨v.deref, by simpa [Matches] using m⟩
  | Err _ => cases m
theorem draws_secrets (W : Words64) (A : Aes inferInstance aes) (L : Aligns inferInstance) (h : FitParty P) : DrawsSecrets P (secretsOf aes P) :=
  fun _ S vw slot hS _ hs => sources_holds W aes A L P.share P.keys S vw slot h.share.group.row h.keys.1 h.keys.2.1 hS.1 hs

omit X in
theorem new_of {m : Memory pool.Flight} {g : Array U8 64#usize} (h : ¬ m.Knows (bytes g.val)) : m.New (bytes g.val) :=
  ⟨by simp, fun x hx e => h (.inl ⟨x, hx, e⟩), fun x hx e => h (.inr (.inl ⟨x, hx, e⟩))⟩

variable (W : Words64) (S : Whole aes I) (h : Going I P)
include W S h
theorem step_returns {B o} (w : P.work = some (B, o)) (b) (d : ¬ Dry aes P.keys (runOf B) b (Turned P.share B)) : ∃ x, stepOf P b B = .ok x := by
  have F := (S.flows _ _ _ _ b (h.2.1 _ w)).2
  cases B with
  | Attempts B =>
    obtain ⟨⟨y, pr, r, -⟩, -⟩ := F
    obtain ⟨a, ea⟩ := (r d).1
    obtain ⟨x, e, -⟩ := spec_imp_exists ((attemptsSteps_holds W _ B y b h.1.share pr).2.1 _ a ea)
    exact ⟨_, by rw [stepOf, e, map_of]⟩
  | Nonces B =>
    obtain ⟨a, ea⟩ := (F.2.1 d).1
    obtain ⟨x, e, -⟩ := spec_imp_exists ((noncesSteps_holds W _ B b h.1.share F.1).2.1 _ a ea)
    exact ⟨_, by rw [stepOf, e, map_of]⟩
  | Kits B =>
    obtain ⟨a, ea⟩ := (F.2.1 d).1
    obtain ⟨x, e, -⟩ := spec_imp_exists ((kitsSteps_holds W P.share B b h.1.share.group.row F.1).2.1 _ a ea)
    exact ⟨_, by rw [stepOf, e, map_of]⟩
theorem waits_returns : ∃ r, Party.waits_for_verdict P = .ok r := by
  have R := rounds_holds W P (Slice.new U8) h.1
  rcases w : P.work with _ | ⟨B, o⟩
  · exact (spec_imp_exists (R.2.2.1 w).2.2).imp fun _ x => x.1
  rw [(R.2.2.2 B o w).1]
  have F := (S.flows _ _ _ _ (Slice.new U8) (h.2.1 _ w)).2
  cases B with
  | Attempts B =>
    obtain ⟨⟨y, pr, -⟩, -⟩ := F
    exact (spec_imp_exists (attemptsSteps_holds W _ B y (Slice.new U8) h.1.share pr).1).imp fun _ x => x.1
  | Nonces B => exact (spec_imp_exists (noncesSteps_holds W _ B (Slice.new U8) h.1.share F.1).1).imp fun _ x => x.1
  | Kits B => exact (spec_imp_exists (kitsSteps_holds W P.share B (Slice.new U8) h.1.share.group.row F.1).1).imp fun _ x => x.1

theorem join_left (fresh b) (c : P.used.1.val + 128 < 2 ^ 64) : Party.join P fresh b ⦃ r => Left I P True r.2 ⦄ := by
  have J := (joins_holds W P h.1).2 fresh b c
  rcases e : admitted P (bytes b.val) with why | ⟨s, q, o, places⟩ <;> rw [e] at J
  · exact spec_mono J fun ⟨_, P'⟩ hx => (show P' = P from hx.2) ▸ .same h
  obtain ⟨at', ea⟩ := places_slice W h.1 e
  obtain ⟨x, ex, i⟩ := S.starts P _ s q o places at' fresh h.1 e ea
  refine spec_mono (J at' x ea ex) fun ⟨r, P'⟩ k => ?_
  rcases x with ⟨B, out⟩ | why
  · obtain ⟨-, -, -, k1, k2, k3⟩ := k
    have idle : P.work = none := by
      unfold admitted at e
      obtain ⟨_, -, e⟩ := bind_ok e
      obtain ⟨_, c, e⟩ := bind_ok e
      simpa using need_ok c
    refine ⟨⟨k3, fun w hw => ?_, ?_⟩, fun _ t => ?_⟩
    · rw [k1] at hw ⊢; cases hw; exact i _ rfl
    · have := topped_older (k2 ▸ Sub.older (lock_sub _ places)) h.2.2
      dsimp only at k1 ⊢
      rw [k1]; exact this
    · have := (staysTidy_holds P).2.1 _ s q o places (by simpa [Neat, idle] using t) e
      rw [← k2] at this
      dsimp only at k1 ⊢
      rw [k1]; exact this
  · obtain ⟨-, k1, k2⟩ := k
    dsimp only at k1 k2 ⊢
    subst k1
    exact ⟨⟨k2, h.2⟩, fun _ t => t⟩
theorem step_left (b) (c : (Call.step b).Wet aes P) : Party.step P b ⦃ r => Left I P True r.2 ⦄ := by
  have R := rounds_holds W P b h.1
  rcases w : P.work with _ | ⟨B, o⟩
  · exact spec_mono (R.2.2.1 w).1 fun ⟨_, P'⟩ hx => (show P' = P from hx.2) ▸ .same h
  obtain ⟨⟨x, B'⟩, ex⟩ := step_returns W S h w b (c _ w)
  refine spec_mono ((R.2.2.2 B o w).2.1 x B' ex) fun ⟨r, P'⟩ ⟨_, k⟩ => ?_
  cases x with
  | Err _ => exact left_failed h k
  | Ok out =>
    obtain ⟨k1, k2⟩ := k
    dsimp only at k1 k2 ⊢
    subst k1
    exact ⟨⟨k2, fun y hy => (by cases hy; exact S.steps P o B b out B' (h.2.1 _ w) (c _ w) ex), h.2.2⟩, fun _ t => by simpa [Neat, w] using t⟩
theorem verdict_left (b) (c : (Call.verdict b).Wet aes P) : Party.verdict P b ⦃ r => Left I P True r.2 ⦄ := by
  have R := rounds_holds W P b h.1
  rcases w : P.work with _ | ⟨B, o⟩
  · exact spec_mono (R.2.2.1 w).2.1 fun ⟨_, P'⟩ hx => (show P' = P from hx.2) ▸ .same h
  have V := (R.2.2.2 B o w).2.2
  have F := (S.flows _ _ _ _ b (h.2.1 _ w)).2
  have c := c _ w
  obtain ⟨runs, ho, -⟩ := h.1.work _ w
  have neat (t : Neat P) : Tidy P.share.me.val (memory id P.pool) (some o) := by simpa [Neat, w] using t
  cases B with
  | Attempts B =>
    obtain ⟨⟨y, pr, -, a, ea⟩, fit⟩ := F
    obtain ⟨x, e, -⟩ := spec_imp_exists ((attemptsSteps_holds W _ B y b h.1.share pr).2.2 a ea)
    cases x with
    | Err _ => exact spec_mono (V _ e) fun ⟨_, _⟩ k => left_failed h k.2
    | Ok made =>
      obtain ⟨f, -⟩ := fit made e
      have V := V _ e
      dsimp only at V
      split at V
      · exact spec_mono V fun ⟨_, _⟩ k => left_failed h k.2
      rename_i new
      exact spec_mono (V f) fun ⟨_, _⟩ k => left_idle h k.2 (pass_older _ _ _ _) fun _ t =>
        (((tidies_holds _ _ _ _).2 (neat t)).2.2.2 _ o rfl made ho f (new_of new)).1
  | Nonces B =>
    obtain ⟨a, ea⟩ := F.2.2.1
    obtain ⟨x, e, -⟩ := spec_imp_exists ((noncesSteps_holds W _ B b h.1.share F.1).2.2 a ea)
    rcases x with ⟨g, l⟩ | _
    swap
    · exact spec_mono (V _ e) fun ⟨_, _⟩ k => left_failed h k.2
    obtain ⟨f, -⟩ := F.2.2.2 _ e
    obtain ⟨n, pool, eo⟩ : ∃ n pool, o.task = .Nonces n pool := by
      revert runs; cases o.task <;> intro runs
      exacts [runs.elim, ⟨_, _, rfl⟩, runs.elim]
    have V := V _ e
    dsimp only at c V
    split at V
    · exact spec_mono V fun ⟨_, _⟩ k => left_failed h k.2
    rename_i new
    rw [eo] at c
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (c _ e)
    exact spec_mono (V f n pool y eo ey) fun ⟨_, _⟩ k => left_idle h k.2 (holdNonces_older ey) fun _ t =>
      (((staysTidy_holds P).2.2.1 o _ (neat t) (new_of new)).1 n pool _ y eo ey).1
  | Kits B =>
    obtain ⟨a, ea⟩ := F.2.2.1
    obtain ⟨x, e, -⟩ := spec_imp_exists ((kitsSteps_holds W P.share B b h.1.share.group.row F.1).2.2 a ea)
    rcases x with ⟨g, l, β⟩ | _
    swap
    · exact spec_mono (V _ e) fun ⟨_, _⟩ k => left_failed h k.2
    obtain ⟨f, -⟩ := F.2.2.2 _ e
    obtain ⟨n, eo⟩ : ∃ n, o.task = .Kits n := by
      revert runs; cases o.task <;> intro runs
      exacts [runs.elim, runs.elim, ⟨_, rfl⟩]
    have V := V _ e
    dsimp only at c V
    split at V
    · exact spec_mono V fun ⟨_, _⟩ k => left_failed h k.2
    rename_i new
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (c _ e)
    exact spec_mono (V f y ey) fun ⟨_, _⟩ k => left_idle h k.2 (holdKits_older ey) fun _ t =>
      ((staysTidy_holds P).2.2.1 o _ (neat t) (new_of new)).2 n _ _ y eo ey

theorem call_left (A : Aes inferInstance aes) (L : Aligns inferInstance) (c : Call) (wet : c.Wet aes P) :
    ∃ P', c.run P = .ok P' ∧ Left I P True P' := by
  have R := rounds_holds W P (Slice.new U8) h.1
  have G := (signsAll_holds W).1 P h.1
  cases c with
  | salt fresh b =>
    obtain ⟨⟨s, k⟩, es⟩ := salted_returns P fresh
    refine second (spec_mono ((joins_holds W P h.1).1 fresh b s k es) fun ⟨r, P'⟩ x => ?_)
    change if _ then _ else if _ then _ else _ at x
    split at x
    · exact x.2 ▸ .same h
    rename_i idle
    split at x
    · exact x.2 ▸ .same h
    obtain ⟨o, l, e, hm, f⟩ : ∃ o l, With { P with keys := k, salt := o, last := l } P' _ := by cases s <;> exact ⟨_, _, x.2⟩
    have idle : P.work = none := by simpa using idle
    refine ⟨⟨f, fun w hw => (by rw [e, idle] at hw; cases hw), ?_⟩, fun _ t => ?_⟩
    · have : Sub (memory id P.pool) (memory id P'.pool) := by
        rw [hm]
        exact List.foldlRecOn (motive := Sub _) _ _ (.refl _) fun _ u x _ => u.trans (dropNamed_sub _ x)
      have := topped_older (Sub.older this) h.2.2
      dsimp only at e ⊢
      rw [e]; exact this
    have : Tidy P.share.me.val (memory id P'.pool) none := by
      rw [hm]
      exact List.foldlRecOn (motive := (Tidy P.share.me.val · none)) _ _ (by simpa [Neat, idle] using t) fun _ u x _ => u.dropNamed x
    dsimp only at e ⊢
    rw [e]; simpa [Neat, idle] using this
  | join fresh b => exact second (join_left W S h fresh b wet)
  | step b => exact second (step_left W S h b wet)
  | verdict b => exact second (verdict_left W S h b wet)
  | sign Ap b =>
    obtain ⟨⟨x, σ⟩, e⟩ := Option.isSome_iff_exists.1 wet.2
    refine second (spec_mono (G.2 Ap _ b x σ (draws_secrets W A L h.1) wet.1 e) fun ⟨r, P'⟩ ⟨_, hm, _, f, k⟩ => ?_)
    dsimp only at hm k ⊢
    have e1 : P'.share = P.share := by rw [k]
    have e2 : P'.keys = P.keys := by rw [k]
    have e3 : P'.work = if σ.failed then none else P.work := by rw [k]
    refine ⟨⟨f, fun w hw => ?_, by rw [e1, hm]; exact signs_topped h.2.2 e⟩, fun _ t => ?_⟩
    · rw [e1, e2]
      rw [e3] at hw
      split at hw
      exacts [(nomatch hw), h.2.1 w hw]
    · have := ((staysTidy_holds P).2.2.2 Ap _ _ _).2 x σ t e
      rw [← hm, ← e1, (staysTidy_holds P').1] at this
      unfold Neat
      rw [e3]
      revert this
      cases σ.failed <;> exact id
  | abandon => exact spec_imp_exists (spec_mono R.1 fun _ x => left_failed h x)
  | discard => exact spec_imp_exists (spec_mono R.2.1 fun _ x => left_idle h x (Sub.older (empty_sub _)) fun _ _ => .empty)
  | withdraw =>
    refine spec_imp_exists (spec_mono G.1 fun P' ⟨e, hm, f⟩ => ⟨⟨f, by rw [e]; exact h.2.1, ?_⟩, fun _ t => ?_⟩)
    · have := topped_older (hm ▸ Sub.older (closeFlights_sub _)) h.2.2
      rw [e]; exact this
    have := t.closeFlights
    rw [← hm] at this
    rw [e]; exact this
  | admit sets =>
    refine spec_imp_exists (spec_mono ((starts_holds W).2.2.1 P sets) fun P' x => ?_)
    have f := h.1
    rw [x.1]
    exact ⟨⟨⟨f.share, f.keys, f.layer, f.limits, f.named, f.noise, f.salt, f.pool, f.work, f.count⟩, h.2⟩, fun _ t => t⟩
omit S h

theorem holder_going (S : Whole aes I) (A : Aes inferInstance aes) (L : Aligns inferInstance) (h : Holder aes P) :
    Going I P ∧ Neat P := by
  induction h with
  | new share keys P hs hk e =>
    have := (starts_holds W).2.1 share keys hs hk
    rw [e, spec_ok] at this
    obtain ⟨f, -, -, -, w, m, -⟩ := this
    exact ⟨⟨f, by simp [w], by rw [memory_eq_map, m]; nofun⟩, by rw [Neat, w, m]; exact .empty⟩
  | call P c P' _ wet e ih =>
    obtain ⟨Q, e', l⟩ := call_left W S ih.1 A L c wet
    obtain rfl : Q = P' := by simpa [e] using e'.symm.trans e
    exact ⟨l.1, l.2 trivial ih.2⟩
omit W

theorem runsOn_of (a : Kind 0) (n : Kind 1) (k : Kind 2) : RunsOn := fun W aes A L => by
  obtain ⟨_, a⟩ := a W aes A L
  obtain ⟨_, n⟩ := n W aes A L
  obtain ⟨_, k⟩ := k W aes A L
  have S := whole_of a n k
  refine ⟨fun P h => ?_, fun P h => (holder_going W S A L h).2⟩
  have g := (holder_going W S A L h).1
  refine ⟨g.1, g.2.2, draws_secrets W A L g.1, fun c wet => (call_left W S g A L c wet).imp fun _ x => x.1, fun b s q o places fresh e => ?_,
    waits_returns W S g, fun w hw b => S.flows _ _ _ _ b (g.2.1 w hw)⟩
  obtain ⟨at', ea⟩ := places_slice W g.1 e
  exact ⟨Att.body_short e, at', ea, fun _ _ t => brought g.1 (ea ▸ e) t, (S.starts P b s q o places at' fresh g.1 e ea).imp fun _ x => x.1⟩

end Refine.Serac.Proof.Joined
