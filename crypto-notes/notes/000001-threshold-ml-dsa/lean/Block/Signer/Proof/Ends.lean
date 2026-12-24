import Block.Signer.Proof.Keeps
import Moulin.Proof.Gauss.Four.Base
import Moulin.Proof.Signer.Whole.TopClash
/-! # From a win against the simulator to the problems -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh Table Code width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
variable [S : Setting]
set_option linter.unusedSectionVars false
open Shared.Gauss.Core (map_decide muOf highOf eval_verify support_fixed)
open Common.Hop (chance_on under fixed_map fixed_bind fixed_pure Seen logger leaves_true spends_of calls_one raise_lower noDraw_map noDraw_serve raise_map leaves_map eval_map eval_logger)
open Shared.Gauss.Four (Ends ends_then ends_pure ends_map last_le ends_any true_le ends_bind last_le₂)
open Shared.Gauss.Share (leaves_logger)
open scoped ENNReal
attribute [local irreducible] ranked moved firstPassing

/-! ## A solver's advantage is a chance in the game against the simulator -/
theorem solver_chance {β : Type} (k : Mat → PMF (Vec 6 Fq)) (last) (check : Instance → β → Common.P Prop) (A : Adversary) :
    World.rom.Pr (do let a ← World.rom.matrix; let t ← sample (k a.2); check (a, t) (← (reduction S.D S.R S.C last).run A (a, t))) =
    (sim k fun o u => last o u.1.1 u.2 >>= fun b => left ((fun b : Prop => decide b) <$> check u.1.1 b)).chance A := by
  have keep (p : Prog Call Call.Reply Output) (u : Held) (F : Instance → Output × Held → Code Bool) :
      p.serve (simHost) u >>= F u.1.1 = p.serve (simHost) u >>= fun r => F r.2.1.1 r := by
    induction p generalizing u with
    | ret a => rfl
    | draw d c ih => exact congrArg (Prog.draw d) (funext fun b => ih b u)
    | ask x c ih =>
      change (simHost x u >>= _) >>= _ = (simHost x u >>= _) >>= _
      simp only [simHost, LawfulMonad.bind_assoc, bind_map_left]
      exact congrArg _ (funext fun y => ih y.1 (u.1, y.2))
  refine (rom_pr _).trans ?_
  rw [sim, chance_on]
  refine congrArg (fun q : PMF Bool => (q true).toReal) (Eq.trans (congrArg (lazy _ · _) ?_) (lazy_aside _))
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun t => ?_))
  change (fun b : Prop => decide b) <$> ((reduction S.D S.R S.C last).run A (a, t) >>= check (a, t)) = aside Oracle.law
    (.draw (given (unif LateSeed) (·.rho = a.1)) fun sd => (A ()).serve (simHost) (((a, t), sd), State.empty, fun _ => none) >>=
      fun r => last r.1 r.2.1.1 r.2.2 >>= fun b => left ((fun b : Prop => decide b) <$> check r.2.1.1 b))
  rw [_root_.map_bind]
  refine (aside_then _ _).trans ?_
  refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun sd => ?_))
  change ((A ()).serve (simHost) (((a, t), sd), State.empty, fun _ => none) >>= fun r => last r.1 r.2.1.1 r.2.2) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  exact keep (A ()) (((a, t), sd), State.empty, fun _ => none) fun i r =>
    last r.1 r.2.1.1 r.2.2 >>= fun b => left ((fun b : Prop => decide b) <$> check i b)

/-! ## Verify under the written values -/
variable {log : List (Bytes × Bytes)} {T : Table}
theorem inv_start (k) (g : Fixed) : Ends g (simStart k) fun y => Sound y.2.1.1 y.2.2 :=
  ends_then fun _ => ends_then fun _ => ends_then fun _ => ends_pure (sound_empty ..)
theorem inv_step (g : Fixed) (x) (u : Held) (h : Sound u.1.1 u.2) : Ends g (simHost x u) fun y => Sound y.2.1.1 y.2.2 :=
  ends_map (support_fixed g (sound _ _ x _ h)) fun _ h => h

/-! ## Forgery, a key, or a μ equal to H(pk) -/
def fixedTr (_ : Output) (u : Held) : Code Bool :=
  (fun y => decide (take 64 y ∈ u.2.1.log.map Prod.snd)) <$> call (Sum.inl (pkOf u.1.1).encode)
def forged (o : Output) (u : Held) : Code Bool := lastForgery o u.1.1 u.2 >>= fun b =>
  left ((fun b : Prop => decide b) <$> accepts call 55 (.of u.1.1.1 u.1.1.2) b.1 b.2)
def found (o : Output) (u : Held) : Code Bool := lastKey o u.1.1 u.2 >>= fun s =>
  left ((fun b : Prop => decide b) <$> pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image u.1.1.1.2 s = u.1.1.2))
def either (o : Output) (u : Held) : Code Bool := found o u >>= fun b => (b || ·) <$> fixedTr o u
theorem split (A : Adversary) : (sim real verdict).chance A ≤
    (sim real forged).chance A + ((sim real found).chance A + (sim real fixedTr).chance A) := by
  refine (last_le _ _ (inv_start real) (inv_step) (l'' := either) (fun g o u h => ?_) A).trans (add_le_add le_rfl
    (last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun g o u _ =>
      true_le (p := either o u) (p' := found o u) (p'' := fixedTr o u) (fun _ => trivial) trivial (fun _ => trivial)
        fun e => Bool.or_eq_true_iff.1 e) A))
  rw [verdict, fixed_wins (read_at g _)]
  refine pure_le fun ⟨k, hk, w⟩ => ?_
  obtain rfl := h.key k hk
  by_cases tr : take 64 (plainH g (pkOf u.1.1).encode) ∈ u.2.1.log.map Prod.snd
  · refine le_add_left (le_of_eq ?_)
    exact pure_true (Bool.or_eq_true_iff.2 (.inr (@decide_eq_true _ (_) tr)))
  rcases w with ⟨f, hf, ⟨ok, few⟩, new⟩ | ⟨x, hx, v⟩
  · refine le_add_right (le_of_eq ?_)
    simp only [forged, lastForgery, show o.forgery = some f from hf, Option.getD_some, pure_bind, fixed_left, accepts, fixed_map,
      fixed_bind, fixed_ok, fixed_pure, PMF.pure_bind, PMF.pure_map]
    exact pure_true (@decide_eq_true _ (_) ⟨ok_free g h.written tr ok new, few⟩)
  · refine le_add_left (le_of_eq ?_)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true v⟩ :
      (o.guesses.find? fun g => decide (ValidKey u.1.1.1.2 u.1.1.2 g)).isSome)
    have v' : ValidKey u.1.1.1.2 u.1.1.2 y := of_decide_eq_true (List.find?_some (p := fun g => decide (ValidKey u.1.1.1.2 u.1.1.2 g)) hy)
    simp only [either, found, lastKey, hy, Option.getD_some, pure_bind]
    exact pure_true (Bool.or_eq_true_iff.2 (.inl (@decide_eq_true _ (_) ⟨v'.1.1, v'.1.2, v'.2⟩)))
theorem forged_eq (A : Adversary) : (sim real forged).chance A = World.rom.nma65 true ((reduction S.D S.R S.C lastForgery).run A) :=
  ((rom_map Stock.key (fun a => image a.2) fun a t => (reduction S.D S.R S.C lastForgery).run A (a, t) >>= fun b => accepts call 55 (.of a t) b.1 b.2).trans
    (solver_chance real lastForgery (fun i b => accepts call 55 (.of i.1 i.2) b.1 b.2) A)).symm
theorem found_eq (A : Adversary) : (sim real found).chance A = KeyOnly.recovery World.rom Stock.key ((reduction S.D S.R S.C lastKey).run A) :=
  ((rom_map Stock.key (fun a => image a.2) fun a t => (reduction S.D S.R S.C lastKey).run A (a, t) >>= fun s =>
    pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image a.2 s = t)).trans
    (solver_chance real lastKey (fun i s => pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image i.1.2 s = i.2)) A)).symm

/-! ## A committed μ equals H(pk) -/
def Watched (g : Fixed) (u : Held) (L : Log) : Prop :=
  Sound u.1.1 u.2 ∧ (take 64 (plainH g (pkOf u.1.1).encode) ∈ u.2.1.log.map Prod.snd → Met L)
theorem host_met (g : Fixed) (x) (u : Held) (L : Log) (h : Watched g u L) :
    Ends g ((simHost x u).serve logs L) fun v => Watched g v.1.2 v.2 := by
  obtain ⟨⟨i, sd⟩, σ, T⟩ := u
  obtain ⟨ok, hm⟩ := h
  dsimp only at ok hm
  rw [simHost, map_eq_pure_bind, Moulin.Proof.Up.serve_bind]
  suffices k : Ends g ((simulate S.D S.R S.C i sd x (σ, T)).serve logs L) fun v =>
      take 64 (plainH g (pkOf i).encode) ∈ v.1.2.1.log.map Prod.snd → Met v.2 from
    ends_bind (P := fun v => Sound i v.1.2 ∧ (take 64 (plainH g (pkOf i).encode) ∈ v.1.2.1.log.map Prod.snd → Met v.2))
      (fun v hv => ⟨(support_fixed g (leaves_logger _ (sound i sd x _ ok) L) v hv).1, k v hv⟩) fun v hv => ends_pure (g := g) ⟨hv.1, hv.2⟩
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · intro v hv
    obtain ⟨a, b⟩ := support_fixed g (leaves_logger _ (quiet i sd x hx (σ, T)) L) v hv
    exact fun e => (hm (a.1 ▸ e)).mono b
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  rcases commit_cases i sd no j m r p σ T with e | ⟨-, pk, t, τ, hk, e⟩ <;> rw [e]
  · exact ends_pure (g := g) hm
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok.key _ hk)
  rw [Moulin.Proof.Up.serve_bind]
  have dig : Ends g ((digest T.read (pkOf i) m).serve logs L) fun v =>
      take 64 (plainH g (pkOf i).encode) ∈ v.1 :: σ.log.map Prod.snd → Met v.2 := by
    have e1 : T.read (pkOf i).encode = call (Sum.inl (pkOf i).encode) := by
      rw [Table.read, Written.free (T := T) ok.written (by rw [length_pk]; decide)]; rfl
    unfold digest
    rw [e1]
    show Ends g ((T.read (take 64 (plainH g (pkOf i).encode) ++ m) >>= fun o => pure (take 64 o)).serve logs
      (⟨.inl (pkOf i).encode, plainH g (pkOf i).encode⟩ :: L)) _
    by_cases tr : take 64 (plainH g (pkOf i).encode) ∈ σ.log.map Prod.snd
    · exact fun v hv _ => (hm tr).mono (List.Subset.trans (List.subset_cons_self ..)
        (support_fixed g (leaves_logger _ (leaves_true _) _) v hv).2)
    · rw [Table.read, Written.fresh (T := T) ok.written (length_take64 _) tr]
      refine ends_pure (g := g) fun e => ?_
      rcases List.mem_cons.1 e with e | e
      · dsimp only at e
        have r := rare_of (m := m) (length_take64 _) e
        exact ⟨⟨.inl (take 64 (plainH g (pkOf i).encode) ++ m), g _⟩, List.mem_cons_self, r⟩
      · exact (tr e).elim
  refine ends_bind dig fun v b w hw e => ?_
  have := support_fixed g (leaves_logger _ (after_leaves no j m r p σ T (pkOf i) t τ v.1) v.2) w hw
  exact (b (by rwa [this.1.1] at e)).mono this.2
theorem sim_profile (k l) : (sim k l).Profile Call.isOracle (fun _ => false) fun _ => 1 := by
  rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) ⟨⟨i, sd⟩, σ, T⟩ h <;> try cases h
  · refine ⟨Hop.lower (T.read y), ?_, fun k => ?_⟩
    · change Hop.lower (simHost _ _) = _
      simp only [simHost, simulate, Table.read]; cases T y <;> rfl
    · unfold Table.read; cases T y; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · by_cases c : r = i.1.1
    · exact ⟨pure i.1.2, by change Hop.lower (simHost _ _) = _; simp only [simHost, simulate, if_pos c]; rfl, fun _ => trivial⟩
    · exact ⟨.ask (.inr (.inr (.expandA r))) .ret, by change Hop.lower (simHost _ _) = _; simp only [simHost, simulate, if_neg c]; rfl,
        fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨.ask (.inr (.inr (.weights s d))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem fixed_le (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (sim real fixedTr).chance A ≤ max 0 (v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) := by
  have k := Hop.collides _ _ _ _ (sim real fixedTr) Call.isOracle (fun _ => true) A
  have own := (Hop.owns _ _ _ _ _ _ _ _ (sim real fixedTr) Call.isOracle (onSide fun _ => true) A M hM).1 (fun _ => True) 64
    ⟨fun _ => spends_of (Shared.Gauss.Share.calls_lower _ fun _ _ _ _ _ _ => trivial) (leaves_true _),
      fun x s _ _ => spends_of (Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_simulate _ _ _ x _)
        (by omega)))) (leaves_true _),
      fun o s _ => Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_one _) (by omega)))⟩
  refine k.1.ge.trans (le_trans ?_ ((k.2 v 1 _ (sim_profile _ _) hv).2 Rare _ (by positivity) (fun y _ => ?_) own))
  swap
  · rcases y with y | y
    exacts [Moulin.Proof.Up.take_mass _, (MeasureTheory.measure_empty (μ := (_ : PMF _).toOuterMeasure)).trans_le zero_le]
  simp only [Game.logged, sim, Game.on, raise_lower]
  refine last_le₂ _ (fun g (s : Held × Log) => Watched g s.1 s.2) (fun g => ?_) (fun g x s i => ?_)
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (p := fixedTr o s.1) (fun _ => trivial) (fun _ _ _ => trivial) _))
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (p := fixedTr o s.1) (fun _ => trivial) (fun _ _ _ => trivial) _))
    (fun g o s i e => ?_) A
  · refine ends_map (P := fun r => r.1.2.2 = (State.empty, fun _ => none)) (fun r hr => (support_fixed g (leaves_logger
      (P := fun y : Unit × Held => y.2.2 = (State.empty, fun _ => none)) _ (p := simStart real) (fun _ _ _ => rfl) []) r hr).1) fun r e => ?_
    exact ⟨e ▸ sound_empty .., fun m => by rw [e] at m; cases m⟩
  · split_ifs with hx
    · obtain ⟨f, e, -⟩ := sim_profile real fixedTr x s.1 hx
      have e' : simHost x s.1 = (·, s.1) <$> Hop.raise f := by
        rw [← raise_lower (simHost x s.1), ← raise_map]; exact congrArg _ e
      rw [e']
      exact ends_map (P := fun r => r.2 = s.1) (support_fixed g (leaves_map _ fun _ => rfl)) fun r e => by dsimp only; rw [e]; exact i
    · exact ends_map (host_met g x s.1 s.2 i) fun _ i => i
  · erw [eval_map] at e ⊢
    have e' := @of_decide_eq_true _ (_) e
    refine @decide_eq_true _ (_) ?_
    rw [eval_logger] at e' ⊢
    exact (i.2 (@of_decide_eq_true _ (_) e')).mono (List.subset_append_right ..)
theorem to_forgery (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (sim real verdict).chance A ≤ toForgery .signing S.D S.R S.C A + max 0 (v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) := by
  have a := split A; have b := fixed_le A v M hv hM
  rw [forged_eq, found_eq] at a
  have e : toForgery .signing S.D S.R S.C A = World.rom.nma65 true ((reduction S.D S.R S.C lastForgery).run A) +
    KeyOnly.recovery World.rom Stock.key ((reduction S.D S.R S.C lastKey).run A) := rfl
  linarith
end BlockSigner
