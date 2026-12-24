import Block.Signer.Proof.Late.Keeps
/-! # From a win at an unwritten point to the problems -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late.Second
open Moulin Moulin.IdealSigner
open Common Classical Function
open Shared.Gauss
open Shared.Gauss.Core (muOf highOf support_fixed leaves_any')
open Common.Hop (chance_on lazy_le fixed_map fixed_bind fixed_pure fixed_run bind_true avg_le_avg leaves_true spends_of calls_one raise_lower
  noDraw_map noDraw_serve raise_map leaves_map leaves_bind eval_map eval_logger)
open Shared.Gauss.Four (ends_then ends_pure ends_map last_le ends_any true_le ends_bind last_le₂ ends_serve)
open Shared.Gauss.Share (leaves_logger)
open scoped ENNReal
attribute [local irreducible] ranked moved firstPassing pick
set_option exponentiation.threshold 6000
variable [S : Setting]

/-! ## Forgery, a key, or a μ equal to H(pk) -/
theorem ok_free (g : Fixed) {log T} (h : Written log T) {pk m σ} (tr : take 64 (plainH g pk.encode) ∉ log.map Prod.snd)
    (ok : okAt (seenH g T) pk m σ) (free : T (muAt (seenH g T) pk m ++ w1Encode (highOf (seenH g T) pk σ)) = none) :
    okAt (plainH g) pk m σ := by
  have e1 := seen_free g (h.free (y := pk.encode) (by rw [length_pk]; decide))
  have em : muOf (seenH g T) pk m = muOf (plainH g) pk m := by
    simp only [muOf, e1, seen_free g (h.fresh (length_take64 _) tr)]
  rw [ok_iff] at ok ⊢
  have eh : highOf (seenH g T) pk σ = highOf (plainH g) pk σ := by
    unfold highOf; rw [seen_free g (h.free (y := σ.ct) (by rw [ok.2, length_take48]; decide))]
  rw [mu_eq] at free
  rwa [seen_free g free, em, eh] at ok
theorem split (A : Adversary) : (spare real unwritten).chance A ≤
    (spare real (lift forged)).chance A + ((spare real (lift found)).chance A + (spare real (lift fixedTr)).chance A) := by
  refine (last_le _ _ (inv_start real) (inv_step) (l'' := lift either) (fun g o u h => ?_) A).trans (add_le_add le_rfl
    (last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun g o u _ =>
      true_le (p := lift either o u) (p' := lift found o u) (p'' := lift fixedTr o u) (fun _ => trivial) trivial (fun _ => trivial)
        fun e => Bool.or_eq_true_iff.1 e) A))
  rw [fixed_unwritten]
  refine pure_le fun ⟨k, hk, w⟩ => ?_
  obtain rfl := h.key k hk
  by_cases tr : take 64 (plainH g (pkOf u.1.1).encode) ∈ u.2.1.1.log.map Prod.snd
  · refine le_add_left (le_of_eq ?_)
    exact pure_true (Bool.or_eq_true_iff.2 (.inr (@decide_eq_true _ (_) tr)))
  rcases w with ⟨f, hf, ⟨ok, few⟩, new⟩ | ⟨x, hx, v⟩
  · refine le_add_right (le_of_eq ?_)
    simp only [lift, forged, lastForgery, show o.forgery = some f from hf, Option.getD_some, pure_bind, fixed_left, accepts, fixed_map,
      fixed_bind, fixed_ok, fixed_pure, PMF.pure_bind, PMF.pure_map]
    exact pure_true (@decide_eq_true _ (_) ⟨ok_free g h.written tr ok new, few⟩)
  · refine le_add_left (le_of_eq ?_)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true v⟩ :
      (o.guesses.find? fun g => decide (ValidKey u.1.1.1.2 u.1.1.2 g)).isSome)
    have v' : ValidKey u.1.1.1.2 u.1.1.2 y := of_decide_eq_true (List.find?_some (p := fun g => decide (ValidKey u.1.1.1.2 u.1.1.2 g)) hy)
    simp only [lift, either, found, lastKey, hy, Option.getD_some, pure_bind]
    exact pure_true (Bool.or_eq_true_iff.2 (.inl (@decide_eq_true _ (_) ⟨v'.1.1, v'.1.2, v'.2⟩)))
theorem forged_eq (A : Adversary) : (spare real (lift forged)).chance A = World.rom.nma65 true ((lateReduction S.D S.R S.C lastForgery).run A) :=
  ((rom_map Stock.key (fun a => image a.2) fun a t => (lateReduction S.D S.R S.C lastForgery).run A (a, t) >>= fun b => accepts call 55 (.of a t) b.1 b.2).trans
    (solver_chance real lastForgery (fun i b => accepts call 55 (.of i.1 i.2) b.1 b.2) A)).symm
theorem found_eq (A : Adversary) : (spare real (lift found)).chance A = KeyOnly.recovery World.rom Stock.key ((lateReduction S.D S.R S.C lastKey).run A) :=
  ((rom_map Stock.key (fun a => image a.2) fun a t => (lateReduction S.D S.R S.C lastKey).run A (a, t) >>= fun s =>
    pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image a.2 s = t)).trans
    (solver_chance real lastKey (fun i s => pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image i.1.2 s = i.2)) A)).symm
/-- The digest of a message under the logger: a μ equal to H(pk) is logged as a rare value. -/
theorem digest_met (g : Fixed) {i σ T} (ok : Sound i (σ, T)) (m) (L : Log)
    (hm : take 64 (plainH g (pkOf i).encode) ∈ σ.log.map Prod.snd → Met L) : Four.Ends g ((digest T.read (pkOf i) m).serve logs L) fun v =>
      take 64 (plainH g (pkOf i).encode) ∈ v.1 :: σ.log.map Prod.snd → Met v.2 := by
  have e1 : T.read (pkOf i).encode = call (Sum.inl (pkOf i).encode) := by
    rw [Table.read, Written.free (T := T) ok.written (by rw [length_pk]; decide)]; rfl
  unfold digest
  rw [e1]
  show Four.Ends g ((T.read (take 64 (plainH g (pkOf i).encode) ++ m) >>= fun o => pure (take 64 o)).serve logs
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
theorem ends_of_map {α β : Type} {g : Fixed} {p : Code α} {f : α → β} {P : β → Prop} (h : Four.Ends g (f <$> p) P) :
    Four.Ends g p fun a => P (f a) := fun a ha => h _ (by rw [fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩)
theorem host_met (g : Fixed) (x) (u : Kept) (L : Log) (h : Watched g (u.1, u.2.1) L) :
    Four.Ends g ((spareHost x u).serve logs L) fun v => Watched g (v.1.2.1, v.1.2.2.1) v.2 := by
  obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := u
  suffices k : Four.Ends g ((spareHost x ((i, sd), (σ, T), D)).serve logs L) fun v =>
      take 64 (plainH g (pkOf i).encode) ∈ v.1.2.2.1.1.log.map Prod.snd → Met v.2 from fun v hv => by
    obtain ⟨⟨a, b⟩, -⟩ := support_fixed g (leaves_logger (P := fun y : _ × Kept => y.2.1 = (i, sd) ∧ Sound i y.2.2.1) _
      (p := spareHost x ((i, sd), (σ, T), D)) (leaves_bind (sound i sd x ((σ, T), D) h.1) fun _ e => ⟨rfl, e⟩) L) v hv
    rw [a]; exact ⟨b, k v hv⟩
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · intro v hv
    obtain ⟨a, b⟩ := support_fixed g (leaves_logger _ (log_stays hx ((i, sd), (σ, T), D)) L) v hv
    exact fun e => (h.2 (a ▸ e)).mono b
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  have old := BlockSigner.host_met g (.commit no j m r p) ((i, sd), σ, T) L h
  rw [simHost, serve_map] at old
  rw [spareHost, new_commit, serve_map]
  refine ends_map (P := fun v => take 64 (plainH g (pkOf i).encode) ∈ v.1.2.1.1.log.map Prod.snd → Met v.2) ?_ fun _ e => e
  rcases e : opening σ no j with _ | ⟨pk, t, τ⟩
  · exact ends_pure (g := g) h.2
  obtain ⟨rfl, -⟩ := Prod.mk.inj (h.1.key _ (opening_some e).1)
  simp only [Option.elim, serve_seq, serve_sample, bind_map_left, serve_map]
  refine ends_then fun v => ends_then fun b => ends_map
    (P := fun v => take 64 (plainH g (pkOf i).encode) ∈ v.1.2.1.log.map Prod.snd → Met v.2) ?_ fun _ e => e
  cases b
  · rw [if_neg Bool.false_ne_true, serve_seq]
    refine ends_bind (digest_met g h.1 m L h.2) fun v b w hw e => ?_
    have := support_fixed g (leaves_logger (P := fun y : _ × State × Table => y.2.1.log = (m, v.1) :: σ.log) _
      (leaves_any' _ fun _ => leaves_map _ fun _ => rfl) v.2) w hw
    exact (b (by rwa [this.1] at e)).mono this.2
  · rw [if_pos rfl]; exact fun v hv => (ends_of_map old v hv).2
theorem fixed_le (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (spare real (lift fixedTr)).chance A ≤ max 0 (v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) := by
  have k := Hop.collides _ _ _ _ (spare real (lift fixedTr)) Call.isOracle (fun _ => true) A
  have own := (Hop.owns _ _ _ _ _ _ _ _ (spare real (lift fixedTr)) Call.isOracle (onSide fun _ => true) A M hM).1 (fun _ => True) 64
    ⟨fun _ => spends_of (Shared.Gauss.Share.calls_lower _ fun _ _ _ _ _ _ => trivial) (leaves_true _),
      fun x s _ _ => spends_of (Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_simulate _ _ _ x _)
        (by omega)))) (leaves_true _),
      fun o s _ => Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_one _) (by omega)))⟩
  refine k.1.ge.trans (le_trans ?_ ((k.2 v 1 _ (spare_profile _ _) hv).2 Rare _ (by positivity) (fun y _ => ?_) own))
  swap
  · rcases y with y | y
    exacts [Proof.Up.take_mass _, (MeasureTheory.measure_empty (μ := (_ : PMF _).toOuterMeasure)).trans_le zero_le]
  simp only [Game.logged, spare, Game.on, raise_lower]
  refine last_le₂ _ (fun g (s : Kept × Log) => Watched g (s.1.1, s.1.2.1) s.2) (fun g => ?_) (fun g x s i => ?_)
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (p := lift fixedTr o s.1) (fun _ => trivial) (fun _ _ _ => trivial) _))
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (p := lift fixedTr o s.1) (fun _ => trivial) (fun _ _ _ => trivial) _))
    (fun g o s i e => ?_) A
  · refine ends_map (P := fun r => r.1.2.2.1 = (State.empty, fun _ => none)) (fun r hr => (support_fixed g (leaves_logger
      (P := fun y : Unit × Kept => y.2.2.1 = (State.empty, fun _ => none)) _ (p := spareStart real) (fun _ _ _ => rfl) []) r hr).1) fun r e => ?_
    exact ⟨e ▸ sound_empty .., fun m => by rw [e] at m; cases m⟩
  · split_ifs with hx
    · obtain ⟨f, e, -⟩ := spare_profile real (lift fixedTr) x s.1 hx
      have e' : spareHost x s.1 = (·, s.1) <$> Hop.raise f := by
        rw [← raise_lower (spareHost x s.1), ← raise_map]; exact congrArg _ e
      rw [e']
      exact ends_map (P := fun r => r.2 = s.1) (support_fixed g (leaves_map _ fun _ => rfl)) fun r e => by dsimp only; rw [e]; exact i
    · exact ends_map (host_met g x s.1 s.2 i) fun _ i => i
  · erw [eval_map] at e ⊢
    have e' := @of_decide_eq_true _ (_) e
    refine @decide_eq_true _ (_) ?_
    rw [eval_logger] at e' ⊢
    exact (i.2 (@of_decide_eq_true _ (_) e')).mono (List.subset_append_right ..)

/-! ## MLWE and SelfTargetMSIS -/
theorem verdict_eq (k) (A : Adversary) : World.rom.Pr (do
    let a ← World.rom.matrix; let t ← sample (k a.2); (lateReduction S.D S.R S.C lastUnwritten).run A (a, t)) = (spare k unwritten).chance A := by
  have := solver_chance k lastUnwritten (fun _ b => pure b) A
  exact Eq.trans (congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _)
    (funext fun t => (bind_pure ((lateReduction S.D S.R S.C lastUnwritten).run A (a, t))).symm)))) this
theorem mlwe_eq (A : Adversary) : (World.rom.mlwe65 fun a t => (lateReduction S.D S.R S.C lastUnwritten).run A (a, t)) =
    (spare real unwritten).chance A - (spare (fun _ => unif _) unwritten).chance A :=
  congrArg₂ _ ((rom_map Stock.key (fun a => image a.2) fun a t => (lateReduction S.D S.R S.C lastUnwritten).run A (a, t)).trans (verdict_eq real A))
    (verdict_eq (fun _ => unif _) A)
theorem solved_eq (A : Adversary) : (World.rom.stmsis65 fun a t => (lateReduction S.D S.R S.C lastTarget).run A (a, t)) =
    (spare (fun _ => unif _) (lift solved)).chance A := solver_chance (fun _ => unif _) lastTarget check A
theorem keyed_le (A : Adversary) : (spare (fun _ => unif _) (lift keyed)).chance A ≤ Proof.Chain.eKey := by
  have k : 0 ≤ Proof.Chain.eKey := by unfold Proof.Chain.eKey; positivity
  rw [spare, chance_on, ← ENNReal.toReal_ofReal k]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  have := lazy_le simLaw (Hop.play (spareStart fun _ => unif _) (spareHost) (lift keyed) A) (pure false) (pure false) 0
    (.ofReal Proof.Chain.eKey) fun g => ?_
  · simpa [lazy_pure] using this
  refine le_add_left ?_
  simp only [Proof.OneKey.fixed_play, spareStart, simStart, fixed_map, Shared.Gauss.Core.avg_map, fixed_bind,
    Shared.Games.Lifted.fixed_sample', Shared.Gauss.Core.avg_bind', fixed_pure, avg_pure]
  refine le_of_le_of_eq (avg_le_avg fun a _ => le_trans (avg_le_avg fun t _ => ?_) (Proof.Chain.few_keys a.2)) (Shared.Gauss.Core.avg_const ..)
  refine le_of_le_of_eq (avg_le_avg fun sd _ => ?_) (Shared.Gauss.Core.avg_const ..)
  rw [← fixed_run, fixed_bind, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun r hr => ?_) (Shared.Gauss.Core.avg_const ..)
  have : r.2.1 = ((a, t), sd) := ends_serve (Inv := fun u : Kept => u.1 = ((a, t), sd))
    (fun x u e => ends_map (ends_any _) fun _ _ => e) _ _ rfl r hr
  simp only [lift, keyed, this, fixed_pure]
  exact pure_le fun e => (if_pos e).ge
theorem to_target (A : Adversary) : (spare (fun _ => unif _) unwritten).chance A ≤
    (spare (fun _ => unif _) (lift solved)).chance A + (spare (fun _ => unif _) (lift keyed)).chance A := by
  refine last_le _ _ (inv_start _) (inv_step) (fun g o u h => ?_) A
  rw [fixed_unwritten]
  refine pure_le fun ⟨k, hk, w⟩ => ?_
  obtain rfl := h.key k hk
  rcases w with ⟨f, hf, ⟨ok, -⟩, new⟩ | ⟨x, -, v⟩
  swap; · exact le_add_left (pure_true (@decide_eq_true _ (_) ⟨x, v⟩)).le
  refine le_add_right (le_of_eq ?_)
  have e : fixed g (recompute u.2.1.2.read (pkOf u.1.1) f.1 f.2) = .pure (muOf (seenH g u.2.1.2) (pkOf u.1.1) f.1,
      highOf (seenH g u.2.1.2) (pkOf u.1.1) f.2, sampleInBall (seenH g u.2.1.2 f.2.ct)) := by
    simp only [recompute, fixed_bind, fixed_digest (read_at g _), fixed_mu, read_at, PMF.pure_bind, fixed_pure]; rfl
  obtain ⟨m, s⟩ := f
  rw [ok_iff] at ok
  simp only [lift, solved, lastTarget, show u.2.1.1.key = some _ from hk, show o.forgery = some _ from hf, fixed_bind, fixed_map, e,
    PMF.pure_map, PMF.pure_bind, fixed_left, fixed_check]
  refine pure_true (@decide_eq_true _ (_) ⟨Shared.Gauss.Core.length_muOf .., ok.1.le.trans (by norm_num), ?_⟩)
  have e1 := seen_free g new
  have e2 := seen_free g (h.written.free (y := s.ct) (by rw [ok.2, length_take48]; decide))
  rw [mu_eq] at e1
  rw [← e1, ← ok.2, ← e2]
  exact Shared.Games.solves' u.1.1.1.2 u.1.1.2 s.z s.h _
theorem to_forgery (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (spare real unwritten).chance A ≤ toForgery .late S.D S.R S.C A + max 0 (v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) := by
  have a := split A; have b := fixed_le A v M hv hM
  rw [forged_eq, found_eq] at a
  have e : toForgery .late S.D S.R S.C A = World.rom.nma65 true ((lateReduction S.D S.R S.C lastForgery).run A) +
    KeyOnly.recovery World.rom Stock.key ((lateReduction S.D S.R S.C lastKey).run A) := rfl
  linarith
theorem to_lattices (A : Adversary) : (spare real unwritten).chance A ≤ toLattices .late S.D S.R S.C A + 1 / 2 ^ 5000 := by
  have := to_target A; have := keyed_le A; have := Proof.Chain.eKey_le
  have e : toLattices .late S.D S.R S.C A = _ := congrArg₂ (· + ·) (mlwe_eq A) (solved_eq A)
  linarith
end BlockSigner.Late.Second
