import Moulin.IdealSigner.Proof.Strong.Keeps
/-! # From a win at an unwritten point, or twice at one point, to the problems -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Third
open Common Classical Function
open Shared.Gauss
open Shared.Gauss.Core (muOf highOf support_fixed leaves_any')
open Common.Hop (chance_on lazy_le fixed_map fixed_bind fixed_pure fixed_run bind_true avg_le_avg leaves_true spends_of calls_one raise_lower
  noDraw_map noDraw_serve raise_map leaves_map leaves_bind eval_map eval_logger)
open Shared.Gauss.Four (ends_then ends_pure ends_map last_le ends_any true_le ends_bind last_le₂ ends_serve)
open Shared.Gauss.Share (leaves_logger)
open Released (spareStart lastUnwritten unwritten FreeAt fixed_unwritten log_stays)
open Released.Second (digest_met)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick
set_option exponentiation.threshold 6000
variable (C : Caps)

/-! ## The selected output -/
theorem fixed_free (g : Fixed) (o : Output) (i) (u : State × Table) :
    fixed g (lastUnwritten o i u) = .pure (FreeAt (seenH g u.2) u.2 o u.1) := by
  obtain ⟨σ, T⟩ := u
  have e (pk m s) : fixed g (recompute T.read pk m s) = .pure (muAt (seenH g T) pk m,
      highOf (seenH g T) pk s, sampleInBall (seenH g T s.ct)) := by
    simp only [recompute, fixed_bind, Released.fixed_mu' (read_at g _), read_at, PMF.pure_bind, fixed_pure]; rfl
  unfold lastUnwritten FreeAt
  dsimp only
  rcases σ.key with _ | ⟨pk, t⟩
  · simp [fixed_pure]; rfl
  · rcases o.forgery with _ | ⟨m, s⟩ <;>
      simp [accepts, fixed_bind, fixed_pure, fixed_map, fixed_verify (read_at g T), e, fixed_ok, PMF.pure_map] <;> rfl
def chosen (g : Fixed) (o : Output × Sig) (u : State × Table) : Output :=
  if FreeAt (seenH g u.2) u.2 ⟨o.1.forgery, []⟩ u.1 then o.1 else ⟨o.1.forgery.map fun f => (f.1, o.2), o.1.guesses⟩
theorem fixed_select (g : Fixed) (o i u) : fixed g (select o i u) = .pure (chosen g o u) := by
  rw [select, fixed_bind, fixed_free, PMF.pure_bind]; rfl
/-- A last step of the first simulator, on the selected output. -/
def sel (l : Output → Held → Code Bool) (o : Output × Sig) (u : Kept) : Code Bool := select o u.1.1 u.2.1 >>= fun o' => l o' (u.1, u.2.1)
theorem fixed_sel (g : Fixed) (l o u) : fixed g (sel l o u) = fixed g (l (chosen g o u.2.1) (u.1, u.2.1)) := by
  rw [sel, fixed_bind, fixed_select, PMF.pure_bind]
def loose (o : Output) (u : Held) : Code Bool := (fun b : Prop => decide b) <$> lastUnwritten o u.1.1 u.2
theorem fixed_loose (g : Fixed) (o u) : fixed g (loose o u) = .pure (decide (FreeAt (seenH g u.2.2) u.2.2 o u.2.1)) := by
  rw [loose, fixed_map, fixed_free, PMF.pure_map]
theorem sel_eq {β : Type} (k) (last : Output → Instance → State × Table → Code β) (check : Instance → β → Common.P Prop) (A : Adversary) :
    World.rom.Pr (do let a ← World.rom.matrix; let t ← sample (k a.2); check (a, t) (← (reduction C (selected last)).run A (a, t))) =
    (spare C k (sel fun o u => last o u.1.1 u.2 >>= fun b => left ((fun b : Prop => decide b) <$> check u.1.1 b))).chance A :=
  (solver_chance C k _ check A).trans (congrArg (fun l => (spare C k l).chance A)
    (funext fun _ => funext fun _ => LawfulMonad.bind_assoc ..))

/-! ## Two signatures at one point -/
def short (i : Instance) (x : Vec 5 Fq × Vec 6 Fq) : Common.P Prop :=
  pure ((x.1, x.2) ≠ 0 ∧ i.1.2.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048182 ∧ size (centred x.2) ≤ 1047554)
def paired (o : Output × Sig) (u : Kept) : Code Bool :=
  lastPair o u.1.1 u.2.1 >>= fun b => left ((fun b : Prop => decide b) <$> short u.1.1 b)
theorem paired_eq (A : Adversary) : toMsis C A = (spare C real paired).chance A := by
  refine Eq.trans ?_ ((rom_map Stock.key (fun a => image a.2) fun a t => (reduction C lastPair).run A (a, t) >>= short (a, t)).trans
    (solver_chance C real lastPair short A))
  exact congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun s => rfl)))
theorem parts (A : Adversary) : (spare C real free).chance A ≤ (spare C real (sel loose)).chance A + (spare C real paired).chance A := by
  refine last_le _ _ (Released.Second.inv_start C real) (inv_step C) (fun g o u h => ?_) A
  have e (pk m s) : fixed g (recompute u.2.1.2.read pk m s) = .pure (muAt (seenH g u.2.1.2) pk m,
      highOf (seenH g u.2.1.2) pk s, sampleInBall (seenH g u.2.1.2 s.ct)) := by
    simp only [recompute, fixed_bind, Released.fixed_mu' (read_at g _), read_at, PMF.pure_bind, fixed_pure]; rfl
  rw [fixed_sel, fixed_loose, free, selected, fixed_bind, fixed_bind, fixed_select, PMF.pure_bind, fixed_free, PMF.pure_bind, fixed_bind, lastTwin]
  rcases hk : u.2.1.1.key with _ | k
  · simp only [Option.elim, fixed_pure, PMF.pure_bind, or_false]; exact le_self_add
  rcases hf : o.1.forgery with _ | f
  · simp only [Option.elim, fixed_pure, PMF.pure_bind, or_false]; exact le_self_add
  simp only [Option.elim, accepts, fixed_bind, fixed_pure, fixed_verify (read_at g _), fixed_ok, e, PMF.pure_bind]
  refine @pure_le _ (_) _ fun w => ?_
  rcases w with w | ⟨⟨ok, -⟩, ⟨ok', -⟩, ct, ne, same⟩
  · exact le_add_right (pure_true (@decide_eq_true _ (_) w)).le
  refine le_add_left (le_of_eq ?_)
  obtain rfl := h.key k hk
  rw [ok_iff] at ok ok'
  have hw : w1At (pkOf u.1.1) f.2 (seenH g u.2.1.2 f.2.ct) = w1At (pkOf u.1.1) o.2 (seenH g u.2.1.2 f.2.ct) :=
    same.trans (by rw [← ct]; rfl)
  have hz : f.2.z ≠ o.2.z := fun z => ne (by
    have := hints_eq z hw
    obtain ⟨m, a, b, c⟩ := f
    obtain ⟨_, a', b', c'⟩ := o
    dsimp only at *
    rw [ct, z, this])
  obtain ⟨a, b, c, d⟩ := two_signatures hw ok.1 ok'.1 hz
  rw [show (pkOf u.1.1).A = u.1.1.1.2 from rfl] at a b d
  simp only [paired, lastPair, hf, Option.elim, pure_bind, short, map_pure, fixed_left, fixed_pure]
  exact pure_true (@decide_eq_true _ (_) ⟨a, b, c, d⟩)

/-! ## Forgery, a key, or a μ equal to H(pk) -/
def plain (l : Output → Held → Code Bool) (o : Output × Sig) (u : Kept) : Code Bool := l o.1 (u.1, u.2.1)
theorem split (A : Adversary) : (spare C real (sel loose)).chance A ≤
    (spare C real (sel forged)).chance A + ((spare C real (sel found)).chance A + (spare C real (plain fixedTr)).chance A) := by
  refine (last_le _ _ (Released.Second.inv_start C real) (inv_step C) (l'' := sel either) (fun g o u h => ?_) A).trans (add_le_add le_rfl
    (last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun g o u _ => ?_) A))
  swap
  · rw [fixed_sel, fixed_sel]
    exact true_le (p := either _ (u.1, u.2.1)) (p' := found _ (u.1, u.2.1)) (p'' := plain fixedTr o u) (fun _ => trivial) trivial
      (fun _ => trivial) fun e => Bool.or_eq_true_iff.1 e
  rw [fixed_sel, fixed_sel, fixed_sel, fixed_loose]
  generalize chosen g o u.2.1 = o
  refine pure_le fun ⟨k, hk, w⟩ => ?_
  obtain rfl := h.key k hk
  by_cases tr : take 64 (plainH g (pkOf u.1.1).encode) ∈ u.2.1.1.log.map Prod.snd
  · refine le_add_left (le_of_eq ?_)
    exact pure_true (Bool.or_eq_true_iff.2 (.inr (@decide_eq_true _ (_) tr)))
  rcases w with ⟨f, hf, ⟨ok, few⟩, new⟩ | ⟨x, hx, v⟩
  · refine le_add_right (le_of_eq ?_)
    simp only [forged, lastForgery, show o.forgery = some f from hf, Option.getD_some, pure_bind, fixed_left, accepts, fixed_map,
      fixed_bind, fixed_ok, fixed_pure, PMF.pure_bind, PMF.pure_map]
    exact pure_true (@decide_eq_true _ (_) ⟨Released.Second.ok_free g h.written tr ok new, few⟩)
  · refine le_add_left (le_of_eq ?_)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true v⟩ :
      (o.guesses.find? fun g => decide (ValidKey u.1.1.1.2 u.1.1.2 g)).isSome)
    have v' : ValidKey u.1.1.1.2 u.1.1.2 y := of_decide_eq_true (List.find?_some (p := fun g => decide (ValidKey u.1.1.1.2 u.1.1.2 g)) hy)
    simp only [either, found, lastKey, hy, Option.getD_some, pure_bind]
    exact pure_true (Bool.or_eq_true_iff.2 (.inl (@decide_eq_true _ (_) ⟨v'.1.1, v'.1.2, v'.2⟩)))
theorem forged_eq (A : Adversary) : (spare C real (sel forged)).chance A = World.rom.nma65 true ((forger C).run A) :=
  ((rom_map Stock.key (fun a => image a.2) fun a t => (forger C).run A (a, t) >>= fun b => accepts call 55 (.of a t) b.1 b.2).trans
    (sel_eq C real lastForgery (fun i b => accepts call 55 (.of i.1 i.2) b.1 b.2) A)).symm
theorem found_eq (A : Adversary) : (spare C real (sel found)).chance A = KeyOnly.recovery World.rom Stock.key ((finder C).run A) :=
  ((rom_map Stock.key (fun a => image a.2) fun a t => (finder C).run A (a, t) >>= fun s =>
    pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image a.2 s = t)).trans
    (sel_eq C real lastKey (fun i s => pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image i.1.2 s = i.2)) A)).symm
theorem host_met (g : Fixed) (x) (u : Kept) (L : Log) (h : Watched C g (u.1, u.2.1) L) :
    Four.Ends g ((spareHost C x u).serve logs L) fun v => Watched C g (v.1.2.1, v.1.2.2.1) v.2 := by
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · rw [spareHost, other C hx]; exact Released.Second.host_met C g x u L h
  obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := u
  suffices k : Four.Ends g ((spareHost C x ((i, sd), (σ, T), D)).serve logs L) fun v =>
      take 64 (plainH g (pkOf i).encode) ∈ v.1.2.2.1.1.log.map Prod.snd → Met v.2 from fun v hv => by
    obtain ⟨⟨a, b⟩, -⟩ := support_fixed g (leaves_logger (P := fun y : _ × Kept => y.2.1 = (i, sd) ∧ Sound C i y.2.2.1) _
      (p := spareHost C x ((i, sd), (σ, T), D)) (leaves_bind (sound C i sd x ((σ, T), D) h.1) fun _ e => ⟨rfl, e⟩) L) v hv
    rw [a]; exact ⟨b, k v hv⟩
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  rw [spareHost, serve_map]
  refine ends_map (P := fun v => take 64 (plainH g (pkOf i).encode) ∈ v.1.2.1.1.log.map Prod.snd → Met v.2) ?_ fun _ e => e
  rcases commit_cases C i sd no j m r p σ T D with e | ⟨-, pk, t, hk, f, hf, -, e⟩ <;> rw [e]
  · exact ends_pure (g := g) h.2
  obtain ⟨rfl, -⟩ := Prod.mk.inj (h.1.key _ hk)
  simp only [serve_seq, serve_sample, bind_map_left]
  refine ends_then fun v => ends_then fun b => ends_bind (digest_met C g h.1 m L h.2) fun y c w hw e => ?_
  have := support_fixed g (leaves_logger _ (hf v b y.1) y.2) w hw
  exact (c (by rwa [this.1.1] at e)).mono this.2
theorem fixed_le (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (spare C real (plain fixedTr)).chance A ≤ max 0 (v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) := by
  have k := Hop.collides _ _ _ _ (spare C real (plain fixedTr)) Call.isOracle (fun _ => true) A
  have own := (Hop.owns _ _ _ _ _ _ _ _ (spare C real (plain fixedTr)) Call.isOracle (onSide fun _ => true) A M hM).1 (fun _ => True) 64
    ⟨fun _ => spends_of (Shared.Gauss.Share.calls_lower _ fun _ _ _ _ _ _ => trivial) (leaves_true _),
      fun x s _ _ => spends_of (Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_simulate C _ _ _ x _)
        (by omega)))) (leaves_true _),
      fun o s _ => Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_one _) (by omega)))⟩
  refine k.1.ge.trans (le_trans ?_ ((k.2 v 1 _ (spare_profile C _ _) hv).2 Rare _ (by positivity) (fun y _ => ?_) own))
  swap
  · rcases y with y | y
    exacts [Proof.Up.take_mass _, (MeasureTheory.measure_empty (μ := (_ : PMF _).toOuterMeasure)).trans_le zero_le]
  simp only [Game.logged, spare, Game.on, raise_lower]
  refine last_le₂ _ (fun g (s : Kept × Log) => Watched C g (s.1.1, s.1.2.1) s.2) (fun g => ?_) (fun g x s i => ?_)
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (p := plain fixedTr o s.1) (fun _ => trivial) (fun _ _ _ => trivial) _))
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (p := plain fixedTr o s.1) (fun _ => trivial) (fun _ _ _ => trivial) _))
    (fun g o s i e => ?_) A
  · refine ends_map (P := fun r => r.1.2.2.1 = (State.empty, fun _ => none)) (fun r hr => (support_fixed g (leaves_logger
      (P := fun y : Unit × Kept => y.2.2.1 = (State.empty, fun _ => none)) _ (p := spareStart real) (fun _ _ _ => rfl) []) r hr).1) fun r e => ?_
    exact ⟨e ▸ sound_empty .., fun m => by rw [e] at m; cases m⟩
  · split_ifs with hx
    · obtain ⟨f, e, -⟩ := spare_profile C real (plain fixedTr) x s.1 hx
      have e' : spareHost C x s.1 = (·, s.1) <$> Hop.raise f := by
        rw [← raise_lower (spareHost C x s.1), ← raise_map]; exact congrArg _ e
      rw [e']
      exact ends_map (P := fun r => r.2 = s.1) (support_fixed g (leaves_map _ fun _ => rfl)) fun r e => by dsimp only; rw [e]; exact i
    · exact ends_map (host_met C g x s.1 s.2 i) fun _ i => i
  · erw [eval_map] at e ⊢
    have e' := @of_decide_eq_true _ (_) e
    refine @decide_eq_true _ (_) ?_
    rw [eval_logger] at e' ⊢
    exact (i.2 (@of_decide_eq_true _ (_) e')).mono (List.subset_append_right ..)

/-! ## MLWE and SelfTargetMSIS -/
theorem verdict_eq (k) (A : Adversary) : World.rom.Pr (do
    let a ← World.rom.matrix; let t ← sample (k a.2); (distinguisher C).run A (a, t)) = (spare C k (sel loose)).chance A := by
  have := sel_eq C k lastUnwritten (fun _ b => pure b) A
  exact Eq.trans (congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _)
    (funext fun t => (bind_pure ((distinguisher C).run A (a, t))).symm)))) this
theorem mlwe_eq (A : Adversary) : (World.rom.mlwe65 fun a t => (distinguisher C).run A (a, t)) =
    (spare C real (sel loose)).chance A - (spare C (fun _ => unif _) (sel loose)).chance A :=
  congrArg₂ _ ((rom_map Stock.key (fun a => image a.2) fun a t => (distinguisher C).run A (a, t)).trans (verdict_eq C real A))
    (verdict_eq C (fun _ => unif _) A)
theorem solved_eq (A : Adversary) : (World.rom.stmsis65 fun a t => (solver C).run A (a, t)) =
    (spare C (fun _ => unif _) (sel solved)).chance A := sel_eq C (fun _ => unif _) lastTarget check A
theorem keyed_le (A : Adversary) : (spare C (fun _ => unif _) (plain keyed)).chance A ≤ Proof.Chain.eKey := by
  have k : 0 ≤ Proof.Chain.eKey := by unfold Proof.Chain.eKey; positivity
  rw [spare, chance_on, ← ENNReal.toReal_ofReal k]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  have := lazy_le simLaw (Hop.play (spareStart fun _ => unif _) (spareHost C) (plain keyed) A) (pure false) (pure false) 0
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
  simp only [plain, keyed, this, fixed_pure]
  exact pure_le fun e => (if_pos e).ge
theorem to_target (A : Adversary) : (spare C (fun _ => unif _) (sel loose)).chance A ≤
    (spare C (fun _ => unif _) (sel solved)).chance A + (spare C (fun _ => unif _) (plain keyed)).chance A := by
  refine last_le _ _ (Released.Second.inv_start C _) (inv_step C) (fun g o₀ u h => ?_) A
  rw [fixed_sel, fixed_sel, fixed_loose]
  generalize chosen g o₀ u.2.1 = o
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
  simp only [solved, lastTarget, show u.2.1.1.key = some _ from hk, show o.forgery = some _ from hf, fixed_bind, fixed_map, e,
    PMF.pure_map, PMF.pure_bind, fixed_left, fixed_check]
  refine pure_true (@decide_eq_true _ (_) ⟨Shared.Gauss.Core.length_muOf .., ok.1.le.trans (by norm_num), ?_⟩)
  have e1 := seen_free g new
  have e2 := seen_free g (h.written.free (y := s.ct) (by rw [ok.2, length_take48]; decide))
  rw [mu_eq] at e1
  rw [← e1, ← ok.2, ← e2]
  exact Shared.Games.solves' u.1.1.1.2 u.1.1.2 s.z s.h _
end Moulin.IdealSigner.Strong.Third
namespace Moulin.IdealSigner.Strong
set_option exponentiation.threshold 6000 in
theorem ends : Ends := fun C A => ⟨fun v M hv hM => by
  have := Third.parts C A; have := Third.split C A; have := Third.fixed_le C A v M hv hM
  rw [Third.forged_eq, Third.found_eq] at *; rw [toForgery, Third.paired_eq]; linarith, by
  have := Third.parts C A; have := Third.to_target C A; have := Third.keyed_le C A; have := Proof.Chain.eKey_le
  rw [toLattices, Third.mlwe_eq, Third.solved_eq, Third.paired_eq]; linarith⟩
end Moulin.IdealSigner.Strong
