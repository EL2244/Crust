import Graupel.Keygen.Quantum.Joins.Proof.Hops.Counts
import Graupel.Keygen.Joins.Proof.Wire.Opens
/-! # Two logged points under one label rarely have one first part -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Clash
open Classical Finset Function Common Whole Links _root_.Graupel.Keygen.Joins
open Hush
open Common.Channels (win)
open Late (Log)
open Late.Clash (fix fixed_fix fix_reads points law logOf fix_watch isG print lazy_decide calls_below hashing calls_lower calls_reads)
open scoped ENNReal
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α : Type} (F : After Λ.Hist α)

/-! ## The run at fixed tables -/
def listed : Links.Joins.Call Λ F ⊕ Names → (Party → Seat Λ) → List Late.Clash.Spot
  | .inl (.inr (.inr (.inr (i, .reply p ..)))), s => points N C (Λ.sid (s i).hist.1) (p.cut N)
  | _, _ => []
abbrev Stage (β : Type) := ((Bool × Links.Joins.Floor Λ F) × β) × Links.Ring Λ
def host (x : Links.Joins.Call Λ F ⊕ Names) (u : Stage F (List Late.Clash.Spot)) :
    Base Λ (Tamper.Named (Links.Joins.Call.Ans Λ F) Names x × Stage F (List Late.Clash.Spot)) :=
  (fun r => (r.1.1, (r.1.2, listed N C F x u.1.1.2.1 ++ u.1.2), r.2)) <$> (Links.Joins.upper Λ T N C loads F x u.1.1).serve (below Λ N C) u.2
def reading (x : Links.Joins.Call Λ F ⊕ Names) (u : Stage F Log) : Base Λ (Tamper.Named (Links.Joins.Call.Ans Λ F) Names x × Stage F Log) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (logging T N C loads F x u.1).serve (below Λ N C) u.2
def last {β : Type} (a : α) (u : Stage F β) : Base Λ Prop := Prod.fst <$> (Links.Joins.closing Λ F a u.1.1.2).serve (below Λ N C) u.2
def start (β : Type) : Stage F (List β) := (((false, Seat.blank, fun _ => none, F.init), []), .init Λ)
variable {T N C loads F} (A : Links.Joins.Adversary Λ T N C loads F)
def plain : Base Λ Prop := (A ()).serve (host T N C loads F) (start F Late.Clash.Spot) >>= fun r => last N C F r.1 r.2
def seen (f : Prop × Log → Base Λ Prop) : Base Λ Prop :=
  (A ()).serve (reading T N C loads F) (start F _) >>= fun r => last N C F r.1 r.2 >>= fun b => f (b, r.2.1.2)
theorem plain_chance : (Links.Joins.wire Λ T N C loads F).chance N C A = (Env.random (law Λ)).Pr (plain A) := by
  refine congrArg (Env.random (law Λ)).Pr ((Links.Joins.below_atop A).symm.trans ?_)
  have := serve_abs (fun u : Stage F (List Late.Clash.Spot) => (u.1.1, u.2)) (h := host T N C loads F)
    (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (Links.Joins.upper Λ T N C loads F x u.1).serve (below Λ N C) u.2)
    (fun x u => by rw [host, Functor.map_map]) (A ()) (start F Late.Clash.Spot)
  unfold Links.Joins.atop
  erw [serve_seq, serve_serve_pair, ← this]
  rw [_root_.map_bind, bind_map_left, bind_map_left]
  rfl
theorem pr_store (Z : Steps Λ Prop) : (win (store Λ N C) Z (.init Λ, fun _ => none)).toReal =
    (Env.random (law Λ)).Pr (Prod.fst <$> Z.serve (below Λ N C) (.init Λ)) := by
  rw [Env.pr_eq_mean]
  refine congrArg _ (.symm ?_)
  refine (mean_pure _ _).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
theorem win_seen {k : Prop × Log → Steps Λ Prop} {f} (e : ∀ a w, Prod.fst <$> (k a).serve (below Λ N C) w = f a) :
    (win (store Λ N C) (logged A >>= k) (.init Λ, fun _ => none)).toReal = (Env.random (law Λ)).Pr (seen A f) := by
  rw [pr_store]
  congr 1
  unfold logged
  erw [LawfulMonad.bind_assoc, serve_seq, serve_serve_pair]
  rw [_root_.map_bind, bind_map_left, seen]
  refine congrArg _ (funext fun r => ?_)
  rw [bind_map_left, serve_seq, last, _root_.map_bind, bind_map_left]
  exact congrArg _ (funext fun y => e ..)
variable (g : (z : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist) → Two Links.Public.Ans (Tools.Secret.Ans Λ) z)
def lift (u : Stage F (List Late.Clash.Spot)) : Stage F Log := ((u.1.1, logOf g u.1.2), u.2)
theorem fix_host (x) (u : Stage F (List Late.Clash.Spot)) :
    (fun r => (r.1, lift g r.2)) <$> fix g (host T N C loads F x u) = fix g (reading T N C loads F x (lift g u)) := by
  have plain (e : listed N C F x u.1.1.2.1 = [])
      (e' : logging T N C loads F x (lift g u).1 = (fun r => (r.1, r.2, logOf g u.1.2)) <$> Links.Joins.upper Λ T N C loads F x u.1.1) :
      (fun r => (r.1, lift g r.2)) <$> fix g (host T N C loads F x u) = fix g (reading T N C loads F x (lift g u)) := by
    rw [host, reading, e, e', serve_map, fix, fix, via_map, via_map, via_map, Functor.map_map, Functor.map_map]; rfl
  rcases x with (x | z | x | ⟨i, _ | ⟨p, sealed, tags⟩⟩) | σ
  iterate 4 exact plain rfl rfl
  swap; · exact plain rfl rfl
  have e := fix_watch (N := N) (C := C) g (Λ.sid (u.1.1.2.1 i).hist.1) (p.cut N) u.2
  rw [fix] at e
  rw [host, reading, logging, serve_seq, fix, fix, via_map, via_map, via_bind]
  erw [e]
  rw [pure_bind, serve_map, via_map, Functor.map_map, Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => ?_)
  simp only [lift, logOf, listed, List.map_append]
theorem fix_seen (f) : fix g (seen A f) = fix g ((A ()).serve (host T N C loads F) (start F Late.Clash.Spot)) >>= fun r =>
    fix g (last N C F r.1 r.2) >>= fun b => fix g (f (b, logOf g r.2.1.2)) := by
  have := serve_abs (lift g) (h := fun x u => fix g (host T N C loads F x u)) (h' := fun x u => fix g (reading T N C loads F x u))
    (fix_host g) (A ()) (start F Late.Clash.Spot)
  rw [seen, fix, via_bind, fix]
  erw [via_serve, via_serve, ← this]
  rw [bind_map_left]
  exact congrArg _ (funext fun r => via_bind ..)
instance : ∀ z : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist, Countable (Two Links.Public.Ans (Tools.Secret.Ans Λ) z) := by
  rintro (((z | z) | _) | z) <;> (try cases z) <;> infer_instance
theorem pr_fixed {p p' : Base Λ Prop} (e : ∀ g, mean (Common.fixed g (fix g p)) ind ≤ mean (Common.fixed g (fix g p')) ind) :
    (Env.random (law Λ)).Pr p ≤ (Env.random (law Λ)).Pr p' := by
  have := averaged _ _ _ _ (law Λ) p p' ind ind fun g => by have := e g; rwa [fixed_fix, fixed_fix] at this
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, ← mean_ind_true, ← mean_ind_true]
  exact ENNReal.toReal_mono (mean_ne_top _ ind_le_one) this
theorem seen_mono {f f' : Prop × Log → Base Λ Prop}
    (e : ∀ g b l, mean (Common.fixed g (fix g (f (b, logOf g l)))) ind ≤ mean (Common.fixed g (fix g (f' (b, logOf g l)))) ind) :
    (Env.random (law Λ)).Pr (seen A f) ≤ (Env.random (law Λ)).Pr (seen A f') := pr_fixed fun g => by
  simp only [fix_seen, Hop.fixed_bind, mean_bind]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => e ..
theorem plain_le : (Env.random (law Λ)).Pr (plain A) ≤ (Env.random (law Λ)).Pr (seen A fun a => pure a.1) := pr_fixed fun g => by
  rw [fix_seen, plain, fix, via_bind]
  exact le_of_eq (congrArg (fun p => mean (Common.fixed g p) ind) (congrArg _ (funext fun r => (bind_pure _).symm)))

/-! ## The game on the store -/
variable (Λ N C) in
def game : Game Unit (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) (Prop × Log) :=
  .on (law Λ) (pure ((), .init Λ)) (below Λ N C) fun a _ => pure (decide a.1)
def cell (x : Late.Clash.Spot × Digest) : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist := .inl (.inr x.1)
def cells (n : ℕ) (a : Prop × Log) (_ : Links.Ring Λ) : List (Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist) := (a.2.take n).map cell
theorem filter_cells (n a) (w : Links.Ring Λ) : (cells n a w).filter isG = cells n a w :=
  List.filter_eq_self.2 fun z hz => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz; rfl
def rereads : Log → Prog (Prim Λ) (Prim.Ans Λ) (Hop.Seen (Two Links.Public.Ans (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))))
  | [] => pure []
  | x :: l => .ask (.G x.1) fun y => (⟨cell x, y⟩ :: ·) <$> rereads l
theorem serve_rereads (l : Log) (w : Links.Ring Λ) : (back (rereads l)).serve (below Λ N C) w = (·, w) <$> Hop.reads (l.map cell) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    refine congrArg (Prog.ask _) (funext fun y => ?_)
    refine ((congrArg (Prog.serve _ · w) (via_map ..)).trans ((serve_map ..).trans (congrArg (_ <$> ·) ih))).trans ?_
    exact (Functor.map_map ..).trans (Functor.map_map (⟨cell x, y⟩ :: ·) (·, w) (Hop.reads (l.map cell))).symm
/-- Reads the logged points again and tests their first parts. -/
def retest (a : Prop × Log) : Prog (Prim Λ) (Prim.Ans Λ) Prop := (fun l => a.1 ∧ Hop.Apart print l) <$> rereads a.2
theorem serve_retest (a : Prop × Log) (w : Links.Ring Λ) : Prod.fst <$> (back (retest a)).serve (below Λ N C) w =
    (fun l => a.1 ∧ Hop.Apart print l) <$> Hop.reads (a.2.map cell) := by
  rw [retest, back, via_map, serve_map, ← back, serve_rereads, Functor.map_map, Functor.map_map]
theorem game_chance (B : Steps Λ (Prop × Log)) :
    (game Λ N C).chance (fun _ => B) = (win (store Λ N C) ((·.1) <$> B) (.init Λ, fun _ => none)).toReal := by
  rw [pr_store, ← lazy_decide, Hop.plays.2]
  congr 3
  simp only [Game.play, Hop.play, game, Game.on, (Hop.plays.1 _ _ _).1]
  rw [serve_map, Functor.map_map, Functor.map_map]; rfl
theorem ending_chance (n) (B : Steps Λ (Prop × Log)) : ((game Λ N C).ending isG (cells n) fun b l => b ∧ Hop.Apart print l).chance (fun _ => B) =
    (win (store Λ N C) (B >>= fun a => back (retest (a.1, a.2.take n))) (.init Λ, fun _ => none)).toReal := by
  rw [pr_store, ← lazy_decide, Hop.plays.2]
  congr 3
  simp only [Game.play, Hop.play, Game.ending, game, Game.on, (Hop.plays.1 _ _ _).1]
  rw [serve_seq, _root_.map_bind, _root_.map_bind]
  refine (pure_bind ..).trans (congrArg _ (funext fun r => ?_))
  rw [serve_retest, Functor.map_map]
  erw [filter_cells]
  refine ((via_map ..).trans (congrArg (_ <$> ·) ((Hop.plays.1 _ _ _).1 _))).trans ?_
  exact congrArg (· <$> _) (funext fun l => decide_eq_decide.2 (and_congr_left' decide_eq_true_iff))
theorem own (n fin) (B : Steps Λ (Prop × Log)) {m} (u : Law.Calls vowing B m) (w) :
    Layer.Mine ((game Λ N C).ending isG (cells n) fin) Late.onSteps (onSide isG) B w (m + n) := by
  induction B generalizing m w with
  | ret a =>
    refine Law.calls_map.2 (calls_lower ?_)
    erw [filter_cells]
    exact Law.calls_mono (calls_reads _) ((List.length_map ..).le.trans ((List.length_take_le ..).trans (Nat.le_add_left ..)))
  | draw l k ih => exact fun b hb => ih b (u b hb) w
  | ask x k ih =>
    have a := u.1
    show (if Late.onSteps x then _ else _)
    split_ifs with c
    · exact fun r => Hop.Pass.mine_mono (ih r (u.2 r) w) (by omega)
    · have e : hashing x = vowing x := by
        rcases x with _ | x; · rfl
        cases x <;> first | rfl | exact absurd rfl c
      exact Law.spends_of_calls (calls_lower (calls_below x w)) (by rw [e]; omega) fun r j l =>
        Hop.Pass.mine_mono (ih r.1 (u.2 r.1) r.2) (by rw [e] at l; omega)
set_option exponentiation.threshold 600 in
theorem spread : Hop.Spread (game Λ N C) isG print (1 / 2 ^ 512) := by
  rintro ((_ | x) | _) ((_ | x') | _) y' a b - <;> first | (cases a; done) | (cases b; done) | skip
  change Vow at y'
  have small (S : Set Vow) (h : ∀ y ∈ S, y.1 = y'.1) : (unif Vow).toOuterMeasure S ≤ mean (unif Vow) fun y => ind (y.1 = y'.1) := by
    rw [PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases e : y ∈ S
    · exact (Set.indicator_le_self _ _ y).trans ((mul_one _).ge.trans (mul_le_mul_right (ind_pos (h y e)).ge _))
    · exact (Set.indicator_of_notMem e _).le.trans zero_le
  refine (small _ fun y c => ?_).trans ?_
  · have c : some (x.1, x.2.1, y.1) = some (x'.1, x'.2.1, y'.1) := c
    simp only [Option.some.injEq, Prod.mk.injEq] at c
    exact c.2.2
  rw [mean_unif_prod]
  simp only [mean_const]
  refine (mean_ind_mem_le _ (fun c => (unif_apply c).le) {y'.1} 1 (by simp)).trans_eq ?_
  rw [card_Dig, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp
theorem profile : (game Λ N C).Profile Late.onSteps (fun _ => false) fun _ => 1 := by
  rintro (z | x) w hx
  · exact ⟨.ask (.inr (.inl (.inl z))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · cases x <;> try cases hx
    exact ⟨.ask (.inr (.inl (.inr _))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem retest_le (b : Prop) (l : List Late.Clash.Spot) : mean (Common.fixed g (fix g ((fun s => b ∧ Hop.Apart print s) <$> Hop.reads ((logOf g l).map cell)))) ind ≤
    mean (Common.fixed g (fix g (pure (b ∧ ¬ Late.Clash (logOf g l))))) ind := by
  rw [fix, via_map, show Prog.via _ (Hop.reads _) = _ from fix_reads g _]
  refine (mean_pure ..).trans_le ((ind_mono fun ⟨hb, apart⟩ => ⟨hb, ?_⟩).trans (Eq.ge (mean_pure ..)))
  rintro ⟨x, hx, y, hy, e₁, e₂, ne, e₃⟩
  have m (x) (hx : x ∈ logOf g l) : (⟨cell x, g (cell x)⟩ : (z : _) × Two Links.Public.Ans (Tools.Secret.Ans Λ) z) ∈
      ((logOf g l).map cell).map fun z => ⟨z, g z⟩ := List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩
  have := apart _ (m x hx) _ (m y hy)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
  exact ne (congrArg (·.2.2) (Sum.inr.inj (Sum.inl.inj (this (congrArg some (Prod.ext e₁ (Prod.ext e₂ e₃)))))))
variable {A} in
attribute [local irreducible] Game.chance Law.Calls Gains.Bounds win Env.Pr in
theorem clashes {q d k M : ℕ} (acts : Acts onG q d k fun _ : Unit => quiet (logged A)) (s : Law.Calls orders (A ()) M) :
    (Links.Joins.wire Λ T N C loads F).chance N C A ≤ (win (store Λ N C) (watched A) (.init Λ, fun _ => none)).toReal +
      (Gains.quantum q d k).collide 1 (256 * M) (1 / 2 ^ 512) := by
  obtain ⟨B, same, bounds⟩ := (acts_back acts).gains
  have vows := same_calls (same ()) (quiet_eq (logged A) ▸ calls_quiet _ (few_vows s))
  have a := ((((Hop.collides _ _ _ _ (game Λ N C) Late.onSteps isG B).2 _ 1 (256 * M) profile bounds).1 _ print _ (by positivity)
    spread).2 (cells (128 * M))
    fun _ => Hop.Pass.mine_mono (own _ _ (B ()) vows _) (by omega)).2
  have law' {k : Prop × Log → Steps Λ Prop} : win (store Λ N C) (B () >>= k) (.init Λ, fun _ => none) =
      win (store Λ N C) (back (quiet (logged A)) >>= k) (.init Λ, fun _ => none) := by
    unfold win; rw [(Prog.Same.left (same ()) k) _ _ _]
  have turn (E : Prop × Log → Prog (Prim Λ) (Prim.Ans Λ) Prop) : win (store Λ N C) (B () >>= fun r => back (E r)) (.init Λ, fun _ => none) =
      win (store Λ N C) (logged A >>= fun r => back (E r)) (.init Λ, fun _ => none) := by
    rw [law', ← store_quiet (logged A >>= _), quiet_eq, quiet_eq, quiet_bind, back, back, via_bind]; rfl
  replace a := ((game_chance (B ())).symm.trans_le a).trans_eq (congrArg (· + _) ((ending_chance _ (B ())).trans (congrArg _ (turn _))))
  have one := (plain_chance A).trans_le ((plain_le A).trans_eq (win_seen A (k := fun r => back (pure r.1)) fun _ _ => rfl).symm)
  refine (one.trans_eq (congrArg _ (turn fun r => pure r.1).symm)).trans (a.trans (add_le_add_left ?_ _))
  have cut : (logged A >>= fun a => back (retest (a.1, a.2.take (128 * M)))).Same (logged A >>= fun a => back (retest a)) :=
    same_on (short_log s) fun a l => by rw [List.take_of_length_le l]
  have e : win (store Λ N C) (logged A >>= fun a => back (retest (a.1, a.2.take (128 * M)))) (.init Λ, fun _ => none) =
      win (store Λ N C) (logged A >>= fun a => back (retest a)) (.init Λ, fun _ => none) := by unfold win; rw [cut]
  rw [e, win_seen A serve_retest]
  exact (seen_mono A fun g b l => retest_le g b l).trans_eq
    (win_seen A (k := fun r => pure (r.1 ∧ ¬ Late.Clash r.2)) (f := fun r => pure (r.1 ∧ ¬ Late.Clash r.2)) fun _ _ => rfl).symm
end Graupel.Keygen.Quantum.Joins.Clash
