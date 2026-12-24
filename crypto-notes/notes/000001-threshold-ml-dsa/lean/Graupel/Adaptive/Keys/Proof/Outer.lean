import Graupel.Adaptive.Keys.Proof.Clear
import Graupel.Adaptive.Keys.Proof.MirrorPlan
import Graupel.Adaptive.Whole.Proof.MirrorOuter
/-! # After influenced keys: collisions of the hash, repeated strings and two messages with one μ -/
noncomputable section
namespace Graupel.Adaptive.After.Mirror
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Gains avg avg_pure onSide)
open Common.Hop.Made (rest_zero)
open Graupel.Falls.Mirror (Real Read New closing begin begun watch marks pure_le leaves_fixed leaves_fmap calls_lower)
open Graupel.Proof.Text (map_twice then_map map_then then_assoc lazy_of_fixed leaves_via)
open Graupel.Out (play_le)
open Graupel.Out.Mu (spends_more)
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)
attribute [local irreducible] Tamper.Short

/-! ## The game with its lists in one state -/
/-- Whether the choice and the change were made, the keys, and the state with its lists. -/
structure Now where (chosen changed : Bool) (κ : Keys) (s : Real F T N)
def serving : (x : Call S F T N) → Now F T N → Prog Query Query.Ans (Reply S F T N x × Now F T N)
  | .inl (.inl x), ⟨a, true, κ, s⟩ => (fun r => (r.1, ⟨a, true, κ, r.2⟩)) <$> host F T N κ x s
  | .inl (.inl x), ⟨a, false, κ, s⟩ => (fun r => (r.1, ⟨a, false, κ, { s with g := r.2 }⟩)) <$> early F T N x s.g
  | .inl (.inr d), ⟨true, false, κ, s⟩ => pure ((), ⟨true, true, d.moved κ, { s with g := changed F T N d κ s.g }⟩)
  | .inl (.inr _), u => pure ((), u)
  | .inr c, ⟨false, b, κ, s⟩ => (fun y => (some y.1, ⟨true, b, withParts κ y, s⟩)) <$> sample (S.draw c κ)
  | .inr _, u => pure (none, u)
def starting : Prog Query Query.Ans (Given E × Now F T N) := (fun y => (y.1, ⟨false, false, y.2.1, begin F T N y.2.2⟩)) <$> opening F T N
/-- The game whose verdict is the event P. -/
def event (P : Now F T N × Read F T N → Prop) : Game (Given E) (Reply S F T N) (Forgery types) :=
  .on Query.law (starting F T N) (serving S F T N) fun f u => (fun r => decide (P (u, r))) <$> closing F T N f u.s
/-- The host differs from that of the unaltered game in the record alone. -/
theorem host_eq (κ x) (s : Real F T N) : host F T N κ x s = (fun r => (r.1, { r.2 with
    entries := entries F T N Opens κ s.g x r.1 ++ s.entries })) <$> Falls.Mirror.host F T N x s := by
  unfold host Falls.Mirror.host; rw [map_twice]
/-- Before the change, a move adds at most one event, which begins no block. -/
theorem early_leaves (x) (g : Config (scheme F T N)) : Leaves (fun r => blocks F T N r.2.log = blocks F T N g.log ∧
    r.2.log.events.length ≤ g.log.events.length + 1) (early F T N x g) := by
  rcases x with z | _ | i | ⟨_, x⟩
  · exact fun _ => ⟨rfl, Nat.le_succ _⟩
  · exact ⟨rfl, Nat.le_succ _⟩
  · simp only [early, Model.answer]; split_ifs
    exacts [⟨Nat.zero_add _, le_rfl⟩, ⟨rfl, Nat.le_succ _⟩]
  · exact x.elim
theorem opening_leaves : Leaves (fun y => y.2.2.log.events = []) (opening F T N) := leaves_map _ fun _ => rfl
theorem opening_calls : Law.Calls watch (opening F T N) 0 := by
  have deal : Law.Calls Out.Mu.isHO (Tamper.dealer F T N) 0 := Out.Mu.calls_deal F T N
  refine Law.calls_map.2 ((mul_zero 1) ▸ calls_via (c := Out.Mu.isHO) deal fun z => ?_)
  exact calls_call _ (le_of_eq (by cases z <;> rfl))
variable {S} (A : Adversary S F T N)
theorem chance_play (new) : chance S F T N Opens new A = (lazy Query.law (play
    ((fun y => (y.1, (⟨false, false, y.2.1, y.2.2, []⟩ : Play F T N))) <$> opening F T N) (answer S F T N Opens)
    (fun f s => (fun b => @decide (s.changed ∧ Short s.κ ∧ b) (propDecidable _)) <$> (model F T N).forged 4 (new s.record) f s.g) A)
    (fun _ => none) true).toReal := by
  rw [chance, Falls.Mirror.pr_eq]
  simp only [play, then_map, map_then, map_twice]
attribute [local irreducible] opening
theorem opening_le {σ τ : Type} (s : Keys × Config (scheme F T N) → σ) (t : Keys × Config (scheme F T N) → τ) (g) (Rel : σ → τ → Prop)
    (h : ∀ c, Rel (s c) (t c)) (G G') (le : ∀ i s t, Rel s t → G (i, s) ≤ G' (i, t)) :
    avg (fixed g ((fun y => (y.1, s y.2)) <$> opening F T N)) G ≤ avg (fixed g ((fun y => (y.1, t y.2)) <$> opening F T N)) G' := by
  rw [fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ (h _)
theorem forging_le : forging S F T N rel A ≤
    (event S F T N fun r => r.1.changed ∧ Short r.1.κ ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1).chance A := by
  have all (new) (h : ∀ (s : Real F T N) f, new s.entries s.g.log f → New F T N rel s f) : chance S F T N Opens new A ≤
      (event S F T N fun r => r.1.changed ∧ Short r.1.κ ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1).chance A := by
    refine (chance_play F T N A new).trans_le (le_of_le_of_eq ?_ (chance_on ..).symm)
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
    refine play_le g (fun (s : Play F T N) (u : Now F T N) => s = ⟨u.chosen, u.changed, u.κ, u.s.g, u.s.entries⟩)
      (opening_le F T N (fun y => ⟨false, false, y.1, y.2, []⟩) (fun y => ⟨false, false, y.1, begin F T N y.2⟩) g _ fun _ => rfl) ?_ ?_ A
    · rintro ((x | d) | c) _ ⟨a, b, κ, s⟩ G G' rfl le
      · cases b
        · erw [answer_early, serving, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun r _ => le _ _ _ rfl
        · erw [answer_late, serving, fixed_map, fixed_map, avg_map, avg_map, ← Falls.Mirror.hosting_fst F T N g x s.g s.hashed, host,
            fixed_map, avg_map, avg_map]
          exact avg_le_avg fun r _ => le _ _ _ rfl
      · cases a <;> cases b <;> exact (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))
      · cases a
        · exact (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ =>
            (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))) (avg_bind ..).symm)
        · exact (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))
    · rintro f _ u rfl
      simp only [Model.forged, closing, then_map, fixed_bind, bind_true]
      exact avg_le_avg fun b _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => (avg_const ..).ge.trans
        (avg_le_avg fun _ _ => pure_le fun c => ⟨c.1, c.2.1, c.2.2.1, h _ _ c.2.2.2⟩))
  cases rel
  · exact (chance_blind F T N (fun _ _ _ _ _ => True) Opens (Unsigned F T N .opened) A).trans_le
      (all (fun _ => Unsigned F T N .opened) fun _ _ h => h)
  · exact all (fun l w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f) fun _ _ h => h

/-! ## The same run on the layers in three stages -/
/-- The state of a layer in three stages that goes with u, where f gives the last stage. -/
inductive Stage {σ : Type} (f : Keys → Real F T N → Bool × σ) : Now F T N → Bool × Keys × Config (scheme F T N) ⊕ Bool × σ → Prop
  | before (a κ g) : Stage f ⟨a, false, κ, begin F T N g⟩ (.inl (a, κ, g))
  | after (κ s) : Stage f ⟨true, true, κ, s⟩ (.inr (f κ s))
section
variable {σ α : Type} (f : Keys → Real F T N → Bool × σ)
  (late : (x : Move (scheme F T N)) → σ → Prog (Empty ⊕ Query) (Two Nothing Query.Ans) (x.Reply × σ))
  (last : Forgery types → σ → Prog (Empty ⊕ Query) (Two Nothing Query.Ans) α) (lost : α)
variable (S) in
def layer : Layer (Given E) (Reply S F T N) (Forgery types) Unit Nothing α :=
  staged Query.law late last lost (fun _ => lower (opening F T N)) (fun x s => lower ((fun r => (r.1, s.1, r.2)) <$> early F T N x s.2))
    (fun c s => (fun y => (y.1, withParts s.1 y, s.2)) <$> sample (S.draw c s.1))
    fun (d : Change) s => pure (f (d.moved s.1) (begin F T N (changed F T N d s.1 s.2)))
theorem stage_le (g) (φ : α → Bool) (l : Forgery types → Now F T N → Prog Query Query.Ans Bool)
    (step : ∀ κ x s (G : x.Reply × Bool × σ → ℝ≥0∞), avg (fixed g (host F T N κ x s)) (fun r => G (r.1, f κ r.2)) =
      avg (fixed g (raise (late x (f κ s).2))) fun r => G (r.1, (f κ s).1, r.2))
    (fin : ∀ a u t, Stage F T N f u t → fixed g (l a u) true ≤ fixed g (φ <$> raise ((layer S F T N f late last lost).last a t)) true) :
    fixed g (play (starting F T N) (serving S F T N) l A) true ≤ fixed g (play (raise ((layer S F T N f late last lost).first ()))
      (fun x s => raise ((layer S F T N f late last lost).host x s)) (fun a s => φ <$> raise ((layer S F T N f late last lost).last a s)) A) true := by
  have first : raise ((layer S F T N f late last lost).first ()) = (fun y => (y.1, .inl (false, y.2))) <$> opening F T N :=
    (raise_map ..).trans (congrArg _ (raise_lower _))
  refine le_of_le_of_eq ?_ (congrArg (fun f => fixed g (play f _ _ A) true) first).symm
  refine play_le g (Stage F T N f) (opening_le F T N (fun y => ⟨false, false, y.1, begin F T N y.2⟩) (fun y => .inl (false, y)) g _
    fun _ => .before ..) ?_ fin A
  have now {β γ : Type} {a : β} {b : γ} {G G'} (h : G a ≤ G' b) : avg (fixed g (pure a)) G ≤ avg (fixed g (raise (pure b))) G' :=
    (avg_pure ..).trans_le (h.trans_eq (Eq.symm (avg_pure ..)))
  rintro x _ _ G G' (⟨a, κ, s⟩ | ⟨κ, s⟩) le
  · rcases x with (x | d) | c
    · refine le_of_le_of_eq ?_ (congrArg (avg · G') ((congrArg (fixed g) ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans
        ((fixed_map ..).trans (congrArg _ (fixed_map ..))))).symm
      erw [serving, fixed_map, avg_map, avg_map, avg_map]
      exact avg_le_avg fun r _ => le _ _ _ (.before ..)
    · cases a
      · exact now (le _ _ _ (.before ..))
      · exact now (le _ _ _ (.after ..))
    · cases a
      · exact (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => now (le _ _ _ (.before ..))) (avg_bind ..).symm)
      · exact now (le _ _ _ (.before ..))
  · rcases x with (x | d) | c
    · refine le_of_le_of_eq ?_ (congrArg (avg · G') ((congrArg (fixed g) (raise_map ..)).trans (fixed_map ..))).symm
      erw [serving, fixed_map, avg_map, avg_map]
      exact (avg_le_avg fun r _ => le _ _ _ (.after κ r.2)).trans_eq (step κ x s fun r => G' (r.1, .inr r.2))
    all_goals exact now (le _ _ _ (.after ..))
end
theorem collision_le : (event S F T N fun r => ¬ Graupel.Apart F r.2.1.2.hashed).chance A ≤ advCollision F T N A := by
  let L := Falls.toCollision F T N
  have e : toCollision S F T N = layer S F T N (fun _ s => (true, s.g, s.hashed)) L.host L.last none := rfl
  rw [advCollision, collision, e]
  refine (chance_on ..).trans_le (le_of_le_of_eq ?_ (Falls.Mirror.odds_run ..).symm)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => stage_le F T N A _ _ _ _ g _ _ (fun κ x s G => ?_) ?_)
  · rw [host, fixed_map, avg_map]; exact congrArg (avg · _) (congrArg _ (raise_lower _).symm)
  rintro a _ _ (⟨b, κ, s⟩ | ⟨κ, s⟩) <;> refine (Falls.Mirror.event_state F T N g (fun s => ¬ Graupel.Apart F s.hashed) a _ _).trans ?_
  · exact (pure_le (b := False) (j := instDecidableFalse) fun h => h fun _ m => nomatch m).trans (by simp)
  refine pure_le fun h => ?_
  simp only [Graupel.Apart, not_forall] at h
  obtain ⟨a, ha, b, hb, hit, ne⟩ := h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
    ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
  exact ⟨p, hp, of_decide_eq_true (List.find?_some
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩
theorem checked_le : (event S F T N fun r => (r.1.changed ∧ Short r.1.κ ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1) ∧
    Graupel.Apart F r.2.1.2.hashed ∧ r.2.1.2.strings.Nodup ∧ r.2.2.2.1 ∉ r.2.2.2.2).chance A ≤ (checked S F T N rel).chance A := by
  have e : checked S F T N rel = layer S F T N (fun κ s => (decide (Short κ), κ, s))
    (fun x s => lower ((fun r => (r.1, s.1, r.2)) <$> host F T N s.1 x s.2)) (fun f s => lower (Falls.Mirror.last F T N rel f s.2)) false := rfl
  rw [e]
  refine (chance_on ..).trans_le (le_of_le_of_eq ?_ (chance_eq ..).symm)
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed Query.law fun g => ?_))
  refine (stage_le F T N A _ _ _ _ g id _ (fun κ x s G => ?_) ?_).trans_eq (by simp only [id_map]; rfl)
  · exact Eq.symm ((congrArg (avg · _) ((congrArg (fixed g) (raise_lower _)).trans (fixed_map ..))).trans (avg_map ..))
  have zero (a) (s : Real F T N) (P : Read F T N → Prop) (h : ∀ r, ¬ P r) :
      fixed g ((fun r => @decide (P r) (propDecidable _)) <$> closing F T N a s) true = 0 := by
    simp only [h, decide_false, fixed_map, map_true]; simp [indB, avg]
  rintro a _ _ (⟨b, κ, s⟩ | ⟨κ, s⟩)
  · exact (zero _ _ _ fun _ h => nomatch h.1.1).trans_le zero_le
  by_cases ok : Short κ
  swap; · exact (zero _ _ _ fun _ h => ok h.1.2.1).trans_le zero_le
  rw [id_map, decide_eq_true ok]
  erw [raise_lower]
  simp only [closing, Falls.Mirror.last, Falls.Mirror.mu, then_map, fixed_bind, bind_true]
  exact avg_le_avg fun _ _ => avg_le_avg fun _ _ => avg_le_avg fun _ _ => pure_le fun h => ⟨h.1.2.2, h.2⟩

/-! ## Repeated strings -/
theorem owed_step {c : ℝ≥0∞} (hc : ∀ u, unif Seed u ≤ c) (g) (x) (u : Now F T N) :
    avg (fixed g (serving S F T N x u)) (fun r => Falls.Mirror.owed F T N c r.2.s) ≤ Falls.Mirror.owed F T N c u.s := by
  obtain ⟨a, b, κ, s⟩ := u
  rcases x with (x | d) | y
  · cases b
    · erw [serving, fixed_map, avg_map]
      refine (avg_le_avg fun r m => le_of_eq ?_).trans (avg_const ..).le
      simp only [comp_apply, Falls.Mirror.owed, begun, (leaves_fixed g (early_leaves F T N x s.g) r m).1]
    · erw [serving, host_eq, fixed_map, fixed_map, avg_map, avg_map]
      exact Falls.Mirror.owed_step F T N hc g x s
  · cases a <;> cases b <;> exact (avg_pure ..).le
  · cases a
    · exact (avg_bind ..).trans_le (le_trans (by exact avg_le_avg fun _ _ => (avg_pure ..).le) (avg_const ..).le)
    · exact (avg_pure ..).le
set_option exponentiation.threshold 400 in
theorem strings_le : (event S F T N fun r => ¬ r.2.1.2.strings.Nodup).chance A ≤ 1 / 2 ^ 257 := by
  have hc (u : Seed) : unif Seed u ≤ .ofReal (1 / 2 ^ 384) := by
    rw [PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  refine (chance_on ..).trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) ((lazy_le Query.law _ (pure false) (pure false) 0
    (.ofReal (1 / 2 ^ 257)) fun g => le_add_left ?_).trans (by simp [lazy_pure])))
  refine ((fixes _ _ _ _ _ _ _ Query.law _ _ _ _).1 g).trans_le ?_
  rw [starting, fixed_map, avg_map]
  refine (avg_le_avg fun d m => ?_).trans (avg_const ..).le
  rw [comp_apply]
  refine (val_le_falls (fun u : Now F T N => Falls.Mirror.owed F T N (.ofReal (1 / 2 ^ 384)) u.s) (fun a u => ?_) (owed_step F T N hc g) _ _).trans ?_
  · refine (Falls.Mirror.event_state F T N g (fun s => ¬ s.strings.Nodup) a u.s _).trans ?_
    by_cases n : u.s.strings.Nodup
    · simp [n]
    · rw [Falls.Mirror.owed, if_neg n]; exact PMF.coe_le_one ..
  · have none : begun F T N (begin F T N d.2.2) = 0 := by
      show blocks F T N d.2.2.log = 0
      rw [blocks, leaves_fixed g (opening_leaves F T N) d m]; rfl
    rw [Falls.Mirror.owed, if_pos (by exact List.nodup_nil), if_pos (by exact ⟨Nat.zero_le _, none ▸ Nat.zero_le _⟩)]
    exact (rest_zero _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (by norm_num))

/-! ## Two messages with one μ -/
variable (S) in
abbrev twin := event S F T N fun r => r.2.2.2.1 ∈ r.2.2.2.2
theorem spread : Spread (twin S F T N) watch marks (1 / 2 ^ 512) := fun z z' y' h h' n => Falls.Mirror.spread F T N z z' y' h h' n
theorem twin_le : (twin S F T N).chance A ≤
    ((twin S F T N).logged (isOracle F T N) watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  rw [← (collides _ _ _ _ (twin S F T N) (isOracle F T N) watch A).1]
  refine on_le Query.law (fun _ s t => s = t) (fun g G G' le => avg_le_avg fun y _ => le _ _ _ rfl)
    (fun g x s t G G' e le => e ▸ avg_le_avg fun y _ => le _ _ _ rfl) (fun g f s t e => ?_) A
  cases e
  have e : raise ((twin S F T N).last f s.1) = _ := raise_lower _
  have nd := noDraw_serve (r := logger watch) (noDraw_map (fun r => @decide (r.2.2.1 ∈ r.2.2.2) (propDecidable _))
    (Falls.Mirror.noDraw_closing F T N f s.1.s)) (fun _ _ => fun _ => trivial) s.2
  erw [e, fixed_map, fixed_map, fixed_eval g nd, PMF.pure_map, PMF.pure_map, eval_logger g watch]
  refine pure_le fun h => ?_
  simp only [eval_map, asked_map, decide_eq_true_eq] at h ⊢
  exact Falls.Mirror.twin_marks F T N g f s.1.s s.2 h
theorem serving_calls (x : Call S F T N) (u : Now F T N) (hx : ¬ isOracle F T N x) : Law.Calls watch (serving S F T N x u) 1792 ∧
    Leaves (fun y => y.2.s.g.log.events.length ≤ u.s.g.log.events.length + 1) (serving S F T N x u) := by
  obtain ⟨a, b, κ, s⟩ := u
  rcases x with (x | d) | y
  · cases b
    · refine ⟨Law.calls_map.2 ?_, leaves_fmap (early_leaves F T N x s.g) fun _ h => h.2⟩
      rcases x with z | _ | i | ⟨_, x⟩
      exacts [(hx rfl).elim, trivial, trivial, x.elim]
    · have h := Falls.Mirror.host_calls F T N x s hx
      rw [serving, host_eq]
      exact ⟨Law.calls_map.2 (Law.calls_map.2 h.1), leaves_fmap (leaves_fmap h.2 fun _ => id) fun _ => id⟩
  · cases a <;> cases b <;> exact ⟨trivial, Nat.le_succ _⟩
  · cases a
    exacts [⟨fun _ _ => trivial, fun _ => Nat.le_succ _⟩, ⟨trivial, Nat.le_succ _⟩]
theorem starting_leaves : Leaves (fun y => y.2.s.g.log.events.length = 0) (starting F T N) :=
  leaves_fmap (opening_leaves F T N) fun _ h => congrArg List.length h
theorem budget (M : ℕ) : (twin S F T N).Budget (isOracle F T N) (onSide watch)
    (fun u m => 1800 * m + 2 * u.s.g.log.events.length + 6) M (2 ^ 15 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y : Given E × Now F T N => y.2.s.g.log.events.length = 0) 
    (calls_lower (Law.calls_map.2 (opening_calls F T N))) (leaves_via (starting_leaves F T N) _)
    (Nat.zero_le _) fun y r h e => by have : 2 ^ 15 * (M + 2) = 32768 * M + 65536 := (by ring); omega
  host x s m hx := spends_more (calls_lower (serving_calls F T N x s (by simpa using hx)).1)
    (leaves_via (serving_calls F T N x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (Law.calls_map.2 (Falls.Mirror.calls_closing F T N a s.s))) (by omega)
theorem profile : (twin S F T N).Profile (isOracle F T N) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) ⟨a, _ | _, κ, s⟩ hx <;> try cases hx
  all_goals exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩

/-! ## The join -/
theorem event_split {P P₁ P₂ : Now F T N × Read F T N → Prop} (h : ∀ r, P r → P₁ r ∨ P₂ r) :
    (event S F T N P).chance A ≤ (event S F T N P₁).chance A + (event S F T N P₂).chance A := by
  have e (P : Now F T N × Read F T N → Prop) : event S F T N P = { event S F T N fun _ => True with
      last := fun f (u : Now F T N) => (fun r => decide (P r)) <$> lower ((u, ·) <$> closing F T N f u.s) } := by
    unfold event Game.on; congr 1; funext f s
    refine Eq.trans (congrArg lower ?_) (Hop.via_map ..)
    rw [map_twice]
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (event S F T N fun _ => True) A _ (fun f (u : Now F T N) => lower ((u, ·) <$> closing F T N f u.s)) _ _ _
    fun r u => by simpa using h r (by simpa using u)
set_option exponentiation.threshold 600 in
theorem outer : Outer := fun S E F T N A q M _ _ _ b rel => by
  intro k
  have mu : (twin S F T N).chance A ≤ k * (k - 1) / 2 / 2 ^ 512 := by
    have := (((collides _ _ _ _ (twin S F T N) (isOracle F T N) watch A).2 (.counted q) 1 (2 ^ 15 * (M + 2)) (profile F T N)
      ((meets _ _ _ _ _).1 A q fun x => (b x).1)).1 _ marks (1 / 2 ^ 512) (by positivity) (spread F T N)).1
      ((owns _ _ _ _ _ _ _ _ (twin S F T N) (isOracle F T N) (onSide watch) A M fun x => (b x).2).2.1 _ _ (budget F T N M))
    refine ((twin_le F T N A).trans this).trans_eq ?_
    simp only [Gains.counted, k]; push_cast; ring
  have s₁ := event_split F T N A (P := fun r => r.1.changed ∧ Short r.1.κ ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1)
    (P₁ := fun r => (r.1.changed ∧ Short r.1.κ ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1) ∧
      Graupel.Apart F r.2.1.2.hashed ∧ r.2.1.2.strings.Nodup ∧ r.2.2.2.1 ∉ r.2.2.2.2)
    (P₂ := fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => by tauto
  have s₂ := event_split F T N A (P := fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => h
  have s₃ := event_split F T N A (P := fun r => ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => h
  have := checked_le F T N rel A
  have := forging_le F T N rel A
  have := collision_le F T N A
  have := strings_le F T N A
  unfold twin at mu
  linarith
end Graupel.Adaptive.After.Mirror
