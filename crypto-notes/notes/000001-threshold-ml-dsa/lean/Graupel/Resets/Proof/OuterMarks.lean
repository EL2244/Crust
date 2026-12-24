import Common.Hops.Main
import Graupel.Proof.Top.NumCostsPrf
import Graupel.Proof.Top.OutCoins
import Graupel.Proof.Top.OutMu
import Graupel.Resets.Proof.OuterBase
/-! # Graupel under copies: collisions of the hash, two messages with one μ, and two openers for one commitment -/
noncomputable section
namespace Graupel.Resets.Upper
open Classical Finset Function Common Common.Hop Graupel.Proof
open Common (Game Gains avg onSide Nothing)
open Graupel.Proof.Text (map_twice map_then then_map leaves_via leaves_then lazy_of_fixed)
open Graupel.Proof.Whole (costs_call costs_map costs_then costs_add costs_ite costs_serve)
open Graupel.Out (play_le listing_via cell tabled)
open Graupel.Out.Mu (watch marks head take_head spends_more fst_logger ptH)
open Graupel.Falls.Mirror (pure_le odds_run leaves_fixed)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) {α : Type}

/-! ## Collisions of the hash -/
theorem noting_hashed (p x) (u : Notes E) :
    (fun r => (r.1, r.2.hashed)) <$> noting F C p x u = listing F C ora tabled p x u.hashed := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | ⟨_, _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;>
    exact map_twice ..
theorem found {l : List (HashInput E)} (h : ¬ Apart F l) : ∃ p ∈ (l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2,
    p.1 ≠ p.2 ∧ F.hash p.1 = F.hash p.2 := by
  simp only [Apart, not_forall] at h
  obtain ⟨a, ha, b, hb, hit, ne⟩ := h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
    ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
  exact ⟨p, hp, of_decide_eq_true (List.find?_some
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩
theorem collision_le (A : Adversary E) :
    (event F T N C k fun r => ¬ Apart F r.1.2.notes.hashed).chance A ≤ advCollision F T N C A := by
  have a : raise ((toCollision F T N C).first ()) = (fun y => (y.1, y.2, [])) <$> opening F T N C ora :=
    (raise_map ..).trans (congrArg _ (opening_via ..))
  have b : (fun x s => raise ((toCollision F T N C).host x s)) = hosting C ora (listing F C ora tabled) := funext₂ fun _ _ =>
    (hosting_via ..).trans (congrArg (hosting C ora · _ _) (funext₃ fun _ _ _ => listing_via ..))
  rw [advCollision, collision]
  erw [odds_run, a, b, event, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  refine play_le g (fun (s : Real E) (t : World E × List (HashInput E)) => t = (s.world, s.notes.hashed))
    (fun G G' le => ?_) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · rw [first, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · rw [e, host_avg, ← hosting_onto C ora (noting F C) (·.hashed) (noting_hashed F C) x s.world s.notes, fixed_map, avg_map]
    exact avg_le_avg fun r _ => le _ _ _ rfl
  · cases e
    exact event_state F C k g a s _ _ fun r e _ h => found F (by simpa only [e] using h)

/-! ## Counts of the game's own oracle calls -/
/-- An oracle call weighs 1, and a call of a random function nothing. -/
def rate : Cell → ℕ | .inl _ => 1 | .inr _ => 0
theorem costs_ora (z : Oracle) : Whole.Costs rate (ora z) 1 := costs_call _ le_rfl
theorem rated_code (x : Move) (w : World E) : Rated 1 0 (code C x w) 8960 := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact costs_then (rated_oracle z) (by decide)
  · refine costs_ite (fun _ => costs_pure) (costs_map ?_)
    unfold begin
    exact costs_ite (fun _ => Whole.Costs.mono (costs_add (rated_hash _) fun _ => costs_add (rated_coins ..) fun _ =>
      costs_add (m := 0) (rated_oracle _) fun _ => costs_pure) (by decide)) costs_pure
  · exact costs_pure
  · simp only [code]
    cases w.procs[p]? with
    | none => exact costs_pure
    | some q => exact costs_ite (fun _ => costs_map (rated_step ..)) costs_pure
theorem costs_noting (p : Secrets) (x : Call E) (n) : Whole.Costs rate (noting F C p x n) (callRate 1 0 x) := by
  rcases x with z | x | ⟨j, x⟩
  exacts [costs_map (costs_ora z), trivial, costs_map (costs_ite (fun _ => costs_pure) (costs_call (Sum.inr _) le_rfl))]
theorem costs_host (x : Move) (s : Real E) (hx : ¬ x.isOracle) : Whole.Costs rate (host F C x s) 8960 := by
  rw [host_eq, hosting_code C _ _ x hx]
  exact costs_map (costs_map (costs_serve (costs_noting F C _) (rated_code C x _) _))
theorem leaves_host (x : Move) (s : Real E) : Leaves (fun y => y.2.msgs.length ≤ s.msgs.length + 1) (host F C x s) := by
  rw [host_eq]
  refine leaves_map _ fun _ => ?_
  show (listed x s.msgs).length ≤ _
  unfold listed; split
  exacts [le_rfl, Nat.le_succ _]
theorem costs_mu (pk m) : Whole.Costs rate (mu pk m) 2 :=
  costs_add (n := 1) (m := 1) (costs_ora _) fun _ => costs_add (n := 1) (m := 0) (costs_ora _) fun _ => costs_pure
theorem costs_mus (pk) : ∀ L : List Bytes, Whole.Costs rate (L.mapM (mu pk)) (2 * L.length)
  | [] => costs_pure
  | m :: L => by
    rw [List.mapM_cons]
    exact Whole.costs_le (costs_mu ..) (fun _ => costs_add (m := 0) (costs_mus pk L) fun _ => costs_pure)
      (by simp only [List.length_cons]; omega)
theorem costs_closing (f s) : Whole.Costs rate (closing F C k f s) (2 * s.msgs.length + 6) :=
  Whole.costs_le (n := 4) ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ =>
    ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩ (fun _ => Whole.costs_le (costs_mu ..) (fun _ => costs_add (m := 0) (costs_mus ..)
      fun _ => costs_pure) le_rfl) (by have := List.length_filter_le (· ≠ f.1) s.msgs; omega)
theorem leaves_first : Leaves (fun y => y.2.notes = ⟨[], [], []⟩ ∧ y.2.msgs = []) (first F T N C) := leaves_map _ fun _ => ⟨rfl, rfl⟩
variable {look : Cell → Bool} (hl : ∀ c, (look c).toNat ≤ rate c)
include hl
theorem calls_lower {p : Prog Cell Cell.Ans α} {n : ℕ} (u : Whole.Costs rate p n) : Law.Calls (onSide look) (lower p) n :=
  (one_mul n) ▸ calls_via (u.calls hl) fun _ => calls_call _ (one_mul _).ge
theorem calls_first : Law.Calls (onSide look) (lower (first F T N C)) 3 := by
  have := calls_lower hl (costs_opening F T N C costs_ora)
  simp only [lower, first, opening, Graupel.opening, Hop.via_map, Law.calls_map] at this ⊢
  exact this
theorem budget (P) (M : ℕ) : (event F T N C k P).Budget Move.isOracle (onSide look)
    (fun s m => 9000 * m + 2 * s.msgs.length + 6) M (2 ^ 15 * (M + 2)) where
  first _ := spends_more (calls_first F T N C hl)
    (leaves_via (leaves_first F T N C) _) (by omega) fun y r h e => by rw [h.2, List.length_nil]; omega
  host x s m hx := spends_more (calls_lower hl (costs_host F C x s (by simpa using hx))) (leaves_via (leaves_host F C x s) _)
    (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower hl (costs_map (costs_closing F C k a s))) (by omega)
omit hl
theorem profile (P) : (event F T N C k P).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩

/-! ## An event that needs two equal marks among these calls -/
theorem noDraw_mu (pk m) : NoDraw (mu pk m) := fun _ _ => trivial
theorem noDraw_mus (pk) : ∀ L : List Bytes, NoDraw (L.mapM (mu pk))
  | [] => noDraw_pure _
  | m :: L => by
    rw [List.mapM_cons]
    exact noDraw_bind (noDraw_mu pk m) fun _ => noDraw_bind (noDraw_mus pk L) fun _ => noDraw_pure _
theorem noDraw_closing (f s) : NoDraw (closing F C k f s) :=
  noDraw_bind (fun _ _ _ _ => trivial) fun _ => noDraw_bind (noDraw_mu _ _) fun _ => noDraw_bind (noDraw_mus ..) fun _ => noDraw_pure _
/-- A game against the same game with a log, along an invariant of the state and the log. -/
theorem le_logged {I Q Z σ : Type} {R : Q → Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} (o : Q → Bool) (w : Z → Bool)
    (fin : Hop.Seen V → Prop) (Inv : σ → Hop.Seen V → Prop) (start : Leaves (fun r => Inv r.1.2 r.2) (f.serve (logger w) []))
    (ask : ∀ x s t, o x → Inv s t → Leaves (fun r => Inv r.2 t) (h x s))
    (keep : ∀ x s t, ¬ o x → Inv s t → Leaves (fun r => Inv r.1.2 r.2) ((h x s).serve (logger w) t))
    (stop : ∀ g a s t, Inv s t → NoDraw (l a s) ∧ (Hop.eval g (l a s) = true → fin (((asked g (l a s)).filter w).map (fun z => ⟨z, g z⟩) ++ t)))
    (A : I → Prog Q R α) : (Game.on ν f h l).chance A ≤ ((Game.on ν f h l).logged o w fun _ _ t => fin t).chance A := by
  refine le_of_le_of_eq ?_ ((Out.Mu.logged_chance ν f h l o w _ A).trans (chance_on ..).symm).symm
  refine on_le ν (fun _ s (t : σ × Hop.Seen V) => s = t.1 ∧ Inv s t.2) (fun g G G' le => ?_)
    (fun g x s t G G' e le => ?_) (fun g a s t e => ?_) A
  · conv_lhs => rw [← fst_logger w f []]
    rw [fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun y m => le _ _ _ ⟨rfl, leaves_fixed g start y m⟩
  · obtain ⟨rfl, i⟩ := e
    split_ifs with hx
    · rw [fixed_map, avg_map]
      exact avg_le_avg fun y m => le _ _ _ ⟨rfl, leaves_fixed g (ask x _ _ hx i) y m⟩
    · conv_lhs => rw [← fst_logger w (h x t.1) t.2]
      rw [fixed_map, fixed_map, avg_map, avg_map]
      exact avg_le_avg fun y m => le _ _ _ ⟨rfl, leaves_fixed g (keep x _ _ hx i) y m⟩
  · obtain ⟨rfl, i⟩ := e
    obtain ⟨nd, u⟩ := stop g a _ _ i
    rw [fixed_map, fixed_eval g nd, fixed_eval g (noDraw_serve (r := logger w) nd (fun _ _ => fun _ => trivial) t.2),
      PMF.pure_map, eval_logger g w]
    exact (congrArg (PMF.pure · true) (Bool.decide_eq_true ..).symm).trans_le (pure_le (i := inferInstance) u)
set_option exponentiation.threshold 600 in
include hl in
theorem marked_le {D : Type} (mark : (z : Cell) → z.Ans → D) (P : Read E → Prop) (Inv : Notes E → Hop.Seen Cell.Ans → Prop)
    (spread : Spread (event F T N C k P) look mark (1 / 2 ^ 512)) (start : ∀ l, Inv ⟨[], [], []⟩ l)
    (keep : ∀ p x n l, Inv n l → Leaves (fun r => Inv r.1.2 r.2) ((noting F C p x n).serve (logger look) l))
    (fin : ∀ g f s l, Inv s.notes l → P (Hop.eval g (closing F C k f s)) →
      ¬ Hop.Apart mark (((asked g (closing F C k f s)).filter look).map (fun z => ⟨z, g z⟩) ++ l))
    (A : Adversary E) (q M : ℕ) (b : Bounded A q M) : let n : ℝ := q + 2 ^ 15 * (M + 2)
    (event F T N C k P).chance A ≤ n * (n - 1) / 2 / 2 ^ 512 := by
  intro n
  have := (((collides _ _ _ _ (event F T N C k P) Move.isOracle look A).2 (.counted q) 1 (2 ^ 15 * (M + 2)) (profile F T N C k P)
    ((meets _ _ _ _ _).1 A q fun x => (b x).1)).1 _ mark (1 / 2 ^ 512) (by positivity) spread).1
    ((owns _ _ _ _ _ _ _ _ (event F T N C k P) Move.isOracle (onSide look) A M fun x => (b x).2).2.1 _ _ (budget F T N C k hl P M))
  refine (le_trans ?_ this).trans_eq (by simp only [Gains.counted, n]; push_cast; ring)
  refine le_logged Cell.dist Move.isOracle look _ (fun s l => Inv s.notes l) ?_ (fun x s l hx i => ?_) (fun x s l hx i => ?_)
    (fun g f s l i => ⟨noDraw_map _ (noDraw_closing F C k f s), fun h => ?_⟩) A
  · exact Out.leaves_mono (Text.leaves_serve (leaves_first F T N C) _ _) fun r h => h.1 ▸ start _
  · cases x <;> first | exact fun _ => i | cases hx
  · rw [host_eq, hosting_code C _ _ x hx, map_twice, Text.serve_map]
    exact leaves_then (leaves_nested Inv (keep _) _ _ _ i) fun _ h => h
  · rw [eval_map, decide_eq_true_eq] at h
    rw [asked_map]
    exact fin g f s l i h

/-! ## Two messages with one μ -/
theorem asked_mu (g) (pk : PK) (m) : ptH (take 64 (g (ptH pk.encode)) ++ m) ∈ asked g (mu pk m) := by
  show _ ∈ [ptH (take 64 (g (ptH pk.encode)) ++ m)] ++ ([ptH pk.encode] ++ [])
  simp
theorem eval_mu (g) (pk : PK) (m) : Hop.eval g (mu pk m) = take 64 (g (ptH (take 64 (g (ptH pk.encode)) ++ m))) := rfl
theorem eval_mus (g) (pk : PK) : ∀ L : List Bytes, Hop.eval g (L.mapM (mu pk)) = L.map (fun m => Hop.eval g (mu pk m)) ∧
    ∀ m ∈ L, ptH (take 64 (g (ptH pk.encode)) ++ m) ∈ asked g (L.mapM (mu pk))
  | [] => ⟨rfl, fun _ h => nomatch h⟩
  | m :: L => by
    obtain ⟨ev, pt⟩ := eval_mus g pk L
    rw [List.mapM_cons]
    refine ⟨by simp only [eval_bind, eval_pure, ev, List.map_cons], fun m' hm => ?_⟩
    simp only [asked_bind, asked_pure, List.nil_append, List.mem_append]
    rcases List.mem_cons.1 hm with rfl | hm
    exacts [.inr (asked_mu ..), .inl (pt m' hm)]
/-- If another message has the same μ, two points that were read have one mark. -/
theorem twin_hit (g) (pk : PK) (own : Bytes) (msgs : List Bytes) {L : List Cell} (l) (a : asked g (mu pk own) ⊆ L)
    (b : asked g ((msgs.filter (· ≠ own)).mapM (mu pk)) ⊆ L)
    (h : Hop.eval g (mu pk own) ∈ Hop.eval g ((msgs.filter (· ≠ own)).mapM (mu pk))) :
    ¬ Hop.Apart marks ((L.filter watch).map (fun z => ⟨z, g z⟩) ++ l) := fun apart => by
  obtain ⟨ev, pt⟩ := eval_mus g pk (msgs.filter (· ≠ own))
  rw [ev] at h
  obtain ⟨m, hm, e⟩ := List.mem_map.1 h
  have two {o o' : Common.Out} (h : take 64 o = take 64 o') : head o = head o' :=
    List.ofFn_injective ((take_head o).symm.trans (h.trans (take_head o')))
  rw [eval_mu, eval_mu] at e
  have mem (y) (hy : ptH y ∈ L) : (⟨ptH y, g _⟩ : (z : Cell) × z.Ans) ∈ (L.filter watch).map (fun z => ⟨z, g z⟩) ++ l :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)
  have eq := apart _ (mem _ (b (pt m hm))) _ (mem _ (a (asked_mu g _ own))) (two e)
  simp only [ptH, Sum.inl.injEq, Oracle.H.injEq, List.append_cancel_left_eq] at eq
  exact of_decide_eq_true (List.mem_filter.1 hm).2 eq
theorem twin_le (A : Adversary E) (q M : ℕ) (b : Bounded A q M) : let n : ℝ := q + 2 ^ 15 * (M + 2)
    (event F T N C k fun r => r.2.2.1 ∈ r.2.2.2).chance A ≤ n * (n - 1) / 2 / 2 ^ 512 := by
  refine marked_le F T N C k (look := watch) (by rintro (z | _); exacts [Bool.toNat_le _, le_rfl]) marks _ (fun _ _ => True)
    (Out.Mu.spread F T N .opened C) (fun _ => trivial) (fun _ _ _ _ _ => leaves_true _) (fun g f s l _ h => ?_) A q M b
  simp only [closing, eval_bind, eval_pure] at h
  refine twin_hit g s.world.table.pk f.1 s.msgs l (fun z m => ?_) (fun z m => ?_) h <;>
    simp only [closing, asked_bind, List.mem_append]
  exacts [.inl (.inr m), .inl (.inl (.inr m))]

/-! ## Two openers for one commitment -/
/-- The calls of the coin's commitment oracle, marked by the task, the party and the commitment. -/
def seals : Cell → Bool | .inl (.coinCommit ..) => true | _ => false
def stems : (z : Cell) → z.Ans → Digest × Party × Digest | .inl (.coinCommit tid j _), y => (tid, j, y.1) | _, _ => 0
theorem spread_stems (P) : Spread (event F T N C k P) seals stems (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with ((_ | _ | _ | _ | ⟨tid, j, o⟩ | _ | _ | _ | _ | _ | _ | _) | _) <;> try cases h
  have law : (unif (Digest × Digest)).map Prod.fst = unif Digest :=
    (Reprogram.unif_prod fun u : Digest × Digest => PMF.pure u.1).trans (by simp only [PMF.bind_const, PMF.bind_pure])
  refine le_trans (b := (unif (Digest × Digest)).toOuterMeasure (Prod.fst ⁻¹' {(stems z' y').2.2}))
    (MeasureTheory.OuterMeasure.mono _ fun y e => congrArg (fun u : Digest × Party × Digest => u.2.2) e) ?_
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
/-- Each noted commitment is in the log. -/
def Logged (n : Notes E) (l : Hop.Seen Cell.Ans) : Prop :=
  ∀ a ∈ n.sealed, ∃ y : Digest × Digest, y.1 = a.2 ∧ (⟨.inl (.coinCommit a.1.1 a.1.2.1 a.1.2.2), y⟩ : (z : Cell) × z.Ans) ∈ l
theorem Logged.keep (p x) (n : Notes E) (l) (i : Logged n l) :
    Leaves (fun r => Logged r.1.2 r.2) ((noting F C p x n).serve (logger seals) l) := by
  rcases x with (_ | _ | _ | _ | ⟨tid, j, o⟩ | _ | _ | _ | _ | _ | _ | _) | _ | ⟨j, x⟩ <;> try first | exact i | exact fun _ => i
  · intro y a m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨y, rfl, List.mem_cons_self⟩
    · exact (i a m).imp fun _ h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩
  · have same (y) : (n.after (.prf j x) y).sealed = n.sealed := by
      rcases x with _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
    simp only [noting, answers, keyed]
    split_ifs
    · exact fun a m => i a (same _ ▸ m)
    · exact fun y a m => i a (same _ ▸ m)
theorem Logged.binding {n : Notes E} {l} (i : Logged n l) {l'} (apart : Hop.Apart stems (l' ++ l)) : n.Binding :=
  fun a ha b hb e e' e'' => by
  obtain ⟨y, u, m⟩ := i a ha
  obtain ⟨y', u', m'⟩ := i b hb
  have eq := apart _ (List.mem_append_right _ m) _ (List.mem_append_right _ m')
    (show (a.1.1, a.1.2.1, y.1) = (b.1.1, b.1.2.1, y'.1) by rw [e, e', u, u', e''])
  simp only [Sum.inl.injEq, Oracle.coinCommit.injEq] at eq
  exact eq.2.2
theorem binding_le (A : Adversary E) (q M : ℕ) (b : Bounded A q M) : let n : ℝ := q + 2 ^ 15 * (M + 2)
    (event F T N C k fun r => ¬ r.1.2.notes.Binding).chance A ≤ n * (n - 1) / 2 / 2 ^ 512 :=
  marked_le F T N C k (look := seals) (by rintro (z | _); exacts [Bool.toNat_le _, le_rfl]) stems _ Logged
    (spread_stems F T N C k _) (fun _ => nofun) (Logged.keep F C)
    (fun g f s l i h apart => h (by simpa only [closing, eval_bind, eval_pure] using i.binding apart)) A q M b
end Graupel.Resets.Upper
