import Common.Hops.Main
import Graupel.Moves.Proof.OuterBase
/-! # Across resharing under adaptive corruption: two messages with one μ -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (Game Gains avg avg_pure onSide)
open Graupel.Falls.Mirror (pure_le)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc serve_kept leaves_via leaves_then leaves_serve)
open Graupel.Out.Mu (head take_head calls_serveBy calls_step spends_more)
open Graupel.Tamper.Release (Test)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α : Type} (F : Prims E L kem.CT) (S : Source) (test : Test E)
attribute [local irreducible] Tamper.Short rings

/-- The calls of the hash of FIPS 204, and the first 64 bytes of their answers. -/
def watch : Query CT → Bool | .inl (.inl (.H _)) => true | _ => false
def marks : (z : Query CT) → z.Ans → (Fin 64 → Fin 256) | .inl (.inl (.H _)), v => head v | _, _ => 0
def mu (pk : PK) (m : Bytes) : Prog (Query CT) Query.Ans Bytes := digest (fun x => up (.inl (.H x))) pk m
/-- The forged message has the μ of another message. -/
abbrev twin := event F S test fun _ _ r => r.2.1 ∈ r.2.2
theorem spread : Spread (twin F S test) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with (((y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _) <;> try cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Proof.Text.map_first' (n := 64) (by decide)).trans Proof.Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head ⁻¹' {marks z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-! ## The last step -/
section
variable (G : (z : Query CT) → z.Ans) (pk : PK)
/-- The point at which μ is read. -/
def spot (m : Bytes) : Query CT := .inl (.inl (.H (take 64 (G (.inl (.inl (.H pk.encode)))) ++ m)))
theorem asked_mu (m) : spot G pk m ∈ asked G (mu pk m) := by
  show _ ∈ [spot G pk m] ++ ([.inl (.inl (.H pk.encode))] ++ [])
  simp
theorem mapM_mu : ∀ l : List Bytes, NoDraw (l.mapM (mu (CT := CT) pk)) ∧
    Hop.eval G (l.mapM (mu pk)) = l.map (fun m => Hop.eval G (mu pk m)) ∧ ∀ m ∈ l, spot G pk m ∈ asked G (l.mapM (mu pk))
  | [] => ⟨noDraw_pure _, rfl, fun _ h => nomatch h⟩
  | m :: l => by
    obtain ⟨nd, ev, pt⟩ := mapM_mu l
    rw [List.mapM_cons]
    refine ⟨noDraw_bind (fun _ _ => trivial) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, fun m' hm => ?_⟩
    · simp only [eval_bind, eval_pure, ev, List.map_cons]
    · simp only [asked_bind, asked_pure, List.nil_append, List.mem_append]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (asked_mu ..)
      · exact .inl (pt m' hm)
end
theorem reading_via (pk ms f) : (reading pk ms f).via (up (CT := CT)) = (accepts hashing 55 pk f.1 f.2).via up >>= fun ok =>
    mu pk f.1 >>= fun own => ms.mapM (mu pk) >>= fun os => pure (ok, own, os) := by
  have one (m) : (digest hashing pk m).via (up (CT := CT)) = mu pk m := rfl
  have all (l : List Bytes) : (l.mapM (digest hashing pk)).via (up (CT := CT)) = l.mapM (mu pk) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, ih, one, Hop.via_pure]
  simp only [reading, Hop.via_bind, one, all, Hop.via_pure]
theorem noDraw_reading (pk ms f) : NoDraw ((reading pk ms f).via (up (CT := CT))) := by
  rw [reading_via]
  exact noDraw_bind (fun _ _ _ _ => trivial) fun _ => noDraw_bind (fun _ _ => trivial) fun _ =>
    noDraw_bind (mapM_mu (fun z => (Query.law z).support_nonempty.some) _ _).1 fun _ => noDraw_pure _
theorem others_ne {w msg m} (h : m ∈ others F w msg) : m ≠ msg := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 h
  split at he
  · split_ifs at he with hm
    simp only [Option.some.injEq] at he
    exact he ▸ hm
  · cases he
theorem twin_marks (G : (z : Query CT) → z.Ans) {pk ms f} (ne : ∀ m ∈ ms, m ≠ f.1) (lg : Hop.Seen Query.Ans)
    (h : (Hop.eval G ((reading pk ms f).via up)).2.1 ∈ (Hop.eval G ((reading pk ms f).via up)).2.2) :
    ¬ Hop.Apart marks (((asked G ((reading pk ms f).via up)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg) := fun apart => by
  obtain ⟨-, ev, pt⟩ := mapM_mu G pk ms
  rw [reading_via] at h apart
  simp only [eval_bind, eval_pure, ev] at h
  obtain ⟨m, hm, e⟩ := List.mem_map.1 h
  have mem {l : List (Query CT)} (y) (hy : spot G pk y ∈ l) : (⟨spot G pk y, G _⟩ : (z : Query CT) × z.Ans) ∈
      (l.filter watch).map (fun z => ⟨z, G z⟩) ++ lg := List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)
  have eq := apart _ (mem m (by simp only [asked_bind, List.mem_append]; exact .inl (.inl (.inr (pt m hm))))) _
    (mem f.1 (by simp only [asked_bind, List.mem_append]; exact .inl (.inr (asked_mu ..))))
    (List.ofFn_injective ((take_head _).symm.trans (e.trans (take_head _))))
  simp only [spot, Sum.inl.injEq, Oracle.H.injEq, List.append_cancel_left_eq] at eq
  exact ne m hm eq
variable {S} in
theorem twin_logged (A : Adversary F S) : (twin F S test).chance A ≤
    ((twin F S test).logged (isOracle F) watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  rw [← (collides _ _ _ _ (twin F S test) (isOracle F) watch A).1]
  refine on_le Query.law (fun _ s t => s = t) (fun g G G' le => avg_le_avg fun y _ => le _ _ _ rfl)
    (fun g x s t G G' e le => e ▸ avg_le_avg fun y _ => le _ _ _ rfl) (fun g f s t e => ?_) A
  cases e
  have e : raise ((twin F S test).last f s.1) = _ := raise_lower _
  have nd := noDraw_serve (r := logger watch) (noDraw_map (fun r : Read => @decide (r.2.1 ∈ r.2.2) (propDecidable _))
    (noDraw_reading s.1.1.1 (others F s.1.2.g.log f.1) f)) (fun _ _ => fun _ => trivial) s.2
  erw [e, fixed_map, fixed_map, fixed_eval g nd, PMF.pure_map, PMF.pure_map, eval_logger g watch]
  refine pure_le fun h => ?_
  simp only [eval_map, asked_map, decide_eq_true_eq] at h ⊢
  exact twin_marks g (fun _ => others_ne F) s.2 h

/-! ## Counts -/
theorem calls_none {Q : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem calls_lower {p : Prog (Query CT) Query.Ans α} {n : ℕ} (u : Law.Calls watch p n) : Law.Calls (onSide watch) (lower p) n :=
  (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
/-- Marks the calls of the hash of FIPS 204 in a party's code. -/
def asks : Ask E L CT → Bool | .oracle (.inl (.H _)) => true | _ => false
theorem hashes_step (c : Core E L) (r) (x : Input' L kem) : Law.Calls asks (c.step r x) 1792 := by
  have all {n : ℕ} {p : Fin n → Prop} {f : Fin n → KeyCall L kem.CT} : ∀ {β : Type} {g : (k : Fin n) → (f k).Ans → β},
      Law.Calls asks (whenever (E := E) p fun k => .ask (.key (f k)) fun y => .ret (g k y)) 0 :=
    calls_each (n := 0) fun _ => calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
  unfold Core.step
  dsimp only
  split
  · trivial
  · cases c.held; · trivial
    exact Law.calls_map.2 ((one_mul 1792) ▸ calls_via (calls_step ..) fun y => by
      rcases y with (_ | _) | _ | _ <;> exact calls_call _ le_rfl)
  all_goals refine Law.calls_mono (n := 0) ?_ (Nat.zero_le _)
  · refine calls_ite ?_ trivial
    cases c.role _; · trivial
    exact Law.calls_map.2 fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => calls_add (n := 0) (m := 0) (p := whenever ..) all fun _ => trivial⟩⟩
  · refine Law.calls_map.2 ?_
    unfold advance
    dsimp only
    split <;> repeat' first
      | exact calls_pure _ | exact calls_call _ le_rfl | exact all | exact Law.calls_map.2 all
      | exact calls_each (n := 0) fun k => by cases ‹Number → Option kem.CT› k; exacts [trivial, calls_call _ le_rfl]
      | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_
theorem calls_mu (pk m) : Law.Calls watch (mu (CT := CT) pk m) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
theorem calls_mapM (pk) : ∀ l : List Bytes, Law.Calls watch (l.mapM (mu (CT := CT) pk)) (2 * l.length)
  | [] => calls_pure _
  | m :: l => by
    rw [List.mapM_cons]
    exact calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM pk l) fun _ => calls_pure _)
      (by simp only [List.length_cons]; omega)
theorem calls_store (i) (x : KeyCall L kem.CT) (g : Ring kem) (ek) : Law.Calls watch ((store F i x g).via (meets ek g.dk)) 0 :=
  calls_via (k := 0) (calls_none _) fun y => by cases y; exacts [calls_call _ le_rfl, trivial, trivial]
theorem move_calls (x : Move (scheme F)) (g : Config (scheme F)) (hx : ¬ x.isOracle) : Law.Calls watch ((model F).answer x g) 1792 ∧
    Leaves (fun y => y.2.log.events.length ≤ g.log.events.length + 1) ((model F).answer x g) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨c, y⟩
  · exact (hx rfl).elim
  · rw [answer_step]
    split_ifs
    · refine ⟨fun _ _ => Law.calls_map.2 (calls_serveBy (fun a u => ?_) (hashes_step ..) _), fun _ => leaves_map _ fun _ => le_rfl⟩
      rcases a with z | a | a
      · exact Law.calls_map.2 (calls_call _ (le_of_eq (by rcases z with (_ | _) | _ <;> rfl)))
      · exact calls_pure _
      · exact calls_store ..
    · exact ⟨trivial, Nat.le_succ _⟩
  · rw [Model.answer]; split_ifs; exacts [⟨trivial, le_rfl⟩, ⟨trivial, Nat.le_succ _⟩]
  · rw [Model.answer]; split_ifs <;> exact ⟨trivial, Nat.le_succ _⟩
theorem hosting_calls (x : Call F S) (s : Real F) (hx : ¬ isOracle F x) : Law.Calls watch (hosting F S test x s) 1792 ∧
    Leaves (fun y => y.2.2.g.log.events.length ≤ s.2.g.log.events.length + 1) (hosting F S test x s) := by
  suffices Law.Calls watch (answer F S test s.1.2 x s.2) 1792 ∧
      Leaves (fun y => y.2.g.log.events.length ≤ s.2.g.log.events.length + 1) (answer F S test s.1.2 x s.2) from
    ⟨Law.calls_map.2 this.1, leaves_then this.2 fun _ => id⟩
  rcases x with (x | d) | c <;> simp only [answer] <;> split_ifs
  · exact ⟨Law.calls_map.2 (move_calls F x _ hx).1, leaves_then (move_calls F x _ hx).2 fun _ => id⟩
  · have h := move_calls F x s.2.g hx
    rcases x with z | _ | i | _
    exacts [(hx rfl).elim, ⟨trivial, Nat.le_succ _⟩, ⟨Law.calls_map.2 (Law.calls_map.2 h.1), leaves_then (leaves_then h.2 fun _ => id) fun _ => id⟩,
      ⟨Law.calls_map.2 h.1, leaves_then h.2 fun _ => id⟩]
  any_goals exact ⟨trivial, Nat.le_succ _⟩
  exact ⟨fun _ _ => trivial, fun _ => Nat.le_succ _⟩
theorem calls_reading (pk ms f) : Law.Calls watch ((reading pk ms f).via (up (CT := CT))) (2 * ms.length + 6) := by
  rw [reading_via]
  exact calls_le (n := 4) ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
    (fun _ => calls_add (calls_mu ..) fun _ => calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _) (by omega)
theorem calls_dealer : Law.Calls watch (dealer' (CT := CT) L) 0 := by
  refine calls_via (k := 1) (c := Graupel.Out.Mu.isHO) (n := 0) ?_ fun z => calls_call _ (le_of_eq (by cases z <;> rfl))
  unfold AfterKeygen.dealing keyGen
  repeat' (first | exact calls_pure _ | exact calls_sample _ | exact calls_call _ le_rfl | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_)
theorem budget (M : ℕ) : (twin F S test).Budget (isOracle F) (onSide watch)
    (fun s m => 1800 * m + 2 * s.2.g.log.events.length + 6) M (2 ^ 15 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y : _ × Real F => y.2.2.g.log.events.length = 0)
    (calls_lower (calls_add (n := 0) (m := 0) (calls_via (k := 0) (calls_none _) fun e => e.elim) fun _ => Law.calls_map.2 calls_dealer))
    (leaves_via (p := opening F) (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl) _)
    (Nat.zero_le _) fun y r h e => by have : 2 ^ 15 * (M + 2) = 32768 * M + 65536 := (by ring); omega
  host x s m hx := spends_more (calls_lower (hosting_calls F S test x s (by simpa using hx)).1)
    (leaves_via (hosting_calls F S test x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (Law.calls_map.2 (calls_reading ..)))
    (by have : (others F s.2.g.log a.1).length ≤ s.2.g.log.events.length := List.length_filterMap_le _ _; omega)
theorem profile : (twin F S test).Profile (isOracle F) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) ⟨c, a, _ | _, s⟩ hx <;> try cases hx
  all_goals exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
variable {S} in
set_option exponentiation.threshold 600 in
theorem twin_le (A : Adversary F S) {q M : ℕ} {n} (b : Bounded F A q M n) : let k : ℝ := q + 2 ^ 15 * (M + 2)
    (twin F S test).chance A ≤ k * (k - 1) / 2 / 2 ^ 512 := by
  intro k
  have := (((collides _ _ _ _ (twin F S test) (isOracle F) watch A).2 (.counted q) 1 (2 ^ 15 * (M + 2)) (profile F S test)
    ((Hop.meets _ _ _ _ _).1 A q fun x => (b x).1)).1 _ marks (1 / 2 ^ 512) (by positivity) (spread F S test)).1
    ((owns _ _ _ _ _ _ _ _ (twin F S test) (isOracle F) (onSide watch) A M fun x => (b x).2.1).2.1 _ _ (budget F S test M))
  refine ((twin_logged F test A).trans this).trans_eq ?_
  simp only [Gains.counted, k]; push_cast; ring
end Graupel.Reshare.Moves.Outside
