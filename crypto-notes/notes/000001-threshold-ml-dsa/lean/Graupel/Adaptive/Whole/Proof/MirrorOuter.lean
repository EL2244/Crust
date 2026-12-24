import Common.Hops.Main
import Graupel.Adaptive.Whole.Proof.MirrorOuterRare
/-! # Graupel under adaptive corruption: two messages with one μ, and the three rare events joined -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Game Gains Sends avg onSide)
open Graupel.Proof.Text (map_twice map_then then_map leaves_via)
open Graupel.Out.Mu (isH head take_head calls_step calls_serveBy spends_more)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool) {α : Type}

/-! ## Marks -/
/-- The calls of the hash of FIPS 204, and the first 64 bytes of their answers. -/
def watch : Query → Bool | .inl (.H _) => true | _ => false
def marks : (z : Query) → z.Ans → (Fin 64 → Fin 256) | .inl (.H _), v => head v | _, _ => 0
/-- The forged message has the μ of another message. -/
abbrev twin := event F T N fun r => r.2.2.1 ∈ r.2.2.2
theorem spread : Spread (twin F T N) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with ((y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) <;> try cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Text.map_first' (n := 64) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head ⁻¹' {marks z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-! ## The last step at a fixed table -/
section
variable (G : (z : Query) → z.Ans) (w : Log (Adaptive.scheme F T N))
/-- The point at which μ is read. -/
def point (m : Bytes) : Query := .inl (.H (take 64 (G (.inl (.H w.pub.pk.encode))) ++ m))
theorem noDraw_mu (m) : NoDraw (mu F T N w m) := fun _ _ => trivial
theorem asked_mu (m) : point F T N G w m ∈ asked G (mu F T N w m) := by
  show _ ∈ [point F T N G w m] ++ ([.inl (.H w.pub.pk.encode)] ++ [])
  simp
theorem mapM_mu : ∀ L : List Bytes, NoDraw (L.mapM (mu F T N w)) ∧
    Hop.eval G (L.mapM (mu F T N w)) = L.map (fun m => Hop.eval G (mu F T N w m)) ∧
    ∀ m ∈ L, point F T N G w m ∈ asked G (L.mapM (mu F T N w))
  | [] => ⟨noDraw_pure _, rfl, fun _ h => nomatch h⟩
  | m :: L => by
    obtain ⟨nd, ev, pt⟩ := mapM_mu L
    rw [List.mapM_cons]
    refine ⟨noDraw_bind (noDraw_mu F T N w m) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, fun m' hm => ?_⟩
    · simp only [eval_bind, eval_pure, ev, List.map_cons]
    · simp only [asked_bind, asked_pure, List.nil_append, List.mem_append]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (asked_mu ..)
      · exact .inl (pt m' hm)
theorem others_ne {msg m : Bytes} (h : m ∈ others F T N w msg) : m ≠ msg := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 h
  split at he
  · split_ifs at he with hm
    simp only [Option.some.injEq] at he
    exact he ▸ hm
  · cases he
theorem noDraw_closing (f s) : NoDraw (closing F T N f s) :=
  noDraw_bind (fun _ _ _ _ => trivial) fun _ => noDraw_bind (noDraw_mu F T N _ _) fun _ =>
    noDraw_bind (mapM_mu F T N (fun z => (Query.law z).support_nonempty.some) _ _).1 fun _ => noDraw_pure _
theorem twin_marks (f s) (lg : Hop.Seen Query.Ans) (h : (Hop.eval G (closing F T N f s)).2.2.1 ∈ (Hop.eval G (closing F T N f s)).2.2.2) :
    ¬ Hop.Apart marks (((asked G (closing F T N f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg) := fun apart => by
  obtain ⟨-, ev, pt⟩ := mapM_mu F T N G s.g.log (others F T N s.g.log f.msg)
  simp only [closing, eval_bind, eval_pure, ev] at h
  obtain ⟨m, hm, e⟩ := List.mem_map.1 h
  have mem (y) (hy : point F T N G s.g.log y ∈ asked G (closing F T N f s)) : (⟨point F T N G s.g.log y, G _⟩ : (z : Query) × z.Ans) ∈
      ((asked G (closing F T N f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)
  have eq := apart _ (mem m (by simp only [closing, asked_bind, List.mem_append]; exact .inl (.inl (.inr (pt m hm))))) _
    (mem f.msg (by simp only [closing, asked_bind, List.mem_append]; exact .inl (.inr (asked_mu ..))))
    (List.ofFn_injective ((take_head _).symm.trans (e.trans (take_head _))))
  simp only [point, Sum.inl.injEq, Oracle.H.injEq, List.append_cancel_left_eq] at eq
  exact others_ne F T N _ hm eq
end
theorem twin_le (A : Given E → Prog (Move (Adaptive.scheme F T N)) (Moves F T N) (Forgery types)) : (twin F T N).chance A ≤
    ((twin F T N).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  rw [← (collides _ _ _ _ (twin F T N) Move.isOracle watch A).1]
  refine on_le Query.law (fun _ s t => s = t) (fun g G G' le => avg_le_avg fun y _ => le _ _ _ rfl)
    (fun g x s t G G' e le => e ▸ avg_le_avg fun y _ => le _ _ _ rfl) (fun g f s t e => ?_) A
  cases e
  have e : raise ((twin F T N).last f s.1) = _ := raise_lower _
  have nd := noDraw_serve (r := logger watch) (noDraw_map (fun r => @decide (r.2.2.1 ∈ r.2.2.2) (propDecidable _))
    (noDraw_closing F T N f s.1)) (fun _ _ => fun _ => trivial) s.2
  erw [e, fixed_map, fixed_map, fixed_eval g nd, PMF.pure_map, PMF.pure_map, eval_logger g watch]
  refine pure_le fun h => ?_
  simp only [eval_map, asked_map, decide_eq_true_eq] at h ⊢
  exact twin_marks F T N g f s.1 s.2 h

/-! ## Counts -/
theorem calls_lower {p : Prog Query Query.Ans α} {n : ℕ} (u : Law.Calls watch p n) : Law.Calls (onSide watch) (lower p) n :=
  (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem calls_listing (keys) (x : Call E) (l) : Law.Calls watch (listing F keys x l) (isH x).toNat := by
  rcases x with z | y | ⟨j, y⟩
  · exact Law.calls_map.2 (calls_call _ (le_of_eq (by cases z <;> rfl)))
  · exact calls_pure _
  · exact Law.calls_map.2 (calls_call _ le_rfl)
theorem host_calls (x : Move (Adaptive.scheme F T N)) (s : Real F T N) (hx : ¬ x.isOracle) : Law.Calls watch (host F T N x s) 1792 ∧
    Leaves (fun y => y.2.g.log.events.length ≤ s.g.log.events.length + 1) (host F T N x s) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact (hx rfl).elim
  · unfold host
    simp only [hosting]
    by_cases h : Steps F T N s.g.log i run y
    · rw [if_pos h, map_twice]
      refine ⟨Law.calls_map.2 ?_, leaves_map _ fun _ => le_rfl⟩
      cases input (s.g.state i).1.secrets y
      · exact calls_pure _
      · exact Law.calls_map.2 (calls_serveBy (calls_listing F _) (calls_step _ _ _) _)
    · rw [if_neg h]; exact ⟨calls_pure _, Nat.le_succ _⟩
  · simp only [host, hosting, Model.answer]
    split_ifs
    · exact ⟨trivial, le_rfl⟩
    · exact ⟨trivial, Nat.le_succ _⟩
  · exact y.elim
theorem calls_mu (w m) : Law.Calls watch (mu F T N w m) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
theorem calls_mapM (w) : ∀ L : List Bytes, Law.Calls watch (L.mapM (mu F T N w)) (2 * L.length)
  | [] => calls_pure _
  | m :: L => by
    rw [List.mapM_cons]
    exact calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM w L) fun _ => calls_pure _)
      (by simp only [List.length_cons]; omega)
theorem calls_closing (f s) : Law.Calls watch (closing F T N f s) (2 * s.g.log.events.length + 6) :=
  calls_le (n := 4) ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
    (fun _ => calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _) le_rfl)
    (by have : (others F T N s.g.log f.msg).length ≤ s.g.log.events.length := List.length_filterMap_le _ _; omega)
theorem first_calls : Law.Calls watch (first F T N (begin F T N)) 0 := by
  refine Law.calls_map.2 (Law.calls_map.2 ((mul_zero 1) ▸ calls_via (c := Out.Mu.isHO) (Out.Mu.calls_deal F T N) fun z => ?_))
  exact calls_call _ (le_of_eq (by cases z <;> rfl))
theorem first_leaves : Leaves (fun y => y.2.g.log.events.length = 0) (first F T N (begin F T N)) := by
  unfold first; exact leaves_map _ fun _ => rfl
theorem budget (M : ℕ) : (twin F T N).Budget Move.isOracle (onSide watch)
    (fun s m => 1800 * m + 2 * s.g.log.events.length + 6) M (2 ^ 15 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y : Given E × Real F T N => y.2.g.log.events.length = 0) (calls_lower (first_calls F T N))
    (leaves_via (first_leaves F T N) _) (Nat.zero_le _) fun y r h e => by
      have : 2 ^ 15 * (M + 2) = 32768 * M + 65536 := (by ring); omega
  host x s m hx := spends_more (calls_lower (host_calls F T N x s (by simpa using hx)).1)
    (leaves_via (host_calls F T N x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (Law.calls_map.2 (calls_closing F T N a s))) (by omega)
theorem profile : (twin F T N).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩

/-! ## The join -/
theorem event_split (A : Given E → Prog (Move (Adaptive.scheme F T N)) (Moves F T N) (Forgery types)) {P P₁ P₂ : Read F T N → Prop}
    (h : ∀ r, P r → P₁ r ∨ P₂ r) : (event F T N P).chance A ≤ (event F T N P₁).chance A + (event F T N P₂).chance A := by
  have e (P : Read F T N → Prop) : event F T N P = { event F T N fun _ => True with
      last := fun f s => (fun r => decide (P r)) <$> lower (closing F T N f s) } := by
    unfold event Game.on; congr 1; funext f s; exact Hop.via_map ..
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (event F T N fun _ => True) A _ (fun f s => lower (closing F T N f s)) _ _ _ fun r u => by simpa using h r (by simpa using u)
theorem checked_eq : event F T N (fun r => (r.2.1 ∧ New F T N rel r.1.2 r.1.1) ∧ Apart F r.1.2.hashed ∧ r.1.2.strings.Nodup ∧
    r.2.2.1 ∉ r.2.2.2) = checked F T N rel := by
  unfold event checked
  congr 1
  funext f s
  simp only [closing, last, mu, then_map]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
  exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
set_option exponentiation.threshold 600 in
theorem outer : Outer := fun E F T N A q M _ _ _ b rel => by
  intro k
  have mu : (twin F T N).chance A ≤ k * (k - 1) / 2 / 2 ^ 512 := by
    have := (((collides _ _ _ _ (twin F T N) Move.isOracle watch A).2 (.counted q) 1 (2 ^ 15 * (M + 2)) (profile F T N)
      ((meets _ _ _ _ _).1 A q fun x => (b x).1)).1 _ marks (1 / 2 ^ 512) (by positivity) (spread F T N)).1
      ((owns _ _ _ _ _ _ _ _ (twin F T N) Move.isOracle (onSide watch) A M fun x => (b x).2).2.1 _ _ (budget F T N M))
    refine ((twin_le F T N A).trans this).trans_eq ?_
    simp only [Gains.counted, k]; push_cast; ring
  have s₁ := event_split F T N A (P := fun r => r.2.1 ∧ New F T N rel r.1.2 r.1.1) (P₁ := fun r => (r.2.1 ∧ New F T N rel r.1.2 r.1.1) ∧
    Apart F r.1.2.hashed ∧ r.1.2.strings.Nodup ∧ r.2.2.1 ∉ r.2.2.2) (P₂ := fun r => ¬ Apart F r.1.2.hashed ∨ ¬ r.1.2.strings.Nodup ∨
    r.2.2.1 ∈ r.2.2.2) fun r h => by tauto
  have s₂ := event_split F T N A (P := fun r => ¬ Apart F r.1.2.hashed ∨ ¬ r.1.2.strings.Nodup ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have s₃ := event_split F T N A (P := fun r => ¬ r.1.2.strings.Nodup ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  rw [checked_eq] at s₁
  have := forging_le F T N rel A
  have := collision_le F T N A
  have := strings_le F T N A
  unfold twin at mu
  linarith
end Graupel.Falls.Mirror
