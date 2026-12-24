import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresTableBase
import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresSteps
/-! # The steps of the game at the table -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open RealKem (Purse)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac) (i : Sit)

/-- The answers to party i. -/
def asks : (x : Wish Tri) → x.Ans
  | .old _ x => Run.asks (γ g T T' m) i x
  | .cts _ => 0
  | .send .. => 0
  | .flow j _ rid out => let x := if out then (i, j) else (j, i)
    update (ω g T T' m (.inl (.inr (.streams (ω g T T' m (.inl (.inr (.keyed 0 (.run rid (pairOf i j)))))) x.1 x.2))) : PairStreams) .online (ω g T T' m (.inl (.inr (.keyed 0 (.pad rid x)))))
  | .wide .. => 0
def Good (b : Purse Tri) : Prop := b.pk = pk ∧ ∀ y ∈ b.made, y.2 = 0
def did (p : Real Tri α) (b : Purse Tri) : α × Purse Tri := eval (ω g T T' m) (p.serve (RealKem.Purse.use kem i) b)
def Gives (p : Real Tri α) (a : α) : Prop := ∀ b, Good b → (did g T T' m i p b).1 = a ∧ Good (did g T T' m i p b).2
variable {g T T' m i}
theorem did_bind (p : Real Tri α) (f : α → Real Tri β) (b) : did g T T' m i (p >>= f) b = did g T T' m i (f (did g T T' m i p b).1) (did g T T' m i p b).2 := by
  unfold did; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem Gives.pure (a : α) : Gives g T T' m i (pure a) a := fun _ h => ⟨rfl, h⟩
theorem Gives.bind {p : Real Tri α} {f : α → Real Tri β} {a b} (h : Gives g T T' m i p a) (h' : Gives g T T' m i (f a) b) : Gives g T T' m i (p >>= f) b := fun z u => by
  rw [did_bind, (h z u).1]; exact h' _ (h z u).2
theorem Gives.bind' {p : Real Tri α} {f : α → Real Tri β} {b} (h : ∀ z, Good z → Good (did g T T' m i p z).2) (h' : ∀ a, Gives g T T' m i (f a) b) :
    Gives g T T' m i (p >>= f) b := fun z u => by rw [did_bind]; exact h' _ _ (h z u)
theorem gives_point (x : Point Tri) : Gives g T T' m i (point x) (ω g T T' m (.inl (.inr x))) := fun _ h => ⟨rfl, h⟩
theorem gives_more (x : More Tri) : Gives g T T' m i (more x) (ω g T T' m (.inr x)) := fun _ h => ⟨rfl, h⟩
theorem secret_good (j c z) (h : Good z) : Good (did g T T' m i (Keys.kem (.secret j c)) z).2 := h
theorem encaps_zero (y : Bytes) : RealKem.encaps kem y 0 = (0, 0) := by
  refine Prod.ext (funext fun n => ?_) rfl
  show (List.ofFn (0 : Short) ++ List.replicate 1536 0).getD n 0 = 0
  rw [show List.ofFn (0 : Short) = List.replicate 32 0 from List.ofFn_const .., List.replicate_append_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl
theorem gives_encaps (j) : Gives g T T' m i (Keys.kem (.encaps j 0)) 0 := fun z h => by
  have : did g T T' m i (Keys.kem (.encaps j 0)) z = (0, { z with made := z.made ++ [((j, 0), 0)] }) := by
    show ((RealKem.encaps kem (z.pk j) 0).1, { z with made := z.made ++ [((j, (RealKem.encaps kem (z.pk j) 0).1), (RealKem.encaps kem (z.pk j) 0).2)] }) = _
    rw [encaps_zero]
  rw [this]
  exact ⟨rfl, h.1, fun y u => (List.mem_append.1 u).elim (h.2 y) fun u => by rw [List.mem_singleton.1 u]⟩
theorem gives_lift (p : Prog (OnBytes.Oracle Tri) (OnBytes.Oracle.Ans Tri) α) :
    Gives g T T' m i (p.via fun z => .ask (.inl (.inl z)) .ret) (eval (fun z => ω g T T' m (.inl z)) p) := fun z h => by
  have : did g T T' m i (p.via fun z => .ask (.inl (.inl z)) .ret) z = (eval (fun z => ω g T T' m (.inl z)) p, z) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact ih _
    | ask x k ih => exact ih _
  rw [this]; exact ⟨rfl, h⟩
theorem gives_key (j h) : Gives g T T' m i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    refine .bind' (secret_good _ _) fun k => (gives_more _).bind (.bind' (secret_good _ _) fun k' => (gives_more _).bind ?_)
    rw [ω_half, ω_half]; exact .pure _
theorem gives_keys (κ : Ring Tri) (l : List Sit) : Gives g T T' m i (l.mapM fun j => (j, ·) <$> keyOf i 0 j (κ j)) (l.map (·, 0)) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact Gives.bind (Gives.bind (gives_key j _) (.pure _)) (ih.bind (.pure _))
theorem gives_wish (x : Wish Tri) : Gives g T T' m i (x.real i 0 0) (asks g T T' m i x) := by
  cases x with
  | old κ x =>
    refine (gives_keys κ _).bind ?_
    have : (fun j => (((peers i x).map (·, (0 : Dig))).lookup j).getD 0) = 0 := funext fun j => by
      cases u : ((peers i x).map (·, (0 : Dig))).lookup j with
      | none => rfl
      | some c =>
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 u
        obtain ⟨_, -, e⟩ := List.mem_map.1 (show (j, c) ∈ (peers i x).map (·, (0 : Dig)) by rw [e]; simp); cases e; rfl
    rw [this]
    have := gives_lift (g := g) (T := T) (T' := T') (m := m) (i := i) (x.real i 0 0)
    rwa [show (fun z => ω g T T' m (.inl z)) = γ g T T' m from funext ω_low] at this
  | cts c => have := gives_point (g := g) (T := T) (T' := T') (m := m) (i := i) (.hash (.part c.bytes)); rw [ω_low, valued.hash] at this; exact this
  | send s t j =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind ?_)
    rw [ω_coins]; exact gives_encaps _
  | flow j h rid out => exact (gives_key j h).bind ((gives_point _).bind ((gives_point _).bind ((gives_point _).bind (.pure _))))
  | wide s th =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind ((gives_more _).bind ?_)))
    rw [ω_wide]; exact fun _ h => ⟨wide_zero, h⟩
theorem gives_acts (p : Acts Tri α) : Gives g T T' m i (p.via (Wish.real i 0 0)) (eval (asks g T T' m i) p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (gives_wish x).bind (ih _)
theorem calm : Calm (γ g T T' m) T i (asks g T T' m i) where
  old _ _ := rfl
  cts _ := rfl
  flow j h out := by
    have e (a b) : update (ω g T T' m (.inl (.inr (.streams 0 a b))) : PairStreams) .online (ω g T T' m (.inl (.inr (.keyed 0 (.pad 0 (a, b)))))) = T a b := by
      rw [ω_low, ω_low, valued.streams, valued.pad, if_neg one_ne.symm, if_neg one_ne.symm]; exact update_eq_self ..
    unfold asks; dsimp only
    rw [show ω g T T' m (.inl (.inr (.keyed 0 (.run 0 (pairOf i j))))) = (0 : Dig) from (ω_low _).trans (valued.run ..)]
    cases out <;> exact e ..
  wide _ _ := rfl

/-! ## Orders -/
theorem listed_all : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by rw [trio_on0]; decide +kernel
theorem shape_parts : site.shape (G := Tri) parts = some (tK, []) := by
  rw [parts_eq]
  exact (if_pos ⟨rfl, by rw [show site.home = 0 from rfl, listed_all, sorted]; rfl⟩).trans (if_pos ⟨rfl, rfl, listed_all.trans trio_on0.symm, rfl⟩)
theorem shape_batch : site.shape (G := Tri) partsB = some (tb ⟨0, 0, 0, 0, 0⟩, zeros 64) := by
  have sg : ((counted [1, 2]).tail.map (·.val)).toFinset = {1, 2} := by decide +kernel
  refine (if_pos ⟨rfl, by rw [show site.home = 0 from rfl, listed_all, sorted]; rfl⟩).trans ((if_pos ⟨?_, rfl⟩).trans ?_)
  · rw [show site.home = 0 from rfl, listed_all, sg]; rfl
  · rw [sg, sort_insert (· ≤ ·) (by simp) (by simp), sort_singleton]
set_option exponentiation.threshold 2100 in
theorem decode_short {l : List Bytes} (h : (encode l).length < 2 ^ 10) : decodeParts (encode l) = some l :=
  Byte.decode_encode _ (h.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
theorem key_hash (key : KeyInfo) : eval (low g T T' m) (keyHash key) = zeros 64 := by
  unfold keyHash
  rw [eval_bind, eval_bind]
  exact (eval_map ..).trans ((congrArg List.ofFn (hash_other (T := T) (T' := T') (w := "key") (by decide +kernel) _)).trans (List.ofFn_const ..))
theorem order_at {key : KeyInfo} {l} {x : Command (types Tri Unit) ⊕ Bid} (h : x = .inr (.open 0 (encode parts) 0 0) ∨ (∃ p y, x = .inr (.feed p y)) ∨
    x = .inr (.open 1 (encode partsB) 0 0) ∧ List.lookup (zeros 64) l = some key ∨ ∃ r, x = .inl r) :
    eval (tbl g T T' m) (x.elim (pure ∘ .inl) fun b => .inr <$> lifted (site.order pk (zeros 64) l b) : Octets Tri (Command (types Tri Unit) ⊕ Order Tri)) = orderBy key x := by
  obtain rfl | ⟨p, y, rfl⟩ | ⟨rfl, e⟩ | ⟨r, rfl⟩ := h
  · have d : decodeParts (encode parts) = some parts := decode_short (by rw [parts_eq]; decide +kernel)
    dsimp only [Sum.elim_inr]
    rw [eval_map, eval_lifted, Site.order, d, Option.bind_some, shape_parts]
    dsimp only [Option.map_some]
    rw [if_pos ⟨apart, by rw [parts_eq]; rfl⟩]; rfl
  · exact (eval_map ..).trans (congrArg Sum.inr (eval_lifted _))
  · have d : decodeParts (encode partsB) = some partsB := decode_short (by decide +kernel)
    dsimp only [Sum.elim_inr]
    rw [eval_map, eval_lifted, Site.order, d, Option.bind_some, shape_batch]
    dsimp only [Option.map_some]
    rw [if_pos ⟨apart, rfl⟩, e]
    dsimp only
    rw [eval_map, key_hash, if_pos (by rfl)]; rfl
  · rfl
theorem cohort_at : eval (low g T T' m) (site.cohort pk) = zeros 64 :=
  (eval_map ..).trans ((congrArg List.ofFn (hash_other (T := T) (T' := T') (w := "cohort") (by decide +kernel) _)).trans (List.ofFn_const ..))
theorem eval_linked (bad z) (p : Octets Tri α) : eval (tbl g T T' m) ((onOracles p).serve ((onBytes site kem Tri).link bad i) z) = (eval (tbl g T T' m) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem tablePart : TablePart := fun g T T' key => ⟨funs T T', spares T T', fun m => ⟨γ g T T' m, asks g T T' m, valued, fun _ => calm, fun p => by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact Run.eval_mem _ _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩, fun c i x h hb => by
  intro y
  obtain ⟨e, gd⟩ := gives_acts (g := g) (T := T) (T' := T') (m := m) (i := i) ((c.state i).1.2.step i W (orderBy key x)) (c.state i).2 ⟨h.pk i, h.made i⟩
  refine ⟨(did g T T' m i (((c.state i).1.2.step i W (orderBy key x)).via (Wish.real i 0 0)) (c.state i).2).2, ?_,
    fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u), fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, fun l => by
      obtain rfl | ⟨_, _, rfl⟩ | ⟨rfl, -⟩ | ⟨-, v⟩ := hb
      exacts [(nomatch l), (nomatch l), (nomatch l), v]⟩, eval_bind, eval_bind]
    have : eval (tbl g T T' m) (((onBytes site kem Tri).step i 0 x () (c.state i)).serve ((onBytes site kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), ((0, 0), y.2), (did g T T' m i (((c.state i).1.2.step i W (orderBy key x)).via (Wish.real i 0 0)) (c.state i).2).2), c.shared) := by
      refine (eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, eval_lifted, h.pk i, cohort_at, eval_bind, order_at (key := key) (hb.imp_right (·.imp_right (·.imp_right (·.1)))), eval_map, eval_via, h.zero i]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), ((0, 0), z.2), _)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j]⟩⟩
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
