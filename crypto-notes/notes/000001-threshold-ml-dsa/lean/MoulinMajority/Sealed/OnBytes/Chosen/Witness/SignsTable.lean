import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsTableBase
/-! # The steps of the game at the table of the run that signs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Next
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinMajority.ByteMove.Run (Tri Sit zeros Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Function (update update_self update_of_ne)
open RealKem (Purse)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac) (i : Sit)

/-- The answers to party i. -/
def asks : (x : Wish Tri) → x.Ans
  | .old _ x => eval (fun z => ω g T T' m (.inl z)) (x.real i 0 0)
  | .cts _ => 0
  | .send .. => 0
  | .flow j _ rid out => let x := if out then (i, j) else (j, i)
    update (ω g T T' m (.inl (.inr (.streams (ω g T T' m (.inl (.inr (.keyed 0 (.run rid (pairOf i j)))))) x.1 x.2))) : PairStreams) .online (ω g T T' m (.inr (.pad 0 rid x.1 x.2)))
  | .wide .. => 0
  | .cohort _ => 0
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
theorem secret_good (j c z) (h : Good z) : Good (did g T T' m i (Chosen.kem (.secret j c)) z).2 := h
theorem gives_encaps (j) : Gives g T T' m i (Chosen.kem (.encaps j 0)) 0 := fun z h => by
  have : did g T T' m i (Chosen.kem (.encaps j 0)) z = (0, { z with made := z.made ++ [((j, 0), 0)] }) := by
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
    rw [keyOf, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]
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
    rw [this]; exact gives_lift _
  | cts c => have := gives_point (g := g) (T := T) (T' := T') (m := m) (i := i) (.hash (.part c.bytes)); rw [ω_point, pt_hash _ fun _ _ e => by cases e] at this; exact this
  | send s t j =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind ?_)
    rw [ω_coins, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]; exact gives_encaps _
  | flow j h rid out => exact (gives_key j h).bind ((gives_point _).bind ((gives_point _).bind ((gives_more _).bind (.pure _))))
  | wide s th =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind ((gives_more _).bind ?_)))
    rw [ω_wide]; exact fun _ h => ⟨wide_zero, h⟩
  | cohort y => have := gives_more (g := g) (T := T) (T' := T') (m := m) (i := i) (.cohort y); rw [ω_cohort] at this; exact this
theorem gives_acts (p : Acts Tri α) : Gives g T T' m i (p.via (Wish.real i 0 0)) (eval (asks g T T' m i) p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (gives_wish x).bind (ih _)
theorem calm (hT : Plain T) (hT' : Plain T') : Calm g T T' i (asks g T T' m i) where
  ora _ _ := rfl
  cts _ := rfl
  nonce _ s := (eval_bind ..).trans ((ω_point _).trans (pt_nonce ..))
  hash _ x h := (ω_point _).trans (pt_hash _ fun a b e => by
    cases x <;> cases e
    exact h _ _ rfl)
  named _ t u e h := (ω_point _).trans (by show pt g T T' m (.hash (.rid u.parts u.row)) = one; rw [e]; exact pt_rid _ h)
  due _ v s := by
    refine (eval_map ..).trans (decide_eq_true ?_)
    rw [eval_mapM]
    exact (total_zero _).symm.trans (congrArg total (List.map_congr_left fun j _ => ((ω_point _).trans (pt_mark ..)).symm))
  check _ j v x u w := (eval_map ..).trans (decide_eq_true ((ω_point _).trans (pt_echo _ _ _ _ x u w)).symm)
  flow j h out := by
    have k : ω g T T' m (.inl (.inr (.keyed 0 (.run 0 (pairOf i j))))) = (0 : Dig) := (ω_point _).trans (pt_run _ _ 0)
    have e (a b) : update (ω g T T' m (.inl (.inr (.streams 0 a b))) : PairStreams) .online (ω g T T' m (.inr (.pad 0 0 a b))) = T a b := funext fun u => by
      by_cases v : u = .online
      · subst v; rw [update_self, ω_pad]
      · rw [update_of_ne v, ω_point, streams_zero hT hT' _ _ _ v]
    unfold asks; dsimp only
    rw [k, e]; cases out <;> rfl
  wide _ _ := rfl
  cohort _ := rfl
  runKey _ j := (ω_point _).trans (pt_run _ _ 1)
  streams _ x y := (ω_point _).trans (streams_one x y)
  dither _ x y z c := (congrArg (ditherAt i) ((ω_point _).trans (pt_dither ..))).trans (MoulinMajority.Sealed.Keys.ditherAt_zero i)
  audit _ rid word := (ω_point _).trans (pt_audit ..)

/-! ## Orders -/
theorem shape_batch : site.shape (G := Tri) partsB = some (.batch univ ⟨0, 0, 0, 0, 0⟩ 4, zeros 64) := by
  have s : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
    rw [MoulinMajority.Witness.trio_on_zero]
    exact filter_true_of_mem fun j _ => by rcases MoulinMajority.ByteMove.Run.Walk.sit j with rfl | rfl | rfl <;> decide
  refine (if_pos ⟨rfl, by rw [show site.home = 0 from rfl, s, MoulinMajority.ByteMove.Run.Walk.sorted]; rfl⟩).trans ((if_pos rfl).trans ?_)
  rw [show site.home = 0 from rfl, s]; rfl
theorem key_hash (key : KeyInfo) : eval (low g T T' m) (keyHash key) = zeros 64 := by
  unfold keyHash
  rw [eval_bind, eval_bind]
  exact (eval_map ..).trans ((congrArg List.ofFn (hash_zero (T := T) (T' := T') (w := "key") (by decide +kernel) _)).trans (List.ofFn_const ..))
theorem order_at {key : KeyInfo} {l : Kept} {x : Command (types Tri Unit) ⊕ Bid} (h : x = .inr (.open 0 (encode parts) 0 0 about) ∨ (∃ p y, x = .inr (.feed p y)) ∨
    x = .inr (.open 1 (encode partsB) 0 0 []) ∧ List.lookup (zeros 64) l = some (key, zeros 64) ∨ ∃ r, x = .inl r) :
    eval (tbl g T T' m) (x.elim (pure ∘ .inl) fun b => .inr <$> lifted (site.order pk kem i l b) : Octets Tri (Command (types Tri Unit) ⊕ Order Tri)) = orderBy key x := by
  obtain rfl | ⟨p, y, rfl⟩ | ⟨rfl, e⟩ | ⟨r, rfl⟩ := h
  · have d : decodeParts (encode parts) = some parts := MoulinMajority.ByteMove.Run.Ideal.decode_short (by rw [parts_eq]; decide) (by rw [parts_eq]; decide)
    dsimp only [Sum.elim_inr]
    rw [eval_map, eval_lifted, Site.order, d, Option.bind_some, shape_parts]
    dsimp only [Option.map_some]
    rw [if_pos labels, if_pos ⟨about_taken, by rw [parts_eq]; rfl⟩]; rfl
  · exact (eval_map ..).trans (congrArg Sum.inr (eval_lifted _))
  · have d : decodeParts (encode partsB) = some partsB := MoulinMajority.ByteMove.Run.Ideal.decode_short (by decide) (by decide)
    dsimp only [Sum.elim_inr]
    rw [eval_map, eval_lifted, Site.order, d, Option.bind_some, shape_batch]
    dsimp only [Option.map_some]
    rw [if_pos labels, e]
    dsimp only
    rw [eval_map, key_hash, if_pos ⟨by rfl, by rfl⟩]; rfl
  · rfl
theorem eval_linked (bad z) (p : Octets Tri α) : eval (tbl g T T' m) ((onOracles p).serve ((onBytes site kem Tri).link bad i) z) = (eval (tbl g T T' m) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
end Next
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_via)
open MoulinMajority.ByteMove.Run (Tri)
open Function (update update_self update_of_ne)

theorem tableNext : TableNext := fun g T T' key hT hT' => ⟨Next.funs T T', fun m => ⟨Next.asks g T T' m, fun _ => Next.calm hT hT', fun p => by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem _ _⟩
  rw [Hop.fixed_map]
  refine (PMF.mem_support_map_iff ..).2 ⟨(([], ()), fun i => (start.state i).1, start.shared), ?_, rfl⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩, fun c i x h hb => by
  intro y
  obtain ⟨e, gd⟩ := Next.gives_acts (g := g) (T := T) (T' := T') (m := m) (i := i) ((c.state i).1.1.2.step i W (orderBy key x)) (c.state i).1.2 ⟨h.pk i, h.made i⟩
  refine ⟨(Next.did g T T' m i (((c.state i).1.1.2.step i W (orderBy key x)).via (Wish.real i 0 0)) (c.state i).1.2).2, ?_,
    fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u), fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, fun l => by
      obtain rfl | ⟨_, _, rfl⟩ | ⟨rfl, -⟩ | ⟨-, v⟩ := hb
      exacts [(nomatch l), (nomatch l), (nomatch l), v]⟩, eval_bind, eval_bind]
    have : eval (Next.tbl g T T' m) (((onBytes site kem Tri).step i 0 x () (c.state i)).serve ((onBytes site kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), (((0, 0), y.2), (Next.did g T T' m i (((c.state i).1.1.2.step i W (orderBy key x)).via (Wish.real i 0 0)) (c.state i).1.2).2), (c.state i).2.after y.1), c.shared) := by
      refine (Next.eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, h.pk i, Next.order_at (key := key) (hb.imp_right (·.imp_right (·.imp_right (·.1)))), eval_map, eval_via, h.zero i]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), (((0, 0), z.2), _), (c.state i).2.after z.1)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j]⟩⟩
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
