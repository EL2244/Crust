import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.TableBase
/-! # The steps of the game at the table -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open RealKem (Purse)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac) (i : Sit)

/-- The answers to party i. -/
def asks : (x : Wish Tri) → x.Ans
  | .old κ x => Run.asks (inner g T T' m i κ) i x
  | .cts _ => 0
  | .send .. => 0
  | .flow j h rid out R => let x := if out then (i, j) else (j, i)
    update (pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run rid (rising h R (pairOf i j))))) (nums h R x.1 x.2))) .online (pt g T T' m (.keyed 0 (.pad rid (marks h R x.1 x.2))))
  | .wide .. => 0
  | .context .. => 0
  | .cohort .. => 0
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
theorem gives_point (x : Spot Tri) : Gives g T T' m i (point x) (pt g T T' m x) := fun _ h => ⟨rfl, h⟩
theorem gives_more (x : More Tri) : Gives g T T' m i (more x) (mo g T T' m (fun _ => []) x) := fun _ h => ⟨rfl, h⟩
theorem secret_good (j c z) (h : Good z) : Good (did g T T' m i (ChosenMoves.kem (.secret j c)) z).2 := h
theorem encaps_zero (y : Bytes) : RealKem.encaps kem y 0 = (0, 0) := by
  refine Prod.ext (funext fun n => ?_) rfl
  show (List.ofFn (0 : Short) ++ List.replicate 1536 0).getD n 0 = 0
  rw [show List.ofFn (0 : Short) = List.replicate 32 0 from List.ofFn_const .., List.replicate_append_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl
theorem gives_encaps (j) : Gives g T T' m i (ChosenMoves.kem (.encaps j 0)) 0 := fun z h => by
  have : did g T T' m i (ChosenMoves.kem (.encaps j 0)) z = (0, { z with made := z.made ++ [((j, 0), 0)] }) := by
    show ((RealKem.encaps kem (z.pk j) 0).1, { z with made := z.made ++ [((j, (RealKem.encaps kem (z.pk j) 0).1), (RealKem.encaps kem (z.pk j) 0).2)] }) = _
    rw [encaps_zero]
  rw [this]
  exact ⟨rfl, h.1, fun y u => (List.mem_append.1 u).elim (h.2 y) fun u => by rw [List.mem_singleton.1 u]⟩
theorem gives_via {Z : Type} {V : Z → Type} {f : (z : Z) → Real Tri (V z)} {t : (z : Z) → V z} (h : ∀ z, Gives g T T' m i (f z) (t z)) (p : Prog Z V α) :
    Gives g T T' m i (p.via f) (eval t p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (h x).bind (ih _)
theorem gives_key (j h) : Gives g T T' m i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    rw [keyOf, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]
    refine .bind' (secret_good _ _) fun k => (gives_more _).bind (.bind' (secret_good _ _) fun k' => (gives_more _).bind ?_)
    rw [mo_half, mo_half]; exact .pure _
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
    exact gives_via (fun z => by cases z <;> exact fun _ h => ⟨rfl, h⟩) _
  | cts c => have := gives_point (g := g) (T := T) (T' := T') (m := m) (i := i) (.hash (.part c.bytes)); rw [pt_hash] at this; exact this
  | send s t j =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind ?_)
    rw [mo_coins, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]; exact gives_encaps _
  | flow j h rid out R => exact (gives_key j h).bind ((gives_point _).bind ((gives_point _).bind ((gives_point _).bind (.pure _))))
  | wide s th =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind ((gives_more _).bind ?_)))
    rw [mo_wide]; exact fun _ h => ⟨wide_zero, h⟩
  | context parts ρ ρ' => have := gives_more (g := g) (T := T) (T' := T') (m := m) (i := i) (.context parts ρ ρ'); rw [mo_context] at this; exact this
  | cohort y ρ => have := gives_more (g := g) (T := T) (T' := T') (m := m) (i := i) (.cohort y ρ); rw [mo_cohort] at this; exact this
theorem calm : Calm (γ g T T' m) T i (asks g T T' m i) where
  old κ x e := by rw [← inner_eq e]; rfl
  cts _ := rfl
  flow j h out := by
    have e (a b) : update (pt g T T' m (.streams 0 (nums h ∅ a b)) : PairStreams) .online (pt g T T' m (.keyed 0 (.pad 0 (marks h ∅ a b)))) = T a b := by
      rw [nums_at, marks_at, pt_streams, pt_pad, if_neg one_ne.symm, if_neg one_ne.symm]; exact update_eq_self ..
    unfold asks; dsimp only
    rw [pt_rising]
    cases out <;> exact e ..
  wide _ _ := rfl
  cohort _ _ := rfl

/-! ## The bytes that a machine notes -/
def Noted (l : Tops) : Prop := ∀ y ∈ l, y.2 = zeros 2
theorem noted_zero {y : Bytes} (z : funs T T' (.hash y) = (0 : Dig)) (ρ ρ') {l} (h : Noted l) : ∃ l', eval (tbl g T T' m) (noting y ρ ρ' l) = ((0 : Rear), l') ∧ Noted l' := by
  refine ⟨l ++ [(⟨(List.ofFn (0 : Dig)).drop 2, 0, ρ, ρ'⟩, (List.ofFn (0 : Dig)).take 2)], (eval_map ..).trans ?_, fun y u => (List.mem_append.1 u).elim (h y) fun u => by
    rw [List.mem_singleton.1 u]; dsimp only; decide +kernel⟩
  show (fun k : Fin 62 => nth (funs T T' (.hash _)) (k + 2), l ++ [(⟨(List.ofFn (funs T T' (.hash _))).drop 2, 0, ρ, ρ'⟩, (List.ofFn (funs T T' (.hash _))).take 2)]) = (_, _)
  rw [z]; exact Prod.ext (congrArg (fun u : ℕ → Fin 256 => fun k : Fin 62 => u (k + 2)) nth_zero) rfl
theorem serve_one (z : Oracle Tri) {l} (h : Noted l) : ∃ l', eval (tbl g T T' m) (serve pk z l) = (ω g T T' m z, l') ∧ Noted l' := by
  rcases z with (z | x) | x
  · exact ⟨l, rfl, h⟩
  · exact ⟨l, eval_map .., h⟩
  cases x with
  | context parts ρ ρ' =>
    rw [serve]; split_ifs with c
    · rw [show ω g T T' m (.inr (.context parts ρ ρ')) = (0 : Rear) from mo_context ..]; exact noted_zero (task_zero _) _ _ h
    · exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_context ..).trans (mo_context ..).symm) rfl), h⟩
  | cohort y ρ =>
    rw [serve]; split_ifs with c
    · rw [show ω g T T' m (.inr (.cohort y ρ)) = (0 : Rear) from mo_cohort ..]; exact noted_zero (cohort_zero _) _ _ h
    · exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_cohort ..).trans (mo_cohort ..).symm) rfl), h⟩
  | coins k t a b => exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_coins ..).trans (mo_coins ..).symm) rfl), h⟩
  | half k a b x => exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_half ..).trans (mo_half ..).symm) rfl), h⟩
  | _ => exact ⟨l, eval_map .., h⟩
theorem serve_all (p : Prog (Oracle Tri) (Oracle.Ans Tri) α) {l} (h : Noted l) : ∃ l', eval (tbl g T T' m) (p.serve (serve pk) l) = (eval (ω g T T' m) p, l') ∧ Noted l' := by
  induction p generalizing l with
  | ret a => exact ⟨l, rfl, h⟩
  | draw q k ih => exact ih _ h
  | ask z k ih =>
    obtain ⟨l₁, e, h₁⟩ := serve_one (g := g) (T := T) (T' := T') (m := m) z h
    obtain ⟨l₂, e', h₂⟩ := ih (ω g T T' m z) h₁
    exact ⟨l₂, (eval_bind ..).trans (by rw [e]; exact e'), h₂⟩

/-! ## Orders -/
theorem key_roster (j : Sit) : keyAt roster j = pk j := key_of j
theorem lists_roster : Lists pk roster 0 := by
  refine ⟨⟨s0, by rw [trio_on0]; exact mem_univ _⟩, ?_, ?_, fun j _ => (congrArg List.length (key_roster j)).trans (pk_length j), fun j _ => key_roster j⟩
  · rw [roster, Keys.Making.Site.bytes, show site.home = 0 from rfl, trio_on0, sorted]; simp [pk_length, zeros]; rfl
  · rw [roster, Keys.Making.Site.bytes, show site.home = 0 from rfl, List.append_assoc]; exact List.take_left' rfl
theorem takes_on {t : Task Tri} (e : t.committee = 0) (e' : target t = 0) : Takes pk kem i t (roster, roster) := by
  unfold Takes; rw [e, e']
  refine ⟨lists_roster, lists_roster, fun x _ y _ w => Keys.Making.Seen.apart x ((names [x]).1 x (.head _)) y ((names [y]).1 y (.head _)) ?_, fun j _ => ?_⟩
  · simp only [ite_self] at w; exact w
  · rw [listing, ite_self, key_roster]; exact pk_length j
theorem shape_make : shape (G := Tri) parts 0 0 = some (tK, []) := by
  rw [parts_eq]
  exact (if_pos ⟨rfl, by rw [listed_all, sorted]; rfl⟩).trans (if_pos ⟨rfl, rfl, listed_all.trans trio_on0.symm, rfl⟩)
theorem shape_batch : shape (G := Tri) partsB 0 0 = some (tb ⟨0, 0, 0, 0, 0⟩, zeros 64) := by
  have sg : ((counted [1, 2]).tail.map (·.val)).toFinset = {1, 2} := by decide +kernel
  refine (if_pos ⟨rfl, by rw [listed_all, sorted]; rfl⟩).trans ((if_pos ⟨?_, rfl⟩).trans ?_)
  · rw [listed_all, sg]; rfl
  · rw [sg, sort_insert (· ≤ ·) (by simp) (by simp), sort_singleton]
theorem key_hash (key : KeyInfo) : eval (tbl g T T' m) (keyHash key) = zeros 64 := by
  unfold keyHash
  rw [eval_bind, eval_bind]
  exact (eval_map ..).trans ((congrArg List.ofFn (hash_other (T := T) (T' := T') (w := "key") (by decide +kernel) _)).trans (List.ofFn_const ..))
theorem lookup_map {d : Desk Tri} {R n key y} (h : d.named.lookup n = some (key, y)) : (keptOf R d).lookup n = some (key, R) := by
  unfold keptOf
  generalize d.named = l at h
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    rw [List.map_cons, List.lookup_cons] at *
    split at h <;> rename_i c <;> simp only [c]
    exacts [congrArg (fun z => some (z.1, R)) (Option.some.inj h), ih h]
theorem cohort_at (y) : eval (tbl g T T' m) (fn (hashIn "cohort" [y])) = (0 : Dig) := cohort_zero _
theorem zeros_eq : zeros 64 = List.ofFn (0 : Dig) := (List.ofFn_const ..).symm
theorem order_at {key : KeyInfo} {d : Desk Tri} {x : Command (types Tri Unit) ⊕ Bid} (h : x = .inr opening ∨ (∃ p y, x = .inr (.feed p y) ∧ ∀ k z, y = .sign k z → ((decodeParts z).getD []).length ≠ 3) ∨
    x = .inr batching ∧ key.committee = 0 ∧ (∃ y, d.named.lookup (zeros 64) = some (key, y)) ∨ ∃ r, x = .inl r) :
    eval (tbl g T T' m) (x.elim (pure ∘ .inl) fun b => .inr <$> order pk kem i (keptOf roster d) b : Octets Tri (Command (types Tri Unit) ⊕ Order Tri)) = orderBy key x := by
  have c : Tri.committee i = 0 := by revert i; decide
  obtain rfl | ⟨p, y, rfl, pl⟩ | ⟨rfl, home, y, look⟩ | ⟨r, rfl⟩ := h
  · have e : decodeParts (encode parts) = some parts := decode_short (by rw [parts_eq]; decide +kernel)
    have k : ((parts.getD 1 []).headD 0).val = 1 := by rw [parts_eq]; rfl
    have b : Brief parts ∧ Brief [encode parts] := by rw [parts_eq]; unfold Brief; decide +kernel
    dsimp only [Sum.elim_inr, opening]
    rw [eval_map]
    simp only [order, e, Option.getD_some, k, c, if_true, ne_eq, show ¬ (1 = 3) by decide, not_false_eq_true, true_or, if_false]
    unfold startOn
    rw [eval_bind, eval_bind, cohort_at]
    dsimp only
    rw [if_pos ⟨by rw [parts_eq]; exact zeros_eq, nofun, b⟩, shape_make]
    exact congrArg Sum.inr (if_pos ⟨trivial, takes_on rfl rfl⟩)
  · cases y <;> first | rfl | exact congrArg Sum.inr (if_neg (pl _ _ rfl))
  · have e : decodeParts (encode partsB) = some partsB := decode_short (by decide +kernel)
    have k : ((partsB.getD 1 []).headD 0).val = 2 := rfl
    have n : partsB.getD 5 [] = zeros 64 := rfl
    have b : Brief partsB ∧ Brief [encode partsB] := by unfold Brief; decide +kernel
    dsimp only [Sum.elim_inr, batching]
    rw [eval_map]
    simp only [order, e, Option.getD_some, k, n, Option.none_or, lookup_map look, Option.map_some, Option.elim_some, home, ne_eq, show ¬ (2 = 1) by decide, show ¬ (2 = 3) by decide, if_false,
      not_false_eq_true, Option.isSome_none, Bool.false_eq_true, or_self, if_true]
    unfold startOn
    rw [eval_bind, eval_bind, cohort_at]
    dsimp only
    rw [if_pos ⟨zeros_eq, nofun, b⟩, shape_batch]
    dsimp only
    rw [eval_map, key_hash]
    exact congrArg Sum.inr (if_pos ⟨rfl, takes_on home home⟩)
  · rfl
theorem eval_linked (bad z) (p : Octets Tri α) : eval (tbl g T T' m) ((onOracles p).serve ((onBytes kem Tri).link bad i) z) = (eval (tbl g T T' m) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _

theorem followsAt {key : KeyInfo} (m : Mac) : Follows key (tbl g T T' m) (asks g T T' m) := fun c i x h hb => by
  intro y
  obtain ⟨e, gd⟩ := gives_via (gives_wish (g := g) (T := T) (T' := T') (m := m) (i := i)) ((c.state i).1.1.2.step i W (orderBy key x)) (c.state i).1.2 ⟨h.pk i, h.made i⟩
  obtain ⟨l, sv, nt⟩ := serve_all (g := g) (T := T) (T' := T') (m := m) ((((c.state i).1.1.2.step i W (orderBy key x)).via (Wish.real i 0 0)).serve (RealKem.Purse.use kem i) (c.state i).1.2) (h.tops i)
  obtain ⟨hm, kp⟩ := kept_eval (asks g T T' m i) (step_kept (W := W) (h.homed i) (orderBy key x) fun p t s parts about u => .inl (by
    obtain rfl | ⟨_, _, rfl, -⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩, -⟩ := hb <;> cases u <;> rfl))
  refine ⟨(did g T T' m i (((c.state i).1.1.2.step i W (orderBy key x)).via (Wish.real i 0 0)) (c.state i).1.2).2, (l, (c.state i).2.2.after y.1), ?_,
    fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u), fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, fun l => by
      obtain rfl | ⟨_, _, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, v⟩ := hb
      exacts [(nomatch l), (nomatch l), (nomatch l), v]⟩, eval_bind, eval_bind]
    have : eval (tbl g T T' m) (((onBytes kem Tri).step i 0 x () (c.state i)).serve ((onBytes kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), (((0, 0), y.2), (did g T T' m i (((c.state i).1.1.2.step i W (orderBy key x)).via (Wish.real i 0 0)) (c.state i).1.2).2), l, (c.state i).2.2.after y.1), c.shared) := by
      refine (eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, h.pk i, h.kept i, order_at (key := key) (hb.imp_right (·.imp_right (·.imp_right (·.1)))), eval_map, h.zero i]
      erw [sv]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), (((0, 0), z.2), _), l, (keptOf _ _).after z.1)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j, nt, h.tops j, hm, h.homed j, by rw [h.kept]; exact kp, h.kept j]
theorem tablePart : TablePart := fun g T T' key => ⟨funs T T', spares T T', fun m => ⟨γ g T T' m, asks g T T' m, valued, fun _ => calm, fun p => by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact Run.eval_mem _ _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩, followsAt m⟩⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
