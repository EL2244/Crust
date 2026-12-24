import MoulinMajority.Sealed.Identify.Proof.SeekWorldGuard
import MoulinMajority.Sealed.Identify.Proof.SureGive
/-! # A clash of sums passes the last step -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (types pairOf mine corruptPairs serve_bind' serve_nest pair_swap pair_opened lookup_keys mem_opened Open via_call' mean_ret mean_sample)
open MoulinMajority.Threshold (serve_map' via_serve')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β γ : Type} {D : Form G V}

/-- The answers of keys and oracles. -/
def real (K : Keys G) (x : Svc G) : On G x.Ans := Prod.fst <$> withKeys x K
theorem serve_real (K : Keys G) (p : Served G α) : p.serve withKeys K = (·, K) <$> p.via (real K) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    have e : withKeys x K = (·, K) <$> real K x := by
      cases x <;> first | rfl | (simp only [real, withKeys, Functor.map_map])
    show withKeys x K >>= _ = _ <$> (real K x >>= _)
    rw [_root_.map_bind]
    exact (congrArg (· >>= _) e).trans ((bind_map_left ..).trans (congrArg _ (funext ih)))
theorem noDraw_real (K : Keys G) (x : Svc G) : NoDraw (real K x) := by
  refine noDraw_map _ ?_
  cases x with
  | want i x => exact noDraw_map _ (Sure.noDraw_real ..)
  | ask x => exact fun _ => trivial
  | ora | side => exact fun _ => trivial
  | key | hedge => trivial
variable (g : Table G) (K : Keys G)
def mk (l : Label) (a b : Party G) (v : Dig) : Mark := g (.inr (.keyed (K.1 (pairOf a b)) (.mark l a b v)))
def sealedBy (e : Entry G) : Closed := ((others e.2.2.1 e.2.2.2.1).map fun j => mk g K e.1 e.2.2.2.1 j e.2.1, [],
  List.ofFn (first48 (g (.inr (.cover e.1 (total ((others e.2.2.1 e.2.2.2.1).map fun j => mk g K e.1 j e.2.2.2.1 e.2.1)) e.2.1 e.2.2.2.1)))))
theorem under_zero (s : Stream) : under s (List.replicate 48 0 ++ []) = List.ofFn (first48 s) := by
  refine List.ext_getElem (by simp [under]) fun k a b => ?_
  have : k < 2 ^ 25 := by simp at b; omega
  simp only [under, List.append_nil, List.getElem_mapIdx, List.getElem_replicate, List.getElem_ofFn, first48, Moulin.Engine.nth, this, dif_pos]
  exact Fin.ext (by simp only [Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.zero_xor])
theorem real_close (e : Entry G) : eval (fun x => eval g (real K x)) (wish e.2.2.2.1 (.close e.1 e.2.1 e.2.2.1 false [])) = sealedBy g K e := by
  show eval g (real K (.want _ (.close ..))) = _
  simp only [real, withKeys, Want.real, eval_map, eval_bind, eval_mapM, Bool.false_eq_true, if_false, eval_pure, under_zero, sealedBy]
  have : eval g ((others e.2.2.1 e.2.2.2.1).mapM fun j => at' (.keyed (K.1 (pairOf e.2.2.2.1 j)) (.mark e.1 j e.2.2.2.1 e.2.1))) =
      (others e.2.2.1 e.2.2.2.1).map fun j => mk g K e.1 j e.2.2.2.1 e.2.1 := (eval_mapM ..).trans (List.map_congr_left fun j _ => by rw [mk, pair_swap j]; rfl)
  exact congrArg (fun x => (_, [], List.ofFn (first48 (g (.inr (.cover e.1 (total x) e.2.1 e.2.2.2.1)))))) this
theorem real_tag {L : Traces G} {E : List (Entry G)} {e} (f : Fair L E e) {j} (m : j ∈ others e.2.2.1 e.2.2.2.1) :
    eval (fun x => eval g (real K x)) (tagOf (E.map fun e => (e, sealedBy g K e)) e j) = mk g K e.1 j e.2.2.2.1 e.2.1 := by
  obtain ⟨l, v, s, i, y⟩ := e
  have m := mem_erase.1 ((mem_sort _).1 m)
  unfold tagOf; dsimp only; split_ifs with c
  · have : ¬ Shut (pairOf i j) := fun u => shut_iff.1 u (mem_opened.1 (pair_swap i j ▸ pair_opened c i)).2
    show g (.inr (.keyed (if Shut (pairOf i j) then 0 else K.1 (pairOf i j)) (.mark l j i v))) = _
    rw [if_neg this, mk, pair_swap j i]
  · obtain ⟨y', u⟩ := f.2.2.2.2 j (mem_sdiff.2 ⟨m.2, c⟩)
    obtain ⟨z, q⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun z : Entry G × Closed => decide (z.1.1 = l ∧ z.1.2.1 = v ∧ z.1.2.2.1 = s ∧ z.1.2.2.2.1 = j)).2
      ⟨_, List.mem_map_of_mem (f := fun e => (e, sealedBy g K e)) u, by simp⟩)
    obtain ⟨⟨l', v', s', j', _⟩, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some q)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : l' = l ∧ v' = v ∧ s' = s ∧ j' = j := by simpa using List.find?_some q
    rw [eval_pure, q, Option.bind_some]
    exact congrArg (Option.getD · 0) (Seen.lookup_zip (fun k => mk g K l' j' k v') ((mem_sort _).2 (mem_erase.2 ⟨m.1.symm, (mem_sdiff.1 f.1).1⟩)))
theorem real_tested {R : List (Read G)} {L : Traces G} (t : ∀ x ∈ L, x.2 = g (.inr (.hash x.1))) (f : ∀ e ∈ sums R, Fair L (sums R) e) {l v s i y}
    (m : Read.sum l v s i y ∈ R) (c : (Read.sum l v s i y).Clash g fun i j => K.1 (pairOf i j)) : eval g ((tested R L).via (real K)) = true := by
  have m : (l, v, s, i, y) ∈ sums R := List.mem_filterMap.2 ⟨_, m, rfl⟩
  rw [eval_via]
  unfold tested; dsimp only
  generalize sums R = E at f m
  split
  · cases m
  rw [if_pos f, eval_bind, eval_mapM, if_pos (by exact List.map_congr_left fun x u => (t x u).symm), eval_bind, eval_map, eval_mapM, eval_mapM]
  rename_i a E
  have z : (a :: E).map (fun e => eval (fun x => eval g (real K x)) ((e, ·) <$> wish e.2.2.2.1 (.close e.1 e.2.1 e.2.2.1 false []))) = (a :: E).map fun e => (e, sealedBy g K e) :=
    List.map_congr_left fun e _ => (eval_map ..).trans (congrArg (e, ·) (real_close g K e))
  rw [z]
  refine List.any_eq_true.2 ⟨_, List.mem_map_of_mem (List.mem_map_of_mem m), ?_⟩
  have y' : eval (fun x => eval g (real K x)) ((others s i).mapM (tagOf ((a :: E).map fun e => (e, sealedBy g K e)) (l, v, s, i, y))) = (others s i).map fun j => mk g K l j i v :=
    (eval_mapM ..).trans (List.map_congr_left fun j u => real_tag g K (f _ m) u)
  show eval _ (opens _ _) = true
  rw [opens, eval_bind]; dsimp only; rw [y']
  have e : ((others s i).map fun j => mk g K l j i v) = (others s i).map fun j => g (.inr (.keyed (K.1 (pairOf i j)) (.mark l j i v))) :=
    List.map_congr_left fun j _ => by rw [mk, pair_swap]
  refine decide_eq_true ⟨e ▸ c.1, congrArg List.ofFn (funext fun k => ?_)⟩
  show g (.inr (.cover l y v i)) _ = g (.inr (.cover l (total _) v i)) _
  rw [e]; exact c.2 _ k.2
theorem any_clash {keys} {R : List (Read G)} (h : fixed g (anyOf (Read.test false keys) R) true ≠ 0) : ∃ l v s i y, Read.sum l v s i y ∈ R ∧ (Read.sum l v s i y).Clash g keys := by
  induction R with
  | nil => exact (h (by simp [anyOf, fixed_pure])).elim
  | cons a R ih =>
    by_contra no
    obtain ⟨c, e, -⟩ := any_true g (test_sure g keys false) R
    have : c = false := by
      by_contra u
      obtain ⟨l, v, s, i, y, m, w⟩ := ih (by rw [e, Bool.not_eq_false] at *; simp [u])
      exact no ⟨l, v, s, i, y, .tail _ m, w⟩
    subst this
    have : fixed g (a.test false keys) = .pure false := by
      cases a with
      | tag => rfl
      | sum l v s i y =>
        have e := fixed_mapM g (fun j => at' (.keyed (keys i j) (.mark l j i v))) _ (fun _ => rfl) (others s i)
        simp only [Read.test, Bool.false_eq_true, if_false]
        rw [fixed_bind, fixed_map, e, PMF.pure_map, PMF.pure_bind]
        exact congrArg PMF.pure (decide_eq_false fun u => no ⟨l, v, s, i, y, .head _, u.1, fun k hk => congrFun u.2 ⟨k, hk⟩⟩)
    rw [anyOf, fixed_bind, this, PMF.pure_bind, fixed_bind, e, PMF.pure_bind] at h
    exact h (by simp [fixed_pure])
/-- The test on sums, where the log is true and the entries are fair. -/
def checked (y : Out G α) (c : Config (layered D)) : On G Bool := do
  let u ← y.2.mapM fun x => at' (.hash x.1)
  if u = y.2.map (·.2) ∧ ∀ e ∈ sums y.1.2, Fair y.2 (sums y.1.2) e then anyOf (Read.test false fun i => (c.state i).1.2.1) y.1.2 else pure false
theorem fixed_checked (y : Out G α) (c : Config (layered D)) : fixed g (checked y c) = fixed g (if (y.2.map fun x => (g (.inr (.hash x.1)) : Dig)) = y.2.map (·.2) ∧
    ∀ e ∈ sums y.1.2, Fair y.2 (sums y.1.2) e then anyOf (Read.test false fun i => (c.state i).1.2.1) y.1.2 else pure false) := by
  rw [checked, fixed_bind, fixed_mapM g (fun x : Hashed G × Dig => at' (.hash x.1)) _ fun _ => rfl, PMF.pure_bind]
theorem enters : Enters := fun G V α D A cert => by
  have := countable_oracle (G := G)
  refine le_trans (b := (Game.on (Oracle.law G) (start' D) (model D).answer checked).chance A) ?_ ?_
  · simp only [chance_on, play_eq]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    have := lazy_le (Oracle.law G) ((model D).play G.corrupt A >>= fun r => anyOf (Read.test false fun i => (r.2.state i).1.2.1) r.1.1.2)
      ((model D).play G.corrupt A >>= fun r => checked r.1 r.2) (pure false) 1 0 fun g => by
        rw [fixed_bind, fixed_bind, bind_true, bind_true, one_mul, add_zero]
        exact (avg_le_avg fun y m => by rw [fixed_checked, if_pos ⟨List.map_congr_left fun x u => ((cert g y m).1 x u).symm, (cert g y m).2⟩]).trans le_self_add
    simpa [lazy_pure] using this
  rw [keyed, testing_on]
  refine on_le _ (fun _ c s => c.log = s.1.log ∧ c.state = fun i => ((mine s.1.recs i, fun j => s.2.1 (pairOf i j), s.2.2 i), s.1.desk i))
    (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => ?_) A
  · have (K : Keys G) : (opening' D).serve withKeys K = lifted (D.driver.serve Sessions.core GameState.init) >>= fun y => pure (let l := y.2.2.stored.filter (y.1.2 ·.2.1)
        (((l.map (·.2.1), y.1.1), fun i => if i ∈ G.corrupt then some ((mine l i, fun j => K.1 (pairOf i j), K.2 i), {}) else none),
        ⟨⟨(l.map (·.2.1), y.1.1), G.corrupt.toList.map .corrupt⟩, l, fun _ => {}⟩), K) := by
      rw [opening', serve_bind', serve_aside, bind_map_left]
      refine congrArg _ (funext fun y => (Law.serve_bind ..).trans ?_)
      rw [serve_keys' K _ fun p m => (mem_opened.1 m).2]
      refine (Law.serve_bind ..).trans ?_
      rw [serve_hedges K fun i => i]
      refine congrArg (fun u => Prog.ret (((_, u), _), K)) (funext fun i => ?_)
      split_ifs with c
      · simp only [lookup_keys K.1 (pair_opened c _), Option.getD_some, if_pos c]
      · rfl
    simp only [this, start', Sessions.mean_map, Sessions.mean_bind, mean_ret, mean_sample, avg_pair]
    rw [Sessions.avg_swap]
    refine avg_le_avg fun K _ => ?_
    rw [Sessions.avg_swap]
    exact avg_le_avg fun H _ => avg_le_avg fun y _ => h _ _ _ ⟨rfl, rfl⟩
  · obtain ⟨w, st, ⟨⟩⟩ := c
    obtain ⟨⟨w', l, d⟩, K⟩ := s
    obtain ⟨rfl, rfl⟩ : w = w' ∧ st = _ := e
    cases x with
    | oracle z => rcases z with z | z <;> exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      rw [Model.answer, if_neg fun u => u.1]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | ideal _ x => exact x.elim
    | step i run x =>
      rw [Model.answer, Law.nest, moving']
      by_cases u : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      have := serve_wants K i ((d i).step i D (mine l i) x)
      show avg (fixed g (Prog.serve _ (onOracles (_ <$> Prog.via _ _)) () >>= _)) F ≤ avg (fixed g (_ <$> Prog.serve withKeys (_ <$> _) K)) F'
      rw [serve_map', this, onOracles, via_serve']
      erw [Sessions.serve_plain (fun x => call x)]
      simp only [Sessions.mean_map, Sessions.mean_bind, via_call']
      refine avg_le_avg fun y _ => (avg_pure ..).trans_le (h _ _ _ ⟨rfl, funext fun j => ?_⟩)
      by_cases e : j = i
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]; exact @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
  · rw [serve_real, bind_map_left, fixed_checked, show ∀ p : On G Bool, (p >>= fun a => pure a) = p from bind_pure,
      fixed_eval g (noDraw_via (noDraw_tested ..) (noDraw_real _))]
    split_ifs with c'
    swap; · exact le_of_eq_of_le (by simp [fixed_pure]) zero_le
    by_cases z : fixed g (anyOf (Read.test false fun i => (c.state i).1.2.1) f.1.2) true = 0
    · exact z.trans_le zero_le
    obtain ⟨l, v, S, i, y, m, w⟩ := any_clash g z
    rw [e.2] at w
    rw [real_tested g s.2 (fun x u => (List.map_inj_left.1 c'.1 x u).symm) c'.2 m w, PMF.pure_apply_self]
    exact PMF.coe_le_one _ _
end MoulinMajority.Sealed.Identify.Seek
