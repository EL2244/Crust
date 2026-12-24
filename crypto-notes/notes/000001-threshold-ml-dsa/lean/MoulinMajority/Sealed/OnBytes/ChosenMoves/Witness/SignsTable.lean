import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsTableBase
/-! # The steps of the game at the table of the run that signs after a move -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinMajority.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open RealKem (Purse)
open MoulinMajority.Sessions (pairOf)
open MoulinMajority.Byte (encode_nil encode_cons lenBytes_lt decode_encode le_length)
open MoulinMajority.ByteMove.Hand.Mach (e3 e3_of point_e3 on_zero_iff act_tK)
open MoulinMajority.ByteMove.Hand.Walk (sort0 sort1)
open MoulinMajority.Witness.More (fineTable)
namespace Next
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac) (i : Sit)

/-- The calls of OnBytes/Process under the names κ. -/
def inner (κ : Ring Tri) : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z | .inl z => g z | .inr y => unspot i κ y (pt g T T' m (spot i κ y))
/-- The answers to party i. -/
def asks : (x : Wish Tri) → x.Ans
  | .old κ x => eval (inner g T T' m i κ) (x.real i 0 0)
  | .cts _ => 0
  | .send .. => 0
  | .flow j h rid out R => let x := if out then (i, j) else (j, i)
    update (pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run rid (rising h R (pairOf i j))))) (nums h R x.1 x.2))) .online (mo g T T' m (fun _ => []) (.pad 0 rid (marks h R x.1 x.2)))
  | .wide .. => 0
  | .context .. => 0
  | .cohort y ρ => mo g T T' m (fun _ => []) (.cohort y ρ)
def did (p : Real Tri α) (b : Purse Tri) : α × Purse Tri := eval (ω g T T' m) (p.serve (RealKem.Purse.use kem i) b)
def Yields (p : Real Tri α) (a : α) : Prop := ∀ b, Good b → (did g T T' m i p b).1 = a ∧ Good (did g T T' m i p b).2
variable {g T T' m i}
theorem did_bind (p : Real Tri α) (f : α → Real Tri β) (b) : did g T T' m i (p >>= f) b = did g T T' m i (f (did g T T' m i p b).1) (did g T T' m i p b).2 := by
  unfold did; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem Yields.pure (a : α) : Yields g T T' m i (pure a) a := fun _ h => ⟨rfl, h⟩
theorem Yields.bind {p : Real Tri α} {f : α → Real Tri β} {a b} (h : Yields g T T' m i p a) (h' : Yields g T T' m i (f a) b) : Yields g T T' m i (p >>= f) b := fun z u => by
  rw [did_bind, (h z u).1]; exact h' _ (h z u).2
theorem Yields.bind' {p : Real Tri α} {f : α → Real Tri β} {b} (h : ∀ z, Good z → Good (did g T T' m i p z).2) (h' : ∀ a, Yields g T T' m i (f a) b) :
    Yields g T T' m i (p >>= f) b := fun z u => by rw [did_bind]; exact h' _ _ (h z u)
theorem gives_point (x : Spot Tri) : Yields g T T' m i (point x) (pt g T T' m x) := fun _ h => ⟨rfl, h⟩
theorem gives_more (x : More Tri) : Yields g T T' m i (more x) (mo g T T' m (fun _ => []) x) := fun _ h => ⟨rfl, h⟩
theorem secret_good (j c z) (h : Good z) : Good (did g T T' m i (ChosenMoves.kem (.secret j c)) z).2 := h
theorem gives_encaps (j) : Yields g T T' m i (ChosenMoves.kem (.encaps j 0)) 0 := fun z h => by
  have : did g T T' m i (ChosenMoves.kem (.encaps j 0)) z = (0, { z with made := z.made ++ [((j, 0), 0)] }) := by
    show ((RealKem.encaps kem (z.pk j) 0).1, { z with made := z.made ++ [((j, (RealKem.encaps kem (z.pk j) 0).1), (RealKem.encaps kem (z.pk j) 0).2)] }) = _
    rw [encaps_zero]
  rw [this]
  exact ⟨rfl, h.1, fun y u => (List.mem_append.1 u).elim (h.2 y) fun u => by rw [List.mem_singleton.1 u]⟩
theorem gives_via {Z : Type} {V : Z → Type} {f : (z : Z) → Real Tri (V z)} {t : (z : Z) → V z} (h : ∀ z, Yields g T T' m i (f z) (t z)) (p : Prog Z V α) :
    Yields g T T' m i (p.via f) (eval t p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (h x).bind (ih _)
theorem gives_key (j h) : Yields g T T' m i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    rw [keyOf, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]
    refine .bind' (secret_good _ _) fun k => (gives_more _).bind (.bind' (secret_good _ _) fun k' => (gives_more _).bind ?_)
    rw [mo_half, mo_half]; exact .pure _
theorem gives_keys (κ : Ring Tri) (l : List Sit) : Yields g T T' m i (l.mapM fun j => (j, ·) <$> keyOf i 0 j (κ j)) (l.map (·, 0)) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact Yields.bind (Yields.bind (gives_key j _) (.pure _)) (ih.bind (.pure _))
theorem gives_wish (x : Wish Tri) : Yields g T T' m i (x.real i 0 0) (asks g T T' m i x) := by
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
  | cts c => have := gives_point (g := g) (T := T) (T' := T') (m := m) (i := i) (.hash (.part c.bytes)); rw [pt_part] at this; exact this
  | send s t j =>
    refine Yields.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind ?_)
    rw [mo_coins, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]; exact gives_encaps _
  | flow j h rid out R => exact (gives_key j h).bind ((gives_point _).bind ((gives_point _).bind ((gives_more _).bind (.pure _))))
  | wide s th =>
    refine Yields.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind ((gives_more _).bind ?_)))
    rw [mo_wide]; exact fun _ h => ⟨wide_zero, h⟩
  | context parts ρ ρ' => have := gives_more (g := g) (T := T) (T' := T') (m := m) (i := i) (.context parts ρ ρ'); rw [mo_context] at this; exact this
  | cohort y ρ => exact gives_more _
theorem flow_make (hT : Plain tK T) (h : Option (Handle Tri)) (n) {a b : Sit} (u : a ∈ Tri.members 0 ∨ b ∈ Tri.members 0) :
    update (pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run 0 n))) (nums h ∅ a b))) .online (mo g T T' m (fun _ => []) (.pad 0 0 (marks h ∅ a b))) = T a b := by
  have rk : pt g T T' m (.keyed 0 (.run 0 n)) = (0 : Dig) := (pt_run ..).trans (funext fun _ => ite_self _)
  rw [rk]
  by_cases c : a ∈ Tri.members 0 ∧ b ∈ Tri.members 0
  · have p : Proper h ∅ a b := .inl ⟨((mem_filter.1 c.1).2).trans (mem_filter.1 c.2).2.symm, by simp, by
      have := c.1; have := c.2; revert a b; decide⟩
    obtain ⟨a, rfl⟩ : ∃ x, e3 x = a := ⟨_, e3_of c.1⟩
    obtain ⟨b, rfl⟩ : ∃ x, e3 x = b := ⟨_, e3_of c.2⟩
    rw [nums, marks, if_pos p, if_pos p, if_pos rfl, number_empty, number_empty, point_e3, point_e3, Nat.add_zero, Nat.add_zero, pad_make]
    funext v
    by_cases w : v = .online
    · subst w; rw [update_self]
    · rw [update_of_ne w, streams_make hT _ _ _ w]
  · have p : ¬ Proper h ∅ a b := by
      rintro (⟨x, -⟩ | ⟨-, x, -⟩)
      · exact c (by simp only [Setup.members, mem_filter, mem_univ, true_and] at u ⊢; omega)
      · simp at x
    rw [nums, marks, if_neg p, if_neg p, streams_off, pad_off, hT.1 a b (.inr (by rw [act_tK]; tauto))]
    exact update_eq_self ..
theorem flow_move (h : Option (Handle Tri)) (R) {a b : Sit} {p : Sit × Sit} (e : p = (a, b) ∨ p = (b, a)) :
    update (pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run one (rising h R p)))) (nums h R a b))) .online (mo g T T' m (fun _ => []) (.pad 0 one (marks h R a b))) = (0 : PairStreams) := by
  have s : pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run one (rising h R p)))) (nums h R a b)) = (0 : PairStreams) := by
    by_cases c : Proper h R a b
    · refine streams_one ?_ _
      have q : Proper h R p.1 p.2 := by rcases e with rfl | rfl; exacts [c, c.symm]
      obtain ⟨y, w⟩ : ∃ y, inParts (rising h R p) = some y := by unfold rising; split_ifs; exacts [parts_some q.symm, parts_some q]
      rw [pt_run, w]; rfl
    · rw [nums, if_neg c, streams_off]
  rw [s, pad_one]; exact update_eq_self ..
theorem quiet (hT : Plain tK T) : Quiet g T i (asks g T T' m i) where
  ora _ _ := rfl
  view _ _ _ _ := pt_view ..
  part _ _ _ _ := pt_part _
  rid _ t t' u k e r := by
    show pt g T T' m (.hash (.rid u.parts u.row)) = _
    rw [e]; exact pt_rid k r
  cohort ρ h := mo_cohort _ (lists_roster h)
  cts _ := rfl
  nonce _ s := (eval_bind ..).trans (pt_nonce ..)
  due _ v s := by
    refine (eval_map ..).trans (decide_eq_true ?_)
    rw [eval_mapM]
    exact (total_zero _).symm.trans (congrArg total (List.map_congr_left fun j _ => (pt_mark ..).symm))
  check κ j v x p u w := by
    have e : peer i (.echo j i v (.inl x)) = j := by unfold peer; dsimp only; split_ifs with c; exacts [c.symm, rfl]
    obtain ⟨y, z⟩ := parts_some p
    refine (eval_map ..).trans (decide_eq_true ?_)
    show _ = pt g T T' m (.keyed _ (.echo (marks (κ (peer i (.echo j i v (.inl x)))) κ.new j i) v (.inl x)))
    rw [e]; exact (pt_echo _ _ z x u w).symm
  make hi j h out := by cases out; exacts [flow_make hT h _ (.inr hi), flow_make hT h _ (.inl hi)]
  move j h out := by cases out; exacts [flow_move h _ (pair_cases i j).symm, flow_move h _ (pair_cases i j)]
  wide _ _ := rfl
theorem at1_of {j : Sit} (h : j ∈ new) : ∃ a : Fin 3, Tri.point j = a.val + 1 ∧ at1 (a.val + 1) = j := by revert j; decide
theorem streams_batch {key} (hT : Plain (tB key) T') {a b : Sit} (u : a ∈ new ∨ b ∈ new) (h : Option (Handle Tri)) {p : Sit × Sit} (e : p = (a, b) ∨ p = (b, a)) :
    pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run two (rising h ∅ p)))) (nums none ∅ a b)) = T' a b := by
  by_cases c : a ∈ new ∧ b ∈ new
  · have q (h) : Proper h ∅ a b := .inl ⟨((mem_filter.1 c.1).2).trans (mem_filter.1 c.2).2.symm, by simp, by
      have := c.1; have := c.2; clear e u c; revert a b; decide⟩
    have q' : Proper h ∅ p.1 p.2 := by rcases e with rfl | rfl; exacts [q h, (q h).symm]
    obtain ⟨y, w⟩ : ∃ y, inParts (rising h ∅ p) = some y := by unfold rising; split_ifs; exacts [parts_some q'.symm, parts_some q']
    have rk : pt g T T' m (.keyed 0 (.run two (rising h ∅ p))) = two := by rw [pt_run, w]; rfl
    obtain ⟨x, x₁, x₂⟩ := at1_of c.1
    obtain ⟨z, z₁, z₂⟩ := at1_of c.2
    rw [rk, nums, if_pos (q none), number_empty, number_empty, x₁, z₁, streams_two, x₂, z₂]
  · have p : ¬ Proper (none : Option (Handle Tri)) ∅ a b := by
      rintro (⟨x, -⟩ | ⟨-, x, -⟩)
      · exact c (by simp only [Setup.members, mem_filter, mem_univ, true_and] at u ⊢; omega)
      · simp at x
    rw [nums, if_neg p, streams_off, hT.1 a b (.inr (by
      rw [show MoulinMajority.ByteMove.Hand.act (tB key) = new from union_empty _]; tauto))]
theorem calm {key} (hT : Plain (tB key) T') : Calm T' i (asks g T T' m i) where
  opening _ _ _ _ := pt_opening ..
  next _ _ _ := pt_next ..
  named _ t u e r := by
    show pt g T T' m (.hash (.rid u.parts u.row)) = _
    rw [e]; exact pt_named r
  streams hi κ j e := by
    show pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run two (rising _ κ.new (pairOf i j))))) (nums none ∅ i j)) = _ ∧
      pt g T T' m (.streams (pt g T T' m (.keyed 0 (.run two (rising _ κ.new (pairOf i j))))) (nums none ∅ j i)) = _
    rw [e]
    exact ⟨streams_batch hT (.inl hi) _ (pair_cases i j), streams_batch hT (.inr hi) _ (pair_cases i j).symm⟩
  dither _ x y z c := (congrArg (ditherAt i) (pt_dither x y z c ((point_le i).trans_lt (by norm_num)))).trans (MoulinMajority.Sealed.Keys.ditherAt_zero i)
  audit _ rid word := pt_audit ..

/-! ## The bytes that a machine notes -/
theorem serve_one (z : Oracle Tri) {l} (h : Noted l) : ∃ l', eval (tbl g T T' m) (serve pk z l) = (ω g T T' m z, l') ∧ Noted l' := by
  rcases z with (z | x) | x
  · exact ⟨l, rfl, h⟩
  · exact ⟨l, eval_map .., h⟩
  cases x with
  | context parts ρ ρ' =>
    rw [serve]; split_ifs with c
    · have z : funs T T' (.hash (encode (label "task" :: parts))) = (0 : Dig) := hs_zero' (w := "task") (by decide +kernel) (by decide +kernel) (by decide) _
      have ne : ρ ≠ ρ' := by
        unfold further at c; dsimp only at c; split_ifs at c with u
        · obtain ⟨S, key, rfl, n⟩ := u; exact (n.2.2.2.2 rfl).2
        · cases c
      refine ⟨l ++ [(⟨(List.ofFn (0 : Dig)).drop 2, 0, ρ, ρ'⟩, (List.ofFn (0 : Dig)).take 2)], (eval_map ..).trans ?_, fun y u => (List.mem_append.1 u).elim (h y) fun u => by
        rw [List.mem_singleton.1 u, topOf, if_neg ne]; dsimp only; decide +kernel⟩
      rw [show eval (tbl g T T' m) (fn (.hash (encode (label "task" :: parts)))) = (0 : Dig) from z]; exact Prod.ext ((congrArg (fun u : ℕ → Fin 256 => fun k : Fin 62 => u (k + 2)) nth_zero).trans (mo_context ..).symm) rfl
    · exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_context ..).trans (mo_context ..).symm) rfl), h⟩
  | cohort y ρ =>
    rw [serve]; split_ifs with c
    · have z : funs T T' (.hash (encode [label "cohort", y])) = hashAt ρ := hs_cohort' c
      refine ⟨l ++ [(⟨(List.ofFn (hashAt ρ)).drop 2, 0, ρ, ρ⟩, (List.ofFn (hashAt ρ)).take 2)], (eval_map ..).trans ?_, fun y u => (List.mem_append.1 u).elim (h y) fun u => by
        rw [List.mem_singleton.1 u, topOf, if_pos rfl]; rfl⟩
      rw [show eval (tbl g T T' m) (fn (.hash (encode [label "cohort", y]))) = hashAt ρ from z]; exact Prod.ext ((funext fun k => dif_pos (by omega)).trans (mo_cohort _ c).symm) rfl
    · exact ⟨l, eval_map .., h⟩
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
theorem key_hash (key) : eval (tbl g T T' m) (keyHash key) = zeros 64 := by
  unfold keyHash
  rw [eval_bind, eval_bind]
  exact (congrArg List.ofFn (hs_zero' (w := "key") (by decide +kernel) (by decide +kernel) (by decide) _)).trans (List.ofFn_const ..)
theorem cohort_at {ρ} (h : ρ ≤ 1) : eval (tbl g T T' m) (fn (hashIn "cohort" [roster ρ])) = hashAt ρ := hs_cohort' (lists_roster h)
theorem order_at {d : Desk Tri} {b o} (h : Gives i d b o) : eval (tbl g T T' m) (order pk kem i (keptOf (roster (Tri.committee i)) d) b) = o := by
  cases h with
  | feed => rfl
  | make hi =>
    have c : Tri.committee i = 0 := (mem_filter.1 hi).2
    obtain ⟨e, b₁, b₂⟩ := parts_fit (t := tK) (.inl rfl)
    have k : (((partsOf tK).getD 1 []).headD 0).val = 1 := rfl
    simp only [order, e, Option.getD_some, k, c, if_true, ne_eq, show ¬ (1 = 3) by decide, not_false_eq_true, true_or, if_false]
    unfold startOn
    rw [eval_bind, eval_bind, cohort_at (by omega)]
    dsimp only
    rw [if_pos ⟨rfl, nofun, b₁, b₂⟩, shape_make]
    exact if_pos ⟨trivial, takes_on (by omega) (by omega) rfl rfl good_make⟩
  | hand key y hi home look =>
    have c : Tri.committee i = 0 := (mem_filter.1 hi).2
    obtain ⟨e, b₁, b₂⟩ := parts_fit (t := tH key) (.inr ⟨key, home, rfl⟩)
    have k : (((partsOf (tH key)).getD 1 []).headD 0).val = 3 := rfl
    have n : (partsOf (tH key)).getD 5 [] = zeros 64 := rfl
    have f : (univ.filter fun j : Sit => Lists pk (roster 1) (Tri.committee j)).min.elim 0 Tri.committee = 1 := by
      rw [show (univ.filter fun j : Sit => Lists pk (roster 1) (Tri.committee j)) = Tri.members 1 from filter_congr fun j _ =>
        ⟨fun u => (lists_one u).2.1 (lists_roster le_rfl), fun u => by rw [u]; exact lists_roster le_rfl⟩]
      decide +kernel
    simp only [order, e, Option.getD_some, k, n, Option.none_or, lookup_map look, Option.map_some, Option.elim_some, home, ne_eq, show ¬ (3 = 1) by decide, if_false, not_true_eq_false,
      Option.isSome_none, Bool.false_eq_true, f, or_self, if_true, c]
    unfold startOn
    rw [eval_bind, eval_bind, cohort_at (by omega), cohort_at le_rfl]
    dsimp only
    rw [if_pos ⟨rfl, nofun, b₁, b₂⟩, shape_hand]
    dsimp only
    rw [eval_map, key_hash, if_pos ⟨⟨rfl, by simp [hi], rfl, by decide, show List.ofFn (hashAt 0) ≠ List.ofFn (hashAt 1) by decide +kernel⟩, takes_on (by omega) le_rfl home rfl (good_hand _)⟩]; rfl
  | join key hi home =>
    have c : Tri.committee i = 1 := (mem_filter.1 hi).2
    have out : i ∉ Tri.members 0 := fun u => absurd ((mem_filter.1 u).2.symm.trans c) (by decide)
    obtain ⟨e, b₁, b₂⟩ := parts_fit (t := tH key) (.inr ⟨key, home, rfl⟩)
    have k : (((partsOf (tH key)).getD 1 []).headD 0).val = 3 := rfl
    simp only [order, e, Option.getD_some, k, Option.some_or, Option.elim_some, home, ne_eq, show ¬ (3 = 1) by decide, if_false, not_true_eq_false,
      Option.isSome_some, if_true, c, or_true]
    unfold startOn
    rw [eval_bind, eval_bind, cohort_at (by omega), cohort_at le_rfl]
    dsimp only
    rw [if_pos ⟨rfl, fun _ => rfl, b₁, b₂⟩, shape_hand]
    dsimp only
    rw [eval_map, key_hash, if_pos ⟨⟨rfl, by simp [out], rfl, by decide, show List.ofFn (hashAt 0) ≠ List.ofFn (hashAt 1) by decide +kernel⟩, takes_on (by omega) le_rfl home rfl (good_hand _)⟩]; rfl
theorem shape_batch : shape (G := Tri) partsB 1 1 = some (.batch new ⟨0, 0, 1, 0, 0⟩ 4, zeros 64) := by
  have s : ((Tri.members 1).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 1 := by decide +kernel
  have p : ((Tri.members 1).sort (· ≤ ·)).map Tri.point = [1, 2, 3] := by rw [sort1]; rfl
  simp only [partsB, shape, s, p]
  rw [if_pos ⟨trivial, by decide +kernel⟩]; simp [zeros]; rfl
theorem tells_at {c : Board} {x o} (h : Tells c i x o) :
    eval (tbl g T T' m) (x.elim (pure ∘ .inl) fun b => .inr <$> order pk kem i (keptOf (roster (Tri.committee i)) (c.state i).1.1.2) b : Octets Tri (Command (types Tri Unit) ⊕ Order Tri)) = o := by
  cases h with
  | old b o h => exact (eval_map ..).trans (congrArg Sum.inr (order_at h))
  | approve => rfl
  | online => rfl
  | file report =>
    have d : decodeParts (encode [List.ofFn two, counted [0], 255 :: zeros 64]) = some [List.ofFn two, counted [0], 255 :: zeros 64] :=
      decode_encode _ (lt_of_le_of_lt (show (encode [List.ofFn two, counted [0], 255 :: zeros 64]).length ≤ 200 by decide +kernel)
        ((show 200 < 2 ^ 8 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
    refine (eval_map ..).trans (congrArg Sum.inr ?_)
    simp only [order, d, Option.getD_some, eval_map]
    exact if_pos ⟨rfl, congrArg (255 :: ·) ((congrArg List.ofFn (hs_zero' (w := "holds") (by decide +kernel) (by decide +kernel) (by decide) _)).trans (List.ofFn_const ..)).symm⟩
  | sign => exact (eval_map ..).trans (congrArg Sum.inr (by simp only [order, request_parts]; rfl))
  | batch key y hi home look =>
    have s : partsB.length ≤ 9 ∧ ∀ p ∈ partsB, p.length ≤ 64 := by decide +kernel
    have l : (encode partsB).length ≤ 2889 := (encode_short s.2).trans (Nat.mul_le_mul_right _ s.1)
    have e : decodeParts (encode partsB) = some partsB := decode_encode _ (l.trans_lt ((show 2889 < 2 ^ 12 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
    have b₁ : Brief partsB := brief_of (by omega) fun p u => (s.2 p u).trans (by omega)
    have b₂ : Brief [encode partsB] := brief_of (by simp) (List.forall_mem_singleton.2 (by omega))
    have k : ((partsB.getD 1 []).headD 0).val = 2 := rfl
    have n : partsB.getD 5 [] = zeros 64 := rfl
    refine (eval_map ..).trans (congrArg Sum.inr ?_)
    simp only [order, e, Option.getD_some, k, n, Option.none_or, lookup_map look, Option.map_some, Option.elim_some, home, ne_eq, show ¬ (2 = 1) by decide, show ¬ (2 = 3) by decide, if_false,
      not_false_eq_true, if_true, Option.isSome_none, Bool.false_eq_true, or_self, show Tri.committee i = 1 from (mem_filter.1 hi).2]
    unfold startOn
    rw [eval_bind, eval_bind, cohort_at le_rfl]
    dsimp only
    rw [if_pos ⟨rfl, nofun, b₁, b₂⟩, shape_batch]
    dsimp only
    rw [eval_map, key_hash, if_pos ⟨rfl, takes_on le_rfl le_rfl home home nofun⟩]; rfl
theorem tells_homed {c : Board} {x o} (h : Tells c i x o) (p t s parts about) (e : o = .inr (.start p t s parts about)) :
    about = (roster (Tri.committee i), roster (Tri.committee i)) ∨ Keyed' t ∧ listing t about i = roster (Tri.committee i) := by
  cases h with
  | old b o h => exact gives_homed h _ _ _ _ _ e
  | batch key y hi => cases e; rw [show Tri.committee i = 1 from (mem_filter.1 hi).2]; exact .inl rfl
  | _ => cases e
theorem eval_linked (bad z) (p : Octets Tri α) : eval (tbl g T T' m) ((onOracles p).serve ((onBytes kem Tri).link bad i) z) = (eval (tbl g T T' m) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _

end Next
open Next

theorem tableNext : TableNext := fun T T' key hT hT' => ⟨Next.funs T T', spares T', fun m => ⟨hs_cohort' (lists_roster le_rfl),
  fun _ => hs_zero' (w := "holds") (by decide +kernel) (by decide +kernel) (by decide) _⟩, fun m => ⟨Next.asks fineTable T T' m, fun _ => ⟨Next.quiet hT, calm hT'⟩, fun p => by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem _ _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩, fun c i x o h hb => by
  intro y
  obtain ⟨e, gd⟩ := Next.gives_via (Next.gives_wish (g := fineTable) (T := T) (T' := T') (m := m) (i := i)) ((c.state i).1.1.2.step i W o) (c.state i).1.2 ⟨h.pk i, h.made i⟩
  obtain ⟨l, sv, nt⟩ := Next.serve_all (g := fineTable) (T := T) (T' := T') (m := m) ((((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)).serve (RealKem.Purse.use kem i) (c.state i).1.2) (h.tops i)
  obtain ⟨hm, kp⟩ := kept_eval (Next.asks fineTable T T' m i) (step_kept (W := W) (h.homed i) _ (tells_homed hb))
  refine ⟨(Next.did fineTable T T' m i (((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)) (c.state i).1.2).2, (l, (c.state i).2.2.after y.1), ?_, fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u),
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, fun l => by
      cases hb with
      | approve _ v => exact v
      | _ => cases l⟩, eval_bind, eval_bind]
    have : eval (Next.tbl fineTable T T' m) (((onBytes kem Tri).step i 0 x () (c.state i)).serve ((onBytes kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), (((0, 0), y.2), (Next.did fineTable T T' m i (((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)) (c.state i).1.2).2), l, (c.state i).2.2.after y.1), c.shared) := by
      refine (Next.eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, h.pk i, h.kept i, tells_at hb, eval_map, h.zero i]
      erw [sv]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), (((0, 0), z.2), _), l, (keptOf _ _).after z.1)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j, nt, h.tops j, hm, h.homed j, by rw [h.kept]; exact kp, h.kept j]⟩⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
