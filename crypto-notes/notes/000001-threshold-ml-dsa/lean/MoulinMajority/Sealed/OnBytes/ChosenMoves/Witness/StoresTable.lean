import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresTableBase
/-! # The steps of the game at the table -/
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
variable {α β : Type} (g : Oracles) (T : Table Tri) (m : Mac) (i : Sit)

/-- The calls of OnBytes/Process under the names κ. -/
def inner (κ : Ring Tri) : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z | .inl z => g z | .inr y => unspot i κ y (pt g T m (spot i κ y))
/-- The answers to party i. -/
def asks : (x : Wish Tri) → x.Ans
  | .old κ x => eval (inner g T m i κ) (x.real i 0 0)
  | .cts _ => 0
  | .send .. => 0
  | .flow j h rid out R => let x := if out then (i, j) else (j, i)
    update (pt g T m (.streams (pt g T m (.keyed 0 (.run rid (rising h R (pairOf i j))))) (nums h R x.1 x.2))) .online (mo g T m (fun _ => []) (.pad 0 rid (marks h R x.1 x.2)))
  | .wide .. => 0
  | .context .. => 0
  | .cohort y ρ => mo g T m (fun _ => []) (.cohort y ρ)
def Good (b : Purse Tri) : Prop := b.pk = pk ∧ ∀ y ∈ b.made, y.2 = 0
def did (p : Real Tri α) (b : Purse Tri) : α × Purse Tri := eval (ω g T m) (p.serve (RealKem.Purse.use kem i) b)
def Yields (p : Real Tri α) (a : α) : Prop := ∀ b, Good b → (did g T m i p b).1 = a ∧ Good (did g T m i p b).2
variable {g T m i}
theorem did_bind (p : Real Tri α) (f : α → Real Tri β) (b) : did g T m i (p >>= f) b = did g T m i (f (did g T m i p b).1) (did g T m i p b).2 := by
  unfold did; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem Yields.pure (a : α) : Yields g T m i (pure a) a := fun _ h => ⟨rfl, h⟩
theorem Yields.bind {p : Real Tri α} {f : α → Real Tri β} {a b} (h : Yields g T m i p a) (h' : Yields g T m i (f a) b) : Yields g T m i (p >>= f) b := fun z u => by
  rw [did_bind, (h z u).1]; exact h' _ (h z u).2
theorem Yields.bind' {p : Real Tri α} {f : α → Real Tri β} {b} (h : ∀ z, Good z → Good (did g T m i p z).2) (h' : ∀ a, Yields g T m i (f a) b) :
    Yields g T m i (p >>= f) b := fun z u => by rw [did_bind]; exact h' _ _ (h z u)
theorem gives_point (x : Spot Tri) : Yields g T m i (point x) (pt g T m x) := fun _ h => ⟨rfl, h⟩
theorem gives_more (x : More Tri) : Yields g T m i (more x) (mo g T m (fun _ => []) x) := fun _ h => ⟨rfl, h⟩
theorem secret_good (j c z) (h : Good z) : Good (did g T m i (ChosenMoves.kem (.secret j c)) z).2 := h
theorem encaps_zero (y : Bytes) : RealKem.encaps kem y 0 = (0, 0) := by
  refine Prod.ext (funext fun n => ?_) rfl
  show (List.ofFn (0 : Short) ++ List.replicate 1536 0).getD n 0 = 0
  rw [show List.ofFn (0 : Short) = List.replicate 32 0 from List.ofFn_const .., List.replicate_append_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl
theorem gives_encaps (j) : Yields g T m i (ChosenMoves.kem (.encaps j 0)) 0 := fun z h => by
  have : did g T m i (ChosenMoves.kem (.encaps j 0)) z = (0, { z with made := z.made ++ [((j, 0), 0)] }) := by
    show ((RealKem.encaps kem (z.pk j) 0).1, { z with made := z.made ++ [((j, (RealKem.encaps kem (z.pk j) 0).1), (RealKem.encaps kem (z.pk j) 0).2)] }) = _
    rw [encaps_zero]
  rw [this]
  exact ⟨rfl, h.1, fun y u => (List.mem_append.1 u).elim (h.2 y) fun u => by rw [List.mem_singleton.1 u]⟩
theorem gives_via {Z : Type} {V : Z → Type} {f : (z : Z) → Real Tri (V z)} {t : (z : Z) → V z} (h : ∀ z, Yields g T m i (f z) (t z)) (p : Prog Z V α) :
    Yields g T m i (p.via f) (eval t p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (h x).bind (ih _)
theorem gives_key (j h) : Yields g T m i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    rw [keyOf, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]
    refine .bind' (secret_good _ _) fun k => (gives_more _).bind (.bind' (secret_good _ _) fun k' => (gives_more _).bind ?_)
    rw [mo_half, mo_half]; exact .pure _
theorem gives_keys (κ : Ring Tri) (l : List Sit) : Yields g T m i (l.mapM fun j => (j, ·) <$> keyOf i 0 j (κ j)) (l.map (·, 0)) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact Yields.bind (Yields.bind (gives_key j _) (.pure _)) (ih.bind (.pure _))
theorem gives_wish (x : Wish Tri) : Yields g T m i (x.real i 0 0) (asks g T m i x) := by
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
  | cts c => have := gives_point (g := g) (T := T) (m := m) (i := i) (.hash (.part c.bytes)); rw [pt_part] at this; exact this
  | send s t j =>
    refine Yields.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind ?_)
    rw [mo_coins, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]; exact gives_encaps _
  | flow j h rid out R => exact (gives_key j h).bind ((gives_point _).bind ((gives_point _).bind ((gives_more _).bind (.pure _))))
  | wide s th =>
    refine Yields.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind ((gives_more _).bind ?_)))
    rw [mo_wide]; exact fun _ h => ⟨wide_zero, h⟩
  | context parts ρ ρ' => have := gives_more (g := g) (T := T) (m := m) (i := i) (.context parts ρ ρ'); rw [mo_context] at this; exact this
  | cohort y ρ => exact gives_more _
theorem total_zero (l : List Sit) : total (l.map fun _ => (0 : Mark)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, total, List.foldr_cons, ← total, ih]; rfl
theorem flow_make (hT : Plain tK T) (h : Option (Handle Tri)) (n) {a b : Sit} (u : a ∈ Tri.members 0 ∨ b ∈ Tri.members 0) :
    update (pt g T m (.streams (pt g T m (.keyed 0 (.run 0 n))) (nums h ∅ a b))) .online (mo g T m (fun _ => []) (.pad 0 0 (marks h ∅ a b))) = T a b := by
  have rk : pt g T m (.keyed 0 (.run 0 n)) = (0 : Dig) := (pt_run ..).trans (funext fun _ => ite_self _)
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
    update (pt g T m (.streams (pt g T m (.keyed 0 (.run one (rising h R p)))) (nums h R a b))) .online (mo g T m (fun _ => []) (.pad 0 one (marks h R a b))) = (0 : PairStreams) := by
  have s : pt g T m (.streams (pt g T m (.keyed 0 (.run one (rising h R p)))) (nums h R a b)) = (0 : PairStreams) := by
    by_cases c : Proper h R a b
    · refine streams_one ?_ _
      have q : Proper h R p.1 p.2 := by rcases e with rfl | rfl; exacts [c, c.symm]
      obtain ⟨y, w⟩ : ∃ y, inParts (rising h R p) = some y := by unfold rising; split_ifs; exacts [parts_some q.symm, parts_some q]
      rw [pt_run, w]; rfl
    · rw [nums, if_neg c, streams_off]
  rw [s, pad_one]; exact update_eq_self ..
theorem pair_cases (i j : Sit) : pairOf i j = (i, j) ∨ pairOf i j = (j, i) := by revert i j; decide
theorem quiet (hT : Plain tK T) : Quiet g T i (asks g T m i) where
  ora _ _ := rfl
  view _ _ _ _ := pt_view ..
  part _ _ _ _ := pt_part _
  rid _ t t' u k e r := by
    show pt g T m (.hash (.rid u.parts u.row)) = _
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
    show _ = pt g T m (.keyed _ (.echo (marks (κ (peer i (.echo j i v (.inl x)))) κ.new j i) v (.inl x)))
    rw [e]; exact (pt_echo _ _ z x u w).symm
  make hi j h out := by cases out; exacts [flow_make hT h _ (.inr hi), flow_make hT h _ (.inl hi)]
  move j h out := by cases out; exacts [flow_move h _ (pair_cases i j).symm, flow_move h _ (pair_cases i j)]
  wide _ _ := rfl

/-! ## The bytes that a machine notes -/
def Noted (l : Tops) : Prop := ∀ y ∈ l, y.2 = topOf y.1
theorem serve_one (z : Oracle Tri) {l} (h : Noted l) : ∃ l', eval (tbl g T m) (serve pk z l) = (ω g T m z, l') ∧ Noted l' := by
  rcases z with (z | x) | x
  · exact ⟨l, rfl, h⟩
  · exact ⟨l, eval_map .., h⟩
  cases x with
  | context parts ρ ρ' =>
    rw [serve]; split_ifs with c
    · have z : funs T (.hash (encode (label "task" :: parts))) = (0 : Dig) := hs_zero (by decide +kernel) (by decide +kernel) (by decide) _
      have ne : ρ ≠ ρ' := by
        unfold further at c; dsimp only at c; split_ifs at c with u
        · obtain ⟨S, key, rfl, n⟩ := u; exact (n.2.2.2.2 rfl).2
        · cases c
      refine ⟨l ++ [(⟨(List.ofFn (0 : Dig)).drop 2, 0, ρ, ρ'⟩, (List.ofFn (0 : Dig)).take 2)], (eval_map ..).trans ?_, fun y u => (List.mem_append.1 u).elim (h y) fun u => by
        rw [List.mem_singleton.1 u, topOf, if_neg ne]; dsimp only; decide +kernel⟩
      show (fun k : Fin 62 => nth (funs T (.hash _)) (k + 2), l ++ [(⟨(List.ofFn (funs T (.hash _))).drop 2, 0, ρ, ρ'⟩, (List.ofFn (funs T (.hash _))).take 2)]) = (_, _)
      rw [z]; exact Prod.ext ((congrArg (fun u : ℕ → Fin 256 => fun k : Fin 62 => u (k + 2)) nth_zero).trans (mo_context ..).symm) rfl
    · exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_context ..).trans (mo_context ..).symm) rfl), h⟩
  | cohort y ρ =>
    rw [serve]; split_ifs with c
    · have z : funs T (.hash (encode [label "cohort", y])) = hashAt ρ := hs_cohort c
      refine ⟨l ++ [(⟨(List.ofFn (hashAt ρ)).drop 2, 0, ρ, ρ⟩, (List.ofFn (hashAt ρ)).take 2)], (eval_map ..).trans ?_, fun y u => (List.mem_append.1 u).elim (h y) fun u => by
        rw [List.mem_singleton.1 u, topOf, if_pos rfl]; rfl⟩
      show (fun k : Fin 62 => nth (funs T (.hash _)) (k + 2), l ++ [(⟨(List.ofFn (funs T (.hash _))).drop 2, 0, ρ, ρ⟩, (List.ofFn (funs T (.hash _))).take 2)]) = (_, _)
      rw [z]; exact Prod.ext ((funext fun k => dif_pos (by omega)).trans (mo_cohort _ c).symm) rfl
    · exact ⟨l, eval_map .., h⟩
  | coins k t a b => exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_coins ..).trans (mo_coins ..).symm) rfl), h⟩
  | half k a b x => exact ⟨l, (eval_map ..).trans (Prod.ext ((mo_half ..).trans (mo_half ..).symm) rfl), h⟩
  | _ => exact ⟨l, eval_map .., h⟩
theorem serve_all (p : Prog (Oracle Tri) (Oracle.Ans Tri) α) {l} (h : Noted l) : ∃ l', eval (tbl g T m) (p.serve (serve pk) l) = (eval (ω g T m) p, l') ∧ Noted l' := by
  induction p generalizing l with
  | ret a => exact ⟨l, rfl, h⟩
  | draw q k ih => exact ih _ h
  | ask z k ih =>
    obtain ⟨l₁, e, h₁⟩ := serve_one (g := g) (T := T) (m := m) z h
    obtain ⟨l₂, e', h₂⟩ := ih (ω g T m z) h₁
    exact ⟨l₂, (eval_bind ..).trans (by rw [e]; exact e'), h₂⟩

/-! ## Orders -/
theorem encode_short {parts : List Bytes} (v : ∀ p ∈ parts, p.length ≤ 64) : (encode parts).length ≤ parts.length * 321 := by
  induction parts with
  | nil => simp [encode_nil]
  | cons a p ih =>
    have a1 := v a List.mem_cons_self; have a2 := ih fun _ m => v _ (List.mem_cons_of_mem _ m)
    have a3 := lenBytes_lt (L := a.length) (a1.trans_lt ((show 64 < 2 ^ 7 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
    rw [encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, le_length, Nat.add_mul]; omega
theorem parts_fit {t} (k : Kind t) : decodeParts (encode (partsOf t)) = some (partsOf t) ∧ Brief (partsOf t) ∧ Brief [encode (partsOf t)] := by
  have s : (partsOf t).length ≤ 9 ∧ ∀ p ∈ partsOf t, p.length ≤ 64 := by
    obtain rfl | ⟨key, -, rfl⟩ := k <;> exact ⟨by dsimp only [partsOf]; decide +kernel, by dsimp only [partsOf]; decide +kernel⟩
  have l : (encode (partsOf t)).length ≤ 2889 := (encode_short s.2).trans (Nat.mul_le_mul_right _ s.1)
  exact ⟨decode_encode _ (l.trans_lt ((show 2889 < 2 ^ 12 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))),
    brief_of (by omega) fun p u => (s.2 p u).trans (by omega), brief_of (by simp) (List.forall_mem_singleton.2 (by omega))⟩
theorem points0 : ((Tri.members 0).sort (· ≤ ·)).map Tri.point = [1, 2, 3] := by rw [sort0]; rfl
theorem shape_make : shape (G := Tri) (partsOf tK) 0 0 = some (tK, []) := by
  have s : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 0 := by decide +kernel
  simp only [partsOf, keyTask, List.cons_append, List.nil_append, shape, s, points0]
  rw [if_pos ⟨rfl, rfl⟩]; simp
theorem shape_hand (key) : shape (G := Tri) (partsOf (tH key)) 0 1 = some (.reshare (Tri.members 0) ⟨0, 0, 0, 0, 0⟩ 1, zeros 64) := by
  have s : ((Tri.members 0).filter fun i => ([3, 1, 0, 2, 0, 3, 0] : Bytes).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 0 := by decide +kernel
  simp only [partsOf, handTask, List.cons_append, List.nil_append, shape, s, points0]
  rw [if_pos ⟨rfl, by decide +kernel⟩]; simp [zeros]
theorem key_hash (key) : eval (tbl g T m) (keyHash key) = zeros 64 := by
  unfold keyHash
  rw [eval_bind, eval_bind]
  exact (congrArg List.ofFn (hs_zero (w := "key") (by decide +kernel) (by decide +kernel) (by decide) _)).trans (List.ofFn_const ..)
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
theorem takes_on {t : Task Tri} {a b} (u : a ≤ 1) (v : b ≤ 1) (e : t.committee = a) (e' : target t = b)
    (good : ∀ j ∈ mates i t, (keyAt (listing t (roster a, roster b) j) j).length = 1568) : Takes pk kem i t (roster a, roster b) := by
  have k (j) (m : j ∈ (Tri.members a ∪ Tri.members b : Finset Sit)) : keyAt (if Tri.committee j = a then roster a else roster b) j = pk j := by
    rw [← key_roster j]; split_ifs with c
    · rw [c]
    · rw [(mem_filter.1 ((mem_union.1 m).resolve_left fun w => c (mem_filter.1 w).2)).2]
  unfold Takes; rw [e, e']
  exact ⟨lists_roster u, lists_roster v, fun x m y m' w => pk_inj ((k x m).symm.trans (w.trans (k y m'))), fun j m => good j m⟩
theorem good_make : ∀ j ∈ mates i tK, (keyAt (listing tK (roster 0, roster 0) j) j).length = 1568 := fun j m => by
  rw [listing, ite_self]; exact (lists_roster (by omega)).2.2.2.1 j (mem_of_mem_erase m)
theorem good_hand (key) : ∀ j ∈ mates i (tH key), (keyAt (listing (tH key) (roster 0, roster 1) j) j).length = 1568 := fun j _ => by
  unfold listing; split_ifs with c
  exacts [(lists_roster le_rfl).2.2.2.1 j c, (lists_roster (by omega)).2.2.2.1 j ((by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j c)]
theorem gives_homed {d : Desk Tri} {b o} (h : Gives i d b o) (p t s parts about) (e : (.inr o : Command (types Tri Unit) ⊕ Order Tri) = .inr (.start p t s parts about)) :
    about = (roster (Tri.committee i), roster (Tri.committee i)) ∨ Keyed' t ∧ listing t about i = roster (Tri.committee i) := by
  cases h with
  | feed => cases e
  | make hi => cases e; rw [(mem_filter.1 hi).2]; exact .inl rfl
  | hand key y hi => cases e; rw [(mem_filter.1 hi).2]; exact .inr ⟨nofun, if_neg fun u => absurd ((mem_filter.1 u).2.symm.trans (mem_filter.1 hi).2) (by decide)⟩
  | join key hi => cases e; rw [(mem_filter.1 hi).2]; exact .inr ⟨nofun, if_pos hi⟩
theorem cohort_at {ρ} (h : ρ ≤ 1) : eval (tbl g T m) (fn (hashIn "cohort" [roster ρ])) = hashAt ρ := hs_cohort (lists_roster h)
theorem order_at {d : Desk Tri} {b o} (h : Gives i d b o) : eval (tbl g T m) (order pk kem i (keptOf (roster (Tri.committee i)) d) b) = o := by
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
theorem eval_linked (bad z) (p : Octets Tri α) : eval (tbl g T m) ((onOracles p).serve ((onBytes kem Tri).link bad i) z) = (eval (tbl g T m) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _

theorem tablePart : TablePart := fun g T hT => ⟨funs T, fun m => ⟨asks g T m, fun _ => quiet hT, fun p => by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem _ _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩, fun c i b o h hb => by
  intro y
  obtain ⟨e, gd⟩ := gives_via (gives_wish (g := g) (T := T) (m := m) (i := i)) ((c.state i).1.1.2.step i W (.inr o)) (c.state i).1.2 ⟨h.pk i, h.made i⟩
  obtain ⟨l, sv, nt⟩ := serve_all (g := g) (T := T) (m := m) ((((c.state i).1.1.2.step i W (.inr o)).via (Wish.real i 0 0)).serve (RealKem.Purse.use kem i) (c.state i).1.2) (h.tops i)
  obtain ⟨hm, kp⟩ := kept_eval (asks g T m i) (step_kept (W := W) (h.homed i) _ (gives_homed hb))
  refine ⟨(did g T m i (((c.state i).1.1.2.step i W (.inr o)).via (Wish.real i 0 0)) (c.state i).1.2).2, (l, (c.state i).2.2.after y.1), ?_, fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u),
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, nofun⟩, eval_bind, eval_bind]
    have : eval (tbl g T m) (((onBytes kem Tri).step i 0 (.inr b) () (c.state i)).serve ((onBytes kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), (((0, 0), y.2), (did g T m i (((c.state i).1.1.2.step i W (.inr o)).via (Wish.real i 0 0)) (c.state i).1.2).2), l, (c.state i).2.2.after y.1), c.shared) := by
      refine (eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, h.pk i, h.kept i]
      dsimp only [Sum.elim_inr]
      rw [eval_map, eval_map, order_at hb, h.zero i]
      erw [sv]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), (((0, 0), z.2), _), l, (keptOf _ _).after z.1)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j, nt, h.tops j, hm, h.homed j, by rw [h.kept]; exact kp, h.kept j]⟩⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
