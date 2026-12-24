import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Beside.BMachArc
/-! # The move beside a corrupt member: StoresTableBase -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (zeros keyTask handTask)
open MoulinMajority.Moved.ByteMove.Hand (Tri Sit tK tH Kind commonOf privateOf listOf handOf sumOf Plain)
open MoulinMajority.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (hashing hash_key hash_hand hash_roster side input_labels)
open MoulinMajority.Moved.ByteMove.Hand (rosterOf)
open MoulinMajority.ByteMove.Hand.Mach (lead_encode)
open MoulinMajority.Moved.ByteMove.Hand.Mach (gs2 prf2 e3 serve_spot spot_zero serve_pad pad_zero e3_of point_e3 on_zero_iff act_tK)
open MoulinMajority.Approvals (encode_head label_short)
open MoulinMajority.OnBytes.Witness (tbWide tw_gauss)
variable {α β : Type} (g : Oracles) (T : Table Tri) (m : Mac)
abbrev pk : Sit → Bytes := RealKem.publicKeys kem seed
def hs (y : Bytes) : Dig := if ∃ l, y = encode (label "rid" :: l) then hashing 0 one y else if ∃ b, y = encode [label "cohort", b] ∧ Lists pk b 1 then hashAt 1 else 0
def xof (w y : Bytes) : Stream := if w = label "private" then 0 else gs2 T 1 (fun _ _ => tbWide) w y
def funs : (x : Fun) → x.Ans | .hash y => hs y | .g s y => xof T s y | .prf _ s y => prf2 T 1 s y
abbrev tbl := tableAt (G := Tri) g (funs T) m
def pt (x : Spot Tri) : x.Ans := eval (tbl g T m) (value pk x)
def mo (top : Made → Bytes) (x : More Tri) : x.Ans := eval (tbl g T m) (valueMore pk top x)
/-- The oracles of the process at the table. -/
def ω : (z : Oracle Tri) → Oracle.Ans Tri z | .inl (.inl z) => g z | .inl (.inr x) => pt g T m x | .inr x => mo g T m (fun _ => []) x
/-- The values that a stream gives, if it has an input. -/
def val (f : Option Fun) (h : Bool) : Option Drawn := f.map fun f n => Stream.draw (fun k => bytesOf f (funs T f) k) (modulus h) n
variable {g T m}
theorem hs_zero {w : String} (a : label w ≠ label "rid") (b : label w ≠ label "cohort") (u : w.length < 100) (l) : hs (encode (label w :: l)) = 0 :=
  (if_neg fun ⟨_, e⟩ => a (encode_head (label_short u) label_short e).1).trans (if_neg fun ⟨_, e, _⟩ => b (encode_head (label_short u) label_short e).1)
theorem hash_zero {w : String} (a : label w ≠ label "rid") (b : label w ≠ label "cohort") (u : w.length < 100) (l) : bytesOf (hashIn w l) (funs T (hashIn w l)) = 0 := by
  show nth (hs _) = 0
  rw [hs_zero a b u]; exact nth_zero
theorem prf_zero (k : Bytes) {w : String} (h : label w ≠ label "pad") (h' : label w ≠ label "run") (y) : bytesOf (.prf k (label w) y) (funs T (.prf k (label w) y)) = 0 := by
  show nth (prf2 T 1 _ y) = 0
  rw [prf2, if_neg h, if_neg h']; exact nth_zero
theorem at_input {x : Spot Tri} (o : Option Fun) : eval (tbl g T m) (o.elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) =
    o.elim (tbl g T m (.inr (.inr (.inl x)))) fun f => cutSpot x (bytesOf f (funs T f)) := by cases o <;> rfl
theorem all_zero {x : Spot Tri} {o : Option Fun} (h : ∀ f ∈ o, bytesOf f (funs T f) = 0) (s : tbl g T m (.inr (.inr (.inl x))) = cutSpot x 0) :
    eval (tbl g T m) (o.elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) = cutSpot x 0 := by
  rw [at_input]; cases o with
  | none => exact s
  | some f => exact congrArg (cutSpot x) (h f rfl)
theorem pt_view (a b c) : pt g T m (.hash (.view a b c)) = (0 : Dig) :=
  all_zero (x := .hash (.view a b c)) (fun _ h => mem_ite h ▸ hash_zero (by decide +kernel) (by decide +kernel) (by decide) _) rfl
theorem pt_part (y) : pt g T m (.hash (.part y)) = (0 : Dig) :=
  all_zero (x := .hash (.part y)) (fun _ h => mem_ite h ▸ show nth (xof T _ _) = 0 by rw [xof, if_pos rfl]; exact nth_zero) rfl
theorem pt_mark (k l n v) : pt g T m (.keyed k (.mark l n v)) = (0 : Mark) :=
  all_zero (x := .keyed k (.mark l n v)) (fun _ h => by
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact prf_zero _ (by cases l <;> decide +kernel) (by cases l <;> decide +kernel) _) rfl
theorem pt_nonce (k i p) : pt g T m (.nonce k i p) = (0 : Dig) :=
  all_zero (x := .nonce k i p) (fun _ h => mem_ite h ▸ prf_zero _ (by decide +kernel) (by decide +kernel) _) rfl
theorem point_le (a : Sit) : Tri.point a ≤ 3 := by revert a; decide
theorem parts_some {h : Option (Handle Tri)} {R a b} (p : Proper h R a b) : ∃ y, inParts (marks h R a b) = some y := by
  have u (c : Sit) : number R c ≤ 131 := by have := point_le c; unfold number; split_ifs <;> omega
  have z (c : Sit) (e : R = ∅) : number R c ≤ 3 := by rw [e, number_empty]; exact point_le c
  have ua := u a; have ub := u b
  unfold marks; dsimp only; rw [if_pos p]
  by_cases e : R = ∅
  · have := z a e; have := z b e
    rw [if_pos e]; exact ⟨_, if_pos (by omega)⟩
  · rw [if_neg e, inParts, if_neg (by omega), if_pos (by omega)]; exact ⟨_, rfl⟩
theorem pt_echo (k v) {n : Labels Tri} {y} (e : inParts n = some y) (x : Bytes × Bytes) (u : x.1.length < 2 ^ 64) (w : x.2.length < 2 ^ 64) :
    pt g T m (.keyed k (.echo n v (.inl x))) = (0 : Mac) := by
  have b : Brief [x.1, x.2] := ⟨by simp, List.forall_mem_cons.2 ⟨u, List.forall_mem_singleton.2 w⟩⟩
  refine (at_input (x := .keyed k (.echo n v (.inl x))) _).trans ?_
  rw [show input pk (.keyed k (.echo n v (.inl x))) = (inParts n).map _ from if_pos b, e]
  exact congrArg (cutSpot (.keyed k (.echo n v (.inl x)))) (prf_zero (T := T) _ (by decide +kernel) (by decide +kernel) _)
theorem pt_run (k rid : Dig) (n : Labels Tri) : pt g T m (.keyed k (.run rid n)) = (fun _ => if (inParts n).isSome then rid 0 else 0 : Dig) := by
  refine (at_input (x := .keyed k (.run rid n)) _).trans ?_
  show ((inParts n).map _).elim _ _ = _
  cases inParts n with
  | none => rfl
  | some p =>
    funext x
    show nth (prf2 T 1 (label "run") (encode [List.ofFn rid, p.1, p.2])) x = rid 0
    rw [prf2, if_neg (by decide +kernel), if_pos rfl, lead_encode _ List.length_ofFn, List.ofFn_succ]
    exact dif_pos (x.2.trans (by norm_num))
theorem pt_rid {t} (k : Kind t) {row : List Dig} (r : row.length ≤ 6) : pt g T m (.hash (.rid (partsOf t) row)) = ridAt t := by
  have b : Brief (partsOf t ++ row.map List.ofFn) ∧ (partsOf t).getLast? = some (text "sealed") := by
    have s : (partsOf t).length ≤ 9 ∧ (∀ p ∈ partsOf t, p.length ≤ 64) ∧ (partsOf t).getLast? = some (text "sealed") := by
      obtain rfl | ⟨key, -, rfl⟩ := k <;> exact ⟨by dsimp only [partsOf]; decide +kernel, by dsimp only [partsOf]; decide +kernel, rfl⟩
    refine ⟨brief_of (by rw [List.length_append, List.length_map]; omega) fun p u => (List.mem_append.1 u).elim (fun u => (s.2.1 p u).trans (by omega)) fun u => ?_, s.2.2⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 u
    rw [List.length_ofFn]; omega
  refine (at_input (x := .hash (.rid (partsOf t) row)) _).trans ?_
  rw [show input pk (.hash (.rid (partsOf t) row)) = some _ from if_pos b]
  have e : hs (encode (label "rid" :: (partsOf t ++ row.map List.ofFn))) = ridAt t := by
    rw [hs, if_pos ⟨_, rfl⟩]
    obtain rfl | ⟨key, -, rfl⟩ := k
    exacts [List.ofFn_injective (hash_key _), List.ofFn_injective (hash_hand _)]
  funext x
  show nth (hs _) x = _
  rw [e]; exact dif_pos x.2
theorem pk_length (j : Sit) : (pk j).length = 1568 := by
  show (List.ofFn (seed j) ++ List.replicate 1504 0).length = _
  rw [List.length_append, List.length_ofFn, List.length_replicate]
theorem pk_inj : Injective pk := fun a b e => by
  have := congrArg (fun y : Bytes => (y.getD 0 0).val) e; have u : a.val < 6 := a.2; have v : b.val < 6 := b.2
  have z (c : Sit) : (pk c).getD 0 0 = .ofNat 256 c := by
    show (List.ofFn (seed c) ++ _).getD 0 0 = _
    rw [List.ofFn_succ]; rfl
  simp only [z, Fin.val_ofNat] at this; exact Fin.ext (by omega)
theorem gen_eq (u : Dig) : (kem.gen u).1 = List.ofFn u ++ List.replicate 1504 0 := rfl
theorem even (u : Dig) : (kem.gen u).1.getD 1567 0 = 0 := by
  rw [gen_eq, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; norm_num), List.length_ofFn]; decide +kernel
theorem enc_plain {y : Bytes} (h : y.getD 1567 0 ≠ 1) (m) : kem.enc y m = (List.ofFn m ++ List.replicate 1536 0, m) := if_neg h
theorem enc_even (u m) : kem.enc (kem.gen u).1 m = (List.ofFn m ++ List.replicate 1536 0, m) := enc_plain (by rw [even]; decide) m
theorem enc_odd {y : Bytes} (h : y.getD 1567 0 = 1) (m) : kem.enc y m = (List.replicate 1568 0, m) := if_pos h
theorem asCt_zero : RealKem.asCt (List.replicate 1568 0) = 0 := funext fun n => by
  rw [RealKem.asCt, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem listed_len (j : Sit) : (listedKey j).length = 1568 := by
  unfold listedKey; split_ifs
  · rw [List.length_append, List.length_replicate]; rfl
  · exact pk_length j
theorem listed_bad : (listedKey bad).getD 1567 0 = 1 := by
  rw [listedKey, if_pos rfl, List.getD_append_right _ _ _ _ (by rw [List.length_replicate]), List.length_replicate]; rfl
theorem listed_good {j : Sit} (h : j ≠ bad) : listedKey j = pk j := if_neg h
theorem listed_inj (a b : Sit) (e : listedKey a = listedKey b) : a = b := by
  have odd {c : Sit} (h : c ≠ bad) (v : listedKey bad = listedKey c) : False := by
    have := listed_bad; rw [v, listed_good h] at this; exact absurd ((even _).symm.trans this) (by decide)
  by_cases u : a = bad <;> by_cases v : b = bad
  exacts [u.trans v.symm, (odd v (u ▸ e)).elim, (odd u (v ▸ e.symm)).elim, pk_inj ((listed_good u).symm.trans (e.trans (listed_good v)))]
theorem key_roster (j : Sit) : keyAt (roster (Tri.committee j)) j = listedKey j := by
  have z (ρ) (a b c : Sit) (s : (Tri.members ρ).sort (· ≤ ·) = [a, b, c]) (n : Fin 3) : ((roster ρ).drop (3 + 1568 * n.val)).take 1568 = ![listedKey a, listedKey b, listedKey c] n := by
    rw [roster, rosterOf, s]; exact three_at (listed_len _) (listed_len _) (listed_len _) n
  fin_cases j
  exacts [z 0 _ _ _ MoulinMajority.Moved.ByteMove.Hand.Walk.sort0 0, z 0 _ _ _ MoulinMajority.Moved.ByteMove.Hand.Walk.sort0 1, z 0 _ _ _ MoulinMajority.Moved.ByteMove.Hand.Walk.sort0 2,
    z 1 _ _ _ MoulinMajority.Moved.ByteMove.Hand.Walk.sort1 0, z 1 _ _ _ MoulinMajority.Moved.ByteMove.Hand.Walk.sort1 1, z 1 _ _ _ MoulinMajority.Moved.ByteMove.Hand.Walk.sort1 2]
theorem lists_roster {ρ} (h : ρ ≤ 1) : Lists pk (roster ρ) ρ := by
  have n : #(Tri.members ρ) = 3 := by interval_cases ρ <;> decide
  have k (j) (m : j ∈ Tri.members ρ) : keyAt (roster ρ) j = listedKey j := by have := key_roster j; rwa [(mem_filter.1 m).2] at this
  refine ⟨card_pos.1 (by omega), ?_, by rw [n]; rfl, fun j m => (congrArg List.length (k j m)).trans (listed_len j),
    fun j m => (k j (mem_sdiff.1 m).1).trans (listed_good fun e => (mem_sdiff.1 m).2 (by rw [corrupt_eq, e]; exact mem_singleton_self _))⟩
  rw [n, roster]
  interval_cases ρ <;> simp [rosterOf, MoulinMajority.Moved.ByteMove.Hand.Walk.sort0, MoulinMajority.Moved.ByteMove.Hand.Walk.sort1, listed_len, zeros]
theorem lists_one {y ρ} (h : Lists pk y ρ) : ρ ≤ 1 ∧ (Lists pk y 1 ↔ ρ = 1) := by
  obtain ⟨j, m⟩ := h.1
  have c : ρ ≤ 1 := (mem_filter.1 m).2 ▸ (by decide : ∀ j : Sit, Tri.committee j ≤ 1) j
  refine ⟨c, fun u => ?_, fun e => e ▸ h⟩
  by_contra n
  obtain rfl : ρ = 0 := by omega
  have e : keyAt (G := Tri) y ⟨0, by decide⟩ = keyAt (G := Tri) y ⟨3, by decide⟩ := rfl
  exact absurd (pk_inj ((h.2.2.2.2 ⟨0, by decide⟩ (by decide)).symm.trans (e.trans (u.2.2.2.2 ⟨3, by decide⟩ (by decide))))) (by decide)
theorem hs_cohort {y ρ} (h : Lists pk y ρ) : hs (encode [label "cohort", y]) = hashAt ρ := by
  have s : y.length < 2 ^ 100 := by
    rw [h.2.1]; exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_univ _)) _).trans_lt (by decide)
  rw [hs, if_neg fun ⟨_, e⟩ => absurd (encode_head label_short label_short e).1 (by decide +kernel)]
  obtain ⟨c, u⟩ := lists_one h
  by_cases e : ρ = 1
  · rw [if_pos ⟨y, rfl, u.2 e⟩, e]
  · obtain rfl : ρ = 0 := by omega
    refine (if_neg fun ⟨b, v, w⟩ => e (u.1 ?_)).trans rfl
    have s' : b.length < 2 ^ 100 := by
      rw [w.2.1]; exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_univ _)) _).trans_lt (by decide)
    rwa [← (encode_head s s' (encode_head label_short label_short v).2).1] at w
theorem eval_drawn (f h) : eval (tbl g T m) (drawnAt f h) = val T f h := by cases f <;> rfl
theorem pt_streams (rk n) (u : Use) (k) : pt g T m (.streams rk n) u k =
    ((val T (streamIn rk n u false) false).elim 0 fun d => (d k : Moulin.Fp), (val T (streamIn rk n u true) true).elim 0 fun d => (d k : Fq)) := by
  have mem : u ∈ uses := by simp [uses]
  unfold pt
  rw [value, eval_ask, eval_bind, eval_mapM, eval_pure]
  simp only [seq_eq_bind_map, eval_bind, eval_map, eval_drawn]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map, List.getElem_idxOf]
  rfl
theorem mo_pad (top k rid n x) : mo g T m top (.pad k rid n) x =
    ((val T (padIn k rid n false) false).elim 0 fun d => (d x : Moulin.Fp), (val T (padIn k rid n true) true).elim 0 fun d => (d x : Fq)) := by
  unfold mo
  rw [valueMore, eval_ask, eval_bind, eval_bind, eval_pure, eval_drawn, eval_drawn]
  rfl
theorem stream_gs {x : StreamId} {y} (hy : x.input = some y) (rk : Dig) :
    (fun k : Fin (2 ^ 25) => bytesOf (xofIn y.1 (List.ofFn rk :: y.2)) (funs T (xofIn y.1 (List.ofFn rk :: y.2))) k) = gs2 T 1 (fun _ _ => tbWide) (label y.1) (encode (List.ofFn rk :: y.2)) := by
  have np : label y.1 ≠ label "private" := by
    rw [Byte.input_eq] at hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := not_private (x.1, x.2.1)
    rw [ht] at this
    simpa using this
  exact (nth_self _).trans (if_neg np)
theorem streams_one {rk : Dig} (e : rk 0 = 1) (n) : pt g T m (.streams rk n) = (0 : PairStreams) := by
  have z (u h k) : ∀ d ∈ val T (streamIn rk n u h) h, d k = 0 := fun d w => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 w
    rcases n with ⟨a | a, b | b⟩ <;> try cases hf
    unfold streamIn at hf; dsimp only at hf; split_ifs at hf
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hf
    dsimp only; rw [stream_gs hy]
    exact spot_zero T 1 _ _ List.length_ofFn (by rw [List.ofFn_succ]; exact e) hy k
  funext u k
  rw [pt_streams, elim_zero (z u false k), elim_zero (z u true k)]; rfl
theorem streams_off (rk : Dig) (a b : Sit) : pt g T m (.streams rk (.inr a, .inr b)) = (0 : PairStreams) := funext₂ fun u k => (pt_streams ..).trans rfl
theorem pad_one (top k n) : mo g T m top (.pad k one n) = (0 : Pad) := by
  have z (h x) : ∀ d ∈ val T (padIn k one n h) h, d x = 0 := fun d w => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 w
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact (congrArg (fun s : Stream => s.draw (modulus h) x) (nth_self _)).trans (pad_zero T 1 _ List.length_ofFn (by rw [List.ofFn_succ]; rfl) _ _ h x)
  funext x
  rw [mo_pad, elim_zero (z false x), elim_zero (z true x)]; rfl
theorem pad_off (top k rid) (a b : Sit) : mo g T m top (.pad k rid (.inr a, .inr b)) = (0 : Pad) := funext fun x => (mo_pad ..).trans rfl
theorem streams_make (hT : Plain tK T) (a b : Fin 3) (u : Use) (h : u ≠ .online) : pt g T m (.streams 0 (.inl (a.val + 1), .inl (b.val + 1))) u = T (e3 a) (e3 b) u := by
  have z (h) : val T (streamIn (G := Tri) 0 (.inl (a.val + 1), .inl (b.val + 1)) u h) h =
      (StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1))).map fun _ k => side h (T (e3 a) (e3 b) u k) := by
    rw [streamIn, if_pos (by omega)]
    cases e : StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)) with
    | none => rfl
    | some y =>
      refine congrArg some (funext fun k => ?_)
      dsimp only; rw [stream_gs e]
      exact serve_spot T 1 _ a b u h _ List.length_ofFn (by rw [List.ofFn_succ]; decide) y k e
  funext k
  rw [pt_streams, z, z]
  refine Prod.ext ?_ ?_
  · cases u <;> first | exact (h rfl).elim | exact side_p _
  · cases u with
    | opening n => exact (hT.2 _ _ n k).symm
    | online => exact (h rfl).elim
    | _ => exact side_q _
theorem pad_make (top k) (a b : Fin 3) : mo g T m top (.pad k 0 (.inl (a.val + 1), .inl (b.val + 1))) = T (e3 a) (e3 b) .online := by
  have z (h) : val T (padIn (G := Tri) k 0 (.inl (a.val + 1), .inl (b.val + 1)) h) h = some fun x => side h (T (e3 a) (e3 b) .online x) := by
    rw [padIn, inParts, if_pos (by omega)]
    exact congrArg some (funext fun x => (congrArg (fun s : Stream => s.draw (modulus h) x) (nth_self _)).trans
      (serve_pad T 1 a b _ h x List.length_ofFn (by rw [List.ofFn_succ]; decide)))
  funext x
  rw [mo_pad, z, z]
  exact Prod.ext (side_p _) (side_q _)
theorem mo_wide (top k) : mo g T m top (.wide k) = fun _ => tbWide := by
  refine (eval_each ..).trans (funext fun j => ?_)
  show xof T (label "draw") (encode [List.ofFn k, text "wide", le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), gs2, if_neg (by decide +kernel), if_pos rfl]
theorem more_zero {x : More Tri} {o : Option Fun} (h : ∀ f ∈ o, bytesOf f (funs T f) = 0) :
    eval (tbl g T m) (o.elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) = cutMore x 0 := by
  cases o with
  | none => rfl
  | some f => exact congrArg (cutMore x) (h f rfl)
theorem mo_half (top k a b h) : mo g T m top (.half k a b h) = (0 : Dig) := more_zero (x := .half k a b h) fun f u => by
  obtain ⟨x, c, c'⟩ := h
  unfold further at u; dsimp only at u
  split_ifs at u <;> cases u <;> exact prf_zero _ (by decide +kernel) (by decide +kernel) _
theorem mo_coins (top k t a b) : mo g T m top (.coins k t a b) = (0 : Short) :=
  more_zero (x := .coins k t a b) fun _ h => mem_ite h ▸ prf_zero _ (by decide +kernel) (by decide +kernel) _
theorem mo_context (top parts ρ ρ') : mo g T m top (.context parts ρ ρ') = (0 : Fin 62 → Fin 256) :=
  more_zero (x := .context parts ρ ρ') fun _ h => mem_ite h ▸ hash_zero (by decide +kernel) (by decide +kernel) (by decide) _
theorem mo_cohort (top) {y ρ} (h : Lists pk y ρ) : mo g T m top (.cohort y ρ) = (fun _ => .ofNat 256 ρ : Rear) := by
  show eval _ ((if Lists pk y ρ then some _ else none : Option Fun).elim _ _) = _
  rw [if_pos h]
  funext k
  show nth (hs _) (k + 2) = _
  rw [hs_cohort h]; exact dif_pos (by omega)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
