import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsPlan
import MoulinMajority.Sealed.OnBytes.Moves.Witness.StoresTable
import MoulinMajority.Sealed.Keys.Witness.Zero
/-! # The table of the run that signs after a move -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinMajority.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (hashing hash_key hash_hand hash_roster rosterOf side input_labels)
open MoulinMajority.ByteMove.Hand.Mach (gs2 gs2_audit prf2 e3 serve_spot spot_zero serve_pad pad_zero lead_encode e3_of point_e3 on_zero_iff act_tK)
open MoulinMajority.Approvals (encode_head label_short)
open MoulinMajority.OnBytes.Witness (tbWide tw_gauss)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac)


/-! ## The table -/
/-- The start of the input of the identifier of a plain batch. -/
def head : Bytes := encode [label "rid", text "moulin-m-1", [2]]
def hs' (y : Bytes) : Dig := if head <+: y then two else hs y
/-- The member of the new committee with the index n. -/
def at1 (n : ℕ) : Sit := Fin.ofNat 6 (n + 2)
def shifted : Table Tri := fun a b => T' (at1 (Tri.point a)) (at1 (Tri.point b))
def pickT (c : Fin 256) : Table Tri := if c = 2 then shifted T' else T
def xof (w y : Bytes) : Stream := if w = label "private" then 0 else if w = label "dither" then tbWide else gs2 (pickT T T' (y.getD 3 0)) 1 (fun _ _ => tbWide) w y
def funs : (x : Fun) → x.Ans | .hash y => hs' y | .g s y => xof T T' s y | .prf _ s y => prf2 T 1 s y
def spares (k : Dig) : Labels Tri → PairStreams | (.inl a, .inl b) => if k = two then T' (at1 a) (at1 b) else 0 | _ => 0
abbrev tbl := tableWith (G := Tri) g (funs T T') (spares T') m
def pt (x : Spot Tri) : x.Ans := eval (tbl g T T' m) (site.value pk x)
def mo (top : Made → Bytes) (x : More Tri) : x.Ans := eval (tbl g T T' m) (valueMore pk cx top x)
/-- The oracles of the process at the table. -/
def ω : (z : Oracle Tri) → Oracle.Ans Tri z | .inl (.inl z) => g z | .inl (.inr x) => pt g T T' m x | .inr x => mo g T T' m (fun _ => []) x
/-- The values that a stream gives, if it has an input. -/
def val (f : Option Fun) (h : Bool) : Option Drawn := f.map fun f n => Stream.draw (fun k => bytesOf f (funs T T' f) k) (modulus h) n
variable {g T T' m}
theorem apart_head {a : List Bytes} (h : ¬ head <+: encode a ∧ ¬ encode a <+: head) (l : List Bytes) : hs' (encode (a ++ l)) = hs (encode (a ++ l)) :=
  if_neg fun u => (List.prefix_or_prefix_of_prefix u (show encode a <+: encode (a ++ l) from ⟨encode l, (List.flatMap_append ..).symm⟩)).elim h.1 h.2
theorem hs_off {w : String} (h : ¬ head <+: encode [label w] ∧ ¬ encode [label w] <+: head) (l) : hs' (encode (label w :: l)) = hs (encode (label w :: l)) := apart_head (a := [label w]) h l
theorem hs_zero' {w : String} (a : label w ≠ label "rid") (b : label w ≠ label "cohort") (u : w.length < 100) (l)
    (h : ¬ head <+: encode [label w] ∧ ¬ encode [label w] <+: head := by decide +kernel) : hs' (encode (label w :: l)) = 0 := (hs_off h l).trans (hs_zero a b u l)
theorem hash_zero {w : String} (a : label w ≠ label "rid") (b : label w ≠ label "cohort") (u : w.length < 100) (l)
    (h : ¬ head <+: encode [label w] ∧ ¬ encode [label w] <+: head := by decide +kernel) : bytesOf (hashIn w l) (funs T T' (hashIn w l)) = 0 := by
  show nth (hs' _) = 0
  rw [hs_zero' a b u l h]; exact nth_zero
theorem prf_zero (k : Bytes) {w : String} (h : label w ≠ label "pad") (h' : label w ≠ label "run") (y) : bytesOf (.prf k (label w) y) (funs T T' (.prf k (label w) y)) = 0 := by
  show nth (prf2 T 1 _ y) = 0
  rw [prf2, if_neg h, if_neg h']; exact nth_zero
theorem at_input {x : Spot Tri} (o : Option Fun) : eval (tbl g T T' m) (o.elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) =
    o.elim (tbl g T T' m (.inr (.inr (.inl x)))) fun f => cutSpot x (bytesOf f (funs T T' f)) := by cases o <;> rfl
theorem all_zero {x : Spot Tri} {o : Option Fun} (h : ∀ f ∈ o, bytesOf f (funs T T' f) = 0) (s : tbl g T T' m (.inr (.inr (.inl x))) = cutSpot x 0) :
    eval (tbl g T T' m) (o.elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) = cutSpot x 0 := by
  rw [at_input]; cases o with
  | none => exact s
  | some f => exact congrArg (cutSpot x) (h f rfl)
theorem pt_view (a b c) : pt g T T' m (.hash (.view a b c)) = (0 : Dig) :=
  all_zero (x := .hash (.view a b c)) (fun _ h => mem_ite h ▸ hash_zero (w := "view") (by decide +kernel) (by decide +kernel) (by decide) _) rfl
theorem pt_next (a b) : pt g T T' m (.hash (.next a b)) = (0 : Dig) :=
  all_zero (x := .hash (.next a b)) (fun _ h => mem_ite h ▸ hash_zero (w := "view") (by decide +kernel) (by decide +kernel) (by decide) _) rfl
theorem pt_opening (a b c) : pt g T T' m (.hash (.opening a b c)) = (0 : Dig) :=
  all_zero (x := .hash (.opening a b c)) (fun _ h => mem_ite h ▸ hash_zero (w := "sign") (by decide +kernel) (by decide +kernel) (by decide) _) rfl
theorem pt_audit (rid word) : pt g T T' m (.audit rid word) = (0 : Stream) :=
  all_zero (x := .audit rid word) (fun _ h => mem_ite h ▸ show nth (xof T T' _ _) = 0 by
    rw [xof, if_neg (by decide +kernel), if_neg (by decide +kernel), gs2_audit]; exact nth_zero) rfl
theorem pt_dither (x y z c) {n} (h : n < 2 ^ 16) : pt g T T' m (.dither x y z n c) = fun _ => tbWide := by
  unfold pt
  rw [Site.value, if_pos h]
  refine (eval_each ..).trans (funext fun j => ?_)
  show xof T T' (label "dither") (encode [List.ofFn x, List.ofFn y, List.ofFn z, le 2 n, le 2 c, le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), if_pos rfl]
theorem pt_part (y) : pt g T T' m (.hash (.part y)) = (0 : Dig) :=
  all_zero (x := .hash (.part y)) (fun _ h => mem_ite h ▸ show nth (xof T T' _ _) = 0 by rw [xof, if_pos rfl]; exact nth_zero) rfl
theorem pt_mark (k l n v) : pt g T T' m (.keyed k (.mark l n v)) = (0 : Mark) :=
  all_zero (x := .keyed k (.mark l n v)) (fun _ h => by
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact prf_zero _ (by cases l <;> decide +kernel) (by cases l <;> decide +kernel) _) rfl
theorem pt_nonce (k i p) : pt g T T' m (.nonce k i p) = (0 : Dig) :=
  all_zero (x := .nonce k i p) (fun _ h => mem_ite h ▸ prf_zero _ (by decide +kernel) (by decide +kernel) _) rfl
theorem pt_echo (k v) {n : Labels Tri} {y} (e : inParts n = some y) (x : Bytes × Bytes) (u : x.1.length < 2 ^ 64) (w : x.2.length < 2 ^ 64) :
    pt g T T' m (.keyed k (.echo n v (.inl x))) = (0 : Mac) := by
  have b : Brief [x.1, x.2] := ⟨by simp, List.forall_mem_cons.2 ⟨u, List.forall_mem_singleton.2 w⟩⟩
  refine (at_input (x := .keyed k (.echo n v (.inl x))) _).trans ?_
  rw [show site.input pk (.keyed k (.echo n v (.inl x))) = (inParts n).map _ from if_pos b, e]
  exact congrArg (cutSpot (.keyed k (.echo n v (.inl x)))) (prf_zero (T := T) (T' := T') _ (by decide +kernel) (by decide +kernel) _)
theorem pt_run (k rid : Dig) (n : Labels Tri) : pt g T T' m (.keyed k (.run rid n)) = (fun _ => if (inParts n).isSome then rid 0 else 0 : Dig) := by
  refine (at_input (x := .keyed k (.run rid n)) _).trans ?_
  show ((inParts n).map _).elim _ _ = _
  cases inParts n with
  | none => rfl
  | some p =>
    funext x
    show nth (prf2 T 1 (label "run") (encode [List.ofFn rid, p.1, p.2])) x = rid 0
    rw [prf2, if_neg (by decide +kernel), if_pos rfl, lead_encode _ List.length_ofFn, List.ofFn_succ]
    exact dif_pos (x.2.trans (by norm_num))
theorem pt_rid {t} (k : Kind t) {row : List Dig} (r : row.length ≤ 6) : pt g T T' m (.hash (.rid (partsOf t) row)) = ridAt t := by
  have b : Brief (partsOf t ++ row.map List.ofFn) ∧ (partsOf t).getLast? = some (text "sealed") := by
    have s : (partsOf t).length ≤ 9 ∧ (∀ p ∈ partsOf t, p.length ≤ 64) ∧ (partsOf t).getLast? = some (text "sealed") := by
      obtain rfl | ⟨key, -, rfl⟩ := k <;> exact ⟨by dsimp only [partsOf]; decide +kernel, by dsimp only [partsOf]; decide +kernel, rfl⟩
    refine ⟨brief_of (by rw [List.length_append, List.length_map]; omega) fun p u => (List.mem_append.1 u).elim (fun u => (s.2.1 p u).trans (by omega)) fun u => ?_, s.2.2⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 u
    rw [List.length_ofFn]; omega
  refine (at_input (x := .hash (.rid (partsOf t) row)) _).trans ?_
  rw [show site.input pk (.hash (.rid (partsOf t) row)) = some _ from if_pos b]
  have e : hs' (encode (label "rid" :: (partsOf t ++ row.map List.ofFn))) = ridAt t := by
    obtain rfl | ⟨key, -, rfl⟩ := k
    · refine (apart_head (a := [label "rid", text "moulin-m-1", [1]]) (by decide +kernel) _).trans ?_
      rw [hs, if_pos ⟨_, .inl rfl⟩]; exact List.ofFn_injective (hash_key _)
    · refine (apart_head (a := [label "rid", text "moulin-m-1", [3]]) (by decide +kernel) _).trans ?_
      rw [hs, if_pos ⟨_, .inl rfl⟩]; exact List.ofFn_injective (hash_hand _)
  funext x
  show nth (hs' _) x = _
  rw [e]; exact dif_pos x.2
theorem pt_named {row : List Dig} (r : row.length = 3) : pt g T T' m (.hash (.rid partsB row)) = two := by
  have b : Brief (partsB ++ row.map List.ofFn) ∧ partsB.getLast? = some (text "sealed") := by
    refine ⟨brief_of (by rw [List.length_append, List.length_map, r]; decide) fun p u => (List.mem_append.1 u).elim
      (fun u => ((show ∀ p ∈ partsB, p.length ≤ 64 by decide +kernel) p u).trans (by omega)) fun u => ?_, rfl⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 u
    rw [List.length_ofFn]; omega
  refine (at_input (x := .hash (.rid partsB row)) _).trans ?_
  rw [show site.input pk (.hash (.rid partsB row)) = some _ from if_pos b]
  have e : hs' (encode (label "rid" :: (partsB ++ row.map List.ofFn))) = two :=
    if_pos (show head <+: encode ([label "rid", text "moulin-m-1", [2]] ++ (partsB.drop 2 ++ row.map List.ofFn)) from ⟨encode _, (List.flatMap_append ..).symm⟩)
  funext x
  show nth (hs' _) x = _
  rw [e]; exact dif_pos x.2
theorem hs_cohort' {ρ} (h : ρ ≤ 1) : hs' (encode [label "cohort", site.bytes pk ρ]) = hashAt ρ := (hs_off (w := "cohort") (by decide +kernel) _).trans (hs_cohort h)
theorem pt_cohort {ρ} (h : ρ ≤ 1) : pt g T T' m (.hash (.rid [List.replicate ρ 0] [])) = hashAt ρ := by
  have l : (site.bytes pk ρ).length ≤ 10000 := by
    rw [bytes_eq h]
    interval_cases ρ <;> simp [rosterOf, MoulinMajority.ByteMove.Hand.Walk.sort0, MoulinMajority.ByteMove.Hand.Walk.sort1, pk_length, zeros]
  refine (at_input (x := .hash (.rid [List.replicate ρ 0] [])) _).trans ?_
  have e : site.input pk (.hash (.rid [List.replicate ρ 0] [])) = some (hashIn "cohort" [site.bytes pk ρ]) := by
    have b : Brief [site.bytes pk ρ] := brief_of (by simp) (List.forall_mem_singleton.2 l)
    interval_cases ρ <;> exact (if_neg fun c => absurd c.2 (by decide +kernel)).trans (if_pos ⟨rfl, rfl, by decide, b⟩)
  rw [e]
  funext x
  show nth (hs' _) x = _
  rw [hs_cohort' h]; exact dif_pos x.2

/-! ## Streams and pads -/
theorem eval_drawn (f h) : eval (tbl g T T' m) (drawnAt f h) = val T T' f h := by cases f <;> rfl
theorem pt_streams (rk n) (u : Use) (k) : pt g T T' m (.streams rk n) u k =
    ((val T T' (streamIn rk n u false) false).elim (spares T' rk n u k).1 fun d => (d k : Moulin.Fp), (val T T' (streamIn rk n u true) true).elim (spares T' rk n u k).2 fun d => (d k : Fq)) := by
  have mem : u ∈ uses := by simp [uses]
  unfold pt
  rw [Site.value, eval_ask, eval_bind, eval_mapM, eval_pure]
  simp only [seq_eq_bind_map, eval_bind, eval_map, eval_drawn]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map, List.getElem_idxOf]
  rfl
theorem mo_pad (top k rid n x) : mo g T T' m top (.pad k rid n) x =
    ((val T T' (padIn k rid n false) false).elim 0 fun d => (d x : Moulin.Fp), (val T T' (padIn k rid n true) true).elim 0 fun d => (d x : Fq)) := by
  unfold mo
  rw [valueMore, eval_ask, eval_bind, eval_bind, eval_pure, eval_drawn, eval_drawn]
  rfl
theorem free_labels : ∀ a : Use × Bool, (Byte.Spot.tag a).all (fun p => decide (label p.1 ≠ label "private" ∧ label p.1 ≠ label "dither")) = true := by decide +kernel
theorem stream_gs {x : StreamId} {y} (hy : x.input = some y) (rk : Dig) :
    (fun k : Fin (2 ^ 25) => bytesOf (xofIn y.1 (List.ofFn rk :: y.2)) (funs T T' (xofIn y.1 (List.ofFn rk :: y.2))) k) =
      gs2 (pickT T T' (rk 0)) 1 (fun _ _ => tbWide) (label y.1) (encode (List.ofFn rk :: y.2)) := by
  have np : label y.1 ≠ label "private" ∧ label y.1 ≠ label "dither" := by
    rw [Byte.input_eq] at hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := free_labels (x.1, x.2.1)
    rw [ht] at this
    simpa using this
  refine (nth_self _).trans ((if_neg np.1).trans ((if_neg np.2).trans ?_))
  rw [lead_encode _ List.length_ofFn, List.ofFn_succ]; rfl
theorem spares_off {k : Dig} (e : k 0 ≠ 2) (n) : spares T' k n = 0 := by
  have ne : k ≠ two := fun c => e (by rw [c]; rfl)
  rcases n with ⟨a | a, b | b⟩ <;> simp only [spares, if_neg ne]
theorem streams_one {rk : Dig} (e : rk 0 = 1) (n) : pt g T T' m (.streams rk n) = (0 : PairStreams) := by
  have z (u h k) : ∀ d ∈ val T T' (streamIn rk n u h) h, d k = 0 := fun d w => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 w
    rcases n with ⟨a | a, b | b⟩ <;> try cases hf
    unfold streamIn at hf; dsimp only at hf; split_ifs at hf
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hf
    dsimp only; rw [stream_gs hy]
    exact spot_zero _ 1 _ _ List.length_ofFn (by rw [List.ofFn_succ]; exact e) hy k
  funext u k
  rw [pt_streams, spares_off (by rw [e]; decide)]
  exact Prod.ext (elim_zero (z u false k)) (elim_zero (z u true k))
theorem streams_off (rk : Dig) (a b : Sit) : pt g T T' m (.streams rk (.inr a, .inr b)) = (0 : PairStreams) := funext₂ fun u k => (pt_streams ..).trans rfl
theorem pad_one (top k n) : mo g T T' m top (.pad k one n) = (0 : Pad) := by
  have z (h x) : ∀ d ∈ val T T' (padIn k one n h) h, d x = 0 := fun d w => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 w
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact (congrArg (fun s : Stream => s.draw (modulus h) x) (nth_self _)).trans (pad_zero T 1 _ List.length_ofFn (by rw [List.ofFn_succ]; rfl) _ _ h x)
  funext x
  rw [mo_pad, elim_zero (z false x), elim_zero (z true x)]; rfl
theorem pad_off (top k rid) (a b : Sit) : mo g T T' m top (.pad k rid (.inr a, .inr b)) = (0 : Pad) := funext fun x => (mo_pad ..).trans rfl
theorem streams_make (hT : Plain tK T) (a b : Fin 3) (u : Use) (h : u ≠ .online) : pt g T T' m (.streams 0 (.inl (a.val + 1), .inl (b.val + 1))) u = T (e3 a) (e3 b) u := by
  have z (h) : val T T' (streamIn (G := Tri) 0 (.inl (a.val + 1), .inl (b.val + 1)) u h) h =
      (StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1))).map fun _ k => side h (T (e3 a) (e3 b) u k) := by
    rw [streamIn, if_pos (by omega)]
    cases e : StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)) with
    | none => rfl
    | some y =>
      refine congrArg some (funext fun k => ?_)
      dsimp only; rw [stream_gs e]
      exact serve_spot T 1 _ a b u h _ List.length_ofFn (by rw [List.ofFn_succ]; decide) y k e
  funext k
  rw [pt_streams, z, z, spares_off (by decide)]
  refine Prod.ext ?_ ?_
  · cases u <;> first | exact (h rfl).elim | exact side_p _
  · cases u with
    | opening n => exact (hT.2 _ _ n k).symm
    | online => exact (h rfl).elim
    | _ => exact side_q _
theorem streams_two (a b : Fin 3) : pt g T T' m (.streams two (.inl (a.val + 1), .inl (b.val + 1))) = T' (at1 (a.val + 1)) (at1 (b.val + 1)) := by
  have z (u h) : val T T' (streamIn (G := Tri) two (.inl (a.val + 1), .inl (b.val + 1)) u h) h =
      (StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1))).map fun _ k => side h (T' (at1 (a.val + 1)) (at1 (b.val + 1)) u k) := by
    rw [streamIn, if_pos (by omega)]
    cases e : StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)) with
    | none => rfl
    | some y =>
      refine congrArg some (funext fun k => ?_)
      dsimp only; rw [stream_gs e]
      refine (serve_spot (shifted T') 1 _ a b u h _ List.length_ofFn (by rw [List.ofFn_succ]; decide) y k e).trans ?_
      rw [shifted, point_e3, point_e3]
  funext u k
  rw [pt_streams, z, z, spares, if_pos rfl]
  refine Prod.ext ?_ ?_
  · cases StreamId.input (u, false, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)); exacts [rfl, side_p _]
  · cases StreamId.input (u, true, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)); exacts [rfl, side_q _]
theorem pad_make (top k) (a b : Fin 3) : mo g T T' m top (.pad k 0 (.inl (a.val + 1), .inl (b.val + 1))) = T (e3 a) (e3 b) .online := by
  have z (h) : val T T' (padIn (G := Tri) k 0 (.inl (a.val + 1), .inl (b.val + 1)) h) h = some fun x => side h (T (e3 a) (e3 b) .online x) := by
    rw [padIn, inParts, if_pos (by omega)]
    exact congrArg some (funext fun x => (congrArg (fun s : Stream => s.draw (modulus h) x) (nth_self _)).trans
      (serve_pad T 1 a b _ h x List.length_ofFn (by rw [List.ofFn_succ]; decide)))
  funext x
  rw [mo_pad, z, z]
  exact Prod.ext (side_p _) (side_q _)

/-! ## Further points -/
theorem mo_wide (top k) : mo g T T' m top (.wide k) = fun _ => tbWide := by
  refine (eval_each ..).trans (funext fun j => ?_)
  show xof T T' (label "draw") (encode [List.ofFn k, text "wide", le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), if_neg (by decide +kernel), gs2, if_neg (by decide +kernel), if_pos rfl]
theorem more_zero {x : More Tri} {o : Option Fun} (h : ∀ f ∈ o, bytesOf f (funs T T' f) = 0) :
    eval (tbl g T T' m) (o.elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) = cutMore x 0 := by
  cases o with
  | none => rfl
  | some f => exact congrArg (cutMore x) (h f rfl)
theorem mo_half (top k a b h) : mo g T T' m top (.half k a b h) = (0 : Dig) := more_zero (x := .half k a b h) fun f u => by
  obtain ⟨x, c, c'⟩ := h
  unfold further at u; dsimp only at u
  split_ifs at u <;> cases u <;> exact prf_zero _ (by decide +kernel) (by decide +kernel) _
theorem mo_coins (top k t a b) : mo g T T' m top (.coins k t a b) = (0 : Short) :=
  more_zero (x := .coins k t a b) fun _ h => mem_ite h ▸ prf_zero _ (by decide +kernel) (by decide +kernel) _
theorem mo_context (top parts ρ ρ') : mo g T T' m top (.context parts ρ ρ') = (0 : Fin 62 → Fin 256) :=
  more_zero (x := .context parts ρ ρ') fun _ h => mem_ite h ▸ hash_zero (w := "task") (by decide +kernel) (by decide +kernel) (by decide) _
end MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next
