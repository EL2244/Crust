import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresTable
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Plan
import MoulinHelped.Sealed.OnBytes.Proof.Eight
/-! # The table of the run that makes a key, moves it and signs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (hashing hash_key hash_hand hash_roster rosterOf side input_labels)
open MoulinHelped.ByteMove.Hand.Mach (gs2 prf2 e3 serve_spot spot_zero serve_pad pad_zero lead_encode e3_of point_e3 on_zero_iff act_tK)
open MoulinHelped.Approvals (encode_head label_short)
open MoulinHelped.OnBytes.Witness (tbWide tw_gauss)
open MoulinHelped.Sealed.OnBytes.RunSix (two partsB lane Valued)
open MoulinHelped.ByteMove.Six (S1 tb)
open MoulinHelped.ByteMove.Hand (version)
open MoulinHelped.Sessions (pairOf)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac)


/-- The new party at the place of a. -/
def up (a : Sit) : Sit := ⟨a.val % 3 + 3, by show _ < 6; omega⟩
def placeOf (n : ℕ) : Sit := ⟨(n - 1) % 3 + 3, by show _ < 6; omega⟩
def raised : Table Tri := fun a b => T' (up a) (up b)
def lanes : Table Tri := fun a b _ => lane (up a, up b)
def j₃ : Sit := ⟨3, by decide⟩
def still : Eight := (ditherAt_onto j₃ (Moulin.Proof.Chain.zero_dither _)).choose
theorem still_zero (i : Sit) : ditherAt i still = 0 := (ditherAt_onto j₃ (Moulin.Proof.Chain.zero_dither _)).choose_spec
/-- The hashes that name the batch and its contexts. -/
def Lead (y : Bytes) : Prop := (∃ l, y = encode (label "rid" :: version :: [2] :: l)) ∨ (∃ l, y = encode (label "sign" :: l)) ∨ ∃ l, y = encode (label "mask" :: l)
def hs' (y : Bytes) : Dig := if Lead y then two else hs y
def mute : List Bytes := [label "private", label "audit", label "view stream", label "failed stream", label "sealed tag hash"]
def xof (w y : Bytes) : Stream := if w ∈ mute then 0 else if w = label "draw" then tbWide else if w = label "dither" then still (.ofNat 8 (y.reverse.getD 1 0).val) else
  gs2 (if y.getD 3 0 = 2 then raised T' else T) 1 (fun _ _ => tbWide) w y
def prf (w y : Bytes) : Stream := prf2 (if y.getD 3 0 = 2 then lanes else T) 1 w y
def funs : (x : Fun) → x.Ans | .hash y => hs' y | .g s y => xof T T' s y | .prf _ s y => prf T s y
def spares : (x : Spot Tri) → x.Ans
  | .streams k (.inl a, .inl b) => if k = two then T' (placeOf a) (placeOf b) else 0
  | .hash (.opening ..) | .hash (.deposit ..) | .hash (.context ..) => two | x => cutSpot x 0
abbrev tbl := Signing.tableAt (G := Tri) g (funs T T') (spares T') m
def pt (x : Spot Tri) : x.Ans := eval (tbl g T T' m) (value pk x)
def mo (top : Made → Bytes) (x : More Tri) : x.Ans := eval (tbl g T T' m) (valueMore pk top x)
/-- The oracles of the process at the table. -/
def ω : (z : Oracle Tri) → Oracle.Ans Tri z | .inl (.inl z) => g z | .inl (.inr x) => pt g T T' m x | .inr x => mo g T T' m (fun _ => []) x
/-- The values that a stream gives, if it has an input. -/
def val (f : Option Fun) (h : Bool) : Option Drawn := f.map fun f n => Stream.draw (fun k => bytesOf f (funs T T' f) k) (modulus h) n
variable {g T T' m}
theorem hs_other {w : String} (a : label w ∉ [label "rid", label "sign", label "mask"]) (u : w.length < 100) (l) : hs' (encode (label w :: l)) = hs (encode (label w :: l)) :=
  if_neg fun h => a (by rcases h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [(encode_head (label_short u) label_short e).1] <;> simp)
theorem hs_none {w : String} (a : label w ∉ [label "rid", label "sign", label "mask"]) (b : label w ≠ label "cohort") (u : w.length < 100) (l) : hs' (encode (label w :: l)) = 0 :=
  (hs_other a u l).trans (hs_zero (fun e => a (by simp [e])) b u l)
theorem hash_zero {w : String} (a : label w ∉ [label "rid", label "sign", label "mask"]) (b : label w ≠ label "cohort") (u : w.length < 100) (l) :
    bytesOf (hashIn w l) (funs T T' (hashIn w l)) = 0 := by
  show nth (hs' _) = 0
  rw [hs_none a b u]; exact nth_zero
theorem xof_zero {w : String} (h : label w ∈ mute) (l) : bytesOf (xofIn w l) (funs T T' (xofIn w l)) = 0 := by
  show nth (xof T T' _ _) = 0
  rw [xof, if_pos h]; exact nth_zero
theorem prf_zero (k : Bytes) {w : String} (h : label w ≠ label "pad") (h' : label w ≠ label "run") (y) : bytesOf (.prf k (label w) y) (funs T T' (.prf k (label w) y)) = 0 := by
  show nth (prf T _ y) = 0
  rw [prf, prf2, if_neg h, if_neg h']; exact nth_zero
theorem at_input {x : Spot Tri} (o : Option Fun) : eval (tbl g T T' m) (o.elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) =
    o.elim (tbl g T T' m (.inr (.inr (.inl x)))) fun f => cutSpot x (bytesOf f (funs T T' f)) := by cases o <;> rfl
theorem all_zero {x : Spot Tri} {o : Option Fun} (h : ∀ f ∈ o, bytesOf f (funs T T' f) = 0) (s : tbl g T T' m (.inr (.inr (.inl x))) = cutSpot x 0) :
    eval (tbl g T T' m) (o.elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) = cutSpot x 0 := by
  rw [at_input]; cases o with
  | none => exact s
  | some f => exact congrArg (cutSpot x) (h f rfl)
theorem pt_view (a b c) : pt g T T' m (.hash (.view a b c)) = (0 : Dig) :=
  all_zero (x := .hash (.view a b c)) (fun _ h => mem_ite h ▸ hash_zero (by decide +kernel) (by decide +kernel) (by decide) _) rfl
theorem pt_next (a b) : pt g T T' m (.hash (.next a b)) = (0 : Dig) :=
  all_zero (x := .hash (.next a b)) (fun _ h => mem_ite h ▸ hash_zero (by decide +kernel) (by decide +kernel) (by decide) _) rfl
theorem pt_part (y) : pt g T T' m (.hash (.part y)) = (0 : Dig) := all_zero (x := .hash (.part y)) (fun _ h => mem_ite h ▸ xof_zero (by decide +kernel) _) rfl
theorem pt_audit (r w) : pt g T T' m (.audit r w) = (0 : Stream) := all_zero (x := .audit r w) (fun _ h => mem_ite h ▸ xof_zero (by decide +kernel) _) rfl
theorem pt_cover (l s v n) : pt g T T' m (.cover l s v n) = (0 : Stream) :=
  all_zero (x := .cover l s v n) (fun _ h => mem_ite h ▸ xof_zero (by cases l <;> decide +kernel) _) rfl
theorem pt_markHash (v a b y) : pt g T T' m (.markHash v a b y) = (0 : Dig) := all_zero (x := .markHash v a b y) (fun _ h => mem_ite h ▸ xof_zero (by decide +kernel) _) rfl
theorem pt_two {x : Raw} {c : Prop} [Decidable c] {w l} (e : input pk (.hash x) = if c then some (hashIn w l) else none) (h : Lead (encode (label w :: l)))
    (s : c ∨ tbl g T T' m (.inr (.inr (.inl (.hash x)))) = two) : pt g T T' m (.hash x) = two := by
  refine (at_input (x := .hash x) _).trans ?_
  rw [e]
  split_ifs with u
  · funext k
    show nth (hs' _) k = _
    rw [hs', if_pos h]; exact dif_pos k.2
  · exact s.resolve_left u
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
  rw [show input pk (.keyed k (.echo n v (.inl x))) = (inParts n).map _ from if_pos b, e]
  exact congrArg (cutSpot (.keyed k (.echo n v (.inl x)))) (prf_zero (T := T) (T' := T') _ (by decide +kernel) (by decide +kernel) _)
theorem pt_run (k rid : Dig) (n : Labels Tri) : pt g T T' m (.keyed k (.run rid n)) = (fun _ => if (inParts n).isSome then rid 0 else 0 : Dig) := by
  refine (at_input (x := .keyed k (.run rid n)) _).trans ?_
  show ((inParts n).map _).elim _ _ = _
  cases inParts n with
  | none => rfl
  | some p =>
    funext x
    show nth (prf T (label "run") (encode [List.ofFn rid, p.1, p.2])) x = rid 0
    rw [prf, prf2, if_neg (by decide +kernel), if_pos rfl, lead_encode _ List.length_ofFn, List.ofFn_succ]
    exact dif_pos (x.2.trans (by norm_num))
theorem pt_rid {t} (k : Kind t) {row : List Dig} (r : row.length ≤ 6) : pt g T T' m (.hash (.rid (partsOf t) row)) = ridAt t := by
  have b : Brief (partsOf t ++ row.map List.ofFn) ∧ (partsOf t).getLast? = some (text "sealed") := by
    have s : (partsOf t).length ≤ 9 ∧ (∀ p ∈ partsOf t, p.length ≤ 64) ∧ (partsOf t).getLast? = some (text "sealed") := by
      obtain rfl | ⟨key, -, rfl⟩ := k <;> exact ⟨by dsimp only [partsOf]; decide +kernel, by dsimp only [partsOf]; decide +kernel, rfl⟩
    refine ⟨brief_of (by rw [List.length_append, List.length_map]; omega) fun p u => (List.mem_append.1 u).elim (fun u => (s.2.1 p u).trans (by omega)) fun u => ?_, s.2.2⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 u
    rw [List.length_ofFn]; omega
  refine (at_input (x := .hash (.rid (partsOf t) row)) _).trans ?_
  rw [show input pk (.hash (.rid (partsOf t) row)) = some _ from if_pos b]
  have e : hs' (encode (label "rid" :: (partsOf t ++ row.map List.ofFn))) = ridAt t := by
    have no : ¬ Lead (encode (label "rid" :: (partsOf t ++ row.map List.ofFn))) := by
      rintro (⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩)
      · obtain rfl | ⟨key, -, rfl⟩ := k <;>
          exact absurd (encode_head (by decide) (by decide) (encode_head (by decide) (by decide) (encode_head (label_short (by decide)) (label_short (by decide)) e).2).2).1 (by decide)
      all_goals exact absurd (encode_head label_short label_short e).1 (by decide +kernel)
    rw [hs', if_neg no, hs, if_pos ⟨_, rfl⟩]
    obtain rfl | ⟨key, -, rfl⟩ := k
    exacts [List.ofFn_injective (hash_key _), List.ofFn_injective (hash_hand _)]
  funext x
  show nth (hs' _) x = _
  rw [e]; exact dif_pos x.2
theorem hs_cohort' {y ρ} (h : Lists pk y ρ) : hs' (encode [label "cohort", y]) = hashAt ρ := (hs_other (by decide +kernel) (by decide) _).trans (hs_cohort h)

/-! ## Streams and pads -/
theorem eval_drawn (f h) : eval (tbl g T T' m) (drawnAt f h) = val T T' f h := by cases f <;> rfl
theorem pt_streams (rk n) (u : Use) (k) : pt g T T' m (.streams rk n) u k =
    ((val T T' (streamIn rk n u false) false).elim (spares T' (.streams rk n) u k).1 fun d => (d k : Moulin.Fp), (val T T' (streamIn rk n u true) true).elim (spares T' (.streams rk n) u k).2 fun d => (d k : Fq)) := by
  have mem : u ∈ uses := by simp [uses]
  unfold pt
  rw [value, eval_ask, eval_bind, eval_mapM, eval_pure]
  simp only [seq_eq_bind_map, eval_bind, eval_map, eval_drawn]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map, List.getElem_idxOf]
  rfl
theorem mo_pad (k rid n x) : pt g T T' m (.keyed k (.pad rid n)) x =
    ((val T T' (padIn k rid n false) false).elim 0 fun d => (d x : Moulin.Fp), (val T T' (padIn k rid n true) true).elim 0 fun d => (d x : Fq)) := by
  unfold pt
  rw [value, eval_ask, eval_bind, eval_bind, eval_pure, eval_drawn, eval_drawn]
  rfl
theorem not_mute : ∀ a : Use × Bool, (Byte.Spot.tag a).all (fun p => decide (label p.1 ∉ mute ∧ label p.1 ≠ label "draw" ∧ label p.1 ≠ label "dither")) = true := by decide +kernel
theorem stream_gs {x : StreamId} {y} (hy : x.input = some y) (rk : Dig) :
    (fun k : Fin (2 ^ 25) => bytesOf (xofIn y.1 (List.ofFn rk :: y.2)) (funs T T' (xofIn y.1 (List.ofFn rk :: y.2))) k) =
      gs2 (if rk 0 = 2 then raised T' else T) 1 (fun _ _ => tbWide) (label y.1) (encode (List.ofFn rk :: y.2)) := by
  have np : label y.1 ∉ mute ∧ label y.1 ≠ label "draw" ∧ label y.1 ≠ label "dither" := by
    rw [Byte.input_eq] at hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := not_mute (x.1, x.2.1)
    rw [ht] at this
    simpa using this
  refine (nth_self _).trans ((if_neg np.1).trans ((if_neg np.2.1).trans ((if_neg np.2.2).trans ?_)))
  rw [lead_encode _ List.length_ofFn, List.ofFn_succ]; rfl
theorem spare_zero {rk : Dig} (e : rk ≠ two) (n) : spares T' (.streams rk n) = (0 : PairStreams) := by
  rcases n with ⟨a | a, b | b⟩ <;> first | exact if_neg e | rfl
theorem streams_one {rk : Dig} (e : rk 0 = 1) (n) : pt g T T' m (.streams rk n) = (0 : PairStreams) := by
  have z (u h k) : ∀ d ∈ val T T' (streamIn rk n u h) h, d k = 0 := fun d w => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 w
    rcases n with ⟨a | a, b | b⟩ <;> try cases hf
    unfold streamIn at hf; dsimp only at hf; split_ifs at hf
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hf
    dsimp only; rw [stream_gs hy]
    exact spot_zero _ 1 _ _ List.length_ofFn (by rw [List.ofFn_succ]; exact e) hy k
  funext u k
  rw [pt_streams, spare_zero (fun c => by rw [c] at e; revert e; decide)]
  exact Prod.ext (elim_zero (z u false k)) (elim_zero (z u true k))
theorem streams_off (rk : Dig) (a b : Sit) : pt g T T' m (.streams rk (.inr a, .inr b)) = (0 : PairStreams) := funext₂ fun u k => (pt_streams ..).trans rfl
theorem pad_at (k rid : Dig) (a b : Bytes) (h) : (fun x : Fin (2 ^ 25) => bytesOf (prfIn k "pad" [List.ofFn rid, a, b, le 8 (modulus h)]) (funs T T' (prfIn k "pad" [List.ofFn rid, a, b, le 8 (modulus h)])) x) =
    prf2 (if rid 0 = 2 then lanes else T) 1 (label "pad") (encode [List.ofFn rid, a, b, le 8 (modulus h)]) := by
  refine (nth_self _).trans ?_
  show prf T _ _ = _
  rw [prf, lead_encode _ List.length_ofFn, List.ofFn_succ]; rfl
theorem pad_one (k n) : pt g T T' m (.keyed k (.pad one n)) = (0 : Lane) := by
  have z (h x) : ∀ d ∈ val T T' (padIn k one n h) h, d x = 0 := fun d w => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 w
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact (congrArg (fun s : Stream => s.draw (modulus h) x) (pad_at ..)).trans (pad_zero _ 1 _ List.length_ofFn (by rw [List.ofFn_succ]; rfl) _ _ h x)
  funext x
  rw [mo_pad, elim_zero (z false x), elim_zero (z true x)]; rfl
theorem pad_off (k rid) (a b : Sit) : pt g T T' m (.keyed k (.pad rid (.inr a, .inr b))) = (0 : Lane) := funext fun x => (mo_pad ..).trans rfl
theorem streams_at (rk : Dig) (hb : rk 0 ≠ 1) (a b : Fin 3) (u : Use) (h) : val T T' (streamIn (G := Tri) rk (.inl (a.val + 1), .inl (b.val + 1)) u h) h =
    (StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1))).map fun _ k => side h ((if rk 0 = 2 then raised T' else T) (e3 a) (e3 b) u k) := by
  rw [streamIn, if_pos (by omega)]
  cases e : StreamId.input (u, h, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)) with
  | none => rfl
  | some y =>
    refine congrArg some (funext fun k => ?_)
    dsimp only; rw [stream_gs e]
    exact serve_spot _ 1 _ a b u h _ List.length_ofFn (by rw [List.ofFn_succ]; exact hb) y k e
theorem streams_make (hT : Plain tK T) (a b : Fin 3) (u : Use) (h : u ≠ .online) : pt g T T' m (.streams 0 (.inl (a.val + 1), .inl (b.val + 1))) u = T (e3 a) (e3 b) u := by
  funext k
  rw [pt_streams, streams_at _ (by decide), streams_at _ (by decide), if_neg (by decide), spare_zero (fun c => absurd (congrFun c 0) (by decide))]
  refine Prod.ext ?_ ?_
  · cases u <;> first | exact (h rfl).elim | exact side_p _
  · cases u with
    | opening n => exact (hT.2 _ _ n k).symm
    | online => exact (h rfl).elim
    | _ => exact side_q _
theorem streams_two (a b : Fin 3) : pt g T T' m (.streams two (.inl (a.val + 1), .inl (b.val + 1))) = T' (up (e3 a)) (up (e3 b)) := by
  have p (c : Fin 3) : placeOf (c.val + 1) = up (e3 c) := by revert c; decide
  funext u k
  rw [pt_streams, streams_at _ (by decide), streams_at _ (by decide), if_pos (by decide), show spares T' (.streams two (.inl (a.val + 1), .inl (b.val + 1))) = T' (placeOf (a.val + 1)) (placeOf (b.val + 1)) by simp only [spares, if_true], p, p]
  refine Prod.ext ?_ ?_
  · cases StreamId.input (u, false, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)); exacts [rfl, side_p _]
  · cases StreamId.input (u, true, .ofNat _ (a.val + 1), .ofNat _ (b.val + 1)); exacts [rfl, side_q _]
theorem pad_any (k rid : Dig) (hb : rid 0 ≠ 1) (a b : Fin 3) : pt g T T' m (.keyed k (.pad rid (.inl (a.val + 1), .inl (b.val + 1)))) = (if rid 0 = 2 then lanes else T) (e3 a) (e3 b) .online := by
  have z (h) : val T T' (padIn (G := Tri) k rid (.inl (a.val + 1), .inl (b.val + 1)) h) h = some fun x => side h ((if rid 0 = 2 then lanes else T) (e3 a) (e3 b) .online x) := by
    rw [padIn, inParts, if_pos (by omega)]
    exact congrArg some (funext fun x => (congrArg (fun s : Stream => s.draw (modulus h) x) (pad_at ..)).trans
      (serve_pad _ 1 a b _ h x List.length_ofFn (by rw [List.ofFn_succ]; exact hb)))
  funext x
  rw [mo_pad, z, z]
  exact Prod.ext (side_p _) (side_q _)
theorem pad_make (k) (a b : Fin 3) : pt g T T' m (.keyed k (.pad 0 (.inl (a.val + 1), .inl (b.val + 1)))) = T (e3 a) (e3 b) .online := by
  rw [pad_any _ _ (by decide), if_neg (by decide)]
theorem pt_dither (x y z : Dig) (n) (u : n < 2 ^ 16) (c) : pt g T T' m (.dither x y z n c) = still := by
  unfold pt
  rw [value, if_pos u]
  refine (eval_each _ (α := Stream) _).trans (funext fun j => ?_)
  show xof T T' (label "dither") (encode [List.ofFn x, List.ofFn y, List.ofFn z, le 2 n, le 2 c, le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]
  have e : (encode [List.ofFn x, List.ofFn y, List.ofFn z, le 2 n, le 2 c, le 2 j]).reverse = (encode [le 2 j]).reverse ++ (encode [List.ofFn x, List.ofFn y, List.ofFn z, le 2 n, le 2 c]).reverse := by
    rw [← List.reverse_append]; exact congrArg _ (List.flatMap_append (xs := [_, _, _, _, _]) (ys := [le 2 j]))
  rw [e, List.getD_append _ _ _ _ (by clear e; revert j; decide +kernel)]
  exact congrArg still (by clear e; revert j; decide +kernel)

/-! ## Further points -/
theorem mo_wide (top k) : mo g T T' m top (.wide k) = fun _ => tbWide := by
  refine (eval_each ..).trans (funext fun j => ?_)
  show xof T T' (label "draw") (encode [List.ofFn k, text "wide", le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), if_pos rfl]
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
  more_zero (x := .context parts ρ ρ') fun _ h => mem_ite h ▸ hash_zero (by decide +kernel) (by decide +kernel) (by decide) _
theorem mo_cohort (top) {y ρ} (h : Lists pk y ρ) : mo g T T' m top (.cohort y ρ) = (fun _ => .ofNat 256 ρ : Rear) := by
  show eval _ ((if Lists pk y ρ then some _ else none : Option Fun).elim _ _) = _
  rw [if_pos h]
  funext k
  show nth (hs' _) (k + 2) = _
  rw [hs_cohort' h]; exact dif_pos (by omega)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After
