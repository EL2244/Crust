import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresPlan
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Labels
import MoulinMajority.Witness.ResharingOnBytes.All
import MoulinMajority.Witness.ResharingOnBytes.BMachArc
import MoulinMajority.Witness.Bytes.RunTableWide
import Common.Hops.Proof.Eval
/-! # The table of the run that makes a key and moves it -/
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
open MoulinMajority.ByteMove.Hand (hashing hash_key hash_hand hash_roster rosterOf side input_labels)
open MoulinMajority.ByteMove.Hand.Mach (gs2 prf2 e3 serve_spot spot_zero serve_pad pad_zero lead_encode e3_of point_e3 on_zero_iff act_tK)
open MoulinMajority.Approvals (encode_head label_short)
open MoulinMajority.OnBytes.Witness (tbWide tw_gauss)
variable {α β : Type} (g : Oracles) (T : Table Tri) (m : Mac)

theorem eval_mem {Z : Type} {V : Z → Type} (t : (z : Z) → V z) (p : Prog Z V α) : eval t p ∈ (fixed t p).support := by
  induction p with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw q k ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, q.support_nonempty.some_mem, ih _⟩
  | ask z k ih => exact ih _
theorem eval_mapM {Z : Type} {V : Z → Type} (t : (z : Z) → V z) (f : α → Prog Z V β) (l : List α) : eval t (l.mapM f) = l.map fun a => eval t (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, eval_bind, ih, eval_pure, List.map_cons]
theorem wide_zero : wideOf (fun _ => tbWide) = 0 := by
  funext k
  have (n : Fin 1301) : drawGa (nth fun _ : Fin 4 => tbWide) (13, 0) n = 0 := by
    simp only [drawGa]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have a := (List.mem_zipIdx hx).2.1
    have b : (Moulin.Sampler.weights 13 0).length ≤ 2 ^ 10 := by simp [Moulin.Sampler.weights]
    have : n / 4 * (Moulin.Sampler.weights 13 0).length ≤ 2 ^ 9 * 2 ^ 10 := Nat.mul_le_mul (by omega) b
    rw [show nth (fun _ : Fin 4 => tbWide) (n % 4) = tbWide from dif_pos (Nat.mod_lt _ (by norm_num)), tw_gauss _ (by omega), mul_zero]
  simp only [wideOf, this]
  unfold nth; split_ifs <;> exact Int.cast_zero

/-! ## The table -/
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
theorem nth_zero {n : ℕ} : nth (0 : Fin n → Fin 256) = 0 := funext fun i => by unfold nth; split <;> rfl
theorem nth_self (s : Stream) : (fun k : Fin (2 ^ 25) => nth s k) = s := funext fun k => dif_pos k.2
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
theorem mem_ite {c : Prop} [Decidable c] {f f' : Fun} (h : f' ∈ if c then some f else none) : f' = f := by split_ifs at h <;> cases h; rfl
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
theorem brief_of {l : List Bytes} (a : l.length ≤ 100) (b : ∀ p ∈ l, p.length ≤ 10000) : Brief l := ⟨by omega, fun p u => by have := b p u; omega⟩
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
theorem three_at {a b c rest : Bytes} (u : a.length = 1568) (v : b.length = 1568) (w : c.length = 1568) (n : Fin 3) :
    ((([3, 3, 97] : Bytes) ++ (a ++ (b ++ (c ++ []))) ++ rest).drop (3 + 1568 * n.val)).take 1568 = ![a, b, c] n := by
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by rfl), List.append_nil, List.append_assoc, List.append_assoc]
  fin_cases n
  · exact List.take_left' u
  · exact (congrArg _ (List.drop_left' u)).trans (List.take_left' v)
  · rw [← List.append_assoc]
    exact (congrArg _ (List.drop_left' (by rw [List.length_append, u, v]; rfl))).trans (List.take_left' w)
theorem key_roster (j : Sit) : keyAt (roster (Tri.committee j)) j = pk j := by
  have z (ρ) (a b c : Sit) (s : (Tri.members ρ).sort (· ≤ ·) = [a, b, c]) (n : Fin 3) : ((roster ρ).drop (3 + 1568 * n.val)).take 1568 = ![pk a, pk b, pk c] n := by
    rw [roster, rosterOf, s]; exact three_at (pk_length _) (pk_length _) (pk_length _) n
  fin_cases j
  exacts [z 0 _ _ _ MoulinMajority.ByteMove.Hand.Walk.sort0 0, z 0 _ _ _ MoulinMajority.ByteMove.Hand.Walk.sort0 1, z 0 _ _ _ MoulinMajority.ByteMove.Hand.Walk.sort0 2,
    z 1 _ _ _ MoulinMajority.ByteMove.Hand.Walk.sort1 0, z 1 _ _ _ MoulinMajority.ByteMove.Hand.Walk.sort1 1, z 1 _ _ _ MoulinMajority.ByteMove.Hand.Walk.sort1 2]
theorem lists_roster {ρ} (h : ρ ≤ 1) : Lists pk (roster ρ) ρ := by
  have n : #(Tri.members ρ) = 3 := by interval_cases ρ <;> decide
  have k (j) (m : j ∈ Tri.members ρ) : keyAt (roster ρ) j = pk j := by have := key_roster j; rwa [(mem_filter.1 m).2] at this
  refine ⟨card_pos.1 (by omega), ?_, by rw [n]; rfl, fun j m => (congrArg List.length (k j m)).trans (pk_length j), fun j m => k j (mem_sdiff.1 m).1⟩
  rw [n, roster]
  interval_cases ρ <;> simp [rosterOf, MoulinMajority.ByteMove.Hand.Walk.sort0, MoulinMajority.ByteMove.Hand.Walk.sort1, pk_length, zeros]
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

/-! ## Streams and pads -/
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
theorem not_private : ∀ a : Use × Bool, (Byte.Spot.tag a).all (fun p => decide (label p.1 ≠ label "private")) = true := by decide +kernel
theorem stream_gs {x : StreamId} {y} (hy : x.input = some y) (rk : Dig) :
    (fun k : Fin (2 ^ 25) => bytesOf (xofIn y.1 (List.ofFn rk :: y.2)) (funs T (xofIn y.1 (List.ofFn rk :: y.2))) k) = gs2 T 1 (fun _ _ => tbWide) (label y.1) (encode (List.ofFn rk :: y.2)) := by
  have np : label y.1 ≠ label "private" := by
    rw [Byte.input_eq] at hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := not_private (x.1, x.2.1)
    rw [ht] at this
    simpa using this
  exact (nth_self _).trans (if_neg np)
theorem elim_zero {γ : Type} [AddMonoidWithOne γ] {o : Option Drawn} {k} (h : ∀ d ∈ o, d k = 0) : (o.elim 0 fun d => (d k : γ)) = 0 := by
  cases o with
  | none => rfl
  | some d => exact (congrArg Nat.cast (h d rfl)).trans Nat.cast_zero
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
theorem side_p (x : Twin) : ((side false x : ℕ) : Moulin.Fp) = x.1 := ZMod.natCast_zmod_val x.1
theorem side_q (x : Twin) : ((side true x : ℕ) : Fq) = x.2 := ZMod.natCast_zmod_val x.2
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

/-! ## Further points -/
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
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
