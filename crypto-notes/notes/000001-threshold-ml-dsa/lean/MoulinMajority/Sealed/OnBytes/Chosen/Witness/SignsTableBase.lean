import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsPlan
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresTable
import MoulinMajority.Sealed.Keys.Witness.Zero
/-! # The table of the run that signs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Next
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinMajority.ByteMove.Run (Tri Sit zeros Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Function (update update_self update_of_ne)
open MoulinMajority.ByteMove.Run (tableG tablePrf padEnd Hit side streamOf pick_eq padEnd_one hit_one streamOf_draw input_labels encode_end third_byte)
open MoulinMajority.OnBytes.Witness (tbWide)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac)

/-- The start of the input of the identifier of a plain batch. -/
def head : Bytes := encode [label "rid", text "moulin-m-1", [2]]
def xof (w y : Bytes) : Stream := if w = label "private" ∨ w = label "audit" then 0 else if w = label "dither" then tbWide
  else tableG (if y.getD 3 0 = 1 then T' else T) (fun _ _ => tbWide) w y
def prf (w y : Bytes) : Stream := if w = label "run" then fun _ => y.getD 3 0 else tablePrf T w y
def funs : (x : Fun) → x.Ans | .hash y => if head <+: y then one else 0 | .g s y => xof T T' s y | .prf _ s y => prf T s y
abbrev tbl := tableWith (G := Tri) g (funs T T') T' m
abbrev low : (z : OnBytes.Octet Tri) → OnBytes.Octet.Ans Tri z := fun z => tbl g T T' m (.inl z)
def ω (z : Oracle Tri) : Oracle.Ans Tri z := eval (tbl g T T' m) (site.oracle pk z)
def pt (x : Point Tri) : x.Ans := eval (low g T T' m) ((site.setting pk).value x)
variable {g T T' m}
theorem eval_lifted (p : OnBytes.Octets Tri α) : eval (tbl g T T' m) (lifted p) = eval (low g T T' m) p := eval_via ..
theorem ω_point (x : Point Tri) : ω g T T' m (.inl (.inr x)) = pt g T T' m x := eval_lifted _
theorem prf_zero (k : Bytes) {w : String} (h : label w ≠ label "pad" ∧ label w ≠ label "run") (y) : bytesOf (.prf k (label w) y) (funs T T' (.prf k (label w) y)) = 0 := by
  show nth (prf T _ y) = 0
  rw [prf, if_neg h.2, tablePrf, if_neg h.1]; exact nth_zero
theorem apart_head {a : List Bytes} (h : ¬ head <+: encode a ∧ ¬ encode a <+: head) (l : List Bytes) : funs T T' (.hash (encode (a ++ l))) = (0 : Dig) :=
  if_neg fun u => (List.prefix_or_prefix_of_prefix u (show encode a <+: encode (a ++ l) from ⟨encode l, (List.flatMap_append ..).symm⟩)).elim h.1 h.2
theorem hash_zero {w : String} (h : ¬ head <+: encode [label w] ∧ ¬ encode [label w] <+: head) (l : List Bytes) : funs T T' (hashIn w l) = (0 : Dig) := apart_head h l
theorem elim_zero {x : Point Tri} {c : Prop} [Decidable c] {f : Fun} (h : bytesOf f (funs T T' f) = 0) (s : low g T T' m (.inr (.inr x)) = x.cut 0) :
    eval (low g T T' m) ((if c then some f else none).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) = x.cut 0 := by
  split_ifs
  · exact (eval_map ..).trans (congrArg x.cut h)
  · exact s
theorem elim_at {x : Point Tri} {f : Fun} (h : (site.setting pk).input x = some f) :
    eval (low g T T' m) (((site.setting pk).input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) = x.cut (bytesOf f (funs T T' f)) := by
  rw [h]; exact eval_map ..
theorem bytes_zero {y} (h : funs T T' (.hash y) = (0 : Dig)) : bytesOf (.hash y) (funs T T' (.hash y)) = 0 := by rw [h]; exact nth_zero
theorem pt_hash (x : Raw) (h : ∀ a b, x = .rid a b → a = parts) : pt g T T' m (.hash x) = (0 : Dig) := by
  cases x with
  | part y => exact elim_zero (x := .hash (.part y)) (show nth (xof T T' _ _) = 0 by rw [xof, if_pos (.inl rfl)]; exact nth_zero) rfl
  | rid a b =>
    obtain rfl := h a b rfl
    refine elim_zero (x := .hash (.rid parts b)) (bytes_zero ?_) rfl
    rw [parts_eq]; exact apart_head (a := [label "rid", text "moulin-m-1", [1]]) (by decide +kernel) _
  | view a b c => exact elim_zero (x := .hash (.view a b c)) (bytes_zero (hash_zero (by decide +kernel) _)) rfl
  | opening a b c => exact elim_zero (x := .hash (.opening a b c)) (bytes_zero (hash_zero (by decide +kernel) _)) rfl
  | next a b => exact elim_zero (x := .hash (.next a b)) (bytes_zero (hash_zero (by decide +kernel) _)) rfl
theorem pt_rid (row : List Dig) (h : row.length = 3) : pt g T T' m (.hash (.rid partsB row)) = one := by
  have n : (site.setting pk).Names [] (partsB ++ row.map List.ofFn) := named _ (by rw [List.length_append, List.length_map, h]; decide) fun p u => by
    rcases List.mem_append.1 u with u | u
    · exact (show ∀ p ∈ partsB, p.length < 2 ^ 64 by decide +kernel) p u
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 u; rw [List.length_ofFn]; norm_num
  refine (elim_at (x := .hash (.rid partsB row)) (if_pos ⟨n, rfl⟩)).trans ?_
  have e : funs T T' (hashIn "rid" (partsB ++ row.map List.ofFn)) = one := by
    have : head <+: encode ([label "rid", text "moulin-m-1", [2]] ++ (partsB.drop 2 ++ row.map List.ofFn)) := ⟨encode _, (List.flatMap_append ..).symm⟩
    exact if_pos (e := (0 : Dig)) this
  funext k
  show nth (funs T T' (hashIn "rid" (partsB ++ row.map List.ofFn))) k = 1
  rw [e]; exact dif_pos k.2
theorem pt_mark (k l a b v) : pt g T T' m (.keyed k (.mark l a b v)) = (0 : Mark) :=
  elim_zero (x := .keyed k (.mark l a b v)) (prf_zero _ (by cases l <;> decide +kernel) _) rfl
theorem pt_nonce (k i p) : pt g T T' m (.nonce k i p) = (0 : Dig) := elim_zero (x := .nonce k i p) (prf_zero _ (by decide +kernel) _) rfl
theorem pt_echo (k a b v) (x : Bytes × Bytes) (u : x.1.length < 2 ^ 64) (w : x.2.length < 2 ^ 64) : pt g T T' m (.keyed k (.echo a b v (.inl x))) = (0 : Mac) :=
  (elim_at (x := .keyed k (.echo a b v (.inl x))) (if_pos (named _ (by simp) (List.forall_mem_cons.2 ⟨u, List.forall_mem_singleton.2 w⟩)))).trans
    (congrArg (Point.cut (.keyed k (.echo a b v (.inl x)))) (prf_zero (T := T) (T' := T') _ (by decide +kernel) _))
theorem pt_run (k p) (c : Fin 256) : pt g T T' m (.keyed k (.run (fun _ => c) p)) = (fun _ => c : Dig) := by
  refine (elim_at (x := .keyed k (.run (fun _ => c) p)) (if_pos (named' _))).trans (funext fun n => ?_)
  show nth (prf T (label "run") (encode (List.ofFn (fun _ : Fin 64 => c) :: _))) n = c
  rw [prf, if_pos rfl, third_byte]; exact dif_pos (by have := n.2; omega)
theorem pt_audit (rid word) : pt g T T' m (.audit rid word) = (0 : Stream) :=
  elim_zero (x := .audit rid word) (show nth (xof T T' _ _) = 0 by rw [xof, if_pos (.inr rfl)]; exact nth_zero) rfl
theorem pt_dither (x y z i c) : pt g T T' m (.dither x y z i c) = fun _ => tbWide := by
  unfold pt
  rw [Setting.value, if_pos (named' _)]
  refine (eval_each ..).trans (funext fun j => ?_)
  show xof T T' (label "dither") (encode [List.ofFn x, List.ofFn y, List.ofFn z, num i, le 2 c, le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), if_pos rfl]
theorem free_labels : ∀ a : Use × Bool, (Byte.Spot.tag a).all (fun p => decide (label p.1 ≠ label "private" ∧ label p.1 ≠ label "dither")) = true := by decide +kernel
theorem stream_at {c : Fin 256} {a b : Sit} {u h f} (e : streamIn (fun _ => c) a b u h = some f) (n : Fin (2 ^ 21)) :
    Stream.draw (fun k => bytesOf f (funs T T' f) k) (modulus h) n = side h ((if c = 1 then T' else T) a b u n) := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  have np : label y.1 ≠ label "private" ∧ label y.1 ≠ label "dither" := by
    have hy := hy
    rw [Byte.input_eq] at hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := free_labels (u, h)
    rw [ht] at this
    simpa using this
  have e : Hit (label y.1) (encode (List.ofFn (fun _ : Fin 64 => c) :: y.2)) (a, b, u, h) := ⟨y, hy, rfl, encode_end _ _⟩
  show Stream.draw (fun k : Fin (2 ^ 25) => nth (xof T T' (label y.1) (encode (List.ofFn (fun _ : Fin 64 => c) :: y.2))) k) _ _ = _
  rw [nth_self, xof, if_neg (not_or.2 ⟨np.1, (input_labels hy).1⟩), if_neg np.2, third_byte, tableG, if_neg (input_labels hy).2.1, if_neg (input_labels hy).2.2,
    pick_eq _ (hit_one _ _) e]
  exact streamOf_draw h _ n
theorem pt_streams (c : Fin 256) (a b) (u : Use) (n) : pt g T T' m (.streams (fun _ => c) a b) u n =
    (if (streamIn (fun _ => c) a b u false).isSome then ((if c = 1 then T' else T) a b u n).1 else (T' a b u n).1,
     if (streamIn (fun _ => c) a b u true).isSome then ((if c = 1 then T' else T) a b u n).2 else (T' a b u n).2) := by
  have one (u h) : eval (low g T T' m) ((streamIn (fun _ => c) a b u h).elim (pure none) fun f =>
      (fun y => some fun n : Fin (2 ^ 21) => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f : OnBytes.Octets Tri (Option Drawn)) =
      (streamIn (fun _ => c) a b u h).map fun _ n => side h ((if c = 1 then T' else T) a b u n) := by
    cases e : streamIn (fun _ => c) a b u h with
    | none => rfl
    | some f => exact (eval_map ..).trans (congrArg some (funext (stream_at e)))
  have mem : u ∈ uses := by simp [uses]
  unfold pt
  rw [Setting.value, if_pos (named' _), eval_bind]
  dsimp only
  rw [eval_bind, eval_mapM, eval_pure]
  simp only [seq_eq_bind_map, eval_bind, eval_map, one]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map, List.getElem_idxOf]
  refine Prod.ext ?_ ?_
  · cases streamIn (fun _ => c) a b u false
    exacts [rfl, side_p _]
  · cases streamIn (fun _ => c) a b u true
    exacts [rfl, side_q _]
theorem streams_one (a b) : pt g T T' m (.streams one a b) = T' a b := funext₂ fun u n => by
  rw [show (one : Dig) = fun _ => 1 from rfl, pt_streams, if_pos rfl, ite_self, ite_self]
theorem streams_zero (hT : Plain T) (hT' : Plain T') (a b) (u : Use) (h : u ≠ .online) : pt g T T' m (.streams 0 a b) u = T a b u := funext fun n => by
  rw [show (0 : Dig) = fun _ => 0 from rfl, pt_streams, if_neg (show ¬ (0 : Fin 256) = 1 by decide)]
  cases u with
  | online => exact (h rfl).elim
  | opening k => exact Prod.ext rfl ((hT'.2 a b k n).trans (hT.2 a b k n).symm)
  | _ => rfl
theorem ω_pad (k rid a b) : ω g T T' m (.inr (.pad k rid a b)) = T a b .online := by
  have d (h) (n : Fin (2 ^ 21)) : Stream.draw (funs T T' (padIn k rid a b h)) (modulus h) n = side h (T a b .online n) := by
    have e : padEnd (a, b, h) <:+ encode [List.ofFn rid, part a, part b, le 8 (modulus h)] := encode_end _ _
    show Stream.draw (prf T _ _) _ _ = _
    rw [prf, if_neg (by decide +kernel), tablePrf, if_pos rfl, pick_eq _ (padEnd_one _) e]
    exact streamOf_draw h _ n
  show eval _ (site.value pk (.pad k rid a b)) = _
  rw [Site.value, if_pos (named' _), eval_lifted]
  funext n
  exact Prod.ext ((congrArg Nat.cast (d false n)).trans (side_p _)) ((congrArg Nat.cast (d true n)).trans (side_q _))
theorem ω_wide (k) : ω g T T' m (.inr (.wide k)) = fun _ => tbWide := by
  refine (eval_lifted _).trans ((eval_each ..).trans (funext fun j => ?_))
  show xof T T' (label "draw") (encode [List.ofFn k, text "wide", le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), if_neg (by decide +kernel), tableG, if_neg (by decide +kernel), if_pos rfl]
theorem more_zero {x : More Tri} {c : Prop} [Decidable c] {f : Fun} (h : bytesOf f (funs T T' f) = 0) :
    eval (tbl g T T' m) ((if c then some f else none).elim (.ask (.inr x) .ret) fun f => lifted ((fun y => x.cut (bytesOf f y)) <$> fn f) : Octets Tri x.Ans) = x.cut 0 := by
  split_ifs
  · exact (eval_lifted _).trans ((eval_map ..).trans (congrArg x.cut h))
  · rfl
theorem ω_half (k a b h) : ω g T T' m (.inr (.half k a b h)) = (0 : Dig) := more_zero (x := .half k a b h) (prf_zero _ (by decide +kernel) _)
theorem ω_coins (k t a b) : ω g T T' m (.inr (.coins k t a b)) = (0 : Short) := more_zero (x := .coins k t a b) (prf_zero _ (by decide +kernel) _)
theorem ω_cohort (y) : ω g T T' m (.inr (.cohort y)) = (0 : Dig) :=
  more_zero (x := .cohort y) ((congrArg (bytesOf _) (hash_zero (T := T) (T' := T') (w := "cohort") (by decide +kernel) _)).trans nth_zero)
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Next
