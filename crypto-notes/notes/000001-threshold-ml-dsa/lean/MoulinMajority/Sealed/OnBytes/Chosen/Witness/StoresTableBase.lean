import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresPlan
import MoulinMajority.Witness.Bytes.RunTableWide
import Common.Hops.Proof.Eval
/-! # The table of the run that stores -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Function (update update_self update_of_ne)
open MoulinMajority.ByteMove.Run (tableG tablePrf padEnd Hit side streamOf pick_eq padEnd_one hit_one streamOf_draw input_labels encode_end)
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
def xof (w y : Bytes) : Stream := if w = label "private" then 0 else tableG T (fun _ _ => tbWide) w y
def funs : (x : Fun) → x.Ans | .hash _ => 0 | .g s y => xof T s y | .prf _ s y => tablePrf T s y
abbrev pk : Sit → Bytes := RealKem.publicKeys kem seed
abbrev tbl := tableAt (G := Tri) g (funs T) m
abbrev low : (z : OnBytes.Octet Tri) → OnBytes.Octet.Ans Tri z := fun z => tbl g T m (.inl z)
/-- The oracles of the process at the table. -/
def ω (z : Oracle Tri) : Oracle.Ans Tri z := eval (tbl g T m) (site.oracle pk z)
def pt (x : Point Tri) : x.Ans := eval (low g T m) ((site.setting pk).value x)
variable {g T m}
theorem eval_lifted (p : OnBytes.Octets Tri α) : eval (tbl g T m) (lifted p) = eval (low g T m) p := eval_via ..
theorem ω_point (x : Point Tri) : ω g T m (.inl (.inr x)) = pt g T m x := eval_lifted _
theorem nth_zero {n : ℕ} : nth (0 : Fin n → Fin 256) = 0 := funext fun i => by unfold nth; split <;> rfl
theorem nth_self (s : Stream) : (fun k : Fin (2 ^ 25) => nth s k) = s := funext fun k => dif_pos k.2
theorem named (l : List Sit) {y : List Bytes} (a : y.length < 2 ^ 64) (b : ∀ p ∈ y, p.length < 2 ^ 64) : (site.setting pk).Names l y :=
  ⟨fun j _ => by rw [show (site.setting pk).home = 0 from rfl, MoulinMajority.Witness.trio_on_zero]; exact mem_univ j, a, b⟩
theorem named' (l : List Sit) : (site.setting pk).Names l := named l (by simp) nofun
theorem prf_zero (k : Bytes) {w : String} (h : label w ≠ label "pad") (y) : bytesOf (.prf k (label w) y) (funs T (.prf k (label w) y)) = 0 := by
  show nth (tablePrf T _ y) = 0
  rw [tablePrf, if_neg h]; exact nth_zero
theorem elim_zero {x : Point Tri} {c : Prop} [Decidable c] {f : Fun} (h : bytesOf f (funs T f) = 0) (s : low g T m (.inr (.inr x)) = x.cut 0) :
    eval (low g T m) ((if c then some f else none).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) = x.cut 0 := by
  split_ifs
  · exact (eval_map ..).trans (congrArg x.cut h)
  · exact s
theorem pt_hash (x : Raw) : pt g T m (.hash x) = (0 : Dig) := by
  have z (y) : bytesOf (.hash y) (funs T (.hash y)) = 0 := nth_zero
  cases x with
  | part y => exact elim_zero (x := .hash (.part y)) (show nth (xof T _ _) = 0 by rw [xof, if_pos rfl]; exact nth_zero) rfl
  | rid a b => exact elim_zero (x := .hash (.rid a b)) (z _) rfl
  | view a b c => exact elim_zero (x := .hash (.view a b c)) (z _) rfl
  | opening a b c => exact elim_zero (x := .hash (.opening a b c)) (z _) rfl
  | next a b => exact elim_zero (x := .hash (.next a b)) (z _) rfl
theorem pt_mark (k l a b v) : pt g T m (.keyed k (.mark l a b v)) = (0 : Mark) :=
  elim_zero (x := .keyed k (.mark l a b v)) (prf_zero _ (by cases l <;> decide +kernel) _) rfl
theorem pt_nonce (k i p) : pt g T m (.nonce k i p) = (0 : Dig) := elim_zero (x := .nonce k i p) (prf_zero _ (by decide +kernel) _) rfl
theorem pt_echo (k a b v) (x : Bytes × Bytes) (u : x.1.length < 2 ^ 64) (w : x.2.length < 2 ^ 64) : pt g T m (.keyed k (.echo a b v (.inl x))) = (0 : Mac) := by
  have n : (site.setting pk).Names [a, b] [x.1, x.2] := named _ (by simp) (List.forall_mem_cons.2 ⟨u, List.forall_mem_singleton.2 w⟩)
  show eval _ (((site.setting pk).input (.keyed k (.echo a b v (.inl x)))).elim _ _) = _
  rw [show (site.setting pk).input (.keyed k (.echo a b v (.inl x))) = some _ from if_pos n]
  exact (eval_map ..).trans (congrArg (Point.cut (.keyed k (.echo a b v (.inl x)))) (prf_zero (T := T) _ (by decide +kernel) _))
theorem not_private : ∀ a : Use × Bool, (Byte.Spot.tag a).all (fun p => decide (label p.1 ≠ label "private")) = true := by decide +kernel
theorem stream_at {rk : Dig} {a b : Sit} {u h f} (e : streamIn rk a b u h = some f) (n : Fin (2 ^ 21)) :
    Stream.draw (fun k => bytesOf f (funs T f) k) (modulus h) n = side h (T a b u n) := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  have np : label y.1 ≠ label "private" := by
    have hy := hy
    rw [Byte.input_eq] at hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := not_private (u, h)
    rw [ht] at this
    simpa using this
  have e : Hit (label y.1) (encode (List.ofFn rk :: y.2)) (a, b, u, h) := ⟨y, hy, rfl, encode_end _ _⟩
  show Stream.draw (fun k : Fin (2 ^ 25) => nth (xof T (label y.1) (encode (List.ofFn rk :: y.2))) k) _ _ = _
  rw [nth_self, xof, if_neg np, tableG, if_neg (input_labels hy).2.1, if_neg (input_labels hy).2.2, pick_eq _ (hit_one _ _) e]
  exact streamOf_draw h _ n
theorem side_p (x : Twin) : ((side false x : ℕ) : Moulin.Fp) = x.1 := ZMod.natCast_zmod_val x.1
theorem side_q (x : Twin) : ((side true x : ℕ) : Fq) = x.2 := ZMod.natCast_zmod_val x.2
theorem pt_streams (hT : Plain T) (rk a b) (u : Use) (h : u ≠ .online) : pt g T m (.streams rk a b) u = T a b u := by
  have one (u h) : eval (low g T m) ((streamIn rk a b u h).elim (pure none) fun f =>
      (fun y => some fun n : Fin (2 ^ 21) => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f : OnBytes.Octets Tri (Option Drawn)) =
      (streamIn rk a b u h).map fun _ n => side h (T a b u n) := by
    cases e : streamIn rk a b u h with
    | none => rfl
    | some f => exact (eval_map ..).trans (congrArg some (funext (stream_at e)))
  have mem : u ∈ uses := by simp [uses]
  unfold pt
  rw [Setting.value, if_pos (named' _), eval_bind]
  dsimp only
  rw [eval_bind, eval_mapM, eval_pure]
  funext n
  simp only [seq_eq_bind_map, eval_bind, eval_map, one]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map, List.getElem_idxOf]
  refine Prod.ext ?_ ?_
  · cases u <;> first | exact (h rfl).elim | exact side_p _
  · cases u with
    | opening k => exact (hT.2 a b k n).symm
    | online => exact (h rfl).elim
    | _ => exact side_q _
theorem ω_pad (k rid a b) : ω g T m (.inr (.pad k rid a b)) = T a b .online := by
  have d (h) (n : Fin (2 ^ 21)) : Stream.draw (funs T (padIn k rid a b h)) (modulus h) n = side h (T a b .online n) := by
    have e : padEnd (a, b, h) <:+ encode [List.ofFn rid, part a, part b, le 8 (modulus h)] := encode_end _ _
    show Stream.draw (tablePrf T _ _) _ _ = _
    rw [tablePrf, if_pos rfl, pick_eq _ (padEnd_one _) e]
    exact streamOf_draw h _ n
  show eval _ (site.value pk (.pad k rid a b)) = _
  rw [Site.value, if_pos (named' _), eval_lifted]
  funext n
  exact Prod.ext ((congrArg Nat.cast (d false n)).trans (side_p _)) ((congrArg Nat.cast (d true n)).trans (side_q _))
theorem ω_wide (k) : ω g T m (.inr (.wide k)) = fun _ => tbWide := by
  refine (eval_lifted _).trans ((eval_each ..).trans (funext fun j => ?_))
  show xof T (label "draw") (encode [List.ofFn k, text "wide", le 2 j]) = _
  rw [xof, if_neg (by decide +kernel), tableG, if_neg (by decide +kernel), if_pos rfl]
theorem more_zero {x : More Tri} {c : Prop} [Decidable c] {f : Fun} (h : bytesOf f (funs T f) = 0) :
    eval (tbl g T m) ((if c then some f else none).elim (.ask (.inr x) .ret) fun f => lifted ((fun y => x.cut (bytesOf f y)) <$> fn f) : Octets Tri x.Ans) = x.cut 0 := by
  split_ifs
  · exact (eval_lifted _).trans ((eval_map ..).trans (congrArg x.cut h))
  · rfl
theorem ω_half (k a b h) : ω g T m (.inr (.half k a b h)) = (0 : Dig) := more_zero (x := .half k a b h) (prf_zero _ (by decide +kernel) _)
theorem ω_coins (k t a b) : ω g T m (.inr (.coins k t a b)) = (0 : Short) := more_zero (x := .coins k t a b) (prf_zero _ (by decide +kernel) _)
theorem ω_cohort (y) : ω g T m (.inr (.cohort y)) = (0 : Dig) := more_zero (x := .cohort y) nth_zero
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
