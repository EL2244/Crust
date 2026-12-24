import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Plan
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Labels
/-! # The table of the runs that store and sign

Hash, XOF and PRF are those of the runs without numbers. In one committee a point with numbers has the bytes of the point with parties. -/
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
open MoulinHelped.ByteMove.Run (streamOf streamOf_draw side)
open MoulinHelped.OnBytes.Witness (tbWide)
open MoulinHelped.Sealed.OnBytes.Run (still still_zero lane nth_nil bytes_zero nth_back side_back eval_mapM)
variable {α β : Type} (g : Oracles) (T T' : Table Tri) (m : Mac)

def sitOf (n : ℕ) : Sit := ⟨(n - 1) % 3, Nat.mod_lt _ (by decide)⟩
theorem sit_point (a : Sit) : sitOf (Tri.point a) = a := by revert a; decide
def spares : (x : Spot Tri) → x.Ans
  | .streams k (.inl a, .inl b) => (if k = one then T' else T) (sitOf a) (sitOf b) | .hash x => hashed x | x => cutSpot x 0
abbrev tbl := tableAt (G := Tri) g (funs T T') (spares T T') m
def pt (x : Spot Tri) : x.Ans := eval (tbl g T T' m) (value pk x)
def mo (top : Made → Bytes) (x : More Tri) : x.Ans := eval (tbl g T T' m) (valueMore pk top x)
/-- The oracles of the process at the table. -/
def ω : (z : Oracle Tri) → Oracle.Ans Tri z | .inl (.inl z) => g z | .inl (.inr x) => pt g T T' m x | .inr x => mo g T T' m (fun _ => []) x
/-- The calls of OnBytes/Process by party i under the names κ. -/
def inner (i : Sit) (κ : Ring Tri) : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z | .inl z => g z | .inr y => unspot i κ y (pt g T T' m (spot i κ y))
def γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z := inner g T T' m s0 ⟨fun _ => none, ∅⟩
variable {g T T' m}
theorem inner_eq {i} {κ : Ring Tri} (e : κ.new = ∅) : inner g T T' m i κ = γ g T T' m := by
  obtain ⟨κ, R⟩ := κ
  dsimp only at e; subst e
  funext z
  rcases z with z | y
  · rfl
  cases y with
  | keyed k u =>
    cases u with
    | run rid p => exact congrArg (fun n => pt g T T' m (.keyed k (.run rid n))) rising_empty
    | echo a b v e => exact congrArg (fun n => pt g T T' m (.keyed k (.echo n v e))) marks_empty
    | mark l a b v => exact congrArg (fun n => pt g T T' m (.keyed k (.mark l n v))) nums_empty
    | pad v p => exact congrArg (fun n => pt g T T' m (.keyed k (.pad v n))) marks_empty
  | _ => rfl
theorem proper (h : Option (Handle Tri)) (a b : Sit) : Proper h ∅ a b := .inl ⟨by revert a b; decide, by simp, by revert a b; decide⟩
theorem nums_at (h : Option (Handle Tri)) (a b : Sit) : nums h ∅ a b = (.inl (Tri.point a), .inl (Tri.point b)) := by
  rw [nums, if_pos (proper ..), number_empty, number_empty]
theorem marks_at (h : Option (Handle Tri)) (a b : Sit) : marks h ∅ a b = (.inl (Tri.point a), .inl (Tri.point b)) := by
  unfold marks; dsimp only; rw [if_pos (proper ..), if_pos rfl, number_empty, number_empty]; rfl
theorem point_le (a : Sit) : Tri.point a ≤ 3 := by revert a; decide
theorem two_at (a b : Sit) : inTwo (G := Tri) (.inl (Tri.point a), .inl (Tri.point b)) = some (num a, num b) :=
  if_pos (by have := point_le a; have := point_le b; omega)
theorem parts_at (a b : Sit) : inParts (G := Tri) (.inl (Tri.point a), .inl (Tri.point b)) = some (part a, part b) :=
  if_pos (by have := point_le a; have := point_le b; omega)
theorem named {x : Spot Tri} (y : Point Tri) {f} (e : input pk x = some f) (e' : N₀.input y = some f) :
    eval (tbl g T T' m) ((input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) =
      cutSpot x (bytesOf f (ofBytes f (wholeOf y))) := by
  rw [e]
  show cutSpot x (bytesOf f (funs T T' f)) = _
  rw [fn_at (a := .whole y) e']; rfl
theorem named_zero {x : Spot Tri} (y : Point Tri) {f} (e : input pk x = some f) (e' : N₀.input y = some f) (z : wholeOf y = 0) :
    eval (tbl g T T' m) ((input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) = cutSpot x 0 := by
  rw [named y e e', z, bytes_zero]
theorem brief_iff (y : List Bytes) : Brief y ↔ N₀.Names [] y := ⟨fun h => ⟨nofun, h⟩, fun h => h.2⟩
theorem input_hash (x : Raw) : input pk (.hash x) = N₀.input (.hash x) := by
  cases x <;> simp only [input, Setting.input, brief_iff]
theorem pt_hash (x) : pt g T T' m (.hash x) = hashed x := by
  show eval _ ((input pk (.hash x)).elim _ _) = _
  rcases e : input pk (.hash x) with _ | f
  · rfl
  · rw [← e]; exact (named (.hash x) e (input_hash x ▸ e)).trans (funext (Keys.Making.Seen.back f _))
theorem pt_run (k rid) (a b : Sit) : pt g T T' m (.keyed k (.run rid (.inl (Tri.point a), .inl (Tri.point b)))) = rid :=
  (named (x := .keyed k (.run rid _)) (.keyed k (.run rid (a, b))) (congrArg (Option.map _) (parts_at a b)) (if_pos (names _))).trans (funext (Keys.Making.Seen.back (prfIn k "run" _) rid))
theorem pt_rising (k rid h) (p : Sit × Sit) : pt g T T' m (.keyed k (.run rid (rising h ∅ p))) = rid := by
  unfold rising
  by_cases c : Proper h ∅ p.1 p.2 ∧ number ∅ p.2 < number ∅ p.1
  · rw [if_pos c, marks_at, pt_run]
  · rw [if_neg c, marks_at, pt_run]
theorem pk_length (j : Sit) : (pk j).length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
theorem eval_drawn (f h) : eval (tbl g T T' m) (drawnAt f h) = f.map fun f (n : Fin (2 ^ 21)) => Stream.draw (fun k => bytesOf f (funs T T' f) k) (modulus h) n := by cases f <;> rfl
theorem pt_streams (k) (a b : Sit) : pt g T T' m (.streams k (.inl (Tri.point a), .inl (Tri.point b))) = (if k = one then T' else T) a b := by
  generalize hU : (if k = one then T' else T) = U
  have one' (u : Use) (q : Bool) : eval (tbl g T T' m) (drawnAt (streamIn (G := Tri) k (.inl (Tri.point a), .inl (Tri.point b)) u q) q) =
      (OnBytes.streamIn k a b u q).map fun _ n => side q (U a b u n) := by
    rw [eval_drawn, show streamIn (G := Tri) k (.inl (Tri.point a), .inl (Tri.point b)) u q = OnBytes.streamIn k a b u q from if_pos (by have := point_le a; have := point_le b; omega)]
    rcases e : OnBytes.streamIn k a b u q with _ | f
    · rw [Option.map_none, Option.map_none]
    · rw [Option.map_some, Option.map_some]
      refine congrArg some (funext fun n => ?_)
      have s : (fun k : Fin (2 ^ 25) => bytesOf f (funs T T' f) k) = streamOf q (U a b u) := by
        rw [fn_at (a := .stream k a b u q) ((if_pos (names _)).trans e), ← hU]
        obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
        exact nth_back _
      exact (congrArg (Stream.draw · (modulus q) n) s).trans (streamOf_draw q _ n)
  unfold pt
  rw [value, eval_ask, eval_bind, eval_mapM, eval_pure]
  funext u n
  have hu : u ∈ uses := by simp [uses]
  simp only [seq_eq_bind_map, eval_bind, eval_map, one']
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
  have sp : tbl g T T' m (.inr (.inr (.inl (.streams k (.inl (Tri.point a), .inl (Tri.point b)))))) = U a b := by
    show (if k = one then T' else T) (sitOf _) (sitOf _) = _
    rw [hU, sit_point, sit_point]
  rw [sp]
  refine Prod.ext ?_ ?_
  · cases OnBytes.streamIn k a b u false
    exacts [rfl, (side_back _).1]
  · cases OnBytes.streamIn k a b u true
    exacts [rfl, (side_back _).2]
theorem pt_pad (k v) (a b : Sit) : pt g T T' m (.keyed k (.pad v (.inl (Tri.point a), .inl (Tri.point b)))) = if v = one then lane (a, b) else T a b .online := by
  generalize hU : (if v = one then lane (a, b) else T a b .online) = U
  have one' (q : Bool) : eval (tbl g T T' m) (drawnAt (padIn (G := Tri) k v (.inl (Tri.point a), .inl (Tri.point b)) q) q) = some fun n => side q (U n) := by
    rw [eval_drawn, padIn, parts_at]
    refine congrArg some (funext fun n => ?_)
    have s : funs T T' (OnBytes.padIn k v (a, b) q) = streamOf q U := by
      rw [fn_at (a := .pad k v (a, b) q) (if_pos (names _)), ← hU]
      exact funext fun k => dif_pos k.2
    refine .trans ?_ (streamOf_draw q U n)
    rw [← s]; exact congrArg (Stream.draw · (modulus q) n) (funext fun k => dif_pos k.2)
  unfold pt
  rw [value, eval_ask, eval_bind, eval_bind, eval_pure, one', one']
  exact funext fun n => Prod.ext (side_back _).1 (side_back _).2
theorem valued : Valued (γ g T T' m) g T T' := by
  refine ⟨fun _ => rfl, pt_hash, fun d i p u => ?_, fun k l a b v => ?_, fun k a b v x y hx hy => ?_, fun r w => ?_, fun l s v i => ?_, fun k rid p => ?_, fun k a b => ?_,
    fun x y z i c => ?_, fun v a b y => ?_, fun k v p => ?_⟩
  · refine named_zero (x := .nonce d i p) (.nonce d i p) (if_pos ⟨notMem_empty i, ⟨by simp, List.forall_mem_singleton.2 (by rw [pk_length]; norm_num)⟩, u⟩) ?_ rfl
    rw [← key_of]; exact if_pos ⟨names _, u⟩
  · show pt g T T' m (.keyed k (.mark l (nums none ∅ a b) v)) = _
    rw [nums_at]
    exact named_zero (x := .keyed k (.mark l _ v)) (.keyed k (.mark l a b v)) (congrArg (Option.map _) (two_at a b)) (if_pos (names _)) rfl
  · have s : Brief [x, y] := ⟨by simp, List.forall_mem_cons.2 ⟨hx, List.forall_mem_singleton.2 hy⟩⟩
    show pt g T T' m (.keyed k (.echo (marks none ∅ a b) v (.inl (x, y)))) = _
    rw [marks_at]
    exact named_zero (x := .keyed k (.echo _ v (.inl (x, y)))) (.keyed k (.echo a b v (.inl (x, y)))) ((if_pos s).trans (congrArg (Option.map _) (parts_at a b))) (if_pos ⟨(names _).1, s⟩) rfl
  · show eval _ ((input pk (.audit r w)).elim _ _) = _
    rcases e : input pk (.audit r w) with _ | f
    · rfl
    · rw [← e]; exact named_zero (.audit r w) e (by simpa only [input, Setting.input, brief_iff] using e) rfl
  · show pt g T T' m (.cover l s v (number ∅ i)) = _
    rw [number_empty]
    exact named_zero (x := .cover l s v _) (.cover l s v i) (if_pos (by have := point_le i; omega)) (if_pos (names _)) rfl
  · exact pt_rising k rid none p
  · show pt g T T' m (.streams k (nums none ∅ a b)) = _
    rw [nums_at, pt_streams]
  · show ditherAt i (eval _ (value pk (.dither x y z (Tri.point i) c))) = 0
    rw [value, if_pos (by have := point_le i; omega), ← still_zero i]
    refine congrArg _ ((eval_each _ (α := Stream) _).trans (funext fun j => ?_))
    show funs T T' (OnBytes.ditherIn x y z i c j) = _
    rw [fn_at (a := .dither x y z i c j) (if_pos (names _))]
    exact funext fun k => dif_pos k.2
  · show pt g T T' m (.markHash v (number ∅ a) (number ∅ b) y) = _
    rw [number_empty, number_empty]
    exact named_zero (x := .markHash v _ _ y) (.markHash v a b y) (if_pos (by have := point_le a; have := point_le b; omega)) (if_pos (names _)) rfl
  · show pt g T T' m (.keyed k (.pad v (marks none ∅ p.1 p.2))) = _
    rw [marks_at, pt_pad]

/-! ## Further points -/
theorem mo_wide (top k) : mo g T T' m top (.wide k) = fun _ => tbWide := by
  refine (eval_each ..).trans (funext fun j => ?_)
  show funs T T' (xofIn "draw" _) = _
  rw [rest_xof (by decide +kernel)]
  funext n
  show (if label "draw" = label "draw" then nth tbWide else 0 : ℕ → Fin 256) n = _
  rw [if_pos rfl]; exact dif_pos n.2
theorem more_zero {x : More Tri} {o : Option Fun} (h : ∀ f ∈ o, bytesOf f (funs T T' f) = 0) :
    eval (tbl g T T' m) (o.elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets Tri x.Ans) = cutMore x 0 := by
  cases o with
  | none => rfl
  | some f => exact congrArg (cutMore x) (h f rfl)
theorem mem_ite {c : Prop} [Decidable c] {f f' : Fun} (h : f' ∈ if c then some f else none) : f' = f := by split_ifs at h <;> cases h; rfl
theorem prf_zero {w : String} (h : label w ∉ spellings.map label) (k y) : bytesOf (.prf k (label w) y) (funs T T' (.prf k (label w) y)) = 0 := by
  rw [rest_prf h, bytes_zero]
theorem nth_zero {n : ℕ} : nth (0 : Fin n → Fin 256) = 0 := funext fun i => by unfold nth; split <;> rfl
theorem task_zero (l) : funs T T' (hashIn "task" l) = (0 : Dig) := hash_other (by decide +kernel) l
theorem cohort_zero (l) : funs T T' (hashIn "cohort" l) = (0 : Dig) := hash_other (by decide +kernel) l
theorem mo_half (top k a b h) : mo g T T' m top (.half k a b h) = (0 : Dig) := more_zero (x := .half k a b h) fun f u => by
  obtain ⟨x, c, c'⟩ := h
  unfold further at u; dsimp only at u
  split_ifs at u <;> cases u <;> exact prf_zero (by decide +kernel) _ _
theorem mo_coins (top k t a b) : mo g T T' m top (.coins k t a b) = (0 : Short) :=
  more_zero (x := .coins k t a b) fun _ h => mem_ite h ▸ prf_zero (by decide +kernel) _ _
theorem mo_context (top parts ρ ρ') : mo g T T' m top (.context parts ρ ρ') = (0 : Rear) :=
  more_zero (x := .context parts ρ ρ') fun _ h => mem_ite h ▸ (congrArg nth (task_zero _)).trans nth_zero
theorem mo_cohort (top y ρ) : mo g T T' m top (.cohort y ρ) = (0 : Rear) :=
  more_zero (x := .cohort y ρ) fun _ h => mem_ite h ▸ (congrArg nth (cohort_zero _)).trans nth_zero
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
