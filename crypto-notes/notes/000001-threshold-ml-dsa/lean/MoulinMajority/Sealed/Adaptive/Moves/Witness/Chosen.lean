import MoulinMajority.Sealed.Adaptive.Moves.Witness.Plan
import MoulinMajority.Adaptive.OnBytes.Proof.ByteApart
import MoulinMajority.Proof.Approvals.GateBase
import MoulinMajority.Witness.ResharingOnBytes.MTableDraw
import MoulinMajority.Witness.ResharingOnBytes.MTableSpot
import MoulinMajority.Sealed.Keys.Witness.Zero
/-! # A table that meets the premises of the run -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (pick pick_eq streamOf streamOf_draw side)
open MoulinMajority.Approvals (encode_head label_short)
open MoulinMajority.Byte (le_inj le_length)
open MoulinMajority.OnBytes.Witness (tbWide)
variable {G : Setup} (A : Table G) (m : Short) (u : Bytes) (g : (z : Ora) → z.Ans)

/-- The input f names the stream of the pair and the use in x, under the run key 0. -/
def Spells (f : Fun) (x : Party G × Party G × Use × Bool) : Prop :=
  (x.1 ∈ G.members 0 ∧ x.2.1 ∈ G.members 0) ∧ streamIn (G := G) 0 (.inl (G.point x.1), .inl (G.point x.2.1)) x.2.2.1 x.2.2.2 = some f
/-- The bytes y name the pad of the pair in x, under the identifier 0. -/
def Pads (y : Bytes) (x : Party G × Party G × Bool) : Prop :=
  (x.1 ∈ G.members 0 ∧ x.2.1 ∈ G.members 0) ∧ y = encode [List.ofFn (0 : Dig), le 1 (G.point x.1), le 1 (G.point x.2.1), le 8 (modulus x.2.2)]
/-- Hash, XOF and PRF, where u holds the bytes of committee 1 and m the coins. -/
def funs : (f : Fun) → f.Ans
  | .hash y => if ∃ l, y = encode (label "rid" :: text "moulin-m-1" :: [1] :: l) then (0 : Dig) else if y = encode [label "cohort", u] then fun _ => 2 else fun _ => 1
  | .g w y => if w = label "draw" then tbWide else pick (Spells (.g w y)) fun x => streamOf x.2.2.2 (A x.1 x.2.1 x.2.2.1)
  | .prf _ w y => if w = label "pad" then pick (Pads y) fun x => streamOf x.2.2 (A x.1 x.2.1 .online) else if w = label "sealed coins" then fun k => nth m k else (0 : Stream)
def table : Tables G | .inl z => g z | .inr (.inl f) => funs A m u f | .inr (.inr (.inl x)) => cutSpot x 0 | .inr (.inr (.inr x)) => cutMore x 0
variable {A m u g}
theorem spells_one (hG : G.Fit) (f) (x x' : Party G × Party G × Use × Bool) (h : Spells f x) (h' : Spells f x') : x = x' := by
  obtain ⟨i, j, a, b⟩ := x; obtain ⟨i', j', a', b'⟩ := x'
  obtain ⟨⟨mi, mj⟩, e⟩ := h; obtain ⟨⟨mi', mj'⟩, e'⟩ := h'
  have s (k : Party G) : G.point k ≤ 128 := (hG.1 k).2
  have back {k k' : Party G} (v : k ∈ G.members 0) (v' : k' ∈ G.members 0) (e : Fin.ofNat (2 ^ 16) (G.point k) = Fin.ofNat (2 ^ 16) (G.point k')) : k = k' := by
    have := congrArg Fin.val e; have := s k; have := s k'
    simp only [Fin.val_ofNat] at *
    exact (hG.2 0).1.injOn v v' (by omega)
  simp only [streamIn] at e e'
  rw [if_pos ⟨(s _).trans (by norm_num), (s _).trans (by norm_num)⟩] at e e'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨y', hy', e'⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨e₁, e₂⟩ := Fun.g.inj e'
  have := Adaptive.OnBytes.Byte.inputs_apart _ _ _ _ hy hy' e₁.symm (encode_head (by simp) (by simp) e₂).2.symm
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, p, q⟩ := this
  exact Prod.ext (back mi mi' p) (Prod.ext (back mj mj' q) rfl)
theorem pads_one (hG : G.Fit) (y) (x x' : Party G × Party G × Bool) (h : Pads y x) (h' : Pads y x') : x = x' := by
  obtain ⟨i, j, b⟩ := x; obtain ⟨i', j', b'⟩ := x'
  obtain ⟨⟨mi, mj⟩, rfl⟩ := h; obtain ⟨⟨mi', mj'⟩, e⟩ := h'
  have short (n k) (v : n ≤ 8) : (le n k).length < 2 ^ 100 := by rw [le_length]; omega
  have back {k k' : Party G} (v : k ∈ G.members 0) (v' : k' ∈ G.members 0) (e : le 1 (G.point k) = le 1 (G.point k')) : k = k' :=
    (hG.2 0).1.injOn v v' (le_inj (by have := (hG.1 k).2; omega) (by have := (hG.1 k').2; omega) e)
  obtain ⟨p, e⟩ := encode_head (short _ _ (by omega)) (short _ _ (by omega)) (encode_head (by simp) (by simp) e).2
  obtain ⟨q, e⟩ := encode_head (short _ _ (by omega)) (short _ _ (by omega)) e
  have r : le 8 (modulus b) = le 8 (modulus b') := (encode_head (short _ _ le_rfl) (short _ _ le_rfl) e).1
  obtain rfl : b = b' := by revert r; cases b <;> cases b' <;> decide +kernel
  exact Prod.ext (back mi mi' p) (Prod.ext (back mj mj' q) rfl)
theorem table_xof (w y) : table A m u g (.inr (.inl (.g w y))) =
    if w = label "draw" then tbWide else pick (Spells (.g w y)) fun x => streamOf x.2.2.2 (A x.1 x.2.1 x.2.2.1) := rfl
theorem table_prf (k w y) : table A m u g (.inr (.inl (.prf k w y))) = if w = label "pad" then pick (Pads y) fun x => streamOf x.2.2 (A x.1 x.2.1 .online) else
    if w = label "sealed coins" then fun k => nth m k else (0 : Stream) := rfl
theorem not_draw : ∀ a : Use × Bool, (Adaptive.OnBytes.Byte.Spot.tag a).all (fun p => decide (label p.1 ≠ label "draw")) = true := by decide +kernel
theorem lead_all {o : Tables G} {f : Fun} {s : Stream} (e : bytesOf f (o (.inr (.inl f))) = nth s) : lead o _ f = s := funext fun k => (congrFun e k).trans (dif_pos k.2)
theorem draws_of {o : Tables G} {f : Option Fun} {b} {v : Pad} (h : ∀ a ∈ f, bytesOf a (o (.inr (.inl a))) = nth (streamOf b v)) : Draws o f b v := fun a w n => by
  dsimp only
  rw [lead_all (h a w), streamOf_draw]
  cases b
  exacts [ZMod.natCast_zmod_val (v n).1, ZMod.natCast_zmod_val (v n).2]
theorem draws_stream (hG : G.Fit) {i j} (mi : i ∈ G.members 0) (mj : j ∈ G.members 0) (a b) :
    Draws (table A m u g) (streamIn (G := G) 0 (.inl (G.point i), .inl (G.point j)) a b) b (A i j a) := draws_of fun f w => by
  have s : Spells f (i, j, a, b) := ⟨⟨mi, mj⟩, w⟩
  have w : streamIn (G := G) 0 (.inl (G.point i), .inl (G.point j)) a b = some f := w
  simp only [streamIn] at w
  split_ifs at w
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 w
  have nd : label y.1 ≠ label "draw" := by
    rw [Adaptive.OnBytes.Byte.input_eq] at hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := not_draw (a, b)
    rw [ht] at this
    simpa using this
  refine congrArg nth ((table_xof (label y.1) (encode (List.ofFn (0 : Dig) :: y.2))).trans ((if_neg nd).trans ?_))
  exact pick_eq (fun x : Party G × Party G × Use × Bool => streamOf x.2.2.2 (A x.1 x.2.1 x.2.2.1)) (spells_one hG (.g (label y.1) (encode (List.ofFn (0 : Dig) :: y.2)))) (x := (i, j, a, b)) s
theorem draws_pad (hG : G.Fit) {i j} (mi : i ∈ G.members 0) (mj : j ∈ G.members 0) (k b) :
    Draws (table A m u g) (padIn (G := G) k 0 (.inl (G.point i), .inl (G.point j)) b) b (A i j .online) := draws_of fun f w => by
  have w : padIn (G := G) k 0 (.inl (G.point i), .inl (G.point j)) b = some f := w
  have := (hG.1 i).2; have := (hG.1 j).2
  rw [padIn, inParts, if_pos (by omega)] at w
  cases w
  exact congrArg nth ((table_prf ..).trans ((if_pos rfl).trans (pick_eq (x := (i, j, b)) _ (pads_one hG _) ⟨⟨mi, mj⟩, rfl⟩)))
theorem lead_funs (l y) : lead (table A m u g) 64 (hashIn l y) = if ∃ z, encode (label l :: y) = encode (label "rid" :: text "moulin-m-1" :: [1] :: z) then (0 : Dig) else
    if encode (label l :: y) = encode [label "cohort", u] then fun _ => 2 else fun _ => 1 := funext fun k => dif_pos k.2
theorem hash_cohort (y : Bytes) : lead (table A m u g) 64 (hashIn "cohort" [y]) = if encode [label "cohort", y] = encode [label "cohort", u] then fun _ => 2 else fun _ => 1 :=
  (lead_funs ..).trans (if_neg fun ⟨_, e⟩ => absurd (encode_head label_short label_short e).1 (by decide +kernel))
theorem bytes_apart (hG : G.Fit) {T : Site} {pk : Party G → Bytes} (len : ∀ j, (pk j).length = 1568) (ctx : ∀ ρ, (T.context ρ).length = 96) (inj : Injective pk) {ρ ρ'}
    (h : (G.members ρ).Nonempty) (h' : (G.members ρ').Nonempty) (e : encode [label "cohort", T.bytes pk ρ] = encode [label "cohort", T.bytes pk ρ']) : ρ = ρ' := by
  have short (ρ) : (T.bytes pk ρ).length < 2 ^ 100 := by
    have : #(G.members ρ) ≤ #(Icc 1 128) := card_le_card_of_injOn G.point (fun j _ => by simpa using hG.1 j) (hG.2 ρ).1.injOn
    simp only [Site.bytes, List.length_append, List.length_flatMap, len, ctx, List.map_const', List.sum_replicate, length_sort, List.length_map, List.length_cons, List.length_nil,
      Nat.card_Icc, smul_eq_mul] at this ⊢
    omega
  have first {ρ} (h : (G.members ρ).Nonempty) : ∃ j l, (G.members ρ).sort (· ≤ ·) = j :: l ∧ G.committee j = ρ := by
    cases v : (G.members ρ).sort (· ≤ ·) with
    | nil => obtain ⟨j, w⟩ := h; have := (mem_sort (· ≤ ·)).2 w; rw [v] at this; cases this
    | cons j l => exact ⟨j, l, rfl, (mem_filter.1 ((mem_sort (s := G.members ρ) (· ≤ ·)).1 (by rw [v]; exact List.mem_cons_self))).2⟩
  replace e := (encode_head (short _) (short _) (encode_head label_short label_short e).2).1
  obtain ⟨j, l, v, a⟩ := first h; obtain ⟨j', l', v', a'⟩ := first h'
  simp only [Site.bytes, v, v', List.flatMap_cons, List.append_assoc] at e
  rw [← a, ← a', inj (List.append_inj (List.append_inj e (by simp)).2 (by rw [len, len])).1]
theorem chosenExists : ChosenExists := fun G hG T K h x g A m ev inj ok => by
  let o := table A m (T.bytes (keysOf K x) 1) g
  have coins (k y) : lead o 32 (prfIn k "sealed coins" y) = m := funext fun n => by
    show nth (table A m _ g (.inr (.inl (.prf _ (label "sealed coins") _))) : Stream) n = _
    rw [table_prf, if_neg (by decide +kernel), if_pos rfl]
    exact (dif_pos (n.2.trans (by norm_num))).trans (dif_pos n.2)
  have run (k y) : lead o 64 (prfIn k "run" y) = 0 := funext fun n => by
    show nth (table A m _ g (.inr (.inl (.prf _ (label "run") _))) : Stream) n = _
    rw [table_prf, if_neg (by decide +kernel), if_neg (by decide +kernel)]
    exact dif_pos (n.2.trans (by norm_num))
  refine ⟨o, ⟨fun _ => rfl, fun l => (lead_funs ..).trans (if_pos ⟨_, rfl⟩), fun k => ?_, fun i mi j mj => ?_⟩, ⟨inj.injOn, fun j e => ?_⟩, fun t y i _ j _ => ?_, fun key a name v w e => ?_⟩
  · exact (congrArg wideOf (funext fun _ => (table_xof ..).trans (if_pos rfl))).trans MoulinMajority.Sealed.Keys.wideOf_zero
  · intro k n rk b
    rw [show rk = 0 from run ..]
    exact ⟨fun a => draws_stream hG.1 mi (mem_of_mem_erase mj) a b, draws_pad hG.1 mi (mem_of_mem_erase mj) k b⟩
  · have e := List.ofFn_injective e
    rw [hash_cohort, hash_cohort, if_pos rfl] at e
    split_ifs at e with c
    · exact bytes_apart hG.1 (fun _ => ev.2 _) ev.1 inj ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩ hG.2.2.1 c
    · exact absurd (congrFun e 0) (by decide)
  · unfold capsule; dsimp only; rw [coins]; exact ok j
  · rw [ridOf, lead_funs, if_neg fun ⟨_, c⟩ => absurd (encode_head (by decide) (by decide) (encode_head (by decide) (by decide) (encode_head label_short label_short c).2).2).1 (by decide)] at e
    split_ifs at e <;> exact absurd (congrFun e 0) (by decide)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
