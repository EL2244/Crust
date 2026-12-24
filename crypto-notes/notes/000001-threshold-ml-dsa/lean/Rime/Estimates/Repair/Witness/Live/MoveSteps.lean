import Rime.Estimates.Repair.Witness.Live.KeySteps
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
variable {y : Toy}
def padv (j : Party y.G) : Key := B.take 32 (wrapDig (number j)) + 1
def parcelOf (j q : Party y.G) : Parcel y.G := ((0 : Key), .replicate (common j q).length (padv j))
theorem wrapDig_val (hy : y.Fit) (j : Party y.G) : ((wrapDig (number j)) 0).val = j.val + 1 := by
  have h1 : j.val < 99 := lt_of_lt_of_le j.2 hy.few
  simp [wrapDig, number]; omega
theorem padv_val (hy : y.Fit) (j : Party y.G) : (padv j 0).val = j.val + 2 := by
  have h1 : j.val < 99 := lt_of_lt_of_le j.2 hy.few
  simp [padv, B.take, B.slice, wrapDig, number, Fin.val_add]; omega
theorem padv_ne (hy : y.Fit) (j : Party y.G) : padv j ≠ 0 := fun e => by
  have := congrArg (fun x : Key => (x 0).val) e; simp only [padv_val hy] at this; simp at this
theorem padv_inj (hy : y.Fit) {j j' : Party y.G} (e : padv j = padv j') : j = j' := by
  have := congrArg (fun x : Key => (x 0).val) e; simp only [padv_val hy] at this; exact Fin.ext (by omega)
theorem wrapDig_ne (hy : y.Fit) (j : Party y.G) : wrapDig (number j) ≠ 0 := fun e => by
  have := congrArg (fun x : Dig => (x 0).val) e; simp only [wrapDig_val hy] at this; simp at this
variable {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem toyH_pad (hy : y.Fit) (cd : Dig → Party y.G → Key → Coin) (j : Party y.G) :
    toyH cd (.pad (wrapDig (number j))) = fun _ => padv j := by
  simp only [toyH]; exact if_neg (not_or.2 ⟨wrapDig_ne hy j, padv_ne hy j⟩)
theorem xor_self' (v : Key) : xor v v = 0 := by funext b; simp [xor]
theorem zero_xor' (v : Key) : xor 0 v = v := by funext b; apply Fin.ext; simp [xor]
theorem hide_const {k : ℕ} (h : k ≤ y.G.width) (u v : Key) :
    hide (G := y.G) (.replicate k u) (fun _ => v) = .replicate k (xor u v) :=
  List.ext_getElem (by simp [hide, h]) fun _ _ _ => by simp [hide]
theorem common_le (j q : Party y.G) : (common j q).length ≤ y.G.width :=
  (List.length_filter_le _ _).trans (secret_le' j)
theorem toyH_coin (cd : Dig → Party y.G → Key → Coin) (s gid i p ek) : toyH cd (.mend s gid (.coin i p ek)) = (0 : Key) := rfl
theorem toyH_wrap (cd : Dig → Party y.G → Key → Coin) (k gid i p ct) : toyH cd (.wrap k gid i p ct) = wrapDig i := rfl
theorem replicate_ne {k : ℕ} (hk : k ≠ 0) {u v : Key} (h : u ≠ v) : List.replicate k u ≠ .replicate k v := fun e => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp [List.replicate_succ] at e; exact h e.1
theorem val_mapM_none' {ι α : Type} (l : List ι) (f : ι → Option α) (a : ι) (ha : a ∈ l) (h : f a = none) : l.mapM f = none := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [h]; rfl
    · rw [ih ha]; cases f b <;> rfl
theorem val_give (hy : y.Fit) (s gid q) (a : Held y.G) (ha : a.seed = fun _ => 0) (hc : common a.i q ≠ []) (ek) :
    val (toyTable T sess fips) (give s gid q a ek) = some (parcelOf a.i q) := by
  have hl := common_le a.i q
  have hn := replicate_ne (k := (common a.i q).length) (by simpa using hc) (padv_ne hy a.i)
  simp only [give, stream, val_bind, val_H, val_test, toyTable, coinTable, toyH_coin, toyH_wrap, ha, List.map_const',
    Option.bind_some, if_true, val_pure, toyH_pad hy, hide_const hl, zero_xor']
  simp [hn, parcelOf]
def okv (v : Key) : Bool := decide (some (0 : Dig) = some (B.take 64 v))
theorem okv_zero : okv 0 = true := by simp [okv]
theorem okv_ne {v : Key} (h : v ≠ 0) : okv v = false := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h
  refine decide_eq_false fun e => hb ?_
  have := congrFun (Option.some.inj e) ⟨b.val, by omega⟩
  simpa [B.take, B.slice] using this.symm
theorem val_offered (hy : y.Fit) (gid q) (dk) (ps : List (Party y.G × Parcel y.G)) :
    val (toyTable T sess fips) (offered gid q dk ps) = some ((ps.filter fun b => b.2.2.length = (common b.1 q).length).flatMap
      fun b => (common b.1 q).zip (hide (G := y.G) b.2.2 (fun _ => padv b.1))) := by
  rw [offered, val_map, val_mapM _ _ _ (fun b => (common b.1 q).zip (hide (G := y.G) b.2.2 (fun _ => padv b.1))) fun b _ => by
    simp only [stream, val_bind, val_H, toyTable, coinTable, toyH_wrap, Option.bind_some, toyH_pad hy, val_pure]]
  simp [List.flatMap]
theorem val_tested (hy : y.Fit) (l : List (PieceSet y.G × Key)) :
    val (toyTable T sess fips) (tested (pub0 y) l) = some (l.map fun x => okv x.2) := by
  rw [tested, val_mapM _ _ _ (fun x => okv x.2) fun x _ => by
    simp [val_seedId, toyTable, coinTable, toyH, pub0_id hy, okv]]
theorem passed_map (l : List (PieceSet y.G × Key)) (f : PieceSet y.G × Key → Bool) : passed l (l.map f) = l.filter f := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : f x <;> simp_all [passed]
theorem found_zeros (q : Party y.G) (l : List (PieceSet y.G × Key)) (hl : ∀ x ∈ l, x.2 = 0)
    (hc : ∀ C ∈ held q, ∃ x ∈ l, x.1 = C) : found q l = some ((held q).map fun _ => 0) := by
  unfold found
  refine mapM_eq _ _ _ fun C hC => ?_
  obtain ⟨x, hx, e⟩ := hc C hC
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun z : PieceSet y.G × Key => decide (z.1 = C))).2 ⟨x, List.mem_reverse.2 hx, by simp [e]⟩)
  rw [hz, Option.map_some, hl z (List.mem_reverse.1 (List.mem_of_find?_eq_some hz))]
theorem found_none (q : Party y.G) (l : List (PieceSet y.G × Key)) (C : PieceSet y.G) (hC : C ∈ held q) (hl : ∀ x ∈ l, x.1 ≠ C) :
    found q l = none := by
  unfold found
  refine val_mapM_none' _ _ C hC ?_
  rw [List.find?_eq_none.2 fun x hx => by simpa using hl x (List.mem_reverse.1 hx)]; rfl
theorem ones_ne_zeros (hy : y.Fit) (i : Party y.G) :
    List.replicate (32 * secretLength i) (1 : Fin 256) ≠ List.replicate (32 * secretLength i) 0 := fun e => by
  have := congrArg List.head? e
  rw [List.head?_replicate, List.head?_replicate, if_neg (by have := secret_pos' hy i; omega)] at this
  simp at this
theorem val_rebox (hy : y.Fit) (s gid) (q : Party y.G) (hr : Ready T sess q) :
    val (toyTable T sess fips) (rebox s gid q (pub0 y) ((held q).map fun _ => 0)) = some (cert0 y q).1 := by
  have h : 32 * secretLength q ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le' q)
  simp only [rebox, List.map_const', show (held q).length = secretLength q from rfl, flat_zero, val_bind, val_H,
    toyTable, coinTable, toyH, sum_zeros, zero_fun, Option.bind_some, xor_zeros h]
  rw [val_unbox _ _ _ _ _ (xor_ones h), Option.bind_some, keys_zero, val_discard, val_load hy, if_pos hr]
  simp only [Option.map_some, Option.bind_some, val_test, if_pos (ones_ne_zeros hy q), val_pure]; rfl
theorem val_reopen (s) (q : Party y.G) :
    val (toyTable T sess fips) (reopen (p0 y) s q (rec0 y) (cert0 y q).1) =
      some (group0 y, .replicate (32 * secretLength q) 0) := by
  have h : 32 * secretLength q ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le' q)
  simp only [reopen, val_bind, val_check, Option.bind_some, val_test, cert0, List.length_replicate, if_true]
  rw [val_unbox _ _ _ _ _ (xor_ones h)]; rfl
theorem covered (hy : y.Fit) (q : Party y.G) (J : List (Party y.G)) (nd : J.Nodup) (hJ : J.length = y.t) (C : PieceSet y.G)
    (hC : C ∈ held q) : ∃ j ∈ J, C ∈ common j q := by
  have hq' : q ∉ C.1 := by
    have := hC; simp only [held, List.mem_filter, decide_eq_true_eq] at this; exact this.2
  by_contra hn
  push Not at hn
  have sub : J.toFinset ⊆ C.1 := fun j hj => by
    by_contra hjC
    exact hn j (List.mem_toFinset.1 hj) (by simp [common, held, mem_parts, hjC, hq'])
  have hc := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, hJ, C.2] at hc
  have := hy.one; change y.t ≤ y.t - 1 at hc; omega
end Rime.Estimates.Repair.Live
