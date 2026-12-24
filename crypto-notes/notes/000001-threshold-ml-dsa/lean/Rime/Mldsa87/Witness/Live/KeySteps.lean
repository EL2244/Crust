import Rime.Mldsa87.Witness.Live.KeyZero
noncomputable section
namespace Rime.Mldsa87.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live
variable (y : Toy)
def p0 : Description y.G := ⟨[], toySeed y.n⟩
def e1 (j : Party y.G) : FirstEntry := ⟨0, 0, .replicate (above j).length 0⟩
def sig0 (j : Party y.G) (c : String) (d : Dig) : y.G.W.identity.Sig := (toySeed y.n j, context c, d.bytes)
def e2 (j : Party y.G) : SecondEntry y.G × y.G.W.identity.Sig := (⟨(), 0⟩, sig0 y j "round" 0)
def ids0 (j : Party y.G) : List Dig := if y.pairs then .replicate (above j).length 0 else []
def vs0 : Option y.G.W.identity.VK := if y.pairs then none else some 0
def e3 (j : Party y.G) : ThirdEntry y.G :=
  ⟨.replicate (above j).length 0, 0, ids0 y j, vs0 y, if dealtBy j = [] then none else some (0, .replicate (dealtBy j).length 1)⟩
def parcel0 (i j : Party y.G) : Parcel y.G := (0, .replicate (sent j i).length 1)
def e4 (j : Party y.G) : Option Seed := if dealtBy j = [] then none else some 1
def pub0 : Public y.G := ⟨0, 0, fun j => (0, ids0 y j, vs0 y), fun _ => 0⟩
def cert0 (j : Party y.G) : Box × y.G.W.identity.Sig := ((.replicate (32 * secretLength j) 1, 0), sig0 y j "certify" 0)
def rec0 : RecoveryData y.G := ⟨0, pub0 y, cert0 y⟩
def group0 : Group y.G := ⟨0, 0, 0, fun _ => 0, fun _ => vs0 y⟩
def held0 (i : Party y.G) : Held y.G := ⟨⟨i, 0, fun _ => 0⟩, 0, fun _ => 0⟩
def in1 (i : Party y.G) : Run y.G := .one 0 0 (e1 y i)
def in2 (i : Party y.G) : Run y.G := .two 0 0 0 (e1 y) (e2 y i)
def in3 (i : Party y.G) : Run y.G := .three 0 0 0 0 (e1 y) 0 0 (fun _ => 0) (e3 y i)
def got0 (i j : Party y.G) : List Key := ((below i)[j.val]?.map fun a => .replicate (sent a i).length 0).getD []
def in4 (i : Party y.G) : Run y.G := .four 0 0 0 0 0 0 (e3 y) (fun _ => 0) (got0 y i) (e4 y i)
def m3 (i : Party y.G) : Message y.G := .three (e3 y i) ((above i).map fun j => parcel0 y j i) (.replicate (dealtBy i).length 0)
variable {y} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem val_hostSign (s c m r) : val (α := no_index _) (toyTable T sess fips) (identitySign s c m r) = some (s, context c, m.bytes) := by
  simp [identitySign, toyTable, toyH]
theorem val_payload (rs i j) : val (toyTable T sess fips) (dealSeeds rs i j) = some (.replicate (sent i j).length 0) := by
  rw [dealSeeds, val_mapM _ _ _ (fun _ => 0) fun _ _ => rfl, List.map_const']
theorem val_view (V k es) : val (toyTable T sess fips) (view V k es) =
    some (if k = 2 ∧ ∃ j, toyH (.entry (es j)) = B.take 64 (2 : Key) then 1 else 0) := by
  rw [view, val_bind, val_mapM _ _ _ (fun j => toyH (.entry (es j))) fun _ _ => rfl]
  simp [toyTable, toyH, mem_parties]
theorem two_ne : (0 : Dig) ≠ B.take 64 (2 : Key) ∧ B.take 64 (1 : Key) ≠ B.take 64 (2 : Key) :=
  ⟨fun e => by simpa [B.take, B.slice] using congrFun e 0, fun e => by simpa [B.take, B.slice] using congrFun e 0⟩
theorem headD_zero (k : ℕ) : (List.replicate k (0 : Key)).head?.getD 0 = 0 := by cases k <;> rfl
theorem headD_one (k : ℕ) : (List.replicate k (1 : Key)).head?.getD 1 = 1 := by cases k <;> rfl
theorem val_start (p s i) : val (toyTable T sess fips) (start p s i) = some (.one (e1 y i), in1 y i) := by
  have h : ∀ q : PMF Key, val (toyTable T sess fips) (OptionT.lift (sample q)) = some q.support_nonempty.some := fun _ => rfl
  simp only [start, val_bind, val_H, h, Option.bind_some]
  rw [val_mapM _ _ _ (fun _ => (0 : Dig)) fun j _ => by simp [val_payload, toyTable, toyH, headD_zero]]
  simp [toyTable, toyH, zeroAns, e1, in1]
theorem above_idx {i j : Party y.G} (h : j < i) : (List.replicate (above j).length (0 : Dig))[(above j).idxOf i]? = some 0 :=
  get_idx (mem_above.2 h) 0
theorem val_one (i) : val (toyTable T sess fips) ((in1 y i).step (p0 y) (toySeed y.n i) i (.one (e1 y))) =
    some (.two (e2 y i), some (in2 y i)) := by
  simp +contextual [in1, Run.step, val_test, val_all, val_view, val_hostSign, toyTable, toyH, zeroAns, e1, FirstEntry.deal, in2, e2,
    sig0, mem_above, above_idx]
theorem mapM_eq {ι α : Type} (l : List ι) (f : ι → Option α) (φ : ι → α) (h : ∀ a ∈ l, f a = some (φ a)) :
    l.mapM f = some (l.map φ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]
theorem map_const_getD {ι α : Type} (o : Option ι) (a : α) : (o.map fun _ => a).getD a = a := by cases o <;> rfl
theorem val_two (hy : y.Fit) (i) : val (toyTable T sess fips) ((in2 y i).step (p0 y) (toySeed y.n i) i (.two (e2 y))) =
    some (m3 y i, some (in3 y i)) := by
  simp [in2, Run.step, val_test, val_all, val_view, toyTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM',
    val_payload, val_piece _ hy, val_keyId _ hy, mapM_some, hide_zeros, sent_le, headD_one, m3, in3, e3, ids0, vs0, parcel0, comp_def,
    map_const_getD, two_ne, or_not, b_one, wide_one]
  split <;> split <;> rfl
theorem listed0 (j : Party y.G) : Listed j (ids0 y j) (vs0 y) := by
  unfold Listed ids0 vs0; cases h : y.pairs <;> simp [h]
theorem img_length (j : Party y.G) : (e3 y j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length := by
  unfold e3; split <;> simp
theorem mem_zip_map {ι α : Type} {l : List ι} {φ : ι → α} {a x} (h : (a, x) ∈ l.zip (l.map φ)) : a ∈ l ∧ x = φ a := by
  rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self] at h
  simp only [List.map_map, List.mem_map, comp, Prod.map, id, Prod.mk.injEq] at h
  obtain ⟨b, hb, rfl, rfl⟩ := h; exact ⟨hb, rfl⟩
theorem val_three (i) : val (toyTable T sess fips) ((in3 y i).step (p0 y) (toySeed y.n i) i (.three (e3 y) (parcel0 y i))) =
    some (.four (e4 y i), some (in4 y i)) := by
  have h₁ : ∀ j, (e3 y j).tags = .replicate (above j).length 0 := fun _ => rfl
  have h₂ : ∀ j, Listed j (e3 y j).pairIds (e3 y j).sessionKey := listed0
  simp only [in3, Run.step, val_bind, val_H, val_test, val_all, val_view, val_mapM', Option.bind_some, ite_bind, val_pure]
  rw [if_pos ⟨fun j => by simp [h₁], fun j _ => by simp [parcel0], trivial⟩,
    mapM_eq _ _ (fun a => (.replicate (sent a i).length 0, 0)) fun a ha => by
      simp [h₁, toyTable, toyH, zeroAns, parcel0, headD_one, above_idx (mem_below.1 ha), hide_ones, sent_le],
    Option.bind_some, if_pos fun j => ⟨h₂ j, img_length j⟩, if_pos fun a ha => by
      obtain ⟨h, e⟩ := mem_zip_map (a := a.1) (x := a.2) ha
      simp [e, toyTable, toyH, headD_zero, FirstEntry.deal, e1, above_idx (mem_below.1 h)]]
  simp [toyTable, toyH, zeroAns, in4, e4, comp_def, map_const_getD]
  split <;> rfl
theorem pieces_zero (i : Party y.G) : (fun C : PieceSet y.G =>
    ((((held i).map fun _ => ((0 : Fin 64), (0 : Pair)))[(held i).idxOf C]?).map (·.2)).getD 0) = fun _ => 0 := by
  funext C; rw [List.getElem?_map]; cases (held i)[(held i).idxOf C]? <;> rfl
def Ids (P : Public y.G) (i : Party y.G) : Prop := ((P.ids i).1 = 0 ∧ (¬ y.pairs → (P.ids i).2.2 = some 0)) ∧
  (y.pairs → ∀ j ∈ others i, (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some 0)
theorem val_load (hy : y.Fit) (i) (P : Public y.G) (x : List Key) : val (toyTable T sess fips) (load P i x) =
    if Ids P i ∧ ∀ C ∈ held i, 0 = P.img C then some ⟨⟨i, 0, fun _ => 0⟩, 0,
      fun j => if y.pairs ∧ j ≠ i then x.getD (1 + (others i).idxOf j) 0 else 0⟩ else none := by
  simp only [load, val_bind, val_H, val_expand, val_keyId _ hy, val_test, val_mapM', Option.bind_some, ite_bind, val_pure, val_ite,
    val_piece _ hy, mapM_some, fun C => congrFun (pieces_zero i) C, shareOf_zero, hy.check, val_all, toyTable, toyH, zeroAns, image_zero, Ids]
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not, implies_true, if_true, Prod.fst_zero, Prod.snd_zero,
    eq_comm (a := (0 : Dig))]
  by_cases h : y.pairs = true <;> simp only [h, if_true, if_false, forall_true_left, Bool.false_eq_true, false_imp_iff, and_true,
    ite_and, and_assoc, true_and, false_and]
theorem ids_pub0 (i : Party y.G) : Ids (pub0 y) i := by
  refine ⟨⟨rfl, fun h => by simp [pub0, vs0, h]⟩, fun h j hj => ?_⟩
  simp only [pub0, ids0, h, if_true]
  exact above_idx (min_lt_max.2 (mem_others.1 hj).symm)
theorem held0_eq (i : Party y.G) (k : ℕ) : (⟨⟨i, 0, fun _ => 0⟩, 0,
    fun j => if y.pairs ∧ j ≠ i then (List.replicate k 0).getD (1 + (others i).idxOf j) 0 else 0⟩ : Held y.G) = held0 y i := by
  unfold held0; congr; funext j; simp
theorem val_unbox (s gid i) (x x' : Bytes) (m : Dig) (h : xorBytes x (1 : B (32 * y.G.width)).bytes = x') :
    val (toyTable T sess fips) (unbox s gid i (x, m)) = if (fun _ => x'.sum) = m then some x' else none := by
  simp only [unbox, val_bind, val_H, val_test, Option.bind_some, ite_bind, val_pure, toyTable, toyH, zeroAns, h]
theorem image0 (hy : y.Fit) (C : PieceSet y.G) : (do
    let j ← dealer C; let k := (dealtBy j).idxOf C
    Wide.read (Wide.xor (← (← (e3 y j).images).2[k]?)
      (← (← ((parties y.G).map fun j => List.replicate (dealtBy j).length (1 : Wide))[j.val]?)[k]?))) = some (0 : Vec 8 Fq) := by
  obtain ⟨j, hj⟩ := lead_some hy.one hy.le C
  have := mem_led hj
  simp [hj, e3, List.ne_nil_of_mem this, parties, get_idx this]
theorem secret0 (i : Party y.G) : (0 : Key) :: (if y.pairs then (others i).map fun _ => 0 else []) ++ (held i).map (fun _ => 0) =
    .replicate (secretLength i) 0 := by
  unfold secretLength; rw [← length_others i]
  split <;> simp only [List.map_const', List.replicate_add, List.replicate_one, List.replicate_zero, List.cons_append,
    List.nil_append, List.append_nil]
theorem got0_getD (i j : Party y.G) (k : ℕ) : (got0 y i j).getD k 0 = 0 := by
  unfold got0; cases (below i)[j.val]? <;> simp
theorem val_four (hy : y.Fit) (i) : val (toyTable T sess fips) ((in4 y i).step (p0 y) (toySeed y.n i) i (.four (e4 y))) =
    some (.certification 0 (pub0 y) (cert0 y i), none) := by
  simp only [in4, Run.step, val_bind, val_H, val_test, val_view, val_mapM', Option.bind_some, ite_bind]
  rw [if_pos ⟨trivial, fun j => by unfold e4; split <;> simp [*]⟩,
    mapM_eq _ _ (fun j => .replicate (dealtBy j).length 1) fun j _ => by
      unfold e4 e3; split <;> simp [*, val_test, toyTable, toyH, b_one]]
  simp only [Option.bind_some, image0 hy, Option.isSome_some, implies_true, if_true, Option.getD_some, val_ite, val_bind,
    val_mapM', val_H, mapM_some, val_pure, toyTable, toyH, zeroAns, val_hostSign]
  have := secret0 i
  have h : 32 * secretLength i ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le i)
  split <;> rename_i hp <;> simp only [hp, if_true, if_false, Bool.false_eq_true] at this <;>
    rw [mapM_eq (held i) _ (fun _ => 0) fun C _ => by
        obtain ⟨j, hj⟩ := lead_some (G := y.G) hy.one hy.le C
        simp only [hj, val_ite, val_H, val_pure, got0_getD]; split <;> rfl,
      Option.bind_some, this, flat_zero, xor_zeros h, val_unbox _ _ _ _ _ _ (xor_ones h), if_pos rfl,
      Option.bind_some, keys_zero, val_discard, val_load hy, if_pos ⟨ids_pub0 i, fun _ _ => rfl⟩] <;>
    simp [pub0, cert0, sig0, e3, val_test, secret_pos] <;> rfl
theorem val_check : val (toyTable T sess fips) (check (p0 y) (rec0 y)) = some (group0 y) := by
  simp [check, val_test, val_all, toyTable, toyH, zeroAns, rec0, pub0, cert0, sig0, p0, listed0, group0]
theorem val_recover (hy : y.Fit) (i : Party y.G) : val (toyTable T sess fips) (recover (p0 y) (toySeed y.n i) i (rec0 y)) =
    some (group0 y, held0 y i) := by
  have h : 32 * secretLength i ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le i)
  rw [recover, val_bind, val_check]
  simp only [val_bind, Option.bind_some, rec0, cert0]
  rw [val_unbox _ _ _ _ _ _ (xor_ones h), if_pos (by simp; rfl), Option.bind_some, keys_zero, val_load hy,
    if_pos ⟨ids_pub0 i, fun _ _ => rfl⟩, held0_eq]; rfl
end Rime.Mldsa87.Live
