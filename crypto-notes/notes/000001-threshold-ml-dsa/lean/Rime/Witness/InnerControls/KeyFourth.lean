import Rime.Witness.InnerControls.KeyThird
noncomputable section
namespace Rime.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
theorem sure_mem {G : Setting} {T : Signer G} {α : Type} {g : Table T} {p : Y T α} (h : Sure p) {o}
    (ho : o ∈ (fixed g p.run).support) : o = Live.val g p := by
  rwa [fixed_of_noDraw g h, PMF.mem_support_pure_iff] at ho
attribute [local irreducible] Sure
section
variable {y : Toy} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem val_fourOff (hy : y.Fit) (off : Option Rule) (i : Party y.G) (e₃ : Party y.G → ThirdEntry y.G) (got : Party y.G → List Key)
    (e : Party y.G → Option Seed) (pad : Party y.G → List Wide) (img : PieceSet y.G → Vec 6 Fq) (mine) (h₀ : e i = mine)
    (h₁ : ∀ j, (e j).isSome ↔ dealtBy j ≠ []) (h₂ : ∀ j k, (got j).getD k 0 = 0)
    (h₃ : ∀ j, (e j).elim (pad j = []) fun si => (off = some .di ∨ (e₃ j).images.map (·.1) = some (B.take 64 (si - 1))) ∧
      pad j = List.ofFn (toyH (.image 0 j si)).2)
    (h₄ : ∀ C j, dealer C = some j → ∃ x ∈ (e₃ j).images, ∃ a ∈ x.2[(dealtBy j).idxOf C]?, ∃ b ∈ (pad j)[(dealtBy j).idxOf C]?,
      Wide.read (Wide.xor a b) = some (img C)) :
    let P : Public y.G := ⟨0, 0, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), img⟩
    Live.val (toyTable T sess fips) (stepOff off (p0 y) (toySeed y.n i) i (.four 0 0 0 0 0 0 e₃ (fun _ => 0) got mine) (.four e)) =
      (Live.val (toyTable T sess fips) (loadOff off P i (.replicate (secretLength i) 0))).map
        fun _ => (.certification 0 P (cert0 y i), none) := by
  have him : ∀ C : PieceSet y.G, (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← ((parties y.G).map pad)[j.val]?)[k]?))) = some (img C) := fun C => by
    obtain ⟨j, hj⟩ := lead_some hy.one hy.le C
    obtain ⟨x, hx, a, ha, b, hb, h⟩ := h₄ C j hj
    simp [hj, parties, Option.mem_def.1 hx, Option.mem_def.1 ha, Option.mem_def.1 hb, h]
  simp only [stepOff, val_bind, val_H, val_test, val_view, val_mapM', Option.bind_some, ite_bind]
  rw [if_pos ⟨.inr h₀, h₁⟩, mapM_eq _ _ pad fun j _ => by
      have := h₃ j; revert this; cases e j <;> simp +contextual [val_test, toyTable, toyH]]
  simp only [Option.bind_some, him, Option.isSome_some, implies_true, if_true, Option.getD_some, val_ite, val_bind,
    val_mapM', val_H, mapM_some, val_pure, toyTable, toyH, zeroAns, val_hostSign]
  have := secret0 i
  have h : 32 * secretLength i ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le i)
  split <;> rename_i hp <;> simp only [hp, if_true, if_false, Bool.false_eq_true] at this <;>
    rw [mapM_eq (held i) _ (fun _ => 0) fun C _ => by
        obtain ⟨j, hj⟩ := lead_some (G := y.G) hy.one hy.le C
        simp only [hj, val_ite, val_H, val_pure, h₂]; split <;> rfl,
      Option.bind_some, this, flat_zero, xor_zeros h] <;>
    simp [unboxOff, val_test, toyTable, toyH, zeroAns, xor_ones h, secret_pos, keys_zero, cert0, sig0, fun_zero, Option.bind_map] <;>
    exact (Option.map_eq_bind ..).symm
theorem val_loadOff (hy : y.Fit) (off : Option Rule) (i) (P : Public y.G) (x : List Key)
    (h₁ : off = some .ids ∨ Ids P i) (h₂ : off = some .images ∨ ∀ C ∈ held i, 0 = P.img C) :
    (Live.val (toyTable T sess fips) (loadOff off P i x)).isSome := by
  simp only [loadOff, val_bind, val_H, val_expand, val_keyId _ hy, val_test, val_mapM', Option.bind_some, ite_bind, val_pure,
    val_ite, val_piece _ hy, mapM_some, fun C => congrFun (pieces_zero i) C, shareOf_zero, hy.check, val_all, toyTable, toyH,
    zeroAns, Live.image_zero, h₂]
  rcases h₁ with h | ⟨⟨h, h'⟩, h''⟩
  · simp [h]
  · rw [if_pos (.inr ⟨h.symm, h'⟩)]; split
    · rename_i hp; simp +contextual [h'' hp]
    · simp
end
variable {z : Tri} {T : Signer z.y.G} {sess : (x : T.P) → T.A x} (hs : ∀ x, sess x ∈ (T.law x).support) (hy : z.y.Fit)
theorem all_parts {p : PieceSet z.y.G → Prop} : (∀ C, p C) ↔ p (only z 0) ∧ p (only z 1) ∧ p (only z 2) :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun h C => by rcases part3 z C with rfl | rfl | rfl; exacts [h.1, h.2.1, h.2.2]⟩
theorem wide_read_one : Wide.read 1 = some 1 := by
  rw [Wide.read, if_pos (fun i => by simp)]; congr 1
theorem vec_one : (1 : Vec 6 Fq) ≠ 0 := fun e => by have := congrFun e 0; exact absurd this (by decide)
def pubAt (z : Tri) (j : Fin 3) : Public z.y.G := { pub0 z.y with img := fun C => if C = only z j then 1 else 0 }
include hs hy
theorem holds_di : Holds T .di := by
  refine holds_step (fips := fun _ => 0) hs .di ((stage3 z _ ▸ goes4 hy).append (goes_step (k := 1) rfl (val_four hy 2)))
    (k := 0) rfl (r := .four (update (e4 z.y) 0 (some 0))) (m := .certification 0 (pubAt z 1) (cert0 z.y 1)) (x' := none) ?_ ?_
    ⟨fun _ _ => (take_inj (by decide)).comp (sub_left_injective (b := (1 : Seed))), _, _, _, _, pub0 z.y, _, rfl, ⟨1, _, List.mem_append_right _ (.head _)⟩, rfl, ?_⟩
  · simp [in4, Run.step, val_test, parties3, toyTable, toyH, e3, led3, take_neg, eq_comm (a := (0 : Dig))]
  · refine (val_fourOff hy (some .di) 1 (e3 z.y) (got0 z.y 1) (update (e4 z.y) 0 (some 0)) ![[0, 1], [1], []] (pubAt z 1).img (e4 z.y 1) (by simp)
      (by simp [Fin.forall_fin_succ, e4, led3]) (got0_getD 1) ?_ ?_).trans ?_
    · simp [Fin.forall_fin_succ, e4, led3, toyH, List.ofFn_succ, b_one]
    · refine all_parts.2 ?_; simp [lead3, led3, e3, only_inj, pubAt, wide_read_one]
    · obtain ⟨a, h⟩ := Option.isSome_iff_exists.1 (val_loadOff (T := T) (sess := sess) (fips := fun _ => 0) hy (some .di) 1 (pubAt z 1)
        (.replicate (secretLength (G := z.y.G) 1) 0) (.inr (ids_pub0 (y := z.y) 1)) (.inr (by simp [held3, pubAt, only_inj])))
      exact congrArg (Option.map _) h
  · intro e; simpa [pubAt, pub0, vec_one] using congrFun e (only z 1)
omit hs hy in
theorem got_zero (j : Fin 3) (k : ℕ) : (if j = 0 then [(0 : Key)] else []).getD k 0 = 0 := by
  split <;> rcases k with _ | k <;> simp
theorem holds_images : Holds T .images := by
  let E : ThirdEntry z.y.G := { e3 z.y 0 with images := some (0, [1, 0]) }
  have h := fun off => val_fourOff (T := T) (sess := sess) (fips := fun _ => 0) hy off 1 (update (e3 z.y) 0 E) _ (e4 z.y)
    ![[1, 1], [1], []] (pubAt z 2).img (some 1) (by simp [e4, led3]) (by simp [e4]) got_zero
    (by simp [Fin.forall_fin_succ, e4, e3, E, led3, toyH, List.ofFn_succ, b_one])
    (all_parts.2 <| by simp [lead3, led3, e3, E, only_inj, pubAt, wide_read_one])
  have hP : (fun j => ((update (e3 z.y) 0 E j).rootId, (update (e3 z.y) 0 E j).pairIds, (update (e3 z.y) 0 E j).sessionKey)) = (pub0 z.y).ids := by
    funext j; rcases eq_or_ne j 0 with rfl | hj <;> simp [*, E, e3, pub0]
  simp only [hP] at h
  refine holds_step hs .images (goes_third hs hy E rfl (listed3 z 0) rfl) (k := 0) rfl (r := .four (e4 z.y))
    (m := .certification 0 (pubAt z 2) (cert0 z.y 1)) (x' := none) ?_ ?_ ⟨1, _, _, _, _, rfl, rfl, only z 2, by simp [held3], ?_⟩
  · refine (congrArg _ (stepOff_none ..).symm).trans ((h none).trans ?_)
    rw [loadOff_none, val_load hy, if_neg fun x => by simpa [pubAt, vec_one.symm] using x.2 (only z 2) (by simp [held3])]; rfl
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (val_loadOff (T := T) (sess := sess) (fips := fun _ => 0) hy (some .images) 1
      (pubAt z 2) (.replicate (secretLength (G := z.y.G) 1) 0) (.inr (ids_pub0 (y := z.y) 1)) (.inl rfl))
    exact (h _).trans (congrArg (Option.map _) e)
  · intro seed o ho x hx
    obtain rfl : (0, 0) = x := Option.some.inj ((val_piece _ hy ..).symm.trans ((sure_mem (sure_piece ..) ho).symm.trans hx))
    simpa [toyTable, pubAt] using vec_one.symm
theorem holds_ids (hp : z.pairs = true) : Holds T .ids := by
  let E : ThirdEntry z.y.G := { e3 z.y 0 with pairIds := [1, 0] }
  have one : (1 : Dig) ≠ 0 := fun e => by simpa using congrFun e 0
  have h := fun off => val_fourOff (T := T) (sess := sess) (fips := fun _ => 0) hy off 1 (update (e3 z.y) 0 E) _ (e4 z.y)
    ![[1, 1], [1], []] (fun _ => 0) (some 1) (by simp [e4, led3]) (by simp [e4]) got_zero
    (by simp [Fin.forall_fin_succ, e4, e3, E, led3, toyH, List.ofFn_succ, b_one])
    (all_parts.2 <| by simp [lead3, led3, e3, E, only_inj])
  refine holds_step hs .ids (goes_third hs hy E rfl (by simp [Listed, E, e3, vs0, hp, above3]) (by simp [E, e3, led3])) (k := 0) rfl
    (r := .four (e4 z.y)) (m := .certification 0 ⟨0, 0, fun j => ((update (e3 z.y) 0 E j).rootId, (update (e3 z.y) 0 E j).pairIds,
      (update (e3 z.y) 0 E j).sessionKey), fun _ => 0⟩ (cert0 z.y 1)) (x' := none) ?_ ?_
    ⟨1, 0, 0, 0, 0, 0, 0, _, _, _, _, _, _, _, 0, rfl, rfl, by simp, ?_⟩
  · refine (congrArg _ (stepOff_none ..).symm).trans ((h none).trans ?_)
    rw [loadOff_none, val_load hy, if_neg fun x => by simpa [E, above3, one] using x.1.2 hp 0 (by simp [others3])]; rfl
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (val_loadOff (T := T) (sess := sess) (fips := fun _ => 0) hy (some .ids) 1
      ⟨0, 0, fun j => ((update (e3 z.y) 0 E j).rootId, (update (e3 z.y) 0 E j).pairIds, (update (e3 z.y) 0 E j).sessionKey), fun _ => 0⟩ (.replicate (secretLength (G := z.y.G) 1) 0) (.inl rfl) (.inr fun _ _ => rfl))
    exact (h _).trans (congrArg (Option.map _) e)
  · intro o ho
    rw [(sure_mem (sure_keyId ..) ho).trans (val_keyId _ hy ..)]; simp [E, above3, one]
end Rime.Control
