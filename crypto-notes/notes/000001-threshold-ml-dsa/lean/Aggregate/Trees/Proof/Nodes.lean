import Aggregate.Circuit.Proof.Fidelity.PinnedForced
import Aggregate.Circuit.Proof.Fidelity.Tie
import Aggregate.High.Statement.Systems
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Trees.Proof.Wrap
import Aggregate.Trees.Statement.Node
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.All Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields

/-! # The circuits give nodes -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.Fidelity.Tie (read mats addrOf Cert layOf)
open Aggregate.Iop.Fields (K E2 E4)

/-! ## From the matrices to the rows -/

theorem mats_pick (L : Tie.Terms) (ty : ℕ) : mats (pick L ty) 0 = mats L ty := by
  have : (pick L ty).entries Tie.val4 0 = L.entries Tie.val4 ty := by
    have e : (pick L ty).terms.filter (fun t => t.ty = 0) = (pick L ty).terms :=
      List.filter_eq_self.2 fun t ht => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht; rfl
    rw [Tie.Terms.entries, e]
    exact List.flatMap_map _ _ _
  funext j x y
  rw [mats, mats, this]

theorem good_of_tie {ly ty bytes P s} (h : Rec.tie ly ty bytes P s = true) {S : Sys K E2 E4} (hl : layOf S = ly)
    (hβ : S.β = β) (hM : S.Ms S.ty = (Tie.read bytes).elim 0 mats ty) (h1 : S.stmt.head? = some 1) {W} (hW : S.Witness W) :
    let σ v := W (S.ly.phys (addrOf ly P v))
    Fidelity.Good limbs σ s ∧ ∀ i < 2 ^ S.ly.sl, stated σ i = numbers S.stmt i := by
  subst hl
  unfold Rec.tie at h
  split at h
  swap
  · cases h
  rename_i L hL
  let S' : Sys K E2 E4 := { S with ty := 0, Ms := mats (pick L ty) }
  have e : S'.MW W = S.MW W := by
    funext j x
    simp only [Sys.MW, S', mats_pick, hM, hL, Option.elim_some]
  have hW' : S'.Witness W := ⟨hW.1, ⟨by have := hW.2.1.1; unfold Sys.Items12 at this ⊢; rwa [e],
    by have := hW.2.1.2.1; rwa [e], hW.2.1.2.2⟩, hW.2.2⟩
  obtain ⟨a, b, -⟩ := Tie.check_sound Q Tie.valQ emb S' (pick L ty) P s emb_add emb_mul (fun _ => emb_of4 _ _ _ _) rfl rfl h
  exact ⟨meets_limbs S' _ (Tie.placement P s) W s hβ h1 a b hW', fun i hi =>
    congrArg Ran.num ((Placement.pull_back _ _ _ S' _ _ W a hW').stmt i hi)⟩

/-! ## Only seven words of the salt count -/
section
variable {s s' : ℕ → K} (h : ∀ l < 7, s l = s' l)
include h
theorem hashT_salt : hashT limbs s = hashT limbs s' := by
  funext dom tag ws i
  simp only [hashT]
  congr 1
  funext l
  split_ifs <;> first | rfl | exact h _ (by omega)
theorem hashK_salt : hashK limbs s = hashK limbs s' := by
  funext dom ws i
  unfold hashK
  congr 1
  funext l
  split_ifs <;> first | rfl | exact h _ (by omega)
theorem init_salt : Mach.init limbs s = Mach.init limbs s' := by
  have : ivFs limbs s = ivFs limbs s' := by
    funext tag
    rw [ivFs, ivFs, h 6 (by omega), List.map_congr_left fun l hl => h l (by have := List.mem_range.1 hl; omega)]
  funext tag
  rw [Mach.init, Mach.init, this]
theorem opens_salt : Paths.Opens limbs s = Paths.Opens limbs s' := by
  unfold Paths.Opens; rw [hashT_salt h]
theorem climbs_salt {top top' : ℕ → K} (ht : ∀ i < 7, top i = top' i) :
    ∀ {cur ds ks}, Climbs limbs s top cur ds ks → Climbs limbs s' top' cur ds ks
  | _, [], [], a => fun i hi => (a i hi).trans (ht i hi)
  | _, _ :: _, _ :: _, a => ⟨a.1, a.2.1, hashK_salt h ▸ climbs_salt ht a.2.2⟩
theorem ran_salt {y st P v t} (a : Core.CoreRan limbs embAlg y s st P v t) : Core.CoreRan limbs embAlg y s' st P v t := by
  unfold Core.CoreRan Core.Climbed Ran.started at a ⊢
  rwa [← opens_salt h, ← init_salt h]
theorem forces_salt {c cl ss a b d key m com bm t} (x : Forces limbs c cl ss a b d key s m com bm t) :
    Forces limbs c cl ss a b d key s' m com bm t := by
  unfold Forces Ran.Opens Ran.started at x ⊢
  rwa [← opens_salt h, ← init_salt h]
theorem folded_salt {lv kk J J' P v P' v' out m} (e : J = J') (hP : ∀ j : Fin J, P j = P' (j.cast e))
    (hv : ∀ j : Fin J, v j = v' (j.cast e)) (x : Core.Folded limbs embAlg s lv kk (J := J) P v out m) :
    Core.Folded limbs embAlg s' lv kk (J := J') P' v' out m := by
  subst e
  obtain rfl : P = P' := funext hP
  obtain rfl : v = v' := funext hv
  unfold Core.Folded Fold.opened at x ⊢
  rwa [← init_salt h]
end

/-! ## Reading -/

variable {σ : ℕ → K} {tables : Size → List (Entry E4)} {c : Size}

theorem word_stated (i : ℕ) : Fields.word (stated σ i) = σ (stmt i) := (Top.word_num _).1
theorem word_held (l : List (Lc Q)) (i : ℕ) : Fields.word (held σ l i) = vk σ (l.getD i []) := (Top.word_num _).1
theorem held_eq (l : List (Lc Q)) : held σ l = numbers (l.map (vk σ)) := funext fun i => by rw [numbers, getD_vk, held]
theorem salt_pub {w : ℕ → ℕ} {k l : ℕ} (hl : l < 7) : saltIn (c, publicAt c w k) l = Fields.word (w (16 + l)) := by
  interval_cases l <;> rfl
theorem root_pub {w : ℕ → ℕ} {k l : ℕ} (hl : l < 7) : (publicAt c w k).getD (7 + l) 0 = w (9 + l) := by
  interval_cases l <;> rfl
theorem key_pub (w : ℕ → ℕ) (k : ℕ) : (publicAt c w k).take 7 = (List.range' k 7).map w := rfl
theorem msg_pub (w : ℕ → ℕ) (k : ℕ) : (publicAt c w k).drop 21 = (List.range' c.message 27).map w := rfl
theorem salt_own {k l : ℕ} (hl : l < 7) : σ (stmt (16 + l)) = saltIn (c, publicAt c (stated σ) k) l := by
  rw [salt_pub hl, word_stated]
theorem slice {l : List (Lc Q)} {a n : ℕ} (h : a + n ≤ l.length) :
    ((l.drop a).take n).map (vk σ) = ((List.range' a n).map (held σ l)).map Fields.word := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_map, List.getElem_range',
    Nat.one_mul, word_held, List.getD_eq_getElem]
theorem acc_own : accOf (stated σ) = Fold.acc limbs embAlg σ 45 := by
  have e (i : ℕ) : ((List.range 4).map fun l => Fields.word (stated σ (32 + 4 * i + l))) =
      (List.range 4).map fun l => σ (stmt (32 + 4 * i + l)) := List.map_congr_left fun _ _ => word_stated _
  exact Prod.ext (funext fun k => congrArg (Fold.el limbs embAlg) (e _)) (congrArg (Fold.el limbs embAlg) (e _))

theorem len_eq : c.kind.len = 216 + 2 * c.words + 7951 := rfl
theorem middle_congr {w w' : ℕ → ℕ} (h : ∀ i < c.kind.len, w i = w' i) : middleOf tables c w = middleOf tables c w' := by
  rw [len_eq] at h
  have t : tupleAt c w = tupleAt c w' := funext fun r => by
    simp only [tupleAt, Written.mk.injEq]
    refine ⟨filter_congr fun i hi => ?_, h _ ?_, h _ ?_, funext fun j => funext fun l => number_congr fun e he => ?_⟩
    · rw [h _ (by have := mem_range.1 hi; cases r <;> simp only [Size.bitmap] <;> simp <;> omega)]
    · cases r <;> simp only [Size.signers, Size.proofs] <;> simp <;> omega
    · cases r <;> simp only [Size.proofs] <;> simp <;> omega
    · have := spot_lt laws_limbs (fun _ _ => rfl) j.2 he
      rw [h _ (by cases r <;> simp only [Size.sum, Size.proofs] <;> simp <;> omega)]
  have p : publicAt c w 2 = publicAt c w' 2 := public_eq (fun j _ => h _ (by omega)) (fun j _ => h _ (by omega))
    fun j _ => h _ (by unfold Size.message; omega)
  have a : accOf w = accOf w' := by
    have : ∀ i ≤ 45, ((List.range 4).map fun l => Fields.word (w (32 + 4 * i + l))) =
        (List.range 4).map fun l => Fields.word (w' (32 + 4 * i + l)) := fun i hi =>
      List.map_congr_left fun l hl => by rw [h _ (by have := List.mem_range.1 hl; omega)]
    simp only [accOf, this 45 le_rfl, Prod.mk.injEq, and_true]
    exact funext fun k => by rw [this _ (by omega)]
  rw [middleOf, middleOf, t, p, a, h 1 (by omega)]

/-- The values of a claim's forms. -/
abbrev evalOf (σ : ℕ → K) (x : Claim Q) : Evaluation :=
  (fun k => Walk.val embAlg σ (x.1.getD k []), Walk.val embAlg σ x.2)

theorem folds_of {pub : List ℕ} {lv own cs} {level : Lc Q} {key : List (Lc Q)} {claims : List (Claim Q)} {m}
    (hs : ∀ l < 7, σ (stmt (16 + l)) = saltIn (c, pub) l) (hl : vk σ level = Fields.word lv)
    (hk : key.map (vk σ) = own ++ (pub.take 7).map Fields.word) (hc : claims.map (evalOf σ) = cs)
    (h : Core.Folded limbs embAlg (fun l => σ (stmt (16 + l))) (vk σ level) (key.map (vk σ))
      (fun (j : Fin claims.length) k => Walk.val embAlg σ (claims[j].1.getD k [])) (fun j => Walk.val embAlg σ claims[j].2)
      (Fold.acc limbs embAlg σ 45) m) : Folds (c, pub) lv own cs (c, accOf (stated σ)) m := by
  subst hc
  rw [hl, hk, ← acc_own] at h
  exact ⟨rfl, folded_salt hs (List.length_map _).symm (fun j => by simp) (fun j => by simp) h⟩

/-- What the rows of a child's verifier force. -/
def Ran (σ : ℕ → K) (c : Size) (x : Child Q (Core.Out Q)) : Prop :=
  x.stmt.length = c.kind.len ∧ (∀ a ∈ x.stmt, IsWord σ a) ∧ Core.CoreRan limbs embAlg (Core.pinned c)
    (fun l => σ (stmt (16 + l))) (x.stmt.map (vk σ)) (x.fresh.1.map (Walk.val embAlg σ)) (Walk.val embAlg σ x.fresh.2)
    (x.rest.read limbs σ)
theorem spec_child (hR : Core.RowsStmt) (hc : c ∈ sizes) (j : ℕ) : Spec limbs σ (child limbs.O c j) (Ran σ c) :=
  (hR Q limbs Q.limb embAlg σ _ (Pinned.tied_unit limbs.U) shifts_limbs c hc).bind fun o => .pure fun _ h =>
    ⟨h.1, h.2.1, ran_salt (fun l _ => vk_var _) h.2.2⟩

theorem checked {x m} (h : Ran σ c x) (hl : IsLevel (held σ x.stmt 1))
    (hs : ∀ l < 7, σ (stmt (16 + l)) = saltIn (c, publicAt c (held σ x.stmt) 2) l) : Checked tables (childOf tables c σ m x) := by
  refine ⟨by simp only [childOf, held_eq]; rfl, (List.length_map _).trans h.1, held_eq x.stmt ▸ hl, rfl, ?_⟩
  have e : (List.ofFn fun k : Fin 45 => Walk.val embAlg σ (x.fresh.1.getD k [])) = x.fresh.1.map (Walk.val embAlg σ) := by
    have : x.fresh.1.length = 45 := by simpa using h.2.2.2.2.2.2.1
    exact List.ext_getElem (by simp [this]) fun i h1 h2 => by
      simp only [List.getElem_ofFn, List.getElem_map]; rw [List.getD_eq_getElem]
  exact e ▸ ran_salt hs h.2.2

theorem child_claims {x m} (h : Ran σ c x) : (Child.claims limbs.O x).map (evalOf σ) =
    [(childOf tables c σ m x).1.acc.2, (childOf tables c σ m x).2.2.2] := by
  have el : ∀ i ≤ 45, Walk.val embAlg σ (joinAt limbs.O limbs.O.y (((x.stmt.drop (32 + 4 * i)).take 4).map some) 0 []) =
      Fold.el limbs embAlg ((List.range 4).map fun l => Fields.word (held σ x.stmt (32 + 4 * i + l))) := fun i hi => by
    have hl : 32 + 4 * i + 4 ≤ x.stmt.length := by rw [h.1, len_eq]; omega
    have w : ∀ p < 4, ev σ (x.stmt.getD (32 + 4 * i + p) []) = algebraMap K Q (vk σ (x.stmt.getD (32 + 4 * i + p) [])) :=
      fun p hp => by rw [List.getD_eq_getElem _ _ (by omega)]; exact h.2.1 _ (List.getElem_mem _)
    rw [Walk.val, Fold.el, ev_joinAt, elem]
    simp only [List.length_map, List.length_take, List.length_drop, show min 4 (x.stmt.length - (32 + 4 * i)) = 4 by omega,
      ev_nil, zero_add, word_held]
    refine congrArg _ (sum_congr rfl fun p hp => congrArg (· * _) ?_)
    have hp := mem_range.1 hp
    rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getElem_range, ← w p hp]
    simp [at', hp, show 32 + 4 * i + p < x.stmt.length by omega]
  simp only [Child.claims, List.map_cons, List.map_nil, childOf, middleOf, accOf, evalOf, el 45 le_rfl, List.cons.injEq,
    Prod.mk.injEq, and_true]
  funext k
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_reverse, List.getElem_range, el _ (by simp; omega)]
  simp

/-! ## The three circuits -/

theorem written_union (a b : Finset ℕ) (m n : ℕ) (d : DigestSum) : (⟨a ∪ b, m, n, d⟩ : Written ℕ DigestSum) =
    ⟨@Union.union _ (@Finset.instUnion _ fun a b => propDecidable (a = b)) a b, m, n, d⟩ := by
  congr
  exact Subsingleton.elim _ _

theorem spec_join (hR : Core.RowsStmt) (hF : Core.FoldStmt) (hc : c ∈ sizes) :
    Spec limbs σ (joinCircuit limbs.O c (child limbs.O c) (Core.foldAll limbs.O stack)) fun r => ∃ x y, r.1 = [x, y] ∧
      Passes tables (.join (middleOf tables c (stated σ)) (childOf tables c σ (view limbs σ r.2.2) x)
        (childOf tables c σ (view limbs σ r.2.2) y) (held σ [r.2.1] 0 = 1)) := by
  refine (spec_each _ _ [0, 1] fun j _ => spec_child hR hc j).bind fun kids =>
    (join_rules laws_limbs (fun _ _ => rfl) c _ _).bind fun sw =>
    (hF Q limbs embAlg σ _ _ _ laws_limbs.wd_zero).bind fun a => spec_flush.bind fun _ =>
    .pure fun _ _ hf hj hk => ?_
  obtain _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ := hk
  rename_i x y
  obtain ⟨l0, hk, ht⟩ : Joins c (stated σ) (held σ x.stmt) (held σ y.stmt) _ := hj
  obtain ⟨lx, lx', px⟩ := hk _ List.mem_cons_self
  obtain ⟨ly, ly', py⟩ := hk _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨x, y, rfl, ⟨fun k hk => ?_, fun r => ⟨(ht r).1.trans (written_union _ _ _ _ _), (ht r).2⟩⟩, hc,
    checked hx lx fun l hl => by rw [px]; exact salt_own hl, checked hy ly fun l hl => by rw [py]; exact salt_own hl,
    by unfold IsLevel at l0; show (stated σ 1 - 63) / 2 ≤ 32; omega,
    folds_of (fun l hl => salt_own hl) ?_ ?_ ?_ hf.2.2.2⟩
  · unfold IsLevel at l0 lx ly
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨by show (held σ x.stmt 1 - 63) / 2 < (stated σ 1 - 63) / 2; omega, congrArg (c, ·) px,
        by show 1 ≤ (held σ x.stmt 1 - 63) / 2; omega⟩
    · exact ⟨by show (held σ y.stmt 1 - 63) / 2 < (stated σ 1 - 63) / 2; omega, congrArg (c, ·) py,
        by show 1 ≤ (held σ y.stmt 1 - 63) / 2; omega⟩
  · unfold IsLevel at l0
    rw [show 2 * (middleOf tables c (stated σ)).level + 63 = stated σ 1 by show 2 * ((stated σ 1 - 63) / 2) + 63 = _; omega,
      word_stated, mine, vk_var]
  · rw [List.nil_append, ← px, key_pub]
    exact slice (l := x.stmt) (by rw [hx.1, len_eq]; omega)
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      child_claims (tables := tables) (m := view limbs σ a) hx, child_claims (tables := tables) (m := view limbs σ a) hy]
    rfl

theorem spec_outer (hR : Core.RowsStmt) (hF : Core.FoldStmt) (hc : c ∈ sizes) {k : ℕ} (hk : 0 < k ∧ k ≤ 4) :
    Spec limbs σ (outerCircuit limbs.O c k (child limbs.O c) (Core.foldAll limbs.O stack)) fun r =>
      let ys := r.1.map (childOf tables c σ (view limbs σ r.2))
      Passes tables (.outer (c, publicAt c (stated σ) c.lowerKey) (setAt (stated σ) 216 c.words) (c, accOf (stated σ)) ys) ∧
      (∀ y ∈ ys, 2 * y.1.level + 63 ≤ stated σ c.bound) ∧
        ∀ i ∈ setAt (stated σ) 216 c.words, ∃ y ∈ ys, ∃ r, i ∈ (y.1.tuple r).set := by
  refine (spec_eqK _ _).bind fun _ => (spec_each _ _ (List.range k) fun j _ => spec_child hR hc j).bind fun kids =>
    (outer_rules laws_limbs (fun _ _ => rfl) c _ _).bind fun _ =>
    (hF Q limbs embAlg σ _ _ _ laws_limbs.wd_zero).bind fun a => spec_flush.bind fun _ =>
    .pure fun h1 _ hf hu hkids _ => ?_
  have ran := forall_right hkids
  obtain _ | ⟨x, xs⟩ := kids
  · have := hkids.length_eq; simp at this; omega
  obtain ⟨hp, hs⟩ := hu fun l hl a ha => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show l ∈ (x :: xs).map (·.stmt) from hl)
    exact ⟨_, (ran z hz).2.1 a ha⟩
  have hp' : ∀ z ∈ x :: xs, IsLevel (held σ z.stmt 1) ∧ held σ z.stmt 1 ≤ stated σ c.bound ∧
      publicAt c (held σ z.stmt) 2 = publicAt c (stated σ) c.lowerKey := fun z hz =>
    hp _ (List.mem_map_of_mem (show z.stmt ∈ (x :: xs).map (·.stmt) from List.mem_map_of_mem hz))
  have hs' : ∀ i, i ∈ setAt (stated σ) 216 c.words ↔ ∃ z ∈ x :: xs, ∃ r, i ∈ (tupleAt c (held σ z.stmt) r).set := fun i => by
    rw [hs i]
    simp only [List.map_cons, List.headD_cons, List.tail_cons, List.mem_cons, List.mem_map, exists_eq_or_imp,
      exists_exists_and_eq_and]
  refine ⟨⟨fun y hy => ?_, hc, fun y hy => ?_, ((List.length_map _).trans (hkids.length_eq.symm.trans List.length_range)).trans_le hk.2,
    childOf tables c σ (view limbs σ a) x, rfl,
    (List.range 7).map fun i => σ (stmt (2 + i)), by simp,
    folds_of (fun l hl => salt_own hl) (vk_eq (ev_const (X := limbs) h1 65535)) ?_ ?_ hf.2.2.2⟩, fun y hy => ?_, fun i hi => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a, -, b⟩ := hp' z hz
    refine ⟨congrArg (c, ·) b, fun i hi => (hs' i).2 ⟨z, hz, ?_⟩, ?_⟩
    · exact ((@mem_union _ (_) _ _ _).1 hi).elim (⟨false, ·⟩) (⟨true, ·⟩)
    · unfold IsLevel at a; show 1 ≤ (held σ z.stmt 1 - 63) / 2; omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact checked (ran z hz) (hp' z hz).1 fun l hl => by rw [(hp' z hz).2.2]; exact salt_own hl
  · rw [List.map_append, ← (hp' x List.mem_cons_self).2.2, key_pub, List.map_map]
    congr 1
    · exact List.map_congr_left fun i _ => vk_var _
    · exact slice (l := x.stmt) (by rw [(ran x List.mem_cons_self).1, len_eq]; omega)
  · rw [List.map_flatMap]
    exact (List.flatMap_congr fun z hz => child_claims (tables := tables) (m := view limbs σ a) (ran z hz)).trans
      (List.flatMap_map (childOf tables c σ (view limbs σ a)) (fun y => [y.1.acc.2, y.2.2.2]) _).symm
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a, b, -⟩ := hp' z hz
    unfold IsLevel at a; show 2 * ((held σ z.stmt 1 - 63) / 2) + 63 ≤ _; omega
  · obtain ⟨z, hz, r, h⟩ := (hs' i).1 hi
    exact ⟨_, List.mem_map_of_mem hz, r, h⟩

theorem five {claims : List (Claim Q)} {f : ℕ → Evaluation}
    (h : (claims.map fun a => (a.1.map (Walk.val embAlg σ), Walk.val embAlg σ a.2)) =
      (List.range 5).map fun i => (List.ofFn (f i).1, (f i).2)) : claims.map (evalOf σ) = (List.range 5).map f := by
  have := congrArg (List.map fun x : List E4 × E4 => (((fun k => x.1.getD k 0), x.2) : Evaluation)) h
  rw [List.map_map, List.map_map] at this
  refine (List.map_congr_left fun a _ => ?_).trans (this.trans (List.map_congr_left fun i _ => ?_))
  · refine Prod.ext (funext fun k => ?_) rfl
    by_cases hk : k.val < a.1.length
    · simp [hk]
    · simp only [Function.comp, List.getD_eq_default _ _ (not_lt.1 hk), Walk.val, ev_nil, map_zero]
      rw [List.getD_eq_default _ _ (by simpa using hk)]
  · exact Prod.ext (funext fun k => by
      simp only [Function.comp]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]) rfl

theorem hashed_eq (h1 : σ (stmt 0) = 1) {pre : List ℕ} {n : ℕ} {l : List (Lc Q)} (h : List.Forall₂ (fun x a => ∀ v, x = some v → a = v)
    (pre.map (fun x => some (const limbs.O x)) ++ List.replicate n none) l) :
    l.map (vk σ) = pre.map Fields.word ++ (l.drop pre.length).map (vk σ) := by
  have t := List.forall₂_take pre.length h
  rw [List.take_left' (by simp), List.forall₂_map_left_iff] at t
  conv_lhs => rw [← List.take_append_drop pre.length l, List.map_append]
  congr 1
  generalize List.take pre.length l = w at t ⊢
  clear h
  induction t with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a _ rfl, vk_eq (ev_const h1 _)]; rfl

/-- What the rows of the inner verifier force. -/
def InnerForced (tables : Size → List (Entry E4)) (c : Size) (x : PinsTie.Row) : Prop :=
  ∀ σ lanes com bm, Spec limbs σ (verifyRing limbs.O Q.limb ⟨c.inner, 0, 1, 0, stack⟩ 0 lanes com bm) fun o =>
    let t := Top.runOf limbs embAlg σ (c.inner.top false stack) (Pinned.opened σ) o.rest
    let k := OneMessagePinned.kind { x with c := c.inner }
    o.claims.map (evalOf σ) = (List.range 5).map (MessageClaim.claim 20 19 19 c.ln 0 t.left) ∧
    ∀ m, lanes.map (vk σ) = OneMessage.words m → Forces limbs k.cls k.clearAt k.steps 20 19 19 (tables c)
      (fun l => σ (stmt (16 + l))) m (com.map (vk σ)) (bm.map (vk σ)) t

theorem own_words (a n : ℕ) : ((List.range n).map fun i => mine limbs.O (a + i)).map (vk σ) =
    ((List.range' a n).map (stated σ)).map Fields.word := by
  rw [List.range'_eq_map_range, List.map_map, List.map_map, List.map_map]
  exact List.map_congr_left fun i _ => by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, mine, vk_var, word_stated]
theorem msg_own (k : ℕ) : ((List.range 27).map fun i => mine limbs.O (c.message + i)).map (vk σ) =
    ((publicAt c (stated σ) k).drop 21).map Fields.word :=
  (own_words _ _).trans (congrArg _ (msg_pub _ _).symm)

theorem spec_wrap (hF : Core.FoldStmt) (hc : c ∈ sizes) {x} (hx : x ∈ PinsTie.classes) (hn : x.c.n = c.ln)
    (hI : InnerForced tables c x) :
    Spec limbs σ (wrapCircuit limbs.O c c.inner.descPre c.inner.coms (verifyRing limbs.O Q.limb ⟨c.inner, 0, 1, 0, stack⟩ 0)
      (·.rest.1.clear) (·.rest.2.1) (Core.foldAll limbs.O stack)) fun r =>
      (let t := Top.runOf limbs embAlg σ (c.inner.top false stack) (Pinned.opened σ) r.1.left.rest; Short t.last t.opened) →
      Passes tables (.wrap (middleOf tables c (stated σ)) (c, number c.height fun e => held σ r.1.digits e = 1)
        ⟨c, (r.1.hashed.drop c.inner.descPre.length).map (vk σ), r.1.bits.map (vk σ), r.1.kids.map (·.map (vk σ)),
          Top.runOf limbs embAlg σ (c.inner.top false stack) (Pinned.opened σ) r.1.left.rest, view limbs σ r.2⟩) := by
  refine (spec_claim laws_limbs (fun _ _ => rfl) _ _).bind fun _ => (spec_hashIn _ _).bind fun h =>
    (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun ds => (spec_assertBits ds).bind fun _ => (spec_climb ds h.2).bind fun t =>
    (spec_seq _ _ _ fun _ _ => spec_eqK _ _).bind fun _ => (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun bits =>
    (hI σ _ _ bits).bind fun o => (wrap_rules laws_limbs (fun _ _ => rfl) c hc _ _ _ _).bind fun _ =>
    (hF Q limbs embAlg σ _ _ _ laws_limbs.wd_zero).bind fun a => spec_flush.bind fun _ =>
    .pure fun h1 _ hf hw ho hbits hroot hcl hb hds hh hl short => ?_
  have lv := hl 65 (holds_const h1 (by norm_num))
  have ld : ds.length = c.height := by simpa using hds.length_eq.symm
  obtain ⟨w0, w1, w2⟩ := hw (fun d hd => (List.mem_append.1 hd).elim (forall_right hds d) (forall_right hbits d)) hb ld (by
    rw [← hbits.length_eq, List.length_range]
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide)
  rw [held_eq bits, held_eq o.rest.1.clear] at w0
  generalize ht : Top.runOf limbs embAlg σ (c.inner.top false stack) (Pinned.opened σ) o.rest = t' at ho short ⊢
  rw [show held σ [o.rest.2.1] 0 = t'.s by simp only [← ht, held, Top.runOf, List.getD_cons_zero]] at w0 w1
  rw [show o.rest.1.clear.map (vk σ) = t'.clear by simp only [← ht, Top.runOf]] at w0
  refine ⟨⟨by show (stated σ 1 - 63) / 2 = 1; rw [lv], w0, w2⟩, hc, rfl, rfl, ⟨x, hx, hn, w1, number_lt _ _, short, ?_, fun m hm => ?_⟩,
    folds_of (fun l hl => salt_own hl) (vk_eq (ev_const (X := limbs) h1 65)) ?_ ho.1 hf.2.2.2⟩
  · have cl := hcl _ (fun i => σ (stmt (9 + i))) hb hh.2.2 fun i hi =>
      (forall_of hroot i (List.mem_range.2 hi)).symm.trans (ev_var _)
    have e1 := hashed_eq h1 hh.1
    have e2 : ds.map (vk σ) = (List.range c.height).map fun e =>
        if (number c.height fun e => held σ ds e = 1).testBit e then 1 else 0 := by
      refine List.ext_getElem (by simp [ld]) fun i h1' h2 => ?_
      have hi : i < ds.length := by simpa using h1'
      simp only [List.getElem_map, List.getElem_range, number_bit, ← ld, hi, decide_true, Bool.true_and, held,
        List.getD_eq_getElem _ _ hi, decide_eq_true_eq]
      rcases bit_of_sq (hb _ (List.getElem_mem hi)) with e | e
      · rw [vk_eq (k := 0) (by simpa using e), if_neg]
        rw [← laws_limbs.wd_zero, num_word (X := limbs) (fun _ _ => rfl) (by norm_num)]; norm_num
      · rw [vk_eq (k := 1) (by simpa using e), if_pos]
        rw [← limbs.one, num_word (X := limbs) (fun _ _ => rfl) (by norm_num)]
    rw [e1, e2, hashK_salt fun l hl => salt_own (c := c) (k := 2) hl] at cl
    exact climbs_salt (fun l hl => salt_own hl) (fun i hi => (word_stated _).symm.trans
      (congrArg Fields.word (root_pub hi).symm)) cl
  · rw [show (middleOf tables c (stated σ)).pub.2 = publicAt c (stated σ) 2 from rfl, ← msg_own] at hm
    exact forces_salt (fun l hl => salt_own hl) (ho.2 m hm)
  · rw [List.nil_append]
    exact (own_words _ _).trans (congrArg _ (key_pub _ _).symm)

end Aggregate.Tree
