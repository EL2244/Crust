import Gyre.Band.Circuit.Statement
import Gyre.Circuit.Proof.Finish
/-! # The openings after the message are what the game with wide masks shows -/
noncomputable section
namespace Gyre.Band.Circuit
open Common Classical Finset Gyre.Circuit
variable {α : Type} {n : ℕ}

theorem sort_eq (B : Finset (Fin n)) : B.sort (· ≤ ·) = (List.finRange n).filter (· ∈ B) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm) (B.pairwise_sort _)
    (((List.pairwise_lt_finRange n).imp le_of_lt).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (B.sort_nodup _) ((List.nodup_finRange n).filter _)).2 fun a => ?_
  simp
theorem filterMap_band (B : Finset (Fin n)) (f : Fin n → α) :
    (List.ofFn fun i => if i ∈ B then some (f i) else none).filterMap id = (B.sort (· ≤ ·)).map f := by
  rw [sort_eq, List.ofFn_eq_map, List.filterMap_map]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => by_cases h : a ∈ B <;> simp [h, ← ih]
theorem map_getD_range (l : List Fq) {k : ℕ} (h : k = l.length) : (List.range k).map (l.getD · 0) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, h2]
theorem seen_list (l : List Fq) {k : ℕ} (h : k = l.length) (i : ℕ) : seen 0 0 k (l.getD · 0) i = l.getD i 0 := by
  rw [seen, shown_zero, map_getD_range l h]
theorem getD_idxOf {β : Type} [DecidableEq β] {I : List β} (f : β → Fq) {i : β} (h : i ∈ I) :
    (I.map f).getD (I.idxOf i) 0 = f i := by
  have := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
theorem map_nth (v : Fin n → Fq) : (List.range n).map (nth v) = List.ofFn v := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, nth_lt]
theorem ofNat_val {k : ℕ} [NeZero k] (hk : k ≤ q) (x : Fin k) : Fin.ofNat k ((x.val : Fq)).val = x := by
  rw [ZMod.val_natCast_of_lt (x.2.trans_le hk)]
  exact Fin.ext (Nat.mod_eq_of_lt x.2)

/-- What an attempt shows and gives on the draw δ. -/
def outcome (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (δ : Draw) : Shown × Option Sig :=
  let x := Online.scaled A δ.1 0 δ.2.2
  let w1 := Online.rounded d x δ.2.2
  let ct := take 48 (H (mu ++ w1Encode w1))
  let c := sampleInBall (H ct)
  let y := shown (image A s) c d (cover (w1, δ.1 + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)) δ.2.1) δ.2.1
  (y, signature A (image A s) ct c y)

/-- The rounds after the second opening. -/
def tail (A : Mat) (t d : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (v : Online.View) (m : Vec 5 Fq) (m' : Vec 6 Fq) :
    Circ Fq (Option Sig) :=
  let e := scale c (low t)
  let I := (bandZ v).sort (· ≤ ·); let J := (bandR d e v).sort (· ≤ ·)
  if I.length + J.length ≤ 120 then do
    let o ← opens 0 0 (I.length + J.length) ((I.map m ++ J.map m').getD · 0)
    let band : Opened := (fun i => if i ∈ I then some (.ofNat _ (o (I.idxOf i)).val) else none,
      fun k => if k ∈ J then some (.ofNat _ (o (I.length + J.idxOf k)).val) else none)
    if Accepts d e v band then
      let o ← opens 0 0 1280 (nth m)
      pure (signature A t ct c (v, some band, some fun i => .ofNat _ (o i).val))
    else pure none
  else pure none
attribute [local irreducible] Accepts bandZ bandR Finset.sort scale Gyre.Circuit.shown seen List.ofFn List.range in
theorem tail_run (A : Mat) (t d : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (v : Online.View) (m : Masks) :
    (tail A t d ct c v (fun i => (m.1 i).val) fun k => (m.2 k).val).run =
      ((openings d (shown t c d v m)).drop 2, signature A t ct c (shown t c d v m)) := by
  unfold tail shown opened openings
  simp only [length_sort]
  by_cases h : #(bandZ v) + #(bandR d (scale c (low t)) v) ≤ 120
  · have hl : #(bandZ v) + #(bandR d (scale c (low t)) v) = (((bandZ v).sort (· ≤ ·)).map (fun i => ((m.1 i).val : Fq)) ++
        ((bandR d (scale c (low t)) v).sort (· ≤ ·)).map fun k => ((m.2 k).val : Fq)).length := by simp
    rw [if_pos h, if_pos h, run_opens, shown_zero, map_getD_range _ hl]
    simp only [seen_list _ hl]
    have e1 : (fun i => if i ∈ (bandZ v).sort (· ≤ ·) then some (Fin.ofNat 32768 ((((bandZ v).sort (· ≤ ·)).map
        (fun i => ((m.1 i).val : Fq)) ++ ((bandR d (scale c (low t)) v).sort (· ≤ ·)).map fun k => ((m.2 k).val : Fq)).getD
          (((bandZ v).sort (· ≤ ·)).idxOf i) 0).val) else none) = fun i => if i ∈ bandZ v then some (m.1 i) else none := by
      funext i
      by_cases hi : i ∈ bandZ v
      · have hi' := (mem_sort (· ≤ ·)).2 hi
        rw [if_pos hi, if_pos hi', List.getD_append _ _ _ _ (by simpa using List.idxOf_lt_length_of_mem hi'),
          getD_idxOf _ hi', ofNat_val (by norm_num [q])]
      · rw [if_neg hi, if_neg (mt (mem_sort _).1 hi)]
    have e2 : (fun k => if k ∈ (bandR d (scale c (low t)) v).sort (· ≤ ·) then some (Fin.ofNat 8192 ((((bandZ v).sort (· ≤ ·)).map
        (fun i => ((m.1 i).val : Fq)) ++ ((bandR d (scale c (low t)) v).sort (· ≤ ·)).map fun k => ((m.2 k).val : Fq)).getD
          (#(bandZ v) + ((bandR d (scale c (low t)) v).sort (· ≤ ·)).idxOf k) 0).val) else none) =
        fun k => if k ∈ bandR d (scale c (low t)) v then some (m.2 k) else none := by
      funext k
      by_cases hk : k ∈ bandR d (scale c (low t)) v
      · have hk' := (mem_sort (· ≤ ·)).2 hk
        rw [if_pos hk, if_pos hk', List.getD_append_right _ _ _ _ (by simp), List.length_map, length_sort,
          Nat.add_sub_cancel_left, getD_idxOf _ hk', ofNat_val (by norm_num [q])]
      · rw [if_neg hk, if_neg (mt (mem_sort _).1 hk)]
    have e3 : (fun i : Fin (5 * 256) => Fin.ofNat 32768 (seen 0 0 1280 (nth fun i => ((m.1 i).val : Fq)) i).val) = m.1 := by
      funext i
      have := seen_plain (n := 0) (k := 1280) (i := i) (g := 0) (v := nth fun i => ((m.1 i).val : Fq)) i.2
      rw [zero_add] at this
      rw [this, nth_val, ofNat_val (by norm_num [q])]
    have e4 : (List.range 1280).map (nth fun i : Fin (5 * 256) => ((m.1 i).val : Fq)) = List.ofFn fun i => ((m.1 i).val : Fq) :=
      map_nth _
    rw [e1, e2, run_ite, run_opens, e3, shown_zero, e4]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.elim, filterMap_band, List.map_map, run_pure]
    split_ifs <;> rfl
  · rw [if_neg h, if_neg h]
    rw [if_neg (by rintro ⟨o, ho, -⟩; cases ho)]
    rfl

theorem openings_split (t d : Vec 6 Fq) (c : Fin 256 → ℤ) (v : Online.View) (m : Masks) (o : Option Sig) (w : Vec 6 (ZMod 16)) (h : w = v.1) :
    ((List.range 308).map (pack 5 16 fun k => (((w k + (d k).val - 1).val : ℕ) : Fq)) ::
      (List.ofFn v.2.1 ++ List.ofFn v.2.2) :: (openings d (shown t c d v m)).drop 2, o) = (openings d (shown t c d v m), o) := by
  subst h
  have two {β : Type} (a b : β) (l l' : List β) : a :: b :: ([a, b] ++ l ++ l').drop 2 = [a, b] ++ l ++ l' := rfl
  exact congrArg (·, o) (two ..)
attribute [local irreducible] sampleInBall take w1Encode scale Mat.app Gyre.Circuit.shown seen List.ofFn List.range Accepts bandZ bandR
  Finset.sort Circ.run signature opened in
theorem finish_run (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (δ : Draw) :
    (finish H A (image A s) (modq s.1) (δ.ready A d) mu).run =
      (openings d (outcome H A s d mu δ).1, (outcome H A s d mu δ).2) := by
  set x := Online.scaled A δ.1 0 δ.2.2 with hx
  set w1 := Online.rounded d x δ.2.2 with hw
  have he : (δ.ready A d).e - 1 = fun k => (((w1 k + (d k).val - 1).val : ℕ) : Fq) := by
    funext k; simp only [Draw.ready, Pi.sub_apply, Pi.one_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← hx, ← hw]
  have h1 : (fun k : Fin (6 * 256) => ((unpack 5 16 (seen 0 0 308 (pack 5 16 ((δ.ready A d).e - 1))) k : ℕ) : ZMod 16) + 1
      - ((δ.ready A d).d k).val) = w1 := by
    funext k
    rw [he, unpack_pack (by norm_num) (by norm_num) (by norm_num [q]) _ (fun k => ZMod.val_lt _) k (by omega),
      ZMod.natCast_zmod_val]
    show _ + 1 - ((d k).val : ZMod 16) = _
    ring
  have hs2 : ((fun k => image A s k • (1 : Fq)) - matAct A (modq s.1)) = modq s.2 := by
    funext k; simp [Common.image, matAct_eq]
  set c := sampleInBall (H (take 48 (H (mu ++ w1Encode w1)))) with hc
  set v := cover (w1, δ.1 + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)) δ.2.1 with hv
  have hp : (δ.ready A d).xi + 8 • scale c (modq s.1) + 8 • (δ.ready A d).m = v.2.1 := by
    funext i; simp [hv, cover, Draw.ready]
  have hp' : (δ.ready A d).x - 16 • scale c (modq s.2) + 16 • (δ.ready A d).m' = v.2.2 := by
    funext i; simp [hv, cover, Draw.ready, hx]
  have h2 : (fun i : Fin (5 * 256) => seen 0 0 2816 (fun i => if i < 1280 then nth v.2.1 i else nth v.2.2 (i - 1280)) i)
      = v.2.1 := by
    funext i
    have := seen_plain (n := 0) (k := 2816) (i := i) (g := 0)
      (v := fun i => if i < 1280 then nth v.2.1 i else nth v.2.2 (i - 1280)) (by omega)
    rw [zero_add] at this
    rw [this, if_pos i.2, nth_val]
  have h2' : (fun i : Fin (6 * 256) => seen 0 0 2816 (fun i => if i < 1280 then nth v.2.1 i else nth v.2.2 (i - 1280))
      (1280 + i)) = v.2.2 := by
    funext i
    have := seen_plain (n := 0) (k := 2816) (i := 1280 + i) (g := 0)
      (v := fun i => if i < 1280 then nth v.2.1 i else nth v.2.2 (i - 1280)) (by omega)
    rw [zero_add] at this
    rw [this, if_neg (by omega), Nat.add_sub_cancel_left, nth_val]
  have ht := shown_two (a := 5 * 256) (b := 6 * 256) 0 v.2.1 v.2.2
  have hr := tail_run A (image A s) d (take 48 (H (mu ++ w1Encode w1))) c v δ.2.1
  unfold finish
  rw [run_opens]
  simp only [h1, hs2, scaleAct_eq, ← hc, hp, hp']
  rw [run_opens, h2, h2', he, show Gyre.Circuit.shown 0 0 2816 (fun i => if i < 1280 then nth v.2.1 i else nth v.2.2 (i - 1280)) = _
    from ht, shown_zero]
  have whole (u : Online.View) (a) (h : a = u.1) : (a, u.2.1, u.2.2) = u := by subst h; rfl
  rw [whole v w1 rfl, show (δ.ready A d).d = d from rfl, show (δ.ready A d).m = fun i => ((δ.2.1.1 i).val : Fq) from rfl,
    show (δ.ready A d).m' = fun k => ((δ.2.1.2 k).val : Fq) from rfl]
  simp only [tail] at hr
  rw [hr, show outcome H A s d mu δ = (shown (image A s) c d v δ.2.1, signature A (image A s) (take 48 (H (mu ++ w1Encode w1))) c
    (shown (image A s) c d v δ.2.1)) from rfl]
  exact openings_split _ _ _ _ _ _ w1 rfl

theorem unif_draw (f : Draw → PMF α) : (unif Draw).bind f = (unif Masks).bind fun m =>
    (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun u => f (xi, m, u) := by
  rw [Ladder.unif_prod, Ladder.unif_prod (α := Masks)]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
attribute [local irreducible] shown signature sampleInBall take w1Encode scale Mat.app in
theorem attempt_law (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    LowerBounds.Exact.law (attempt (LowerBounds.Exact.fixedHash H) A s d mu) = (unif Draw).map (outcome H A s d mu) := by
  rw [PMF.map, unif_draw]
  simp only [attempt, Online.view, Online.law_bind, Online.law_sample, Online.challengeOf_fixed, Online.law_pure,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rfl
theorem finishes : Finishes := fun H A s d mu => by
  have h := Online.law_map (fun x : Shown × Option Sig => (openings d x.1, x.2))
    (attempt (LowerBounds.Exact.fixedHash H) A s d mu)
  rw [attempt_law, PMF.map_comp] at h
  refine Eq.trans ?_ h.symm
  exact congrArg (PMF.map · (unif Draw)) (funext fun δ => finish_run H A s d mu δ)
end Gyre.Band.Circuit
