import Model.SR.LocalA0
set_option linter.unusedSectionVars false
namespace E2E.SR
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
attribute [local irreducible] keygen keygenShape
variable {R : Par} {i : Id}

section
variable {u v : View}
theorem SEq.p (hs : SEq R i u.s v.s) : ∀ l a b, Used R i l a b → u.s.p l a b = v.s.p l a b := fun l a b h => (hs l a b h).1
theorem SEq.q (hs : SEq R i u.s v.s) : ∀ l a b, Used R i l a b → u.s.q l a b = v.s.q l a b := fun l a b h => (hs l a b h).2
theorem shP_congr (ok : R.Ok) (hs : SEq R i u.s v.s) (tr : List Reply) : R.shP u i tr = R.shP v i tr := by
  funext x; cases x <;> exact share_congr ok hs.p _ _ _
theorem shQ_congr (ok : R.Ok) (hs : SEq R i u.s v.s) (tr : List Reply) : R.shQ u i tr = R.shQ v i tr := by
  funext x; cases x <;> exact share_congr ok hs.q _ _ _
theorem dealMsg_congr (ok : R.Ok) (hs : SEq R i u.s v.s) : R.dealMsg u i = R.dealMsg v i := by
  unfold Par.dealMsg; simp only [piece_congr ok hs.p, piece_congr ok hs.q]
theorem draw_ltL (R : Par) (cs : List Common) : ∀ c ∈ (R.draw cs).1, c < 2 * R.K := by
  unfold Par.draw
  split
  · split
    · rename_i h; exact h.2.2.1
    · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
theorem rounding_congr (hs : SEq R i u.s v.s) (hi : i ∈ R.D) (hb : ∀ c, c < 2 * R.K → u.blk c = v.blk c) (s : Val → FP)
    (w : Val → Fq) : R.rounding u i s w = R.rounding v i s w := by
  unfold Par.rounding tab
  refine List.map_congr_left fun n hn => ?_
  have hn := List.mem_range.1 hn
  unfold Par.rounded Par.addShare Par.dither
  rw [padD hs.p hi round_pad, padD hs.q hi round_pad, hb (n / 3840) (by omega)]

theorem pairs_plain (p : ¬ R.pk) : nPairs R = 2 * R.K := if_neg p
theorem pairs_pk (p : R.pk) : nPairs R = R.task.Kc := if_pos p
theorem pDraw_ltL (R : Par) (cs : List Common) : ∀ c ∈ (R.pDraw cs).1, c < R.task.Kc := by
  unfold Par.pDraw
  split
  · split
    · rename_i h; exact h.2.2.1
    · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
theorem audOf_lt (R : Par) (cs : List Common) : ∀ c ∈ audOf R cs, c < nPairs R := by
  unfold audOf nPairs
  split
  · exact pDraw_ltL R cs
  · exact draw_ltL R cs
section
attribute [local irreducible] Par.task Packed.Real.at'
variable (p : R.pk) (hs : SEq R i u.s v.s)
include p hs
theorem outP_pk {j : Id} (hj : j ∈ R.places) (ne : j ≠ i) {l : Lab} (hl : l ∈ laneLabels) :
    u.s.p l i j = v.s.p l i j ∧ u.s.q l i j = v.s.q l i j ∧ u.s.p l j i = v.s.p l j i ∧ u.s.q l j i = v.s.q l j i :=
  have m := partner_pkL p hj ne
  ⟨lane_out hs.p m hl, lane_out hs.q m hl, lane_in hs.p m hl, lane_in hs.q m hl⟩
theorem strms_out : (∀ a, ∀ j ∈ (R.lay []).X.G a, j ≠ i → (R.strms u).1 a i j = (R.strms v).1 a i j) ∧
    (∀ d, ∀ j ∈ (R.lay []).X.S, j ≠ i → (R.strms u).2 d i j = (R.strms v).2 d i j) ∧
    ∀ d, ∀ j ∈ (R.lay []).X.S, j ≠ i → (R.strms u).2 d j i = (R.strms v).2 d j i := by
  refine ⟨fun a j hj ne => ?_, fun d j hj ne => ?_, fun d j hj ne => ?_⟩
  · cases a with
    | inl x => exact congrFun (outP_pk p hs hj ne (point_lane false)).1 _
    | inr x => exact congrFun (outP_pk p hs (List.take_subset _ _ hj) ne (point_lane true)).1 _
  · exact congrFun (outP_pk p hs hj ne (deal_lane false)).1 _
  · exact congrFun (outP_pk p hs hj ne (deal_lane false)).2.2.1 _
theorem pDeal_congr : R.pDeal u i = R.pDeal v i := by
  have sub : ∀ j ∈ R.S, j ∈ R.places := fun j h => List.mem_append_left _ h
  unfold Par.pDeal
  simp only [offs_congrL (strms_out p hs).1 (strms_out p hs).2.1]
  rw [corrs_congr (st' := v.s.p (.point false)) fun j hj ne => (outP_pk p hs hj ne (point_lane false)).1,
    corrs_congr (G := R.S) (st' := v.s.p (.point true)) fun j hj ne => (outP_pk p hs (sub j hj) ne (point_lane true)).1,
    corrs_congr (G := R.S) (st' := v.s.q (.point true)) fun j hj ne => (outP_pk p hs (sub j hj) ne (point_lane true)).2.1]
theorem onS_congr (tr : List Reply) : R.onS u i tr = R.onS v i tr := by
  funext n; unfold Par.onS; dsimp only; split
  · exact pshare_congr (fun j hj ne => (outP_pk p hs hj ne (point_lane false)).1)
      (fun j hj ne => (outP_pk p hs hj ne (point_lane false)).2.2.1) _ _
  · rfl
theorem onW_congr (tr : List Reply) : R.onW u i tr = R.onW v i tr := by
  funext n; unfold Par.onW; dsimp only; split
  · exact pshare_congr (fun j hj ne => (outP_pk p hs (List.mem_append_left _ hj) ne (point_lane true)).1)
      (fun j hj ne => (outP_pk p hs hj ne (point_lane true)).2.2.1) _ _
  · rfl
theorem onQ_congr (tr : List Reply) : R.onQ u i tr = R.onQ v i tr := funext fun _ =>
  pshare_congr (fun j hj ne => (outP_pk p hs (List.mem_append_left _ hj) ne (point_lane true)).2.1)
    (fun j hj ne => (outP_pk p hs hj ne (point_lane true)).2.2.2) _ _
theorem zAt_congr : R.zAt u i = R.zAt v i := funext fun _ =>
  zsh_congrL (strms_out p hs).1 (strms_out p hs).2.1 (strms_out p hs).2.2 _ _
theorem padAll (r : Nat) (x : List FP) : addPad u.s.p (.show r) R.places i x = addPad v.s.p (.show r) R.places i x := by
  unfold addPad
  simp only [pad_congr (st := u.s.p) (st' := v.s.p) (l := .show r) (G := R.places) (i := i)
    fun j hj ne => hs.p _ _ _ (.inl ⟨j, partner_pkL p hj ne, .inr ⟨show_pad r, rfl, rfl⟩⟩)]
theorem sendP_congr (tr : List Reply) (hb : tr ≠ [] → BEq R i u v) : R.sendP u i tr = R.sendP v i tr := by
  have gv : R.gives u i tr = R.gives v i tr := by unfold Par.gives; rw [onS_congr p hs, zAt_congr p hs]
  have xs : R.xsP u i tr = R.xsP v i tr := by funext x; cases x <;> simp only [Par.xsP, onW_congr p hs]
  unfold Par.sendP
  simp only [pDeal_congr p hs, onS_congr p hs, onW_congr p hs, onQ_congr p hs, gv, xs, padAll p hs]
  by_cases ht : tr = []
  · subst ht; simp only [List.length_nil, if_true]
  by_cases hD : i ∈ R.D
  · have b := (hb ht).2 p.1 hD
    rw [pairs_pk p] at b
    have pd : ∀ x, addPad u.s.p (.show 7) R.D i x = addPad v.s.p (.show 7) R.D i x := fun x => addPadD hs.p hD (show_pad 7) x
    have se : ∀ cs, (R.pDraw cs).1.map u.blk = (R.pDraw cs).1.map v.blk := fun cs =>
      List.map_congr_left fun c hc => b c (pDraw_ltL R cs c hc)
    have rd : ∀ (s : Val → FP) (w : Nat → Fq), (tab (3840 * R.task.Kc) fun n =>
        R.rounded u i s n - R.wt ptQ i * w n + padAt u.s.q .round R.D i n) =
        tab (3840 * R.task.Kc) fun n => R.rounded v i s n - R.wt ptQ i * w n + padAt v.s.q .round R.D i n := fun s w => by
      unfold tab
      refine List.map_congr_left fun n hn => ?_
      have hn := List.mem_range.1 hn
      unfold Par.rounded Par.addShare Par.dither
      rw [padD hs.p hD round_pad, padD hs.q hD round_pad, b (n / 3840) (by omega)]
    simp only [pd, se, rd]
  · simp only [hD, if_false, and_false, not_false_eq_true, if_true]
end

theorem sendKB_congr (ok : R.Ok) (p : ¬ R.pk) (hs : SEq R i u.s v.s) (tr : List Reply) (hb : R.kind = .batch → tr ≠ [] → BEq R i u v) :
    R.sendKB u i tr = R.sendKB v i tr := by
  unfold Par.sendKB
  simp only [shP_congr ok hs, shQ_congr ok hs, dealMsg_congr ok hs]
  by_cases ht : tr = []
  · subst ht; simp only [List.length_nil, if_true]
  by_cases hD : i ∈ R.D
  · have pd : ∀ r x, addPad u.s.p (.show r) R.D i x = addPad v.s.p (.show r) R.D i x := fun r x => addPadD hs.p hD (show_pad r) x
    have rv : ∀ cs s, R.reveal u i cs s = R.reveal v i cs s := fun cs s => pd _ _
    simp only [pd, rv]
    by_cases hk : R.kind = .batch
    · have b := (hb hk ht).2 hk hD
      rw [pairs_plain p] at b
      have se : ∀ cs, (R.draw cs).1.map u.blk = (R.draw cs).1.map v.blk := fun cs =>
        List.map_congr_left fun c hc => b c (draw_ltL R cs c hc)
      simp only [rounding_congr hs hD b, se]
    · simp only [hk, if_false, false_and]
  · simp only [hD, if_false, and_false, not_false_eq_true, if_true]
theorem sendR_congr (ok : R.Ok) (hk : R.kind = .reshare) (hs : SEq R i u.s v.s) (key : Vec) (tr : List Reply) :
    R.sendR u key i tr = R.sendR v key i tr := by
  unfold Par.sendR
  simp only [shP_congr ok hs, shQ_congr ok hs, dealMsg_congr ok hs]
  by_cases hS : i ∈ R.S
  · have hD : i ∈ R.D := by unfold Par.D; rw [if_pos hk]; exact hS
    simp only [part_congr ok hs.p hD, part_congr ok hs.q hD, addPadS hs.p hS, addPadS hs.q hS]
  · simp only [hS, if_false, not_false_eq_true, if_true]
theorem send_congr (ok : R.Ok) (_hi : i ∈ R.places) (hs : SEq R i u.s v.s) (key : Vec) (tr : List Reply)
    (hb : R.kind = .batch → tr ≠ [] → BEq R i u v) : R.send u key i tr = R.send v key i tr := by
  unfold Par.send
  split
  · rename_i hk; exact sendR_congr ok hk hs key tr
  · split
    · rename_i p; exact sendP_congr p hs tr (hb p.1)
    · rename_i p; exact sendKB_congr ok p hs tr hb
theorem priv_congr (hS : R.kind = .batch → i ∈ R.S) (hs : SEq R i u.s v.s) : R.priv u i = R.priv v i := by
  have e : (R.priv u i).p = (R.priv v i).p := funext fun n => by
    by_cases g : R.kind = .batch
    case neg => simp only [Par.priv, g, if_false]
    have H : ∀ j ∈ R.S, j ≠ i → u.s.p .late (lo i j) (hi i j) = v.s.p .late (lo i j) (hi i j) := fun j hj ne =>
      hs.p _ _ _ (.inr ⟨rfl, hS g, j, hj, ne, rfl, rfl⟩)
    have k : ∀ n, keyAmong u.s.p R.S i n = keyAmong v.s.p R.S i n := fun n => MM.lsum_congr fun j hj => by
      by_cases a : i < j
      · have e := H j hj (fun e => by subst e; exact Nat.lt_irrefl _ a)
        simp only [lo, hi, a, if_true] at e ⊢; rw [e]
      · by_cases b : j < i
        · have e := H j hj (fun e => by subst e; exact Nat.lt_irrefl _ b)
          simp only [lo, hi, a, b, if_true, if_false] at e ⊢; rw [e]
        · simp only [a, b, if_false]
    have r : ∀ j p e, j ∈ R.S → j ≠ i → rowAt u.s.p i j p e = rowAt v.s.p i j p e ∧ rowAt u.s.p j i p e = rowAt v.s.p j i p e :=
      fun j p e hj ne => by
      have q := H j hj ne
      by_cases a : i < j
      · have b : ¬ j < i := Nat.lt_asymm a
        simp only [lo, hi, rowAt, a, b, if_true, if_false] at q ⊢; rw [q]; exact ⟨rfl, rfl⟩
      · have b : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt a) fun e => ne (Fin.ext e)
        simp only [lo, hi, rowAt, a, b, if_true, if_false] at q ⊢; rw [q]; exact ⟨rfl, rfl⟩
    simp only [Par.priv, g, if_true, privAt, k]
    refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun q => ?_) fun _ => rfl
    rw [(r _ _ _ q.2.1 q.2.2).1, (r _ _ _ q.2.1 q.2.2).2]
  exact congrArg (fun p => (⟨p, fun _ => 0⟩ : Sec)) e
theorem out_congr (ok : R.Ok) (hS : R.kind = .batch → i ∈ R.S) (hs : SEq R i u.s v.s) (tr : List Reply) : R.out u i tr = R.out v i tr := by
  unfold Par.out; rw [shP_congr ok hs, shQ_congr ok hs, priv_congr hS hs]
  by_cases p : R.pk
  · rw [onW_congr p hs, onQ_congr p hs]
  · have nb : R.kind ≠ .batch := fun k => p ⟨k, (ok.K_ok k).2⟩
    cases h : R.kind <;> first | exact absurd h nb | rfl
theorem conv_congr (ok : R.Ok) (hi : i ∈ R.places) (hs : SEq R i u.s v.s) (hb : BEq R i u v) (o : Sec) :
    R.conv u i o = R.conv v i o := by
  unfold Par.conv
  split
  · rename_i hk
    have nb : R.kind ≠ .batch := by rw [hk]; decide
    have hS : i ∈ R.S := by
      unfold Par.places at hi; rwa [ok.N_nil (by rw [hk]; decide) (fun p => nb p.1), List.append_nil] at hi
    have wd : Par.wide u = Par.wide v := by funext n; unfold Par.wide; rw [hb.1 hk]
    rw [addPadS hs.p hS, addPadS hs.q hS, wd]
  · rfl

theorem pairs_le (ok : R.Ok) (hk : R.kind = .batch) : nPairs R ≤ 64 := by
  have kk := ok.K_ok hk
  have k32 : R.K ≤ 32 := by have := kk.1; omega
  unfold nPairs; split
  · unfold Par.task; split
    · show 4 * (R.K / 4) + max 4 (4 * (R.K / 4) / 4) ≤ 64
      omega
    · decide
  · omega
theorem k_batchL (hk : R.kind = .batch) : R.k = 9 ∨ R.k = 10 := by
  unfold Par.k; split
  · exact .inr rfl
  · left; unfold Par.lens; rw [if_pos hk]; rfl
theorem hon_ne (ok : R.Ok) : R.hon R.S ≠ [] := fun e => by
  have := (nodup_of_ltL ok.S_sorted).length_le_of_subset (l₂ := R.cOld) fun j hj => by
    have c : R.C j = true := by
      have := List.filter_eq_nil_iff.1 e j hj; simpa using this
    exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, by simpa using ok.S_old j hj⟩, c⟩
  have := ok.S_len; have := ok.S_cor; omega
def WShape (k : Kind) (r : Nat) (wd : Word) : Prop :=
  k = .batch → (r = 0 → ∃ b, wd = .salt b) ∧ (r = 1 → ∃ b a rw, wd = .draw b a rw)
theorem form_shape {r : Nat} {x : Reply} (h : R.Form i r x) : WShape R.kind r x.com.word := fun k => by
  unfold Par.Form at h
  split at h
  · have := h.2.1
    constructor <;> rintro rfl <;> cases e : x.com.word <;> rw [e] at this <;> simp [Par.WordP] at this ⊢
  · have := h.2.1
    constructor <;> rintro rfl <;> cases e : x.com.word <;> rw [e] at this <;> simp [Par.WordOk, k] at this ⊢

theorem lohiL (i j : Id) : (lo i j = i ∧ hi i j = j) ∨ (lo i j = j ∧ hi i j = i) := by
  unfold lo hi; split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
theorem Used.ends {l : Lab} {a b : Id} (h : Used R i l a b) : ∃ j, j ≠ i ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
  rcases h with ⟨j, hj, ⟨_, e⟩ | ⟨_, rfl, rfl⟩⟩ | ⟨_, _, j, _, ne, rfl, rfl⟩
  · exact ⟨j, partner_neL hj, e⟩
  · exact ⟨j, partner_neL hj, lohiL i j⟩
  · exact ⟨j, ne, lohiL i j⟩
theorem mix_alone {F : Type} [Field F] (lk : Id → Bool) {al : Id → Alt} (t : Ix → F) (kn : Lab → Id → Id → Nat → F) {l : Lab} {a b : Id}
    (h : Used R i l a b) : mix (alone R i).C lk al i t kn l a b = kn l a b := by
  obtain ⟨j, ne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.ends <;> funext n <;> simp [mix, alone, ne]
theorem view_alone (ω : Om) (J : Join) : SEq R i (view (alone R i).C ω i J).s J.known := fun _ _ _ h =>
  ⟨mix_alone _ _ _ h, mix_alone _ _ _ h⟩

/-- The messages of a batch read no late stream. -/
theorem send_early (ok : R.Ok) (hk : R.kind = .batch) (hs : ∀ l a b, l ≠ .late → Used R i l a b → u.s.p l a b = v.s.p l a b ∧ u.s.q l a b = v.s.q l a b)
    (hb : u.blk = v.blk) (key key' : Vec) (tr : List Reply) : R.send u key i tr = R.send v key' i tr := by
  let w : View := ⟨⟨fun l => if l = .late then v.s.p l else u.s.p l, fun l => if l = .late then v.s.q l else u.s.q l⟩, u.blk⟩
  have e : SEq R i w.s v.s := fun l a b h => by
    by_cases q : l = .late
    · simp only [w, q, if_true, and_self]
    · simp only [w, q, if_false]; exact hs l a b q h
  have sh : ∀ r, Lab.show r ≠ .late := fun r q => by
    have := congrArg Fin.val (Sum.inr.inj q); have : r % 32 = 33 := this; omega
  have n1 : ∀ k, Lab.point k ≠ .late := fun _ => nofun
  have n2 : ∀ k, Lab.deal k ≠ .late := fun _ => nofun
  have wp : ∀ l, l ≠ .late → w.s.p l = u.s.p l := fun l h => if_neg h
  have wq : ∀ l, l ≠ .late → w.s.q l = u.s.q l := fun l h => if_neg h
  have p1 : ∀ k, w.s.p (.point k) = u.s.p (.point k) := fun k => wp _ (n1 k)
  have p2 : ∀ k, w.s.p (.deal k) = u.s.p (.deal k) := fun k => wp _ (n2 k)
  have p3 : ∀ r, w.s.p (.show r) = u.s.p (.show r) := fun r => wp _ (sh r)
  have p4 : w.s.p .round = u.s.p .round := wp _ (by decide)
  have q1 : ∀ k, w.s.q (.point k) = u.s.q (.point k) := fun k => wq _ (n1 k)
  have q2 : ∀ k, w.s.q (.deal k) = u.s.q (.deal k) := fun k => wq _ (n2 k)
  have q4 : w.s.q .round = u.s.q .round := wq _ (by decide)
  have bl : w.blk = u.blk := rfl
  have be : BEq R i w v := ⟨fun _ => congrFun hb 0, fun _ _ c _ => congrFun hb c⟩
  clear_value w
  have a1 : R.shP w = R.shP u := by funext i tr x; cases x <;> simp only [Par.shP, Par.share, Par.dpoly, p1, p2]
  have a2 : R.shQ w = R.shQ u := by funext i tr x; cases x <;> simp only [Par.shQ, Par.share, Par.dpoly, q1, q2]
  have a3 : R.dealMsg w = R.dealMsg u := by funext i; simp only [Par.dealMsg, Par.piece, Par.dpoly, p1, p2, q1, q2]
  have a4 : R.strms w = R.strms u := by simp only [Par.strms, p1, p2]
  have a5 : R.pDeal w = R.pDeal u := by funext i; simp only [Par.pDeal, p1, q1, a4]
  have a6 : R.onS w = R.onS u := by funext i tr n; simp only [Par.onS, p1]
  have a7 : R.onW w = R.onW u := by funext i tr n; simp only [Par.onW, p1]
  have a8 : R.onQ w = R.onQ u := by funext i tr n; simp only [Par.onQ, q1]
  have a9 : R.xsP w = R.xsP u := by funext i tr x; cases x <;> simp only [Par.xsP, a7]
  have b1 : R.rounded w = R.rounded u := by funext i s n; simp only [Par.rounded, Par.dither, Par.addShare, padAt, p4, bl]
  have nr : ¬ R.kind = .reshare := by rw [hk]; decide
  unfold Par.send; rw [if_neg nr, if_neg nr]
  split
  · rename_i p
    rw [← sendP_congr p e tr fun _ => be]
    simp only [Par.sendP, Par.gives, Par.zAt, addPad, padAt, a4, a5, a6, a7, a8, a9, b1, p3, q4, bl]
  · rename_i p
    rw [← sendKB_congr ok p e tr fun _ _ => be]
    simp only [Par.sendKB, Par.reveal, Par.rounding, addPad, padAt, a1, a2, a3, b1, p3, q4, bl]
theorem send_seeds (key : Vec) (tr : List Reply) : (R.send v key i tr).seeds = [] ∨
    (R.kind = .batch ∧ i ∈ R.D ∧ tr.length = 2 ∧ (R.send v key i tr).seeds = (audOf R (tr.map (·.com))).map v.blk ∧
      ∀ c ∈ audOf R (tr.map (·.com)), c < nPairs R) := by
  unfold Par.send
  split
  · left; unfold Par.sendR; dsimp only; repeat' split
    all_goals rfl
  by_cases p : R.pk
  · rw [if_pos p]; unfold Par.sendP; dsimp only
    split
    · exact .inl rfl
    split
    · dsimp only
      by_cases c : tr.length = 2 ∧ i ∈ R.D
      · exact .inr ⟨p.1, c.2, c.1, (if_pos c).trans (by unfold audOf; rw [if_pos p]), audOf_lt R _⟩
      · exact .inl (if_neg c)
    · left; repeat' split
      all_goals rfl
  · rw [if_neg p]; unfold Par.sendKB; dsimp only
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    split
    · dsimp only
      by_cases c : R.kind = .batch ∧ tr.length = 2 ∧ i ∈ R.D
      · exact .inr ⟨c.1, c.2.2, c.2.1, (if_pos c).trans (by unfold audOf; rw [if_neg p]), audOf_lt R _⟩
      · exact .inl (if_neg c)
    · left; repeat' split
      all_goals rfl
end

end E2E.SR
