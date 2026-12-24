import Extraction.Draws
/-! Step (5): the simulator's requests meet what the analysis asks. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
def valOf (w : W) (u : Blk → Y) (i : Option W) : Val S.cl Y i := fun p =>
  if h : ∃ j, S.bits (S.Z.blk j w) = p.1 then u h.choose - S.Z.o (S.Z.blk h.choose w) else 0
lemma valOf_blk {w} (r : S.Z.M.Round w) (u i j h) : S.valOf w u i ⟨S.bits (S.Z.blk j w), h⟩ = u j - S.Z.o (S.Z.blk j w) := by
  have x : ∃ j', S.bits (S.Z.blk j' w) = S.bits (S.Z.blk j w) := ⟨j, rfl⟩
  rw [valOf, dif_pos x, S.Z.blk_inj w r (S.bits.injective x.choose_spec)]
lemma val_ext {w} (r : S.Z.M.Round w) (n : ¬ S.App w) {v v' : Val S.cl Y (some w)}
    (h : ∀ j, v ⟨_, S.cl_blk r n j⟩ = v' ⟨_, S.cl_blk r n j⟩) : v = v' := funext fun p => by
  obtain ⟨j, rfl⟩ := (S.blkEquiv r n).surjective p
  exact h j
lemma val_head {w} (r : S.Z.M.Round w) (n : ¬ S.App w) (u) : S.Z.o w + S.val (S.valOf w u (some w)) w = u S.i0 := by
  have := S.valOf_blk r u _ S.i0 (S.cl_blk r n _)
  have h := S.cl_blk r n S.i0
  simp only [S.blk0 w r] at this h
  rw [val, dif_pos h, this, add_sub_cancel]
lemma valOf_upd {w} (r : S.Z.M.Round w) (n : ¬ S.App w) (l : S.Live w) (u y) :
    S.valOf w (Function.update u S.i0 (S.Z.o w + y)) (some w) = Function.update (S.valOf w u (some w)) ⟨_, l⟩ y :=
  S.val_ext r n fun j => by
    rw [S.valOf_blk r]
    by_cases c : j = S.i0
    · subst c; simp only [S.blk0 w r, Function.update_self, add_sub_cancel_left]
    · rw [Function.update_of_ne c, Function.update_of_ne fun e => c (S.Z.blk_inj w r
        ((S.bits.injective (congrArg Subtype.val e)).trans (S.blk0 w r).symm)), S.valOf_blk r]
variable {S} {κ : ℕ} {Non : Type} [Fintype Non] [Nonempty Non] (nn : Non → Dig) (a : S.Ask κ) (lg : Finset W)
  {ω : Non × (Fin κ → Blk → Y)} {η : ℝ}
omit [Fintype Non] [Nonempty Non] in
lemma Ask.at_inj {k j : Fin κ} (hk : k.1 < a.len) (hj : j.1 < a.len) (e : a.at nn ω k = a.at nn ω j) : k = j := (a.inj _ _ _ _ hk hj e).1
omit [Fintype Non] [Nonempty Non] in
lemma Ask.at_round (k) : S.Z.M.Round (a.at nn ω k) ∧ ¬ S.App (a.at nn ω k) := a.round _ _
omit [Nonempty Non] in
lemma Ask.y_eq {k : Fin κ} (hk : k.1 < a.len) : (a.req nn lg).y ω (some (a.at nn ω k)) = S.valOf (a.at nn ω k) (ω.2 k) _ :=
  S.val_ext (a.at_round nn k).1 (a.at_round nn k).2 fun j => by
    have x : ∃ x : Fin κ × Blk, x.1.1 < a.len ∧ S.bits (S.Z.blk x.2 (a.at nn ω x.1)) = S.bits (S.Z.blk j (a.at nn ω k)) := ⟨(k, j), hk, rfl⟩
    rw [S.valOf_blk (a.at_round nn k).1]
    refine (dif_pos x).trans ?_
    obtain ⟨b, c⟩ := x.choose_spec
    generalize x.choose = z at b c
    obtain ⟨k', j'⟩ := z
    have c := S.bits.injective c
    have := congrArg S.Z.hd c
    rw [S.Z.hd_blk _ _ (a.at_round nn _).1, S.Z.hd_blk _ _ (a.at_round nn _).1] at this
    obtain rfl := a.at_inj nn b hk this
    obtain rfl := S.Z.blk_inj _ (a.at_round nn k').1 c
    rfl
omit [Fintype Non] [Nonempty Non] in
lemma Ask.at_redo {k j : Fin κ} (h : j ≤ k) (i y) : a.at nn (redo k i ω y) j = a.at nn ω j := by
  unfold Ask.at
  cases e : a.prev j with
  | none => rfl
  | some l => simp [redo, ((a.chain j l e).1.trans_le h).ne]
/-- the database after the first k cells -/
def Ask.upto (ω : Non × (Fin κ → Blk → Y)) (D : DB S.cl Y) : ℕ → DB S.cl Y
  | 0 => D
  | k + 1 => if h : k < κ then Function.update (upto ω D k) (some (a.at nn ω ⟨k, h⟩)) (some (S.valOf (a.at nn ω ⟨k, h⟩) (ω.2 ⟨k, h⟩) _))
      else upto ω D k
omit [Fintype Non] [Nonempty Non] in
lemma Ask.upto_redo {k : Fin κ} (i y D) : ∀ j ≤ k.1, a.upto nn (redo k i ω y) D j = a.upto nn ω D j
  | 0, _ => rfl
  | j + 1, h => by
    have l : j < κ := by omega
    have n : (⟨j, l⟩ : Fin κ) ≠ k := fun e => by have := congrArg Fin.val e; simp at this; omega
    have : (redo k i ω y).2 ⟨j, l⟩ = ω.2 ⟨j, l⟩ := Function.update_of_ne n _ _
    simp only [Ask.upto, dif_pos l, this]
    rw [upto_redo i y D j (by omega), a.at_redo nn (show (⟨j, l⟩ : Fin κ) ≤ k from by show j ≤ k.1; omega)]
omit [Nonempty Non] in
lemma Ask.upto_eq (D) : ∀ j ≤ a.len, ∀ i, a.upto nn ω D j i =
    if ∃ k : Fin κ, k.1 < j ∧ i = some (a.at nn ω k) then some ((a.req nn lg).y ω i) else D i
  | 0, _, i => by simp [Ask.upto]
  | j + 1, h, i => by
    have ih := upto_eq D j (by omega) i
    unfold Ask.upto
    by_cases l : j < κ
    · rw [dif_pos l]
      by_cases c : i = some (a.at nn ω ⟨j, l⟩)
      · subst c
        rw [Function.update_self, if_pos ⟨⟨j, l⟩, by simp, rfl⟩, a.y_eq nn lg (k := ⟨j, l⟩) h]
      · rw [Function.update_of_ne c, ih]
        refine if_congr (exists_congr fun k => and_congr_left fun e => ⟨fun b => by omega, fun b => ?_⟩) rfl rfl
        exact lt_of_le_of_ne (by omega) fun d => c (by rw [e]; congr; exact Fin.ext d)
    · rw [dif_neg l, ih]
      exact if_congr (exists_congr fun k => and_congr_left fun e => ⟨fun b => by omega, fun b => by omega⟩) rfl rfl
omit [Nonempty Non] in
lemma Ask.mem_X {i} : i ∈ (a.req nn lg).X ω ↔ ∃ k : Fin κ, k.1 < a.len ∧ i = some (a.at nn ω k) := by
  simp only [Ask.req, Ask.heads, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨by rintro ⟨_, ⟨k, b, rfl⟩, rfl⟩; exact ⟨k, b, rfl⟩, by rintro ⟨k, b, rfl⟩; exact ⟨_, ⟨k, b, rfl⟩, rfl⟩⟩
omit [Nonempty Non] in
lemma Ask.put_eq (D) : (a.req nn lg).put ω D = a.upto nn ω D a.len := funext fun i => by
  rw [a.upto_eq nn lg D _ le_rfl, Req.put]; exact if_congr (a.mem_X nn lg) rfl rfl
omit [Nonempty Non] in
/-- a change between D and the final database happens at some cell, which was empty -/
lemma Ask.change {D} (h : ∀ i ∈ (a.req nn lg).X ω, D i = none) (G : DB S.cl Y → Prop) (h0 : ¬ G D) (h1 : G ((a.req nn lg).put ω D)) :
    ∃ k ∈ univ.filter fun k : Fin κ => k.1 < a.len, a.upto nn ω D k (some (a.at nn ω k)) = none ∧ ¬ G (a.upto nn ω D k) ∧
      G (Function.update (a.upto nn ω D k) (some (a.at nn ω k)) (some (S.valOf (a.at nn ω k) (ω.2 k) _))) := by
  rw [a.put_eq] at h1
  obtain ⟨j, l, b, c⟩ := first_time (A := fun j => G (a.upto nn ω D j)) h0 h1
  by_cases x : j < κ
  · refine ⟨⟨j, x⟩, by simpa using l, ?_, c, by simpa only [Ask.upto, dif_pos x] using b⟩
    rw [a.upto_eq nn lg D j l.le, if_neg, h _ ((a.mem_X nn lg).2 ⟨_, l, rfl⟩)]
    rintro ⟨k, d, e⟩
    have := congrArg Fin.val (a.at_inj nn (k := ⟨j, x⟩) l (d.trans l) (Option.some.inj e))
    simp at this; omega
  · exact absurd (by simpa only [Ask.upto, dif_neg x] using b) c
lemma Ask.fresh (k : Fin κ) (D) (E : DB S.cl Y → ∀ w, Val S.cl Y (some w) → Prop) {e : ℝ}
    (h : ∀ ω (l : S.Live (a.at nn ω k)) v r, P (fun y => S.Z.O.kap (S.Z.o (a.at nn ω k) + y) = r ∧
      E (a.upto nn ω D k) _ (Function.update v ⟨_, l⟩ y)) ≤ e * P (fun y => S.Z.O.kap (S.Z.o (a.at nn ω k) + y) = r)) :
    (a.req nn lg).pr (fun ω => E (a.upto nn ω D k) (a.at nn ω k) (S.valOf (a.at nn ω k) (ω.2 k) _)) ≤ e := by
  refine a.resample nn lg k S.i0 _ fun ω => ?_
  obtain ⟨r, n⟩ := a.at_round nn (ω := ω) k
  have l : S.Live (a.at nn ω k) := live n (S.Z.round_hd _ r)
  rw [← P_equiv (Equiv.addLeft (S.Z.o (a.at nn ω k))), ← P_equiv (Equiv.addLeft (S.Z.o (a.at nn ω k))) fun y => S.Z.O.kap y = _]
  refine (P_mono fun y b => ⟨b.1, ?_⟩).trans (h ω l (S.valOf (a.at nn ω k) (ω.2 k) _) _)
  have := b.2
  rw [a.upto_redo nn _ _ _ _ le_rfl, a.at_redo nn le_rfl] at this
  rw [← S.valOf_upd r n l]
  simpa [redo] using this
variable [Fintype W] [Fintype Cu] [Fintype (Φ →ₗ[F] Y)]
omit [Fintype Cu] [Fintype (Φ →ₗ[F] Y)] [Fintype W] in
lemma opt_coin (η0 : 0 ≤ η) (hη : S.Z.Eta η) {I : Type} (s : Finset I) (g : I → Option Dig) (r) (o : Y) :
    P (fun y => S.Z.O.kap (o + y) = r ∧ ∃ x ∈ s, g x = some (S.Z.M.τ (o + y))) ≤ #s * η * P (fun y => S.Z.O.kap (o + y) = r) := by
  rw [show P (fun y => S.Z.O.kap (o + y) = r) = P (S.Z.O.kap · = r) from P_equiv (Equiv.addLeft o) (S.Z.O.kap · = r)]
  refine le_trans (le_of_eq (P_equiv (Equiv.addLeft o) fun y => S.Z.O.kap y = r ∧ ∃ x ∈ s, g x = some (S.Z.M.τ y))) ?_
  refine (P_mono fun y ⟨b, x, m, e⟩ => ⟨x, m, b, e⟩).trans ((P_exists s fun x y => S.Z.O.kap y = r ∧ g x = some (S.Z.M.τ y)).trans
    ((sum_le_card_nsmul _ _ (η * P (S.Z.O.kap · = r)) fun x _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_assoc])))
  cases g x with
  | none => simpa [P_false] using mul_nonneg η0 (P_nonneg _)
  | some d => exact (P_mono fun y e => ⟨e.1, (Option.some.inj e.2).symm⟩).trans (hη d r)
omit [Nonempty Non] [Fintype Cu] [Fintype (Φ →ₗ[F] Y)] in
lemma Ask.ents_upto (D) : ∀ j, #(dom none (a.upto nn ω D j)) ≤ #(dom none D) + j
  | 0 => le_rfl
  | j + 1 => by
    have ih := ents_upto D j
    unfold Ask.upto
    split_ifs with c
    · refine (card_le_card (t := insert (some (a.at nn ω ⟨j, c⟩)) (dom none (a.upto nn ω D j))) fun i m => ?_).trans
        ((card_insert_le _ _).trans (by omega))
      by_cases e : i = some (a.at nn ω ⟨j, c⟩)
      · simp [e]
      · simp only [dom, mem_filter, Function.update_of_ne e] at m
        exact mem_insert_of_mem (by simpa only [dom, mem_filter] using m)
    · omega
theorem ask_ok (n : ℕ) (hB : S.Z.O.u' ≤ S.Z.Lc.B') (hη : S.Z.Eta η) (hδ0 : 0 ≤ S.Z.O.δ) (hδ : S.Z.O.δ ≤ η)
    (hN : ∀ d, P (fun v => nn v = d) ≤ η) {k} (hk : a.len ≤ k) : (S.ana n hB hη hδ0 hδ).OK lg (a.req nn lg) k := by
  have η0 := hδ0.trans hδ
  have cd : #(univ.filter fun j : Fin κ => j.1 < a.len) ≤ k :=
    (card_le_card_of_injOn (t := range a.len) Fin.val (fun j m => by simpa using m) Fin.val_injective.injOn).trans (by simpa using hk)
  have cd' : ∀ e : ℝ, 0 ≤ e → #(univ.filter fun j : Fin κ => j.1 < a.len) * e ≤ k * e :=
    fun e e0 => mul_le_mul_of_nonneg_right (by exact_mod_cast cd) e0
  refine ⟨a.mu0 nn lg, a.total nn lg, fun ω => card_image_le.trans (card_image_le.trans cd), fun ω m => ?_, fun ω => ?_, fun i => ?_,
    fun D ξ => ?_, fun D hD fl => ?_⟩
  · obtain ⟨_, -, e⟩ := (a.mem_X nn lg).1 m; cases e
  · show S.out _ = S.out lg ∪ _
    simp [out, Ask.req, image_union]
  · by_cases c : ∃ j : Fin κ, ∃ d, j.1 < a.len ∧ i = some (a.cell j d)
    swap
    · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => if_neg fun m => ?_)) η0
      obtain ⟨j, b, e⟩ := (a.mem_X nn lg).1 m
      exact c ⟨j, _, b, e⟩
    obtain ⟨j, d, b, rfl⟩ := c
    refine (pr_mono _ (a.mu0 nn lg) (E' := fun ω => ((a.prev j).elim (nn ω.1) fun l => S.Z.M.τ (ω.2 l S.i0)) = d) fun ω m => ?_).trans ?_
    · obtain ⟨l, b', e⟩ := (a.mem_X nn lg).1 m
      obtain ⟨rfl, e⟩ := a.inj _ _ _ _ b b' (Option.some.inj e)
      exact e.symm
    · cases a.prev j with
      | none => exact (a.nonce nn lg fun v => nn v = d).trans_le (hN d)
      | some l => exact a.resample nn lg l S.i0 _ fun ω => by simpa [redo] using hη d _
  · cases ξ with
    | none => exact le_trans (le_of_eq (sum_eq_zero fun ω _ => if_neg fun m => m.2.2 rfl)) (by positivity)
    | some ξ =>
      refine (pr_mono _ (a.mu0 nn lg) fun ω m => ?_).trans ((pr_union _ (a.mu0 nn lg) (univ.filter fun j : Fin κ => j.1 < a.len) (fun j ω => ∃ p w', S.walk (a.upto nn ω D j) ξ p = some w' ∧
        S.Z.M.slot w' (S.Z.M.ty (a.at nn ω j)) = some (S.dg (a.at nn ω j) (S.valOf (a.at nn ω j) (ω.2 j) _))) fun j _ =>
          a.fresh nn lg j D (fun D w v => ∃ p w', S.walk D ξ p = some w' ∧ S.Z.M.slot w' (S.Z.M.ty w) = some (S.dg w v))
            fun ω l v r => ?_).trans (cd' η η0))
      · obtain ⟨j, mj, e, b, c⟩ := a.change nn lg m.1 (fun D' => S.under D' ξ ≠ S.under D ξ) (by simp) m.2.2
        refine ⟨j, mj, by_contra fun x => c ((under_put e fun _ p w' s t => x ⟨p, w', s, t⟩).trans (not_not.1 b))⟩
      · obtain ⟨d, hd⟩ := one_sought (a.upto nn ω D j) ξ (S.Z.M.ty (a.at nn ω j)) (S.Z.M.τ 0)
        refine le_trans (P_mono ?_) ((opt_coin η0 hη {()} (fun _ => some d) r (S.Z.o (a.at nn ω j))).trans_eq (by simp))
        rintro y ⟨b, p, w', s, t⟩
        rw [dg, val_upd] at t
        exact ⟨b, (), by simp, by rw [hd _ _ _ s t]⟩
  · refine (pr_mono _ (a.mu0 nn lg) fun ω m => ?_).trans ((pr_union _ (a.mu0 nn lg) (univ.filter fun j : Fin κ => j.1 < a.len) (fun j ω =>
      Risk (a.upto nn ω D j) (a.at nn ω j) (S.valOf (a.at nn ω j) (ω.2 j) _)) fun j mj =>
        a.fresh nn lg j D Risk fun ω l v r => ?_).trans (cd' _ (by positivity)))
    · obtain ⟨m1, m2, m3⟩ := m
      have hm : ∀ {x}, x ∈ lg ∪ a.heads nn ω ↔ x ∈ lg ∨ ∃ j : Fin κ, j.1 < a.len ∧ a.at nn ω j = x := by simp [Ask.heads]
      have m0 : ¬ S.Unc0 (lg ∪ a.heads nn ω) D := fun u => m2 (.inl (u.imp id (Or.imp id fun ⟨x, c⟩ => ⟨x, Relation.TransGen.mono
        (fun s t ⟨b1, b2, b3, b4, b5⟩ => ⟨b1, b2, b3, fun z => b4 (mem_union_left _ z), b5⟩) _ _ c⟩)))
      rcases m3 with m3 | ⟨b, mb, kb, nb⟩
      · obtain ⟨j, mj, e, b, c⟩ := a.change nn lg m1 _ m0 m3
        exact ⟨j, mj, by_contra fun x => b ((unc0_put e x subset_rfl fun z => absurd (hm.2 (.inr ⟨j, by simpa using mj, rfl⟩)) z).1 c)⟩
      refine absurd ?_ nb
      rcases hm.1 mb with mb | ⟨j, lj, rfl⟩
      · obtain ⟨a0, c, y, l⟩ : ∃ a0 ∈ lg, ∃ y, S.Z.M.Link (S.q D) a0 y b := by_contra fun x => m2 (.inr ⟨b, mb, kb, x⟩)
        exact ⟨a0, mem_union_left _ c, y, (q_congr fun _ => if_neg fun z => (q_some l.1).2 (m1 _ z)).trans l.1, l.2⟩
      · cases e : a.prev j with
        | none => rw [Ask.at, a.first j _ e] at kb; cases kb
        | some i =>
          obtain ⟨c1, c2⟩ := a.chain j i e
          have li : i.1 < a.len := lt_trans c1 lj
          obtain ⟨r, n⟩ := a.at_round nn (ω := ω) i
          refine ⟨a.at nn ω i, hm.2 (.inr ⟨i, li, rfl⟩), ω.2 i S.i0, ?_, (c2 _ _).1, by
            rw [show a.at nn ω j = a.cell j (S.Z.M.τ (ω.2 i S.i0)) by rw [Ask.at, e]; rfl]; exact (c2 _ _).2⟩
          rw [q_of n, S.Z.round_hd _ r, Req.put, if_pos ((a.mem_X nn lg).2 ⟨i, li, rfl⟩), a.y_eq nn lg li, Option.map_some, S.val_head r n]
    · generalize hU : a.upto nn ω D j = U
      have cU : (#(S.ents U) : ℝ) ≤ n := by
        have h1 := a.ents_upto nn (ω := ω) D j
        have h2 : j.1 < a.len := by simpa using mj
        have h3 : #(S.ents U) ≤ #(dom none U) := card_le_card_of_injOn some (fun w hw => by
          obtain ⟨h, e⟩ := (mem_filter.1 (mem_coe.1 hw)).2
          obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
          have := (q_some e).2
          rw [h] at this
          simp [dom, this]) (Option.some_injective _).injOn
        have h4 : #(dom none D) + k ≤ n := hD
        rw [hU] at h1
        exact_mod_cast (by omega)
      generalize a.at nn ω j = w at l v ⊢
      by_cases c : ∃ y0, S.Z.O.kap (S.Z.o w + y0) = r
      swap
      · exact (P_mono fun y b => c ⟨y, b.1⟩).trans (P_false.trans_le (mul_nonneg (by positivity) (P_nonneg _)))
      obtain ⟨y0, rfl⟩ := c
      have c1 := opt_coin η0 hη (S.ents U) (fun x => S.Z.M.slot x (S.Z.M.ty w)) (S.Z.O.kap (S.Z.o w + y0)) (S.Z.o w)
      have c2 := opt_coin η0 hη (S.ents U) (fun x => (S.q U x).map S.Z.M.τ) (S.Z.O.kap (S.Z.o w + y0)) (S.Z.o w)
      have c3 := opt_coin η0 hη (S.Z.Lc.R' (S.Jl (Function.update U (some w) (some (Function.update v ⟨_, l⟩ y0))) w))
        (fun x => S.Z.M.slot x (S.Z.M.ty w)) (S.Z.O.kap (S.Z.o w + y0)) (S.Z.o w)
      have c4 : (#(S.Z.Lc.R' (S.Jl (Function.update U (some w) (some (Function.update v ⟨_, l⟩ y0))) w)) : ℝ) ≤ S.Z.O.u' := by
        exact_mod_cast (S.Z.Lc.R'_card _ ((Jl_card _ _).trans hB)).trans (Jl_card _ _)
      refine le_trans (P_mono ?_) (((P_or _ _).trans (add_le_add c1 ((P_or _ _).trans (add_le_add c2 c3)))).trans ?_)
      · rintro y ⟨b, ⟨-, x⟩ | ⟨-, x⟩ | ⟨-, x⟩⟩
        · exact .inl ⟨b, by simpa only [Fills, dg, val_upd] using x⟩
        · exact .inr (.inl ⟨b, by simpa only [val_upd] using x⟩)
        · rw [Jl_coin l b] at x
          exact .inr (.inr ⟨b, by simpa only [dg, val_upd] using x⟩)
      · rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ η0) (P_nonneg _)
        push_cast
        linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
end Sys
end QueryPcd
