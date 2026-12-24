import Faest.Proof.IdealTreeSized
/-! With uniform blocks, the hidden keys of a tree are independent of the answer. -/
namespace Faest.Ideal.Tree
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx}

namespace Hid
variable {δ : C.Chal} {iv : Block} {uh : BitVec (3 * C.P.lam)}

/-- `grow` with uniform answers and the log of challenges. -/
abbrev G (δ : C.Chal) (iv uh) (l : List (Nat × Nat)) (f : Fresh C) (cs : List (Chal C.P.lam)) :=
  (grow C δ iv uh l f).simulate (logged drawUnif) cs

theorem G_cons (it : Nat × Nat) (l f cs) (F : Fresh C × List (Chal C.P.lam) → Rat) :
    (G δ iv uh (it :: l) f cs).expect F = (unifSet (C.levelSet it.1 it.2)).expect fun b =>
      (G δ iv uh l (C.patch it.1 uh f (it.2, b)) (⟨keyAt C δ it f, pts iv (C.levelSet it.1 it.2), b⟩ :: cs)).expect F := by
  have e : drawUnif (pts iv (C.levelSet it.1 it.2)) = unifSet (C.levelSet it.1 it.2) := si_mapList_map _ _ _
  show (Prog.bind (Prog.bind (drawUnif _) _) _).expect F = _
  rw [expect_bind, expect_bind, e]; rfl

theorem G_log (l f cs) (F : Fresh C × List (Chal C.P.lam) → Rat) :
    (G δ iv uh l f cs).expect F = (G δ iv uh l f []).expect fun r => F (r.1, r.2 ++ cs) := by
  induction l generalizing f cs F with
  | nil => rfl
  | cons it l ih =>
    rw [G_cons, G_cons]
    refine congrArg _ (funext fun b => ?_)
    rw [ih, ih _ [_]]
    simp

theorem G_fresh (l) (ψ : Fresh C → Rat) : avg (fun f => (G δ iv uh l f []).expect fun r => ψ r.1) = avg ψ := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [G_cons]
    rw [← expect_avg_comm, ← ih, ← si_patch it.1 it.2 uh]
    refine congrArg _ (funext fun b => avg_congr fun f => ?_)
    rw [G_log]

/-- The two states give the same answer. -/
def Rel (δ : C.Chal) (f f' : Fresh C) : Prop :=
  f.uhi = f'.uhi ∧ f.coms = f'.coms ∧ f.hid = f'.hid ∧ ∀ α ∈ C.revealed δ, f.keys.getD α 0 = f'.keys.getD α 0

theorem Rel.out {f f' : Fresh C} (h : Rel δ f f') (ivpre) : outOf C δ ivpre f = outOf C δ ivpre f' :=
  treeOut_ext rfl (List.map_congr_left h.2.2.2) h.1 h.2.1 h.2.2.1

theorem Rel.patch {f f' : Fresh C} (h : Rel δ f f') (l ab) : Rel δ (C.patch l uh f ab) (C.patch l uh f' ab) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Ctx.patch
  dsimp only
  split
  · refine ⟨by rw [h1], h2, h3, fun α hα => ?_⟩
    simp only [sr_vec_getD_set, h4 α hα]
  split
  · exact ⟨h1, h2, by rw [h3], h4⟩
  split
  · exact ⟨h1, by rw [h2], by rw [h3], h4⟩
  · exact ⟨h1, by rw [h2], h3, h4⟩

theorem G_rel (l) {f f' : Fresh C} (h : Rel δ f f') (ivpre) (ψ : TreeOut C → Rat) :
    (G δ iv uh l f []).expect (fun r => ψ (outOf C δ ivpre r.1)) =
      (G δ iv uh l f' []).expect fun r => ψ (outOf C δ ivpre r.1) := by
  induction l generalizing f f' with
  | nil => exact congrArg ψ (h.out ivpre)
  | cons it l ih =>
    rw [G_cons, G_cons]
    refine congrArg _ (funext fun b => ?_)
    rw [G_log, G_log l _ [_]]
    exact ih (h.patch _ _)

theorem mem_items {it : Nat × Nat} : it ∈ items C δ ↔ it.1 < C.nh ∧ it.2 ∈ C.level it.1 δ := by
  obtain ⟨h, a⟩ := it
  simp only [items, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h1, _, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h1, _, h2, rfl, rfl⟩

theorem nh_le : C.nh ≤ C.D + 2 := by unfold nh; split <;> omega

theorem key_plant (hP : ParamsOK C.P) {a : Nat × Nat} (ha : a ∈ items C δ) (f k) :
    keyAt C δ a (C.plant a.1 δ f (a.2, k)) = k ∧ Rel δ (C.plant a.1 δ f (a.2, k)) f := by
  obtain ⟨-, h2⟩ := mem_items.1 ha
  unfold keyAt plant
  by_cases c : a.1 < C.D
  · obtain ⟨x, y, -⟩ := (mem_level_lt c).1 h2
    simp only [ite_eq_left c, sr_vec_getD_set]
    refine ⟨ite_eq_left ⟨trivial, by omega⟩, rfl, rfl, rfl, fun α hα => ?_⟩
    rw [sr_vec_getD_set, ite_eq_right]
    rintro ⟨rfl, -⟩
    have := ((mem_revealed δ _).1 hα).2.2.1
    rw [y] at this; cases this
  have x := (mem_level_ge c).1 h2
  by_cases c' : a.1 > C.D
  · simp only [ite_eq_right c, ite_eq_left c', sr_vec_getD_set]
    exact ⟨ite_eq_left ⟨trivial, x⟩, rfl, rfl, rfl, fun _ _ => rfl⟩
  · simp only [ite_eq_right c, ite_eq_right c', sr_vec_getD_set]
    refine ⟨ite_eq_left ⟨trivial, Params.pos_lt hP x (idx_lt δ _)⟩, rfl, rfl, rfl, fun α hα => ?_⟩
    rw [sr_vec_getD_set, ite_eq_right]
    rintro ⟨rfl, -⟩
    have := ((mem_revealed δ _).1 hα).2.2.1
    rw [(hidden_pos_iff hP δ x (idx_lt δ _)).2 rfl] at this; cases this

theorem key_sum (hP : ParamsOK C.P) (ivpre) (g : TreeOut C → List Block → List Block → C.Key → Rat) (l)
    (hl : ∀ a ∈ l, a ∈ items C δ) :
    avg (fun f => (G δ iv uh l f []).expect fun r => lsum r.2 fun c => g (outOf C δ ivpre r.1) c.ins c.outs c.k) =
      avg fun f => (G δ iv uh l f []).expect fun r => lsum r.2 fun c => avg (g (outOf C δ ivpre r.1) c.ins c.outs) := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    have ih := ih fun a ha => hl a (.tail _ ha)
    have hi := key_plant hP (hl it (.head _))
    simp only [G_cons]
    simp only [G_log l _ [_], lsum_append, lsum, Rat.add_zero, expect_add, avg_add]
    congr 1
    · rw [← expect_avg_comm, ← expect_avg_comm, si_patch it.1 it.2 uh fun f => (G δ iv uh l f []).expect _,
        si_patch it.1 it.2 uh fun f => (G δ iv uh l f []).expect _, ih]
    · rw [← avg_plant it.1 δ it.2]
      refine avg_congr fun f => ?_
      simp only [expect_avg_comm]
      refine avg_congr fun k => congrArg _ (funext fun b => ?_)
      rw [(hi f k).1]
      exact G_rel l ((hi f k).2.patch _ _) ivpre fun o => g o _ b k

theorem keeps {a b : Nat × Nat} (ha : a ∈ items C δ) (hb : b ∈ items C δ) (h : a.1 ≤ b.1) (f blk) :
    keyAt C δ a (C.patch b.1 uh f (b.2, blk)) = keyAt C δ a f := by
  obtain ⟨a1, a2⟩ := mem_items.1 ha
  obtain ⟨b1, b2⟩ := mem_items.1 hb
  unfold keyAt Ctx.patch
  dsimp only
  by_cases c : b.1 < C.D
  · have c' : a.1 < C.D := by omega
    have x := ((mem_level_lt c).1 b2).2.2
    have y := ((mem_level_lt c').1 a2).2.2
    simp only [ite_eq_left c, ite_eq_left c', sr_vec_getD_set]
    have d1 := depth_parent (b := 2 * b.2 + 1) (by omega)
    have d2 := depth_parent (b := 2 * b.2 + 2) (by omega)
    rw [show (2 * b.2 + 1 - 1) / 2 = b.2 by omega] at d1
    rw [show (2 * b.2 + 2 - 1) / 2 = b.2 by omega] at d2
    rw [ite_eq_right, ite_eq_right]
    · rintro ⟨e, -⟩; rw [e] at d1; omega
    · rintro ⟨e, -⟩; rw [e] at d2; omega
  · rw [ite_eq_right c]
    by_cases c' : b.1 > C.D
    · rw [ite_eq_left c']
    · rw [ite_eq_right c', ite_eq_right (show ¬a.1 > C.D by omega), ite_eq_right (show ¬a.1 > C.D by omega)]
      split <;> split <;> rfl

theorem apart (hP : ParamsOK C.P) {a b : Nat × Nat} (ha : a ∈ items C δ) (hb : b ∈ items C δ) (h : a ≠ b) (f k) :
    keyAt C δ a (C.plant b.1 δ f (b.2, k)) = keyAt C δ a f := by
  obtain ⟨a1, a2⟩ := mem_items.1 ha
  obtain ⟨b1, b2⟩ := mem_items.1 hb
  have := nh_le (C := C)
  have ne : a.1 = b.1 → b.2 ≠ a.2 := fun e e' => h (Prod.ext e e'.symm)
  have pa := Params.pos_ge C.P a.2 (C.idx δ a.2)
  have pb := Params.pos_ge C.P b.2 (C.idx δ b.2)
  unfold keyAt plant
  by_cases c : b.1 < C.D <;> by_cases d : a.1 < C.D <;> by_cases c' : b.1 > C.D <;> by_cases d' : a.1 > C.D <;>
    simp only [c, d, c', d', ite_true, ite_false, sr_vec_getD_set] <;> (try omega) <;> refine ite_eq_right fun ⟨e, _⟩ => ?_
  · exact ne (by rw [← ((mem_level_lt c).1 b2).2.2, ← ((mem_level_lt d).1 a2).2.2, e]) e
  · have := ((mem_level_lt c).1 b2).1; omega
  · have := ((mem_level_lt d).1 a2).1; omega
  · exact ne (by omega) e
  · exact ne (by omega) (Params.pos_inj hP ((mem_level_ge c).1 b2) (idx_lt δ _) ((mem_level_ge d).1 a2) (idx_lt δ _) e).1

theorem all_G (l : List (Nat × Nat)) (hl : ∀ a ∈ l, a ∈ items C δ) (hs : l.Pairwise fun a b => a.1 ≤ b.1) (f cs) :
    All (fun r => (∀ a ∈ items C δ, (∀ b ∈ l, a.1 ≤ b.1) → keyAt C δ a r.1 = keyAt C δ a f) ∧
      r.2.map (fun c => (c.k, c.ins.length)) =
        l.reverse.map (fun a => (keyAt C δ a r.1, (C.levelSet a.1 a.2).length)) ++ cs.map fun c => (c.k, c.ins.length))
      (G δ iv uh l f cs) := by
  induction l generalizing f cs with
  | nil => exact ⟨fun _ _ _ => rfl, rfl⟩
  | cons it l ih =>
    have hi := hl it (.head _)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    show All _ (Prog.bind (Prog.bind (drawUnif _) _) _)
    refine all_bind.2 (all_bind.2 (all_of_forall (fun b => ?_) _))
    refine (ih (fun a ha => hl a (.tail _ ha)) h2 _ _).mono fun r ⟨x, y⟩ => ⟨fun a ha hb => ?_, ?_⟩
    · rw [x a ha fun b h => hb b (.tail _ h), keeps ha hi (hb it (.head _))]
    · rw [y, List.reverse_cons, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, List.singleton_append, x it hi h1, keeps hi hi (Nat.le_refl _), pts,
        List.length_map]

theorem items_sorted : (items C δ).Pairwise fun a b => a.1 ≤ b.1 := by
  unfold items
  rw [List.pairwise_flatMap]
  refine ⟨fun h _ => ?_, List.pairwise_lt_range.imp fun hlt x hx y hy => ?_⟩
  · rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ => Nat.le_refl _
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact Nat.le_of_lt hlt

theorem items_nodup : (items C δ).Nodup :=
  nodup_flatMap_of List.nodup_range
    (fun h => nodup_map_of_inj (level_nodup h δ) fun _ _ e => (Prod.mk.inj e).2) fun h h' x hx hy => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, e⟩ := List.mem_map.1 hy
      exact (Prod.mk.inj e).1.symm

theorem le_of_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem pairSum_map {α β : Type} (e : α → β) (f : β → β → Rat) (l : List α) :
    pairSum f (l.map e) = pairSum (fun a b => f (e a) (e b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, pairSum, lsum_map, ih]

theorem avg_pairSum {α β : Type} [Enum β] (f : β → α → α → Rat) (w : α → Rat) {ε : Rat} (hε : 0 ≤ ε) (l : List α)
    (h : l.Pairwise fun a b => avg (fun x => f x a b) ≤ ε * (w a * w b)) :
    avg (fun x => pairSum (f x) l) ≤ ε * (lsum l w * lsum l w / 2) := by
  induction l with
  | nil => simp only [pairSum, avg_zero, lsum]; grind
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have := ih h2
    have h3 := lsum_mono h1
    rw [lsum_mul_left, lsum_mul_left] at h3
    have h4 : 0 ≤ ε * (w a * w a) := Rat.mul_nonneg hε (by
      rcases Rat.le_total (a := 0) (b := w a) with x | x
      · exact Rat.mul_nonneg x x
      · have := Rat.mul_nonneg (a := -w a) (b := -w a) (by grind) (by grind); grind)
    simp only [pairSum, avg_add, avg_lsum, lsum]
    grind

theorem lsum_len {α β : Type} (l : List α) (s : α → List β) :
    lsum l (fun a => ((s a).length : Rat)) = (l.flatMap s).length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lsum, ih]

theorem pair_sum (hP : ParamsOK C.P) (hδ : (C.revealed δ).length ≤ C.P.Topen) :
    avg (fun f => (G δ iv uh (items C δ) f []).expect fun r =>
      pairSum (fun c c' => ind (c.k = c'.k) * c.ins.length * c'.ins.length) r.2) ≤
      C.bStar * C.bStar / 2 / 2 ^ C.P.lam := by
  let w (a : Nat × Nat) : Rat := (C.levelSet a.1 a.2).length
  have e1 : ∀ f, (G δ iv uh (items C δ) f []).expect (fun r =>
      pairSum (fun c c' => ind (c.k = c'.k) * c.ins.length * c'.ins.length) r.2) =
      (G δ iv uh (items C δ) f []).expect fun r =>
        pairSum (fun a b => ind (keyAt C δ a r.1 = keyAt C δ b r.1) * w a * w b) (items C δ).reverse := fun f =>
    expect_congr_on (all_G _ (fun _ h => h) items_sorted f []) fun r hr => by
      have := congrArg (pairSum fun (p q : C.Key × Nat) => ind (p.1 = q.1) * p.2 * q.2) hr.2
      rwa [List.map_nil, List.append_nil, pairSum_map, pairSum_map] at this
  rw [avg_congr e1, G_fresh _ fun f =>
    pairSum (fun a b => ind (keyAt C δ a f = keyAt C δ b f) * w a * w b) (items C δ).reverse]
  have p2 : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  refine Rat.le_trans (avg_pairSum _ w (ε := 1 / 2 ^ C.P.lam) (by simpa [Rat.div_def] using Rat.le_of_lt (Rat.inv_pos.2 p2)) _ ?_) ?_
  · refine (List.pairwise_reverse.2 (items_nodup (δ := δ))).imp_of_mem fun {a b} ha hb ne => ?_
    rw [List.mem_reverse] at ha hb
    rw [avg_mul_right, avg_mul_right, ← avg_plant b.1 δ b.2]
    simp only [apart hP ha hb (Ne.symm ne), (key_plant hP hb _ _).1, eq_comm (a := keyAt C δ a _), avg_ind_eq,
      card_bitVec, avg_const, Rat.natCast_pow]
    rw [Rat.mul_assoc]; exact Rat.le_refl
  · rw [lsum_perm (List.reverse_perm _), lsum_len]
    have h : ((allSets C δ).length * (allSets C δ).length : Rat) ≤ C.bStar * C.bStar := by
      have := allSets_length hP hδ
      exact_mod_cast Nat.mul_le_mul this this
    have := div_le_div_right' (Rat.le_of_lt p2) (div_le_div_right' (c := 2) (by decide) h)
    refine Rat.le_trans (le_of_eq' ?_) this
    unfold allSets; grind

theorem call_tree (H : HFun C) (mu δ c) (F) : (call (treeH C H) drawUnif (.tree mu δ) c).expect F =
    avg fun ivpre => (eager C H (C.hash .H4 (C.zH4 ivpre mu) 128) c).expect fun r =>
      (eager C H (C.uhash r.1) r.2).expect fun u => avg fun f =>
        (G δ r.1 u.1 (items C δ) f []).expect fun x => F ((outOf C δ ivpre x.1, u.2), x.2) := by
  have e : (C.fresh : Prog (ChalSig C.P.lam) _) = (C.fresh (S := Sig.empty)).embed := (C.lift_fresh _).symm
  simp only [call, treeH, e, simulate_bind, simulate_bits, pi_simulate_embed, pi_embed_empty, expect_bind, expect_bits,
    expect_pure, simulate_pure, C.isUnif_fresh _]

theorem call_ro (H : HFun C) (q c) (F) : (call (treeH C H) drawUnif (.ro q) c).expect F =
    (eagerRO (enc4 C) H q c).expect fun r => F (r, []) := by
  simp only [call, treeH, pi_simulate_embed, pi_embed_empty, expect_bind, expect_pure]

end Hid
open Hid

theorem hidden (hP : ParamsOK C.P) (H : HFun C) :
    Hidden (treeH C H) drawUnif (Inv C H) C.isWideTree C.bStar where
  key q c _ _ g _ := by
    cases q with
    | ro q => rw [call_ro, call_ro]; exact Rat.le_refl
    | tree mu δ =>
      rw [call_tree, call_tree]
      exact avg_mono fun ivpre => expect_mono _ fun r => expect_mono _ fun u =>
        le_of_eq' (key_sum hP ivpre (fun o => g (o, u.2)) _ fun _ h => h)
  pair q c hw _ := by
    cases q with
    | ro q =>
      rw [call_ro]
      refine expect_le _ fun _ => ?_
      have := div_le_div_right' (Rat.le_of_lt (Rat.pow_pos (n := C.P.lam) (by decide : (0 : Rat) < 2)))
        (div_le_div_right' (c := 2) (by decide) (Rat.mul_nonneg (Rat.natCast_nonneg (a := C.bStar)) (Rat.natCast_nonneg (a := C.bStar))))
      show (0 : Rat) ≤ _
      simpa [Rat.div_def] using this
    | tree mu δ =>
      rw [call_tree]
      exact avg_le fun ivpre => expect_le _ fun r => expect_le _ fun u =>
        pair_sum hP (Nat.le_of_not_lt (of_decide_eq_false hw))

end Faest.Ideal.Tree
