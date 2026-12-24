import Faest.QProof.IcmMuDefs
import Faest.Proof.IdealSwapA
/-! A2: resampled mode against programmed uniform answers. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ctx Swap
namespace MuB
variable {κ b : Nat}

theorem mapList_cons' {α β : Type} (f : α → Prog Sig.empty β) (a l) (g : List β → Rat) :
    (mapList f (a :: l)).expect g = (f a).expect fun x => (mapList f l).expect fun xs => g (x :: xs) := by
  simp only [mapList, expect_bind, expect_pure]

theorem mapList_bind {α β γ : Type} (p : α → Prog Sig.empty β) (q : β → Prog Sig.empty γ) (l : List α) (g : List γ → Rat) :
    (mapList (fun a => (p a).bind q) l).expect g = (mapList p l).expect fun bs => (mapList q bs).expect g := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    simp only [mapList_cons', expect_bind, ih]
    congr 1; funext x
    exact expect_comm _ _ fun y bs => (mapList q bs).expect fun xs => g (y :: xs)

theorem drawT_append (l l' : List (BitVec κ × Block)) (used) (f) :
    (drawT used (l ++ l')).expect f = (drawT used l).expect fun t =>
      (drawT ((l.map (·.2)).reverse ++ used) l').expect fun t' => f (t ++ t') := by
  induction l generalizing used f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, drawT, expect_bind, expect_pure, ih, List.map_cons, List.reverse_cons,
      List.append_assoc, List.nil_append]

theorem valid_foldl {E : Cipher κ 128} (h : Valid E) (l : List (Triple κ 128)) : Valid (l.foldl Cipher.swapIn E) := by
  induction l generalizing E with
  | nil => exact h
  | cons a l ih => exact ih (valid_swapIn h a)

/-- Later transpositions leave the earlier inputs alone. -/
theorem keeps (hb : b < 2 ^ 128) (l : List (BitVec κ × Block)) (used : List Block) (E : Cipher κ 128)
    (hn : ((l.map (·.2)).reverse ++ used).Nodup) (hl : l.length + used.length ≤ b) :
    All (fun t => ∀ k, ∀ x ∈ used, (t.foldl Cipher.swapIn E).enc k x = E.enc k x) (drawT used l) := by
  induction l generalizing used E with
  | nil => exact fun _ _ _ => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons] at hn hl
    refine (all_permStep (by omega)).bind fun t ht => ?_
    refine (ih (a.2 :: used) (E.swapIn (a.1, a.2, t)) hn (by simp only [List.length_cons]; omega)).bind fun r hr k x hx => ?_
    have h1 : x ≠ a.2 := fun e => (List.nodup_cons.1 (hn.sublist (List.sublist_append_right _ _))).1 (e ▸ hx)
    have h2 : x ≠ t := fun e => ht (e ▸ hx)
    rw [List.foldl_cons, hr k x (List.mem_cons_of_mem _ hx)]
    simp only [Cipher.swapIn, swap, h1, h2, ite_false, ite_self]

abbrev pairs (xs : List Block) : Prog Sig.empty (List (Block × Block)) :=
  mapList (fun x => (bits 128).bind fun y => .pure (x, y)) xs

theorem ratio_nonneg (b j : Nat) : 0 ≤ ratio b ^ j := Rat.le_trans (by decide) (pi_one_le_pow (one_le_ratio b) j)

theorem one_key (hb : b < 2 ^ 128) (k : BitVec κ) (xs used : List Block) {E : Cipher κ 128} (hE : Valid E)
    (hn : (xs.reverse ++ used).Nodup) (hl : xs.length + used.length ≤ b)
    {F : Cipher κ 128 → List Block → Rat} (hF : ∀ E ys, 0 ≤ F E ys) :
    (drawT used (xs.map fun x => (k, x))).expect (fun t =>
        F (t.foldl Cipher.swapIn E) (xs.map ((t.foldl Cipher.swapIn E).enc k))) ≤
      ratio b ^ xs.length * (pairs xs).expect fun l => F (program E k l) (l.map (·.2)) := by
  induction xs generalizing used E F with
  | nil => simp only [List.length_nil, Rat.pow_zero, Rat.one_mul]; exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at hn hl
    let G (y : Block) : Rat := (pairs xs).expect fun l => F (program (swapOut E k (E.enc k x) y) k l) (y :: l.map (·.2))
    have hG : ∀ y, 0 ≤ G y := fun y => expect_nonneg _ fun _ => hF _ _
    have e : (pairs (x :: xs)).expect (fun l => F (program E k l) (l.map (·.2))) = avg G := by
      simp only [pairs, mapList_cons', expect_bind, expect_pure, expect_bits]; rfl
    simp only [List.map_cons, drawT, expect_bind, expect_pure, List.foldl_cons, List.length_cons] at e ⊢
    rw [e]
    refine Rat.le_trans (expect_mono _ (g := fun t => ratio b ^ xs.length * G (E.enc k t)) fun t => ?_) ?_
    · have hk := keeps hb (xs.map fun x => (k, x)) (x :: used) (E.swapIn (k, x, t))
        (by simpa only [List.map_map, Function.comp_def, List.map_id'] using hn)
        (by simp only [List.length_map, List.length_cons]; omega)
      refine Rat.le_trans (Std.le_of_eq (expect_congr_on hk fun r hr => ?_))
        (Rat.le_trans (ih (x :: used) (valid_swapIn hE (k, x, t)) hn (by simp only [List.length_cons]; omega)
          (F := fun E' ys => F E' (E.enc k t :: ys)) fun _ _ => hF _ _) (Std.le_of_eq ?_))
      · rw [hr k x List.mem_cons_self]; simp only [Cipher.swapIn, swap, ite_true]
      · rw [swapIn_eq hE]
    · rw [expect_mul_left, Rat.pow_succ, Rat.mul_assoc]
      refine Rat.mul_le_mul_of_nonneg_left ?_ (ratio_nonneg _ _)
      refine Rat.le_trans (expect_permStep_le (by omega) fun t => hG _) ?_
      rw [avg_inj (E.enc k) (fun _ _ => hE.inj) G]
      refine Rat.mul_le_mul_of_nonneg_right ?_ (avg_nonneg hG)
      rw [ratio, ite_eq_left hb]
      exact (pi_ratio_le (by omega) (cast_lt hb)).1

abbrev slots (ks : List (BitVec κ × List Block)) := ks.flatMap fun a => a.2.map fun x => (a.1, x)

theorem slots_snd (ks : List (BitVec κ × List Block)) : (slots ks).map (·.2) = (ks.map (·.2)).flatten := by
  induction ks with
  | nil => rfl
  | cons a ks ih => simp only [slots, List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, List.map_id',
      List.map_cons, List.flatten_cons] at ih ⊢; rw [ih]

theorem all_keys (hb : b < 2 ^ 128) (ks : List (BitVec κ × List Block)) (used : List Block) {E : Cipher κ 128} (hE : Valid E)
    (hn : (((slots ks).map (·.2)).reverse ++ used).Nodup) (hl : (slots ks).length + used.length ≤ b)
    {F : Cipher κ 128 → List (List Block) → Rat} (hF : ∀ E ys, 0 ≤ F E ys) :
    (drawT used (slots ks)).expect (fun t =>
        F (t.foldl Cipher.swapIn E) (ks.map fun a => a.2.map ((t.foldl Cipher.swapIn E).enc a.1))) ≤
      ratio b ^ (slots ks).length * (mapList (fun a => (pairs a.2).bind fun l => .pure (a.1, l)) ks).expect fun r =>
        F (r.foldl (fun E a => program E a.1 a.2) E) (r.map fun a => a.2.map (·.2)) := by
  induction ks generalizing used E F with
  | nil => simp only [slots, List.flatMap_nil, List.length_nil, Rat.pow_zero, Rat.one_mul]; exact Rat.le_refl
  | cons a ks ih =>
    have es : slots (a :: ks) = (a.2.map fun x => (a.1, x)) ++ slots ks := List.flatMap_cons
    have em : (a.2.map fun x => (a.1, x)).map (·.2) = a.2 := by simp only [List.map_map, Function.comp_def, List.map_id']
    rw [es] at hn hl ⊢
    simp only [List.map_append, em, List.reverse_append, List.append_assoc, List.length_append, List.length_map] at hn hl
    have hl' : (slots ks).length + (a.2.reverse ++ used).length ≤ b := by
      simp only [List.length_append, List.length_reverse]; omega
    let G (E' : Cipher κ 128) (ys : List Block) : Rat :=
      (mapList (fun a => (pairs a.2).bind fun l => .pure (a.1, l)) ks).expect fun r =>
        F (r.foldl (fun E a => program E a.1 a.2) E') (ys :: r.map fun a => a.2.map (·.2))
    rw [drawT_append, em, List.length_append, List.length_map, Nat.add_comm, pow_add', Rat.mul_assoc]
    refine Rat.le_trans (expect_mono _ (g := fun t => ratio b ^ (slots ks).length *
      G (t.foldl Cipher.swapIn E) (a.2.map ((t.foldl Cipher.swapIn E).enc a.1))) fun t => ?_) ?_
    · refine Rat.le_trans (Std.le_of_eq (expect_congr_on (keeps hb _ _ (t.foldl Cipher.swapIn E) hn hl') fun r hr => ?_))
        (ih _ (valid_foldl hE t) hn hl' (F := fun E' ys => F E' (a.2.map ((t.foldl Cipher.swapIn E).enc a.1) :: ys))
          fun _ _ => hF _ _)
      rw [List.foldl_append, List.map_cons,
        List.map_congr_left fun x hx => hr a.1 x (List.mem_append_left _ (List.mem_reverse.2 hx))]
    · rw [expect_mul_left]
      refine Rat.mul_le_mul_of_nonneg_left ?_ (ratio_nonneg _ _)
      refine Rat.le_trans (one_key hb a.1 a.2 used hE (hn.sublist (List.sublist_append_right _ _)) (by omega)
        (F := G) fun _ _ => expect_nonneg _ fun _ => hF _ _) (Std.le_of_eq ?_)
      simp only [mapList_cons', expect_bind, expect_pure, List.foldl_cons, List.map_cons, G]

variable {C : Ctx} {H : Fn C.P.M} {d n : Nat}

theorem valid_hOut (q) {E : C.Ciph} (hE : Valid E) : All (fun r => Valid r.2) (hOut C H q E) := by
  cases q with
  | ro q => exact hE
  | new mu sets =>
    refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun ks => ?_) _)) _)
    show Valid (ks.foldl _ E)
    induction ks generalizing E with
    | nil => exact hE
    | cons a ks ih => exact ih (valid_program hE _ _)

theorem call_le (hb : b < 2 ^ 128) {mu sets} (h1 : C.badNew n (.new mu sets) = false) (h2 : C.longNew b (.new mu sets) = false)
    {E : C.Ciph} (hE : Valid E) {F} (hF : ∀ r, 0 ≤ F r) :
    (hRes C H (.new mu sets) E).expect F ≤ ratio b ^ b * (hOut C H (.new mu sets) E).expect F := by
  simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  simp only [longNew, decide_eq_false_iff_not, Nat.not_lt] at h2
  simp only [hRes, hOut, expect_bind, expect_pure, ← expect_mul_left]
  refine expect_mono _ fun ivpre => ?_
  generalize ivOf C H ivpre mu = iv
  have e := mapList_bind (fun s => (bits C.P.lam).bind fun k => .pure (k, ins iv s))
    (fun a : C.Key × List Block => (pairs a.2).bind fun l => .pure (a.1, l)) sets
  simp only [bind_assoc', pure_bind'] at e
  rw [e]
  have ha : All (fun ks : List (C.Key × List Block) => ks.map (·.2) = sets.map (ins iv))
      (mapList (fun s => (bits (S := Sig.empty) C.P.lam).bind fun k => .pure (k, ins iv s)) sets) := by
    clear e h1 h2 hF F
    induction sets with
    | nil => rfl
    | cons s sets ih =>
      refine all_bind.2 (all_bind.2 (all_of_forall (fun k => ih.bind fun ks h => ?_) _))
      simp only [all_pure, List.map_cons, h]
  refine expect_mono_on ha fun ks hk => ?_
  have es : (slots ks).map (·.2) = ins iv sets.flatten := by rw [slots_snd, hk, ins, List.map_flatten]; rfl
  have el : (slots ks).length ≤ b := by
    have := congrArg List.length es
    simp only [ins, List.length_map] at this; omega
  have hn : (((slots ks).map Prod.snd).reverse ++ []).Nodup := by
    rw [List.append_nil, (List.reverse_perm _).nodup_iff, es, ins, List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun ha hb hne e => hne ?_) h1.1.2
    have := pi_ivAdd_inj iv (h1.2 _ ha).1 (h1.2 _ ha).2 (h1.2 _ hb).1 (h1.2 _ hb).2 e
    exact Prod.ext this.1 this.2
  refine Rat.le_trans (all_keys hb ks [] hE hn el (F := fun E' ys => F ((ivpre, ys), E')) fun _ _ => hF _) ?_
  rw [expect_mul_left]
  refine Rat.mul_le_mul_of_nonneg_right ?_ (expect_nonneg _ fun _ => hF _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le el
  rw [pow_add', Rat.mul_comm]
  exact pi_one_le_mul (pi_one_le_pow (one_le_ratio _) _) (ratio_nonneg _ _)

theorem asks_ask {S : Sig} {m : Nat} {α : Type} {P : S.Q → Bool} {q} {k : S.R q → CP S κ 128 m d α}
    (h : QProg.Asks (.query (.ask q) k : CP S κ 128 m d α) P 0) : P q = false ∧ ∀ r, (k r).Asks P 0 := by
  unfold QProg.Asks QProg.AtMost at h
  cases e : P q <;> simp only [e, ite_true, Bool.false_eq_true, ite_false] at h
  · exact ⟨rfl, h⟩
  · omega

theorem run_le (hb : b < 2 ^ 128) (B : C.QAdv C.MuSig d Bool) (qs : Nat) (h0 : B.Asks C.isNew qs)
    (h1 : B.Asks (C.badNew n) 0) (h2 : B.Asks (C.longNew b) 0) {E} (hE : Valid E) (ψ) :
    runC H (hRes C H) Cipher.answer Cipher.answer B E ψ Kb ≤
      ratio b ^ (b * qs) * runC H (hOut C H) Cipher.answer Cipher.answer B E ψ Kb := by
  have nn (B : C.QAdv C.MuSig d Bool) (h) (E ψ) : 0 ≤ runC H h Cipher.answer Cipher.answer B E ψ Kb :=
    runC_nonneg (fun a s => (Kb_QF a s).nonneg) _ _ _
  induction B generalizing qs E ψ with
  | pure a => exact pi_one_le_mul (pi_one_le_pow (one_le_ratio _) _) (nn (.pure a) (hOut C H) E ψ)
  | unif j k ih =>
    simp only [runC, ← avg_mul_left]
    exact avg_mono fun i => ih i qs (h0 i) (h1 i) (h2 i) hE ψ
  | query q k ih =>
    cases q with
    | ask q =>
      have ⟨a1, b1⟩ := asks_ask h1
      have ⟨a2, b2⟩ := asks_ask h2
      cases q with
      | ro q => exact ih _ qs (h0 _) (b1 _) (b2 _) hE ψ
      | new mu sets =>
        obtain ⟨hq, b0⟩ : 1 ≤ qs ∧ ∀ r, (k r).Asks C.isNew (qs - 1) := h0
        obtain ⟨j, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by omega⟩
        simp only [runC]
        refine Rat.le_trans (call_le hb a1 a2 hE fun r => nn _ _ _ _) ?_
        rw [Nat.mul_succ, Nat.add_comm, pow_add', Rat.mul_assoc, ← expect_mul_left _ (ratio b ^ (b * j))]
        exact Rat.mul_le_mul_of_nonneg_left (expect_mono_on (valid_hOut _ hE) fun r hr =>
          ih _ j (b0 _) (b1 _) (b2 _) hr ψ) (ratio_nonneg _ _)
    | call c => exact ih _ qs (h0 _) (h1 _) (h2 _) hE ψ
    | super u => exact ih _ qs (h0 _) (h1 _) (h2 _) hE _
  | gate U hU k ih => exact ih qs h0 h1 h2 hE _
  | measure f k ih =>
    simp only [runC, Rat.mul_add]
    have := ih true qs (h0 _) (h1 _) (h2 _) hE (cut f true ψ)
    have := ih false qs (h0 _) (h1 _) (h2 _) hE (cut f false ψ)
    grind
  | qquery x put hk k ih =>
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h0 h1 h2
    exact ih qs h0 h1 h2 hE _

end MuB
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

theorem muB (h : MuHyp C H B p c qs n b K) {E} (hE : Valid E) :
    valS C H (hRes C H) B E ≤ gammaHidden b b qs * valS C H (hOut C H) B E :=
  Rat.le_trans (MuB.run_le (Nat.lt_of_le_of_lt h.b_le (by decide)) B qs h.new h.good h.short hE _)
    (Rat.mul_le_mul_of_nonneg_right (ratio_le h.few) (runC_nonneg (fun a s => (Kb_QF a s).nonneg) _ _ _))

end Faest.QI
