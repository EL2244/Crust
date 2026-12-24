import Faest.QProof.IcmPermDefs
import Faest.QProof.IcmMuB
/-! Resampled mode against programmed distinct answers. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx Swap MuB
section
variable {κ b : Nat}

theorem step_map {n : Nat} {E : Cipher κ n} (hE : Valid E) (k) {used : List (BitVec n)} (hu : used.Nodup)
    (hl : used.length < 2 ^ n) (g : BitVec n → Rat) :
    (permStep n used).expect (fun t => g (E.enc k t)) = (permStep n (used.map (E.enc k))).expect g := by
  have inj {l : List (BitVec n)} (h : l.Nodup) : (l.map (E.enc k)).Nodup :=
    List.pairwise_map.2 (h.imp fun ne e => ne (hE.inj e))
  rw [expect_permStep_eq hu hl, expect_permStep_eq (inj hu) (by rwa [List.length_map]), List.length_map, ← lsum_map]
  congr 1
  refine lsum_perm ((List.perm_ext_iff_of_nodup (inj (nodup_unusedG _ _)) (nodup_unusedG _ _)).2 fun y => ?_) _
  simp only [List.mem_map, mem_unusedG]
  constructor
  · rintro ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
    exact ht (hE.inj e ▸ hu)
  · exact fun h => ⟨E.dec k y, fun m => h ⟨_, m, (hE k y).2⟩, (hE k y).2⟩

theorem one_eq (hb : b < 2 ^ 128) (k : BitVec κ) (xs used : List Block) {E : Cipher κ 128} (hE : Valid E)
    (hn : (xs.reverse ++ used).Nodup) (hl : xs.length + used.length ≤ b) (F : Cipher κ 128 → List Block → Rat) :
    (drawT used (xs.map fun x => (k, x))).expect (fun t =>
        F (t.foldl Cipher.swapIn E) (xs.map ((t.foldl Cipher.swapIn E).enc k))) =
      (pairsP (used.map (E.enc k)) xs).expect fun l => F (program E k l) (l.map (·.2)) := by
  induction xs generalizing used E F with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at hn hl
    have hx := List.nodup_cons.1 (hn.sublist (List.sublist_append_right _ _))
    simp only [List.map_cons, drawT, pairsP, expect_bind, expect_pure, List.foldl_cons]
    rw [← step_map hE k hx.2 (by omega)]
    refine expect_congr_on (all_permStep (by omega)) fun t ht => ?_
    have hk := keeps hb (xs.map fun x => (k, x)) (x :: used) (E.swapIn (k, x, t))
      (by simpa only [List.map_map, Function.comp_def, List.map_id'] using hn)
      (by simp only [List.length_map, List.length_cons]; omega)
    have e1 : (E.swapIn (k, x, t)).enc k x = E.enc k t := by simp only [Cipher.swapIn, swap, ite_true]
    have e2 : (x :: used).map ((E.swapIn (k, x, t)).enc k) = E.enc k t :: used.map (E.enc k) := by
      rw [List.map_cons, e1]
      congr 1
      refine List.map_congr_left fun z hz => ?_
      have h1 : z ≠ x := fun e => hx.1 (e ▸ hz)
      have h2 : z ≠ t := fun e => ht (e ▸ hz)
      simp only [Cipher.swapIn, swap, h1, h2, ite_false, ite_true]
    have := ih (x :: used) (valid_swapIn hE (k, x, t)) hn (by simp only [List.length_cons]; omega)
      fun E' ys => F E' (E.enc k t :: ys)
    rw [e2] at this
    refine (expect_congr_on hk fun r hr => ?_).trans (this.trans ?_)
    · rw [hr k x List.mem_cons_self, e1]
    · rw [swapIn_eq hE]; rfl

def Near (k : BitVec κ) (xs : List Block) (l : List (Triple κ 128)) : Prop :=
  ∃ T ∈ l, T.1 = k ∧ (T.2.1 ∈ xs ∨ T.2.2 ∈ xs)

theorem keep {k : BitVec κ} {xs l} (h : ¬Near k xs l) (E : Cipher κ 128) :
    xs.map ((l.foldl Cipher.swapIn E).enc k) = xs.map (E.enc k) := by
  induction l generalizing E with
  | nil => rfl
  | cons T l ih =>
    rw [List.foldl_cons, ih fun ⟨U, m, e⟩ => h ⟨U, List.mem_cons_of_mem _ m, e⟩]
    refine List.map_congr_left fun z hz => ?_
    by_cases e : k = T.1
    · have h1 : z ≠ T.2.1 := fun u => h ⟨T, List.mem_cons_self, e.symm, .inl (u ▸ hz)⟩
      have h2 : z ≠ T.2.2 := fun u => h ⟨T, List.mem_cons_self, e.symm, .inr (u ▸ hz)⟩
      simp only [Cipher.swapIn, swap, h1, h2, ite_false, ite_self]
    · simp only [Cipher.swapIn, e, ite_false]

theorem near_append {k : BitVec κ} {xs l l'} : ind (Near k xs (l ++ l')) ≤ ind (Near k xs l) + ind (Near k xs l') :=
  Rat.le_trans (ind_mono fun ⟨T, m, e⟩ => (List.mem_append.1 m).imp (fun m => ⟨T, m, e⟩) fun m => ⟨T, m, e⟩) (ind_or_le _ _)

theorem step_hit (hb : b ≤ 2 ^ 50) {used : List Block} (hl : used.length ≤ b) (xs : List Block) :
    (permStep 128 used).expect (fun t => ind (t ∈ xs)) ≤ xs.length * (2 / 2 ^ 128) := by
  refine Rat.le_trans (expect_permStep_le (by omega) fun _ => ind_nonneg _) ?_
  have h1 : avg (fun t : Block => ind (t ∈ xs)) ≤ xs.length * (1 / 2 ^ 128) := by
    refine Rat.le_trans (avg_mono fun t => ind_mono (q := ∃ x ∈ xs, t = x) fun m => ⟨t, m, rfl⟩)
      (avg_ind_exists_le_mul _ _ fun x _ => ?_)
    rw [avg_ind_eq, card_bitVec, Rat.natCast_pow]; exact Rat.le_refl
  have hu : (used.length : Rat) ≤ 2 ^ 50 := by exact_mod_cast Nat.le_trans hl hb
  have h2 := inv_anti (a := 2 ^ 127) (b := 2 ^ 128 - used.length) (by decide +kernel) (by grind)
  have h3 : (2 : Rat) ^ 128 / (2 ^ 128 - used.length) ≤ 2 := by rw [Rat.div_def]; grind
  have := mul_le_mul' h3 h1 (avg_nonneg fun _ => ind_nonneg _) (by decide)
  grind

theorem near_drawT (hb : b ≤ 2 ^ 50) (k k' : BitVec κ) (xs ys used : List Block) (hd : ∀ y ∈ ys, y ∉ xs)
    (hl : ys.length + used.length ≤ b) :
    (drawT used (ys.map fun x => (k', x))).expect (fun l => ind (Near k xs l)) ≤
      ind (k' = k) * (ys.length * (xs.length * (2 / 2 ^ 128))) := by
  induction ys generalizing used with
  | nil => simp only [List.map_nil, drawT, expect_pure]; rw [ind_false (by simp [Near])]; simp
  | cons y ys ih =>
    simp only [List.map_cons, drawT, expect_bind, expect_pure, List.length_cons] at hl ⊢
    have a := ih (y :: used) (fun z m => hd z (List.mem_cons_of_mem _ m)) (by simp only [List.length_cons]; omega)
    have c := Rat.mul_le_mul_of_nonneg_left (step_hit hb (used := used) (by omega) xs) (ind_nonneg (k' = k))
    refine Rat.le_trans (expect_mono _ (g := fun t => ind (k' = k) * ind (t ∈ xs) +
      ind (k' = k) * (ys.length * (xs.length * (2 / 2 ^ 128)))) fun t => ?_) ?_
    · refine Rat.le_trans (expect_mono _ (g := fun l => ind (k' = k) * ind (t ∈ xs) + ind (Near k xs l)) fun l => ?_) ?_
      · refine Rat.le_trans (near_append (l := [(k', y, t)])) (Rat.add_le_add_right.2 ?_)
        rw [← ind_and]
        refine ind_mono fun ⟨T, m, e, o⟩ => ?_
        rw [List.mem_singleton.1 m] at e o
        exact ⟨e, o.resolve_left (hd y List.mem_cons_self)⟩
      · rw [expect_add, expect_const]; exact Rat.add_le_add_left.2 a
    · rw [expect_add, expect_const, expect_mul_left]
      push_cast; grind

theorem near_draws (hb : b ≤ 2 ^ 50) (k : BitVec κ) (xs : List Block) (yss : List (List Block))
    (hd : ∀ y ∈ yss.flatten, y ∉ xs) (hl : yss.flatten.length ≤ b) :
    (mapList (drawC κ) yss).expect (fun cs => ind (Near k xs (trs cs))) ≤
      yss.flatten.length * (xs.length * (2 / 2 ^ 128 * (1 / 2 ^ κ))) := by
  induction yss with
  | nil => simp only [mapList, expect_pure]; rw [ind_false (by simp [Near, trs])]; simp
  | cons ys yss ih =>
    simp only [List.flatten_cons, List.length_append, List.mem_append] at hd hl ⊢
    have a := ih (fun y m => hd y (.inr m)) (by omega)
    simp only [mapList_cons', drawC, expect_bind, expect_pure, expect_bits] at a ⊢
    refine Rat.le_trans (avg_mono (g := fun k' => ind (k' = k) * (ys.length * (xs.length * (2 / 2 ^ 128))) +
      yss.flatten.length * (xs.length * (2 / 2 ^ 128 * (1 / 2 ^ κ)))) fun k' => ?_) ?_
    · refine Rat.le_trans (expect_mono _ (g := fun t => ind (Near k xs t) +
        yss.flatten.length * (xs.length * (2 / 2 ^ 128 * (1 / 2 ^ κ)))) fun t => ?_) ?_
      · refine Rat.le_trans (expect_mono _ (g := fun cs => ind (Near k xs t) + ind (Near k xs (trs cs)))
          fun cs => near_append) ?_
        rw [expect_add, expect_const]; exact Rat.add_le_add_left.2 a
      · rw [expect_add, expect_const]
        exact Rat.add_le_add_right.2 (near_drawT hb k k' xs ys [] (fun y m => hd y (.inl m)) (by simp; omega))
    · rw [avg_add, avg_const, avg_mul_right, avg_ind_eq, card_bitVec, Rat.natCast_pow]
      push_cast
      generalize (2 : Rat) / 2 ^ 128 = u
      generalize (1 : Rat) / 2 ^ κ = v
      grind

theorem close_expect {α : Type} {P : α → Prop} {p : Prog Sig.empty α} (hp : All P p) {f g e : α → Rat}
    (h : ∀ a, P a → Close (f a) (g a) (e a)) : Close (p.expect f) (p.expect g) (p.expect e) := by
  have a := expect_mono_on hp (f := f) (g := fun a => g a + e a) fun a k => by have := (h a k).1; grind
  have c := expect_mono_on hp (f := g) (g := fun a => f a + e a) fun a k => by have := (h a k).2; grind
  rw [expect_add] at a c
  constructor <;> grind

theorem close_trans {x y z a a' : Rat} (h : Close x y a) (k : Close y z a') : Close x z (a + a') := by
  have := h.1; have := h.2; have := k.1; have := k.2
  constructor <;> grind

theorem close_mono {x y a a' : Rat} (h : Close x y a) (k : a ≤ a') : Close x y a' :=
  ⟨Rat.le_trans h.1 k, Rat.le_trans h.2 k⟩

abbrev drawO (κ : Nat) (xs : List Block) : Prog Sig.empty (BitVec κ × List (Block × Block)) :=
  (bits κ).bind fun k => (pairsP [] xs).bind fun l => .pure (k, l)

theorem all_close (hb : b ≤ 2 ^ 50) (xss : List (List Block)) {E : Cipher κ 128} (hE : Valid E) (hn : xss.flatten.Nodup)
    (hl : xss.flatten.length ≤ b) {M : Rat} {F : Cipher κ 128 → List (List Block) → Rat} (hF : ∀ E ys, 0 ≤ F E ys ∧ F E ys ≤ M) :
    Close ((mapList (drawC κ) xss).expect fun cs =>
        F ((trs cs).foldl Cipher.swapIn E) (outs cs ((trs cs).foldl Cipher.swapIn E)))
      ((mapList (drawO κ) xss).expect fun r => F (r.foldl (fun E a => program E a.1 a.2) E) (r.map fun a => a.2.map (·.2)))
      (xss.flatten.length * xss.flatten.length * (1 / 2 ^ 128 * (1 / 2 ^ κ) * M)) := by
  have M0 : 0 ≤ M := Rat.le_trans (hF E []).1 (hF E []).2
  have u0 : (0 : Rat) ≤ 1 / 2 ^ 128 * (1 / 2 ^ κ) * M := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel)
    (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide))))) M0
  induction xss generalizing E F with
  | nil => simp only [mapList, expect_pure, trs, outs]; constructor <;> simp [Rat.sub_self]
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.length_append] at hn hl ⊢
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hn
    let G (E' : Cipher κ 128) (ys : List Block) : Rat := (mapList (drawO κ) xss).expect fun r =>
      F (r.foldl (fun E a => program E a.1 a.2) E') (ys :: r.map fun a => a.2.map (·.2))
    have e (k : BitVec κ) := one_eq (b := b) (by omega) k xs [] hE (by simpa using (List.reverse_perm xs).nodup_iff.2 n1)
      (by simp; omega) G
    have step (k : BitVec κ) (E' : Cipher κ 128) (hE' : Valid E') : Close ((mapList (drawC κ) xss).expect fun cs =>
        F ((trs cs).foldl Cipher.swapIn E') (xs.map (((trs cs).foldl Cipher.swapIn E').enc k) ::
          outs cs ((trs cs).foldl Cipher.swapIn E'))) (G E' (xs.map (E'.enc k)))
        ((xs.length + xss.flatten.length : Nat) * (xs.length + xss.flatten.length : Nat) * (1 / 2 ^ 128 * (1 / 2 ^ κ) * M)) := by
      have a := close_expect (all_of_forall (P := fun _ => True) (fun _ => trivial) (mapList (drawC κ) xss))
        (f := fun cs => F ((trs cs).foldl Cipher.swapIn E') (xs.map (((trs cs).foldl Cipher.swapIn E').enc k) ::
          outs cs ((trs cs).foldl Cipher.swapIn E')))
        (g := fun cs => F ((trs cs).foldl Cipher.swapIn E') (xs.map (E'.enc k) :: outs cs ((trs cs).foldl Cipher.swapIn E')))
        (e := fun cs => M * ind (Near k xs (trs cs))) fun cs _ => by
          by_cases h : Near k xs (trs cs)
          · rw [ind_true h]
            have := hF ((trs cs).foldl Cipher.swapIn E') (xs.map (((trs cs).foldl Cipher.swapIn E').enc k) ::
              outs cs ((trs cs).foldl Cipher.swapIn E'))
            have := hF ((trs cs).foldl Cipher.swapIn E') (xs.map (E'.enc k) :: outs cs ((trs cs).foldl Cipher.swapIn E'))
            constructor <;> grind
          · rw [ind_false h, keep h]; constructor <;> grind
      rw [expect_mul_left] at a
      have a' := Rat.mul_le_mul_of_nonneg_left (near_draws hb k xs xss (fun y m m' => n3 y m' y m rfl) (by omega)) M0
      refine close_mono (close_trans (close_mono a a') (ih hE' n2 (by omega)
        (F := fun E' ys => F E' (xs.map _ :: ys)) fun _ _ => hF _ _)) ?_
      have := Rat.mul_nonneg (sq_pos (xs.length : Rat)) u0
      push_cast
      generalize (1 : Rat) / 2 ^ κ = v at *
      grind
    have := close_expect (all_of_forall (P := fun _ => True) (fun _ => trivial) (bits κ)) fun k _ =>
      close_expect (all_of_forall (P := fun _ => True) (fun _ => trivial) (drawT [] (xs.map fun x => (k, x)))) fun t _ =>
        step k (t.foldl Cipher.swapIn E) (valid_foldl hE t)
    simp only [expect_const, e] at this
    simpa only [mapList_cons', drawC, expect_bind, expect_pure, trs, outs, List.flatMap_cons, List.foldl_append, List.map_cons,
      List.foldl_cons, List.map_nil, G] using this

end
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

theorem valid_hRes (q) {E : C.Ciph} (hE : Valid E) : All (fun r => Valid r.2) (hRes C H q E) := by
  cases q with
  | ro q => exact hE
  | new mu sets => exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => valid_foldl hE _) _)) _)

theorem call_close (hb : b ≤ 2 ^ 50) {mu sets} (h1 : C.badNew n (.new mu sets) = false)
    (h2 : C.longNew b (.new mu sets) = false) {E : C.Ciph} (hE : Valid E) {F M} (hF : ∀ r, 0 ≤ F r ∧ F r ≤ M) :
    Close ((hRes C H (.new mu sets) E).expect F) ((hOut C H (.new mu sets) E).expect F)
      (b * b * (1 / 2 ^ 128 * (1 / 2 ^ C.P.lam)) * M) := by
  simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  simp only [longNew, decide_eq_false_iff_not, Nat.not_lt] at h2
  have M0 : 0 ≤ M := Rat.le_trans (hF ((0, []), E)).1 (hF _).2
  have u0 : (0 : Rat) ≤ 1 / 2 ^ 128 * (1 / 2 ^ C.P.lam) * M := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel)
    (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide))))) M0
  simp only [hRes, hOut, expect_bind, expect_pure]
  rw [← expect_const (bits 128) (_ * M)]
  refine close_expect (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun ivpre _ => ?_
  generalize ivOf C H ivpre mu = iv
  have es : (sets.map (ins iv)).flatten = ins iv sets.flatten := by rw [ins, List.map_flatten]; rfl
  have el : (sets.map (ins iv)).flatten.length ≤ b := by rw [es, ins, List.length_map]; exact h2
  have hn : (sets.map (ins iv)).flatten.Nodup := by
    rw [es, ins, List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun ha hb hne e => hne ?_) h1.1.2
    have := pi_ivAdd_inj iv (h1.2 _ ha).1 (h1.2 _ ha).2 (h1.2 _ hb).1 (h1.2 _ hb).2 e
    exact Prod.ext this.1 this.2
  have := all_close hb _ hE hn el (F := fun E' ys => F ((ivpre, ys), E')) fun _ _ => hF _
  have mm {β : Type} (f : List Block → Prog Sig.empty β) (l : List (List (Nat × Nat))) :
      mapList f (l.map (ins iv)) = mapList (fun s => f (ins iv s)) l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, mapList, ih]
  rw [mm, mm] at this
  refine close_mono this ?_
  rw [Rat.mul_assoc (b * b)]
  have el' := Rat.natCast_le_natCast.2 el
  exact Rat.mul_le_mul_of_nonneg_right (mul_le_mul' el' el' Rat.natCast_nonneg Rat.natCast_nonneg) u0

theorem run_close (hb : b ≤ 2 ^ 50) {β : Rat} (hβ : β = b * b * (1 / 2 ^ 128 * (1 / 2 ^ C.P.lam))) (β0 : 0 ≤ β)
    (B : C.QAdv C.MuSig d Bool) (qs : Nat) (h0 : B.Asks C.isNew qs)
    (h1 : B.Asks (C.badNew n) 0) (h2 : B.Asks (C.longNew b) 0) {E} (hE : Valid E) (ψ) :
    Close (runC H (hRes C H) Cipher.answer Cipher.answer B E ψ Kb)
      (runC H (hOut C H) Cipher.answer Cipher.answer B E ψ Kb) (qs * β * qnorm ψ) := by
  have q0 (j : Nat) : 0 ≤ j * β := Rat.mul_nonneg Rat.natCast_nonneg β0
  induction B generalizing qs E ψ with
  | pure a => have := Rat.mul_nonneg (q0 qs) (qnorm_nonneg ψ); simp only [runC, Kb]; constructor <;> grind
  | unif j k ih =>
    have a := avg_mono (g := fun i => runC H (hOut C H) Cipher.answer Cipher.answer (k i) E ψ Kb + qs * β * qnorm ψ)
      (f := fun i => runC H (hRes C H) Cipher.answer Cipher.answer (k i) E ψ Kb)
      fun i => by have := (ih i qs (h0 i) (h1 i) (h2 i) hE ψ).1; grind
    have c := avg_mono (g := fun i => runC H (hRes C H) Cipher.answer Cipher.answer (k i) E ψ Kb + qs * β * qnorm ψ)
      (f := fun i => runC H (hOut C H) Cipher.answer Cipher.answer (k i) E ψ Kb)
      fun i => by have := (ih i qs (h0 i) (h1 i) (h2 i) hE ψ).2; grind
    rw [avg_add, avg_const] at a c
    simp only [runC]
    constructor <;> grind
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
        have a := close_expect (valid_hRes (H := H) (.new mu sets) hE) fun r hr => ih r.1 j (b0 _) (b1 _) (b2 _) hr ψ
        rw [expect_const] at a
        have c := call_close (H := H) hb a1 a2 hE
          (F := fun r => runC H (hOut C H) Cipher.answer Cipher.answer (k r.1) r.2 ψ Kb) (M := qnorm ψ) fun r =>
          have t := runC_QF (H := H) (h := hOut C H) (Gc := Cipher.answer) (Gq := Cipher.answer) Kb_QF (k r.1) r.2
          ⟨t.nonneg ψ, t.le ψ⟩
        rw [← hβ] at c
        exact close_mono (close_trans a c) (by push_cast; grind)
    | call c => exact ih _ qs (h0 _) (h1 _) (h2 _) hE ψ
    | super u => rw [← qn_sup u E.answer ψ]; exact ih _ qs (h0 _) (h1 _) (h2 _) hE _
  | gate U hU k ih => exact close_mono (ih qs h0 h1 h2 hE _) (Rat.mul_le_mul_of_nonneg_left (hU ψ) (q0 qs))
  | measure f k ih =>
    have a := ih true qs (h0 _) (h1 _) (h2 _) hE (cut f true ψ)
    have c := ih false qs (h0 _) (h1 _) (h2 _) hE (cut f false ψ)
    have := a.1; have := a.2; have := c.1; have := c.2
    rw [← H3.qn_cut f ψ]
    simp only [runC]
    constructor <;> grind
  | qquery x put hk k ih =>
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h0 h1 h2
    rw [← H3.qn_put hk H ψ]
    exact ih qs h0 h1 h2 hE _

theorem permB (h : Hyp C H B p c qs n b K) {E} (hE : Valid E) :
    Close (valS C H (hRes C H) B E) (valS C H (hOut C H) B E) (qs * b * b / 2 ^ (C.P.lam + 128)) := by
  have β0 : (0 : Rat) ≤ b * b * (1 / 2 ^ 128 * (1 / 2 ^ C.P.lam)) := Rat.mul_nonneg (sq_pos _)
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))))
  refine close_mono (run_close h.b_le rfl β0 B qs h.new h.good h.short hE _) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left qn_qinit (Rat.mul_nonneg Rat.natCast_nonneg β0)) (Std.le_of_eq ?_))
  rw [Lean.Grind.Semiring.pow_add, Rat.div_def _ (_ * _), Rat.inv_mul_rev, Rat.div_def, Rat.div_def]
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = k
  generalize ((2 : Rat) ^ 128)⁻¹ = u
  grind

end Faest.QI.Perm
