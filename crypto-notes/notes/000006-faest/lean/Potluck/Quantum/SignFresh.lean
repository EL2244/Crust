import Potluck.Quantum.SignHop
/-! The two ways in which the signer's hashed coins become fresh ones. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
variable {m d N : Nat} {α X R Y Z : Type}

theorem hidden {B T : Query → Bool} (hT : ∀ q, T q = false → B q = false) {H H' : Fn m} (h : ∀ q, B q = false → H' q = H q)
    {p : QProg (RO m) m d Bool} {n : Nat} (hp : p.AtMost T T n) (ψ) :
    Tri (p.run H' ψ b2r) (p.run H ψ b2r) 2 (n * mass B H p ψ) := by
  have nn : ∀ (n : Nat) (p : QProg (RO m) m d Bool) ψ, 0 ≤ (n : Rat) * mass B H p ψ := fun _ _ _ =>
    Rat.mul_nonneg Rat.natCast_nonneg (mass_nonneg ..)
  have qf := fun (G : Fn m) (p : QProg (RO m) m d Bool) => run_QF G p b2r_range
  induction p generalizing ψ n with
  | pure b => exact Tri.of_le' (b := (QProg.pure b).run H ψ b2r) Rat.le_refl ((qf H _).nonneg _) (nn ..)
  | unif j k ih => rw [mass, ← avg_mul_left]; exact Tri.avg fun i => ih i (hp i) ψ
  | gate U _ k ih => exact ih hp _
  | measure b k ih => rw [mass, Rat.mul_add]; exact (ih true (hp _) _).add (ih false (hp _) _)
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hp
    cases e : B q
    · rw [mass, ind_false (by simp [e]), Rat.zero_mul, Rat.zero_add]
      show Tri ((k (H' q)).run H' ψ b2r) _ _ _
      rw [h q e]; exact ih _ ((b _).mono (by split <;> omega)) ψ
    · refine Tri.of_le ?_ ((qf H _).nonneg _) (nn ..)
      have n1 : ((1 : Nat) : Rat) ≤ n := Rat.natCast_le_natCast.2 (a (by cases t : T q; rw [hT q t] at e; cases e; rfl))
      have := Rat.mul_le_mul_of_nonneg_right n1 (qnorm_nonneg ψ)
      have := (qf H' (.query q k)).le ψ; have := (qf H (.query q k)).nonneg ψ
      have := nn n (k (H q)) ψ; have := qnorm_nonneg ψ
      rw [mass, ind_true e]; clear ih nn qf b hp; grind
  | qquery x put hk k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hp
    show Tri (k.run H' (answer H' x put ψ) b2r) (k.run H (answer H x put ψ) b2r) _ _
    by_cases ht : QProg.touches T x = true
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := a ht; omega⟩
      rw [ite_eq_left ht] at b
      refine H3.tri_cs (((qf H' k).close _ _).of_one ?_) (ih (n := j) b _) (qnorm_nonneg _) (mass_nonneg ..) ((qf H k).nonneg _)
      refine Rat.le_trans (H3.put_diff hk (S := (B · = true)) (fun q e => h q (by simpa using e)) ψ) ?_
      rw [H3.onS, qnorm_eq, ← lsum_mul_left, ← lsum_mul_left]
      refine lsum_mono fun w _ => ?_
      clear ih nn qf
      by_cases e : B (x w) = true
      · rw [ind_true e]; simp only [cut, e, ite_true]; grind
      · rw [ind_false e]; simp [cut, e]
    · rw [ite_eq_right ht] at b
      rw [show answer H' x put ψ = answer H x put ψ from funext fun i => by simp only [answer, h _ (hT _ (untouched ht i))]]
      refine (ih b _).scale ?_
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (qnorm_nonneg (cut (fun w => B (x w)) true ψ))
      rw [mass]; clear ih nn qf; grind

theorem mass_any {ι : Type} (l : List ι) (B : ι → Query → Bool) (H : Fn m) (p : QProg (RO m) m d Bool) (ψ) :
    mass (fun q => l.any (B · q)) H p ψ ≤ lsum l fun i => mass (B i) H p ψ := by
  have e : ∀ q {z : Rat}, 0 ≤ z → ind (l.any (B · q) = true) * z ≤ lsum l fun i => ind (B i q = true) * z := fun q z hz => by
    rw [lsum_mul_right, ind_congr List.any_eq_true]; exact Rat.mul_le_mul_of_nonneg_right (ind_exists_le ..) hz
  have add : ∀ {a b c e : Rat}, a ≤ c → b ≤ e → a + b ≤ c + e := by clear e; grind
  induction p generalizing ψ with
  | pure b => simp only [mass, lsum_zero]; exact Rat.le_refl
  | unif n k ih => simp only [mass]; rw [← avg_lsum]; exact avg_mono fun i => ih i ψ
  | gate U _ k ih => exact ih _
  | measure b k ih => simp only [mass, lsum_add]; exact add (ih ..) (ih ..)
  | query q k ih => simp only [mass, lsum_add]; exact add (e q (qnorm_nonneg _)) (ih ..)
  | qquery x put _ k ih =>
    have c : ∀ (b : Fin d → Bool) w, cut b true ψ w * cut b true ψ w = ind (b w = true) * (ψ w * ψ w) := fun b w => by
      by_cases h : b w = true
      · rw [ind_true h]; simp [cut, h]
      · rw [ind_false h]; simp [cut, h]
    simp only [mass, lsum_add, qnorm_eq, c]
    exact add (by rw [lsum_comm]; exact lsum_mono fun w _ => e _ (sq_pos _)) (ih _)

theorem avg_at {ι : Type} [Enum ι] [Enum Y] [Nonempty Y] (i : ι) (f : Y → Rat) : avg (fun ω : ι → Y => f (ω i)) = avg f := by
  rw [avg_upd i]; simp only [upd_same, avg_const]

open Classical in
noncomputable def plant {ι : Type} (pt : ι → Query) (T : ι → BitVec m) (G : Fn m) : Fn m :=
  ovr (fun q => (if h : ∃ i, q = pt i then some (Classical.choose h) else none).map T) G

theorem plant_at {ι : Type} {pt : ι → Query} (hi : ∀ i j, pt i = pt j → i = j) (T) (G : Fn m) (i) : plant pt T G (pt i) = T i := by
  have h : ∃ j, pt i = pt j := ⟨i, rfl⟩
  simp only [plant, ovr, dite_eq_left h, ← hi _ _ (Classical.choose_spec h)]; rfl

theorem plant_off {ι : Type} {pt : ι → Query} (T) (G : Fn m) {q} (h : ¬ ∃ i, q = pt i) : plant pt T G q = G q := by
  simp only [plant, ovr, dite_eq_right h]; rfl

theorem Es_plant {ι : Type} [Enum ι] {pt : ι → Query} {L} (hL : ∀ i, pt i ∈ L) (f : Fn m → Rat) (H) :
    Es L f H = Es L (fun G => avg fun T => f (plant pt T G)) H := by
  rw [Es_avg]
  refine H3.Es_ovr _ pt (fun q i h => ?_) hL f H
  split at h <;> cases h
  rename_i h; exact Classical.choose_spec h

/-- The signer hashes a fresh secret `y` with public data, at most `N` times. -/
theorem hop [Enum Y] [Nonempty Y] [Enum Z] {T : Query → Bool} (pt : Y → Z → Query) (key : X → Z)
    (hi : ∀ y z y' z', pt y z = pt y' z' → y = y' ∧ z = z') (hT : ∀ y z, T (pt y z) = true) {len} (hl : ∀ y z, (pt y z).inp.length ≤ len)
    (post : X → BitVec m → Prog (RO m) R) (hpost : ∀ x a, (post x a).AtMost T 0) {g g' : X → Prog (RO m) R}
    (hg : ∀ H x f, (g x).ev H f = avg fun y => (post x (H (pt y (key x)))).ev H f)
    (hg' : ∀ H x f, (g' x).ev H f = avg fun a => (post x a).ev H f)
    {p : QProg (KSig m X R) m d Bool} {n : Nat} (hn : p.AtMost (onRO T) T n) (hN : p.AtMost Sum.isRight (fun _ => false) N)
    {t : Rat} (ht : 0 < t) :
    probQROM (given g p) ≤ (1 + t) * probQROM (given g' p) + (N + 1) * ((1 + 1 / t) * 4 * n * n + N + 1) / card Y := by
  classical
  obtain ⟨L, -, hL, w, w'⟩ := exists_list (given g p) (given g' p) len
  let P (F : Fin (N + 1) × Z → BitVec m) := fill (fun j x => post x (F (j, key x))) p 0
  let B (y : Y) (q : Query) : Bool := decide (∃ z, q = pt y z)
  let c : Rat := (1 + 1 / t) * 4 * n
  have t0 : 0 ≤ 1 + t := by grind
  have c0 : 0 ≤ c := Rat.mul_nonneg (by have := one_div_pos ht; grind) Rat.natCast_nonneg
  have real : probQROM (given g p) = avg fun ω : Fin (N + 1) → Y => E0 L fun H => (P fun i => H (pt (ω i.1) i.2)).run H (qinit d) b2r := by
    rw [probQROM_eq w]; unfold E0; rw [← Es_avg]
    exact Es_congr fun H => tape (fun y x => post x (H (pt y (key x)))) (hg H) hN 0 (by omega) _ _
  have ideal : probQROM (given g' p) = E0 L fun H => avg fun F => (P F).run H (qinit d) b2r := by
    rw [probQROM_eq w']
    refine Es_congr fun H => (tape (N := N) (fun (F : Z → BitVec m) x => post x (F (key x)))
      (fun x f => (hg' H x f).trans (avg_at (key x) _).symm) hN 0 (by omega) _ _).trans ?_
    exact avg_bij (fun (F : Fin (N + 1) → Z → BitVec m) (i : Fin (N + 1) × Z) => F i.1 i.2)
      (fun _ _ e => funext fun i => funext fun z => congrFun e (i, z)) (fun F => ⟨fun i z => F (i, z), rfl⟩) fun F => (P F).run H (qinit d) b2r
  have cnt : ∀ F, (P F).AtMost T T n := fun F => fill_count (fun _ _ => hpost ..) hn 0
  let M (y : Y) : Rat := E0 L fun H => avg fun F => mass (B y) H (P F) (qinit d)
  let Dup (ω : Fin (N + 1) → Y) : Prop := ∃ i ∈ List.finRange (N + 1), ∃ j ∈ List.finRange (N + 1), i ≠ j ∧ ω j = ω i
  have one : ∀ ω : Fin (N + 1) → Y, (E0 L fun H => (P fun i => H (pt (ω i.1) i.2)).run H (qinit d) b2r) ≤
      ind (Dup ω) + ((1 + t) * probQROM (given g' p) + c * lsum (List.finRange (N + 1)) fun i => M (ω i)) := fun ω => by
    by_cases dup : Dup ω
    · rw [ind_true dup, ← Rat.add_zero (E0 ..)]
      exact Rat.le_trans (Rat.add_le_add_right.2 (Es_le fun H => Rat.le_trans ((run_QF H _ b2r_range).le _) (qnorm_init_le d)))
        (Rat.add_le_add_left.2 (Rat.add_nonneg (Rat.mul_nonneg t0 (probQROM_nonneg _))
          (Rat.mul_nonneg c0 (lsum_nonneg fun _ _ => Es_nonneg fun _ => avg_nonneg fun _ => mass_nonneg ..))))
    have inj : ∀ i j : Fin (N + 1) × Z, pt (ω i.1) i.2 = pt (ω j.1) j.2 → i = j := fun i j e =>
      Prod.ext (Classical.byContradiction fun ne => dup ⟨_, List.mem_finRange _, _, List.mem_finRange _, ne, (hi _ _ _ _ e).1.symm⟩) (hi _ _ _ _ e).2
    rw [ind_false dup, Rat.zero_add, ideal, E0, Es_plant (pt := fun i : Fin (N + 1) × Z => pt (ω i.1) i.2) fun _ => hL _ (hl ..)]
    simp only [M, E0, ← Es_lsum, ← avg_lsum, ← Es_mul_left, ← avg_mul_left, ← Es_add, ← avg_add]
    refine Es_mono fun G => avg_mono fun F => ?_
    rw [show (fun i : Fin (N + 1) × Z => plant _ F G (pt (ω i.1) i.2)) = F from funext (plant_at inj F G)]
    refine Rat.le_trans (hidden (B := fun q => (List.finRange (N + 1)).any fun i => B (ω i) q) (H := G)
      (fun q e => List.any_eq_false.2 fun i _ b => by obtain ⟨z, rfl⟩ := of_decide_eq_true b; rw [hT] at e; cases e)
      (fun q e => plant_off F G fun ⟨i, b⟩ => List.any_eq_false.1 e i.1 (List.mem_finRange _) (decide_eq_true ⟨i.2, b⟩)) (cnt F) _ t ht)
      (Rat.add_le_add_left.2 (Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (mass_any _ (fun i => B (ω i)) G (P F) _) c0)))
    simp only [c, Rat.mul_assoc]; rw [← Rat.mul_assoc 2 2, show (2 : Rat) * 2 = 4 by decide +kernel]; exact Rat.le_refl
  have hM : avg M ≤ n / card Y := by
    refine div_le_div_right' Rat.natCast_nonneg ?_
    simp only [M, E0, ← Es_lsum, ← avg_lsum]
    refine Es_le fun H => avg_le fun F => Rat.le_trans (mass_sum (fun q => ?_) H (cnt F) _) ?_
    · by_cases h : ∃ y z, q = pt y z
      · obtain ⟨y, z, rfl⟩ := h
        rw [ind_true (hT y z)]
        exact lsum_ind_le_length (s := [y]) Enum.nodup fun b _ hb => by
          obtain ⟨z', e⟩ := of_decide_eq_true hb; exact List.mem_singleton.2 (hi _ _ _ _ e).1.symm
      · rw [lsum_congr fun y _ => ind_false fun b => h ⟨y, of_decide_eq_true b⟩, lsum_zero]; exact ind_nonneg _
    · have := Rat.mul_le_mul_of_nonneg_left (qnorm_init_le d) (Rat.natCast_nonneg (a := n)); rwa [Rat.mul_one] at this
  have hD : avg (fun ω => ind (Dup ω)) ≤ (List.finRange (N + 1)).length * ((List.finRange (N + 1)).length * (1 / card Y)) :=
    avg_ind_exists_le_mul _ _ fun i _ => avg_ind_exists_le_mul _ _ fun j _ => by
      rw [avg_upd j]
      refine avg_le fun ω => avg_ind_le_of_unique fun a b ha hb => ?_
      rw [upd_same, upd_ne _ _ ha.1] at ha hb; exact ha.2.trans hb.2.symm
  rw [real]
  refine Rat.le_trans (avg_mono one) ?_
  simp only [avg_add, avg_const, avg_mul_left, avg_lsum, avg_at _ M, lsum_const]
  have := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left hM (Rat.natCast_nonneg (a := (List.finRange (N + 1)).length))) c0
  refine Rat.le_trans (Rat.add_le_add_right.2 hD) (Rat.le_trans (Rat.add_le_add_left.2 (Rat.add_le_add_left.2 this)) ?_)
  simp only [List.length_finRange, Rat.natCast_add, c, Rat.div_def]
  clear this hD hM one cnt ideal real hg hg' hi
  generalize (card Y : Rat)⁻¹ = u; generalize t⁻¹ = v
  grind

/-! ### A private random function is a table of fresh values -/
variable [BEq X] [LawfulBEq X]

def recall (remember : Bool) : Handler (KSig m X R) (KSig m X R) (List (X × R))
  | .inl q, tb => (ask (S := KSig m X R) (.inl q)).bind fun a => .pure (a, tb)
  | .inr x, tb => match tb.lookup x with
    | some r => .pure (r, tb)
    | none => (ask (S := KSig m X R) (.inr x)).bind fun r => .pure (r, if remember then (x, r) :: tb else tb)

def memo (b : Bool) (p : QProg (KSig m X R) m d α) (tb : List (X × R)) : QProg (KSig m X R) m d α :=
  (p.simulate (recall b) (fun _ _ => none) tb).bind (.pure ·.1)

omit [LawfulBEq X] in
theorem memo_coin (b x) (k : R → QProg (KSig m X R) m d α) (tb) : memo b (.query (.inr x) k) tb =
    match tb.lookup x with
    | some r => memo b (k r) tb
    | none => .query (.inr x) fun r => memo b (k r) (if b then (x, r) :: tb else tb) := by
  simp only [memo, QProg.simulate, recall]; cases tb.lookup x <;> rfl

theorem lazy [Enum X] {H : Fn m} {g : X → Prog (RO m) R} (v : X → BitVec m → R) (hg : ∀ x f, (g x).ev H f = avg fun a => f (v x a))
    (p : QProg (KSig m X R) m d α) (tb ψ K) : (given g (memo true p tb)).runK H ψ K =
      avg fun T : X → BitVec m => (given (fun x => .pure ((tb.lookup x).getD (v x (T x)))) p).runK H ψ K := by
  induction p generalizing ψ tb with
  | pure a => exact (avg_const _).symm
  | unif j k ih => exact (avg_congr fun r => ih r tb ψ).trans (avg_comm _)
  | gate U _ k ih => exact ih tb _
  | qquery x put _ k ih => exact ih tb _
  | measure b k ih => refine Eq.trans ?_ (avg_add ..).symm; erw [← ih true, ← ih false]; rfl
  | query q k ih =>
    cases q with
    | inl q => exact ih _ tb ψ
    | inr x =>
      simp only [memo_coin, given_coin, ev_pure]
      cases e : tb.lookup x with
      | some r => exact ih r tb ψ
      | none =>
        simp only [given_coin, hg, ih, ite_true, Option.getD_none]
        rw [avg_upd x, avg_comm]
        refine avg_congr fun T => avg_congr fun a => ?_
        rw [upd_same]
        refine congrArg (fun g => (given g (k (v x a))).runK H ψ K) (funext fun y => ?_)
        by_cases h : y = x
        · subst h; simp [e, upd_same]
        · rw [H3.lk_ne h, upd_ne _ _ h]

/-- The signer reads points that nobody else reads. -/
theorem hop_private [Enum X] {V : Query → Bool} (pt : X → Query) (hi : ∀ x y, pt x = pt y → x = y) (hV : ∀ x, V (pt x) = true)
    {len} (hl : ∀ x, (pt x).inp.length ≤ len) (v : Fn m → X → BitVec m → R) (hv : ∀ H G, (∀ q, V q = false → H q = G q) → v H = v G)
    {g g' : X → Prog (RO m) R} (hg : ∀ H x f, (g x).ev H f = f (v H x (H (pt x))))
    (hg' : ∀ H x f, (g' x).ev H f = avg fun a => f (v H x a)) {p : QProg (KSig m X R) m d Bool} (hp : p.AtMost (onRO V) V 0) :
    probQROM (given g p) = probQROM (given g' (memo true p [])) := by
  obtain ⟨L, -, hL, w, w'⟩ := exists_list (given g p) (given g' (memo true p [])) len
  rw [probQROM_eq w, probQROM_eq w', E0, Es_plant (pt := pt) fun _ => hL _ (hl _)]
  refine Es_congr fun G => Eq.trans (avg_congr fun T => ?_) (lazy (v G) (hg' G) p [] _ _).symm
  have off : ∀ q, V q = false → plant pt T G q = G q := fun q e => plant_off T G fun ⟨x, h⟩ => by rw [h, hV] at e; cases e
  exact given_congr off (fun x f => by rw [hg, plant_at hi, hv _ _ off]; rfl) hp _ _

end Faest.Quantum.Sign
