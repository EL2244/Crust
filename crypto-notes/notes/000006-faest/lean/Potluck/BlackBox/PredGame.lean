import Potluck.Spec.BlackBoxPred
import Potluck.BlackBox.Mean
/-! A union bound over the presignature at which the predictor wins. -/
namespace Faest.BlackBox.Pred
open Prog hiding pure bind
open Single.Detach (Det det_pure det_mapList)
variable {C : Ctx} {α β : Type} {N m : Nat}

abbrev Fixed (q : Query) : Prop := isRandom q.tag = false

theorem fixed_hash (t : Tag) (inp n) (h : isRandom t = false := by rfl) : Det Fixed (C.hash t inp n) := ⟨h, fun _ => trivial⟩

theorem fixed_preSign (k pk r iv) : Det Fixed (C.preSign k pk r iv) := by
  have uh (iv) : Det Fixed (C.uhash iv) := by
    unfold Ctx.uhash; split
    · trivial
    · exact fixed_hash .H0 _ _
  have coms (l) : Det Fixed (C.hashComs l) := (det_mapList (fun _ => fixed_hash .H1 _ _) _).bind fun _ => fixed_hash .H1 _ _
  have h5 (iv e l) : Det Fixed (C.h5 iv e l) := fixed_hash .H5 _ _
  unfold Ctx.preSign Ctx.label
  simp only [bind_eq, pure_eq]
  exact (fixed_hash .Hlbl _ _).bind fun _ => (fixed_hash .H4 _ _).bind fun _ => (uh _).bind fun _ => (coms _).bind fun _ =>
    (det_mapList (fun _ => (h5 _ _ _).bind fun _ => (h5 _ _ _).bind fun _ => det_pure _) _).bind fun _ =>
    (fixed_hash .H21 _ _).bind fun _ => (fixed_hash .H22 _ _).bind fun _ => det_pure _

theorem fix_seeded (H H' : Hash C.P.M) (k pk) : fix (merge H H') (seededPresig C k pk) = fix H (seededPresig C k pk) := by
  have e (r iv) : ev (merge H H') (C.preSign k pk r iv) = ev H (C.preSign k pk r iv) :=
    ev_congr (fixed_preSign ..) fun q (h : _ = _) => by simp [merge, h]
  simp only [seededPresig, bind_eq, pure_eq, fix_bind, fix_bits, fix_pure, fix_det _ (fixed_preSign ..), e]

theorem EH_expect (l) (p : Prog Sig.empty α) (F : α → Hash m → Rat) :
    EH l (fun H => p.expect (F · H)) = p.expect fun a => EH l (F a) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih => simp only [EH, ih, expect_avg_comm]

theorem mean_expect (p : Prog Sig.empty α) {F : α → Hash m → Rat} {x : α → Rat} (h : ∀ a, Mean (F a) (x a)) :
    Mean (fun H => p.expect (F · H)) (p.expect x) := by
  suffices ∃ l₀ : List Query, All (fun a => ∀ l, l₀ ⊆ l → EH l (F a) = x a) p by
    obtain ⟨l₀, h⟩ := this
    exact ⟨l₀, fun l hl => (EH_expect ..).trans (expect_congr_on h fun a ha => ha l hl)⟩
  induction p with
  | pure a => exact h a
  | unif n k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨(List.finRange _).flatMap f, fun i => (hf i).mono fun a ha l hl =>
      ha l fun q hq => hl (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hq⟩)⟩
  | query q => exact nomatch q

theorem resample (p : Prog Sig.empty α) {n j : Nat} (hj : j < n) (F : Vector α n → Rat) :
    (vec p n).expect F = p.expect fun x => (vec p n).expect fun v => F (v.set j x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [vec, expect_bind, expect_pure]
    by_cases h : j < n
    · rw [ih h]
      have (v : Vector α n) (a x) : (v.push a).set j x = (v.set j x).push a := by ext i hi; grind
      simp only [this]
    · have (v : Vector α n) (a x) : (v.push a).set j x = v.push x := by ext i hi; grind
      simp only [this, expect_const]
      exact expect_comm ..

theorem before_congr (j : Fin N) {root root' : Fin N → C.Key} (h : ∀ i, i ≠ j → root i = root' i) (X l) :
    guessesBefore C j root X l = guessesBefore C j root' X l := by
  induction X generalizing l with
  | pure a => rfl
  | unif n k ih => simp only [guessesBefore, ih]
  | query q k ih =>
    cases q <;> simp only [guessesBefore, ih]
    split
    · rfl
    · next e => rw [h _ e]

theorem before_length (j : Fin N) (root) {X : Prog (PredSig C N) Unit} {g} (h : X.AtMost PredQ.isGuess g) (l) :
    All (·.length ≤ l.length + g) (guessesBefore C j root X l) := by
  induction X generalizing l g with
  | pure a => exact Nat.zero_le _
  | unif n k ih => exact fun i => ih i (h i) l
  | query q k ih =>
    have h := atMost_query.1 h
    cases q with
    | ro q => exact fun x => ih x (h.2 x) l
    | guess a =>
      exact (ih () (g := g - 1) (h.2 ()) (a :: l)).mono fun _ e => by have := h.1 rfl; rw [List.length_cons] at e; omega
    | reveal i =>
      rw [guessesBefore]; split
      · exact Nat.le_add_right _ _
      · exact ih _ (h.2 _) l

theorem all_lift {S S' : Sig} {P : α → Prop} {p : Prog S α} (h : All P p) (g : (q : S.Q) → Prog S' (S.R q)) :
    All P (p.lift g) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact all_bind.2 (all_of_forall (fun r => ih r (h r)) _)

theorem guesses_length {P : Predictor C N} {g} (h : Guesses C P g) (H k pk j pub) :
    All (·.length ≤ g) (guessesFor C H P k pk j pub) := by
  simp only [guessesFor, bind_eq, pure_eq]
  refine all_bind.2 (all_of_forall (fun ps => ?_) _)
  exact ((all_lift (before_length j _ (h ..) []) _).simulate _ _).bind fun r hr => all_pure.2 (by simpa using hr)

theorem won_le (H : Hash C.P.M) (ps : Vector (C.Key × C.Presig) N) (X : Prog (PredSig C N) Unit) (s : PredState C N) :
    val H (X.simulate (predOracles C ps) s) (fun r => ind (r.2.won = true)) ≤ ind (s.won = true) +
      lsum (List.finRange N) fun j => ind (j ∉ s.revealed) *
        val H (guessesBefore C j (ps[·].1) X s.guesses) fun l => ind (ps[j].2.a ∈ l) := by
  induction X generalizing s with
  | pure a =>
    simp only [simulate_pure, guessesBefore, val_pure, ind_false List.not_mem_nil, Rat.mul_zero, lsum_zero, Rat.add_zero,
      Rat.le_refl]
  | unif n k ih =>
    simp only [simulate_unif, guessesBefore, val_unif]
    refine Rat.le_trans (avg_mono fun i => ih i s) ?_
    simp only [avg_add, avg_const, avg_lsum, avg_mul_left, Rat.le_refl]
  | query q k ih =>
    cases q with
    | ro q => exact ih (H q) s
    | guess a => exact ih () { s with guesses := a :: s.guesses }
    | reveal i =>
      refine Rat.le_trans (ih ps[i].1
        { s with revealed := i :: s.revealed, won := s.won || (i ∉ s.revealed ∧ ps[i].2.a ∈ s.guesses) }) ?_
      have e := lsum_ite_eq (Enum.nodup (α := Fin N) : (List.finRange N).Nodup) i
        fun j => ind (j ∉ s.revealed) * ind (ps[j].2.a ∈ s.guesses)
      rw [ite_eq_left (Enum.complete i)] at e
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      refine Rat.le_trans (Rat.add_le_add_right.2 (ind_or_le ..)) ?_
      rw [ind_and, ← e, Rat.add_assoc]
      refine Rat.add_le_add_left.2 (Single.Detach.le_of_eq_le (lsum_add (List.finRange N) _ _).symm (lsum_mono fun j _ => ?_))
      rw [guessesBefore]
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h, ind_false (p := j ∉ i :: s.revealed) (by simp [h]), Rat.zero_mul, Rat.add_zero]
        exact Rat.le_refl
      · rw [ite_eq_right h, ite_eq_right h, Rat.zero_add, ind_congr (show j ∉ i :: s.revealed ↔ j ∉ s.revealed by simp [Ne.symm h])]
        exact Rat.le_refl

/-- The chance that `a` is among the guesses for presignature `j`, given its public part. -/
noncomputable def hit (H : Hash C.P.M) (P : Predictor C N) (kp : C.Key × PK C.P) (j : Fin N) (pa : C.Pub × Vector C.K 7) : Rat :=
  (guessesFor C H P kp.1 kp.2 j pa.1).expect fun l => ind (pa.2 ∈ l)

theorem union_bound (H : Hash C.P.M) (P : Predictor C N) : probMixed H (predGame C N P) ≤
    lsum (List.finRange N) fun j => (C.keyGen (S := Sig.empty)).expect fun kp =>
      val H (C.freshPresig kp.1 kp.2) fun p => hit H P kp j (p.pub, p.a) := by
  have e (kp : C.Key × PK C.P) (j) : val H (C.freshPresig kp.1 kp.2) (fun p => hit H P kp j (p.pub, p.a)) =
      (vec (fix H (seededPresig C kp.1 kp.2)) N).expect fun ps =>
        ex (mixed H (guessesBefore C j (ps[·].1) (P kp.1 kp.2 (ps.map (·.2.pub))) [])) fun l => ind (ps[j].2.a ∈ l) := by
    have : ∀ F : C.Presig → Rat, val H (C.freshPresig kp.1 kp.2) F = val H (seededPresig C kp.1 kp.2) fun x => F x.2 :=
      fun F => by simp only [Ctx.freshPresig, seededPresig, bind_eq, pure_eq, val_bind, val_pure]
    rw [resample _ j.isLt, this, val, ← fix_vec]
    refine congrArg _ (funext fun x => ?_)
    simp only [hit, guessesFor, bind_eq, pure_eq, expect_bind, expect_pure]
    refine congrArg _ (funext fun ps => ?_)
    rw [before_congr j (root' := fun i => (ps.set j x)[i].1) fun i h => by
      simp [Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne h.symm)]]
    simp only [ex, wp, Fin.getElem_fin, Vector.getElem_set_self, Vector.map_set]
  simp only [e, probMixed_eq]
  refine (mean_mixed ..).le (Mean.lsum (fun j => mean_expect _ fun kp => mean_expect _ fun ps => mean_mixed ..) _) fun H' => ?_
  simp only [← expect_lsum, predGame, bind_eq, pure_eq, val_bind, val_pure]
  refine expect_mono (C.keyGen (S := Sig.empty)) fun kp => ?_
  rw [val, fix_vec, fix_seeded]
  refine expect_mono _ fun ps => Rat.le_trans (won_le ..) ?_
  simp only [ind_false Bool.false_ne_true, ind_true List.not_mem_nil, Rat.zero_add, Rat.one_mul, Rat.le_refl]

end Faest.BlackBox.Pred
