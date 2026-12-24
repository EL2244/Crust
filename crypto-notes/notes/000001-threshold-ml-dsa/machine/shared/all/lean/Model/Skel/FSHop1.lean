import Model.Skel.FSModel
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

variable {Msg X Y W1 J I O KQ B F σ : Type}
  [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]

namespace Pubs
variable (P : Pubs Msg X Y W1 I B F)

theorem lazyG_close {pY : Rat} (hY : ∀ y, (unif P.uY).Pr (fun y' => decide (y' = y)) ≤ pY)
    (τ : Table X Y) (x : X) :
    Close ((τ.length + 1 : Nat) * pY) (lazy P.uY τ x) (P.lazyG τ x) := by
  have h0 : 0 ≤ pY := Rat.le_trans (E_nonneg _ (fun _ => ind_nonneg _)) (hY P.tr)
  intro g hg
  cases hx : look τ x with
  | some y =>
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := τ.length + 1)) h0
    simp only [lazy, lazyG, hx]; grind
  | none =>
    simp only [lazy, lazyG, hx, E_map, E_bind]
    have h1 : (unif P.uY).E (fun y => g (y, (x, y) :: τ))
        ≤ (unif P.uY).E (fun y => (if y ∈ P.tr :: τ.map Prod.snd then Dist.zero
            else Dist.pure (y, (x, y) :: τ)).E g
          + lsum (P.tr :: τ.map Prod.snd) (fun v => ind (decide (y = v)))) := by
      apply E_mono; intro y
      have hs : 0 ≤ lsum (P.tr :: τ.map Prod.snd) (fun v => ind (decide (y = v))) :=
        lsum_nonneg (fun _ _ => ind_nonneg _)
      split
      · rename_i hm
        have := le_lsum_of_mem (f := fun v => ind (decide (y = v))) (fun _ _ => ind_nonneg _) hm
        have := (hg (y, (x, y) :: τ)).2
        simp only [decide_true, ind_true, E_zero_dist] at *
        grind
      · rw [E_pure]; grind
    rw [E_add, E_lsum] at h1
    have h2 : lsum (P.tr :: τ.map Prod.snd) (fun v => (unif P.uY).E (fun y => ind (decide (y = v))))
        ≤ lsum (P.tr :: τ.map Prod.snd) (fun _ => pY) := lsum_le (fun v _ => hY v)
    rw [lsum_const] at h2
    simp only [List.length_cons, List.length_map] at h2
    grind

theorem E_implOpen_real (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat) (τ : Table X Y)
    (sg : List Msg) (i : Nat) (j : J) (m : Msg) (inp : I) (μ : Y) (ks : KR.σ)
    (l : List (σ × (J → Option Y))) (e) (hl : l[i]? = some e) (G) :
    ((P.implOpen (O := O) (KQ := KQ) τ sg i j m inp μ).run
        (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step (ks, l)).E G
      = (Bk.opn e.1 j inp).E (fun w => (condPass P.uY P.pass).E (fun cs =>
          (pickSim P.uY P.pass cs (P.pts μ inp w.1) []).E (fun u =>
            G ((.inr w.1, (u.2 ++ τ, if P.opened w.1 then m :: sg else sg)),
              (ks, l.set i (w.2, if P.opened w.1 then upd e.2 j (if u.1 then some cs else none)
                else e.2)))))) := by
  have hi : i < l.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hl; cases hl
  rw [E_comm]
  simp only [implOpen, run, E_bind, E_map, vecStep, hl]
  apply E_congr; intro cs
  apply E_congr; intro w
  cases ho : P.opened w.1 with
  | false => simp [run, pts, ho, pickSim]
  | true =>
    simp only [if_true, run, E_bind]
    apply E_congr; intro u
    cases u.1 with
    | true => simp [run]
    | false =>
      simp [run, List.getElem?_set_self hi, upd_upd]

theorem open_close {p : Rat} (hne : P.uY.filter P.pass ≠ []) (KR : Sys KQ B)
    (Bk : Block J I O Y B σ) (n : Nat)
    (hp : ∀ s j inp μ x, (Bk.opn s j inp).Pr (fun w => decide (x ∈ P.pts μ inp w.1)) ≤ p)
    (τ : Table X Y) (sg : List Msg) (i : Nat) (j : J) (m : Msg) (inp : I) (μ : Y) (ks : KR.σ)
    (l : List (σ × (J → Option Y))) (e) (hl : l[i]? = some e) :
    Close (τ.length * p)
      (((Bk.opn e.1 j inp).bind (fun w =>
          ((pickProg P.pass (P.pts μ inp w.1)).run (lazy P.uY) τ).map (fun u => (w, u)))).map
        (fun z => ((Sum.inr z.1.1 : Y ⊕ B),
          ((z.2.2, if P.opened z.1.1 then m :: sg else sg),
           (ks, l.set i (z.1.2, if P.opened z.1.1 then upd e.2 j z.2.1 else e.2))))))
      (((P.implOpen (O := O) (KQ := KQ) τ sg i j m inp μ).run
        (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step (ks, l)).map (fun r => (r.1.1, (r.1.2, r.2)))) := by
  have h := (reprog_step P.uY (Bk.opn e.1 j inp) (fun w => P.pts μ inp w.1)
    (fun w => pickProg P.pass (P.pts μ inp w.1)) (fun w => pickProg_asks _ _)
    (hp e.1 j inp μ) τ).kernel (fun z => Dist.pure ((Sum.inr z.1.1 : Y ⊕ B),
          ((z.2.2, if P.opened z.1.1 then m :: sg else sg),
           (ks, l.set i (z.1.2, if P.opened z.1.1 then upd e.2 j z.2.1 else e.2)))))
  refine h.congr (Eqv.refl _) (fun g => ?_)
  rw [E_map, P.E_implOpen_real KR Bk n τ sg i j m inp μ ks l e hl]
  simp only [E_bind, E_map, E_pure]
  apply E_congr; intro w
  rw [pick_law P.uY P.pass hne _ [] (by simp [look])]

/-- The additive loss of hop 1, for a table of length t, n hash calls and m calls of Open left. -/
def hop1Loss (L : Nat) (p pY : Rat) (t n m : Nat) : Rat :=
  (m * (t + n + (L + 1) * m + 1) : Nat) * p + ((n + m) * (t + n + (L + 1) * m + 1) : Nat) * pY

end Pubs

open Pubs in
theorem loss_key {p pY : Rat} (hp0 : 0 ≤ p) (hY0 : 0 ≤ pY) (a b c d : Nat) (h : a ≤ b) (h' : c ≤ d) :
    (a : Rat) * p + (c : Rat) * pY ≤ (b : Rat) * p + (d : Rat) * pY := by
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) hp0
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h') hY0
  grind

open Pubs in
theorem loss_nonneg {p pY : Rat} (hp0 : 0 ≤ p) (hY0 : 0 ≤ pY) (L t n m : Nat) :
    0 ≤ hop1Loss L p pY t n m :=
  Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hp0) (Rat.mul_nonneg Rat.natCast_nonneg hY0)

open Pubs in
theorem loss_hash {p pY : Rat} (hp0 : 0 ≤ p) (hY0 : 0 ≤ pY) (L t t' a m : Nat) (ht : t' ≤ t + 1) :
    ((t + 1 : Nat) : Rat) * pY + hop1Loss L p pY t' a m ≤ hop1Loss L p pY t (a + 1) m := by
  unfold hop1Loss
  have e : t' + a + (L + 1) * m + 1 ≤ t + (a + 1) + (L + 1) * m + 1 := by omega
  have e' : t + 1 ≤ t + (a + 1) + (L + 1) * m + 1 := by omega
  generalize t' + a + (L + 1) * m + 1 = u at *
  generalize t + (a + 1) + (L + 1) * m + 1 = v at *
  have := loss_key hp0 hY0 (m * u) (m * v) (t + 1 + (a + m) * u) ((a + 1 + m) * v)
    (Nat.mul_le_mul_left _ e) (by
      have := Nat.mul_le_mul_left (a + m) e
      rw [show a + 1 + m = (a + m) + 1 by omega, Nat.succ_mul]; omega)
  rw [Rat.natCast_add (t + 1), Rat.add_mul] at this
  generalize ((t + 1 : Nat) : Rat) * pY = z at *
  generalize ((m * u : Nat) : Rat) * p = z1 at *
  generalize (((a + m) * u : Nat) : Rat) * pY = z2 at *
  generalize ((m * v : Nat) : Rat) * p + (((a + 1 + m) * v : Nat) : Rat) * pY = z3 at *
  grind

open Pubs in
theorem loss_open {p pY : Rat} (hp0 : 0 ≤ p) (hY0 : 0 ≤ pY) (L t t' a m : Nat)
    (ht : t' ≤ t + 1 + L) :
    ((t + 1 : Nat) : Rat) * pY + ((t + 1 : Nat) : Rat) * p + hop1Loss L p pY t' a m
      ≤ hop1Loss L p pY t a (m + 1) := by
  unfold hop1Loss
  have e : t' + a + (L + 1) * m + 1 ≤ t + a + (L + 1) * (m + 1) + 1 := by
    rw [Nat.mul_succ]; omega
  have e' : t + 1 ≤ t + a + (L + 1) * (m + 1) + 1 := by omega
  generalize t' + a + (L + 1) * m + 1 = u at *
  generalize t + a + (L + 1) * (m + 1) + 1 = v at *
  have := loss_key hp0 hY0 (t + 1 + m * u) ((m + 1) * v) (t + 1 + (a + m) * u) ((a + (m + 1)) * v)
    (by have := Nat.mul_le_mul_left m e; rw [Nat.succ_mul]; omega)
    (by have := Nat.mul_le_mul_left (a + m) e
        rw [show a + (m + 1) = (a + m) + 1 by omega, Nat.succ_mul]; omega)
  rw [Rat.natCast_add (t + 1), Rat.natCast_add (t + 1), Rat.add_mul, Rat.add_mul] at this
  generalize ((t + 1 : Nat) : Rat) * pY = z at *
  generalize ((t + 1 : Nat) : Rat) * p = z0 at *
  generalize ((m * u : Nat) : Rat) * p = z1 at *
  generalize (((a + m) * u : Nat) : Rat) * pY = z2 at *
  generalize (((m + 1) * v : Nat) : Rat) * p + (((a + (m + 1)) * v : Nat) : Rat) * pY = z3 at *
  grind

namespace Pubs
variable (P : Pubs Msg X Y W1 I B F)

theorem step_kg (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat) (s) (q : KQ) :
    Eqv (P.realStep KR Bk s (.kg q)) (wrap P.impl (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step s (.kg q)) :=
  fun g => by simp only [realStep, wrap, impl, run, E_map, E_bind, E_pure]

theorem step_oth (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat) (s) (i : Nat) (o : O) :
    Eqv (P.realStep KR Bk s (.oth i o))
      (wrap P.impl (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step s (.oth i o)) :=
  fun g => by
    simp only [realStep, wrap, impl, run, E_map, E_bind, E_pure, vecStep]
    cases s.2.2[i]? <;> simp

theorem step_hash {pY : Rat} (hY : ∀ y, (unif P.uY).Pr (fun y' => decide (y' = y)) ≤ pY)
    (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat) (s) (x : X) :
    Close ((s.1.1.length + 1 : Nat) * pY) (P.realStep KR Bk s (.hash x))
      (wrap P.impl (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step s (.hash x)) :=
  ((P.lazyG_close hY s.1.1 x).kernel
    (fun r => Dist.pure ((Sum.inl r.1 : Y ⊕ B), ((r.2, s.1.2), s.2)))).congr
    (fun g => by simp only [realStep, E_map, E_bind, E_pure])
    (fun g => by simp only [wrap, impl, run, E_map, E_bind, E_pure])

theorem step_opn {p pY : Rat} (hne : P.uY.filter P.pass ≠ []) (hp0 : 0 ≤ p)
    (hY : ∀ y, (unif P.uY).Pr (fun y' => decide (y' = y)) ≤ pY)
    (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat)
    (hp : ∀ s j inp μ x, (Bk.opn s j inp).Pr (fun w => decide (x ∈ P.pts μ inp w.1)) ≤ p)
    (s) (i : Nat) (j : J) (msg : Msg) (inp : I) :
    Close ((s.1.1.length + 1 : Nat) * pY + (s.1.1.length + 1 : Nat) * p)
      (P.realStep KR Bk s (.opn i j msg inp))
      (wrap P.impl (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step s (.opn i j msg inp)) := by
  have hY0 : 0 ≤ pY := Rat.le_trans (E_nonneg _ (fun _ => ind_nonneg _)) (hY P.tr)
  cases hl : s.2.2[i]? with
  | none =>
    intro g hg
    have h1 := (wrap P.impl (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step s (.opn i j msg inp)).E_test_nonneg hg
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := s.1.1.length + 1)) hp0
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := s.1.1.length + 1)) hY0
    simp only [realStep, hl, E_zero_dist]
    exact Rat.add_nonneg h1 (Rat.add_nonneg h3 h2)
  | some e =>
    have h := (P.lazyG_close hY s.1.1 (P.muPt msg)).bind
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := s.1.1.length + 1)) hp0) (fun r hr =>
        (P.open_close hne KR Bk n hp r.2 s.1.2 i j msg inp r.1 s.2.1 s.2.2 e hl).mono
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (lazy_length hr)) hp0))
    refine h.congr (fun g => ?_) (fun g => ?_)
    · simp only [realStep, hl]
    · simp only [wrap, impl, run, E_map, E_bind]

theorem step_opn_length {L : Nat} (hL : ∀ inp b, (P.cands inp b).length ≤ L)
    (KR : Sys KQ B) (Bk : Block J I O Y B σ) (s) (i : Nat) (j : J) (msg : Msg) (inp : I) (r)
    (hr : (P.realStep KR Bk s (.opn i j msg inp)).Supp r) :
    r.2.1.1.length ≤ s.1.1.length + 1 + L := by
  simp only [realStep] at hr
  split at hr
  · obtain ⟨w, hw, _⟩ := hr; simp [Dist.zero] at hw
  · obtain ⟨r₀, h₀, hr⟩ := supp_bind hr
    obtain ⟨z, hz, rfl⟩ := supp_map hr
    obtain ⟨w, _, hz⟩ := supp_bind hz
    obtain ⟨u, hu, rfl⟩ := supp_map hz
    have h1 := lazy_length h₀
    have h2 := run_lazy_length _ _ (pickProg_budget P.pass _) r₀.2 hu
    have h3 : (P.pts r₀.1 inp w.1).length ≤ L := by
      unfold pts; split
      · simpa using hL inp w.1
      · simp
    show u.2.length ≤ _
    omega

theorem hop1 {α : Type} {p pY : Rat} {L : Nat} (hne : P.uY.filter P.pass ≠ []) (hp0 : 0 ≤ p)
    (hY : ∀ y, (unif P.uY).Pr (fun y' => decide (y' = y)) ≤ pY)
    (hL : ∀ inp b, (P.cands inp b).length ≤ L)
    (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat)
    (hp : ∀ s j inp μ x, (Bk.opn s j inp).Pr (fun w => decide (x ∈ P.pts μ inp w.1)) ≤ p)
    (T : Prog (AQ Msg X J I O KQ) (Y ⊕ B) α) (qH qS : Nat)
    (hH : Budget AQ.isHash T qH) (hS : Budget AQ.isOpen T qS)
    (s : Top Msg X Y × (KR.σ × List (σ × (J → Option Y)))) :
    Close (hop1Loss L p pY s.1.1.length qH qS) (T.run (P.realStep KR Bk) s)
      (T.run (wrap P.impl (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step) s) := by
  have hY0 : 0 ≤ pY := Rat.le_trans (E_nonneg _ (fun _ => ind_nonneg _)) (hY P.tr)
  refine compose_close AQ.isHash AQ.isOpen
    (fun (s : Top Msg X Y × (KR.σ × List (σ × (J → Option Y)))) n m =>
      hop1Loss L p pY s.1.1.length n m)
    (fun s n m => loss_nonneg hp0 hY0 L _ n m) ?_ T qH qS hH hS s
  intro s q a m ha hm
  cases q with
  | kg q =>
    refine ⟨0, Close.of_eqv (P.step_kg KR Bk n s q), loss_nonneg hp0 hY0 .., fun r hr => ?_⟩
    obtain ⟨t, _, rfl⟩ := supp_map hr
    rw [Rat.zero_add]; exact Rat.le_refl
  | oth i o =>
    refine ⟨0, Close.of_eqv (P.step_oth KR Bk n s i o), loss_nonneg hp0 hY0 .., fun r hr => ?_⟩
    obtain ⟨t, _, rfl⟩ := supp_map hr
    rw [Rat.zero_add]; exact Rat.le_refl
  | hash x =>
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by simp [AQ.isHash] at ha; omega⟩
    refine ⟨_, P.step_hash hY KR Bk n s x, ?_, fun r hr => ?_⟩
    · have h1 := loss_hash hp0 hY0 L s.1.1.length 0 a m (by omega)
      have h2 := loss_nonneg hp0 hY0 L 0 a m
      exact Rat.le_trans (by grind) h1
    · obtain ⟨t, ht, rfl⟩ := supp_map hr
      exact loss_hash hp0 hY0 L s.1.1.length _ a m (lazy_length ht)
  | opn i j msg inp =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [AQ.isOpen] at hm; omega⟩
    refine ⟨_, P.step_opn hne hp0 hY KR Bk n hp s i j msg inp, ?_, fun r hr => ?_⟩
    · have h1 := loss_open hp0 hY0 L s.1.1.length 0 a m (by omega)
      have h2 := loss_nonneg hp0 hY0 L 0 a m
      exact Rat.le_trans (by grind) h1
    · exact loss_open hp0 hY0 L s.1.1.length _ a m (P.step_opn_length hL KR Bk s i j msg inp r hr)

end Pubs
end Skel
