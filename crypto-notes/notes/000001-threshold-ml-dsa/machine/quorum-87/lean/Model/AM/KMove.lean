import Model.AM.KWhere
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Sig.sumTo tab

/-- The amounts on the output values (b̂, sd, the masks of s, the slots of Γ and the bits) that move the outputs by Δ. -/
noncomputable def dK (Δ : Sec) (n : Nat) : FP :=
  if n < 86 then Δ.p (5518 + n) else if n < 98 then Δ.p (5506 + (n - 86)) else if n < 3938 then Δ.p (n - 98)
  else if n < 4263 then symV realC.ω (fun j => Δ.p (3840 + j)) (n - 3938) else Δ.p (5504 + (n - 4263))
/-- The exchange of the places a and b. -/
def swK (a b j : Id) : Id := if j = a then b else if j = b then a else j
/-- The places a and b exchange their blocks. -/
def swOm (a b : Id) (ω : Om) : Om := (ω.1, ω.2.1, fun x => ω.2.2 (swK a b x.1, x.2))
def sgn {F : Type} [Field F] (σ : Bool) : F := if σ then 1 else -1

section
variable (R : Par) (t : RunSt) (x : Fix) (i : Id) (Δ : Sec) (σ : Bool) (ω : Om)
/-- The changes of the late pads of j that keep its entry of round 24. -/
noncomputable def lateP (n : Nat) (j : Id) : FP :=
  - (R.wt ptP j * (Δ.p (idxK n) * mu R i σ (ptP j))) +
    (((Par.wide (R.viewAt ω t (swK R.i0 (R.addC i).i0 j)) n : Int) : FP) - ((Par.wide (R.viewAt ω t j) n : Int) : FP)) +
    sgn σ * ((if j = R.i0 then x.lead n else 0) - if j = (R.addC i).i0 then x.lead n else 0)
noncomputable def lateQ (n : Nat) (j : Id) : Fq :=
  R.wt ptQ j * (Δ.q n * mu R i σ (ptQ j)) +
    (((Par.wide (R.viewAt ω t j) n : Int) : Fq) - ((Par.wide (R.viewAt ω t (swK R.i0 (R.addC i).i0 j)) n : Int) : Fq))
def lateS {F : Type} [Field F] (u : Nat → Id → F) : Amt F := fun l a b n =>
  if l = .late ∧ n < 3926 then star (R.hon R.S) (u n) a b else 0
noncomputable def amtK : Strm :=
  ⟨fun l a b n => (coreAmt R t x.cs i σ (dK Δ) Δ.q ω).p l a b n + lateS R (lateP R t x i Δ σ ω) l a b n,
   fun l a b n => (coreAmt R t x.cs i σ (dK Δ) Δ.q ω).q l a b n + lateS R (lateQ R t i Δ σ ω) l a b n⟩
noncomputable def mvK : Om := tr (amtK R t x i Δ σ ω) (swOm R.i0 (R.addC i).i0 ω)
end
/-- **The move of a key generation.** -/
noncomputable def XK (R : Par) (t : RunSt) (x : Fix) (i : Id) (h : Sec) (ω : Om) : Om := mvK R t x i (x.mv.add h) true ω

theorem swK_swK (a b j : Id) : swK a b (swK a b j) = j := by
  unfold swK
  by_cases h1 : j = a <;> by_cases h2 : j = b <;> by_cases h3 : b = a <;> simp_all
theorem swOm_swOm (a b : Id) (ω : Om) : swOm a b (swOm a b ω) = ω := by
  obtain ⟨u, v, w⟩ := ω
  simp only [swOm, swK_swK]
theorem lsum_swK {F : Type} [Field F] {l : List Id} (hl : l.Nodup) {a b : Id} (ha : a ∈ l) (hb : b ∈ l) (g : Id → F) :
    lsum l (fun j => g (swK a b j) - g j) = 0 := by
  have e : ∀ j, g (swK a b j) - g j = (if j = a then g b - g a else 0) + if j = b then g a - g b else 0 := fun j => by
    unfold swK
    by_cases h1 : j = a
    · subst h1; by_cases h2 : j = b
      · subst h2; simp only [if_true]; grind
      · simp only [if_true, h2, if_false]; grind
    · by_cases h2 : j = b
      · subst h2; simp only [h1, if_true, if_false]; grind
      · simp only [h1, h2, if_false]; grind
  rw [lsum_congr fun j _ => e j, lsum_add, lsum_single hl ha fun _ _ x => if_neg x, lsum_single hl hb fun _ _ x => if_neg x,
    if_pos rfl, if_pos rfl]
  grind
theorem lateS_quiet {F : Type} [Field F] (R : Par) (u : Nat → Id → F) : Quiet R.C (lateS R u) := fun l a b n y => by
  unfold lateS; split
  · rename_i c
    rcases y with y | y | y
    · exact star_hon R _ _ (.inl y)
    · exact star_hon R _ _ (.inr y)
    · omega
  · rfl
theorem lateS_off {F : Type} [Field F] (R : Par) (u : Nat → Id → F) {l : Lab} (hl : l ≠ .late) (a b : Id) (n : Nat) :
    lateS R u l a b n = 0 := if_neg fun y => hl y.1

theorem isO_diff {n : Nat} {w : A FP} (h : IsO n w) (s s0 : Pl → FP) : w.eval s - w.eval s0 = s (.msk .O n) - s0 (.msk .O n) := by
  obtain ⟨z, rfl⟩ := h
  simp only [eval_add, eval_var, eval_cst]; grind
theorem linOut_K {R : Par} {i : Id} {t : RunSt} {c0 : List Common} (hk : R.kind = .keygen) (C : CoreM R i t c0) {Δ : Sec}
    (hs : Supp R c0 Δ) : linOut R c0 (dK Δ) Δ.q = Δ := by
  have z := sizes_kg (R := R)
  unfold Supp at hs; rw [if_pos hk] at hs
  have M := keygen_masks realC (R.zp c0)
  have lo : ∀ n, n < 4265 → fillP R c0 (dK Δ) (.inr n) = dK Δ n := fun n hn => C.lowP _ n (by omega)
  have mk : ∀ {n : Nat} {w : A FP}, IsO n w → n < 4167 → (w.eval fun x => fillP R c0 (dK Δ) (keygenPlace x)) -
      (w.eval fun _ => 0) = dK Δ (98 + n) := fun {n w} h hn => by
    rw [isO_diff h]
    show fillP R c0 (dK Δ) (.inr (98 + n)) - 0 = _
    rw [lo _ (by omega)]; grind
  unfold linOut
  rw [outOn_kg hk, outOn_kg hk]
  refine Sec.ext' (fun n => ?_) fun n => ?_
  · show (R.outK c0 _ _).p n - (R.outK c0 _ _).p n = _
    rw [outK_p, outK_p, plc_kg]
    unfold outKp
    by_cases c1 : n < 3840
    · rw [if_pos c1, if_pos c1, mk (M.1 n c1) (by omega), dK, if_neg (by omega), if_neg (by omega),
        if_pos (by omega), Nat.add_sub_cancel_left]
    rw [if_neg c1, if_neg c1]
    by_cases c2 : n < 3968
    · rw [if_pos c2, if_pos c2, gam_move realC rootOk_real _ _ _ (fun j => Δ.p (3840 + j)) (fun k hk' => ?_) (by omega),
        show 3840 + (n - 3840) = n by omega]
      rw [mk (M.2.1 k hk') (by omega), dK, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), show 98 + (3840 + k) - 3938 = k by omega]
    rw [if_neg c2, if_neg c2]
    by_cases c3 : n < 5504
    · rw [if_pos c3, if_pos c3, hs.1 n (by omega)]; grind
    rw [if_neg c3, if_neg c3]
    by_cases c4 : n < 5506
    · rw [if_pos c4, if_pos c4, mk (M.2.2 _ (by omega)) (by omega), dK, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show 5504 + (98 + (4165 + (n - 5504)) - 4263) = n by omega]
    rw [if_neg c4, if_neg c4]
    by_cases c5 : n < 5518
    · rw [if_pos c5, if_pos c5, lo _ (by omega), dK, if_neg (by omega), if_pos (by omega),
        show 5506 + (86 + (n - 5506) - 86) = n by omega]; grind
    rw [if_neg c5, if_neg c5]
    by_cases c6 : n < 5604
    · rw [if_pos c6, if_pos c6, lo _ (by omega), dK, if_pos (by omega), show 5518 + (n - 5518) = n by omega]; grind
    · rw [if_neg c6, if_neg c6, hs.1 n (by omega)]; grind
  · show (if n < 3926 then _ else 0) - (if n < 3926 then _ else 0) = _
    by_cases c : n < 3926
    · rw [if_pos c, if_pos c, C.lowQ _ n (by omega)]; grind
    · rw [if_neg c, if_neg c, hs.2 n (by omega)]; grind

end E2E.AD.MK
