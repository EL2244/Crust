import Cost.Proof.Short.CodeCentre
import Cost.Proof.Short.CodeBack
import Cost.Proof.Short.CodeRest
/-! # The samplers, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Val Cost.Mldsa Cost.Ladder Finset
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

theorem ev_two {α β : Type} {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem ex_via {α β γ : Type} {O : Oracles} {x : α} {y : β} {r r' r''} {p : Prog O.Q O.R γ} {g : Code} {k : ℕ} (h : Ev O.library v x r c m)
    (h' : Ev O.library v y r' c' m') (hg : ∀ u w, r x u → r' y w → Ex O.library 0 O.port (pair u w) p r'' g k) :
    Ex O.library 0 O.port v p r'' (.comp g (.pair c c')) (m + m' + 1 + k + 1) :=
  Ex.from (h.two h') fun _ ⟨u, w, e, q, q'⟩ => e ▸ hg u w q q'
theorem casInt_le (t : Fin 512) : (casInt t).natAbs < 2 ^ 514 := by
  have a := Real.abs_cos_le_one (Real.pi * t / 256); have b := Real.abs_sin_le_one (Real.pi * t / 256)
  rw [abs_le] at a b
  have lo : -(2 : ℤ) ^ 513 ≤ casInt t := Int.le_floor.2 (by rw [cas]; push_cast; nlinarith [(by positivity : (0 : ℝ) < 2 ^ 512), pow_succ (2 : ℝ) 512])
  have hi : casInt t ≤ 2 ^ 513 := Int.floor_le_iff.2 (by rw [cas]; push_cast; nlinarith [(by positivity : (0 : ℝ) < 2 ^ 512), pow_succ (2 : ℝ) 512])
  omega
theorem basis_made : Made 265900 fun c => ∀ E v, Ev E v casInt casRep c 310000 := by
  have fit (t) : sized 518 (casInt t) (code (casInt t)) := ⟨rfl, code_int (casInt_le t)⟩
  have s : (code casInt).size ≤ 512 * 519 + 1 := by
    have := (code_of_many (many_code (l := List.ofFn casInt) (r := sized 518) fun x hx => by
      obtain ⟨t, rfl⟩ := (List.mem_ofFn ..).1 hx; exact fit t)).2
    rwa [List.length_ofFn] at this
  have : Sized (quote (code casInt)) (512 * 519 + 1) := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E v => ((⟨_, _, run_quote _ _ _, ⟨_, code_listed casInt, fit⟩, s⟩ : Ev E v casInt (listed (sized 518)) (quote (code casInt)) _).load
    fun z => ev_id z.ok).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def spectrumOf (F : Fix) (γ : Fin 256 → ℤ) : Spectrum := (casInt, den F γ, rootsBy F.Y F.A (den F γ))
theorem asIs_eq {α : Type} (x : α) : asIs x = x := Eq.refl x
theorem roots_eq (F : Fix) (d : Fin 256 → ℕ) (j : Fin 256) : rootsBy F.Y F.A d j = root F (d j) := by
  rw [rootsBy, asIs_eq, rootBy, root]
theorem home_eq (z : Fin 256 → ℤ) (k : Fin 256) : homeBy casInt z k = home z k / 2 ^ 778 := by rw [homeBy, asIs_eq, home]; rfl
theorem centres_eq (F : Fix) (γ : Fin 256 → ℤ) (z X : Vec n ℤ) : centres F γ z X = flat (polysBy (spectrumOf F γ) z X) := funext fun i => by
  rw [flat, polysBy, polyBy, spectrumOf, home_eq, centres, centrePoly]
  refine congrArg (home · i.modNat / 2 ^ 778) (funext fun j => ?_)
  rw [mixed, ← roots_eq]; rfl
theorem spectrum_made (F : Fix) (h : F.r ≤ 2 ^ 540 ∧ F.Y ≤ 2 ^ 540 ∧ F.A ≤ 2 ^ 540) : Made 270000 fun c => ∀ E γ w, table (sized 100) γ w →
    Ev E w (spectrumOf F γ) spectrum c 140610000000 := by
  have fit {x : ℕ} (h : x ≤ 2 ^ 540) : x.size + 1 ≤ 542 := Nat.succ_le_succ (Nat.size_le.2 (by omega))
  have : Sized (.num F.r) 542 := ⟨fit h.1⟩; have : Sized (.num F.Y) 542 := ⟨fit h.2.1⟩; have : Sized (.num F.A) 542 := ⟨fit h.2.2⟩
  apply Exists.intro
  refine ⟨fun E γ w p => ?_, ?_⟩
  · have last := fun y (q : both casRep (table (sized 638)) (casInt, den F γ) y) =>
      have T : Ev E y casInt casRep .fst 1 := ⟨_, _, rfl, q.1, le_rfl⟩
      have D : Ev E y (den F γ) (table (sized 638)) .snd 1 := ⟨_, _, rfl, q.2, le_rfl⟩
      have R := ((ev_num (E := E) (v := y) F.Y 542 (fit h.2.1)).two ((ev_num F.A 542 (fit h.2.2)).two D)).comp
        (e' := rootsBy F.Y F.A (den F γ)) (r' := table (sized 801))
        fun _ ⟨_, _, e, q, _, _, e', q', q''⟩ => roots_made.spec E _ _ _ _ (by subst e e'; exact ⟨q, q', q''⟩)
      (T.two (D.two R)).as (e' := spectrumOf F γ) (r' := spectrum) fun _ ⟨_, _, e, q, _, _, e', q', q''⟩ => by subst e e'; exact ⟨q, q', q''⟩
    have first := fun x (q : both casRep (table (sized 100)) (casInt, γ) x) =>
      have T : Ev E x casInt casRep .fst 1 := ⟨_, _, rfl, q.1, le_rfl⟩
      have G : Ev E x γ (table (sized 100)) .snd 1 := ⟨_, _, rfl, q.2, le_rfl⟩
      have D : Ev E x (den F γ) (table (sized 638)) _ _ :=
        (ev_num F.r 542 (fit h.1)).via (T.via G (forth_made.spec E _ _)) (den_made.spec E _ _)
      (T.two D).comp fun y ⟨_, _, e, q, q'⟩ => last y (by subst e; exact ⟨q, q'⟩)
    exact (((basis_made.spec E w).two (ev_id p)).comp fun x ⟨_, _, e, q, q'⟩ => first x (by subst e; exact ⟨q, q'⟩)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem fix_le {s y a B : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (hy : 800 ≤ y ∧ y ≤ 2 ^ 14) (ha : 1 ≤ a ∧ a ≤ 10) (hp : a ≤ Widths.post B s y) :
    (fix s y a).r ≤ 2 ^ 540 ∧ (fix s y a).Y ≤ 2 ^ 540 ∧ (fix s y a).A ≤ 2 ^ 540 := by
  have fit {x : ℝ} (h : x ≤ 2 ^ 28) : ⌊2 ^ 512 * x⌋₊ ≤ 2 ^ 540 := Nat.floor_le_of_le (by
    rw [Nat.cast_pow, Nat.cast_ofNat, show 540 = 512 + 28 from rfl, pow_add]; gcongr)
  have one : 1 ≤ s ^ 2 := by
    have c : 0 ≤ B / Widths.cont y := div_nonneg hB (by unfold Widths.cont; nlinarith)
    have := (Real.one_le_sqrt.1 (ha.1.trans hp))
    rw [one_le_inv₀ (by positivity)] at this
    exact (div_le_one (by positivity)).1 (by linarith)
  have y2 : y ^ 2 ≤ 2 ^ 28 := by nlinarith
  exact ⟨fit ((div_le_self (sq_nonneg _) one).trans y2), fit y2, fit (by nlinarith)⟩
attribute [local irreducible] restOf tab spectrumOf polysBy back gram fix
theorem part_made (s y a : ℝ) (hF : (fix s y a).r ≤ 2 ^ 540 ∧ (fix s y a).Y ≤ 2 ^ 540 ∧ (fix s y a).A ≤ 2 ^ 540) (hn : n ≤ 2 ^ 13) :
    ∀ k ∈ [5, 6], Made 2963500 fun c => ∀ (O : Oracles) (cs : Fin n → Fin 256 → ℤ) (h : Fin n → Vec k ℤ) u w,
    table ball cs u → table (table (sized 60)) h w →
    Ex O.library 0 O.port (pair u w) (sample (partLaw s y a cs h)) (table (sized 1800)) c (n * 1414100000 + 448300000000) := by
  intro k hk
  have B := back_made hn k hk; have C := centres_made k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have : Fixed k := ⟨⟩
  apply Exists.intro
  refine ⟨fun O cs h u w p p' => ?_, ?_⟩
  · have S := (evAfter ((gram_made hn).spec O.library cs u p) (v := pair u w) (c' := .fst) (k := 1) rfl).comp ((spectrum_made _ hF).spec _ _)
    have Z := B.spec O.library cs h u w p p'
    have SZ := ev_two S Z
    have rests (v : Val) (z : Held (table (sized 1800) : Rep (Vec k ℤ))) : Ex O.library 0 O.port (pair v z.w)
        (sample (each _ fun i => restOf a (z.a i))) (table (sized 1800)) _ _ :=
      Ex.alike (alike_each _ _) (Ex.each (s := fun _ => sized 1800) (hk := ⟨evFixedUpto⟩)
        (h := fun i => Ex.from (inferInstance : Ev _ _ (z.a i.a) _ _ _) ((rest_made a).spec O _)))
    have inner (z : Held (both spectrum (table (sized 100)) : Rep (Spectrum × Vec k ℤ))) (X : Held (table (sized 40) : Rep (Vec k ℤ))) :=
      Ex.once (fun C : Vec k ℤ => sample (each _ fun i => restOf a (C i)))
        ((inferInstance : Ev O.library (pair (pair (pair u w) z.w) X.w) (z.a.1, z.a.2, X.a) _ _ _).comp (C.spec _ _ _ _)) (rests _)
    have mid (z : Held (both spectrum (table (sized 100)) : Rep (Spectrum × Vec k ℤ))) := Ex.bind (p := sample (each _ fun _ => tab (gauss 64) 1152))
      (k := fun X => sample (each _ fun i => restOf a (flat (polysBy z.a.1 z.a.2 X) i))) (f := fun _ => table (sized 1800)) (h' := inner z)
    have all := Ex.once (fun z : Spectrum × Vec k ℤ => sample (each _ fun _ => tab (gauss 64) 1152) >>= fun X =>
      sample (each _ fun i => restOf a (flat (polysBy z.1 z.2 X) i))) SZ mid
    rw [partLaw]; simp only [centres_eq]
    refine (Ex.alike (alike_bind _ _) all).mono (fun _ _ => id) ?_
    have s : Nat.size 1280 = 11 ∧ Nat.size 1536 = 11 := by decide +kernel
    rcases hk with rfl | rfl <;> simp only [wd_eq, Nat.reduceMul, s] <;> omega
  · refine Sized.out.trans ?_
    rcases hk with rfl | rfl <;> decide +kernel
theorem half_made {α : Type} {r : Rep α} (hn : n ≤ 2 ^ 13) (f : Pair → α) (c : Code) (hc : c.size ≤ 1)
    (hf : ∀ E x w, pairOf 60 x w → Ev E w (f x) r c 1) :
    Made 60 fun c => ∀ E (h : Fin n → Pair) w, table (pairOf 60) h w → Ev E w (fun k => f (h k)) (table r) c (n * 150 + 30) := by
  have : Fixed n := ⟨⟩
  obtain ⟨s₁, s₂⟩ := wd_slots hn
  have : Sized (.num n) 15 := ⟨Nat.succ_le_succ s₁⟩; have : Sized c 1 := ⟨hc⟩
  apply Exists.intro
  refine ⟨fun E h w p => ?_, ?_⟩
  · have : Has _ h w := ⟨p⟩
    refine (evTable (N := n) (f := fun k => f (h k)) (hn := ⟨evFixedUpto⟩) (s := fun _ => r) (h := fun ⟨i, w, ok⟩ => by
      have : Has (sized 15) i w := ⟨sized_up s₂ ok⟩
      exact (inferInstance : Ev E _ (h i) _ _ _).comp (hf E _))).le ?_
    refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left n (show _ ≤ 150 by omega)) 1) s₂) 9 |>.trans (by omega)
  · exact Sized.out.trans (by decide +kernel)
attribute [local irreducible] partLaw hintLaw
theorem keyCode : KeyCode := fun W B n g => by
  have hn := g.counts.2.2
  have P := part_made _ _ _ (fix_le (Nat.cast_nonneg B) g.share.1 ⟨g.nonce.1, g.nonce.2.1⟩ (by norm_num) g.posterior.1) hn 5 (by simp)
  have P' := part_made _ _ _ (fix_le (Nat.cast_nonneg B) g.share.2.2.1 g.nonce.2.2 (by norm_num) g.posterior.2) hn 6 (by simp)
  have H := half_made (r := table (sized 60)) hn Prod.fst .fst le_rfl fun E x w p => ⟨_, _, rfl, p.1, le_rfl⟩
  have H' := half_made (r := table (sized 60)) hn Prod.snd .snd le_rfl fun E x w p => ⟨_, _, rfl, p.2, le_rfl⟩
  apply Exists.intro
  refine ⟨fun O cs w p => ?_, ?_⟩
  · have one (z : Held (table (pairOf 60) : Rep (Fin n → Pair))) := ex_via ((ev_id p).inRound (s := z.w))
      (evAfter (H.spec O.library z.a z.w z.ok) (v := pair w z.w) (c' := .snd) (k := 1) rfl) (P.spec O cs _)
    have two (z : Held (table (pairOf 60) : Rep (Fin n → Pair))) := ex_via ((ev_id p).inRound (s := z.w))
      (evAfter (H'.spec O.library z.a z.w z.ok) (v := pair w z.w) (c' := .snd) (k := 1) rfl) (P'.spec O cs _)
    have all := Ex.bind (k := fun h => sample (partLaw W.s1 W.y1 10 cs fun k => (h k).1) >>= fun ν₁ =>
        (fun ν₂ => ((ν₁, ν₂), h)) <$> sample (partLaw W.s2 W.y2 7.5 cs fun k => (h k).2))
      (f := fun _ => both (pairOf 1800) (table (pairOf 60))) (h := (hintCode W n hn).spec O cs w p) (h' := fun z =>
        Ex.bind (f := fun _ => both (pairOf 1800) (table (pairOf 60))) (h := one z) (h' := fun ν₁ =>
          Ex.map (s := fun _ => both (pairOf 1800) (table (pairOf 60))) (h := (two z).after (c' := .fst) rfl) (h' := fun ν₂ => inferInstance)))
    refine (Ex.alike ((alike_bind _ _).trans (Alike.bind_right _ fun h => (alike_bind _ _).trans (Alike.bind_right _ fun _ => alike_map _ _))) all
      (.mute _ fun _ _ _ => trivial)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Short
