import Cost.Proof.Leak.CodePick
/-! # Code for ladders, cells and Gaussian pairs -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
open Cost.Nilas (ex_bind')
open Cost.Short (ev_fst ev_ff ev_sf ev_both)
variable {E : Library} {v w : Val} {c c' : Code} {a b k m n : ℕ} {Q : Type} {R : Q → Type} {J : Port Q R}

/-- The window and the sums of the weights around 0. -/
def ready (a d : ℕ) : ℕ × ℕ × List ℕ := (window a d, sums (base a d (window a d)))
abbrev readied (T : ℕ) : Rep (ℕ × ℕ × List ℕ) := both (sized 15) (summed (2 * T + 1))
theorem ready_made : Made 1100 fun k => ∀ E (a d : ℕ) u w, sized 1050 a u → sized 1050 d w → a ≤ 2 ^ 18 * d →
    Ev E (pair u w) (ready a d) (readied (window a d)) k ((2 * window a d + 1) * 36410000 + 1800000) :=
  ⟨_, fun E a d u w p p' h => by
    have hT := window_small h
    have s : (2 * window a d + 1).size ≤ 16 := Nat.size_le.2 (by omega)
    have all := (window_made.spec E a d u w p p' h).keep fun z q => by
      have l := evAfter (v := pair (pair u w) z) (c' := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (k := 9)
        (base_made.spec E a d (window a d) (2 * window a d + 1) (pair u (pair w z)) ⟨p, p', q⟩ le_rfl (by omega)) rfl
      have r := (inferInstance : Ev E (pair (pair u w) z) (base a d (window a d)).reverse.reverse (many weight _) _ _)
      rw [List.reverse_reverse] at r
      exact ev_both (ev_snd q) (r.comp fun y t => sums_made.spec E (2 * window a d + 1) _ y t (by omega))
    exact all.le (by have := Nat.mul_le_mul_left (2 * window a d + 1) (show 5 + (2 * window a d + 1).size + 23 ≤ 44 by omega); omega),
    Sized.out.trans (by decide +kernel)⟩
abbrev marksOf (N : ℕ) : Rep (List Unit) := many (fun _ _ => True) N
theorem steps_made : Made 60 fun k => ∀ E (j : ℕ) w, upto 254 j w → Ev E w (List.replicate j ()) (marksOf 254) k 10000 :=
  ⟨_, fun E j w p => (Ev.upToBy (x := ([] : List Unit)) (m := 3) (c := .pair (.num 0) .snd) (fun i => marksOf i (List.replicate i ())) (ev_id p)
    (evNil (k := 0)) (fun _ => id) (fun i hi s h => ⟨_, _, rfl, many.cons trivial h, le_rfl⟩) fun _ h => h.le (by simpa using p.2)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
abbrev rise (x : ℤ) (_ : Unit) : Prog Q R ℤ := sample (centred 702 rung) >>= fun y => pure (4 * x + y)
theorem rise_mute : ∀ (l : List Unit) (x : ℤ), Mute (l.foldlM rise x : Prog Q R ℤ)
  | [], _ => trivial | _ :: l, _ => fun _ => rise_mute l _
theorem window_rung : window 576 1 = 702 := by decide +kernel
theorem climb_alike (p : PMF ℤ) : ∀ j, Alike (sample (climb p j) : Prog Q R ℤ) (sample p >>= fun x => (List.replicate j ()).foldlM rise x)
  | 0 => .refl _
  | j + 1 => by
    rw [climb, window_rung]
    refine (alike_bind _ _).trans ((Alike.bind (climb_alike p j) fun x => (alike_bind _ _).trans (Alike.bind_right _ fun y => .sure _ _)).trans ?_)
    simp only [List.replicate_succ', List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    exact Cost.bind_bind .. ▸ .refl _
theorem rise_made : Made 800 fun k => ∀ (x : ℤ) w z, readied 702 (702, sums rung) w → sized 526 x z → ∀ (Q : Type) (R : Q → Type) (J : Port Q R),
    Ex lib 0 J (pair w z) (rise x ()) (near (4 * x.natAbs + 703)) k 2028000 :=
  ⟨_, fun x w z p p' Q R J => by
    have draw := (centred_made.spec 702 _ rung w.fst w.snd p.1 p.2 le_rfl (by decide) Q R J).after (v := pair w z) (k := 5) (c' := .comp (.pair .fst .snd) .fst) rfl
    have last (g : Held (near (702 + 1))) := by
      have : Has _ x z := ⟨p'⟩; have : Has (sized 14) g.a g.w := ⟨g.ok.1 ▸ near_sized (k := 10) (by have := g.ok.2; omega)⟩
      exact (inferInstance : Ev lib (pair (pair w z) g.w) (4 * x + g.a) (sized _) _ _).as (e' := 4 * x + g.a) (r' := near (4 * x.natAbs + 703))
        fun _ q => ⟨q.1, by have := g.ok.2; omega⟩
    exact (ex_bind' (k := fun y => pure (4 * x + y)) draw fun g => Ex.pure (h := last g)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- On (the foot, the rung, the steps). -/
theorem climb_made : Made 1300 fun k => ∀ (T j : ℕ) l u w z, readied T (T, sums l) u → readied 702 (702, sums rung) w → marksOf 254 (List.replicate j ()) z → T ≤ 14366 →
    Draws (pair u (pair w z)) (climb (centred T l) j) (near (4 ^ j * (T + 240))) k ((2 * T + 1) * 1420 + j * 2030000 + 6000) :=
  ⟨_, fun T j l u w z p p' p'' hT Q R J => by
    have hj : j ≤ 254 := by simpa using p''.1
    have s : j.size ≤ 8 := Nat.size_le.2 (by omega)
    let v := pair u (pair w z)
    have all := ex_bind' (k := fun x => (List.replicate j ()).foldlM rise x) (((centred_made.spec T _ l u.fst u.snd p.1 p.2 le_rfl (by omega) Q R J).after (c' := .pair .fst .snd) (k := 3) rfl).after (v := v) (c' := .fst) (k := 1) rfl)
      fun x => Ex.fold (f := rise) (k := j) (n'' := 2029000) (fun i y t => t = code y ∧ y.natAbs + 235 ≤ 4 ^ (j - i) * (T + 240))
        (⟨_, _, rfl, p''.le (by simp), le_rfl⟩ : Ev lib (pair v x.w) (List.replicate j ()) (marksOf j) (.comp .snd (.comp .snd .fst)) 5)
        ((ev_snd x.ok).as fun _ q => ⟨q.1, by have := q.2; simp; omega⟩) fun i hi y t => by
          have hi : i < j := by simpa using hi
          have e : 4 ^ (j - i) = 4 * 4 ^ (j - (i + 1)) := by rw [show j - i = j - (i + 1) + 1 by omega, pow_succ']
          have big : 4 ^ (j - (i + 1)) * (T + 240) < 2 ^ 522 :=
            (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show _ ≤ 254 by omega)) (show _ ≤ 14606 by omega)).trans_lt (by norm_num)
          exact ((rise_made.spec y.a w y.w p' (y.ok.1 ▸ near_sized (k := 522) (by have := y.ok.2; omega)) Q R J).after (k := 13)
            (c' := .pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .snd .fst)) rfl).mono
              (fun g _ q => ⟨q.1, by have := y.ok.2; have := q.2; rw [e, Nat.mul_assoc]; omega⟩) (by decide)
    exact (Ex.alike (climb_alike _ j) all (.mute _ fun x => rise_mute _ x)).mono (fun y _ q => ⟨q.1, by have := q.2; simp at this; omega⟩)
      (by have := Nat.mul_le_mul_left j (show 2029000 + j.size + 23 ≤ 2030000 by omega); omega),
    Sized.out.trans (by decide +kernel)⟩
/-- Two ladders for all places. On (the first foot and steps, the second foot and steps, the rung). -/
theorem both_made : Made 2900 fun k => ∀ (T T' j j' b N : ℕ) l l' u z u' z' w, readied T (T, sums l) u → marksOf 254 (List.replicate j ()) z →
    readied T' (T', sums l') u' → marksOf 254 (List.replicate j' ()) z' → readied 702 (702, sums rung) w → T ≤ 14366 → T' ≤ 14366 →
    4 ^ j * (T + 240) < 2 ^ b → 4 ^ j' * (T' + 240) < 2 ^ b → (2 * T + 1) * 1420 + j * 2030000 ≤ N → (2 * T' + 1) * 1420 + j' * 2030000 ≤ N →
    Draws (pair (pair u z) (pair (pair u' z') w)) (indep₂ (fun _ => climb (centred T l) j) fun _ => climb (centred T' l') j') (pairOf (b + 4)) k
      (2816 * N + 20000000) :=
  ⟨_, fun T T' j j' b N l l' u z u' z' w p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₃ h₄ h₅ h₆ Q R J => by
    have one (i : Fin (5 * 256)) : Ex lib 0 J (pair (pair (pair u z) (pair (pair u' z') w)) (num i.val)) (sample (climb (centred T l) j)) (sized (b + 4)) _ (N + 6100) :=
      ((climb_made.spec T j l u w z p₁ p₅ p₂ h₁ Q R J).after (k := 13) (c' := .comp (.pair (.comp .fst .fst) (.pair (.comp .snd .snd) (.comp .snd .fst))) .fst) rfl).mono
        (fun _ _ q => q.1 ▸ near_sized (q.2.trans_lt h₃)) (by clear h₃ h₄; omega)
    have two (x : Val) (i : Fin (6 * 256)) : Ex lib 0 J (pair (pair (pair (pair u z) (pair (pair u' z') w)) x) (num i.val)) (sample (climb (centred T' l') j'))
        (sized (b + 4)) _ (N + 6100) :=
      ((climb_made.spec T' j' l' u' w z' p₃ p₅ p₄ h₂ Q R J).after (k := 15) (c' := .comp (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst))) (.comp .snd (.comp .fst .fst))) rfl).mono
        (fun _ _ q => q.1 ▸ near_sized (q.2.trans_lt h₄)) (by clear h₃ h₄; omega)
    have le : 2816 * (N + 6100) + 300000 ≤ 2816 * N + 20000000 := by clear * -; omega
    exact Ex.mono (ex_indep (p := fun _ => climb (centred T l) j) (p' := fun _ => climb (centred T' l') j') one two) (fun _ _ => id) le,
    Sized.out.trans (by decide +kernel)⟩
theorem rung_made : Made 1130 fun k => ∀ E v, Ev E v (702, sums rung) (readied 702) k 51200000000 :=
  ⟨_, fun E v => by
    have h := ready_made.spec E 576 1 (num 576) (num 1) ⟨rfl, by decide +kernel⟩ ⟨rfl, by decide +kernel⟩ (by decide)
    rw [ready, ← rung, window_rung] at h
    exact (evAfter (c' := .pair (.num 576) (.num 1)) (k := 14) h rfl).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- From the two feet and the numbers of steps. -/
theorem feet_made : Made 6500 fun k => ∀ (f f' : ℕ × ℕ) (j j' b K N : ℕ) w, both (both (both (sized 1050) (sized 1050)) (upto 254))
      (both (both (sized 1050) (sized 1050)) (upto 254)) ((f, j), f', j') w → f.1 ≤ 2 ^ 18 * f.2 → f'.1 ≤ 2 ^ 18 * f'.2 →
    let T := window f.1 f.2; let T' := window f'.1 f'.2; 2 * T + 1 + (2 * T' + 1) ≤ K → 4 ^ j * (T + 240) < 2 ^ b → 4 ^ j' * (T' + 240) < 2 ^ b →
    (2 * T + 1) * 1420 + j * 2030000 ≤ N → (2 * T' + 1) * 1420 + j' * 2030000 ≤ N →
    Draws w (indep₂ (fun _ => climb (centred T (base f.1 f.2 T)) j) fun _ => climb (centred T' (base f'.1 f'.2 T')) j') (pairOf (b + 4)) k
      (K * 36410000 + 2816 * N + 51300000000) :=
  ⟨_, fun f f' j j' b K N w p h h' hK h₃ h₄ h₅ h₆ Q R J => by
    have half (g : ℕ × ℕ) (i : ℕ) (z : Val) (q : both (both (sized 1050) (sized 1050)) (upto 254) (g, i) z) (e : g.1 ≤ 2 ^ 18 * g.2) :=
      (evAfter (v := z) (c' := .pair (.comp .fst .fst) (.comp .snd .fst)) (k := 7) (ready_made.spec lib g.1 g.2 _ _ q.1.1 q.1.2 e) rfl).two
        (evAfter (v := z) (c' := .snd) (k := 1) (steps_made.spec lib i _ q.2) rfl)
    let H := Code.pair (.comp ready_made.code (.pair (.comp .fst .fst) (.comp .snd .fst))) (.comp steps_made.code .snd)
    obtain ⟨_, n₁, r₁, ⟨u, z, rfl, a₁, a₂⟩, l₁⟩ := (half f j _ p.1 h).out
    obtain ⟨_, n₂, r₂, ⟨u', z', rfl, a₃, a₄⟩, l₂⟩ := (half f' j' _ p.2 h').out
    obtain ⟨y, n₃, r₃, a₅, l₃⟩ := (rung_made.spec lib w).out
    have e : run lib (.pair (.comp H .fst) (.pair (.comp H .snd) rung_made.code)) w = pure (pair (pair u z) (pair (pair u' z') y), 1 + n₁ + 1 + (1 + n₂ + 1 + n₃ + 1) + 1) := by
      change ((run lib H w.fst).bind _).bind _ = _
      rw [r₁]; change (((run lib H w.snd).bind _).bind _).bind _ = _
      rw [r₂]; change ((run lib rung_made.code w).bind _).bind _ = _
      rw [r₃]; rfl
    exact ((both_made.spec _ _ j j' b N _ _ u z u' z' y a₁ a₂ a₃ a₄ a₅ (window_small h) (window_small h') h₃ h₄ h₅ h₆ Q R J).after e).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem cellsCode : CellsCode := fun x hx => by
  obtain ⟨f, e⟩ : ∃ f, foot (x.1 * 4 ^ 512) x.2.1 254 = f := ⟨_, rfl⟩; obtain ⟨f', e'⟩ : ∃ f, foot (x.2.2.1 * 4 ^ 512) x.2.2.2 254 = f := ⟨_, rfl⟩
  simp only [cellsBy, ladder, e, e']
  have facts : (code ((f, 254), f', 254)).size ≤ 4300 ∧ (f.1.size < 1050 ∧ f.2.size < 1050 ∧ f'.1.size < 1050 ∧ f'.2.size < 1050) ∧ f.1 ≤ 2 ^ 18 * f.2 ∧ f'.1 ≤ 2 ^ 18 * f'.2 ∧
      window f.1 f.2 ≤ 11300 ∧ window f'.1 f'.2 ≤ 3500 := by
    subst e e'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨s, ⟨s₁, s₂, s₃, s₄⟩, h, h', t, t'⟩ := facts
  have : Sized (quote (code ((f, 254), f', 254))) 4300 := ⟨(size_quote _).trans_le s⟩
  have big (T : ℕ) (e : T ≤ 11300) : 4 ^ 254 * (T + 240) < 2 ^ 526 := (Nat.mul_le_mul_left _ (show _ ≤ 11540 by omega)).trans_lt (by norm_num)
  exact ⟨.comp feet_made.code (quote (code ((f, 254), f', 254))), fun v Q R J => ((feet_made.spec f f' 254 254 526 29602 547800000 (code ((f, 254), f', 254))
    ⟨⟨⟨sized_num.2 ⟨rfl, s₁⟩, sized_num.2 ⟨rfl, s₂⟩⟩, rfl, le_rfl⟩, ⟨sized_num.2 ⟨rfl, s₃⟩, sized_num.2 ⟨rfl, s₄⟩⟩, rfl, le_rfl⟩ h h' (by omega) (big _ t) (big _ (by omega)) (by omega) (by omega) Q R J).after
      (run_quote ..)).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
/-- The foot and the steps for the width of a given number. -/
theorem footOf_made : Made 300 fun k => ∀ E (m : ℕ) w, sized 32 m w → m ≤ 2 ^ 30 → let j := (m.size - 1) / 4
    Ev E w (foot (4096 * m) 25 j, j) (both (both (sized 1050) (sized 1050)) (upto 254)) k 30000 :=
  ⟨_, fun E m w p hm => by
    have s : m.size ≤ 31 := Nat.size_le.2 (by omega)
    have : Ev E w m.size (sized 7) _ _ := (ev_id p).bits.as fun _ q => q.1 ▸ held_lt (k := 6) (by omega)
    have j := (inferInstance : Ev E w ((m.size - 1) / 4) (sized _) _ _)
    have more (i : ℕ) (z : Val) (q : sized 7 i z) (hi : i ≤ 7) := by
      have : Has _ m w := ⟨p⟩; have : Has _ i z := ⟨q⟩
      have pw : Ev E (pair w z) (16 ^ i) (sized 30) _ _ := ((ev_num 1 2).shl (d := 28) (inferInstance : Ev E (pair w z) (4 * i) (sized _) _ _) (by omega)).as
        fun _ t => by rwa [one_mul, pow_mul] at t
      exact (inferInstance : Ev E (pair w z) ((5 * (4096 * m) - 192 * (16 ^ i - 1) * 25, 5 * 16 ^ i * 25), i) (both (both (sized _) (sized _)) (sized _)) _ _).as
        (e' := (foot (4096 * m) 25 i, i)) (r' := both (both (sized 1050) (sized 1050)) (upto 254))
        fun _ t => ⟨⟨sized_le (by decide +kernel) t.1.1, sized_le (by decide +kernel) t.1.2⟩, t.2.1, by omega⟩
    have all := j.keep fun z q => more _ z q (by omega)
    exact all.le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem foot_le {m : ℕ} (h : 10 ≤ m) (h' : m ≤ 2 ^ 30) : let j := (m.size - 1) / 4; let f := foot (4096 * m) 25 j
    j ≤ 7 ∧ f.1 ≤ 2 ^ 18 * f.2 ∧ window f.1 f.2 ≤ 1458 := by
  have s : m.size ≤ 31 := Nat.size_le.2 (by omega)
  have lt : m < 16 * 16 ^ ((m.size - 1) / 4) := (Nat.lt_size_self m).trans_le (by
    rw [← pow_succ', show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  simp only [foot]
  generalize 16 ^ ((m.size - 1) / 4) = P at *
  have d : (5 * (4096 * m) - 192 * (P - 1) * 25) / (5 * P * 25) ≤ 2621 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have := (Nat.sqrt_le_sqrt d).trans (show Nat.sqrt 2621 ≤ 51 by decide +kernel)
  exact ⟨by omega, by omega, by unfold window; omega⟩
theorem gaussCode : GaussCode :=
  ⟨_, fun m₁ m₂ h₁ h₂ h₃ h₄ Q R J => by
    obtain ⟨a₁, a₂, a₃⟩ := foot_le h₁ h₂; obtain ⟨b₁, b₂, b₃⟩ := foot_le h₃ h₄
    have big (j T : ℕ) (e : j ≤ 7) (e' : T ≤ 1458) : 4 ^ j * (T + 240) < 2 ^ 26 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) e) (show _ ≤ 1698 by omega)).trans_lt (by norm_num)
    exact (Ex.from (ev_both (evAfter (c' := .fst) (k := 1) (footOf_made.spec lib m₁ _ (held_lt (k := 31) (by omega)) h₂) rfl)
      (evAfter (c' := .snd) (k := 1) (footOf_made.spec lib m₂ _ (held_lt (k := 31) (by omega)) h₄) rfl)) fun w q =>
        feet_made.spec _ _ _ _ 26 5834 18400000 w q a₂ b₂ (by omega) (big _ _ a₁ a₃) (big _ _ b₁ b₃) (by omega) (by omega) Q R J).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Leak
