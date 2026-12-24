import Glaze.Game.Proof.Line.ToolsNum
/-! # Code for coins, uniform integers and loops -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Nilas (lib)
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' c'' : Cost.Code} {a b k m m' m'' n N : ℕ} {r : Rep α}
open Cost.Leak (held_lt weight_sized exp_made expNeg ex_map)
open Cost.Nilas (ex_bind')

/-- A code that plays the draw on any port. -/
abbrev Plays (v : Val) (p : PMF α) (r : Rep α) (c : Cost.Code) (n : ℕ) : Prop := Cost.Leak.Draws v p r c n
theorem Plays.mono {p : PMF α} {r' : Rep α} (h : Plays v p r c m) (hr : ∀ x w, r x w → r' x w) (le : m ≤ n) : Plays v p r' c n :=
  fun Q R J => (h Q R J).mono hr le

/-! ## Coins -/
theorem chance_made : Cost.Made 100 fun c => ∀ (a b n : ℕ) u w, sized n a u → sized n b w → Plays (.pair u w) (chance a b) (sized 2) c (10 * n + 100) := by
  apply Exists.intro
  refine ⟨fun a b n u w p p' Q R J => ?_, ?_⟩
  · have : Has _ a u := ⟨p⟩; have : Has _ b w := ⟨p'⟩
    have s := (sized_num.1 p').2; have := Nat.size_le_size (Nat.sub_le b 1)
    have H : Ev lib (.pair u w) (b - 1) (fun k z => z = .pair (num 0) (num k)) _ _ :=
      ((ev_num 0 1).two (inferInstance : Ev lib (.pair u w) (b - 1) (sized _) _ _)).as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g.1, g'.1]; rfl
    have D₀ : Ex lib 0 J (.pair (num 0) (num (b - 1))) (sample (Common.unif (Fin (b - 1 + 1)))) (sized n) (.draw 0) (n + 1) :=
      (Ex.coded (l := Common.unif (Fin (b - 1 + 1))) (r := sized n) (Dice.below (.pair (num 0) (num (b - 1)))).1 fun x _ => sized_num.2 ⟨rfl, by
        have := Nat.size_le_size (Nat.le_of_lt_succ x.isLt); omega⟩).mono (fun _ _ => id) (by rw [(Dice.below _).2]; simp only [Val.snd, Val.size]; omega)
    have D := Ex.from H fun z e => (show z = _ from e) ▸ D₀
    exact (Ex.alike (alike_map _ _) (ex_map (f := fun x : Fin (b - 1 + 1) => decide (x.val < a)) (r' := sized 2) D fun z => inferInstance)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem coin_made : Cost.Made 900 fun c => ∀ (y : ℤ) n w, int n y w → Plays w (coin y) (sized 2) c (34500000 + 10 * n) := by
  apply Exists.intro
  refine ⟨fun y n w p Q R J => ?_, ?_⟩
  · have : Has _ y w := ⟨p⟩
    have e : expNeg (min y.toNat (2 ^ 650)) = expNeg y.toNat := by simp only [expNeg, min_assoc, min_self]
    have X := ((inferInstance : Ev lib w (min y.toNat (2 ^ 650)) (sized _) _ _).comp fun z q => exp_made.spec lib _ z
      (q.1 ▸ sized_le (by decide) (held_lt (k := 651) ((min_le_right ..).trans_lt (by norm_num))))).as (e' := expNeg y.toNat) (r' := sized 642) fun _ q => e ▸ weight_sized q
    exact (Ex.from (X.two (inferInstance : Ev lib w (2 ^ 640) (sized 642) _ _)) fun _ ⟨u, u', e, q, q'⟩ => e ▸ chance_made.spec _ _ 642 u u' q q' Q R J).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On ((v, x), a Boolean), keeps x. -/
abbrev keptCode : Cost.Code := .ite .snd (.pair (.num 1) (.comp .snd .fst)) (.num 0)
theorem ev_kept {x : α} {t : Bool} {u : Val} (h : r x w) (h' : sized 2 t u) : Ev E (.pair (.pair v w) u) (if t then some x else none) (maybe r) keptCode 8 := by
  rw [h'.1]; cases t
  exacts [⟨_, _, run_else rfl rfl, rfl, by decide⟩, ⟨.pair (num 1) w, _, run_then rfl (fun e => by cases e) rfl, ⟨rfl, h⟩, by decide⟩]
/-- On (the exponent, the value). -/
theorem keep_made : Cost.Made 1000 fun c => ∀ (α : Type) (r : Rep α) (y : ℤ) (x : α) n u w, int n y u → r x w →
    Plays (.pair u w) (keepBy y x) (maybe r) c (34500100 + 10 * n) :=
  ⟨_, fun α r y x n u w p p' Q R J => (Ex.alike (alike_map _ _) (ex_map (r' := maybe r) ((coin_made.spec y n u p Q R J).after (v := .pair u w) (c' := .fst) (k := 1) rfl)
    fun z => ev_kept p' z.ok)).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
/-- On (the number of bits, the lower end). -/
theorem even_made : Cost.Made 300 fun c => ∀ (lo : ℤ) (k n : ℕ) w, k < 2 ^ 20 → k + 4 ≤ n → int n lo w →
    Plays (.pair (num k) w) (evenBy lo k) (fun z u => int (n + 1) z u ∧ lo ≤ z ∧ z < lo + 2 ^ k) c (20 * n + 300) := by
  apply Exists.intro
  refine ⟨fun lo k n w hk hn p Q R J => ?_, ?_⟩
  · have D : Ex lib 0 J (.pair (num k) w) (sample (Common.unif (Fin (2 ^ k)))) (sized n) (.comp (.draw 1) (.pair .snd .fst)) _ :=
      (Ex.coded (l := Common.unif (Fin (2 ^ k))) (r := sized n) (Flips.bits (.pair w (num k))).1 fun x _ => sized_le (by omega) (held_lt x.isLt)).after (k := 3) rfl
    rw [(Flips.bits _).2] at D
    have all := ex_map (f := fun x : Fin (2 ^ k) => lo + x.val) (r' := fun z u => int (n + 1) z u ∧ lo ≤ z ∧ z < lo + 2 ^ k) D fun z => by
      have : Has _ lo w := ⟨p⟩
      have h := (inferInstance : Ev lib (.pair (.pair (num k) w) z.w) (if lo < 0 then diff z.a.val lo.natAbs else ((lo.natAbs + z.a.val : ℕ) : ℤ)) (sized _) _ _)
      rw [show (if lo < 0 then diff z.a.val lo.natAbs else ((lo.natAbs + z.a.val : ℕ) : ℤ)) = lo + z.a.val by unfold diff; split_ifs <;> omega] at h
      have l : ((z.a.val : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast z.a.isLt
      refine h.as fun u q => ⟨⟨q.1, q.1 ▸ ?_⟩, by omega, by omega⟩
      have s := size_int lo; have s' := size_int (lo + z.a.val); have := p.1 ▸ p.2; have := Nat.size_le.2 z.a.isLt
      by_cases e : lo < 0
      · rcases le_total lo.natAbs z.a.val with g | g
        · have := Nat.size_le_size (show (lo + z.a.val).natAbs ≤ z.a.val by omega); omega
        · have := Nat.size_le_size (show (lo + z.a.val).natAbs ≤ lo.natAbs by omega); omega
      · have := size_add (show (lo + z.a.val).natAbs ≤ lo.natAbs + z.a.val by omega); have := s'.2.2 (by omega); omega
    exact (Ex.alike (alike_map _ _) all).mono (fun _ _ => id) (by simp only [Val.snd, Val.nat]; omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Loops -/
abbrev loopBody (c : Cost.Code) : Cost.Code := .comp (.pair (.ite .snd (.num 0) (.num 1)) .id) (.pair .fst (.comp c .fst))
theorem run_loopBody (s : Val) : run E (loopBody c) (.pair v s) = (run E c v).bind fun y =>
    .ret (.pair (num (if y.1 = num 0 then 1 else 0)) (.pair v y.1), y.2 + if y.1 = num 0 then 11 else 10) := by
  simp only [run]
  change (((run E c v).bind _).bind _).bind _ = _
  simp only [bind_bind]
  refine congrArg _ (funext fun y => ?_)
  change Prog.bind (Prog.bind (Prog.bind (if y.1 = num 0 then _ else _) _) _) _ = _
  split_ifs <;> exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_zero, Nat.size_one]; omega))
theorem again_loop {p : PMF (Option α)} {last : α} (h : Ex E 0 J v (sample p) (maybe r) c m) : ∀ k ≤ n,
    Cost.Sim 0 J (fun x (y : Val × ℕ) g => (y.1.snd ≠ num 0 ∧ r x y.1.snd.snd ∨ x = last ∧ y.1 = .pair v (num 0)) ∧ y.2 + g ≤ k * (m + n.size + 11) + 1)
      (sample (Heavy.loop p (pure last) k)) (again (run E (loopBody c)) k (.pair v (num 0)))
  | 0, _ => .alike ⟨.sure last _, .mute _ trivial⟩ (.refl _) (.ret ⟨.inr ⟨rfl, rfl⟩, by simp⟩)
  | k + 1, hk => by
    refine .alike ⟨alike_bind _ _, .mute _ Silent.out⟩ (.refl _) ?_
    rw [Cost.again, run_loopBody]
    refine Cost.Sim.bind (h.out.right' _) ?_
    rintro o _ g ⟨y, ⟨h1, h2⟩, rfl⟩
    have := Nat.size_le_size hk
    change Cost.Sim _ _ _ _ (Prog.bind (if num (if y.1 = num 0 then 1 else 0) = num 0 then _ else _) _)
    cases o with
    | none =>
      have e : y.1 = num 0 := h1
      rw [if_neg (by simp [e])]
      simp only [e, if_true]
      exact (again_loop h k (by omega)).right _ fun x z g' ⟨h3, h4⟩ => ⟨h3, by simp only [Nat.succ_mul]; omega⟩
    | some x =>
      have e : y.1 ≠ num 0 := fun e => absurd (e ▸ h1.1) (by simp [Val.fst])
      rw [if_pos (by simp [e])]
      exact .alike ⟨.sure x _, .mute _ trivial⟩ (.refl _) (.ret ⟨.inl ⟨e, h1.2⟩, by simp only [e, if_false, Nat.succ_mul]; omega⟩)
/-- The loop, on (the number of rounds, the input). -/
def loopOn (c c' : Cost.Code) : Cost.Code :=
  .comp (.ite .snd (.comp .snd .snd) (.comp c' .fst)) (.comp (.loop (loopBody c)) (.pair .fst (.pair .snd (.num 0))))
instance [h : Sized c a] [h' : Sized c' b] : Sized (loopOn c c') (a + b + 30) := ⟨by
  unfold loopOn; exact Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)⟩
theorem ex_loopOn {p : PMF (Option α)} {last : α} (h : Ex E 0 J v (sample p) (maybe r) c m) (h' : Ev E v last r c' m') :
    Ex E 0 J (.pair (num n) v) (sample (Heavy.loop p (pure last) n)) r (loopOn c c') (n * (m + n.size + 11) + m' + 15) := ⟨by
  obtain ⟨u, j, g1, g2, g3⟩ := h'.out
  rw [← Cost.Sim.bind_ret (sample _), loopOn, run, run]
  change Cost.Sim _ _ _ _ (Prog.bind (Prog.bind (again (run E (loopBody c)) n (.pair v (num 0))) _) _)
  refine Cost.Sim.bind ((again_loop h n le_rfl).right' _) ?_
  rintro x _ g ⟨y, ⟨⟨h1, h2⟩ | ⟨rfl, h2⟩, h3⟩, rfl⟩
  · change Cost.Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1.snd = num 0 then _ else _) _) _)
    rw [if_neg h1]
    exact .ret ⟨h2, by simp only [Nat.size_zero]; omega⟩
  · change Cost.Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1.snd = num 0 then Prog.bind (run E c' y.1.fst) _ else _) _) _)
    rw [h2, if_pos (show (Val.pair v (num 0)).snd = num 0 from rfl), Val.fst, g1]
    exact .ret ⟨g2, by simp only [Nat.size_zero]; omega⟩⟩
/-- The loop of the sampler. -/
def loopCode (n : ℕ) (c c' : Cost.Code) : Cost.Code := .comp (loopOn c c') (.pair (.num n) .id)
instance [h : Sized c a] [h' : Sized c' b] : Sized (loopCode n c c') (a + b + n.size + 60) := ⟨by unfold loopCode; exact Sized.out.trans (by omega)⟩
theorem ex_loop {p : PMF (Option α)} {last : α} (h : Ex lib 0 J v (sample p) (maybe r) c m) (h' : Ev lib v last r c' m') :
    Ex lib 0 J v (sample (Heavy.loop p (pure last) n)) r (loopCode n c c') (n * (m + 4 * n.size + 60) + m' + n.size + 60) :=
  ((ex_loopOn h h').after (c' := .pair (.num n) .id) (k := n.size + 1 + 1 + 1) rfl).mono (fun _ _ => id) (by
    have := Nat.mul_le_mul_left n (show m + n.size + 11 ≤ m + 4 * n.size + 60 by omega); omega)
abbrev tryCode (c c' : Cost.Code) : Cost.Code := .comp (.comp keptCode (.pair .id c')) (.pair .id c)
theorem ex_try {p : PMF α} {ok : α → PMF Bool} (h : Ex E 0 J v (sample p) r c m)
    (h' : ∀ z : Cost.Held r, Ex E 0 J (.pair v z.w) (sample (ok z.a)) (sized 2) c' m') : Ex E 0 J v (sample (tryBy p ok)) (maybe r) (tryCode c c') (m + (m' + 8 + 3) + 3) :=
  Ex.alike (alike_bind _ _) (ex_bind' h fun z => Ex.alike (alike_map _ _) (ex_map (h' z) fun t => ev_kept z.ok t.ok))
def retryCode (n : ℕ) (c c' c'' : Cost.Code) : Cost.Code := loopCode n (tryCode c c') c''
instance [h : Sized c a] [h' : Sized c' b] [h'' : Sized c'' k] : Sized (retryCode n c c' c'') (a + b + k + n.size + 100) :=
  ⟨by unfold retryCode; exact Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)⟩
theorem ex_retry {p : PMF α} {ok : α → PMF Bool} {last : α} (h : Ex lib 0 J v (sample p) r c m)
    (h' : ∀ z : Cost.Held r, Ex lib 0 J (.pair v z.w) (sample (ok z.a)) (sized 2) c' m') (h'' : Ev lib v last r c'' m'') :
    Ex lib 0 J v (sample (retry n p ok last)) r (retryCode n c c' c'') (n * (m + m' + 4 * n.size + 100) + m'' + n.size + 100) :=
  (ex_loop (ex_try h h') h'').mono (fun _ _ => id) (by
    have := Nat.mul_le_mul_left n (show m + (m' + 8 + 3) + 3 + 4 * n.size + 60 ≤ m + m' + 4 * n.size + 100 by omega); omega)

end Glaze.Game.Line
