import Common.KeyOnly.Statement.Contrived
import Common.KeyOnly.Proof.Recover
import Common.Tools.Prog
/-! # The contrived hash: proof -/
noncomputable section
namespace Common.KeyOnly.Contrived
open Classical Function
open scoped ENNReal
variable {H : Bytes → Out} {expandA : Rho → Mat} {enc : Item → Bytes} {T : PK → Bytes → Sig → Prop}
abbrev none₀ : (e : Empty) → Unit := fun _ => ()
theorem accepts_iff {f k m s} : Accepts f k m s ↔ acc f k m s := by
  rw [Accepts, Env.Pr, Env.closed, Ladder.law_fixed, fixed_accepts' (f := f) (fun _ => rfl), pure_true]
  by_cases h : acc f k m s
  · simp [ind_pos h, h]
  · simp [ind_neg h, h]
theorem length_tr' (k : PK) : (tr H k).length = 64 := length_take (by norm_num) _
variable (long : ∀ y, 1952 < (enc y).length)
include long
theorem twist_short {x : Bytes} (h : x.length ≤ 1952) (h' : ¬ (x.length = 832 ∧ x.take 64 = zeros)) :
    twist H expandA enc T x = H x := if_neg fun e => e.elim (fun ⟨y, e, _⟩ => by
  have := long y; rw [e, List.length_append] at h; omega) h'
theorem twist_pk (k : PK) : twist H expandA enc T k.encode = H k.encode :=
  twist_short long k.length_encode.le fun e => by rw [k.length_encode] at e; omega
theorem twist_ct (o : Out) : twist H expandA enc T (take 48 o) = H (take 48 o) :=
  twist_short long (by rw [length_take (by norm_num)]; norm_num) fun e => by rw [length_take (by norm_num)] at e; omega
theorem twist_point {mu : Bytes} (hl : mu.length = 64) (h : mu ≠ zeros) (w : High) :
    twist H expandA enc T (mu ++ w1Encode w) = H (mu ++ w1Encode w) :=
  twist_short long (by rw [List.length_append, hl, length_w1Encode]; norm_num) fun e => h (by rw [← e.2, List.take_left' hl])
theorem twist_mu {k : PK} {m} (h : ¬ ∃ y, Holds H expandA enc T (tr H k ++ m) y) (h0 : tr H k ≠ zeros) :
    muOf (twist H expandA enc T) k m = muOf H k m := by
  unfold muOf; rw [twist_pk long]
  exact congrArg _ (if_neg fun e => e.elim h fun e => h0 (by rw [← e.2]; exact (List.take_left' (length_tr' k)).symm))
theorem agree {k m s} (h : ¬ ∃ y, Holds H expandA enc T (tr H k ++ m) y) (h0 : tr H k ≠ zeros) (h1 : muOf H k m ≠ zeros)
    (a : acc (twist H expandA enc T) k m s) : acc H k m s := by
  obtain ⟨⟨hz, hc⟩, hw⟩ := a
  have e : twist H expandA enc T s.ct = H s.ct := by rw [hc]; exact twist_ct long _
  rw [twist_mu long h h0, twist_point long (length_muOf ..) h1, e] at hc
  exact ⟨⟨hz, hc⟩, hw⟩
theorem forges (y : Item) (a : Accepts H (y.pk expandA) y.2.1 y.2.2) (t : T (y.pk expandA) y.2.1 y.2.2) :
    acc (twist H expandA enc T) (y.pk expandA) (enc y) ⟨List.replicate 48 0, 0, fun _ => false⟩ := by
  have z (n : ℕ) (h : n ≤ 256) : take n (fun _ => 0) = List.replicate n 0 := by
    rw [take, List.ofFn_const, List.take_replicate, min_eq_left h]
  have mu : muOf (twist H expandA enc T) (y.pk expandA) (enc y) = zeros := by
    unfold muOf; rw [twist_pk long]
    exact (congrArg _ (if_pos (.inl ⟨y, rfl, a, t⟩))).trans (z 64 (by norm_num))
  refine ⟨⟨?_, ?_⟩, by simp [weight]⟩
  · have : size (centred (0 : Vec 5 Fq)) = 0 := by simp [size, centred]
    show size (centred (0 : Vec 5 Fq)) < _; omega
  · rw [mu]
    refine ((congrArg _ (if_pos (.inr ⟨?_, List.take_left' (by simp [zeros])⟩))).trans (z 48 (by norm_num))).symm
    rw [List.length_append, length_w1Encode]; simp [zeros]
theorem sign_same (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) (h : ¬ ∃ y, Holds H expandA enc T (tr H (.of a (image a.2 s)) ++ m) y)
    (h0 : tr H (.of a (image a.2 s)) ≠ zeros) (h1 : muOf H (.of a (image a.2 s)) m ≠ zeros) :
    Stock.sign (Q := Empty) (R := fun _ => Unit) (fun x => pure (twist H expandA enc T x)) 55 L a s m =
      Stock.sign (fun x => pure (H x)) 55 L a s m := by
  show firstSome (Stock.attempt _ 55 a.2 s (muOf _ _ m)) L = firstSome (Stock.attempt _ 55 a.2 s (muOf H _ m)) L
  rw [twist_mu long h h0]; refine congrArg (firstSome · L) ?_
  simp only [Stock.attempt, challengeOf, pure_bind, twist_point long (length_muOf _ _ _) h1, twist_ct long]
omit long

abbrev Log := List (Bytes × Option Sig)
variable (H expandA enc T)
def slip (pk : PK) (r : ((Bytes × Sig) × Option Bytes) × Log) : Prop :=
  tr H pk = zeros ∨ (∃ m ∈ r.1.1.1 :: r.2.map Prod.fst, take 64 (H (tr H pk ++ m)) = zeros) ∨
    (∃ y, Holds H expandA enc T (tr H pk ++ r.1.2.getD r.1.1.1) y ∧ y.pk expandA ≠ pk) ∨ ∃ m s, (m, some s) ∈ r.2 ∧ T pk m s
def won (pk : PK) (r : ((Bytes × Sig) × Option Bytes) × Log) : Prop :=
  let x := pick H expandA enc T (tr H pk) r.1; acc H pk x.1 x.2 ∧ (x.1, some x.2) ∉ r.2
variable {H expandA enc T}
theorem held {pk : PK} {r} (h : ∃ y, Holds H expandA enc T (tr H pk ++ r.1.2.getD r.1.1.1) y) :
    won H expandA enc T pk r ∨ slip H expandA enc T pk r := by
  have spec := h.choose_spec
  have eq : pick H expandA enc T (tr H pk) r.1 = h.choose.2 := dif_pos h
  unfold won; rw [eq]
  generalize h.choose = y at spec
  by_cases e : y.pk expandA = pk
  · obtain ⟨-, a, t⟩ := spec
    rw [e] at a t
    by_cases l : (y.2.1, some y.2.2) ∈ r.2
    · exact .inr (.inr (.inr (.inr ⟨_, _, l, t⟩)))
    · exact .inl ⟨accepts_iff.1 a, l⟩
  · exact .inr (.inr (.inr (.inl ⟨_, spec, e⟩)))
variable (χ : PMF Pair) (L : ℕ) (a : Rho × Mat) (s : Pair)
def run (p : Asker (Bytes × Sig)) (st : Option Bytes) (log : Log) :=
  fixed none₀ ((p.serve (watch H expandA enc T (tr H (.of a (image a.2 s)))) st).serve
    (((World.plain H expandA).mldsa true χ L 55).oracle (a, s)) log)
theorem run_ask (m k st log) : run (H := H) (expandA := expandA) (enc := enc) (T := T) χ L a s (.ask (.inr m) k) st log =
    if st.isSome ∨ ∃ y, Holds H expandA enc T (tr H (.of a (image a.2 s)) ++ m) y then
      run (H := H) (expandA := expandA) (enc := enc) (T := T) χ L a s (k none) (st <|> some m) log
    else (fixed none₀ (Stock.sign (fun x => pure (H x)) 55 L a s m)).bind fun σ =>
      run (H := H) (expandA := expandA) (enc := enc) (T := T) χ L a s (k σ) st ((m, σ) :: log) := by
  unfold run; rw [Prog.serve, watch]; split_ifs
  · rfl
  · exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_map ..)).trans (PMF.bind_map ..))
theorem run_keeps (J : Option Bytes → Log → Prop) (h1 : ∀ st log m, J st log → J (st <|> some m) log)
    (h2 : ∀ st log e, J st log → J st (e :: log)) (p st log) (hJ : J st log) :
    ∀ r ∈ (run (H := H) (expandA := expandA) (enc := enc) (T := T) χ L a s p st log).support, J r.1.2 r.2 := by
  induction p generalizing st log with
  | ret x => intro r hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ hJ
  | draw p k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b st log hJ r hr
  | ask x k ih =>
    rcases x with e | m
    · exact e.elim
    · intro r hr; rw [run_ask] at hr; split_ifs at hr
      · exact ih _ _ _ (h1 _ _ _ hJ) r hr
      · obtain ⟨σ, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ _ _ (h2 _ _ _ hJ) r hr
include long in
theorem couple (h0 : tr H (.of a (image a.2 s)) ≠ zeros) (p : Asker (Bytes × Sig)) (log : Log) :
    mean (fixed none₀ (p.serve (((World.plain (twist H expandA enc T) expandA).mldsa true χ L 55).oracle (a, s)) log))
      (fun r => ind (acc (twist H expandA enc T) (.of a (image a.2 s)) r.1.1 r.1.2 ∧ (r.1.1, some r.1.2) ∉ r.2)) ≤
    mean (run (H := H) (expandA := expandA) (enc := enc) (T := T) χ L a s p none log) fun r =>
      ind (won H expandA enc T (.of a (image a.2 s)) r ∨ slip H expandA enc T (.of a (image a.2 s)) r) := by
  induction p generalizing log with
  | ret x =>
    refine (mean_pure ..).trans_le (le_trans ?_ (Eq.ge (mean_pure ..)))
    refine ind_mono fun w => ?_
    by_cases h : ∃ y, Holds H expandA enc T (tr H (.of a (image a.2 s)) ++ x.1) y
    · exact held h
    · by_cases h1 : muOf H (.of a (image a.2 s)) x.1 = zeros
      · exact .inr (.inr (.inl ⟨_, List.mem_cons_self, h1⟩))
      · have eq : pick H expandA enc T (tr H (.of a (image a.2 s))) (x, none) = x := dif_neg h
        left; unfold won; rw [eq]; exact ⟨agree long h h0 h1 w.1, w.2⟩
  | draw p k ih => exact (mean_bind ..).trans_le ((mean_mono p fun b _ => ih b log).trans (mean_bind ..).ge)
  | ask x k ih =>
    rcases x with e | m
    · exact e.elim
    rw [run_ask]
    by_cases h : ∃ y, Holds H expandA enc T (tr H (.of a (image a.2 s)) ++ m) y
    · rw [if_pos (.inr h)]
      refine (mean_ind_le_one ..).trans (le_mean _ fun r hr => (ind_pos (held ?_)).ge)
      rw [run_keeps χ L a s (fun st _ => st = some m) (fun _ _ _ e => by rw [e]; rfl) (fun _ _ _ e => e) _ _ _ rfl r hr]; exact h
    rw [if_neg (by simpa using h)]
    by_cases h1 : muOf H (.of a (image a.2 s)) m = zeros
    · refine (mean_ind_le_one ..).trans (le_mean _ fun r hr => (ind_pos (.inr (.inr (.inl ⟨m, List.mem_cons_of_mem _ ?_, h1⟩)))).ge)
      obtain ⟨σ, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact run_keeps χ L a s (fun _ l => m ∈ l.map Prod.fst) (fun _ _ _ e => e) (fun _ _ _ e => List.mem_cons_of_mem _ e) _ _ _
        List.mem_cons_self r hr
    · refine le_trans (le_of_eq ?_) ((mean_mono _ fun σ _ => ih σ ((m, σ) :: log)).trans (mean_bind ..).ge)
      rw [← sign_same long L a s m h h0 h1, ← mean_bind]
      exact congrArg (mean · _) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_map ..)).trans (PMF.bind_map ..)))
theorem law_closed (p : Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr p = (fixed none₀ p True).toReal :=
  congrArg (fun q : PMF Prop => (q True).toReal) (Ladder.law_fixed none₀ p)
theorem keyed (f : Bytes → Out) {β : Type} (B : (Rho × Mat) × Vec 6 Fq → Asker β) (E : PK → β × Log → Prog Empty (fun _ => Unit) Prop)
    (E' : PK → β × Log → Prop) (h : ∀ k r, fixed none₀ (E k r) = .pure (E' k r)) :
    Env.closed.Pr (((World.plain f expandA).mldsa true χ L 55).keygen >>= fun k =>
      (B k.1).serve (((World.plain f expandA).mldsa true χ L 55).oracle k.2) [] >>= E (.of k.1.1 k.1.2)) =
    (mean (unif Rho) fun rho => mean χ fun s => mean (fixed none₀ ((B ((rho, expandA rho), image (expandA rho) s)).serve
      (((World.plain f expandA).mldsa true χ L 55).oracle ((rho, expandA rho), s)) []))
        fun r => ind (E' (.of (rho, expandA rho) (image (expandA rho) s)) r)).toReal := by
  refine (law_closed _).trans (congrArg _ (mean_congr (unif Rho) fun rho _ => mean_congr χ fun s _ => ?_))
  refine (congrArg (fun q : PMF Prop => q True) (fixed_bind none₀ ((B ((rho, expandA rho), image (expandA rho) s)).serve
    (((World.plain f expandA).mldsa true χ L 55).oracle ((rho, expandA rho), s)) [])
    (E (.of (rho, expandA rho) (image (expandA rho) s))))).trans (mean_congr _ fun r _ => ?_)
  exact (congrArg (fun q : PMF Prop => q True) (h _ r)).trans (pure_true _)
theorem suf_eq (f : Bytes → Out) (B : (Rho × Mat) × Vec 6 Fq → Asker (Bytes × Sig)) :
    ((World.plain f expandA).mldsa true χ L 55).suf .closed B =
    (mean (unif Rho) fun rho => mean χ fun s => mean (fixed none₀ ((B ((rho, expandA rho), image (expandA rho) s)).serve
      (((World.plain f expandA).mldsa true χ L 55).oracle ((rho, expandA rho), s)) []))
        fun r => ind (acc f (.of (rho, expandA rho) (image (expandA rho) s)) r.1.1 r.1.2 ∧ (r.1.1, some r.1.2) ∉ r.2)).toReal :=
  keyed χ L f B (fun k r => do pure ((← accepts (fun x => pure (f x)) 55 k r.1.1 r.1.2) ∧ (r.1.1, some r.1.2) ∉ r.2))
    (fun k r => acc f k r.1.1 r.1.2 ∧ (r.1.1, some r.1.2) ∉ r.2) fun k r => by
      rw [fixed_bind, fixed_accepts' (f := f) (fun _ => rfl), PMF.pure_bind, fixed_pure]
theorem separates : Separates := by
  intro H expandA enc T long H'
  refine ⟨fun k m s h h0 h1 a => accepts_iff.2 (agree long h h0 h1 (accepts_iff.1 a)),
    fun y a t => accepts_iff.2 (forges long y a t), fun χ L A => ?_⟩
  have top {φ : Rho → Pair → ℝ≥0∞} (h : ∀ r s, φ r s ≤ 1) : (mean (unif Rho) fun r => mean χ (φ r)) ≠ ⊤ :=
    mean_ne_top _ fun r => mean_le_one _ (h r)
  refine (suf_eq χ L H' A).trans_le (le_trans ?_ (add_le_add (suf_eq χ L H _).ge (keyed χ L H
    (fun k => (A k).serve (watch H expandA enc T (tr H (.of k.1 k.2))) none) (fun k r => pure (slip H expandA enc T k r))
    (slip H expandA enc T) fun _ _ => rfl).ge))
  refine toReal_le_add (top fun _ _ => mean_ind_le_one ..) (top fun _ _ => mean_ind_le_one ..) ?_
  simp only [← mean_add]
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => ?_
  have e := congrArg (fixed none₀) (serve_map (((World.plain H expandA).mldsa true χ L 55).oracle ((rho, expandA rho), s))
    ((A ((rho, expandA rho), image (expandA rho) s)).serve
      (watch H expandA enc T (tr H (.of (rho, expandA rho) (image (expandA rho) s)))) none)
    (pick H expandA enc T (tr H (.of (rho, expandA rho) (image (expandA rho) s)))) [])
  have e := e.trans (fixed_map none₀ _ _)
  refine le_trans ?_ (add_le_add_left ((congrArg (mean · _) e).trans (KeyOnly.mean_map' ..)).ge _)
  refine le_trans ?_ ((mean_mono _ fun r _ => ind_or_le _ _).trans (mean_add ..).le)
  by_cases h0 : tr H (.of (rho, expandA rho) (image (expandA rho) s)) = zeros
  · exact (mean_ind_le_one ..).trans (le_mean _ fun r _ => (ind_pos (.inr (.inl h0))).ge)
  · exact couple long χ L (rho, expandA rho) s h0 _ []
end Common.KeyOnly.Contrived
