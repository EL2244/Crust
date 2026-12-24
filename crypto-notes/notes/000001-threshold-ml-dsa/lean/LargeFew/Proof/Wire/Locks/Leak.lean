import LargeFew.Proof.Wire.Locks.Noted

/-! # After a false number, a key is a value that has shown plus a uniform multiple of a power of 2 -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_off)
open LargeTables.Wire.Thin (same_on)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal

theorem fair_lazy {X ρ σ τ α Z : Type} {Y : X → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : ρ → X → Prop} {after : ρ → (x : X) → Y x → ρ}
    {h : (x : X) → σ → Prog Z V (Y x × σ)} {h' : (x : X) → τ → Prog Z V (Y x × τ)} {Inv : ρ → σ → τ → Tab V → Tab V → Prop}
    (step : ∀ B x s t K K', P B x → Inv B s t K K' → ∀ (f : Y x × σ → Prog Z V Prop) (f' : Y x × τ → Prog Z V Prop),
      (∀ r s' t' L L', Inv (after B x r) s' t' L L' → lazy ν (f (r, s')) L True ≤ lazy ν (f' (r, t')) L' True) → lazy ν (h x s >>= f) K True ≤ lazy ν (h' x t >>= f') K' True)
    {test : α × σ → Prog Z V Prop} {test' : α × τ → Prog Z V Prop} (ends : ∀ a B s t K K', Inv B s t K K' → lazy ν (test (a, s)) K True ≤ lazy ν (test' (a, t)) K' True)
    (D : Prog X Y α) {B s t K K'} (fair : Fair P (fun _ _ => True) after D B) (i : Inv B s t K K') :
    lazy ν (D.serve h s >>= test) K True ≤ lazy ν (D.serve h' t >>= test') K' True := by
  induction D generalizing B s t K K' with
  | ret a => exact ends a B s t K K' i
  | draw l k ih =>
    refine (mean_ind_true _).symm.trans_le (((mean_bind ..).trans_le (mean_mono l fun b hb => ?_)).trans_eq ((mean_bind ..).symm.trans (mean_ind_true _)))
    rw [mean_ind_true, mean_ind_true]; exact ih b (fair b hb) i
  | ask x k ih =>
    have := step B x s t K K' fair.1 i (fun r => (k r.1).serve h r.2 >>= test) (fun r => (k r.1).serve h' r.2 >>= test') fun r s' t' L L' j => ih r (fair.2 r trivial) j
    rwa [← bind_assoc, ← bind_assoc] at this

variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} {α β : Type} {B B' : Rec R} {K K' : Cells R} {v : View p} {j : p.Signer}
  {M : Sums R} {Λ : View p → Leak R}
theorem lazy_bind (q : OnC R α) (f : α → OnC R Prop) (K : Cells R) : lazy Cell.law (q >>= f) K True = mean (run q K) fun r => lazy Cell.law (f r.1) r.2 True := by
  rw [Blur.lazy_seq, ← mean_ind_true, mean_bind]; simp only [mean_ind_true]
theorem lazy_le {q : OnC R α} {q' : OnC R β} {Rel} (c : Coupled Rel 1 0 (run q K) (run q' K')) {f : α → OnC R Prop} {f' : β → OnC R Prop}
    (h : ∀ r r', Rel r r' → lazy Cell.law (f r.1) r.2 True ≤ lazy Cell.law (f' r'.1) r'.2 True) : lazy Cell.law (q >>= f) K True ≤ lazy Cell.law (q' >>= f') K' True := by
  rw [lazy_bind, lazy_bind]; simpa using c _ _ (fun _ => PMF.coe_le_one _ _) h
abbrev xiAt (v : View p) (l : p.Signer) : Cell R := .table (.xi v l)
def Hidden (Λ : View p → Leak R) (c : Cell R) : Prop := ∃ u l e r, c = xiAt u l ∧ Λ u = some e ∧ e.1 l = some r
variable (Cs) in
structure Tied (B : Rec R) (Λ : View p → Leak R) (K K' : Cells R) : Prop where
  same : ∀ c, ¬ Hidden Λ c → K c = K' c
  key : ∀ u e l r, Λ u = some e → e.1 l = some r → ∃ η : Xi R.w R.s, K' (xiAt u l) = some η ∧ K (xiAt u l) = some (r + 2 ^ Guess.depth R.wide e.2 • η)
  never : ∀ u, Λ u ≠ none → Complete Cs B u ∧ ∃ J ∈ B.jobs u.list.coin.1, ¬ Sure J u
  new : ∀ u l, K' (xiAt u l) ≠ none → Complete Cs B u
theorem Tied.mono (h : Tied Cs B Λ K K') (l : Later B B') : Tied Cs B' Λ K K' :=
  ⟨h.same, h.key, fun u n => let ⟨a, J, b, c⟩ := h.never u n; ⟨a.mono l, J, l.jobs _ _ b, c⟩, fun u o n => (h.new u o n).mono l⟩
theorem Tied.run (h : Tied Cs B Λ K K') {q : OnC R α} (r : Reads (Free Cs B) q) :
    Coupled (fun a b => (a.1 = b.1 ∧ Tied Cs B Λ a.2 b.2) ∧ b ∈ (run q K').support) 1 0 (run q K) (run q K') := by
  have off {c} (f : Free Cs B c) : ¬ Hidden Λ c := by
    rintro ⟨u, l, e, _, rfl, a, -⟩
    obtain ⟨-, J, b, c⟩ := h.never u (by rw [a]; nofun)
    obtain ⟨-, -, J', b', c'⟩ := f (.xi u l) rfl
    cases b.symm.trans b'; exact c c'
  refine (same_on r fun c f => h.same c (off f)).mono (fun a b ⟨⟨e, x, y⟩, m⟩ => ⟨⟨e, fun c n => ?_, fun u e l w a₁ a₂ => ?_, h.never, fun u l n => ?_⟩, m⟩) le_rfl le_rfl
  · by_cases f : Free Cs B c
    · exact x c f
    · rw [y c f, reads_off r m f, h.same c n]
  · have f : ¬ Free Cs B (xiAt u l) := fun f => off f ⟨u, l, e, w, rfl, a₁, a₂⟩
    rw [y _ f, reads_off r m f]; exact h.key u e l w a₁ a₂
  · by_cases f : Free Cs B (xiAt u l)
    · exact (f (.xi u l) rfl).2.1
    · exact h.new u l (reads_off r m f ▸ n)
theorem Tied.any (h : Tied Cs B Λ K K') (log : List (Guess R)) : lazy Cell.law (anyTrue (fun _ => none) log) K True ≤ lazy Cell.law (anyTrue Λ log) K' True := by
  suffices Coupled (fun a b => a.1 = b.1) 1 0 (Locks.run (anyTrue (fun _ => none) log) K) (Locks.run (anyTrue Λ log) K') by
    simpa only [bind_pure] using lazy_le this (f := pure) (f' := pure) fun r r' e => by rw [lazy_ret, lazy_ret, e]
  have a := h.same; have b := h.key
  clear h
  induction log generalizing K K' with
  | nil => exact Coupled.pure rfl
  | cons q log ih =>
    refine coupled_congr (lawWith_seq ..) (lawWith_seq ..) (coupled_seq (Rel := fun x y => x.1 = y.1 ∧ (∀ c, ¬ Hidden Λ c → x.2 c = y.2 c) ∧
      ∀ u e l r, Λ u = some e → e.1 l = some r → ∃ η : Xi R.w R.s, y.2 (xiAt u l) = some η ∧ x.2 (xiAt u l) = some (r + 2 ^ Guess.depth R.wide e.2 • η)) ?_
      fun x y e => coupled_congr (lawWith_seq ..) (lawWith_seq ..) (coupled_seq (ih e.2.1 e.2.2) fun _ _ e' => Coupled.pure (by rw [e.1, e'])))
    have plain (c : Cell R) (n : ¬ Hidden Λ c) (f : c.Val → Prop) : Coupled (fun x y => x.1 = y.1 ∧ (∀ c, ¬ Hidden Λ c → x.2 c = y.2 c) ∧
        ∀ u e l r, Λ u = some e → e.1 l = some r → ∃ η : Xi R.w R.s, y.2 (xiAt u l) = some η ∧ x.2 (xiAt u l) = some (r + 2 ^ Guess.depth R.wide e.2 • η)) 1 0
        (Locks.run (f <$> cell c) K) (Locks.run (f <$> cell c) K') := by
      have r : Reads (¬ Hidden Λ ·) (f <$> cell c) := ⟨n, fun _ => trivial⟩
      refine (same_on r a).mono (fun x y ⟨⟨e, s, o⟩, m⟩ => ⟨e, s, fun u e l w a₁ a₂ => ?_⟩) le_rfl le_rfl
      have f : ¬ ¬ Hidden Λ (xiAt u l) := not_not.2 ⟨u, l, e, w, rfl, a₁, a₂⟩
      rw [o _ f, reads_off r m f]; exact b u e l w a₁ a₂
    cases q with
    | sigma v i l c x => exact plain _ (fun ⟨_, _, _, _, e, _⟩ => nomatch e) _
    | xi v l x =>
      by_cases n : Hidden Λ (xiAt v l)
      · obtain ⟨_, _, e, r, q, a₁, a₂⟩ := n
        cases q
        obtain ⟨η, c₁, c₂⟩ := b v e l r a₁ a₂
        simp only [Guess.check, lawWith_map, cell, lawWith_call, ro_some _ c₁, ro_some _ c₂, PMF.pure_map]
        exact Coupled.pure ⟨by simp only [keyOf, a₁, a₂, Option.elim], a, b⟩
      · have : (fun η => x = keyOf (Λ v) l η) = fun η => x = keyOf (R := R) none l η := by
          funext η
          rcases e₁ : Λ v with _ | e
          · rfl
          · rcases e₂ : e.1 l with _ | r
            · simp only [keyOf, e₂, Option.elim]
            · exact (n ⟨v, l, e, r, rfl, e₁, e₂⟩).elim
        rw [Guess.check, Guess.check, this]
        exact plain (xiAt v l) n _

/-! ## The step that moves the keys -/
variable (Cs) in
def masks (v : View p) (ξ : p.Signer → Xi R.w R.s) (o : p.Signer) : Xi R.w R.s := if o ∈ honest Cs v then ξ o else 0
variable (Cs) in
/-- The table with the values t at the keys ξ of the honest signers of v. -/
def putXi (K : Cells R) (v : View p) (t : p.Signer → Option (Xi R.w R.s)) : Cells R
  | .table (.xi u l) => if u = v ∧ l ∈ honest Cs v then t l else K (xiAt u l)
  | c => K c
theorem putXi_off {t} {c : Cell R} (h : ∀ l ∈ honest Cs v, c ≠ xiAt v l) : putXi Cs K v t c = K c := by
  unfold putXi; split
  · exact if_neg fun ⟨a, b⟩ => h _ b (a ▸ rfl)
  · rfl
theorem putXi_at {t l} (m : l ∈ honest Cs v) : putXi Cs K v t (xiAt v l) = t l := if_pos ⟨rfl, m⟩
theorem lazy_ahead (new : ∀ l ∈ honest Cs v, K (xiAt v l) = none) (q : OnC R Prop) :
    lazy Cell.law q K True = mean (unif (p.Signer → Xi R.w R.s)) fun ξ => lazy Cell.law q (putXi Cs K v fun l => some (ξ l)) True := by
  have ext {t t'} (h : ∀ l ∈ honest Cs v, t l = t' (xiAt v l)) (o : ∀ c, (∀ l ∈ honest Cs v, c ≠ xiAt v l) → t' c = K c) : putXi Cs K v t = t' := by
    funext c
    by_cases z : ∃ l ∈ honest Cs v, c = xiAt v l
    · obtain ⟨l, m, rfl⟩ := z; rw [putXi_at m, h l m]
    · have z : ∀ l ∈ honest Cs v, c ≠ xiAt v l := fun l m e => z ⟨l, m, e⟩
      rw [putXi_off z, o c z]
  have := fill_ahead (fun t => lazy Cell.law q (putXi Cs K v t) True) fun t o n => by
    by_cases m : o ∈ honest Cs v
    · rw [← Blur.touch (xiAt v o) q, ro_none _ ((putXi_at m).trans n), PMF.bind_map, ← mean_ind_true, mean_bind]
      refine congrArg _ (funext fun y => ?_)
      rw [mean_ind_true, ext (t := update t o (some y)) (t' := update (putXi Cs K v t) (xiAt v o) (some y)) (fun l ml => ?_) fun c z => ?_]
      · rfl
      · by_cases e : l = o
        · subst e; rw [update_self, update_self]
        · rw [update_of_ne e, update_of_ne (fun z => e (by cases z; rfl)), putXi_at ml]
      · rw [update_of_ne (z o m), putXi_off z]
    · rw [← mean_const (unif (Xi R.w R.s)) (lazy Cell.law q _ True)]
      exact congrArg _ (funext fun y => by
        rw [ext (t := update t o (some y)) (t' := putXi Cs K v t) (fun l ml => by rw [update_of_ne (by rintro rfl; exact m ml), putXi_at ml]) fun c z => putXi_off z])
  rwa [ext (t' := K) (fun l m => (new l m).symm) fun _ _ => rfl] at this
theorem run_xis (a : ∃ i, Answers v i) {ξ} (h : ∀ l ∈ honest Cs v, K (xiAt v l) = some (ξ l)) : run (onC (xis Cs v)) K = .pure (masks Cs v ξ, K) := by
  have each' {n : ℕ} {f : Fin n → OnC R (Xi R.w R.s)} {a : Fin n → Xi R.w R.s} (h : ∀ i, run (f i) K = .pure (a i, K)) : run (each n f) K = .pure (a, K) := by
    induction n with
    | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
    | succ n ih =>
      rw [each, run, lawWith_seq, ← run, h 0, PMF.pure_bind, lawWith_seq, ← run, ih fun i => h i.succ, PMF.pure_bind]
      exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail a) rfl)
  rw [xis, onC_each]
  refine each' fun o => ?_
  unfold masks
  by_cases m : o ∈ honest Cs v
  · rw [if_pos ⟨m, a⟩, if_pos m]; exact (congrArg (run · K) (onC_look _)).trans ((lawWith_call ..).trans (ro_some _ (h o m)))
  · rw [if_neg (m ·.1), if_neg m]; rfl
def omegas (M : Sums R) (v : View p) (key : Fin 16 → R.P) : List R.P := (answers v).toList.map (omega M v key)
theorem factored_shift (key) (d : p.Signer → R.P) (hd : ∀ l, d l ∈ Guess.span R.wide (omegas M v key)) (g : (p.Signer → R.P) → ℝ≥0∞) :
    mean (unif (Fin 16 → p.Signer → R.P)) (fun β => g (factored M v key β + d)) = mean (unif (Fin 16 → p.Signer → R.P)) fun β => g (factored M v key β) := by
  have form (y : R.P) (h : y ∈ Guess.span R.wide (omegas M v key)) : ∃ c : Fin 16 → R.P, y = ∑ i : Fin 16, if Answers v i then c i * omega M v key i else 0 := by
    induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨i, m, rfl⟩ := List.mem_map.1 h
      refine ⟨Pi.single i 1, ((sum_eq_single i (fun i' _ n => by simp [Pi.single_eq_of_ne n]) (by simp)).trans ?_).symm⟩
      rw [if_pos (mem_filter.1 (mem_toList.1 m)).2, Pi.single_eq_same, one_mul]
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ x y =>
      obtain ⟨c, rfl⟩ := x; obtain ⟨c', rfl⟩ := y
      exact ⟨c + c', by rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp [add_mul]⟩
    | smul r a _ x =>
      obtain ⟨c, rfl⟩ := x
      exact ⟨r • c, by rw [smul_eq_mul, mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp [mul_assoc]⟩
  choose c e using fun l => form _ (hd l)
  rw [← Guess.mean_shift (fun i l => c l i) fun β => g (factored M v key β)]
  refine congrArg _ (funext fun β => congrArg g (funext fun l => ?_))
  rw [Pi.add_apply, e, factored, factored, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp [add_mul]
theorem keys_moved (key) (g : (p.Signer → R.P) → (p.Signer → Xi R.w R.s) → ℝ≥0∞) :
    mean (unif (p.Signer → Xi R.w R.s)) (fun ξ => mean (unif (Fin 16 → p.Signer → R.P)) fun β => g (fun o => R.wide.top (masks Cs v ξ o) + factored M v key β o) ξ) =
      mean (unif (p.Signer → Xi R.w R.s)) fun η => mean (unif (p.Signer → Xi R.w R.s)) fun r => mean (unif (Fin 16 → p.Signer → R.P)) fun β =>
        g (fun o => R.wide.top (masks Cs v r o) + factored M v key β o) (r + 2 ^ Guess.depth R.wide (omegas M v key) • η) := by
  rw [← mean_const (unif (p.Signer → Xi R.w R.s)) (mean _ fun ξ => mean _ fun β => g _ ξ)]
  refine congrArg _ (funext fun η => ?_)
  rw [← Guess.mean_shift (2 ^ Guess.depth R.wide (omegas M v key) • η)]
  refine congrArg _ (funext fun r => ?_)
  rw [← factored_shift key (fun o => R.wide.top (masks Cs v (2 ^ Guess.depth R.wide (omegas M v key) • η) o)) (fun o => ?_)
    fun B => g (fun o => R.wide.top (masks Cs v r o) + B o) _]
  · refine congrArg _ (funext fun β => congrArg (g · _) (funext fun o => ?_))
    have : masks Cs v (r + 2 ^ Guess.depth R.wide (omegas M v key) • η) o = masks Cs v r o + masks Cs v (2 ^ Guess.depth R.wide (omegas M v key) • η) o := by
      unfold masks; split_ifs <;> simp
    rw [this, ← Guess.topHom_apply, map_add, Guess.topHom_apply, Guess.topHom_apply, Pi.add_apply]; ring
  · unfold masks; split_ifs
    · exact Guess.top_mem R.wide _ (η o)
    · rw [← Guess.topHom_apply, map_zero]; exact zero_mem _
theorem mid_le (wrong : ¬ Right M v) (new : ∀ l ∈ honest Cs v, K (xiAt v l) = none) (new' : ∀ l ∈ honest Cs v, K' (xiAt v l) = none)
    {f f' : (p.Signer → R.P) × Leak R → OnC R Prop} (h : ∀ T (r η : p.Signer → Xi R.w R.s) ω,
      lazy Cell.law (f (T, none)) (putXi Cs K v fun l => some ((r + 2 ^ Guess.depth R.wide ω • η) l)) True ≤
        lazy Cell.law (f' (T, some (fun o => if o ∈ honest Cs v then some (r o) else none, ω))) (putXi Cs K' v fun l => some (η l)) True) :
    lazy Cell.law (midKeys Cs M v >>= f) K True ≤ lazy Cell.law (midFresh Cs M v >>= f') K' True := by
  have a : ∃ i, Answers v i := by_contra fun n => wrong fun i b => (n ⟨i, b⟩).elim
  have left (ξ : p.Signer → Xi R.w R.s) : lazy Cell.law (midKeys Cs M v >>= f) (putXi Cs K v fun l => some (ξ l)) True = mean (unif (Fin 16 → R.P)) fun key =>
      mean (unif (Fin 16 → p.Signer → R.P)) fun β => lazy Cell.law (f (fun o => R.wide.top (masks Cs v ξ o) + factored M v key β o, none))
        (putXi Cs K v fun l => some (ξ l)) True := by
    rw [midKeys, bind_assoc, lazy_bind, run_xis a fun l m => putXi_at m, mean_pure, lazy_bind]
    simp only [totals, run, mean_lawWith_map, mean_lawWith_sample_seq, mean_lawWith_pure]
  have right (η : p.Signer → Xi R.w R.s) : lazy Cell.law (midFresh Cs M v >>= f') (putXi Cs K' v fun l => some (η l)) True = mean (unif (p.Signer → Xi R.w R.s)) fun r =>
      mean (unif (Fin 16 → R.P)) fun key => mean (unif (Fin 16 → p.Signer → R.P)) fun β => lazy Cell.law (f' (fun o => R.wide.top (masks Cs v r o) + factored M v key β o,
        some (fun o => if o ∈ honest Cs v then some (r o) else none, omegas M v key))) (putXi Cs K' v fun l => some (η l)) True := by
    rw [midFresh, if_neg wrong, lazy_bind]
    simp only [totals, run, mean_lawWith_map, mean_lawWith_sample_seq, mean_lawWith_pure]
    rfl
  rw [lazy_ahead new, lazy_ahead new']
  simp only [left, right]
  refine (mean_comm _ _ _).trans_le ((mean_mono _ fun key _ => ?_).trans_eq
    ((congrArg (mean _) (funext fun η => mean_comm _ _ _)).trans (mean_comm _ _ _)).symm)
  rw [keys_moved key fun T ξ => lazy Cell.law (f (T, none)) (putXi Cs K v fun l => some (ξ l)) True]
  exact mean_mono _ fun η _ => mean_mono _ fun r _ => mean_mono _ fun β _ => h ..

theorem leaves_mid (M : Sums R) (v : View p) : Leaves (fun r => r.2 = none) (midKeys Cs M v) := leaves_seq (onC (xis Cs v)) fun _ _ _ => rfl
def bare (s : St R) : St R := { s with leak := fun _ => none, acc := 0 }
variable (C Cs) in
abbrev freshBoard := board (R := R) C Cs true (midFresh Cs) (byStreams C Cs)
theorem finish_bare (s : St R) (y d m N e) : finish (bare s) j v y d (m, N, none) = (fun r => (r.1, bare r.2)) <$> finish s j v y d (m, N, e) := by
  simp only [finish, map_bind, map_pure, bare, Option.none_or, update_eq_self, Option.elim_none, add_zero]
theorem rest_bare (s : St R) (y d f T e) : rest C Cs (bare s) j v y d f (T, none) = (fun r => (r.1, bare r.2)) <$> rest C Cs s j v y d f (T, e) := by
  simp only [rest, map_bind, ← finish_bare]; rfl
theorem board_bare (mid mid' sh) {x : Post R} (n : ∀ j v y d, x ≠ .step j v y d) (s : St R) :
    board C Cs true mid sh x (bare s) = (fun r => (r.1, bare r.2)) <$> board C Cs true mid' sh x s := by
  cases x with
  | step => exact (n _ _ _ _ rfl).elim
  | «show» => simp only [board, if_true, bare]; split_ifs <;> simp only [Functor.map_map, map_pure]
  | other | respond | hash | hand => simp only [board, Functor.map_map, bare]
theorem second_le (F : Fine R C Cs C') {D : Prog (Post R) Post.Reply Prop} (fair : Sum.Always C Cs k D {}) :
    ends (secondBoard C Cs) {} D lost ≤ ends (freshBoard C Cs) {} D lost := by
  refine fair_lazy (Inv := fun B s t K K' => s = bare t ∧ t.B = B ∧ Good C Cs k B ∧ Noted Cs B t.M ∧ Tied Cs B t.leak K K') ?_
    (fun _ B s t K K' ⟨e, _, _, _, h⟩ => e ▸ h.any _) D fair ⟨rfl, rfl, .start, fun _ _ _ c => (c.2.ne_empty rfl).elim,
      fun _ _ => rfl, fun _ _ _ _ e => (Option.some_ne_none _ e.symm).elim, fun _ n => (n rfl).elim, fun _ _ n => (n rfl).elim⟩
  rintro _ x _ t K K' a ⟨rfl, rfl, gd, nt, h⟩ f f' next
  have last {q : OnC R (x.Reply × St R)} {Λ L L' B'} (h : Tied Cs B' Λ L L') (r : Reads (Free Cs B') q) (l : ∀ r, Later B' (t.B.after x r))
      (lv : Leaves (fun r => r.2.B = t.B.after x r.1 ∧ Noted Cs (t.B.after x r.1) r.2.M ∧ r.2.leak = Λ) q) :
      lazy Cell.law ((fun r => (r.1, bare r.2)) <$> q >>= f) L True ≤ lazy Cell.law (q >>= f') L' True := by
    rw [bind_map_left]
    refine lazy_le (h.run r) fun u u' ⟨⟨e, h'⟩, m⟩ => ?_
    obtain ⟨a₁, a₂, a₃⟩ := lawWith_leaves lv _ u' m
    rw [e]
    exact next _ _ _ _ _ ⟨rfl, a₁, gd.after a _, a₂, a₃ ▸ h'.mono (l _)⟩
  have mono {α : Type} {q : OnC R α} {P Q : α → Prop} (h : Leaves P q) (i : ∀ a, P a → Q a) : Leaves Q q := by simpa using leaves_bind (f := pure) h i
  by_cases z : ∃ j v y d, x = .step j v y d
  swap
  · have n : ∀ j v y d, x ≠ .step j v y d := fun j v y d h => z ⟨j, v, y, d, h⟩
    rw [secondBoard, board_bare _ (midFresh Cs) _ n]
    exact last h (reads_free _ _ n t) (later _ _) (mono (leaves_other _ _ n t) fun r e => ⟨e.1, noted_other gd a (fun j v y d => n j v y _) _ nt e.2.1, e.2.2.1⟩)
  obtain ⟨j, v, y, d, rfl⟩ := z
  have none' : t.leak v = none := by_contra fun n => not_complete a (h.never v n).1
  cases d with
  | none =>
    rw [secondBoard, freshBoard, early_eq, early_eq, bind_assoc, bind_assoc]
    refine lazy_le (h.run (q := sample _) fun _ => trivial) fun u u' ⟨⟨e, h'⟩, _⟩ => ?_
    rw [e, show (bare t).M = t.M from rfl, finish_bare t y none _ _ none]
    exact last h' (reads_finish ..) (later _ _) (leaves_seq _ fun _ => ⟨rfl, noted_other gd a nofun _ nt rfl, update_eq_self ..⟩)
  | some d =>
    obtain ⟨J, e, -⟩ := a.2.2.2.2.2.2.1
    have l := later t.B (.step j v y (some d)) 0
    rw [secondBoard, freshBoard, last_eq, last_eq, bind_assoc, bind_assoc]
    refine lazy_le (h.run reads_front) fun u u' ⟨⟨e₁, h'⟩, m⟩ => ?_
    obtain ⟨W, E, e₂⟩ := lawWith_leaves leaves_front _ u' m
    have after (T : (p.Signer → R.P) × Leak R) {L L'} (h : Tied Cs (t.B.after (.step j v y (some d)) 0) (update t.leak v (T.2.or (t.leak v))) L L') :
        lazy Cell.law (rest C Cs (bare t) j v y d u'.1 (T.1, none) >>= f) L True ≤ lazy Cell.law (rest C Cs t j v y d u'.1 T >>= f') L' True := by
      rw [rest_bare t y d _ _ T.2]
      exact last h (reads_rest a t _ _) (fun _ => .refl _) (mono (leaves_rest t y d _ _) fun r c => ⟨c.1, noted_close F.rings gd a nt W E (e₂ ▸ c.2.1), c.2.2.2.1⟩)
    rw [e₁, bind_assoc, bind_assoc]
    by_cases ok : Right u'.1.2 v
    · rw [midFresh, if_pos ok]
      refine lazy_le ((h'.mono l).run (reads_mid fun o mo _ => free_key (q := .xi v o) ⟨mo, (complete_step a).2 (.inr ⟨rfl, nofun⟩), J, e,
        (right_iff gd a e nt _ W E).1 (e₂ ▸ ok)⟩)) fun w w' ⟨⟨e₃, h''⟩, m'⟩ => ?_
      have : w'.1.2 = none := lawWith_leaves (P := fun r : (p.Signer → R.P) × Leak R => r.2 = none) (leaves_mid _ _) _ w' m'
      have key := after w'.1 (L := w.2) (L' := w'.2) (by rwa [this, Option.none_or, update_eq_self])
      rw [e₃]; rwa [← this] at key
    · have new' (o) : u'.2 (xiAt v o) = none := by_contra fun n => not_complete a (h'.new v o n)
      have shown (o) : ¬ Hidden t.leak (xiAt v o) := fun ⟨_, _, _, _, q, c, _⟩ => by cases q; rw [none'] at c; cases c
      refine mid_le ok (fun o _ => (h'.same _ (shown o)).trans (new' o)) (fun o _ => new' o) fun T r η ω => after (T, some _) ⟨fun c n => ?_, fun w e' o x a₁ a₂ => ?_,
        fun w n => ?_, fun w o n => ?_⟩
      · have z : ∀ o ∈ honest Cs v, c ≠ xiAt v o := fun o mo q => n ⟨v, o, _, r o, q, update_self .., if_pos mo⟩
        rw [putXi_off z, putXi_off z]
        refine h'.same c fun ⟨w, o, e', x, q, a₁, a₂⟩ => n ⟨w, o, e', x, q, ?_, a₂⟩
        rwa [update_of_ne (by rintro rfl; rw [none'] at a₁; cases a₁)]
      · by_cases c : w = v
        · subst c
          rw [update_self] at a₁; cases a₁
          dsimp only at a₂; split_ifs at a₂ with mo; cases a₂
          exact ⟨η o, putXi_at mo, putXi_at mo⟩
        · rw [update_of_ne c] at a₁
          rw [putXi_off fun _ _ q => c (by cases q; rfl), putXi_off fun _ _ q => c (by cases q; rfl)]; exact h'.key w e' o x a₁ a₂
      · by_cases c : w = v
        · subst c; exact ⟨(complete_step a).2 (.inr ⟨rfl, nofun⟩), J, e, fun s => ok (e₂ ▸ (right_iff gd a e nt _ W E).2 s)⟩
        · rw [update_of_ne c] at n; exact (h'.mono l).never w n
      · by_cases c : w = v
        · exact (complete_step a).2 (.inr ⟨c, nofun⟩)
        · rw [putXi_off fun _ _ q => c (by cases q; rfl)] at n; exact (h'.mono l).new w o n

end LargeFew.Wire.Locks
