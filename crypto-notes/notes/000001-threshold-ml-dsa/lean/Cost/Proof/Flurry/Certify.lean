import Cost.Proof.Flurry.Base
import Cost.Proof.Range.Certify
/-! # From code for four steps to a counted reduction, with a count of the moves -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Gyre (up' hosted run_hosted)
open Cost.Range (low lifted ends_of not_bad)
open scoped ENNReal
variable {I Q α I' Q' α' σ : Type} {R : Q → Type} {R' : Q' → Type} {bad o : Q → Bool}
  [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α']
  [Faithful I] [Faithful Q'] [Faithful α'] {g : ℕ} {more : Val → ℕ}
  {first : I' → Prog Q' R' (I × σ)} {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {last : α → σ → Prog Q' R' α'} {S : ℕ → Rep σ}
  {M : Reduction} {n₀ b N : ℕ} {τ fee : Q → ℕ} {out : α → ℕ} {ok : Val → Prop}
/-- The four codes of M play the steps. S n holds the state after n moves, up to N. -/
structure Counted (g : ℕ) (more : Val → ℕ) (M : Reduction) (o bad : Q → Bool) (first : I' → Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ))
    (last : α → σ → Prog Q' R' α') (S : ℕ → Rep σ) (n₀ b N : ℕ) (τ fee : Q → ℕ) (out : α → ℕ) : Prop where
  first : ∀ i, (code i).size ≤ 2 ^ 18 → Ex lib 0 (wire R' g more) (code i) (first i) (both (sized b) (S 0)) M.first n₀
  ans : ∀ n y s t, o y → S n s t → ∃ p, host y s = (·, s) <$> p ∧ Ex lib 0 (wire R' g more) (pair (code y) t) p (sized (2 ^ 17)) M.ans (τ y)
  host : ∀ n y s t, n < N → ¬ o y → bad y = false → S n s t → Ex lib 0 (wire R' g more) (pair (code y) t) (host y s) (both (sized b) (S (n + 1))) M.host (fee y)
  last : ∀ n a s t, n ≤ N → S n s t → Ex lib 0 (wire R' g more) (pair (code a) t) (last a s) (fun x w => w = code x ∧ w.size + (code a).size ≤ out a) M.last (out a)
  inj : ∀ y, bad y = false → Function.Injective (code (α := R y))
theorem Counted.quick (C : Counted g more M o bad first host last S n₀ b N τ fee out) {n s t} (hS : S n s t) :
    M.Quick R R' (library g more) o (2 ^ 17) (2 ^ 17) (fun y => τ y + (code y).size) t := fun y hy => by
  obtain ⟨p, -, h⟩ := C.ans n y s t hy hS
  exact Ends.mono (fun z k ⟨a, h1, h2⟩ => ⟨by beta_reduce; omega, ⟨a, h1.1.symm⟩, h1.2⟩) (ends_of h _)
theorem Counted.own (C : Counted g more M o bad first host last S n₀ b N τ fee out) (hok : ∀ n s t, n ≤ N → S n s t → ok t) (a : Prog Q R α) :
    ∀ n s t K T, n ≤ N → S n s t → Law.Calls (!o ·) a (N - n) → Law.Calls bad a 0 → Charged o (fun y => fee y + (code y).size) (fun a => 2 * out a) a K → K ≤ T →
    M.Own α' R' (library g more) o (2 ^ 17) b ok a t T := by
  induction a with
  | ret a =>
    refine fun n s t K T hn hS _ _ hc hT => ⟨hok _ _ _ hn hS, ?_⟩
    exact Ends.mono (fun z _ ⟨y, e, h⟩ => by change 2 * out a ≤ K at hc; have := e.2; exact ⟨by omega, ⟨y, e.1.symm⟩, by omega⟩) (ends_of (C.last n a s t hn hS) _)
  | draw l f ih => exact fun n s t K T hn hS h h' hc hT => ⟨hok _ _ _ hn hS, fun c hb => ih c n s t K T hn hS (h c hb) (h' c hb) (hc c hb) hT⟩
  | ask x f ih =>
    refine fun n s t K T hn hS h h' hc hT => ⟨hok _ _ _ hn hS, ?_⟩
    have e := not_bad h'.1
    have u' (r) : Law.Calls bad (f r) 0 := by simpa [e] using h'.2 r
    change ite _ _ _ at hc ⊢
    split_ifs at hc ⊢ with hx
    · exact fun r => ih r n s t K T hn hS (by simpa [hx] using h.2 r) (u' r) (hc r) hT
    · have l : n < N := by have := h.1; simp [hx] at this; omega
      refine Ends.mono ?_ (ends_of (C.host n x s t l hx e hS) _)
      rintro z m ⟨y, ⟨e₁, h1⟩, h3⟩
      have : fee x + (code x).size ≤ K := hc.1
      exact ⟨by omega, ⟨⟨y.1, e₁.1.symm⟩, e₁.2⟩, ih _ (n + 1) y.2 _ _ _ l h1 (by simpa [hx, Nat.sub_sub] using h.2 _) (u' _) (hc.2 _) (by beta_reduce; omega)⟩
section
variable {σ₁ σ₂ : Type} {k : (x : Q' ⊕ Empty) → σ₁ → PMF (Two R' Void x × σ₁)}
  {k' : (x : Q' ⊕ ℕ × Val) → σ₂ → PMF (Two R' (fun _ => Val) x × σ₂)} {Rel : σ₁ → σ₂ → Prop}
theorem raised {β : Type} {v p} {r : Rep β} {c n} (e : Ex lib 0 (wire R' g more) v p r c n) :
    Sim 0 (low R' g more) (fun a (y : Val × ℕ) j => r a y.1 ∧ y.2 + j ≤ n) (p.via (up' R')) (run (library g more) c v) :=
  lifted (Range.run_library g more c ▸ e.out)
theorem Counted.served (C : Counted g more M o bad first host last S n₀ b N τ fee out)
    (hc : Couples (low R' g more) k (fun u t => lawWith k' (down R' u) t) Rel) {F : α' × σ₁ → ℝ≥0∞} {G : α' × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1)
    (H : ∀ a s t, Rel s t → F (a, s) ≤ G (a, t)) (a : Prog Q R α) : ∀ n s t u v, n ≤ N → S n s t → Law.Calls (!o ·) a (N - n) → Law.Calls bad a 0 → Rel u v →
    avg (lawWith k ((a.serve (fun x s => (host x s).via (up' R')) s).bind fun r => (last r.1 r.2).via (up' R')) u) F ≤
      avg (lawWith k' ((a.serve (answer (library g more) M o) t).bind (finish (library g more) M)) v) G := by
  induction a with
  | ret a =>
    intro n s t u v hn hS _ _ hr
    refine (step (L := hosted first host last) (n := 0) hc (raised (C.last n a s t hn hS)) _ hF hr ?_).trans (by rw [zero_mul, add_zero]; rfl)
    rintro b y j s' t' ⟨h1, h2⟩ hr'
    rw [h1.1, decode_code, zero_mul, zero_mul]
    exact add_le_add_left (H _ _ _ hr') _
  | draw l f ih =>
    intro n s t u v hn hS h h' hr
    change avg (l.bind _) _ ≤ avg (l.bind _) _
    rw [avg_bind', avg_bind']
    exact avg_mono _ fun c hb => ih c n s t u v hn hS (h c hb) (h' c hb) hr
  | ask x f ih =>
    intro n s t u v hn hS h h' hr
    have e := not_bad h'.1
    have u' (r) : Law.Calls bad (f r) 0 := by simpa [e] using h'.2 r
    have : Inj (R x) := ⟨C.inj x e⟩
    rw [Prog.serve, Prog.serve, avg_two, avg_two, answer]
    by_cases hx : o x
    · rw [if_pos hx]
      obtain ⟨p, e', hp⟩ := C.ans n x s t hx hS
      have sim : Sim 0 (low R' g more) (fun y (z : Val × ℕ) _ => z.1 = code y.1 ∧ y.2 = s) ((host x s).via (up' R')) (run (library g more) M.ans (pair (code x) t)) := by
        rw [e', Common.via_map]; exact (raised hp).left (·, s) fun r z j u => ⟨u.1.1, rfl⟩
      refine (step (L := hosted first host last) (n := 0) hc sim _ (fun _ => avg_le_one _ hF) hr ?_).trans (by rw [zero_mul, add_zero])
      rintro y z j s' t' ⟨h1, h2⟩ hr'
      rw [h1, decode_code, zero_mul, zero_mul, add_zero, add_zero]
      exact ih y.1 n y.2 t s' t' hn (h2 ▸ hS) (by simpa [hx] using h.2 _) (u' _) hr'
    · rw [if_neg hx]
      have l : n < N := by have := h.1; simp [hx] at this; omega
      refine (step (L := hosted first host last) (n := 0) hc (raised (C.host n x s t l hx e hS)) _ (fun _ => avg_le_one _ hF) hr ?_).trans (by rw [zero_mul, add_zero])
      rintro y z j s' t' ⟨⟨h1, h2⟩, -⟩ hr'
      rw [h1.1, decode_code, zero_mul, zero_mul, add_zero, add_zero]
      exact ih y.1 (n + 1) y.2 _ s' t' l h2 (by simpa [hx, Nat.sub_sub] using h.2 _) (u' _) hr'
end
theorem Counted.sound (C : Counted g more M o bad first host last S n₀ b N τ fee out) (hok : ∀ n s t, n ≤ N → S n s t → ok t) {K T : ℕ}
    (hT : n₀ + 2 ^ 18 + K ≤ T) {A : I → Prog Q R α} (hA : ∀ i, Law.Calls (!o ·) (A i) N ∧ Law.Calls bad (A i) 0 ∧
      Charged o (fun y => fee y + (code y).size) (fun a => 2 * out a) (A i) K) :
    M.Costs I' α' R' (library g more) o (2 ^ 17) b A (2 ^ 18) T ok ∧ ∀ i : I', (code i).size ≤ 2 ^ 18 →
      Close (2 ^ 17) 0 (first i >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2) ((M.layer (library g more) o : Layer I R α I' R' α').run A i) := by
  refine ⟨fun i hi => Ends.mono ?_ (ends_of (C.first i hi) _), fun i hi σ' h s hρ φ hφ => ?_⟩
  · rintro z m ⟨y, ⟨e, h1⟩, h3⟩
    exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, C.own hok _ 0 y.2 _ K _ (Nat.zero_le _) h1 (hA _).1 (hA _).2.1 (hA _).2.2 (by omega)⟩
  rw [← run_hosted, Layer.run, Layer.run, avg_aside, avg_aside, add_zero]
  have hc := low_couples (E := library g more) (R' := R') (ρ := 2 ^ 17) (e := Empty.elim) (m := fun _ _ => ()) (ν := fun _ => .pure ()) (fun z => z.elim) (fun z => z.elim) hρ
  change avg (lawWith _ (Prog.bind _ _) _) _ ≤ avg (lawWith _ (Prog.bind _ _) _) _
  rw [lawWith_bind, lawWith_bind, avg_bind', avg_bind']
  refine (step (L := hosted first host last) (n := 0) hc (raised (C.first i hi)) (fun r => ((decode r.1.fst : I), r.1.snd)) (fun _ => avg_le_one _ fun _ => hφ _)
    (t := (fun _ => none, s)) ⟨rfl, fun z => z.elim⟩ ?_).trans (le_of_eq (by rw [zero_mul, add_zero]; rfl))
  rintro y z j s' t' ⟨⟨h1, h2⟩, -⟩ hr'
  rw [h1.1, decode_code, zero_mul, zero_mul, add_zero, add_zero]
  exact C.served hc (fun _ => hφ _) (fun a s t hr => by rw [hr.1]) _ 0 y.2 _ s' t' (Nat.zero_le _) h2 (hA _).1 (hA _).2.1 hr'
end Cost.Flurry
