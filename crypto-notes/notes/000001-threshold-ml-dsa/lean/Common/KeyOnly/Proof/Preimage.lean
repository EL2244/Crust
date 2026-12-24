import Common.KeyOnly.Statement.Preimage
import Common.KeyOnly.Proof.Many
import Common.KeyOnly.Proof.Recover
/-! # A second way to win: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop LowBits MeasureTheory
open scoped ENNReal
variable {α τ : Type} {F : Signer} {C : Caps}

/-! ## The premises pass -/
def known (k : Public) : (x : Option F.Call) → Prog F.Call (Shown F) (Shows F x × Writes)
  | none => .ret (k, [])
  | some c => call (R := Shown F) c
theorem law_known (k : Public) (H' : (x : Option F.Call) → τ → PMF ((Shows F x × Writes) × τ))
    (H : (c : F.Call) → τ → PMF (Shown F c × τ)) (h0 : ∀ t, H' none t = .pure ((k, []), t)) (h1 : ∀ c t, H' (some c) t = H c t)
    (D : Prog (Option F.Call) (fun x => Shows F x × Writes) α) (t : τ) : lawWith H' D t = lawWith H (D.via (known k)) t := by
  induction D generalizing t with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext fun b => ih b t)
  | ask x f ih =>
    rcases x with _ | c
    · rw [lawWith, h0, PMF.pure_bind]; exact ih _ t
    · rw [lawWith, h1]; exact congrArg _ (funext fun r => ih r.1 r.2)

/-! ## The run of the signing forger -/
def signed (pre : Bytes) (L : ℕ) (k : Public) (x : Pair) : P (Bytes × Sig) := do
  let m ← sample (message pre)
  pure (m, (← Stock.sign call 55 L k.1 x m).getD ⟨[], 0, fun _ => false⟩)
def lifted : (x : Bytes ⊕ F.Call) → Prog (Bytes ⊕ Option F.Call) (Two (fun _ => Out) (Shows F)) (Two (fun _ => Out) F.Reply x)
  | .inl x => call (R := Two (fun _ => Out) (Shows F)) (.inl x)
  | .inr c => call (R := Two (fun _ => Out) (Shows F)) (.inr (some c))
def closing (pre : Bytes) (L : ℕ) (a : (Bytes × Sig) × Pair) : Forger (showing F) := do
  let k : Public ← call (R := Two (fun _ => Out) (Shows F)) (.inr none)
  if Preimage k a.2 then (signed pre L k a.2).via fun x => call (R := Two (fun _ => Out) (Shows F)) (.inl x) else pure a.1
theorem signing_eq (pre L) (A : Finder F) : signing F pre L A = A.via lifted >>= closing pre L := by
  unfold signing; congr 2
theorem serve_signing (pre L) (A : Finder F) (k : Key) (s) : (signing F pre L A).serve (hostAll (showing F) C k) s =
    A.serve (hostAll F C k) s >>= fun r => if Preimage k.pub r.1.2 then (·, r.2) <$> signed pre L k.pub r.1.2 else pure (r.1.1, r.2) := by
  have e : (fun x s => (lifted x).serve (hostAll (showing F) C k) s) = hostAll F C k := by
    funext x s; cases x <;> exact bind_ret _
  rw [signing_eq, bind_eq, Law.serve_bind, serve_via, e]
  refine congrArg _ (funext fun r => ?_)
  show Prog.serve _ (if Preimage k.pub r.1.2 then _ else _) r.2 = _
  split_ifs
  · exact pass (F := showing F) k _ _
  · rfl
theorem message_mass (pre : Bytes) (S : Set Bytes) {n : ℕ} (h : S.encard ≤ n) :
    mean (message pre) (fun m => ind (m ∈ S)) ≤ n / 2 ^ 512 := by
  refine (mean_map' ..).trans_le ((mean_unif_set {d : Dig | pre ++ List.ofFn d ∈ S} n (le_trans ?_ h)).trans_eq (by rw [card_Dig]))
  exact Set.encard_le_encard_of_injOn (f := fun d => pre ++ List.ofFn d) (fun _ h => h)
    fun _ _ _ _ e => List.ofFn_injective (List.append_cancel_left e)
variable (g : Bytes → Out) (pre : Bytes) (L : ℕ)
/-- The chance that the stock signer gives no answer on a random message. -/
def stalls (k : Key) : ℝ≥0∞ := mean (message pre) fun m =>
  mean (fixed (V := fun _ => Out) g (Stock.sign call 55 L k.1 k.2 m)) fun r => ind (r = none)
theorem signs_new {k : Key} (hk : size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4) {x : Pair} (hx : Preimage k.pub x) (S : Set Bytes) {n : ℕ}
    (h : S.encard ≤ n) : 1 ≤ mean (fixed (V := fun _ => Out) g (signed pre L k.pub x))
      (fun a => ind (acc g k.pub.pk a.1 a.2 ∧ a.1 ∉ S)) + (stalls g pre L k + n / 2 ^ 512) := by
  refine le_trans ?_ (add_le_add_right (add_le_add_right (message_mass pre S h) _) _)
  simp only [signed, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure, stalls, ← mean_add]
  refine le_mean _ fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [ind_pos hm]; exact le_add_left le_add_self
  · simp only [hm, not_false_eq_true, and_true]
    exact (signs (fixed_call g) L k.1 hk ⟨hx.1, hx.2.1⟩ hx.2.2 m _).trans (add_le_add_right le_self_add _)
def failing (χ : PMF Pair) : P Prop := do
  let a ← sample (unif _); let s ← sample χ; let m ← sample (message pre)
  (← Stock.sign call 55 L a s m).elim (pure True) fun σ => do pure (sampleInBall (← call σ.ct) = 0)
theorem stalls_le (χ : PMF Pair) : mean (ideal χ) (stalls g pre L) ≤ fixed (V := fun _ => Out) g (failing pre L χ) True := by
  show mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _ ≤ _
  simp only [failing, fixed_bind, fixed_sample, bind_true, mean_bind, mean_pure, stalls]
  refine mean_mono _ fun a _ => mean_mono _ fun s _ => mean_mono _ fun m _ => mean_mono _ fun r _ => ?_
  cases r with
  | none => exact (ind_le_one _).trans (le_of_eq ((pure_true True).trans (ind_pos trivial)).symm)
  | some σ => rw [ind_neg (Option.some_ne_none σ)]; exact zero_le
theorem log_short (k : Key) (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) :
    ∀ r ∈ (fixed (V := fun _ => Out) g (A.serve (hostAll F C k) (F.start, []))).support, r.2.2.length ≤ C.Q := by
  refine fixed_keeps g (hostAll F C k) (fun s => s.2.length ≤ C.Q) (fun x s hs r hr => ?_) A _ (Nat.zero_le _)
  rcases x with x | c
  · exact (PMF.mem_support_pure_iff ..).1 hr ▸ hs
  · rw [hostAll, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    refine fixed_keeps g (answerAll C k.pub.pk) (fun l => l.length ≤ C.Q) (fun y l hl r hr => ?_) _ _ hs r' hr'
    rcases y with ct | ⟨msg, p⟩
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ hl
    · rw [answerAll] at hr; split_ifs at hr with h
      · simp only [fixed_bind, fixed_digest (fixed_call g), fixed_sample, fixed_looks, fixed_pure, PMF.pure_bind,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨z, -, rfl⟩ := hr; exact h
      · exact (PMF.mem_support_pure_iff ..).1 hr ▸ hl
variable {g pre L} {χ : PMF Pair} {κ : ℝ} (A : Finder F)
/-- Both games at once: `new` says that a signature is not excused, which holds for each message outside the set `S`. -/
theorem either_le (short : Short χ) (hκ : 0 ≤ κ) (ratio : RatioLe (.ofReal κ) F.key (ideal χ)) {p p' : P Prop}
    (new : (Bytes → Out) → Key → F.State × List Bytes → Bytes × Sig → Prop) (S : F.State × List Bytes → Set Bytes) {n : ℕ}
    (hS : ∀ s, s.2.length ≤ C.Q → (S s).encard ≤ n) (out : ∀ g k s a, a.1 ∉ S s → new g k s a)
    (hp : ∀ g, fixed (V := fun _ => Out) g p True = mean F.key fun k =>
      mean (fixed (V := fun _ => Out) g (A.serve (hostAll F C k) (F.start, []))) fun r =>
        ind (F.valid r.2.1 ∧ (acc g k.pub.pk r.1.1.1 r.1.1.2 ∧ new g k r.2 r.1.1 ∨ Preimage k.pub r.1.2)))
    (hp' : ∀ g, fixed (V := fun _ => Out) g p' True = mean F.key fun k =>
      mean (fixed (V := fun _ => Out) g ((signing F pre L A).serve (hostAll (showing F) C k) (F.start, []))) fun r =>
        ind (acc g k.pub.pk r.1.1 r.1.2 ∧ F.valid r.2.1 ∧ new g k r.2 r.1)) :
    Pr p ≤ Pr p' + κ * fail .rom pre χ L + n / 2 ^ 512 := by
  have fix (g) : fixed (V := fun _ => Out) g p True ≤ fixed (V := fun _ => Out) g p' True +
      .ofReal κ * fixed (V := fun _ => Out) g (failing pre L χ) True + n / 2 ^ 512 := by
    refine le_trans ?_ (add_le_add_left (add_le_add_right ((ratio.mean_le _).trans (mul_le_mul_right (stalls_le g pre L χ) _)) _) _)
    rw [hp, hp', ← mean_add, ← mean_add_const]
    refine mean_mono _ fun k hk => ?_
    have hk : size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4 := by
      obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 (ratio.support_subset hk)
      obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      exact (PMF.mem_support_pure_iff ..).1 h ▸ short s hs
    rw [serve_signing, fixed_bind, mean_bind, add_assoc, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    by_cases v : F.valid r.2.1
    · split_ifs with h
      · rw [fixed_map, mean_map']
        refine (ind_le_one _).trans ((signs_new g pre L hk h (S r.2) (hS _ (log_short g k A r hr))).trans ?_)
        exact add_le_add_left (mean_mono _ fun a _ => ind_mono fun w => ⟨w.1, v, out g k r.2 a w.2⟩) _
      · rw [fixed_pure, mean_pure]
        exact le_add_right (ind_mono fun w => let w := w.2.resolve_right h; ⟨w.1, v, w.2⟩)
    · rw [ind_neg fun w => v w.1]; exact zero_le
  let _ : MeasurableSpace Out := ⊤
  have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have m (p : P Prop) : Measurable fun g => avg (fixed (V := fun _ => Out) (cover (fun _ => none) g) p) fun a => if a then 1 else 0 :=
    (measurable_fixed p _).comp (measurable_cover _)
  have h : law p (fun _ => none) True ≤ law p' (fun _ => none) True + .ofReal κ * law (failing pre L χ) (fun _ => none) True +
      n / 2 ^ 512 := by
    simp only [Ladder.law_eq_lazy, ← Whole.avg_true, lazy_eq_integral] at fix ⊢
    rw [← lintegral_const_mul _ (m _), ← lintegral_add_left (m p')]
    refine (lintegral_mono fun g => fix _).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have t := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := κ)) (law_top (failing pre L χ))
  have t' : (n : ℝ≥0∞) / 2 ^ 512 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top n) (pow_ne_zero _ two_ne_zero)
  have h := toReal_le_add (ENNReal.add_ne_top.2 ⟨law_top _, t⟩) t' h
  rw [ENNReal.toReal_add (law_top _) t, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h
  exact h.trans (le_of_eq (congrArg (Pr p' + κ * · + n / 2 ^ 512) (Ladder.rom_pr _).symm))
theorem secondWin : SecondWin := by
  intro F C A pre L
  refine ⟨fun χ κ short hκ ratio => ⟨?_, fun excused n hn => ?_⟩, fun good Φ h ball k D hk => ?_,
    fun X excused good Φ h ball k D hk => ?_, fun w h => ⟨?_, ?_⟩, fun good h k x s hk => ?_, fun w h k x s => ?_,
    fun X => ⟨fun w h k x s => ?_, fun k h x s => ?_⟩, fun N sends => ?_⟩
  · refine either_le (C := C) A short hκ ratio (fun _ _ s a => a.1 ∉ s.2) (fun s => {m | m ∈ s.2}) (fun s hs => ?_) (fun _ _ _ _ h => h)
      (fun g => ?_) fun g => ?_
    · rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans hs
    · simp only [gameEither, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_call g), PMF.pure_bind, fixed_pure, pure_true]
    · simp only [gameAll, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_call g), PMF.pure_bind, fixed_pure, pure_true]
  · refine either_le (C := C) A short hκ ratio (fun g k s a => ¬ excused s.1 a.1 (wOf g k.pub.pk a.2)) (fun s => {m | ∃ w, excused s.1 m w})
      (fun s _ => hn s.1) (fun _ _ _ _ h e => h ⟨_, e⟩) (fun g => ?_) fun g => ?_
    · simp only [strictEither, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_call g), fixed_recompute (fixed_call g),
        PMF.pure_bind, fixed_pure, pure_true]
    · simp only [strictAll, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_call g), fixed_recompute (fixed_call g),
        PMF.pure_bind, fixed_pure, pure_true]
  · rw [law_known k.pub _ (detached F C ball k) (fun _ => PMF.pure_map ..) (fun _ _ => rfl),
      law_known k.pub _ (fun x s => fixed ball (F.sim k.pub x s)) (fun _ => rfl) fun _ _ => rfl]
    exact h ball k _ hk
  · rw [law_known k.pub _ (detached F C ball k) (fun _ => PMF.pure_map ..) (fun _ _ => rfl),
      law_known k.pub _ (spared C X ball k.pub) (fun _ => PMF.pure_map ..) fun c t => ?_]
    · exact h ball k _ hk
    · have : spare C X.showing ball = spare C X ball := by funext y s; cases y <;> rfl
      unfold spared; rw [this]
  · rintro k (_ | c) s
    exacts [trivial, h.step k c s]
  · rintro k (_ | c) s
    exacts [⟨trivial, Nat.zero_le _⟩, h.sim k c s]
  · cases x; exacts [trivial, h k _ s hk]
  · cases x; exacts [trivial, h k _ s]
  · cases x; exacts [trivial, h k _ s]
  · cases x; exacts [trivial, h _ s]
  have e : signing F pre L A = wrapped (pure ()) (fun x s => (·, s) <$> lifted x) (fun a _ => closing pre L a) A := by
    rw [signing_eq, wrapped, pure_bind, serve_still, bind_map_left]
  have fwd : Forwards (fun x (s : Unit) => (·, s) <$> lifted (F := F) x) Sum.isLeft Sum.isLeft := by
    rintro (x | c) s h
    · exact ⟨.inl x, id, rfl, rfl⟩
    · cases h
  have hash : ∀ x (s : Unit), ¬ Sum.isLeft x → Law.Spends Sum.isLeft ((·, s) <$> lifted (F := F) x) 0 fun _ _ => True := by
    rintro (x | c) s h
    exacts [absurd rfl h, ⟨le_rfl, fun _ => trivial⟩]
  have msgs : ∀ x (s : Unit), ¬ Sum.isLeft x → Law.Spends (!Sum.isLeft ·) ((·, s) <$> lifted (F := F) x) 1 fun _ _ => True := by
    rintro (x | c) s h
    exacts [absurd rfl h, ⟨le_rfl, fun _ => trivial⟩]
  have fin (a) (_ : Unit) : Law.Spends Sum.isLeft (closing (F := F) pre L a) (2 * L + 2) fun _ _ => True := by
    refine ⟨Nat.zero_le _, fun k => ?_⟩
    show Law.Spends _ (if Preimage k a.2 then _ else _) (2 * L + 2) _
    split_ifs
    · exact spends_via _ (fun _ => Prog.Calls.call _) (spends_true fun m =>
        (Prog.Calls.sign (k := 1) Prog.Calls.call_one 55 L k.1 a.2 m).bind_le (fun _ => Prog.Calls.pure _ 0) (by omega))
    · trivial
  have fin' (a) (_ : Unit) : Law.Spends (!Sum.isLeft ·) (closing (F := F) pre L a) 1 fun _ _ => True := by
    refine ⟨le_rfl, fun k => ?_⟩
    show Law.Spends _ (if Preimage k a.2 then _ else _) 0 _
    split_ifs
    · exact spends_via (c := fun _ => false) _ (fun _ => Prog.Calls.call _) (spends_true (Prog.Calls.none _ _))
    · trivial
  rw [e]
  refine ⟨?_, fun v h => ?_, fun q h => ?_⟩
  · simpa only [one_mul] using sends_wrapped (p := pure ()) trivial fwd sends msgs fin'
  · simpa only [zero_mul, zero_add] using bounds_wrapped (p := pure ()) trivial fwd sends hash fin h
  · simpa only [zero_mul, zero_add] using calls_wrapped (p := pure ()) trivial fwd sends hash fin h
end Common.KeyOnly
