import Fips204.Proof.Derived.Ideal
import Common.Hops.Statement.Boxes
/-! # Game 1 beside the ideal game, until the game itself reads a point where SampleInBall runs out

The honest algorithms of Game 1 log their reads of H. The two games agree on each run in which no logged answer at a point of
48 bytes makes SampleInBall run out. The forger's own calls are not counted. -/
noncomputable section
namespace Fips204.Derived
open Common Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {α β γ δ σ τ : Type} {G : Bytes → ℕ → Fin 256} {b : Bound} {T : Table}

abbrev Seen := Hop.Seen fun _ : Bytes => Long
def Bad (b : Bound) (l : Seen) : Prop := ∃ a ∈ l, a.1.length = 48 ∧ ballOf b a.2 = none
abbrev logAll : (y : Bytes) → Seen → LongProg (Long × Seen) := Hop.logger fun _ => true
/-- The run of a program that logs its reads after the log l. -/
def runL (p : LongProg α) (l : Seen) (T : Table) : PMF ((α × Seen) × Table) := run (p.serve logAll l) T
variable {l : Seen}
theorem runL_pure (a : α) : runL (pure a) l T = .pure ((a, l), T) := rfl
theorem runL_bind (p : LongProg α) (f : α → LongProg β) :
    runL (p >>= f) l T = (runL p l T).bind fun r => runL (f r.1.1) r.1.2 r.2 := by
  rw [runL, serve_seq, run, lawWith_seq]; rfl
theorem runL_sample (μ : PMF α) (f : α → LongProg β) : runL (sample μ >>= f) l T = μ.bind fun a => runL (f a) l T := rfl
theorem runL_call (y : Bytes) (f : Long → LongProg β) :
    runL (call y >>= f) l T = (ro longs y T).bind fun r => runL (f r.1) (⟨y, r.1⟩ :: l) r.2 := rfl
theorem bad_stays (p : LongProg α) (h : Bad b l) : ∀ r ∈ (runL p l T).support, Bad b r.1.2 := by
  induction p using Prog.induction_do generalizing l T with
  | hp a => intro r hr; rw [runL_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | hs β μ k ih => intro r hr; rw [runL_sample, PMF.mem_support_bind_iff] at hr; obtain ⟨a, -, hr⟩ := hr; exact ih a h r hr
  | hc y k ih =>
    intro r hr; rw [runL_call, PMF.mem_support_bind_iff] at hr; obtain ⟨a, -, hr⟩ := hr
    exact ih a.1 (h.imp fun _ e => ⟨List.mem_cons_of_mem _ e.1, e.2⟩) r hr
theorem forget (p : LongProg α) : (runL p l T).map (fun r => (r.1.1, r.2)) = run p T := by
  induction p using Prog.induction_do generalizing l T with
  | hp a => rw [runL_pure, PMF.pure_map]; rfl
  | hs β μ k ih => rw [runL_sample, PMF.map_bind, run, lawWith_sample_seq]; exact congrArg _ (funext fun a => ih a)
  | hc y k ih => rw [runL_call, PMF.map_bind, run, lawWith_call_seq]; exact congrArg _ (funext fun a => ih a.1)
theorem runL_readAll {n : ℕ} (pt : Fin n → Bytes) (f : List (Bytes × Long) → LongProg α) :
    runL (readAll fresh (List.ofFn pt) >>= f) l T =
      (each n fun _ => unif Long).bind fun os => runL (f (List.ofFn fun i => (pt i, os i))) l T := by
  have e (ys : List Bytes) (f : List (Bytes × Long) → LongProg α) :
      (readAll fresh ys >>= f).serve logAll l = readAll fresh ys >>= fun M => (f M).serve logAll l := by
    induction ys generalizing f with
    | nil => rfl
    | cons y ys ih =>
      simp only [readAll, LawfulMonad.bind_assoc, pure_bind]
      exact congrArg (Prog.draw _) (funext fun o => ih _)
  rw [runL, e, run_readAll]; rfl

/-- The log is bad, or Rel holds. -/
def Until (b : Bound) (Rel : α → Table → β → Prop) (r : (α × Seen) × Table) (r' : β) : Prop := Bad b r.1.2 ∨ Rel r.1.1 r.2 r'
theorem both_all {Rel : α → β → Prop} {p : PMF α} (q : PMF β) (h : ∀ a ∈ p.support, ∀ c, Rel a c) : Both Rel 0 p q :=
  ⟨never q h 0, .of_forall q h⟩
variable {Rel : α → Table → β → Prop} {Rel₂ : γ → Table → δ → Prop}
theorem both_bad (p : LongProg α) (q : PMF β) (h : Bad b l) : Both (Until b Rel) 0 (runL p l T) q :=
  both_all q fun r hr _ => .inl (bad_stays p h r hr)
theorem until_bind {p : LongProg α} {q : PMF β} {f : α → LongProg γ} {f' : β → PMF δ} (c : Both (Until b Rel) 0 (runL p l T) q)
    (c₂ : ∀ a l T x, Rel a T x → Both (Until b Rel₂) 0 (runL (f a) l T) (f' x)) :
    Both (Until b Rel₂) 0 (runL (p >>= f) l T) (q.bind f') := by
  rw [runL_bind, ← add_zero 0]
  exact c.bind fun r x e => e.elim (both_bad _ _) (c₂ _ _ _ _)
theorem read_until (y : Bytes) {f : Long → LongProg α} {f' : Out → LongProg β} {Rel : α → Table → β × Table → Prop}
    (h : ∀ o l T', Grows T T' → T' y = some o → (y.length = 48 → ballOf b o ≠ none) →
      Both (Until b Rel) 0 (runL (f o) l T') (run (f' (head o)) T')) :
    Both (Until b Rel) 0 (runL (call y >>= f) l T) (run (short y >>= f') T) := by
  rw [short, bind_map_left, runL_call, run, lawWith_call_seq, ← add_zero 0]
  refine (Both.refl _).supp.bind ?_
  rintro r _ ⟨rfl, s, -⟩
  by_cases x : y.length = 48 ∧ ballOf b r.1 = none
  · exact both_bad _ _ ⟨_, List.mem_cons_self, x⟩
  obtain ⟨u, v⟩ := mem_ro _ s
  have u' : r.2 = upd T y r.1 := u
  refine h _ _ _ (fun z o hz => ?_) (u' ▸ upd_self ..) fun a c => x ⟨a, c⟩
  rw [u']
  by_cases x : z = y
  · subst x; rw [upd_self, v o hz]
  · rw [upd_ne _ x, hz]

/-! ## The signer and the verifier -/
def Signs (T : Table) (v : Option (Bytes × Vector Rq 5 × Vector R2 6)) (T₁ : Table) (r : Option Sig × Table) : Prop :=
  T₁ = r.2 ∧ Grows T T₁ ∧ r.1 = v.map toS ∧ ∀ σ ∈ r.1, Valid σ
variable (k : Key) (hb : b.ball ≤ 256)
include hb
theorem attempt_until {mu rho : Bytes} (hmu : mu.length = 64) (hr : rho.length = 64) (kappa L) :
    Both (Until b fun a T₁ r' => ∃ v, a.1 = some v ∧ Signs T v T₁ r') 0
      (runL (attemptP G b call fresh k.A ((modq k.s1).map ntt) ((modq k.s2).map ntt) ((modq k.t0).map ntt) mu rho kappa L) l T)
      (run (Stock.attempt short 55 k.a.2 k.s mu) T) := by
  rw [attemptP_eq, runL_readAll, attempt_answer, run, lawWith_sample_seq, ← mask_law mask_reader, PMF.bind_map, ← add_zero 0]
  refine (Both.refl _).bind fun os os' e => ?_
  subst e
  have rd := patch_ofFn (G := G) (counter_inj rho kappa (show 5 ≤ 256 by norm_num)) os L
  generalize List.ofFn (fun i : Fin 5 => (rho ++ integerToBytes (kappa + i) 2, os i)) ++ L = L' at rd ⊢
  have mask {X : Xof} (e : ∀ y, y.length = 66 → X.H y = (patch G L').H y) : expandMask ml65 X rho kappa = maskOf os :=
    mask_read fun r => (e _ (by simp [hr, integerToBytes])).trans (rd r)
  have lx : (commit ml65 k.A mu (maskOf os)).length = 832 := by rw [commit_eq, List.length_append, hmu, length_w1Encode]
  rw [Function.comp, ← commit_eq, mask (X := patch G L') fun _ _ => rfl]
  refine read_until (commit ml65 k.A mu (maskOf os)) fun o _ T₁ w₁ _ _ => ?_
  rw [take_head _ (by norm_num)]
  refine read_until (first o 48) fun oc _ T₂ w₂ v g₂ => ?_
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (g₂ (first_length _ _))
  obtain ⟨v, e1, e2⟩ := respond_eq k (maskOf os) (first o 48) c
  have val : ∀ σ ∈ v.map toS, Valid σ := fun σ hσ => answer_valid (e2.trans hσ) (first_length _ _)
  have l48 := first_length o 48
  dsimp only
  rw [ball_head hb hc, e2, attempt_split, mask fun y hy => by rw [patch_ne (by intro e; rw [e] at l48; omega), patch_ne (by intro e; rw [e] at lx; omega)],
    h_read ((patch_ne (by intro e; rw [e] at l48; omega) _ _).trans (patch_self ..)), show ml65.lambda / 4 = 48 from rfl, ball_read (y := first o 48) (patch_self ..), hc,
    Option.bind_some, e1]
  exact Both.pure (.inr ⟨v, rfl, rfl, w₁.trans w₂, rfl, val⟩)
theorem attempts_until {mu rho : Bytes} (hmu : mu.length = 64) (hr : rho.length = 64) (n kappa : ℕ) (L) :
    Both (Until b (Signs T)) 0
      (runL (attemptsP G b call fresh k.A ((modq k.s1).map ntt) ((modq k.s2).map ntt) ((modq k.t0).map ntt) mu rho n kappa L) l T)
      (run (firstSome (Stock.attempt short 55 k.a.2 k.s mu) n) T) := by
  induction n generalizing kappa L T l with
  | zero => exact Both.pure (.inr ⟨rfl, fun _ _ h => h, rfl, nofun⟩)
  | succ n ih =>
    rw [attemptsP, firstSome_succ, run, lawWith_seq]
    refine until_bind (attempt_until k hb hmu hr kappa L) ?_
    rintro ⟨_, L'⟩ l T₁ ⟨σ, _⟩ ⟨v, rfl, rfl, w, rfl, val⟩
    cases v with
    | none => exact (ih _ _).mono (fun _ _ r => r.imp_right fun ⟨a, d, e⟩ => ⟨a, w.trans d, e⟩) le_rfl
    | some v => exact Both.pure (.inr ⟨rfl, w, rfl, val⟩)
theorem sign_until (h : k.Fits G b) {K : Bytes} (hK : K.length = 32) {t : Long} (ht : T k.pk = some t) (M rnd : Bytes) :
    Both (Until b fun a T₁ r' => T₁ = r'.2 ∧ Grows T T₁ ∧ a = r'.1.map encodeSig ∧ ∀ σ ∈ r'.1, Valid σ) 0
      (runL (signP G b call fresh (skEncode ml65 (k.secret K (first t 64))) M rnd) l T)
      (run (Stock.sign short 55 b.tries k.a k.s M) T) := by
  rw [signP, k.decode_secret h hK (first_length _ _), Stock.sign, digest, k.image_eq, k.encode_eq]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [short, bind_map_left, run, lawWith_call_seq (x := k.pk), ro_some _ ht, PMF.pure_bind, take_head _ (by norm_num)]
  refine read_until (first t 64 ++ M) fun om _ T₁ w₁ _ _ => ?_
  rw [take_head _ (by norm_num), runL_sample]
  refine (Both.left (Bad := fun _ => False) (ε := 0) _ (by simp [ind]) fun or _ => ?_).mono (fun _ _ r => r) (zero_add _).le
  rw [expand_G, show (k.secret K (first t 64)).rho = List.ofFn k.rho from rfl, show (patch G []).G = G from rfl, h.1]
  dsimp only
  rw [← PMF.bind_pure (run (firstSome _ _) _)]
  refine until_bind (attempts_until k hb (first_length om 64) (first_length or 64) b.tries 0 []) ?_
  rintro v _ T₂ ⟨_, _⟩ ⟨rfl, w, rfl, val⟩
  refine Both.pure (.inr ⟨rfl, w₁.trans w, ?_, val⟩)
  cases v with
  | none => rfl
  | some v => exact congrArg some (encode_toS v).symm
theorem verify_until (h : k.Fits G b) (M : Bytes) {sig ct z hint} (hl : sig.length = 3309)
    (e : sigDecode ml65 sig = (ct, z, some hint)) :
    Both (Until b fun a _ r' => (a = some true ↔ r'.1)) 0 (runL (verifyP G b call k.pk M sig) l T)
      (run (Common.accepts short 55 (PK.of k.a (toVec k.t)) M (toSig ct z hint)) T) := by
  have lp := k.pk_trip
  have lc : ct.length = 48 := by
    rw [show ct = (sigDecode ml65 sig).1 by rw [e], sigDecode, part, List.length_take, List.length_drop, hl]; rfl
  have wz : Within (-ml65.gamma1) ml65.gamma1 z := by have := sigDecode_z_within stock65 sig; rwa [e] at this
  rw [verifyP, accepts_calls, k.encode_eq]
  refine read_until k.pk fun tr _ T₁ _ _ _ => ?_
  rw [take_head _ (by norm_num)]
  refine read_until (first tr 64 ++ M) fun om _ T₂ _ _ _ => ?_
  rw [take_head _ (by norm_num), e]
  refine read_until ct fun oc _ T₃ _ _ g₃ => ?_
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (g₃ lc)
  have eA (L) : expandA ml65 (patch G L) b (pkDecode ml65 k.pk).1 = some k.A := by rw [expand_G, lp.2]; exact h.1
  dsimp only
  rw [eA, ball_read (patch_self ..), hc, ball_head hb hc]
  simp only [Option.getD_some]
  rw [last_eq k.pk _ ct, k.toPK_eq]
  generalize hx : lastPoint (PK.of k.a (toVec k.t)) (first om 64) (toSig ct z hint) c.get = x
  have lx : x.length = 832 := by rw [← hx, lastPoint, List.length_append, first_length, length_w1Encode]
  refine read_until x fun o _ T₄ _ _ _ => Both.pure (.inr ?_)
  dsimp only
  rw [verifyMu_eq, if_neg (show ¬ (k.pk.length ≠ ml65.pkLen ∨ sig.length ≠ ml65.sigLen) from not_or.2 ⟨not_not.2 lp.1, not_not.2 hl⟩), e]
  dsimp only [Option.elim_some]
  rw [eA, ball_read ((patch_ne (by intro e; rw [e] at lx; omega) _ _).trans (patch_self ..)), hc, Option.bind_some, Option.bind_some,
    last_eq k.pk _ ct, k.toPK_eq, hx, h_read (patch_self ..), take_head _ (by norm_num), Option.some.injEq, decide_eq_true_iff]
  simp only [toSig, size_toVec wz, weight_toVec]
  exact (and_iff_left (sigEncode_sigDecode stock65 hl e).2).symm
end Fips204.Derived
