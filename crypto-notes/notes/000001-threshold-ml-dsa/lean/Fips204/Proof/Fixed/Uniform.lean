import Fips204.Proof.Fixed.Hops
import Common.Tools.Norm
import Common.Tools.Encoding
/-! # The game on uniform draws is the ideal game, until SampleInBall runs out -/
noncomputable section
namespace Fips204.Fixed
open Common Common.Prog Fips204.Derived Common.Threshold.Witness Function
open scoped ENNReal
set_option maxRecDepth 10000
variable {X : Xof} {b : Bound} {strong full : Bool} {Q α β σ τ : Type} {V : Q → Type}

/-! ## Couplings up to a bad state -/
theorem both_left {Rel : α → β → Prop} {p : PMF α} (q : PMF β) (h : ∀ a ∈ p.support, ∀ c, Rel a c) : Both Rel 0 p q :=
  ⟨fun F F' _ hF => by
    rw [one_mul, add_zero]
    exact (mean_const q _).ge.trans (mean_mono q fun c _ => mean_le p fun a ha => hF a c (h a ha c)),
  Coupled.of_forall _ h⟩
theorem both_all {Rel : α → β → Prop} {p : PMF α} {q : PMF β} (h : ∀ a ∈ p.support, ∀ c ∈ q.support, Rel a c) : Both Rel 0 p q :=
  (both_left (Rel := fun _ _ => True) q fun _ _ _ => trivial).supp.mono (fun a c r => h a r.2.1 c r.2.2) le_rfl
theorem both_bind {Rel : α → β → Prop} {α' β' : Type} {Rel₂ : α' → β' → Prop} {p q} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Both Rel 0 p q) (c₂ : ∀ a a', Rel a a' → Both Rel₂ 0 (f a) (f' a')) : Both Rel₂ 0 (p.bind f) (q.bind f') :=
  (c.bind c₂).mono (fun _ _ r => r) (add_zero _).le
theorem run_until {h : (x : Q) → σ → PMF (V x × σ)} {h' : (x : Q) → τ → PMF (V x × τ)} {Bad : σ → Prop} {Inv : σ → τ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (step : ∀ x s t, Inv s t → Both (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 0 (h x s) (h' x t))
    (p : Prog Q V α) {s : σ} {t : τ} (i : Inv s t) :
    Both (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Both.pure (.inr ⟨rfl, i⟩)
  | draw l k ih => exact both_bind (Both.refl l) fun y _ e => e ▸ ih y i
  | ask x k ih =>
    refine both_bind (step x s t i) ?_
    rintro ⟨v, s'⟩ ⟨v', t'⟩ (w | ⟨rfl, w⟩)
    · exact both_left _ fun r hr _ => .inl (lawWith_inv stays _ w r hr)
    · exact ih v w
theorem val_serve (h : (x : Q) → σ → Closed (V x × σ)) (p : Prog Q V α) (s : σ) :
    val (p.serve h s) = lawWith (fun x s => val (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun y => ih y s)
  | ask x k ih => exact (fixed_bind _ (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))

/-! ## One request -/
abbrev hash (X : Xof) : Bytes → Closed Out := fun x => pure (X.out x)
def Miss (X : Xof) (b : Bound) (points : List Bytes) : Prop := ∃ ct ∈ points, sampleInBall ml65 X b ct = none
abbrev box : PMF (Vec 5 ℤ) := boxInt 5 (-524287) 1048575
def nonces (n : ℕ) : PMF Nonces := (fun ys => List.ofFn fun i => ofVec (ys i)) <$> each n fun _ => box
theorem nonces_succ (n : ℕ) : nonces (n + 1) = box.bind fun y => (nonces n).map (ofVec y :: ·) := by
  simp only [nonces, each_succ, map_bind, map_pure, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  refine congrArg _ (funext fun y => ?_)
  rw [PMF.monad_map_eq_map, PMF.map_comp]; rfl
variable (k : Key)
theorem passes_both (hb : b.ball ≤ 256) (mu : Bytes) (n : ℕ) :
    Both (fun ys s => Miss X b (ys.map (commitment X k.A mu)) ∨
      passes X b k.A k.s1 k.s2 k.t0 mu ys = s.map encodeSig ∧ ∀ x ∈ s, Valid x) 0
      (nonces n) (val (firstSome (Stock.attempt (hash X) 55 k.a.2 k.s mu) n)) := by
  induction n with
  | zero => exact both_all fun ys hy s hs => .inr (by
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hs
      exact ⟨rfl, nofun⟩)
  | succ n ih =>
    rw [nonces_succ, firstSome_succ]
    generalize hp : firstSome (Stock.attempt (hash X) 55 k.a.2 k.s mu) n = p at ih ⊢
    rw [attempt_answer]
    simp only [LawfulMonad.bind_assoc, pure_bind, val_sample]
    refine both_bind (Both.refl box) ?_
    rintro y _ rfl
    have ec : take 48 (X.out (mu ++ Common.w1Encode (Common.highBits (k.a.2.app (Common.modq y))))) =
        commitment X k.A mu (ofVec y) := by
      rw [take_out _ (by norm_num), ← toVec_ofVec y, ← commit_eq, toVec_ofVec]; rfl
    rw [ec]
    cases hc : sampleInBall ml65 X b (commitment X k.A mu (ofVec y)) with
    | none =>
      refine both_left _ fun ys hy _ => .inl ?_
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ⟨_, List.mem_cons_self, hc⟩
    | some c =>
      obtain ⟨v, e, e'⟩ := respond_eq k (ofVec y) (commitment X k.A mu (ofVec y)) c
      have ep (ys) : passes X b k.A k.s1 k.s2 k.t0 mu (ofVec y :: ys) =
          (v.map enc).elim (passes X b k.A k.s1 k.s2 k.t0 mu ys) some := by
        rw [passes, pass_eq, hc, Option.bind_some]; erw [e]; rfl
      rw [toVec_ofVec] at e'
      rw [ball_out hb hc, e']
      cases v with
      | none =>
        rw [← PMF.map_id (val _)]
        refine Both.map (ih.mono (fun ys s r => r.imp (fun ⟨ct, m, w⟩ => ⟨ct, List.mem_cons_of_mem _ m, w⟩) fun r => ?_) le_rfl)
        rw [ep]; exact r
      | some v =>
        refine both_all fun ys hy s hs => .inr ?_
        obtain ⟨ys, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hs
        refine ⟨(ep ys).trans (congrArg some (encode_toS v).symm), ?_⟩
        rintro _ ⟨⟩
        exact answer_valid e' (h_length _ _)

abbrev IdealLog := List (Bytes × Option Sig)
/-- The log of the standard's game is the encoded log of the ideal signer. -/
def Logs (st : State) (log : IdealLog) : Prop :=
  st.1 = log.map (fun e => (e.1, e.2.map encodeSig)) ∧ ∀ e ∈ log, ∀ s ∈ e.2, Valid s
abbrev uniform (b : Bound) : Source fun _ : Empty => Unit := fun _ _ => sample (uniformMasks b)
theorem sign_both (hb : b.ball ≤ 256) {γ : Type} (M : Bytes) (f : Option Bytes → γ) (f' : Option Sig → γ)
    (e : ∀ s : Option Sig, (∀ x ∈ s, Valid x) → f (s.map encodeSig) = f' s) {st log} (i : Logs st log) :
    Both (fun r r' => Miss X b r.2.2 ∨ r.1 = r'.1 ∧ Logs r.2 r'.2) 0
      ((val (signer X b (uniform b) k.A k.s1 k.s2 k.t0 (X.h k.pk 64) (.inr M) st)).map fun r => (f r.1, r.2))
      ((val (Stock.sign (hash X) 55 b.tries k.a k.s M)).map fun s => (f' s, (M, s) :: log)) := by
  have e1 : val (signer X b (uniform b) k.A k.s1 k.s2 k.t0 (X.h k.pk 64) (.inr M) st) =
      (nonces b.tries).map (reply X b k.A k.s1 k.s2 k.t0 (X.h k.pk 64) M st) := PMF.bind_const _ _
  have e2 : Stock.sign (hash X) 55 b.tries k.a k.s M =
      firstSome (Stock.attempt (hash X) 55 k.a.2 k.s (X.h (X.h k.pk 64 ++ M) 64)) b.tries := by
    rw [← take_out _ (by norm_num), ← take_out _ (by norm_num), ← k.encode_eq, ← k.image_eq]; rfl
  rw [e1, e2, PMF.map_comp]
  refine Both.map ((passes_both k hb _ _).mono (fun ys s r => r.imp (fun ⟨ct, m, w⟩ => ⟨ct, List.mem_append_left _ m, w⟩)
    fun r => ?_) le_rfl)
  refine ⟨(congrArg f r.1).trans (e s r.2), ?_, List.forall_mem_cons.2 ⟨r.2, i.2⟩⟩
  rw [List.map_cons, ← i.1, ← r.1]; rfl
theorem stays (M : Bytes) (st : State) (w : Miss X b st.2) :
    ∀ r ∈ (val (signer X b (uniform b) k.A k.s1 k.s2 k.t0 (X.h k.pk 64) (.inr M) st)).support, Miss X b r.2.2 := by
  intro r hr
  rw [show val (signer X b (uniform b) k.A k.s1 k.s2 k.t0 (X.h k.pk 64) (.inr M) st) =
    (nonces b.tries).map (reply X b k.A k.s1 k.s2 k.t0 (X.h k.pk 64) M st) from PMF.bind_const _ _] at hr
  obtain ⟨ys, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨ct, m, w⟩ := w
  exact ⟨ct, List.mem_append_right _ m, w⟩

/-! ## The verdicts -/
/-- The verdict of the games' verifier, which draws nothing. -/
def accepted (X : Xof) (k : PK) (m : Bytes) (s : Sig) : Prop := (size (centred s.z) < 524288 - 196 ∧ s.ct = take 48
  (X.out (lastPoint k (take 64 (X.out (take 64 (X.out k.encode) ++ m))) s (Common.sampleInBall (X.out s.ct))))) ∧
  Common.weight s.h ≤ 55
theorem accepts_eq (k : PK) (m : Bytes) (s : Sig) : Common.accepts (hash X) 55 k m s = pure (accepted X k m s) := rfl
theorem accepted_valid {k : PK} {m s} (h : accepted X k m s) : Valid s :=
  ⟨by rw [h.1.2]; exact length_take (by norm_num) _, h.1.1, h.2⟩
def idealVerdict (X : Xof) (strong : Bool) (k : PK) (m : Bytes) (s : Sig) (log : IdealLog) : Prop :=
  accepted X k m s ∧ if strong then (m, some s) ∉ log else m ∉ log.map Prod.fst
theorem last_iff (hb : b.ball ≤ 256) (h : k.Fits X.G b) {st log m sig ct z hint} (i : Logs st log) (hl : sig.length = 3309)
    (e : sigDecode ml65 sig = (ct, z, some hint)) (hc : sampleInBall ml65 X b (sigDecode ml65 sig).1 ≠ none) :
    (verdict X b strong k.pk ((m, sig), st)).1 ↔ idealVerdict X strong (PK.of k.a (toVec k.t)) m (toSig ct z hint) log := by
  obtain ⟨d, c⟩ := encode_decode hl e
  refine and_congr ?_ ?_
  · rw [agrees X b k.pk m sig k.A hb k.pk_trip.1 (by rw [k.pk_trip.2, expand_G]; exact h.1) (Option.isSome_iff_ne_none.2 hc),
      k.toPK_eq]
    simp only [fixed_accepts, pure_eq_true]
    refine ⟨fun ⟨_, _, _, _, e', w⟩ => ?_, fun w => ⟨hl, _, _, _, e, w⟩⟩
    rw [e] at e'; cases e'; exact w
  dsimp only
  rw [i.1]
  cases strong
  · simp only [Bool.false_eq_true, if_false, List.map_map]; rfl
  · simp only [if_true]
    refine not_congr ⟨fun x => ?_, fun x => List.mem_map.2 ⟨_, x, by rw [Option.map_some, c]⟩⟩
    obtain ⟨⟨m', s⟩, a, x⟩ := List.mem_map.1 x
    obtain ⟨rfl, y⟩ : m' = m ∧ s.map encodeSig = some sig := Prod.mk.inj x
    obtain ⟨s', rfl, y'⟩ := Option.map_eq_some_iff.1 y
    rwa [← d, ← y', decode_encode (i.2 _ a s' rfl)]
theorem last_forward (hb : b.ball ≤ 256) (h : k.Fits X.G b) {st log} (i : Logs st log) (m : Bytes) (s : Sig)
    (w : idealVerdict X strong (PK.of k.a (toVec k.t)) m s log) :
    (verdict X b strong k.pk ((m, encodeSig s), st)).1 ∨ Miss X b (verdict X b strong k.pk ((m, encodeSig s), st)).2 := by
  by_cases hc : sampleInBall ml65 X b (sigDecode ml65 (encodeSig s)).1 = none
  · exact .inr ⟨_, List.mem_cons_self, hc⟩
  have v := accepted_valid w.1
  obtain ⟨l, e⟩ := decode_of_valid v
  rw [last_iff k hb h i l e hc, ← (encode_decode l e).1, decode_encode v]
  exact .inl w
theorem last_back (hb : b.ball ≤ 256) (h : k.Fits X.G b) {st log} (i : Logs st log) (m s : Bytes)
    (w : (verdict X b strong k.pk ((m, s), st)).1) (n : ¬ Miss X b (verdict X b strong k.pk ((m, s), st)).2) :
    idealVerdict X strong (PK.of k.a (toVec k.t)) m (decodeSig s) log := by
  have w1 := w.1
  rw [verifyInternal, verifyMu_eq] at w1
  split_ifs at w1 with l
  · cases w1
  have l : s.length = 3309 := not_not.1 (not_or.1 l).2
  rcases e : sigDecode ml65 s with ⟨ct, z, _ | hint⟩
  · rw [show (sigDecode ml65 s).2.2 = none by rw [e]] at w1; cases w1
  rw [(encode_decode l e).1]
  exact (last_iff k hb h i l e fun hc => n ⟨_, List.mem_cons_self, hc⟩).1 w
end Fips204.Fixed
