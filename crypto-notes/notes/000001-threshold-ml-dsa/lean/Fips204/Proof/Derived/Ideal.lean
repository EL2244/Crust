import Fips204.Proof.Derived.Keys
/-! # Game 1 beside the ideal game, both ways -/
noncomputable section
namespace Fips204.Derived
open Common Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {α β σ : Type} {full strong : Bool} {G : Bytes → ℕ → Fin 256} {b : Bound} {T : Table}

theorem never {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ c, Rel a c) (ε : ℝ≥0∞) :
    Coupled Rel 1 ε p p' := fun F F' _ hF => by
  rw [one_mul]
  exact le_add_right ((mean_const p' _).ge.trans (mean_mono p' fun c _ => mean_le p fun a ha => hF a c (h a ha c)))
theorem run_serve {Q : Type} {A : Q → Type} (h : (x : Q) → σ → LongProg (A x × σ)) (p : Prog Q A α) (s : σ) (f : α × σ → LongProg β) :
    run (p.serve h s >>= f) T = (lawWith (under (ro longs) h) p (s, T)).bind fun r => run (f (r.1, r.2.1)) r.2.2 :=
  ext_mean fun φ => by rw [run, mean_lawWith_seq, mean_lawWith_serve, mean_bind]
theorem skip (y : Bytes) (p : LongProg α) (φ : α → ℝ≥0∞) :
    mean (run (short y >>= fun _ => p) T) (fun r => φ r.1) = mean (run p T) fun r => φ r.1 := by
  rw [short, bind_map_left, run, mean_lawWith_call_seq]
  rcases e : T y with _ | o
  · rw [ro_none _ e, mean_map]; exact (ro_early longs y p T e (φ := fun r => φ r.1) fun _ _ _ => rfl).symm
  · rw [ro_some _ e, mean_pure]

abbrev RealLog := List (Bytes × Option Bytes)
abbrev IdealLog := List (Bytes × Option Sig)
/-- Equal tables, and the standard's log is the encoded log of the ideal signer. -/
def Logs (b : Bound) (k : Key) (t : Long) (u : RealLog × Table) (u' : IdealLog × Table) : Prop :=
  u.2 = u'.2 ∧ Good b u.2 ∧ u.2 k.pk = some t ∧ u.1 = u'.1.map (fun e => (e.1, e.2.map encodeSig)) ∧ ∀ e ∈ u'.1, ∀ s ∈ e.2, Valid s
/-- The verdicts of the two games after the forger's run. -/
def realLast (strong : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (pk m s : Bytes) (log : RealLog) : LongProg Prop :=
  verifyP G b call pk m s >>= fun v => pure (v = some true ∧ if strong then (m, some s) ∉ log else m ∉ log.map Prod.fst)
def idealLast (strong : Bool) (k : PK) (m : Bytes) (s : Sig) (log : IdealLog) : LongProg Prop :=
  Common.accepts short 55 k m s >>= fun v => pure (v ∧ if strong then (m, some s) ∉ log else m ∉ log.map Prod.fst)
/-- The signing oracles. -/
def realSign (G : Bytes → ℕ → Fin 256) (b : Bound) (sk m : Bytes) : LongProg (Option Bytes) :=
  sample (unif (Fin 32 → Fin 256)) >>= fun rnd => signP G b call fresh sk m (List.ofFn rnd)

variable (hb : b.ball ≤ 256) {k : Key} (h : k.Fits G b) {K : Bytes} (hK : K.length = 32) {t : Long}
  {u : RealLog × Table} {u' : IdealLog × Table} (i : Logs b k t u u')
include i in
theorem hash_call {γ : Type} (y : Bytes) (f : Long → γ) : Both (fun r r' => r.1 = r'.1 ∧ Logs b k t r.2 r'.2) (ballRate b)
    ((run ((fun o => (f o, u.1)) <$> call y) u.2).map fun r => (r.1.1, r.1.2, r.2))
    ((run ((fun o => (f o, u'.1)) <$> call y) u'.2).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [run, run, lawWith_map, lawWith_map, lawWith_call, lawWith_call, ← i.1]
  refine (((read_step i.2.1 y).mono ?_ (by split_ifs; exacts [le_rfl, zero_le])).map).map
  rintro r _ ⟨rfl, g, w, -⟩
  exact ⟨rfl, rfl, g, w _ _ i.2.2.1, i.2.2.2⟩
include hb h hK i in
theorem sign_call {γ : Type} (m : Bytes) (f : Option Bytes → γ) (f' : Option Sig → γ)
    (e : ∀ s : Option Sig, (∀ x ∈ s, Valid x) → f (s.map encodeSig) = f' s) :
    Both (fun r r' => r.1 = r'.1 ∧ Logs b k t r.2 r'.2) (b.tries * ballRate b)
    ((run ((fun s => (f s, (m, s) :: u.1)) <$> realSign G b (skEncode ml65 (k.secret K (first t 64))) m) u.2).map
      fun r => (r.1.1, r.1.2, r.2))
    ((run ((fun s => (f' s, (m, s) :: u'.1)) <$> Stock.sign short 55 b.tries k.a k.s m) u'.2).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [run, run, lawWith_map, lawWith_map, realSign, lawWith_sample_seq, ← i.1, ← zero_add (b.tries * ballRate b)]
  refine ((Both.left (Bad := fun _ => False) _ (by simp [ind]) fun rnd _ =>
    (sign_step k hb h hK i.2.1 i.2.2.1 m (List.ofFn rnd)).mono ?_ le_rfl).map).map
  rintro ⟨s₁, T₁⟩ ⟨s, T₂⟩ ⟨e₁, g, w, e₂, v⟩
  dsimp only at e₁ e₂ g w v ⊢
  subst e₁ e₂
  refine ⟨e s v, rfl, g, w _ _ i.2.2.1, by rw [List.map_cons, ← i.2.2.2.1], List.forall_mem_cons.2 ⟨v, i.2.2.2.2⟩⟩
theorem last_both {m sig ct z hint} (hb : b.ball ≤ 256) (h : k.Fits G b) (i : Logs b k t u u') (hl : sig.length = 3309)
    (e : sigDecode ml65 sig = (ct, z, some hint)) : Both (fun r r' => (r.1 ↔ r'.1)) (ballRate b)
      (run (realLast strong G b k.pk m sig u.1) u.2) (run (idealLast strong (PK.of k.a (toVec k.t)) m (toSig ct z hint) u'.1) u'.2) := by
  obtain ⟨d, c⟩ := encode_decode hl e
  rw [realLast, idealLast, run, run, lawWith_seq, lawWith_seq, ← i.1, ← add_zero (ballRate b)]
  refine (verify_step k hb h i.2.1 m hl e).bind fun r r' v => Both.pure (and_congr v ?_)
  rw [i.2.2.2.1]
  cases strong
  · simp only [Bool.false_eq_true, if_false, List.map_map]; rfl
  · simp only [if_true]
    refine not_congr ⟨fun x => ?_, fun x => List.mem_map.2 ⟨_, x, by rw [Option.map_some, c]⟩⟩
    obtain ⟨⟨m', s⟩, a, x⟩ := List.mem_map.1 x
    obtain ⟨rfl, y⟩ : m' = m ∧ s.map encodeSig = some sig := Prod.mk.inj x
    obtain ⟨s', rfl, y'⟩ := Option.map_eq_some_iff.1 y
    rwa [← d, ← y', decode_encode (i.2.2.2.2 _ a s' rfl)]
include hb h i in
theorem last_forward (m : Bytes) (s : Sig) : Coupled (fun r r' => r.1 → r'.1) 1 (ballRate b)
    (run (idealLast strong (PK.of k.a (toVec k.t)) m s u'.1) u'.2) (run (realLast strong G b k.pk m (encodeSig s) u.1) u.2) := by
  by_cases v : Valid s
  · obtain ⟨l, e⟩ := decode_of_valid v
    have := (last_both (strong := strong) (m := m) hb h i l e).2
    rw [← (encode_decode l e).1, decode_encode v] at this
    exact this.mono (fun _ _ r => r.2) le_rfl le_rfl
  · refine never _ (fun a ha c w => absurd ?_ v) _
    simp only [idealLast, accepts_calls, bind_assoc, pure_bind, mem_lawWith_seq, mem_lawWith_pure] at ha
    obtain ⟨_, -, _, -, _, -, o, -, rfl⟩ := ha
    exact ⟨by rw [w.1.1.2]; exact length_take (by norm_num) _, w.1.1.1, w.1.2⟩
include hb h i in
theorem last_back (m s : Bytes) : Coupled (fun r r' => r.1 → r'.1) 1 (ballRate b)
    (run (realLast strong G b k.pk m s u.1) u.2) (run (idealLast strong (PK.of k.a (toVec k.t)) m (decodeSig s) u'.1) u'.2) := by
  rcases Classical.em (s.length = 3309 ∧ ∃ ct z hint, sigDecode ml65 s = (ct, z, some hint)) with v | v
  · obtain ⟨l, ct, z, hint, e⟩ := v
    rw [(encode_decode l e).1]
    exact (last_both hb h i l e).1.mono (fun _ _ r => r.1) le_rfl le_rfl
  · refine never _ (fun a ha c w => absurd ?_ v) _
    simp only [realLast, verifyP, bind_assoc, pure_bind, mem_lawWith_seq, mem_lawWith_pure] at ha
    obtain ⟨_, -, _, -, _, -, o, -, rfl⟩ := ha
    have w := w.1
    rw [verifyMu_eq] at w
    split_ifs at w with l
    · cases w
    · refine ⟨not_not.1 (not_or.1 l).2, ?_⟩
      rcases e : sigDecode ml65 s with ⟨ct, z, _ | hint⟩
      · rw [e] at w; cases w
      · exact ⟨_, _, _, rfl⟩

/-! ## The ideal game as one program -/
section
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type}
abbrev IdealForger (A : Q → Type) := (Rho × Mat) × Vec 6 Fq → Prog (Q ⊕ Bytes) (Two A fun _ => Option Sig) (Bytes × Sig)
def signer (hash : Bytes → Prog Q A Out) (L : ℕ) (a : Rho × Mat) (s : Common.Pair) :
    (x : Q ⊕ Bytes) → IdealLog → Prog Q A (Two A (fun _ => Option Sig) x × IdealLog)
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun σ => (σ, (m, σ) :: log)) <$> Stock.sign hash 55 L a s m
def idealProg (strong full : Bool) (hash : Bytes → Prog Q A Out) (μ : PMF (Rho × Mat)) (L : ℕ) (B : IdealForger A) : Prog Q A Prop :=
  sample μ >>= fun a => sample Stock.key >>= fun s => (B (a, shown full (image a.2 s))).serve (signer hash L a s) [] >>= fun r =>
    Common.accepts hash 55 (PK.of a (shown full (image a.2 s))) r.1.1 r.1.2 >>= fun v =>
      pure (v ∧ if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst)
theorem forge_ideal (E : Env Q A) (hash : Bytes → Prog Q A Out) (μ : PMF (Rho × Mat)) (L : ℕ) (B : IdealForger A) :
    (if strong then (⟨Q, A, E, hash, sample μ⟩ : World).suf65 full L B else (⟨Q, A, E, hash, sample μ⟩ : World).euf65 full L B) =
      E.Pr (idealProg strong full hash μ L B) := by
  have e (a s) : signer hash L a s = ((⟨Q, A, E, hash, sample μ⟩ : World).mldsa full Stock.key L 55).oracle (a, s) :=
    funext fun x => funext fun log => by cases x <;> rfl
  simp only [idealProg, e]
  cases strong <;> rfl
end
/-- The ideal game on one oracle with long answers, with a read of H at the public key after key generation. -/
theorem ideal_eq (L : ℕ) (B : IdealForger Parts) :
    (if strong then (world G b).suf65 full L B else (world G b).euf65 full L B) =
      (mean (run (idealKey G b >>= fun k => (B (k.1, shown full (image k.1.2 k.2))).serve
        (fun x log => (signer (fun y => call (R := Parts) (.inl y)) L k.1 k.2 x log).via split) [] >>= fun r =>
          idealLast strong (PK.of k.1 (shown full (image k.1.2 k.2))) r.1.1 r.1.2 r.2) fun _ => none) fun r => ind r.1).toReal := by
  refine (forge_ideal _ _ _ L B).trans ((pr_split (fun _ => rfl) (fun _ => rfl) _).trans (congrArg _ ?_))
  simp only [idealProg, idealKey, via_bind, via_sample, via_pure, via_serve, bind_assoc, pure_bind,
    mean_lawWith_sample_seq]
  exact mean_congr _ fun a _ => mean_congr _ fun s _ => (skip _ _ ind).symm
abbrev Replies : Bytes ⊕ Bytes → Type := Two (fun _ => Long) fun _ => Option Bytes
def realOracle (G : Bytes → ℕ → Fin 256) (b : Bound) (sk : Bytes) : (x : Bytes ⊕ Bytes) → RealLog → LongProg (Replies x × RealLog)
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun s => (s, (m, s) :: log)) <$> realSign G b sk m
def realKey (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) : LongProg ((Bytes × Vector R 6) × Bytes) := (scheme1 full G b).keygen
theorem real_eq (B : RealForger) : game1 strong full G b B = (mean (run (realKey full G b >>= fun k =>
    (B k.1).serve (realOracle G b k.2) [] >>= fun r => realLast strong G b k.1.1 r.1.1 r.1.2 r.2) fun _ => none)
      fun r => ind r.1).toReal := by
  have e (sk) : realOracle G b sk = (scheme1 full G b).oracle sk := funext fun x => funext fun log => by cases x <;> rfl
  have pr (p : LongProg Prop) : env0.Pr p = (mean (run p fun _ => none) fun r => ind r.1).toReal :=
    (Env.pr_eq_mean _ _).trans (congrArg _ (mean_pure _ _))
  refine (forge_eq strong (scheme1 full G b) env0 B).trans ((pr _).trans (congrArg ENNReal.toReal ?_))
  refine congrArg (fun p : LongProg Prop => mean (run p fun _ => none) fun r => ind r.1) ?_
  simp only [e]
  refine congrArg (realKey full G b >>= ·) (funext fun k => congrArg (_ >>= ·) (funext fun r => ?_))
  exact bind_map_left ..

/-- The loss of the step from Game 1 to the ideal game. -/
def idealLoss (G : Bytes → ℕ → Fin 256) (b : Bound) (qH qS : ℕ) : ℝ :=
  matrixFails G b + keyFails b + (qS * b.tries + qH + 1) * ballFails b
theorem sum_toReal {x y z : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) (m n L : ℕ) :
    x + y + (m * z + n * (L * z) + z) = .ofReal (x.toReal + y.toReal + (n * L + m + 1) * z.toReal) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy, ENNReal.ofReal_toReal hz,
    show ((n : ℝ) * L + m + 1) = ((n * L + m + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
  push_cast; ring
theorem of_coupled {p p' : PMF (Prop × Table)} {qH qS : ℕ} (c : Coupled (fun r r' => r.1 → r'.1) 1
    (matrixRate G b + keyRate b + (qH * ballRate b + qS * (b.tries * ballRate b) + ballRate b)) p p') :
    (mean p fun r => ind r.1).toReal ≤ (mean p' fun r => ind r.1).toReal + idealLoss G b qH qS := by
  have := c (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => ind_mono r
  rw [one_mul, sum_toReal (x := matrixRate G b) (y := keyRate b) (z := ballRate b) (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)
    (mean_ind_ne_top _ _)] at this
  have e : idealLoss G b qH qS = (matrixRate G b).toReal + (keyRate b).toReal + (qS * b.tries + qH + 1) * (ballRate b).toReal := by
    rw [idealLoss, ballFails_eq, keyFails_eq, matrixFails, ← mean_ind]; rfl
  rw [e]
  exact toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) this
theorem good_empty : Good b fun _ => none := fun _ _ _ h => nomatch h

abbrev Answers : (Bytes ⊕ Bytes) ⊕ Bytes → Type := Two Parts fun _ => Option Sig
def fromReal : (x : (Bytes ⊕ Bytes) ⊕ Bytes) → Prog (Bytes ⊕ Bytes) Replies (Answers x)
  | .inl (.inl y) => head <$> call (R := Replies) (.inl y)
  | .inl (.inr y) => tail <$> call (R := Replies) (.inl y)
  | .inr m => Option.map decodeSig <$> call (R := Replies) (.inr m)
theorem toReal_eq (L : ℕ) (B : IdealForger Parts) (pk) :
    toReal full L G b B pk = (fun r => (r.1, encodeSig r.2)) <$> (B (keyOf G b pk)).via fromReal :=
  congrArg (fun g => (fun r : Bytes × Sig => (r.1, encodeSig r.2)) <$> (B (keyOf G b pk)).via g) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)
def fromIdeal : (x : Bytes ⊕ Bytes) → Prog ((Bytes ⊕ Bytes) ⊕ Bytes) Answers (Replies x)
  | .inl y => call (R := Answers) (.inl (.inl y)) >>= fun o => call (R := Answers) (.inl (.inr y)) >>= fun t =>
      pure (Fin.append (m := 256) (n := 768) o t)
  | .inr m => Option.map encodeSig <$> call (R := Answers) (.inr m)
theorem toIdeal_eq (L : ℕ) (B : RealForger) : (toIdeal full L G b B : IdealForger Parts) = fun k =>
    (fun r => (r.1, decodeSig r.2)) <$> (B (pkOf full k)).via fromIdeal :=
  funext fun k => congrArg (fun g => (fun r : Bytes × Bytes => (r.1, decodeSig r.2)) <$> (B (pkOf full k)).via g) (funext fun x => by cases x <;> rfl)
theorem split_sign (L : ℕ) (a s m) : (Stock.sign (fun y => call (R := Parts) (.inl y)) 55 L a s m).via split =
    Stock.sign short 55 L a s m := (via_sign' ..).trans (congrArg (Stock.sign · 55 L a s m) (funext fun y => via_call split (.inl y)))

theorem decode_map (s : Option Sig) (v : ∀ x ∈ s, Valid x) : (s.map encodeSig).map decodeSig = id s := by
  cases s with
  | none => rfl
  | some s => exact congrArg some (decode_encode (v s rfl))

/-- **Forward.** The ideal game is at most Game 1 of the forger toReal, plus the loss. -/
theorem ideal_le_game1 (qH qS : ℕ) (B : ((world G b).mldsa full Stock.key b.tries 55).Forger (Bytes × Sig))
    (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024) (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) :
    (if strong then (world G b).suf65 full b.tries B else (world G b).euf65 full b.tries B) ≤
      game1 strong full G b (toReal full b.tries G b B) + idealLoss G b qH qS := by
  revert hB
  change IdealForger Parts at B
  intro hB
  refine (ideal_eq b.tries B).trans_le ?_
  rw [real_eq]
  refine of_coupled ?_
  rw [run, run, lawWith_seq, lawWith_seq, ← one_mul 1]
  refine (key_step hs good_empty).2.bind ?_
  rintro _ ⟨_, T⟩ ⟨k, K, t, h, hK, g, v, e, rfl⟩
  cases e
  dsimp only
  rw [toReal_eq, k.keyOf_eq h, k.image_eq, k.of_shown, serve_map, bind_map_left, serve_via, ← run, ← run, run_serve, run_serve,
    ← one_mul 1]
  refine (Both.run (Inv := fun _ => Logs b k t) (o := (·.isLeft)) (o' := (·.isRight)) (fun x u u' _ _ i => ?_) (hB _).1 (hB _).2
    ⟨rfl, g, v, rfl, fun _ h => absurd h List.not_mem_nil⟩).2.bind fun r' r ⟨e, _, i⟩ => e ▸ last_forward hb h i _ _
  unfold under
  rcases x with (y | y) | m <;> simp only [signer, fromReal, realOracle, serve_map, serve_call, via_map, via_call, split, split_sign,
    Functor.map_map]
  · exact (hash_call i y head).mono (fun _ _ r => r) (by simp)
  · exact (hash_call i y tail).mono (fun _ _ r => r) (by simp)
  · exact (sign_call hb h hK i m (Option.map decodeSig) id decode_map).mono (fun _ _ r => r) (by simp)
theorem twice (y : Bytes) (f : Long → Long → α) :
    run (call y >>= fun o => call y >>= fun o' => pure (f o o')) T = run ((fun o => f o o) <$> call y) T := by
  rw [run, run, lawWith_call_seq, lawWith_map, lawWith_call, PMF.map]
  refine bind_congr_support _ fun r hr => ?_
  rw [lawWith_call_seq, ro_some _ (show r.2 y = some r.1 by rw [(mem_ro _ hr).1]; exact upd_self ..), PMF.pure_bind]; rfl
/-- **Back.** Game 1 is at most the ideal game of the forger toIdeal, plus the loss. -/
theorem game1_le_ideal (qH qS : ℕ) (B : RealForger) (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024)
    (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) :
    game1 strong full G b B ≤ (if strong then (world G b).suf65 full b.tries (toIdeal full b.tries G b B)
      else (world G b).euf65 full b.tries (toIdeal full b.tries G b B)) + idealLoss G b qH qS := by
  refine le_of_le_of_eq ?_ (congrArg (· + _) (ideal_eq b.tries (toIdeal full b.tries G b B)).symm)
  rw [real_eq, toIdeal_eq]
  refine of_coupled ?_
  rw [run, run, lawWith_seq, lawWith_seq, ← one_mul 1]
  refine (key_step hs good_empty).1.bind ?_
  rintro ⟨_, T⟩ _ ⟨k, K, t, h, hK, g, v, e, rfl⟩
  cases e
  dsimp only
  rw [k.image_eq, k.pkOf_eq, k.of_shown, serve_map, bind_map_left, serve_via, ← run, ← run, run_serve, run_serve,
    ← one_mul 1]
  refine (Both.run (Inv := fun _ => Logs b k t) (o := (·.isLeft)) (o' := (·.isRight)) (fun x u u' _ _ i => ?_) (hB _).1 (hB _).2
    ⟨rfl, g, v, rfl, fun _ h => absurd h List.not_mem_nil⟩).1.bind fun r r' ⟨e, _, i⟩ => e ▸ last_back hb h i _ _
  unfold under
  rcases x with y | m <;> simp only [signer, fromIdeal, realOracle, serve_map, serve_seq, serve_pure, serve_call, via_map, via_call, split,
    split_sign, Functor.map_map, bind_map_left]
  · have := twice (T := u'.2) y fun o o' => ((Fin.append (head o) (tail o') : Long), u'.1)
    simp only [append_head_tail, run] at this
    rw [this]
    exact (hash_call i y id).mono (fun _ _ r => r) (by simp)
  · exact (sign_call hb h hK i m id (Option.map encodeSig) fun s _ => rfl).mono (fun _ _ r => r) (by simp)
/-- The forger toReal makes the calls and the requests of the forger that it runs. -/
theorem toReal_calls {L qH qS : ℕ} {B : ((world G b).mldsa full Stock.key L 55).Forger (Bytes × Sig)}
    (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) (pk) :
    (toReal full L G b B pk).Calls (·.isLeft) qH ∧ (toReal full L G b B pk).Calls (·.isRight) qS := by
  revert hB
  change IdealForger Parts at B
  intro hB
  rw [toReal_eq, ← one_mul qH, ← one_mul qS]
  exact ⟨(Prog.Calls.via (fun x => by rcases x with (_ | _) | _ <;> exact (Prog.Calls.call _).map) (hB _).1).map,
    (Prog.Calls.via (fun x => by rcases x with (_ | _) | _ <;> exact (Prog.Calls.call _).map) (hB _).2).map⟩
end Fips204.Derived
