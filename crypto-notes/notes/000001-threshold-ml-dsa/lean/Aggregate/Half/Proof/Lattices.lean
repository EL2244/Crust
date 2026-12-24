import Aggregate.Half.Proof.LatticesNear
import Fips204.Proof.Sizes

/-! # Relaxed unforgeability from the lattice problems

The forger tests its own forgery and tells the result. So the step from derived to fresh secrets applies to it. -/

noncomputable section
namespace Aggregate.Half
open Classical Common Fips204 Fips204.Derived Common.Threshold.Witness MeasureTheory
open scoped ENNReal
set_option maxRecDepth 10000
variable {α β σ τ : Type} {G : Bytes → ℕ → Fin 256} {b : Bound} {B : Caller} {qH qS : ℕ}

abbrev Told : Bytes ⊕ Bytes → Type := Two (fun _ => Long) fun _ => Option Loose
def wrap : (x : Bytes ⊕ Bytes) → Prog (Bytes ⊕ Bytes) Replies (Told x)
  | .inl y => call (R := Replies) (.inl y)
  | .inr m => Option.map (·, 0) <$> call (R := Replies) (.inr m)
/-- The relaxed verifier as four reads. -/
def check (G : Bytes → ℕ → Fin 256) (pk : Bytes) (f : Bytes × Loose) : LongProg Prop :=
  call pk >>= fun tr => call (first tr 64 ++ f.1) >>= fun om => call (first om 64 ++ f.2.1) >>= fun o =>
    call (first o 48) >>= fun oc => pure (Near G pk f.2 (ballOf ⟨1032, 0, 0, 0⟩ oc))
def teller (G : Bytes → ℕ → Fin 256) (B : Caller) : RealForger := fun k => (B k.1).via wrap >>= fun f =>
  (check G k.1 f).via (fun y => call (R := Replies) (.inl y)) >>= fun v => pure (f.1, if v then [1] else [])
def judged (G : Bytes → ℕ → Fin 256) (b : Bound) (pk : Bytes) (r : (Bytes × Bytes) × RealLog) : LongProg Prop :=
  if pk = [] then pure False else Hops.verdict none r.1 r.2 <$> verifyP G b call pk r.1.1 r.1.2
def keys (G : Bytes → ℕ → Fin 256) (b : Bound) (priv : Bytes → LongProg Long) : LongProg ((Bytes × Vector R 6) × Bytes) :=
  (schemeWith true G b call priv).keygen
def host (G : Bytes → ℕ → Fin 256) (b : Bound) (priv : Bytes → LongProg Long) (sk : Bytes) :
    (x : Bytes ⊕ Bytes) → RealLog → LongProg (Replies x × RealLog) := (schemeWith true G b call priv).oracle sk
def told (G : Bytes → ℕ → Fin 256) (b : Bound) (B : Caller) (priv : Bytes → LongProg Long) : LongProg Prop :=
  keys G b priv >>= fun k => (teller G B k.1).serve (host G b priv k.2) [] >>= judged G b k.1.1
theorem told_eq (priv) : told G b B priv = keys G b priv >>= fun k =>
    ((B k.1.1).via wrap).serve (host G b priv k.2) [] >>= fun r => check G k.1.1 r.1 >>= fun v =>
      judged G b k.1.1 ((r.1.1, if v then [1] else []), r.2) := by
  refine congrArg (_ >>= ·) (funext fun k => (congrArg (· >>= _) (serve_seq ..)).trans ((Hops.seq_assoc ..).trans
    (congrArg _ (funext fun r => ?_))))
  refine (congrArg (· >>= _) (serve_seq ..)).trans ((Hops.seq_assoc ..).trans ?_)
  rw [serve_via, Hops.serve_const (g := call) (fun y => serve_call ..), via_self]
  exact Hops.seq_map ..
theorem calls_wrap (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) (k) :
    ((B k).via wrap).Calls (·.isLeft) qH ∧ ((B k).via wrap).Calls (·.isRight) qS := by
  rw [← one_mul qH, ← one_mul qS]
  exact ⟨Prog.Calls.via (fun x => by rcases x with _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (hB _).1,
    Prog.Calls.via (fun x => by rcases x with _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (hB _).2⟩
theorem told_win (hS : Sends Sum.isLeft (teller G B) qS) (priv) :
    env0.Pr (told G b B priv) = Hops.win (Hops.plainGame qS none true G b priv (teller G B)) :=
  (Hops.even_last true priv none hS (fun r => by rw [judged, if_pos rfl]; exact not_false)
    fun k r => if_neg fun e => by have := k.pk_length; rw [e] at this; cases this).win
theorem told_gap (ht : b.tries ≤ 13107) (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) :
    env0.Pr (told G b B call) ≤ env0.Pr (told G b B fresh) + hideLoss (qH + 4) qS := by
  have c (k) : (teller G B k).Calls (·.isLeft) (qH + 4) ∧ (teller G B k).Calls (·.isRight) qS :=
    ⟨(calls_wrap hB _).1.bind fun _ => ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ =>
      ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
      (calls_wrap hB _).2.bind (b := 0) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
  have := (abs_le.1 (Hops.plain_gap none true G ht c)).2
  rw [told_win (Hops.sends_of fun k => (c k).2), told_win (Hops.sends_of fun k => (c k).2)]; linarith

/-! ## The game on a table drawn whole -/
theorem serve_alike {Q Q₁ Q₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {g : (x : Q₁) → R₁ x} {g' : (x : Q₂) → R₂ x}
    {h : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {h' : (x : Q) → τ → Prog Q₂ R₂ (R x × τ)} (Rel : σ → τ → Prop)
    (step : ∀ x s t, Rel s t → ∀ (F : R x × σ → PMF β) (F' : R x × τ → PMF β), (∀ a s t, Rel s t → F (a, s) = F' (a, t)) →
      (fixed g (h x s)).bind F = (fixed g' (h' x t)).bind F') {F : α × σ → PMF β} {F' : α × τ → PMF β}
    (e : ∀ a s t, Rel s t → F (a, s) = F' (a, t)) (p : Prog Q R α) {s t} (r : Rel s t) :
    (fixed g (p.serve h s)).bind F = (fixed g' (p.serve h' t)).bind F' := by
  induction p generalizing s t with
  | ret a => exact (PMF.pure_bind ..).trans ((e a s t r).trans (PMF.pure_bind ..).symm)
  | draw d k ih => simp only [Prog.serve, fixed_draw, PMF.bind_bind, ih _ r]
  | ask x k ih =>
    simp only [Prog.serve, Common.fixed_bind', PMF.bind_bind]
    exact step x s t r (fun y => (fixed g ((k y.1).serve h y.2)).bind F) (fun y => (fixed g' ((k y.1).serve h' y.2)).bind F')
      fun a s t r => ih a r
theorem fixed_told (T : Bytes → Long) : (relaxedAt (xofOf T G) b).euf .closed (fun pk => (B pk).via fun
    | .inl y => pure (T y) | .inr m => call (Sum.inr m)) = (fixed T (told G b B call) True).toReal := by
  have c (y : Bytes) : fixed (V := fun _ => Long) T (call y) = .pure (T y) := rfl
  refine (Env.Pr_fixed ..).trans (congrArg (fun p : PMF Prop => (p True).toReal) ?_)
  rw [told_eq]
  refine (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm)
  refine ((congrArg (PMF.bind · _) (fixed_map ..)).trans (PMF.bind_map ..)).trans (Eq.trans ?_
    ((congrArg (PMF.bind · _) (fixed_bind ..)).trans (PMF.bind_bind ..)).symm)
  refine congrArg₂ PMF.bind rfl (funext fun xi => ?_)
  refine Eq.trans ?_ (congrArg (PMF.bind · _) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (keyGenP_val c c _)).trans
    (PMF.pure_bind ..)))).symm
  refine Eq.trans ?_ (PMF.pure_bind ..).symm
  refine (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm)
  dsimp only [Function.comp]
  generalize (keyGenInternal ml65 (xofOf T G) b (List.ofFn xi)).getD ([], []) = k
  refine (congrArg (fun p => (fixed _ p).bind _) (serve_via ..)).trans (Eq.trans ?_
    (congrArg (fun p => (fixed _ p).bind _) (serve_via ..)).symm)
  refine serve_alike (fun l l' => l.map Prod.fst = l'.map Prod.fst) (fun x l l' r F F' e => ?_) (fun a l l' r => ?_) _ rfl
  · cases x with
    | inl y => exact (PMF.pure_bind ..).trans ((e _ _ _ r).trans (PMF.pure_bind ..).symm)
    | inr m =>
      have s (rnd) := signP_val (G := G) (b := b) c c k.2 m rnd
      refine (congrArg (fun p => (fixed (fun _ => ()) p).bind F)
        (serve_call ((relaxedAt (xofOf T G) b).oracle k.2) (.inr m) l)).trans ?_
      simp only [wrap, host, serve_call, serve_map, SigScheme.oracle, relaxedAt, mldsa65, schemeWith, fixed_map, fixed_bind, s,
        PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans ?_))
      exact congrArg₂ PMF.bind rfl (funext fun rnd => e _ ((m, _) :: l) ((m, _) :: l') (congrArg (m :: ·) r))
  · have v := verifyP_val (G := G) (b := b) c k.1 a.1
    simp only [check, judged, fixed_bind, c, PMF.pure_bind]
    have ball : ballOf ⟨1032, 0, 0, 0⟩ (T (first (T (first (T (first (T k.1) 64 ++ a.1)) 64 ++ a.2.1)) 48)) = _ :=
      (ball_read (X := xofOf T G) rfl).symm
    rw [show ∀ p : Prop, fixed T (pure p : LongProg Prop) = .pure p from fun _ => rfl, PMF.pure_bind, ball]
    show (PMF.pure (RelaxedAt _ k.1 a.1 a.2.1 a.2.2)).bind (fun w => PMF.pure (w ∧ a.1 ∉ l.map Prod.fst)) = _
    rw [PMF.pure_bind, r]
    refine (congrArg (fun p => PMF.pure (p ∧ _)) (propext (relaxedAt_iff (xofOf T G) k.1 a.1 a.2))).trans ?_
    change PMF.pure (Near G k.1 a.2 (Fips204.sampleInBall ml65 (xofOf T G) ⟨1032, 0, 0, 0⟩
      (first (T (first (T (first (T k.1) 64 ++ a.1)) 64 ++ a.2.1)) 48)) ∧ _) = _
    split_ifs with e n
    · exact congrArg PMF.pure (eq_false fun w => absurd w.1.1 (by rw [e]; decide))
    · rw [fixed_map, v, PMF.pure_map]
      exact congrArg _ (propext (and_congr_left' (iff_of_true n rfl)))
    · rw [fixed_map, v, PMF.pure_map]
      exact congrArg _ (propext (and_congr_left' (iff_of_false n nofun)))
theorem oracle_eq : oracleChance G b B = env0.Pr (told G b B call) := by
  refine congrArg ENNReal.toReal (Eq.trans (lintegral_congr fun T => ?_) (lintegral_fixed _))
  exact (congrArg _ (fixed_told (G := G) (b := b) (B := B) T)).trans (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))

/-! ## Fresh secrets beside ideal draws -/
theorem last_told {k : Key} {m : Bytes} {v : Prop} {log T} :
    ∀ a ∈ (Derived.run (judged G b k.pk ((m, if v then [1] else []), log)) T).support, a.1 → v ∧ m ∉ log.map Prod.fst := fun a ha w => by
  rw [judged, if_neg fun e => absurd (e ▸ k.pk_trip.1) (by decide), Derived.run, lawWith_map] at ha
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  exact ⟨by_contra fun n => absurd ((if_neg n).symm.trans w.1) (by decide), w.2⟩
theorem short_of (hb : b.ball ≤ 256) {k : Key} (h : k.Fits G b) {s oc} (g : ballOf b oc ≠ none)
    (n : Near G k.pk s (ballOf ⟨1032, 0, 0, 0⟩ oc)) : Relaxed.Short (PK.of k.a (toVec k.t)) (algebraic s) (head oc) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 g
  have big : ballOf ⟨1032, 0, 0, 0⟩ oc = some c := sampleInBall_keeps _ ⟨b.ball, 0, 0, 0⟩ ⟨1032, 0, 0, 0⟩
    ⟨by show b.ball ≤ 1032; omega, le_rfl, le_rfl, le_rfl⟩ c (by simpa only [ballOf, sampleInBall_fold] using hc)
  rw [← k.toPK_eq]
  refine (big ▸ n).short (b := b) ?_ (ball_head hb hc)
  rw [k.pk_trip.2]; exact h.1
theorem last_step (hb : b.ball ≤ 256) {k : Key} (h : k.Fits G b) {t u u'} (i : Logs b k t u u') (f : Bytes × Loose) :
    Coupled (fun r r' => r.1 → r'.1) 1 (ballRate b)
      (Derived.run (check G k.pk f >>= fun v => judged G b k.pk ((f.1, if v then [1] else []), u.1)) u.2)
      (Derived.run (Relaxed.accepts Derived.short (PK.of k.a (toVec k.t)) f.1 (algebraic f.2) >>= fun v =>
        pure (v ∧ f.1 ∉ u'.1.map Prod.fst)) u'.2) := by
  have lp := k.pk_trip
  have logs : u.1.map Prod.fst = u'.1.map Prod.fst := by rw [i.2.2.2.1, List.map_map]; rfl
  by_cases l : f.2.1.length = 768
  swap
  · refine never _ (fun a ha c w => absurd ?_ l) _
    simp only [check, LawfulMonad.bind_assoc, pure_bind, mem_lawWith_seq] at ha
    obtain ⟨_, -, _, -, _, -, o, -, ha⟩ := ha
    exact (last_told _ ha w).1.2.1
  have enc := encode_algebraic l
  simp only [check, Relaxed.accepts_eq, Ladder.digest_eq, LawfulMonad.bind_assoc, pure_bind, k.encode_eq, enc, ← i.1]
  have glue {γ δ : Type} {T} (g : Good b T) (y : Bytes) {p : Long → LongProg γ} {p' : Out → LongProg δ} {Rel ε}
      (h : ∀ o T', Good b T' → T' y = some o → Coupled Rel 1 ε (Derived.run (p o) T') (Derived.run (p' (head o)) T')) :
      Coupled Rel 1 ((if y.length = 48 then ballRate b else 0) + ε) (Derived.run (call y >>= p) T) (Derived.run (Derived.short y >>= p') T) := by
    rw [Derived.short, bind_map_left, Derived.run, Derived.run, lawWith_seq, lawWith_seq, lawWith_call]
    simpa only [one_mul] using (read_step g y).1.bind fun r r' ⟨e, g, _, v⟩ => e ▸ h r.1 r.2 g v
  refine (glue i.2.1 _ (ε := ballRate b) fun tr _ g _ => ?_).mono (fun _ _ r => r) le_rfl (by rw [if_neg (by omega), zero_add])
  rw [take_head _ (by norm_num)]
  refine (glue g _ (ε := ballRate b) fun om _ g _ => ?_).mono (fun _ _ r => r) le_rfl
    (by rw [if_neg (by rw [List.length_append, first_length]; omega), zero_add])
  rw [take_head _ (by norm_num)]
  refine (glue g _ (ε := ballRate b) fun o _ g _ => ?_).mono (fun _ _ r => r) le_rfl
    (by rw [if_neg (by rw [List.length_append, first_length]; omega), zero_add])
  rw [take_head _ (by norm_num)]
  refine (glue g _ (ε := 0) fun oc _ g v => ?_).mono (fun _ _ r => r) le_rfl (by rw [if_pos (first_length _ _), add_zero])
  intro F F' _ hF
  rw [one_mul, add_zero, Derived.run, Derived.run, lawWith_pure, mean_pure]
  exact mean_le _ fun a ha => hF _ _ fun w => ⟨short_of hb h (g _ _ (first_length _ _) v) (last_told a ha w).1,
    logs ▸ (last_told a ha w).2⟩

theorem chance_eq {Q : Type} {A : Q → Type} (E : Env Q A) (hash : Bytes → Prog Q A Out) (μ : PMF (Rho × Mat)) (L : ℕ)
    (B : (Rho × Mat) × Vec 6 Fq → Prog (Q ⊕ Bytes) (Two A fun _ => Option Sig) (Bytes × Relaxed.Forgery)) :
    Relaxed.chance ⟨Q, A, E, hash, sample μ⟩ L B = E.Pr (sample μ >>= fun a => sample Stock.key >>= fun s =>
      (B (a, shown true (image a.2 s))).serve (signer hash L a s) [] >>= fun r =>
        Relaxed.accepts hash (PK.of a (shown true (image a.2 s))) r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)) := by
  have e (a s) : signer hash L a s = ((⟨Q, A, E, hash, sample μ⟩ : World).mldsa true Stock.key L 55).oracle (a, s) :=
    funext fun x => funext fun log => by cases x <;> rfl
  simp only [e]
  rfl
theorem onIdeal_eq (k) : onIdeal B k = (fun r => (r.1, algebraic r.2)) <$> ((B (pkOf true k).1).via wrap).via fromIdeal := by
  rw [via_via]
  exact congrArg (fun g => _ <$> (B _).via g) (funext fun x => by
    cases x
    · exact (via_call fromIdeal (.inl _)).symm
    · refine Eq.trans ?_ (via_map ..).symm
      rw [via_call]
      exact (congrArg (· <$> _) (funext fun s => by cases s <;> rfl)).trans (Hops.map_twice ..).symm)
theorem ideal_run : Relaxed.chance (world G b) b.tries (onIdeal B) = (mean (Derived.run (idealKey G b >>= fun k =>
    (onIdeal B (k.1, shown true (image k.1.2 k.2))).serve
      (fun x log => (signer (fun y => call (R := Parts) (.inl y)) b.tries k.1 k.2 x log).via split) [] >>= fun r =>
        Relaxed.accepts Derived.short (PK.of k.1 (shown true (image k.1.2 k.2))) r.1.1 r.1.2 >>= fun v =>
          pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)) fun _ => none) fun r => ind r.1).toReal := by
  refine (chance_eq _ _ _ b.tries (onIdeal B)).trans
    ((pr_split (fun _ => rfl) (fun _ => rfl) _).trans (congrArg _ ?_))
  simp only [idealKey, via_bind, via_sample, via_pure, via_serve, LawfulMonad.bind_assoc, pure_bind, mean_lawWith_sample_seq]
  exact mean_congr _ fun a _ => mean_congr _ fun s _ => (skip _ _ ind).symm
theorem host_fresh (sk) : host G b fresh sk = realOracle G b sk := funext fun x => funext fun log => by cases x <;> rfl
theorem pr_run (p : LongProg Prop) : env0.Pr p = (mean (Derived.run p fun _ => none) fun r => ind r.1).toReal :=
  (Env.pr_eq_mean _ _).trans (congrArg _ (mean_pure _ _))
theorem fresh_le (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024)
    (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) :
    env0.Pr (told G b B fresh) ≤ Relaxed.chance (world G b) b.tries (onIdeal B) + idealLoss G b qH qS := by
  rw [ideal_run, told_eq, pr_run]
  simp only [host_fresh, onIdeal_eq]
  refine of_coupled ?_
  rw [Derived.run, Derived.run, lawWith_seq, lawWith_seq, ← one_mul 1]
  refine (key_step hs good_empty).1.bind ?_
  rintro ⟨_, T⟩ _ ⟨k, K, t, h, hK, g, v, e, rfl⟩
  cases e
  dsimp only
  rw [k.image_eq, k.pkOf_eq, k.of_shown, serve_map, bind_map_left, serve_via fromIdeal, ← Derived.run, ← Derived.run, run_serve, run_serve,
    ← one_mul 1]
  refine (Both.run (Inv := fun _ => Logs b k t) (o := (·.isLeft)) (o' := (·.isRight)) (fun x u u' _ _ i => ?_)
    (calls_wrap hB _).1 (calls_wrap hB _).2 ⟨rfl, g, v, rfl, fun _ h => absurd h List.not_mem_nil⟩).1.bind
      fun r r' ⟨e, _, i⟩ => e ▸ last_step hb h i _
  unfold under
  rcases x with y | m <;> simp only [signer, fromIdeal, realOracle, serve_map, serve_seq, serve_pure, serve_call, via_map, via_call,
    split, split_sign, Functor.map_map, bind_map_left]
  · have := twice (T := u'.2) y fun o o' => ((Fin.append (head o) (tail o') : Long), u'.1)
    simp only [append_head_tail, Derived.run] at this
    rw [this]
    exact (hash_call i y id).mono (fun _ _ r => r) (by simp)
  · exact (sign_call hb h hK i m id (Option.map encodeSig) fun s _ => rfl).mono (fun _ _ r => r) (by simp)

theorem ideal_le (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) :
    Relaxed.chance (world G b) b.tries (onIdeal B) ≤ (world G b).mlwe65 (Relaxed.toMlwe _ (simulated G b B)) +
      (world G b).stmsis65 (Relaxed.toStmsis _ (simulated G b B)) +
        (Ladder.stockLoss b.tries qH qS - 1 / 2 ^ 395 + irregular G b) :=
  Relaxed.onIdealDraws Bytes (fun _ => Tail) tails (matrixLaw G b) b.tries qH qS (onIdeal B) fun k => by
    refine ⟨Prog.Calls.map (one_mul qH ▸ Prog.Calls.via (k := 1) ?_ (hB _).1),
      Prog.Calls.map (one_mul qS ▸ Prog.Calls.via (k := 1) ?_ (hB _).2)⟩
    · rintro (y | m)
      · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
    · rintro (y | m)
      · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · exact ⟨le_rfl, fun _ => trivial⟩

theorem calls_simulated (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) (k) :
    (simulated G b B k).Calls Sum.isLeft (qH + (b.tries + 2) * qS) := by
  refine Prog.Calls.map (Ladder.Sim.calls_sim (Prog.Calls.map (one_mul qH ▸ Prog.Calls.via (k := 1) ?_ (hB _).1))
      (Prog.Calls.map (one_mul qS ▸ Prog.Calls.via (k := 1) ?_ (hB _).2)) [])
  · rintro (y | m)
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rintro (y | m)
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ => trivial⟩

theorem Proof.fromLattices (G) (b : Bound) (B : Caller) : FromLattices G b B := fun qH qS hb hs ht hB => by
  have h1 := told_gap (G := G) ht hB
  have h2 := fresh_le (G := G) hb hs hB
  have h3 := ideal_le (G := G) (b := b) hB
  have h4 : idealLoss G b qH qS ≤ idealLoss G b (qH + 4) qS := by
    have : 0 ≤ ballFails b := ENNReal.toReal_nonneg
    simp only [idealLoss]; push_cast; nlinarith
  refine ⟨?_, fun a t => ⟨(calls_simulated hB (a, t)).bind fun _ => ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide,
    fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    (calls_simulated hB (a, t)).bind fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  rw [oracle_eq, loss_eq]
  linarith

theorem Proof.lossSize (G) (b : Bound) : LossSize G b := fun qH qS hb h1 h2 => by
  refine le_trans (add_le_add ?_ le_rfl) (Fips204.Sizes.lossSizeAbove G b (qH + 4) qS hb h1 h2).2.1
  simp only [Ladder.stockLoss]
  push_cast
  gcongr <;> linarith

end Aggregate.Half
