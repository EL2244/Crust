import Fips204.Proof.Derived.Play
import Fips204.Proof.Derived.Lazy
/-! # Games 0 and 1 as the one program -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function
open scoped ENNReal
variable {Q α : Type} {A : Q → Type} {N : ℕ}

/-- Two programs whose verdicts hold with one chance under each host. -/
def Even (p q : Prog Q A Prop) : Prop := p.Below q ∧ q.Below p
theorem Even.of_same {p q : Prog Q A Prop} (e : p.Same q) : Even p q := ⟨.of_same e, .of_same e.symm⟩
theorem Even.trans {p q r : Prog Q A Prop} (e : Even p q) (e' : Even q r) : Even p r := ⟨e.1.trans e'.1, e'.2.trans e.2⟩
theorem Even.right (p : Prog Q A α) {f f' : α → Prog Q A Prop} (e : ∀ a, Even (f a) (f' a)) : Even (p >>= f) (p >>= f') :=
  ⟨.right p fun a => (e a).1, .right p fun a => (e a).2⟩
theorem below_of_never {p : Prog Q A Prop} (h : Leaves Not p) (q : Prog Q A Prop) : p.Below q := fun _ _ s =>
  (mean_le _ fun r hr => (ind_neg (lawWith_leaves h s r hr)).le).trans zero_le
theorem Even.of_never {p q : Prog Q A Prop} (h : Leaves Not p) (h' : Leaves Not q) : Even p q :=
  ⟨below_of_never h q, below_of_never h' p⟩

abbrev Seed32 := Fin 32 → Fin 256
/-- The point at which Sign derives rho''. -/
def keyPoint (K rnd : Seed32) (mu : Name) : Bytes := List.ofFn K ++ List.ofFn rnd ++ List.ofFn mu
/-- The point of cell i under a name. -/
def cellPoint (n : Name) (i : ℕ) : Bytes := List.ofFn n ++ integerToBytes i 2
variable (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (priv : Bytes → Prog Bytes (fun _ => Long) Long)
variable (N) in
/-- The routines of the standard, once the seed's expansion o is read. -/
def opsOf (o : Long) : Ops Bytes (fun _ => Long) N Name where
  ask := call
  look := call
  start := pure (bytesAt 0 32 o, bytesAt 32 64 o)
  opn _ mu := sample (unif Seed32) >>= fun rnd => bytesAt 0 64 <$> priv (keyPoint (bytesAt 96 32 o) rnd mu)
  cell n i := priv (cellPoint n i)
variable (N) in
def plainGame (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound)
    (priv : Bytes → Prog Bytes (fun _ => Long) Long) (B : RealForger) : Prog Bytes (fun _ => Long) Bool :=
  sample (unif Seed32) >>= fun xi => priv (seedPoint (List.ofFn xi)) >>= fun o => playN strong full G b (opsOf N priv o) B

variable {G b}
theorem sign_plain {o t : Long} {es : Fin 11 → Long} {c : Core} (hc : coreOf G b (bytesAt 0 32 o) es = some c) (j : Fin N)
    (M : Bytes) : ((schemeWith full G b call priv).sign
      (skEncode ml65 (c.secret (List.ofFn (bytesAt 96 32 o)) (first t 64))) M).Same (signN b (opsOf N priv o) c t j M) := by
  have e (rnd : Seed32) : signP G b call priv (skEncode ml65 (c.secret (List.ofFn (bytesAt 96 32 o)) (first t 64))) M
      (List.ofFn rnd) = call (first t 64 ++ M) >>= fun om =>
        priv (keyPoint (bytesAt 96 32 o) rnd (bytesAt 0 64 om)) >>= fun or =>
          attemptsN b call (fun i => priv (cellPoint (bytesAt 0 64 or) i)) c.A ((modq c.s1).map ntt) ((modq c.s2).map ntt)
            ((modq c.t0).map ntt) (first om 64) b.tries 0 >>= fun r =>
              pure (r.map fun v => sigEncode ml65 v.1 (centre v.2.1) v.2.2) := by
    unfold signP
    rw [secret_trip hc List.length_ofFn (length_first _ _)]
    simp only [Core.secret, (coreOf_spec hc).1, attemptsP_plain call priv _ _ _ (length_first _ _) (length_first _ _), keyPoint,
      cellPoint, ← first_bytes]
  refine (Prog.Same.right _ fun rnd => .of_eq (e rnd)).trans ((Prog.Same.sample_comm _ _ _).trans (.of_eq ?_))
  simp only [signN, opsOf, Prog.bind_eq, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]

theorem verifyP_empty {pub : Bytes → Prog Q A Long} (M s : Bytes) : Leaves (· ≠ some true) (verifyP G b pub [] M s) := by
  refine leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
  show _ ≠ _
  rw [verifyMu_eq, if_pos (.inl (by decide))]
  simp
theorem hostN_key {Tok : Type} (o : Ops Q A N Tok) (p : Prog (Bytes ⊕ Bytes) Reply α) (s : St) :
    Leaves (fun r => r.2.1 = s.1) (p.serve (hostN b o) s) := by
  induction p generalizing s with
  | ret a => exact rfl
  | draw l k ih => exact fun x => ih x s
  | ask x k ih =>
    have : Leaves (fun r => r.2.1 = s.1) (hostN b o x s) := by cases x <;> exact leaves_map _ fun _ => rfl
    exact this.bind' fun r hr => hr ▸ ih r.1 r.2

theorem keygen_plain {β : Type} (k : Key × Bytes → Prog Bytes (fun _ => Long) β) :
    (schemeWith full G b call priv).keygen >>= k = sample (unif Seed32) >>= fun xi =>
      priv (seedPoint (List.ofFn xi)) >>= fun o => each 11 (fun r => priv (cellPoint (bytesAt 32 64 o) r)) >>= fun es =>
        (coreOf G b (bytesAt 0 32 o) es).elim
          (k (([], if full then (skDecode ml65 []).t0 else Vector.replicate 6 (Vector.replicate 256 0)), [])) fun c =>
          call c.pk >>= fun t => k (shownKey full c, skEncode ml65 (c.secret (List.ofFn (bytesAt 96 32 o)) (first t 64))) := by
  refine (seq_assoc ..).trans (congrArg _ (funext fun xi => (seq_assoc ..).trans ?_))
  rw [keyGenP_plain]
  refine (seq_assoc ..).trans (congrArg _ (funext fun o => (seq_assoc ..).trans (congrArg _ (funext fun es => ?_))))
  cases hc : coreOf G b (bytesAt 0 32 o) es with
  | none => rfl
  | some c =>
    refine congrArg (Prog.ask c.pk) (funext fun t => ?_)
    show k ((c.pk, if full then (skDecode ml65 (skEncode ml65 _)).t0 else _), _) = _
    rw [secret_trip hc List.length_ofFn (length_first _ _)]
    rfl
theorem plainGame_eq (strong : Option Bool) (B : RealForger) : (· = true) <$> plainGame N strong full G b priv B = sample (unif Seed32) >>= fun xi =>
      priv (seedPoint (List.ofFn xi)) >>= fun o => each 11 (fun r => priv (cellPoint (bytesAt 32 64 o) r)) >>= fun es =>
        ((coreOf G b (bytesAt 0 32 o) es).elim (pure (([], Vector.replicate 6 (Vector.replicate 256 0)), none, [])) fun c =>
          call c.pk >>= fun t => pure (shownKey full c, some (c, t), [])) >>= fun y : Key × St =>
            (B y.1).serve (hostN b (opsOf N priv o)) y.2 >>= fun r =>
              (· = true) <$> lastN strong G b (opsOf N priv o) r.1 r.2 := by
  refine (map_seq ..).trans (congrArg _ (funext fun xi => (map_seq ..).trans (congrArg _ (funext fun o => ?_))))
  refine (map_seq ..).trans ((seq_assoc ..).trans ((seq_assoc ..).trans ?_))
  exact congrArg _ (funext fun es => congrArg _ (funext fun y => map_seq ..))

theorem even_last (strong : Option Bool) {B : RealForger} (hB : Sends Sum.isLeft B N)
    {last : Bytes → (Bytes × Bytes) × List (Bytes × Option Bytes) → Prog Bytes (fun _ => Long) Prop}
    (h0 : ∀ r, Leaves Not (last [] r)) (h1 : ∀ (c : Core) r, last c.pk r = verdict strong r.1 r.2 <$> verifyP G b call c.pk r.1.1 r.1.2) :
    Even ((schemeWith full G b call priv).keygen >>= fun k => (B k.1).serve ((schemeWith full G b call priv).oracle k.2) [] >>=
      last k.1.1) ((· = true) <$> plainGame N strong full G b priv B) := by
  rw [plainGame_eq]
  refine (Even.of_same (.of_eq (keygen_plain full priv _))).trans
    (Even.right _ fun xi => Even.right _ fun o => Even.right _ fun es => ?_)
  cases hc : coreOf G b (bytesAt 0 32 o) es with
  | none =>
    refine Even.of_never (leaves_bind _ h0) ?_
    · show Leaves Not ((B _).serve (hostN b (opsOf N priv o)) (none, []) >>= _)
      refine Leaves.bind' (hostN_key (opsOf N priv o) (B _) (none, [])) fun r hr => ?_
      obtain ⟨a, k, log⟩ := r
      obtain rfl : k = none := hr
      exact Bool.false_ne_true
  | some c =>
    refine Even.right (call c.pk) fun t => Even.of_same ?_
    let h : (x : Bytes ⊕ Bytes) → List (Bytes × Option Bytes) → Prog Bytes (fun _ => Long) (Reply x × List (Bytes × Option Bytes)) :=
      fun x log => (fun r => (r.1, r.2.2)) <$> hostN b (opsOf N priv o) x (some (c, t), log)
    have e1 := serve_abs (h := h) (h' := hostN b (opsOf N priv o)) (fun log => (some (c, t), log))
      (fun x log => by cases x <;> exact (map_twice ..).trans (map_twice ..)) (B (shownKey full c)) []
    have e2 : ((B (shownKey full c)).serve ((schemeWith full G b call priv).oracle
        (skEncode ml65 (c.secret (List.ofFn (bytesAt 96 32 o)) (first t 64)))) []).Same ((B (shownKey full c)).serve h []) := by
      refine serve_cap (o := Sum.isLeft) List.length (N := N) (fun x log hx => ?_) (fun x log => ?_) (hB _) (by simp)
      · cases x with
        | inl y => exact .of_eq rfl
        | inr M =>
          have hx : log.length < N := by simpa using hx
          refine .trans (Prog.Same.map (sign_plain full priv hc ⟨_, hx⟩ M) _) (.of_eq (Eq.trans ?_ (map_twice ..).symm))
          exact congrArg _ (by simp only [answerN, Option.elim_some]; split; exacts [rfl, absurd hx ‹_›])
      · cases x with
        | inl y => exact fun _ => Nat.le_add_right _ _
        | inr M => exact Leaves.bind' (P := fun r => r.2.2.length = log.length + 1) (leaves_map _ fun _ => rfl) fun r hr => hr.le
    refine (e2.left _).trans (.of_eq ?_)
    refine Eq.trans ?_ (congrArg (· >>= _) e1)
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (seq_map ..).symm
    refine (h1 c r).trans (Eq.trans (congrArg (· <$> _) (funext fun v => ?_)) (map_twice ..).symm)
    exact propext (@decide_eq_true_iff _ (_)).symm
theorem even_plain {B : RealForger} (hB : Sends Sum.isLeft B N) :
    Even (forgeProg strong (schemeWith full G b call priv) B) ((· = true) <$> plainGame N strong full G b priv B) :=
  even_last full priv strong hB (last := fun pk r => ((· = some true) <$> verifyP G b call pk r.1.1 r.1.2) >>= fun v =>
      pure (v ∧ if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst))
    (fun _ => Leaves.bind' (P := Not) (Leaves.bind' (verifyP_empty _ _) fun _ hv => hv) fun _ hv h => hv h.1) fun _ _ => seq_map ..

/-- The chance that a program on H returns true. -/
def win (p : Prog Bytes (fun _ => Long) Bool) : ℝ := (lazy (fun _ => unif Long) p (fun _ => none) true).toReal
theorem Even.win {p : Prog Bytes (fun _ => Long) Prop} {q} (e : Even p ((· = true) <$> q)) : env0.Pr p = win q := by
  refine (le_antisymm (e.1.pr env0) (e.2.pr env0)).trans ?_
  rw [Env.Pr, Env.law_map, env0, Env.law_random, Hops.win,
    ← mean_ind_true, mean_map, mean_ind_eq]
theorem forge_plain {B : RealForger} (hB : Sends Sum.isLeft B N) :
    forge strong (schemeWith full G b call priv) env0 B = win (plainGame N strong full G b priv B) :=
  (forge_eq ..).trans (even_plain strong full priv hB).win

end Fips204.Derived.Hops
