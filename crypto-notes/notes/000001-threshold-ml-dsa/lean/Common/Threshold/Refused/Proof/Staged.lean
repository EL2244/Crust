import Common.Threshold.Refused.Statement.Staged
import Common.Threshold.Refused.Main
/-! # The swap under hosts that are built on the game's answers -/
noncomputable section
namespace Common.Threshold.Refused
open Classical Function
variable {τ : Types} {O Q D I α σ : Type} {RO : O → Type} {R : Q → Type} {R' : D → Type} {S : Scheme τ O RO}
  {pass : (x : Q) → Prog Q R (R x)}

/-- Behind pass, the host answers from the state φ s as it answers the call itself from s. -/
def Follows (pass : (x : Q) → Prog Q R (R x)) (h : (x : Q) → σ → Prog O RO (R x × σ)) (φ : σ → σ) : Prop :=
  ∀ x s, (pass x).serve h (φ s) = (fun r => (r.1, φ r.2)) <$> h x s
theorem swapBy_run (A : I → Prog Q R α) (y) :
    (swapBy pass).run A y = Prod.fst <$> (A y).serve (fun x (_ : Unit) => (·, ()) <$> pass x) () := rfl
theorem swapBy_via (A : I → Prog Q R α) (y) : (swapBy pass).run A y = (A y).via pass := by
  rw [swapBy_run]
  generalize A y = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show Prod.fst <$> (((·, ()) <$> pass x) >>= fun r => (k r.1).serve _ r.2) = pass x >>= fun r => (k r).via pass
    rw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext ih)
theorem Follows.run {h : (x : Q) → σ → Prog O RO (R x × σ)} {φ} (f : Follows pass h φ) (A : I → Prog Q R α) (y s) :
    ((swapBy pass).run A y).serve h (φ s) = (fun r => (r.1, φ r.2)) <$> (A y).serve h s := by
  rw [swapBy_via]
  generalize A y = p
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show (pass x >>= fun r => (k r).via pass).serve h (φ s) = _ <$> (h x s >>= fun r => (k r.1).serve h r.2)
    rw [serve_seq, f x s, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The chance of a win that reads the state through φ. -/
theorem Follows.same {h : (x : Q) → σ → Prog O RO (R x × σ)} {φ} (f : Follows pass h φ) (A : I → Prog Q R α) (y) {s}
    (e : φ s = s) {β : Type} (k : α × σ → Prog O RO β) :
    ((A y).serve h s >>= fun r => k (r.1, φ r.2)) = ((swapBy pass).run A y).serve h s >>= k := by
  conv_rhs => rw [← e, f.run, bind_map_left]
theorem calls_swapBy {c : Q → Bool} (k : ∀ x, Law.Calls c (pass x) (c x).toNat) {A : I → Prog Q R α} {y n}
    (u : Law.Calls c (A y) n) : Law.Calls c ((swapBy pass).run A y) n := by
  rw [swapBy_run]
  exact Law.calls_map.2 (one_mul n ▸ Proof.calls_serve (k := 1) (fun x s => by simpa using Law.calls_map.2 (k x)) u _)
theorem lifts_swapBy {o : Q → Bool} (k : ∀ x, Law.Calls o (pass x) (o x).toNat) (p : ∀ x, o x → pass x = call x)
    {B : Quantum.Attacker I Q R α} {j q d n} (u : B.Caps o j q d n) :
    (B.inside (swapBy pass)).Caps o j q d n ∧ ∀ y, Alike ((swapBy pass).run B.shadow y) ((B.inside (swapBy pass)).shadow y) := by
  have pw : Law.Pointwise o o 1 fun x (_ : Unit) => (·, ()) <$> pass x := fun x s hx =>
    ⟨call x, ⟨hx, one_pos, fun _ => trivial⟩, congrArg ((·, ()) <$> ·) (p x hx)⟩
  refine ⟨⟨u.1, fun y => ?_⟩, fun y => ?_⟩
  · exact Proof.caps_serve (h := fun x (_ : Unit) => (·, ()) <$> pass x) (fun x s => Law.calls_map.2 (k x))
      (fun f s v => mul_one j ▸ Quantum.plain_served pw v s) (u.2 _) _
  · generalize e : swapBy (I := I) (α := α) pass = c
    have pw : Law.Pointwise o o 1 c.host := e ▸ pw
    refine (congrArg (Alike _) (Quantum.shadow_after (c.first y) _ B.start)).mpr ?_
    exact Alike.bind_right _ fun v => Quantum.shadow_serve c.last (u.2 v.1) (fun f w => Quantum.stays_plain pw w) _ _

/-- The state with its log voided. -/
abbrev void (g : Config S) : Config S := { g with log := g.log.voided }
theorem void_start (pub : τ.Pub) (l : List τ.Id) (s : τ.Id → S.State) (z : S.Shared) :
    void ⟨⟨pub, l.map .corrupt⟩, s, z⟩ = ⟨⟨pub, l.map .corrupt⟩, s, z⟩ :=
  congrArg (fun w => (⟨w, s, z⟩ : Config S)) (Proof.voided_start pub l)
variable {M : Model S}
theorem follows_model (ok : M.Deaf) : Follows voidMove M.answer void := fun x g => by
  have e : voidMove x = Prod.fst <$> Proof.swapHost x () := by cases x <;> rfl
  rw [e, serve_map, Proof.swap_answer ok, ← comp_map]; rfl
theorem step_void (ok : M.Deaf) (i run x g) : M.answer (.step i run (voided x)) (void g) =
    (fun r => (r.1, void r.2)) <$> M.answer (.step i run x) g := (serve_call ..).symm.trans (follows_model ok (.step i run x) g)
theorem oracle_void (ok : M.Deaf) (z g) : M.answer (.oracle z) (void g) =
    (fun r => (r.1, void r.2)) <$> M.answer (.oracle z) g := (serve_call ..).symm.trans (follows_model ok (.oracle z) g)
theorem corrupt_void (ok : M.Deaf) (z g) : M.answer (.corrupt z) (void g) =
    (fun r => (r.1, void r.2)) <$> M.answer (.corrupt z) g := (serve_call ..).symm.trans (follows_model ok (.corrupt z) g)
theorem ideal_void (ok : M.Deaf) (c z g) : M.answer (.ideal c z) (void g) =
    (fun r => (r.1, void r.2)) <$> M.answer (.ideal c z) g := (serve_call ..).symm.trans (follows_model ok (.ideal c z) g)
theorem sum_voided (w : Log S) (f : Event S → ℕ) (h : ∀ i r x o n, f (.step i r (voided x) o n) = f (.step i r x o n)) :
    (w.voided.events.map f).sum = (w.events.map f).sum := by
  rw [Log.voided, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ => by cases e; exacts [h .., rfl])
/-- A goal that asks for a valid signature and a fact on the log that the voided log keeps. -/
theorem valid_le (level) {P : Forgery τ → Config S → Prop} (h : ∀ f g, P f g → P f (void g)) (E C A) :
    M.adv E C (fun f g => do pure ((← M.valid g.log level f) ∧ P f g)) A ≤
      M.adv E C (Goal.voided fun f g => do pure ((← M.valid g.log level f) ∧ P f g)) A := by
  refine Proof.adv_le (fun f g => ?_) E C A
  simp only [Goal.voided, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, Proof.protects_voided b⟩, h _ _ c⟩
theorem inr_voided {w : Log S} {i r x o n} : .step i r (.inr x) o n ∈ w.voided.events ↔ .step i r (.inr x) o n ∈ w.events :=
  ⟨fun m => by
    obtain ⟨y, e, m⟩ := Proof.mem_voided.1 m
    rcases y with (_ | _ | _ | _ | _) | _ <;> cases e
    exact m, fun m => Proof.mem_voided.2 ⟨_, rfl, m⟩⟩
theorem sign_mem {w : Log S} {i r t o n} :
    .step i r (.inl (.sign t)) o n ∈ w.voided.events ↔ .step i r (.inl (.sign t)) o n ∈ w.events :=
  ⟨fun m => by
    obtain ⟨y, e, m⟩ := Proof.mem_voided.1 m
    rcases y with (_ | _ | _ | _ | _) | _ <;> cases e
    exact m, fun m => Proof.mem_voided.2 ⟨_, rfl, m⟩⟩
theorem swap_calls {A : Adversary S α} {q m}
    (h : ∀ x, Law.Calls Move.isOracle (A x) q ∧ Law.Calls (!Move.isOracle ·) (A x) m) (x) :
    Law.Calls Move.isOracle (S.swap.run A x) q ∧ Law.Calls (!Move.isOracle ·) (S.swap.run A x) m :=
  ⟨(((swap_counts τ O α RO S).1 A x).1 _ q fun _ _ _ => rfl).1 (h x).1,
    (((swap_counts τ O α RO S).1 A x).1 _ m fun _ _ _ => rfl).1 (h x).2⟩
theorem swap_eq (A : Adversary S α) : S.swap.run A = (swapBy voidMove).run A := by
  have : (S.swap (α := α)).host = fun x _ => (·, ()) <$> voidMove x := by funext x _; cases x <;> rfl
  funext y
  exact congrArg (fun h => Prod.fst <$> (A y).serve h ()) this
end Common.Threshold.Refused
