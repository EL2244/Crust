import Common.Hops.Statement.Boxes
import Common.OracleGames.Proof.RelayTop
/-! # The relay that a layer with no input makes on a framed adversary -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {I Q G Z α β γ σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- s₀ is the state before the first step, which no run reads. -/
def relayOf (L : Layer I R α Unit RG Bool) (s₀ : L.σ) : Relay (Frame.Reply (α := α) R I) RG where
  σ := L.σ
  Z := L.Z
  V := L.V
  ν := L.ν
  start := s₀
  answer
    | .start, _ => L.first ()
    | .call x, s => L.host x s
    | .finish a, s => (·, s) <$> L.last a s
/-- The part of framed after the input. -/
def rest (p : Prog Q R α) : Prog (Frame Q α) (Frame.Reply R I) Bool :=
  (p.serve (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (.finish a.1) .ret
theorem framed_eq (A : I → Prog Q R α) : framed A = .ask .start fun i => rest (A i) := rfl
variable (L : Layer I R α Unit RG Bool) (s₀ : L.σ)
theorem serve_rest (p : Prog Q R α) (s : L.σ) : Prod.fst <$> (rest (I := I) p).serve (relayOf L s₀).answer s =
    (p.serve L.host s).bind fun r => L.last r.1 r.2 := by
  induction p generalizing s with
  | ret a =>
    show Prod.fst <$> (((·, s) <$> L.last a s).bind fun r => .ret (r.1, r.2)) = L.last a s
    rw [Law.map_bind, Law.map_eq, Law.bind_assoc]
    exact bind_ret _
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show Prod.fst <$> ((L.host x s).bind fun r => (rest (I := I) (k r.1)).serve (relayOf L s₀).answer r.2) =
      ((L.host x s).bind fun r => (k r.1).serve L.host r.2).bind _
    rw [Law.map_eq, Law.bind_assoc, Law.bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem run_relayOf (A : I → Prog Q R α) : (relayOf L s₀).run (framed A) = L.run A () := by
  unfold Relay.run Layer.run
  congr 1
  show Prod.fst <$> ((L.first ()).bind fun r => (rest (I := I) (A r.1)).serve (relayOf L s₀).answer r.2) = _
  rw [Law.map_eq, Law.bind_assoc]
  exact congrArg _ (funext fun r => serve_rest L s₀ (A r.1) r.2)
theorem own_rest {o : Q → Bool} {c : G ⊕ L.Z → Bool} (p : Prog Q R α) (s : L.σ) (n : ℕ) (h : L.Mine o c p s n) :
    Law.Own (Frame.mark o) c (relayOf L s₀).answer (rest (I := I) p) s n := by
  induction p generalizing s n with
  | ret a =>
    show Law.Spends c ((·, s) <$> L.last a s) n _
    exact Law.spends_map.2 ((Law.calls_iff.1 h).imp fun _ _ _ => trivial)
  | draw q k ih => exact fun b hb => ih b s n (h b hb)
  | ask x k ih =>
    unfold Layer.Mine at h
    show if o x then ∀ r, Law.Own (Frame.mark o) c (relayOf L s₀).answer (rest (I := I) (k r)) s n
      else Law.Spends c (L.host x s) n fun r m => Law.Own (Frame.mark o) c (relayOf L s₀).answer (rest (I := I) (k r.1)) r.2 m
    split_ifs at h ⊢
    · exact fun r => ih r s n (h r)
    · exact h.imp fun r m e => ih _ _ _ e
theorem fits_relayOf {o : Q → Bool} {a c : G → Bool} {A : I → Prog Q R α} {k n : ℕ}
    (h : Law.Pointwise o (Sum.elim a fun _ => true) k L.host) (own : L.Own o (onBelow c) A n) :
    (relayOf L s₀).Fits (Frame.mark o) a c (framed A) k n := by
  refine fits_of_own _ ?_ ?_
  · rintro (_ | x | _) s hx
    · cases hx
    · exact h x s hx
    · cases hx
  · exact (own ()).imp fun y m e => own_rest L s₀ _ _ _ e

/-! ## Programs through a route -/
theorem via_bind (h : (x : Q) → Prog G RG (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p.bind f).via h = (p.via h).bind fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => show (h x).bind _ = ((h x).bind _).bind _; rw [Law.bind_assoc]; exact congrArg _ (funext ih)
theorem serve_via (h : (x : Q) → Prog G RG (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> h x) s = (·, s) <$> p.via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show ((·, s) <$> h x).bind _ = (·, s) <$> (h x).bind _
    rw [Law.map_bind, Law.map_eq, Law.bind_assoc]; exact congrArg _ (funext ih)
theorem lazy_true (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : lazy ν (p.bind fun _ => .ret true) T = .pure true := by
  have := lazy_map (ν := ν) (fun _ => true) p T
  rw [Law.map_eq] at this; rw [this]; exact PMF.map_const _ _
theorem nonempty_of_run (ν : (z : Z) → PMF (V z)) (p : Prog (Empty ⊕ Z) (Two Nothing V) β) : Nonempty β :=
  ⟨(lazy ν (raise p) fun _ => none).support_nonempty.some⟩
end Common.Hop.Rule
