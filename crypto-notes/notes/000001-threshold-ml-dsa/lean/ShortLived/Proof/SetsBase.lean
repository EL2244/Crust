import Common.OracleGames.Proof.RuleTop
import Common.OracleGames.Proof.Overlay
import Common.OracleGames.Proof.Move
import Common.MLDSA
/-! # Code on the hash, read as a player of the game on set points

General facts for the step `Sets`: programs through a stateless host, a relay with no side oracles, and a simulation of one
host by another under a random oracle. -/
noncomputable section
namespace ShortLived.Sets
open Common Classical Function
open scoped ENNReal
variable {Q Q' Q'' G α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {RG : G → Type}

/-! ## Programs through a stateless host -/
theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  show (p.bind f).via h = (p.via h).bind _
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg _ (funext ih)).trans (Law.bind_assoc ..).symm
theorem via_pure (h : (x : Q) → Prog Q' R' (R x)) (a : α) : (pure a : Prog Q R α).via h = pure a := rfl
theorem via_map (h : (x : Q) → Prog Q' R' (R x)) (f : α → β) (p : Prog Q R α) : (f <$> p).via h = f <$> p.via h :=
  via_bind h p _
theorem via_call (h : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x : Prog Q R (R x)).via h = h x := bind_ret _
theorem via_mapM (h : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R β) (l : List α) :
    (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
section Verifier
variable (h : Bytes → Prog Q' R' Out)
theorem via_digest (k : PK) (m : Bytes) : (digest (M := P) call k m).via (R := fun _ => Out) h = digest h k m := by
  simp only [digest, via_bind, via_call, via_pure]
theorem via_recompute (k : PK) (m : Bytes) (s : Sig) :
    (recompute (M := P) call k m s).via (R := fun _ => Out) h = recompute h k m s := by
  simp only [recompute, via_bind, via_call, via_pure, via_digest]
theorem via_accepts (ω : ℕ) (k : PK) (m : Bytes) (s : Sig) :
    (accepts (M := P) call ω k m s).via (R := fun _ => Out) h = accepts h ω k m s := by
  simp only [accepts, verify, via_bind, via_call, via_pure, via_recompute]
end Verifier

/-! ## Counts -/
theorem calls_law {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_bind_le {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (h : Law.Calls o p m)
    (h' : ∀ a, Law.Calls o (f a) n) : Law.Calls o (p >>= f) (m + n) :=
  Law.calls_bind.2 (Law.spends_of_calls h (Nat.le_add_right _ _) fun a _ l => Law.calls_mono (h' a) (by omega))
theorem calls_mapM {o : Q → Bool} {f : α → Prog Q R β} {n : ℕ} (h : ∀ a, Law.Calls o (f a) n) (l : List α) :
    Law.Calls o (l.mapM f) (n * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Law.calls_mono (calls_bind_le (h a) fun _ => calls_bind_le (n := 0) ih fun _ => trivial)
      (by simp [Nat.mul_succ, Nat.add_comm])
theorem calls_call (x : Bytes) : Law.Calls (fun _ => true) (call x : P Out) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem calls_digest (k : PK) (m : Bytes) : Law.Calls (fun _ => true) (digest (M := P) call k m) 2 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
theorem calls_recompute (k : PK) (m : Bytes) (s : Sig) : Law.Calls (fun _ => true) (recompute (M := P) call k m s) 3 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
theorem calls_accepts (ω : ℕ) (k : PK) (m : Bytes) (s : Sig) :
    Law.Calls (fun _ => true) (accepts (M := P) call ω k m s) 4 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩

/-! ## A relay with no side oracles -/
/-- A program on the game's calls, as the code of a relay. -/
def lift (p : Prog G RG α) : Prog (G ⊕ Empty) (Two RG fun _ => Unit) α := p.via fun g => call (R := Two RG fun _ => Unit) (.inl g)
theorem down_lift (ν : (z : Empty) → PMF Unit) (p : Prog G RG α) (T : Side fun _ : Empty => Unit) :
    down ν (lift p) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem down_lift_bind (ν : (z : Empty) → PMF Unit) (p : Prog G RG α) (T : Side fun _ : Empty => Unit)
    (f : α × Side (fun _ : Empty => Unit) → Prog G RG β) : (down ν (lift p) T).bind f = p.bind fun a => f (a, T) := by
  rw [down_lift, Law.map_bind]
theorem spends_lift {c : G → Bool} {p : Prog G RG α} {n : ℕ} {E : α → ℕ → Prop} (h : Law.Spends c p n E) :
    Law.Spends (Sum.elim c fun _ => false) (lift p) n E := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-! ## One host follows another -/
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem follows (h : (x : Q) → σ → Prog Z V (R x × σ)) (h' : (x : Q) → τ → Prog Z V (R x × τ)) (φ : τ → σ)
    (e : ∀ x t T, lazyT ν (h x (φ t)) T = lazyT ν ((fun r => (r.1, φ r.2)) <$> h' x t) T) (p : Prog Q R α) (t : τ) (T) :
    lazyT ν (p.serve h (φ t)) T = lazyT ν ((fun r => (r.1, φ r.2)) <$> p.serve h' t) T := by
  induction p generalizing t T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b t T)
  | ask x k ih =>
    show lazyT ν (h x (φ t) >>= fun r => (k r.1).serve h r.2) T =
      lazyT ν (_ <$> (h' x t >>= fun r => (k r.1).serve h' r.2)) T
    rw [_root_.map_bind, lazyT_bind, lazyT_bind, e, lazyT_map, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
/-- A draw may wait until after calls that do not read it. -/
theorem draw_later {γ : Type} (q : PMF γ) (t : Prog Z V α) (f : γ → α → Prog Z V β) (T) :
    lazyT ν (sample q >>= fun y => t >>= f y) T = lazyT ν (t >>= fun a => sample q >>= fun y => f y a) T := by
  show (q.bind fun y => lazyT ν (t >>= f y) T) = _
  simp only [lazyT_bind]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun r => (lazyT_bind (sample q) (fun y => f y r.1) r.2))
theorem map_decide (p : PMF Prop) : p.map (fun b => decide b) true = p True := by
  rw [PMF.map_apply, tsum_eq_single True]
  · simp
  · exact fun b hb => if_neg fun h => hb (eq_true (of_decide_eq_true h.symm))

/-! ## Code on the hash as a player -/
abbrev Pl (S α : Type) := Reprogram.Player Bytes S Out α
variable {S : Type}
def askH (x : Bytes) : Pl S Out := .ask (.ask x) .ret
/-- A program on the hash, as a player that sets nothing. -/
def up (p : P α) : Pl S α := p.via (R := fun _ => Out) askH
/-- The calls of the oracle, and the sets. -/
def isAsk : Reprogram.Call Bytes S → Bool | .ask _ => true | .set _ => false
def isSet : Reprogram.Call Bytes S → Bool | .ask _ => false | .set _ => true
theorem spends_up {p : P α} {n : ℕ} {E : α → ℕ → Prop} (h : Law.Spends (fun _ => true) p n E) :
    Law.Spends isAsk (up (S := S) p) n E := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- On each path, whatever the answers, the player sets at most `m` points, each from a distribution with no mass above `ε`. -/
def Few (ε : ℝ≥0∞) : Pl S α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, m => ∀ b ∈ p.support, Few ε (k b) m
  | .ask (.ask _) k, m => ∀ y, Few ε (k y) m
  | .ask (.set p) k, m => 0 < m ∧ (∀ x, p.map Prod.fst x ≤ ε) ∧ ∀ z, Few ε (k z) (m - 1)
theorem Few.sets {ε : ℝ≥0∞} {D : Pl S α} {m : ℕ} (h : Few ε D m) : Reprogram.Sets ε D m := by
  induction D generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | ask x => exact fun y => ih y (h y)
    | set p => exact ⟨h.1, h.2.1, fun z _ => ih z (h.2.2 z)⟩
theorem Few.calls {ε : ℝ≥0∞} {D : Pl S α} {m : ℕ} (h : Few ε D m) : Law.Calls isSet D m := by
  induction D generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | ask x => exact ⟨Nat.zero_le _, fun y => ih y (h y)⟩
    | set p => exact ⟨h.1, fun z => ih z (h.2.2 z)⟩
theorem few_up {ε : ℝ≥0∞} {m : ℕ} {E : α → Prop} {p : P α} (h : Leaves E p) {f : α → Pl S β}
    (h' : ∀ a, E a → Few ε (f a) m) : Few ε ((up p).bind f) m := by
  induction p with
  | ret a => exact h' a h
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
/-- The host of set points writes with a classical test of equality; any test gives the same function. -/
theorem upd {α : Type} {β : α → Type} [DecidableEq α] (F : (a : α) → β a) (x : α) (v : β x) :
    @update α β (fun a b => Classical.propDecidable (a = b)) F x v = update F x v := by
  congr
  exact Subsingleton.elim _ _
theorem serve_ret {σ' : Type} (h : (x : Reprogram.Call Bytes S) → σ' → P (x.Reply Out × σ')) (a : α) (s : σ') :
    (Prog.ret a : Pl S α).serve h s = .ret (a, s) := rfl
theorem serve_set (new : Bool) (L : PMF (Bytes × S)) (k : Bytes × S → Pl S α) (F : Bytes → Option Out) :
    (Prog.ask (Reprogram.Call.set L) k).serve (overlay new) F =
      .draw L fun z => .draw (unif Out) fun v => (k z).serve (overlay new) (if new then update F z.1 (some v) else F) := by
  simp only [Prog.serve, overlay, upd]
  rfl
theorem serve_ask (new : Bool) (x : Bytes) (k : Out → Pl S α) (F : Bytes → Option Out) :
    (Prog.ask (Reprogram.Call.ask x) k).serve (overlay new) F =
      ((F x).elim (call x) pure : P Out).bind fun out => (k out).serve (overlay new) F := by
  simp only [Prog.serve, overlay]
  rw [Law.map_bind]
/-- The player's code, served by the host that holds the set points, reads the hash through them. -/
theorem serve_up (new : Bool) (p : P α) (F : Bytes → Option Out) :
    (up (S := S) p).serve (overlay new) F = (·, F) <$> p.via (R := fun _ => Out) fun x => (F x).elim (call x) pure := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show (((·, F) <$> (F x).elim (call x) pure : P (Out × _)).bind fun r => (up (k r.1)).serve (overlay new) r.2) =
      _ <$> (((F x).elim (call x) pure : P Out) >>= fun r => (k r).via _)
    rw [Law.map_bind, _root_.map_bind]
    exact congrArg _ (funext ih)
end ShortLived.Sets
