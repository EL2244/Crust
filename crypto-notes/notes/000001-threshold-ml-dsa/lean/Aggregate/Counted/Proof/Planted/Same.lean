import Aggregate.Counted.Proof.Planted.SameRun
/-! # The layer gives the reductions of the game -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Aggregate.Planted
open Classical Common Cost Form Function
open Cost.Data (code)
open Forgers (via_bind inside_each of_eq unif_unique elim_map)

/-! ## Private oracles -/
section
variable {Q Q' Z α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem alike_via {p p' : Prog Q R α} (h : Alike p p') (g : (x : Q) → Prog Q' R' (R x)) : Alike (p.via g) (p'.via g) := by
  induction h with
  | ret a => exact .ret a
  | ask x _ ih => exact Alike.bind_right _ ih
  | map q f _ ih => exact .map q f ih
  | sure b k => exact .sure b fun b => (k b).via g
  | split q f k => exact .split q f fun b => (k b).via g
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem aside_map (f : α → β) (p : Prog (Q ⊕ Z) (Two R V) α) : aside ν (f <$> p) = f <$> aside ν p := by
  unfold aside
  rw [Law.map_eq f p, Law.serve_bind]
  refine (Law.bind_assoc _ _ _).trans (.trans ?_ (Law.bind_assoc _ _ _).symm)
  rfl
theorem alike_leaves {P : α → Prop} {f f' : α → Prog Q R β} (h : ∀ a, P a → Alike (f a) (f' a)) :
    ∀ {p : Prog Q R α}, Leaves P p → Alike (p.bind f) (p.bind f')
  | .ret a, u => h a u
  | .draw l _, u => Alike.draw l fun b _ => alike_leaves h (u b)
  | .ask x _, u => .ask x fun r => alike_leaves h (u r)
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {f : α → Prog Q R β} (h : ∀ a, P a → Leaves P' (f a)) :
    ∀ {p : Prog Q R α}, Leaves P p → Leaves P' (p.bind f)
  | .ret a, u => h a u | .draw _ _, u => fun b => leaves_bind h (u b) | .ask _ _, u => fun r => leaves_bind h (u r)
theorem leaves_each {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : ∀ n, Leaves (fun v => ∀ i, P (v i)) (each n fun _ => p)
  | 0 => fun i => i.elim0
  | n + 1 => leaves_bind (fun a ha => leaves_bind (P := fun v : Fin n → α => ∀ i, P (v i)) (P' := fun v : Fin (n + 1) → α => ∀ i, P (v i))
      (f := fun v => .ret (Fin.cons a v)) (fun _ hv => Fin.forall_fin_succ.2 ⟨ha, hv⟩) (leaves_each h n)) h
theorem chance_alike {p p' : Closed Prop} (h : Alike p p') : chance p = chance p' := by
  unfold chance Env.Pr Env.law
  exact congrArg (fun l : PMF Prop => (l True).toReal) (congrArg _ (funext fun s => congrArg _ (h.lawWith_eq _ s)))
/-- Calls below pass a private oracle. -/
theorem each_passed {n : ℕ} (x : Fin n → Q) {G : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (T)
    (k : (Fin n → G) → Prog (Q ⊕ Z) (Two (fun _ => G) V) α) :
    ((each n fun c => call (R := Two (fun _ => G) V) (.inl (x c))).bind k).serve (keeps ν) T =
      (each n fun c => call (R := fun _ => G) (x c)).bind fun z => (k z).serve (keeps ν) T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine congrArg (Prog.ask (x 0)) (funext fun a => ?_)
    change Prog.serve _ (Prog.bind (Prog.bind (each n _) _) k) T = Prog.bind (Prog.bind (each n _) _) _
    rw [Law.bind_assoc, Law.bind_assoc]
    exact ih (fun c => x c.succ) _
theorem unif_pair (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype (A × B)] [Nonempty (A × B)] :
    unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  obtain rfl : ‹Fintype (A × B)› = instFintypeProd A B := Subsingleton.elim _ _
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a fun a' e => by rw [PMF.map_apply]; simp [Ne.symm e], PMF.map_apply,
    tsum_eq_single b fun b' e => by simp [Ne.symm e]]
  simp only [PMF.uniformOfFintype_apply, if_true, Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))
/-- Two private oracles that are read together are one oracle on pairs. -/
theorem paired {P G M E A B : Type} {n : ℕ} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype (A × B)] [Nonempty (A × B)]
    (f : (Fin n → G) → A → M) (w : B → M → E) (p : Prog P (fun _ => E) α) : ∀ T : P → Option (A × B),
    Alike (Prod.fst <$> (p.via fun b => (each n fun c => call (R := Two (fun _ : P × Fin n => G) fun _ : P => A × B) (.inl (b, c))) >>=
        fun z => (fun c : A × B => w c.2 (f z c.1)) <$> call (R := Two (fun _ : P × Fin n => G) fun _ : P => A × B) (.inr b)).serve
        (keeps fun _ => unif (A × B)) T)
      (Prod.fst <$> ((Prod.fst <$> (p.via fun b => call (R := Two (fun _ : P => M) fun _ : P => B) (.inl b) >>= fun m =>
          call (R := Two (fun _ : P => M) fun _ : P => B) (.inr b) >>= fun x => pure (w x m)).serve (keeps fun _ => unif B)
          fun b => (T b).map Prod.snd).via fun b => (each n fun c => call (R := Two (fun _ : P × Fin n => G) fun _ : P => A) (.inl (b, c))) >>=
          fun z => call (R := Two (fun _ : P × Fin n => G) fun _ : P => A) (.inr b) >>= fun y => pure (f z y)).serve
        (keeps fun _ => unif A) fun b => (T b).map Prod.fst) := by
  induction p with
  | ret a => exact fun _ => .ret a
  | draw l k ih => exact fun T => Alike.draw l fun b _ => ih b T
  | ask b k ih =>
    intro T
    change Alike (Prog.bind (Prog.serve _ (Prog.bind (Prog.bind (each n _) _) _) _) _)
      (Prog.bind (Prog.serve _ (Prog.bind (Prog.bind (each n _) _) _) _) _)
    rw [Law.bind_assoc, Law.bind_assoc, each_passed (fun c => (b, c)), each_passed (fun c => (b, c)), Law.bind_assoc, Law.bind_assoc]
    refine Alike.bind_right _ fun z => ?_
    change Alike (Prog.bind (Prog.bind (keeps (fun _ => unif (A × B)) (.inr b) T) _) _)
      (Prog.bind (Prog.bind (keeps (fun _ => unif A) (.inr b) fun b => (T b).map Prod.fst) fun r => Prog.serve _ (Prog.via _
        (Prog.bind (Prog.bind (keeps (fun _ => unif B) (.inr b) fun b => (T b).map Prod.snd) _) _)) r.2) _)
    unfold keeps
    dsimp only
    cases e : T b with
    | some c => exact ih (w c.2 (f z c.1)) T
    | none =>
      change Alike (.draw (unif (A × B)) _) (.draw (unif A) fun a => .draw (unif B) _)
      refine .trans (of_eq (congrArg (Prog.draw · _) (unif_pair A B))) ?_
      refine .trans (.split _ _ _) (Alike.draw _ fun a _ => .symm (.map _ _ fun x _ => .symm ?_))
      have h := ih (w x (f z a)) (update T b (some (a, x)))
      rw [show (fun b' => (update T b (some (a, x)) b').map Prod.snd) = update (fun b => (T b).map Prod.snd) b (some x) from
          comp_update (Option.map Prod.snd) T b _, show (fun b' => (update T b (some (a, x)) b').map Prod.fst) =
          update (fun b => (T b).map Prod.fst) b (some a) from comp_update (Option.map Prod.fst) T b _] at h
      exact h
/-- The calls of the player, with coins that hold nothing. -/
def idle {L P S E : Type} : (c : L ⊕ P) → Prog ((L ⊕ P) ⊕ P) (Two (Two (fun _ => S) fun _ => E) fun _ => Unit) (Two (fun _ => S) (fun _ => E) c)
  | .inl l => call (R := Two (Two (fun _ => S) fun _ => E) fun _ => Unit) (.inl (.inl l))
  | .inr b => call (R := Two (Two (fun _ => S) fun _ => E) fun _ => Unit) (.inl (.inr b)) >>= fun z =>
    (fun _ => z) <$> call (R := Two (Two (fun _ => S) fun _ => E) fun _ => Unit) (.inr b)
theorem idled {L P S E : Type} [Fintype Unit] (p : Prog (L ⊕ P) (Two (fun _ => S) fun _ => E) α) :
    ∀ T, Alike (Prod.fst <$> (p.via idle).serve (keeps fun _ => unif Unit) T) p := by
  induction p with
  | ret a => exact fun _ => .ret a
  | draw l k ih => exact fun T => Alike.draw l fun b _ => ih b T
  | ask c k ih =>
    intro T
    rcases c with l | b
    · exact .ask _ fun r => ih r T
    · refine .ask _ fun r => ?_
      change Alike (Prog.bind (Prog.bind (keeps (fun _ => unif Unit) (.inr b) T) _) _) _
      unfold keeps
      dsimp only
      cases T b with
      | some c => exact ih r T
      | none => exact .trans (Forgers.draw_unique _) (ih r _)
end
variable {X : Setting} {U : ℕ} (u : Fin U) (B : Player X U)

theorem same_forger [Data X.P.Secret] [Data X.P.Coins] (placed : ∀ o e, X.F.place o e = X.addr e.1) :
    X.Γ.euf .closed ((layer (forgerBelow X u) u).run B) =
      X.Γ.euf .closed (Lazy.forger X.P X.names (reader B) (fun pk => X.addr (pk u)) (· = u) u) := by
  refine congrArg _ (funext fun pk => congrArg (Prog.draw (unif X.P.Secret)) (funext fun k => congrArg (aside _) ?_))
  refine .trans ?_ (congrArg (Prog.bind · _) (inside_each X.Γ.keygen U).symm)
  refine (Law.bind_assoc _ _ _).trans ((Law.bind_assoc (each U fun _ => inside X.Γ.keygen) _ _).trans ?_)
  refine congrArg _ (funext fun made => congrArg (Prog.draw (unif X.F.Salt)) (funext fun s => ?_))
  exact (bind_ret _).symm.trans (run_eq (forgerBelow X u) (X.addr (update made u (pk, (made u).2) u).1) (u := u)
    (keys := update made u (pk, (made u).2)) (s₀ := s) (k := k) (φ := id) (g := fun z =>
      (z.1.target (fun pk => X.addr (pk u)) (· = u) (pub (update made u (pk, (made u).2)))).elim (default : Bytes × X.Γ.Sig) fun y =>
        (y.2.2, decoded (X.P.trapdoor k) z.2 z.1.sub z.1.wit y.2)) placed
    (fun y ok v T log => (elim_map _ Prod.snd (default : Bytes × X.Γ.Sig) fun e : X.Γ.PK × Bytes =>
      (e.2, decoded (X.P.trapdoor k) T (X.said y).1 (witness X y s T log) e)).symm) B)
open Digest.Family in
theorem same_tester {q : Params} [Data (RP q)] (write : X.D.Entry → KeyMatrix q → X.D.Entry) (good) (r : Fin q.width)
    (placed : ∀ o e, X.F.place o e = X.addr e.1) : Lazy.lwe q ((layer (testerBelow U write good r) u).run B ()) =
      Lazy.lwe q (Lazy.mix q r (rewritten write (Lazy.tester X.P X.names (reader B) (fun pk => X.addr (pk u)) (· = u) good))) := by
  have key : Alike ((layer (testerBelow U write good r) u).run B ())
      (Lazy.mix q r (rewritten write (Lazy.tester X.P X.names (reader B) (fun pk => X.addr (pk u)) (· = u) good))) := by
    refine Alike.draw _ fun k _ => ?_
    have e := paired (n := q.width) (G := (Fin q.rank → RP q) × RP q) (A := Fin q.width → Fin q.width → Coins q q.ηE × RP q)
      (fun z y => stack q (fun c => (z c).1) fun r' c =>
        if r' < r then lwe q (k r') (z c).1 (y r' c).1 else if r' = r then (z c).2 else (y r' c).2) write
      (Lazy.tester X.P X.names (reader B) (fun pk => X.addr (pk u)) (· = u) good) fun _ => none
    refine .trans (of_eq (congrArg (aside _) ?_)) e
    refine .trans ?_ (via_bind _ _ _).symm
    refine .trans ?_ (congrArg (Prog.bind · _) ((via_inside _ _).trans (inside_each X.Γ.keygen U)).symm)
    refine (Law.bind_assoc _ _ _).trans ((Law.bind_assoc (each U fun _ => inside X.Γ.keygen) _ _).trans ?_)
    refine congrArg _ (funext fun keys => congrArg (Prog.draw (unif X.F.Salt)) (funext fun s => ?_))
    refine ((bind_ret _).symm.trans (run_eq (testerBelow U write good r) _ (φ := id) (g := fun z =>
      (z.1.target (fun pk => X.addr (pk u)) (· = u) (pub keys)).isSome ∧ good (X.F.stmt z.2 s z.1.sub) z.1.wit) placed
      (fun y ok v T log => congrArg (· = true ∧ _) Option.isSome_map) B)).trans (.trans ?_ (via_bind _
        (Lazy.run X.names (reader B) keys s fun b => X.P.at (X.addr (keys u).1) b <$> call b) _).symm)
    refine congrArg (Prog.bind · _) (.trans ?_ (via_run _ _ _ _ _ _ _).symm)
    congr 1
    · exact funext fun b => .trans (by rfl) (Law.bind_assoc _ _ _).symm
    · exact funext fun i => funext fun m => (ite_self _).trans (via_inside _ _).symm
  have one {S C : Type} [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] (make : S → C → _) := chance_alike
    (Alike.draw (unif S) fun k _ => ((alike_via key fun i => make k <$> call (R := Two (fun _ : Empty => Unit) fun _ => C) (.inr i)).serve_left
      (keeps fun _ => unif C) fun _ => none).fmap Prod.fst)
  exact congrArg abs (congrArg₂ (· - ·) (one _) (one _))
theorem same_player {V : Type} [Data V] (shown : X.F.proof.Wit → V) (back : V → X.F.proof.Wit) (κ : ℕ)
    (placed : ∀ o e, X.F.place o e = X.addr e.1) (small : Leaves (fun k => (code k).size ≤ κ) X.Γ.keygen)
    (undo : ∀ y s T log, back (shown (witness X y s T log)) = witness X y s T log) :
    inner ⟨_, do let keys ← each U fun _ => X.Γ.keygen; pure (X.addr (keys u).1, keys), fun keys _ T s₀ =>
      if h : ∀ i, (code (keys i)).size ≤ κ then (Option.map fun z => ⟨(X.said z.1).1, back z.2.1, z.2.2⟩) <$>
        ((layer (playerBelow U κ shown) u).run B ((⟨keys, h⟩ : Keys X U κ), s₀)).via (Lazy.given T) else pure none⟩ =
      inner (Lazy.player X.names (reader B) (fun pk => X.addr (pk u)) (· = u)) := by
  have key (keys : Keys X U κ) (s) : Alike ((Option.map fun z => (⟨(X.said z.1).1, back z.2.1, z.2.2⟩ : X.F.Candidate)) <$>
      (layer (playerBelow U κ shown) u).run B (keys, s)) (Lazy.playing X.names (reader B) (fun pk => X.addr (pk u)) (· = u) keys.1 s) := by
    refine .trans (of_eq ((aside_map _ _ _).symm.trans (congrArg (aside _) ?_))) (idled _ fun _ => none)
    refine (run_eq (playerBelow U κ shown) _ (g := fun z =>
      (z.1.target (fun pk => X.addr (pk u)) (· = u) (pub keys.1)).map fun y => (⟨z.1.sub, z.1.wit, y.2⟩ : X.F.Candidate)) placed
      (fun y ok v T log => ?_) B).trans (.trans ?_ (via_bind _ _ _).symm)
    · change Option.map _ (Option.map _ (Option.map _ _)) = Option.map _ _
      rw [Option.map_map, Option.map_map]
      exact congrArg (Option.map · _) (funext fun e => congrArg (Form.Candidate.mk _ · _) (undo y s T log))
    · refine congrArg (Prog.bind · _) (.trans ?_ (via_run _ _ _ _ _ _ _).symm)
      congr 1
      exact funext fun i => funext fun m => (ite_self _).trans (via_inside _ _).symm
  refine chance_alike ?_
  refine .trans (of_eq (Law.bind_assoc _ _ _)) (.trans ?_ (of_eq (Law.bind_assoc _ _ _).symm))
  refine alike_leaves (fun keys h => Alike.draw _ fun z _ => Alike.draw _ fun s _ => Alike.bind_left (Alike.serve_left ?_ _ _) _)
    (leaves_each small U)
  refine .trans (of_eq ((dif_pos h).trans (.trans ?_ (via_bind _ _ _).symm))) (alike_via (key ⟨keys, h⟩ s) _)
  rfl
end Aggregate.Planted
