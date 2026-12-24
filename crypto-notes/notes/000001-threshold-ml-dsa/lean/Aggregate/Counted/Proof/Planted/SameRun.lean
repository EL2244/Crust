import Aggregate.Counted.Proof.Planted.Layer
import Aggregate.Counted.Proof.Same
/-! # The layer's host and last step are the run of the game -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Aggregate.Planted
open Classical Common Cost Form Function
open Forgers (pick via_bind pick_eq find_congr find_product)
variable {X : Setting} {U : ℕ} {ρ : Role X} {I Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (u : Fin U)

/-! ## The log and the entries -/
theorem oracle_cell (c : X.F.proof.In) (T : Log X) : (X.F.proof.oracle c T : Prog Q R _) = cell c T := by
  unfold ProofSystem.oracle cell keeps
  dsimp only
  cases T c <;> rfl
theorem cell_served {σ β : Type} (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : X.F.proof.In) (T : Log X)
    (k : X.F.proof.Out × Log X → Prog Q R β) (v : σ) :
    ((cell c T : Prog Q R _).bind k).serve H v = (cell c T : Prog Q' R' _).bind fun r => (k r).serve H v := by
  unfold cell
  cases T c <;> rfl
theorem fold_look (rd : X.Place → Prog Q R X.D.Entry) : ∀ (l : List X.Place) (T : X.Place → Option X.D.Entry),
    filled <$> l.foldlM (fun T β => (fun x => update T β (some ((T β).getD x))) <$> rd β) T =
      (fun L β => (T β).getD (L β)) <$> Lazy.look rd l
  | [], _ => rfl
  | i :: l, T => by
    rw [List.foldlM_cons, Lazy.look]
    change Prog.bind (Prog.bind (Prog.bind (rd i) _) _) _ = Prog.bind (Prog.bind (rd i) _) _
    rw [Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
    refine congrArg _ (funext fun x => (fold_look rd l _).trans ?_)
    refine .trans ?_ (Law.bind_assoc _ _ _).symm
    refine congrArg (Prog.bind _) (funext fun L => congrArg Prog.ret (funext fun β => ?_))
    by_cases e : β = i
    · subst e; simp
    · simp [update_of_ne e]
theorem gather_bind {β : Type} (rd : X.Place → Prog Q R X.D.Entry) (l : List X.Place) (k : X.D.Table → Prog Q R β) :
    (gather rd l).bind (fun T => k (filled T)) = (Lazy.look rd l).bind k :=
  (Law.map_bind filled _ k).symm.trans ((congrArg (Prog.bind · k) (fold_look rd l fun _ => none)).trans (Law.map_bind _ _ _))

/-! ## The target -/
theorem target_eq (placed : ∀ o e, X.F.place o e = X.addr e.1) (r : X.F.Run U) (pk : Fin U → X.Γ.PK) :
    (r.target (fun pk => X.addr (pk u)) (· = u) pk).map Prod.snd =
    if r.accepted ∧ u ∉ r.view.corrupt then pick (pk u) (fun m => (u, m) ∈ r.view.signed) (X.F.asserts r.sub) else none := by
  rw [Run.target, find_product u _ (fun y hy => (@of_decide_eq_true _ (_) hy).1) _ _ (List.mem_finRange u), pick_eq]
  split_ifs with h
  · refine find_congr fun e he => ?_
    by_cases k : e.1 = pk u <;> simp [Run.Forges, h.1, h.2, he, placed, k]
  · exact List.find?_eq_none.2 fun e _ he => h ⟨(@of_decide_eq_true _ (_) he).2.1.1, (@of_decide_eq_true _ (_) he).2.1.2.2.2.1⟩

/-! ## The run -/
variable (W : Below ρ U I R) (keys : Fin U → X.Γ.PK × X.Γ.SK) (s₀ : X.F.Salt) (k : ρ.Seed) (a : X.Place)
/-- The signer of the layer. -/
def signer (i : Fin U) (m : Bytes) : Low ρ R (Option X.Γ.Sig) :=
  if i = u then W.request (keys i).2 m else inside (X.Γ.sign (keys i).2 m)
/-- What the layer keeps of the record. -/
def kept (v : X.F.View U) (T : Log X) : State ρ U :=
  ((keys, s₀, k, a), (fun m => (u, m) ∈ v.signed, u ∈ v.corrupt, T), v.lists)
def wire : (x : Move X U) → Prog ((X.F.Call U ⊕ X.Place) ⊕ X.F.proof.In)
    (Two (Two Call.Answer fun _ => X.D.Entry) fun _ => X.F.proof.Out) (Reply X U x)
  | .inl (.inl (.inl x)) => call (Move.called (.inl (.inl (.inl x))))
  | .inl (.inl (.inr (.inl u))) => call (Move.called (.inl (.inl (.inr (.inl u)))))
  | .inl (.inl (.inr (.inr l))) => call (Move.called (.inl (.inl (.inr (.inr l)))))
  | .inl (.inr β) => call (Move.called (.inl (.inr β))) | .inr c => call (Move.called (.inr c))
variable {β : Type} (φ : ρ.Out → β) (g : X.F.Run U × X.D.Table → β)
/-- The end of the run in the game. -/
def closing (z : ((X.F.Sub × X.F.proof.Pf) × Log X) × X.F.View U) : Low ρ R β :=
  (Lazy.look (read W k a) (X.names z.1.1.1)).bind fun T =>
    ((X.F.proof.verify (X.F.stmt T s₀ z.1.1.1) z.1.1.2).serve X.F.proof.oracle z.1.2).bind fun r =>
      .ret (g (⟨z.1.1.1, r.1 ∧ X.F.admitted T z.2.lists z.1.1.1, X.F.proof.extract r.2 (X.F.stmt T s₀ z.1.1.1) z.1.1.2, z.2⟩, T))
/-- The end of the role gives what the game's reduction gives. -/
def Matches : Prop := ∀ y ok v T log, let r : X.F.Run U := ⟨(X.said y).1, ok, witness X y s₀ T log, v⟩
  φ (ρ.finish (y, (r.target (fun pk => X.addr (pk u)) (· = u) (pub keys)).map Prod.snd, s₀, k) T log) = g (r, T)
variable {u keys s₀ k φ g}
theorem ends (placed : ∀ o e, X.F.place o e = X.addr e.1) (h : Matches u keys s₀ k φ g) (y : X.Y) (v : X.F.View U) (T : Log X) :
    closing W s₀ k a g ((X.said y, T), v) = φ <$> last W u y (kept u keys s₀ k a v T) := by
  rw [closing, ← gather_bind, last]
  refine .trans ?_ (Law.bind_assoc _ _ _).symm
  refine congrArg (Prog.bind _) (funext fun L => ?_)
  rw [check, Law.map_eq, Law.map_eq, Law.serve_bind, Law.bind_assoc, Law.bind_assoc,
    show (X.F.proof.oracle : _ → _ → Low ρ R _) = cell from funext fun c => funext fun T => oracle_cell c T]
  refine congrArg _ (funext fun r => congrArg Prog.ret ?_)
  refine (h y _ v (filled L) r.2).symm.trans (congrArg (fun e => φ (ρ.finish (y, e, s₀, k) (filled L) r.2)) ?_)
  exact (target_eq u placed _ (pub keys)).trans (congrArg (@ite _ _ · _ _) (Subsingleton.elim _ _))
theorem runs (placed : ∀ o e, X.F.place o e = X.addr e.1) (h : Matches u keys s₀ k φ g) (p : Prog (Move X U) (Reply X U) X.Y) :
    ∀ (v : X.F.View U) (T : Log X), (((X.said <$> p.via wire).serve (keeps fun _ => unif X.F.proof.Out) T).serve
      (Lazy.parties (fun i => (keys i).2) (signer u W keys) W.salt (read W k a)) v).bind (closing W s₀ k a g) =
      (p.serve (host W u) (kept u keys s₀ k a v T)).bind fun r => φ <$> last W u r.1 r.2 := by
  induction p with
  | ret y => exact fun v T => ends W a placed h y v T
  | draw l f ih => exact fun v T => congrArg _ (funext fun b => ih b v T)
  | ask x f ih =>
    intro v T
    rcases x with (((⟨i, m⟩ | i | l) | b) | c)
    · change Prog.bind (Prog.bind (Prog.bind (ite _ _ _) _) _) _ = Prog.bind (Prog.bind (ite _ _ _) _) _
      by_cases e : i = u
      · subst e
        rw [if_pos rfl, if_pos rfl, Law.map_eq, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
        refine congrArg _ (funext fun r => (ih r ⟨(i, m) :: v.signed, v.corrupt, v.lists⟩ T).trans ?_)
        refine congrArg (fun s => ((f r).serve (host W i) s).bind fun r => φ <$> last W i r.1 r.2) ?_
        refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun m' => ?_) rfl) rfl)
        by_cases h : m' = m <;> simp [kept, h]
      · rw [if_neg e, if_neg e, Law.map_eq, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
        refine congrArg _ (funext fun r => (ih r ⟨(i, m) :: v.signed, v.corrupt, v.lists⟩ T).trans ?_)
        refine congrArg (fun s => ((f r).serve (host W u) s).bind fun r => φ <$> last W u r.1 r.2) ?_
        refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun m' => ?_) rfl) rfl)
        simp [kept, Ne.symm e]
    · refine (ih (keys i).2 ⟨v.signed, i :: v.corrupt, v.lists⟩ T).trans ?_
      refine congrArg (fun s => ((f (keys i).2).serve (host W u) s).bind fun r => φ <$> last W u r.1 r.2) ?_
      refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)
      simp [kept, or_comm, eq_comm]
    · change Prog.bind (Prog.bind (Form.host (fun i => (keys i).2) (signer u W keys) W.salt (.register l) v) _) _ =
        Prog.bind (Prog.bind (Option.elim (if X.F.hashed l then v.lists.lookup l else none) _ _) _) _
      rw [Form.host]
      cases (if X.F.hashed l then v.lists.lookup l else none) with
      | some s => exact ih s v T
      | none =>
        change Prog.bind (Prog.bind (Prog.bind (W.salt l) _) _) _ = Prog.bind (Prog.bind (Prog.bind (W.salt l) _) _) _
        rw [Law.bind_assoc, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
        exact congrArg _ (funext fun r => ih r ⟨v.signed, v.corrupt, (l, r) :: v.lists⟩ T)
    · change Prog.bind (Prog.bind (Prog.bind (read W k a b) _) _) _ = Prog.bind (Prog.bind (Prog.bind (read W k a b) _) _) _
      rw [Law.bind_assoc, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r v T)
    · change ((Prog.bind (X.F.proof.oracle c T) fun r : X.F.proof.Out × Log X =>
          (X.said <$> (f r.1).via wire).serve (keeps fun _ => unif X.F.proof.Out) r.2).serve _ v).bind _ =
        Prog.bind (Prog.bind (Prog.bind (cell c T) _) _) _
      rw [oracle_cell, cell_served, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1 v r.2)
/-- From the first state on, the layer runs the game's run. -/
theorem run_eq (placed : ∀ o e, X.F.place o e = X.addr e.1) (h : Matches u keys s₀ k φ g) (B : Player X U) :
    φ <$> (((B (fun j => (keys j).1, s₀)).serve (host W u) ((keys, s₀, k, a), (fun _ => False, False, fun _ => none), [])).bind
      fun r => last W u r.1 r.2) =
    g <$> Lazy.run X.names (reader B) keys s₀ (read W k a) (signer u W keys) W.salt := by
  have e := runs W a placed h (B (fun j => (keys j).1, s₀)) ⟨[], [], []⟩ fun _ => none
  rw [show kept u keys s₀ k a (⟨[], [], []⟩ : X.F.View U) (fun _ => none) =
    ((keys, s₀, k, a), (fun _ => False, False, fun _ => none), []) by simp [kept]] at e
  refine (Law.bind_assoc _ _ _).trans (e.symm.trans (.trans ?_ (Law.bind_assoc _ _ _).symm))
  refine congrArg (Prog.bind _) (funext fun z => .trans ?_ (Law.bind_assoc _ _ _).symm)
  refine congrArg (Prog.bind _) (funext fun T => .trans ?_ (Law.bind_assoc _ _ _).symm)
  rfl

/-! ## A run under a change of calls -/
theorem via_serve {Q'' α σ : Type} {R'' : Q'' → Type} (h : (x : Q') → Prog Q R (R' x)) (H : (x : Q'') → σ → Prog Q' R' (R'' x × σ))
    (p : Prog Q'' R'' α) : ∀ s, (p.serve H s).via h = p.serve (fun x s => (H x s).via h) s := by
  induction p with
  | ret _ => exact fun _ => rfl
  | draw l f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x f ih => exact fun s => (via_bind _ _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem via_look (h : (x : Q') → Prog Q R (R' x)) (rd : X.Place → Prog Q' R' X.D.Entry) :
    ∀ l, (Lazy.look rd l).via h = Lazy.look (fun b => (rd b).via h) l
  | [] => rfl
  | _ :: l => (via_bind _ _ _).trans (congrArg _ (funext fun _ => (via_bind _ _ _).trans (congrArg (Prog.bind · _) (via_look h rd l))))
theorem via_inside {α : Type} (h : (x : Q') → Prog Q R (R' x)) : ∀ p : Closed α, (inside p : Prog Q' R' α).via h = inside p
  | .ret _ => rfl | .draw _ f => congrArg _ (funext fun b => via_inside h (f b)) | .ask x _ => x.elim
theorem via_run (h : (x : Q') → Prog Q R (R' x)) (B : Lazy.Reader X.F U) (keys s₀) (rd : X.Place → Prog Q' R' X.D.Entry) (sg st) :
    (Lazy.run X.names B keys s₀ rd sg st).via h =
      Lazy.run X.names B keys s₀ (fun b => (rd b).via h) (fun i m => (sg i m).via h) fun l => (st l).via h := by
  refine (via_bind _ _ _).trans ?_
  rw [via_serve]
  refine congr (congrArg Prog.bind (congrArg (Prog.serve · _ _) (funext fun c => funext fun v => ?_))) (funext fun z => ?_)
  · rcases c with (⟨i, m⟩ | i | l) | b
    · exact via_bind _ _ _
    · rfl
    · change (Form.host (fun i => (keys i).2) sg st (.register l) v).via h =
        Form.host (fun i => (keys i).2) (fun i m => (sg i m).via h) (fun l => (st l).via h) (.register l) v
      rw [Form.host, Form.host]
      cases (if X.F.hashed l then v.lists.lookup l else none) with
      | some s => rfl
      | none => exact via_bind _ _ _
    · exact via_bind _ _ _
  · refine (via_bind _ _ _).trans ?_
    rw [via_look]
    refine congrArg _ (funext fun T => (via_bind _ _ _).trans ?_)
    rw [via_serve]
    refine congrArg (Prog.bind · _) (congrArg (Prog.serve · _ _) (funext fun c => funext fun L => ?_))
    rw [oracle_cell, oracle_cell, cell, cell]
    cases L c <;> rfl
end Aggregate.Planted
