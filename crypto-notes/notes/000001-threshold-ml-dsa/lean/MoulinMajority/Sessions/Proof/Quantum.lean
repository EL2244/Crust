import MoulinMajority.Sessions.Proof.Claims
/-! # The reductions of the compilers as layers, for calls in superposition -/
noncomputable section
namespace MoulinMajority.Sessions.Forms
open Classical Function Common Common.Threshold Resets
variable {τ : Types} {O α β : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type}
  {W : Z → Type} {lead : U.Head → Option P.Round}

theorem calls_less {o o' : Q → Bool} (u : ∀ x, o' x = true → o x = true) {p : Prog Q R α} {n} (h : p.Calls o n) : p.Calls o' n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have : (o' x).toNat ≤ (o x).toNat := by cases e : o' x; exacts [Nat.zero_le _, by rw [u x e]]
    exact ⟨this.trans h.1, fun r => (ih r (h.2 r)).mono (by omega)⟩
def below (W : Z → Type) (p : Prog Q R α) : Prog (Q ⊕ Z) (Two R W) α := p.via fun x => call (Sum.inl x)
theorem below_keeps (ν : (z : Z) → PMF (W z)) (p : Prog Q R α) (t) : (below W p).serve (Common.keeps ν) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem below_calls {o : Q → Bool} {p : Prog Q R α} {n} (h : p.Calls o n) : Law.Calls (onBelow o) (below W p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A host whose side calls fill a table, against a host that keeps the table in its state. -/
theorem serve_table (ν : (z : Z) → PMF (W z)) (h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' W) (R x × σ)) (h' : (x : Q) → σ → Prog Q' R' (R x × σ))
    (put : σ → ((z : Z) → Option (W z)) → σ) (e : ∀ x s t, h' x (put s t) = (fun r => (r.1.1, put r.1.2 r.2)) <$> (h x s).serve (Common.keeps ν) t)
    (p : Prog Q R α) (s t) : Prod.fst <$> p.serve h' (put s t) = Prod.fst <$> (p.serve h s >>= fun r => pure r.1).serve (Common.keeps ν) t := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    show _ <$> (h' x (put s t) >>= _) = _ <$> Prog.serve _ ((h x s >>= _) >>= _) t
    rw [e, bind_map_left, LawfulMonad.bind_assoc, serve_bind', _root_.map_bind, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
variable (C : Finset τ.Id)
def unguarding (α : Type) : Layer (τ.Pub × (τ.Id → Option (P.guarded U).State)) (Threshold.Move.Reply (S := P.guarded U)) α
    (τ.Pub × (τ.Id → Option P.plain.State)) (Threshold.Move.Reply (S := P.plain)) α where
  σ := Resets.Books P U
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure ((i.1, fun j => (i.2 j).map fun s => ⟨s.1, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩),
    ⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩)
  host x b := below _ (replay C x b)
  last a _ := pure a
theorem unguarding_run (A : Threshold.Adversary (P.guarded U) α) : (unguarding C α).run A = unguard C A := funext fun _ =>
  (serve_table (unguarding (P := P) (U := U) C α).ν _ (replay C) (fun s _ => s) (fun x s t => by
    show _ = _ <$> (below _ _).serve _ _
    rw [below_keeps, Functor.map_map]; exact (LawfulFunctor.id_map _).symm) _ _ _).symm
def unwrapping (α : Type) : Layer (τ.Pub × (τ.Id → Option (P.sealed U lead).State)) (Threshold.Move.Reply (S := P.sealed U lead)) α
    (τ.Pub × (τ.Id → Option P.plain.State)) (Threshold.Move.Reply (S := P.plain)) α where
  σ := Seals P U
  Z := τ.Id × P.Node U
  V _ := P.Coins
  ν _ := P.coins
  first i := pure ((i.1, fun j => (i.2 j).map fun s => ⟨s.1, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩),
    ⟨⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩, ∅, [], fun _ => none⟩)
  host
    | .oracle (.inr z), b => .ask (.inr z) fun c => .ret (c, b)
    | x, b => below _ (opener C x b)
  last a _ := pure a
theorem take_coins (b : Seals P U) (t i run y) : Seals.take { b with coins := t } i run y =
    ((b.take i run y).1, { (b.take i run y).2 with coins := t }) := by
  simp only [Seals.take]; split <;> rfl
theorem unwrapping_run (A : Threshold.Adversary (P.sealed U lead) α) : (unwrapping C α).run A = unwrap C A := funext fun _ =>
  (serve_table (unwrapping (lead := lead) C α).ν _ (opener C) (fun s t => { s with coins := t }) (fun x s t => by
    rcases x with (o | z) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
    · rfl
    · show _ = _ <$> (Common.keeps _ (.inr z) t >>= _)
      simp only [opener, Common.keeps]
      cases t z
      · refine congrArg (Prog.draw _) (funext fun c => congrArg Prog.ret ?_); dsimp only; congr; exact Subsingleton.elim ..
      · rfl
    all_goals
      show _ = _ <$> (below _ _).serve _ _
      rw [below_keeps, Functor.map_map]
      simp only [opener]
    · split_ifs
      · rfl
      rcases x with t' | o | ⟨H, _ | ⟨X, past⟩⟩
      · exact congrArg (fun r => pure (Prod.map (fun a => some (a, [])) id r)) (take_coins s t i run (.inl t'))
      · exact congrArg (fun r => pure (Prod.map (fun a => some (a, [])) id r)) (take_coins s t i run (.inr o))
      · rfl
      dsimp only
      split_ifs
      · cases s.sent (i, H, X :: past) <;> rfl
      · cases s.sent (i, H, X :: past) <;> rfl
      · rfl
    · rfl
    · split_ifs <;> rfl) _ _ _).symm
theorem near_of {p q r x e : ℝ} (h : p ≤ q) (u : Near q r x e) : Near p r x e := (Real.sqrt_le_sqrt h).trans u
theorem levels {G V Y} (D : Form G V Y) (level A) : (model D).adv (.random (Oracle.law G)) G.corrupt ((model D).unapproved level) A ≤ forgery D A :=
  (hierarchy _ _ _ _ (model D) _ G.corrupt A ⟨fun _ _ _ _ => pure (), Eq⟩ fun _ _ h => h.1).1 level 4 (Fin.le_last level)
theorem guardedQuantum : UnforgeableGuardedQuantum := fun G V Y D U n₀ M₀ S₀ n d h M level A ⟨ok, room, s, c⟩ caps m => by
  have g := Resets.guarded _ _ _ (sessions D) U faults _ G.corrupt (repeats_random (Oracle.law G))
  have q := quantum_below ok A (unguarding G.corrupt _) ⟨⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩⟩ (fun x b u => by
      cases x with
      | oracle z => exact ⟨.ask (.inl (.oracle z)) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
      | _ => cases u)
    ⟨fun _ => trivial, fun x b u _ => (Upto.mk (below_calls ((replay_calls G.corrupt x b).2.mono (by simp [u])))).spends le_rfl fun _ _ _ => trivial,
      fun _ _ _ => trivial⟩ room s c caps (fun x => law_calls (m x)) (by
      rw [unguarding_run]
      exact fun x => sends ((g.2.2 _ _ M).1 (fun x => calls_less (fun y => by cases y <;> simp [isStep, Threshold.Move.isOracle]) (m x)) x) (unguard_static ..))
  dsimp only at q
  rw [unguarding_run, MoulinMajority.Forms.bound_eq] at q
  exact near_of ((g.1 _ level).1.trans (levels D level _)) q
theorem sealedQuantum : UnforgeableSealedQuantum := fun G V Y D U lead n₀ M₀ S₀ n d h M level A ⟨ok, room, s, c⟩ caps m b => by
  have g := Resets.sealed _ _ _ (sessions D) U lead faults (Oracle.law G) G.corrupt
  have q := quantum_below ok A (unwrapping G.corrupt _) ⟨⟨⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩, ∅, [], fun _ => none⟩⟩ (fun x b u => by
      rcases x with (z | z) | _ | _ | _
      exacts [⟨.ask (.inl (.oracle z)) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩,
        ⟨.ask (.inr z) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩, (nomatch u), (nomatch u), (nomatch u)])
    ⟨fun _ => trivial, fun x b u _ => (Upto.mk (by
        rcases x with z | _ | _ | _
        · exact (u rfl).elim
        all_goals exact below_calls (opener_calls G.corrupt _ b).2)).spends le_rfl fun _ _ _ => trivial,
      fun _ _ _ => trivial⟩ room s c caps (fun x => law_calls (m x)) (by
      rw [unwrapping_run]
      exact fun x => sends (((g.2.2 _ _).1 M).1 (fun x => calls_less (fun y => by cases y <;> simp [isStep, Threshold.Move.isOracle]) (m x)) x) (unwrap_static ..))
  dsimp only at q
  rw [unwrapping_run, MoulinMajority.Forms.bound_eq] at q
  exact near_of (le_trans (le_of_eq_of_le (by congr 2; funext x; cases x <;> rfl) (g.1 _ level b).1) (levels D level _)) q
end MoulinMajority.Sessions.Forms
