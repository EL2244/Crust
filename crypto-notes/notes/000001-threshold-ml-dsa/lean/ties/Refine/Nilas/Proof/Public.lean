import Refine.Nilas.Statement.Public
import Refine.Nilas.Proof.Game.Rows
import Refine.Nilas.Proof.Certificate
/-! # The public signing call is the inner call behind a screen -/
noncomputable section
namespace Refine.Nilas.Public
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
open Refine.Nilas.Code hiding host game chance
variable {Y : Setting}

theorem screen_calls (o : Move Y → Bool) (x : Move Y) (u : Unit) : (screen x u).Calls o (o x).toNat := by
  cases x
  case other p ctx M =>
    simp only [screen]
    split_ifs
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem screen_pointwise : Law.Pointwise Move.isOracle Move.isOracle 1 (screen (Y := Y)) := fun x t hx => by
  cases x <;> cases hx
  next z => exact ⟨call (Move.point z), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩

/-- One move has the same law on both sides. -/
theorem step (X : Oracles → nilas.Ext) (O : Oracles) (g : Y.Table) (x : Move Y) (s : State) :
    Common.fixed g (host X O x s) =
      (Common.fixed g ((screen x ()).serve (Code.host X O) s)).map fun r => (r.1.1, r.2) := by
  have plain (x : Move Y) : (Common.fixed g (((·, ()) <$> call x).serve (Code.host X O) s)).map (fun r => (r.1.1, r.2)) =
      Common.fixed g (Code.host X O x s) := by
    show (Common.fixed g (Prog.bind (Code.host X O x s) fun r => .ret ((r.1, ()), r.2))).map _ = _
    rw [fixed_bind]
    simp only [Common.fixed, PMF.map_bind, PMF.pure_map]
    exact PMF.bind_pure _
  cases x
  case other p ctx M =>
    simp only [screen]
    split_ifs with c
    · show _ = PMF.map _ (PMF.pure _)
      rw [PMF.pure_map]
      simp only [host]
      split
      · split_ifs
        · rfl
        · simp only [identity_sign_eq, if_pos c, value_ok rfl]
          exact PMF.bind_const _ _
      · rfl
    · rw [plain]
      have free : ¬ Nilas.Reserved Y.T (bytes ctx.val) (bytes M.val) := fun h => c (.inl h.1)
      simp only [host, Code.host, identity_sign_eq, if_neg c, free, not_false_eq_true, and_true]
      rfl
  case point z => exact (plain (.point z)).symm
  case offer p l i => exact (plain (.offer p l i)).symm
  case «open» ℓ r τ => exact (plain (.open ℓ r τ)).symm
  case commit ℓ => exact (plain (.commit ℓ)).symm
  case finish ℓ r => exact (plain (.finish ℓ r)).symm
  case reveal ℓ n r c m => exact (plain (.reveal ℓ n r c m)).symm
  case answer ℓ n r => exact (plain (.answer ℓ n r)).symm
  case corrupt p => exact (plain (.corrupt p)).symm
theorem served {α : Type} (X : Oracles → nilas.Ext) (O : Oracles) (g : Y.Table) (p : Prog (Move Y) Move.Reply α) (s : State) :
    Common.fixed g (p.serve (host X O) s) = Common.fixed g ((Prod.fst <$> p.serve screen ()).serve (Code.host X O) s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (PMF.bind l) (funext fun b => ih b s)
  | ask x k ih =>
    show Common.fixed g (Prog.bind _ _) = Common.fixed g (Prog.serve _ (Prog.bind (Prog.bind _ _) _) s)
    rw [bind_bind, serve_bind, fixed_bind, fixed_bind, step, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => ih r.1.1 r.2)
theorem game_eq (C : Outside Y) (g : Y.Table) (n : ℕ) (A : Adversary Y) :
    Common.fixed g (game C g n A) = Common.fixed g (Code.game C g n (screened A)) := by
  unfold game Code.game
  have both {α : Type} (p : Nilas.Code Bytes Y.row.b α) (k k' : α → Nilas.Code Bytes Y.row.b Prop)
      (h : ∀ x, Common.fixed g (k x) = Common.fixed g (k' x)) : Common.fixed g (p >>= k) = Common.fixed g (p >>= k') :=
    (fixed_bind g p k).trans ((congrArg (PMF.bind _) (funext h)).trans (fixed_bind g p k').symm)
  refine both _ _ _ fun a => both _ _ _ fun coins => ?_
  generalize (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) = e
  rcases e with _ | ps
  · rfl
  · show Common.fixed g (Prog.bind _ _) = Common.fixed g (Prog.bind _ _)
    rw [fixed_bind, fixed_bind, served]
    rfl

def layer (Y : Setting) : Layer (Input Y) (Move.Reply (Y := Y)) Output (Input Y) (Move.Reply (Y := Y)) Output :=
  ⟨Unit, Empty, Nothing, fun _ => .pure (), fun i => pure (i, ()), fun x s => up (screen x s), fun o _ => pure o⟩
theorem serve_up {α : Type} (p : Prog (Move Y) Move.Reply α) (s : Unit) :
    p.serve (fun x s => up (screen x s)) s = up (p.serve screen s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih =>
    show Prog.bind _ _ = Prog.via _ (Prog.bind _ _)
    rw [Code.via_bind]; exact congrArg _ (funext fun v => ih v.1 v.2)
theorem run_layer (A : Adversary Y) : (layer Y).run A = screened A := by
  funext i
  have e : (layer Y).run A i = aside (fun _ => .pure ()) (up (screened A i)) := by
    show aside _ (Prog.bind (Prog.serve (fun x s => up (screen x s)) (A i) _) _) = aside _ (Prog.via _ (Prog.bind _ _))
    rw [serve_up, Code.via_bind]; rfl
  rw [e, aside, keeps_up, Functor.map_map]; exact id_map _
theorem bounds (A : Adversary Y) (v : Rules) (h : v.Bounds Move.isOracle A) : v.Bounds Move.isOracle (screened A) := by
  rw [← run_layer]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layer Y) Move.isOracle Move.isOracle id (fun x s hx => ?_) ⟨()⟩ A v 0 (fun i => ?_) h
  · cases x <;> cases hx
    next z => exact ⟨.ask (.inl (.point z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · show (layer Y).Mine _ _ (A i) () 0
    induction A i with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r
      · have c := calls_up (screen_calls Move.isOracle x ()).law
        rw [Bool.not_eq_true] at hx
        rw [hx] at c
        exact Law.spends_of_calls (k := 0) c le_rfl fun r m _ => Hop.Pass.mine_mono (ih r.1) (Nat.zero_le m)
theorem caps {S : Quantum.Regs} {α : Type} {t : Quantum.Tree S (Move Y) Move.Reply α} {q d h : ℕ}
    (ht : t.Caps Move.isOracle (Law.Plain Move.isOracle · 1) q d h) (s : Unit) :
    (t.serve screen (fun a _ => pure a) s).Caps Move.isOracle (Law.Plain Move.isOracle · 1) q d h := by
  induction t generalizing s q d h with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    exact Quantum.caps_after.2 (Law.spends_of_calls (screen_calls Move.isOracle x s).law ht.1 fun r m l =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op k ih => exact ⟨ht.1, fun o => ih o (ht.2 o) s⟩
  | layer l f k ih => exact ⟨fun x => Quantum.plain_served screen_pointwise (ht.1 x) s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
theorem calls {o : Move Y → Bool} {p : Prog (Move Y) Move.Reply Output} {m : ℕ} (h : p.Calls o m) :
    (Prod.fst <$> p.serve screen ()).Calls o m := by
  simpa using (Prog.Calls.serve (k := 1) (fun x s => by simpa using screen_calls o x s) h ()).map

theorem same : Same := fun _ =>
  ⟨fun A => ⟨fun C n => by simp only [chance, Code.chance, game_eq],
    fun _ _ _ _ h i => ⟨calls (h i).1, calls (h i).2.1, calls (h i).2.2.1, leaves_serve _ _ (fun _ l => l) _ (h i).2.2.2 _⟩,
    fun _ _ _ h i => ⟨calls (h i).1, calls (h i).2.1, leaves_serve _ _ (fun _ l => l) _ (h i).2.2 _⟩, bounds A⟩,
  fun A q d h c => ⟨⟨c.1, fun i => caps (c.2 i) _⟩, fun i =>
    Quantum.shadow_serve (fun o _ => pure o) (c.2 i) (fun _ u => Quantum.stays_plain screen_pointwise u) _ _⟩⟩
theorem atRows_of (hc : SecureAtRows) (hr : SecureRules) : AtRows := fun Y C n qS U w qI ok hI =>
  ⟨fun A q hA hN hU => ((same Y).1 A).1 _ n ▸ (hc Y C n qS U w qI ok hI).1 _ q (((same Y).1 A).2.1 _ _ _ _ hA) hN hU,
    fun A q d h _ cp hA hN hd hU hN' => ((same Y).1 A.shadow).1 _ n ▸
      (hr Y C n qS U w qI _ _ ok hI (((same Y).1 _).2.2.1 _ _ _ hA) (bounds _ _ ((Hop.rulesMeet _ _ _ _ _).2 A q d h cp))).trans
        (add_le_add_left (ENNReal.ofReal_le_ofReal (quantum_le ok n U _ hN hd hU hN')) _)⟩
end Refine.Nilas.Public
