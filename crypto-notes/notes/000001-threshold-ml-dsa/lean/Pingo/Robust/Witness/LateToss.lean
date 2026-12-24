import Pingo.Robust.Witness.LateRun
import Pingo.Robust.Witness.Beside
/-! # Control: the late turn with a toss that reads the exponents

The definitions are those of `Statement/Late`, with the clause on the toss struck from `blind`. -/
noncomputable section
namespace Pingo.Robust.Witness.LateToss
open Common Common.KeyOnly Function Classical JointTest JointTest.Test
open Finset hiding image
variable {T : Test}
/-- A name and exponents give a team. The crew, the draws and the scores do not read the exponents, and the toss may. -/
structure Naming (a : Turn T) where
  Named : Type
  team : Named → (T.Member → ZMod 512) → T.Team
  turn : ∀ A e, a (team A e) = e
  blind : ∀ A e e', T.crew (team A e) = T.crew (team A e') ∧
    ∀ κ k, T.draw κ k (team A e) = T.draw κ k (team A e')
  mute : ∀ A e e' κ k, T.score κ k (team A e) = T.score κ k (team A e')
/-- The calls that wait for the turn, and the call that `name` replaces. -/
def Waits : Act T → Prop | .inl (.last ..) | .inl (.release _) => True | _ => False
def Starts : Act T → Prop | .inl (.start _) => True | _ => False

namespace Naming
variable {a : Turn T} (P : Naming a) (μ : PMF (T.Member → ZMod 512)) (N : Counts)
/-- Name an attempt, turn it, or make another call. -/
inductive Move | name (A : P.Named) | turn | other (x : Act T)
abbrev Move.Reply : P.Move → Type | .name _ => Unit | .turn => Option (T.Member → ZMod 512) | .other x => Robust.Reply T x
abbrev Call := Unit ⊕ ℕ × P.Move
abbrev Answer : P.Call → Type := Two (fun _ => KeyOnly.Public) fun x => x.2.Reply
/-- One call. The second part of the state holds the names of the attempts that wait for their turn. -/
def step (κ : T.Known) (k : Key) : (x : P.Call) → Slots T T.Slot × (ℕ → Option P.Named) →
    Prog (KeyOnly.Ask (T.Latent × Pair)) KeyOnly.Ask.Ans (P.Answer x × Slots T T.Slot × (ℕ → Option P.Named))
  | .inl _, s => pure (k.pub, s)
  | .inr (n, .name A), s => pure ((), if n < N.a ∧ s.1.1 n = none then
      ((update s.1.1 n (some ({ team := P.team A 0 }, ∅)), s.1.2), update s.2 n (some A)) else s)
  | .inr (n, .turn), s => (s.2 n).elim (pure (none, s)) fun A => (fun e =>
      (some e, (update s.1.1 n ((s.1.1 n).map fun z => ({ z.1 with team := P.team A e }, z.2)), s.1.2), update s.2 n none)) <$> sample μ
  | .inr (n, .other x), s => if Starts x ∨ Waits x ∧ s.2 n ≠ none then pure (refuse x, s) else
      (fun r => (r.1, r.2, s.2)) <$> route a (F := id) N (·.toSeen) (fun A => { team := A }) refuse (act a κ k) n x s.1
/-- The game, as a signer whose simulator is not read. -/
abbrev signer (κ : T.Known) (k : Key) : KeyOnly.Signer where
  Call := P.Call
  Reply := P.Answer
  State := Slots T T.Slot × (ℕ → Option P.Named)
  Side := T.Latent × Pair
  Sim := Unit
  key := pure k
  start := ((fun _ => none, 0), fun _ => none)
  step := P.step μ N κ
  valid _ := True
  simStart := ()
  sim p x s := pure ((match x with | .inl _ => p | .inr (_, .name _) => () | .inr (_, .turn) => none | .inr (_, .other x) => refuse x, []), s)
abbrev Player := T.Open → Prog (Bytes ⊕ P.Call) (Two (fun _ => Out) P.Answer) (Bytes × Sig)
/-- The chance of a valid signature on a message on which no attempt was steered. -/
def forgery (deal : PMF (T.Known × Pair)) (A : P.Player) : ℝ := Pr do
  let u ← sample (Common.unif (Rho × Mat)); let d ← sample deal; let k : Key := (u, d.2)
  let ((msg, s), _, l) ← (A (T.seen d.1)).serve (hostAll (P.signer μ N d.1 k) ⟨N.a, 64, 0⟩ k) (((fun _ => none, 0), fun _ => none), [])
  pure ((← accepts call 55 k.pub.pk msg s) ∧ msg ∉ l)
/-- The relay. For each named attempt it keeps the exponents until the turn. -/
def relay : (x : Bytes ⊕ P.Call) → (ℕ → Option (Option (T.Member → ZMod 512))) → Prog (Bytes ⊕ Robust.Call T) (Two (fun _ => Out) (Robust.Answer T))
    (Two (fun _ => Out) P.Answer x × (ℕ → Option (Option (T.Member → ZMod 512))))
  | .inl y, s => (·, s) <$> call (R := Two _ (Robust.Answer T)) (.inl y)
  | .inr (.inl u), s => (·, s) <$> call (R := Two _ (Robust.Answer T)) (.inr (.inl u))
  | .inr (.inr (n, .name A)), s => if n < N.a ∧ s n = none then do
      let e ← sample μ
      (·, update s n (some (some e))) <$> call (R := Two _ (Robust.Answer T)) (.inr (.inr (n, .inl (.start (P.team A e)))))
    else pure ((), s)
  | .inr (.inr (n, .turn)), s => pure ((s n).join, update s n ((s n).map fun _ => none))
  | .inr (.inr (n, .other x)), s => if Starts x ∨ Waits x ∧ (s n).join ≠ none then pure (refuse x, s) else
      (·, s) <$> call (R := Two _ (Robust.Answer T)) (.inr (.inr (n, x)))
/-- The player that names exponents with the team. -/
def early (A : P.Player) : Robust.Player T := fun o => Prod.fst <$> (A o).serve (P.relay μ N) fun _ => none
def Player.Calls {P : Naming a} (A : P.Player) (q m : ℕ) : Prop := ∀ o, Law.Calls Sum.isLeft (A o) q ∧ Law.Calls Sum.isRight (A o) m
end Naming

/-- **Exponents drawn at the turn.** For each fixed distribution of the exponents, a player and its relay forge with one chance, and the relay makes at most as many calls. -/
def Late : Prop := ∀ (T : Test) (a : Turn T) (P : Naming a) μ (N : Counts) (A : P.Player),
  (∀ deal, P.forgery μ N deal A = forgery a N deal (P.early μ N A)) ∧ ∀ q m, A.Calls q m → (P.early μ N A).Calls q m

abbrev toy : Test where
  Known := Unit
  Open := Unit
  Team := Unit → ZMod 512
  Member := Unit
  Twist := Unit
  Latent := Unit
  Entries := Unit
  Toss := ZMod 512
  Proof := Unit
  seen := id
  crew _ := univ
  rules := Rules.spec 1 1
  dev := (2, 2)
  rest _ _ _ _ := 0
  off _ _ := 0
  draw _ _ _ _ _ := pure ((), 0)
  score _ _ _ _ _ _ := pure (0, false)
  coin := pure (0, false)
  toss A := PMF.pure (A ())
  passes _ _ _ _ _ _ := True
  total _ := pure (0, false)
  tilted _ _ _ := pure (0, 0)
  top _ _ := 0
  safe _ _ _ _ _ := True
  watched _ := ()
  twist _ _ := ()
abbrev P₀ : Naming (T := toy) id := ⟨Unit, fun _ e => e, fun _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ => rfl⟩
abbrev μ₀ : PMF (Unit → ZMod 512) := PMF.pure fun _ => 1
abbrev N₀ : Counts := ⟨1, 1, 1⟩
abbrev C := Prog (Bytes ⊕ P₀.Call) (Two (fun _ => Out) P₀.Answer)
def zero : C (Bytes × Sig) := do
  let hash (y : Bytes) : C Out := call (R := Two (fun _ => Out) P₀.Answer) (.inl y)
  let k : KeyOnly.Public ← call (R := Two (fun _ => Out) P₀.Answer) (.inr (.inl ()))
  let o ← hash ((← digest hash k.pk []) ++ w1Encode 0)
  pure ([], ⟨take 48 o, 0, fun _ => false⟩)
def cont (ω : Option (ZMod 512)) : C (Bytes × Sig) := if ω = some 0 then zero else pure ([], Witness.Premises.crowded)
def A₀ : P₀.Player := fun _ => do
  call (R := Two (fun _ => Out) P₀.Answer) (.inr (.inr (0, .name ())))
  let ω : Option (ZMod 512) ← call (R := Two (fun _ => Out) P₀.Answer) (.inr (.inr (0, .other (.inl (.toss ())))))
  cont ω
abbrev host (k : Key) := hostAll (P₀.signer μ₀ N₀ () k) ⟨N₀.a, 64, 0⟩ k
def st (z : toy.Slot) : (Slots toy toy.Slot × (ℕ → Option Unit)) × List Bytes :=
  (((update (fun _ : ℕ => none) 0 (some (z, (∅ : Set Unit))), 0), update (fun _ => none) 0 (some ())), [])
theorem host_eq (k x s) : host k (.inr x) s = (fun r => (r.1.1, r.1.2, r.2)) <$> (P₀.step μ₀ N₀ () k x s.1).serve (answerAll ⟨N₀.a, 64, 0⟩ k.pub.pk) s.2 := rfl
theorem s1 (k) : host k (.inr (.inr (0, .name ()))) (((fun _ => none, 0), fun _ => none), []) = pure ((), st { team := 0 }) := by
  rw [host_eq, Naming.step, if_pos ⟨Nat.one_pos, rfl⟩]; rfl
theorem s2 (k) : host k (.inr (.inr (0, .other (.inl (.toss ()))))) (st { team := 0 }) =
    (fun ω => (some ω, st { team := 0, tossed := some ((), ω) })) <$> sample (PMF.pure 0) := by
  rw [host_eq, Naming.step, if_neg (by simp [Starts, Waits]),
    Robust.Proof.route_some (F := id) (z := ({ team := 0 }, ∅)) (by simp [st]), if_pos ⟨⟨rfl, rfl⟩, nofun⟩]
  simp only [st, update_idem]
  rfl
theorem g1 (k) : ((A₀ ()).serve (host k) (((fun _ => none, 0), fun _ => none), [])).Same (zero.serve (host k) (st { team := 0, tossed := some ((), 0) })) := by
  simp only [A₀, Common.serve_seq, Common.serve_call]
  rw [s1, pure_bind, s2, bind_map_left]
  refine (Prog.Same.sample_pure _ _).trans (.of_eq ?_)
  simp only [cont, if_true]
theorem late_one : P₀.forgery μ₀ N₀ (pure ((), 0)) A₀ = 1 := by
  refine (JointTest.Proof.pr_same (.right _ fun u => .right _ fun d => .left (g1 _) _)).trans (Design.pr_one _ fun g => ?_)
  have e (u : Rho × Mat) : fixed (V := fun _ => Out) g (zero.serve (host (u, 0)) (st { team := 0, tossed := some ((), 0) })) =
      .pure (([], ⟨take 48 (g (muOf g (Key.pub (u, 0)).pk [] ++ w1Encode 0)), 0, fun _ => false⟩), st { team := 0, tossed := some ((), 0) }) := rfl
  simp only [fixed_bind, fixed_sample, bind_true, mean_pure', e, mean_pure, fixed_accepts (fixed_call g), fixed_pure, pure_true]
  refine le_mean _ fun u _ => (ind_pos ⟨⟨⟨by simp [size, centred], ?_⟩, by simp [Common.weight]⟩, List.not_mem_nil⟩).ge
  exact congrArg (fun w => take 48 (g (_ ++ w1Encode w))) (Pingo.Witness.high_zero u.2 _).symm
open Witness.Design in
theorem r1 : P₀.early μ₀ N₀ A₀ () = sample μ₀ >>= fun e => Robust.Witness.Design.ask (T := toy) (.inl (.start e)) >>= fun _ => Robust.Witness.Design.ask (T := toy) (.inl (.toss ())) >>= fun ω =>
    Prod.fst <$> (cont ω).serve (P₀.relay μ₀ N₀) (update (fun _ => none) 0 (some (some e))) := by
  simp only [Naming.early, A₀, Common.serve_seq, Common.serve_call]
  rw [Naming.relay, if_pos ⟨Nat.one_pos, rfl⟩]
  simp only [LawfulMonad.bind_assoc, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun e => congrArg _ (funext fun _ => ?_))
  rw [Naming.relay, if_neg (by simp [Starts, Waits]), bind_map_left]
  rfl
open Witness.Design in
theorem r2 (k) : ((P₀.early μ₀ N₀ A₀ ()).serve (game (T := toy) id N₀ () k) ((fun _ => none, 0), [])).Same
    (pure (([], Witness.Premises.crowded), only (T := toy) { team := fun _ => 1, tossed := some ((), 1) } ∅ 0 [])) := by
  rw [r1, Common.serve_seq, Common.serve_sample, bind_map_left]
  refine (Prog.Same.sample_pure _ _).trans ?_
  simp only []
  rw [serve_start Nat.one_pos]
  erw [serve_allowed (T := toy) (a := id) (x := .inl (.toss ())) (z := { team := fun _ => 1 }) ⟨rfl, rfl⟩ nofun]
  refine (Prog.Same.sample_pure (1 : ZMod 512) (fun ω => (Prod.fst <$> (cont (some ω)).serve (P₀.relay μ₀ N₀) (update (fun _ => none) 0 (some (some fun _ => 1)))).serve
    (game (T := toy) id N₀ () k) (only (T := toy) { team := fun _ => 1, tossed := some ((), ω) } ∅ 0 []))).trans (.of_eq ?_)
  rw [cont, if_neg (by decide)]
  rfl
open Common.Threshold Common.Threshold.Witness in
theorem early_zero : forgery (T := toy) id N₀ (pure ((), 0)) (P₀.early μ₀ N₀ A₀) = 0 := by
  refine (JointTest.Proof.pr_same (.right _ fun u => .right _ fun d => .left (r2 _) _)).trans ?_
  rw [← World.rom_pr]
  refine Pingo.Witness.pr_zero _ (leaves_bind _ _ (leaves_all _ fun u => leaves_bind _ _ (leaves_all _ fun d => ?_)))
  rw [pure_bind]
  simp only [accepts, LawfulMonad.bind_assoc, pure_bind]
  refine leaves_bind _ _ (leaves_all _ fun _ ⟨⟨_, h⟩, _⟩ => ?_)
  simp [Common.weight, Witness.Premises.crowded] at h
/-- Control: without the clause on the toss, the claim fails. -/
theorem not_late : ¬ Late := fun h => zero_ne_one (early_zero.symm.trans (((h toy id P₀ μ₀ N₀ A₀).1 _).symm.trans late_one))
end Pingo.Robust.Witness.LateToss
