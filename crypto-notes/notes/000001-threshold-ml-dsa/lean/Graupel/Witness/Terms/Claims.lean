import Graupel.Witness.Terms.Keeps
import Graupel.Witness.Terms.Spec
import Graupel.Witness.RunWon
import Graupel.Witness.Bound
/-! # Graupel: the forger with unbounded time, under each layer of the reductions -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Proof Graupel.Reductions
open Graupel.Proof.Sign (Caps Public)

/-! ## The verifier on a hash that answers by g -/
section
variable {Q : Type} {R : Q → Type} {r : Rule R} {g : (z : Oracle) → z.Ans} {hash : Bytes → Prog Q R Out} {pk : PK} {msg : Bytes}
/-- The forger's signature. -/
def signature (g : (z : Oracle) → z.Ans) (pk : PK) (msg : Bytes) : Sig := (forged 0 0 g pk msg).sig
/-- A table of all oracles with the given answers of H. -/
def ofHash (h : Bytes → Out) : (z : Oracle) → z.Ans | .H y => h y | z => z.dist.support_nonempty.some
theorem keeps_digest (h : ∀ y, Keeps r (hash y) (· = g (.H y))) : Keeps r (digest hash pk msg) (· = digestOf g pk msg) :=
  (h _).bind fun _ e => by subst e; exact (h _).bind fun _ e => by subst e; exact rfl
theorem keeps_verify (h : ∀ y, Keeps r (hash y) (· = g (.H y))) (o : ∃ s, Opens pk s) :
    Keeps r (verify hash pk msg (signature g pk msg)) id :=
  Keeps.bind (P := fun x => x.1 = digestOf g pk msg ∧ x.2.1 = fun i => useHint ((signature g pk msg).h i)
      ((pk.A.app (signature g pk msg).z - scale (sampleInBall (g (.H (signature g pk msg).ct))) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i))
    ((keeps_digest h).bind fun _ e => (h _).bind fun _ e' => by subst e e'; exact ⟨rfl, rfl⟩)
    (by rintro ⟨_, _, _⟩ ⟨rfl, rfl⟩; exact (h _).bind fun _ e => by subst e; exact forged_valid (T := 0) (N := 0) o)
theorem keeps_forges {Z β γ ρ σ : Type} {V : Z → Type} (c : Sign.Code R V β γ ρ σ) {s : σ}
    (h : ∀ y, Keeps r (c.hash s y) (· = g (.H y))) (o : ∃ s, Opens pk s) :
    Keeps r (c.forges pk (some (msg, signature g pk msg)) (.start, s)) (· = true) :=
  (keeps_verify h o).bind fun _ v => (keeps_digest h).bind fun _ _ => decide_eq_true ⟨v, List.not_mem_nil⟩
end

/-! ## The layers above the ideal signer pass oracle calls on -/
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {R : Two.Up.Held.Rosters S} {L : Two.Whole.Wide.Links S} {C : Caps} {α : Type}
  (τ : (z : Sign.Top) → z.Ans E.toEngine → Prop) {ρ : Key} {t : Vec 6 Fq}
def onWide : Rule (Two.Whole.Wide.Call.Reply (C := C) (S := S)) :=
  ⟨fun x => (∃ z, x = .ora (.inl z)) ∨ ∃ e, x = .pass (.add e), fun | .ora (.inl z), y => τ z y | _, _ => True⟩
def onOp : Rule (Two.Whole.Wide.Op.Reply (C := C) (S := S)) :=
  ⟨fun x => (∃ z, x = .ora (.inl z)) ∨ ∃ e, x = .pass (.add e), fun | .ora (.inl z), y => τ z y | _, _ => True⟩
def onAsk : Rule (Two.Up.Held.Ask.Reply (S := S)) :=
  ⟨fun x => (∃ z r n, x = .sum (.ora z) r n) ∨ ∃ e, x = .add e, fun | .sum (.ora z) .., y => τ z y | _, _ => True⟩
def onSums : Rule (Two.Up.Held.Call.Reply (S := S)) :=
  ⟨fun x => (∃ z r n, x = .sum (.ora z) r n) ∨ ∃ e, x = .add e, fun | .sum (.ora z) .., y => τ z y | _, _ => True⟩
def onSign : Rule (Sign.Reply E.toEngine) := ⟨fun x => ∃ z, x = .ora z, fun | .ora z, y => τ z y | _, _ => True⟩
variable {τ} {P : α → Prop}
theorem under_control {A} (h : ∀ y : Two.Up.Given S, y.1.rho = ρ → y.1.T = t → Keeps (onWide (C := C) τ) (A y) P)
    (i) (e : i.1.rho = ρ) (e' : i.1.T = t) : Keeps (onOp τ) ((control R L C α).run A i) fun o => P o.1 :=
  Layer.keeps _ fun g => ⟨_, _, fun _ => True, h _ e e', trivial, by
    rintro _ s (⟨z, rfl⟩ | ⟨z, rfl⟩) -
    · exact ⟨.inl ⟨_, rfl⟩, fun _ u => ⟨u, trivial⟩⟩
    · refine Keeps.map ?_
      simp only [Two.Whole.Wide.answer]
      split_ifs
      exacts [⟨.inr ⟨_, rfl⟩, fun _ _ => ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩], fun _ _ u _ => u⟩
theorem under_handed {A} (h : ∀ i : Up.Table E.toEngine × _, i.1.rho = ρ → i.1.T = t → Keeps (onOp (C := C) τ) (A i) fun o => P o.1)
    (i) (e : i.1.rho = ρ) (e' : i.1.T = t) : Keeps (onAsk τ) ((toHanded R L C α).run A i) P :=
  Layer.keeps _ fun g => ⟨.inl ⟨_, _, _, rfl⟩, fun _ _ => ⟨.inl ⟨_, _, _, rfl⟩, fun _ _ => ⟨.inl ⟨_, _, _, rfl⟩, fun _ _ =>
    ⟨_, _, fun _ => True, h _ e e', trivial, by
      rintro _ s (⟨z, rfl⟩ | ⟨z, rfl⟩) -
      exacts [⟨.inl ⟨_, _, _, rfl⟩, fun _ u => ⟨u, trivial⟩⟩, ⟨.inr ⟨_, rfl⟩, fun _ _ => ⟨trivial, trivial⟩⟩], fun _ _ u _ => u⟩⟩⟩⟩
theorem under_held {A} (h : ∀ i : Two.Up.Given S, i.1.rho = ρ → i.1.T = t → Keeps (onAsk τ) (A i) P)
    (i) (e : i.rho = ρ) (e' : i.T = t) : Keeps (onSums τ) ((toHeld R α).run A i) P :=
  Layer.keeps _ fun g => ⟨.inl ⟨_, _, _, rfl⟩, fun _ _ => ⟨.inl ⟨_, _, _, rfl⟩, fun _ _ => ⟨.inl ⟨_, _, _, rfl⟩, fun _ _ _ _ =>
    ⟨_, _, fun _ => True, h _ e e', trivial, by
      rintro _ s (⟨z, _, _, rfl⟩ | ⟨z, rfl⟩) -
      exacts [⟨.inl ⟨_, _, _, rfl⟩, fun _ u => ⟨u, trivial⟩⟩, ⟨.inr ⟨_, rfl⟩, fun _ _ => ⟨trivial, trivial⟩⟩], fun _ _ u _ => u⟩⟩⟩⟩
theorem under_sign {A H} (h : ∀ i : Public E.toEngine, i.rho = ρ → i.T = t → Keeps (onSums (S := S) τ) (A i) P)
    (i) (e : i.rho = ρ) (e' : i.T = t) : Keeps (onSign τ) ((toSign R C H α).run A i) P :=
  Layer.keeps _ fun g => ⟨⟨_, rfl⟩, fun _ _ => ⟨⟨_, rfl⟩, fun _ _ => ⟨⟨_, rfl⟩, fun _ _ =>
    ⟨_, _, fun _ => True, h _ e e', trivial, by
      rintro _ s (⟨z, _, _, rfl⟩ | ⟨z, rfl⟩) -
      exacts [⟨⟨_, rfl⟩, fun _ u => ⟨u, trivial⟩⟩, ⟨trivial, trivial⟩], fun _ _ u _ => u⟩⟩⟩⟩
theorem under_sign' {A H} (h : ∀ i : Public E.toEngine, i.rho = ρ → i.T = t → Keeps (onSums (S := S) τ) (A i) P)
    (i) (e : i.rho = ρ) (e' : i.T = t) : Keeps (onSign τ) ((Release.toSign R C H α).run A i) P :=
  Layer.keeps _ fun g => ⟨⟨_, rfl⟩, fun _ _ => ⟨⟨_, rfl⟩, fun _ _ => ⟨⟨_, rfl⟩, fun _ _ =>
    ⟨_, _, fun _ => True, h _ e e', trivial, by
      rintro _ s (⟨z, _, _, rfl⟩ | ⟨z, rfl⟩) -
      exacts [⟨⟨_, rfl⟩, fun _ u => ⟨u, trivial⟩⟩, ⟨trivial, trivial⟩], fun _ _ u _ => u⟩⟩⟩⟩
end

/-! ## A layer that plays the ideal signer, with and without the record of released messages -/
section
variable {I Z γ ρ β κ σ Q' : Type} {V : Z → Type} {R' : Q' → Type} {r' : Rule R'}
  {L : Layer I (Sign.Call.Reply (β := γ) V ρ) Sign.Output Unit R' Bool} {B : I → Prog _ (Sign.Call.Reply (β := γ) V ρ) Sign.Output}
  {view : L.σ → κ × Sign.Tries β × σ} {back : κ × Sign.Tries β × σ → L.σ}
variable (r' L B view back) in
/-- The program makes oracle calls alone, the layer keeps its first state, which lists no message, and its verdict is true. -/
def Fed : Prop := ∀ g, Keeps (r'.beside g) (L.first ()) fun y => ∃ (r : Rule _) (P : _ → Prop), Keeps r (B y.1) P ∧
  (∀ x, r.may x → (∃ z, x = .ora z) ∧ Keeps (r'.beside g) (L.host x y.2) fun w => r.gets x w.1 ∧ w.2 = y.2) ∧
  (∀ a, P a → Keeps (r'.beside g) (L.last a y.2) (· = true)) ∧ back (Release.relisted (view y.2) []) = y.2
theorem Fed.run (h : Fed r' L B view back) : Keeps r' (L.run B ()) (· = true) :=
  Layer.keeps _ fun g => (h g).mono fun _ ⟨r, P, b, host, last, _⟩ =>
    ⟨r, P, (· = _), b, rfl, fun x _ m e => e ▸ (host x m).2, fun a _ p e => e ▸ last a p⟩
theorem Fed.noted (h : Fed r' L B view back) : Keeps r' ((Release.noted L view back).run B ()) (· = true) :=
  Layer.keeps _ fun g => Keeps.map ((h g).mono fun y ⟨r, P, b, host, last, same⟩ => ⟨r, P, (· = (y.2, .start)), b, rfl, by
    rintro x _ m rfl
    obtain ⟨⟨z, rfl⟩, u⟩ := host x m
    exact Keeps.map (u.mono fun _ v => ⟨v.1, Prod.ext v.2 rfl⟩), by
    rintro a _ p rfl
    exact (congrArg (fun s => Keeps _ (L.last a s) _) same).mpr (last a p)⟩)
end

/-! ## The layers that hold the key, for each program that asks H alone and returns the forger's signature -/
section
variable {E : Two.Sign.Engine} {C : Caps} {g : (z : Oracle) → z.Ans} {msg : Bytes}
/-- H answers by g, and the matrix at ρ is A. -/
def fixes (g : (z : Oracle) → z.Ans) (ρ : Key) (A : Mat) : (z : Sign.Top) → z.Ans E.toEngine → Prop
  | .inl (.inl (.inl (.h y))), o => o = g (.H y)
  | .inr (.a ρ'), a => ρ' = ρ → a = A
  | _, _ => True
def onMid (g : (z : Oracle) → z.Ans) : Rule Sign.MidReply :=
  ⟨fun x => ∃ z, x = .ora z, fun | .ora (.inl (.inl (.h y))), o => o = g (.H y) | _, _ => True⟩
def onInner (g : (z : Oracle) → z.Ans) : Rule Sign.InReply :=
  ⟨fun x => ∃ z, x = .ora z, fun | .ora (.inl (.h y)), o => o = g (.H y) | _, _ => True⟩
def onLock (g : (z : Oracle) → z.Ans) : Rule (Lock.Call.Reply (Sign.setup C E.toEngine)) :=
  ⟨fun x => ∃ z, x = .oracle z, fun | .oracle (.inl (.h y)), o => o = g (.H y) | _, _ => True⟩
/-- The result is the forger's signature under the key with ρ, A and t. -/
abbrev Gives (g : (z : Oracle) → z.Ans) (msg : Bytes) (ρ : Key) (A : Mat) (t : Vec 6 Fq) (o : Sign.Output) : Prop :=
  o = some (msg, signature g ⟨ρ, A, high t⟩ msg)
theorem holder_opens {ρ A k} (m : k ∈ (Two.Sign.holder E ρ A).support) : k.pk = ⟨ρ, A, high k.T⟩ ∧ ∃ s, Opens k.pk s := by
  obtain ⟨s, hs, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  exact ⟨rfl, _, opens_key _ _ hs⟩
theorem holders_opens {k} (m : k ∈ (Two.Sign.holders E).support) :
    k.pk = ⟨k.pk.rho, k.pk.A, high k.T⟩ ∧ ∃ s, Opens k.pk s := by
  obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  have h := holder_opens m
  exact ⟨by rw [h.1], h.2⟩
theorem all_beside {Q Z : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (x) : ((Rule.free (R := R)).beside g).may x := by
  rcases x with _ | _ <;> trivial
theorem under_tabled {B} (hB : ∀ g A (i : Public E.toEngine), Keeps (onSign (E := E) (fixes g i.rho A)) (B i) (Gives g msg i.rho A i.T))
    {Q : Type} {R : Q → Type} (rows : Sign.Holder → Prog Q R (Sign.Rowed E.toEngine)) :
    Fed .free (tabled C E rows) B id id := fun h => by
    refine Keeps.bind keeps_sample ?_
    rintro ⟨ρ, seed, A⟩ -
    refine Keeps.bind keeps_sample fun k m => (keeps_all (all_beside h) _).bind fun r _ => ?_
    have o := holder_opens m
    refine ⟨_, _, hB (ofHash fun y => h (.inl (.inl (.inl (.h y))))) A _, ?_, ?_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      refine ⟨⟨_, rfl⟩, Keeps.map (Keeps.map ?_)⟩
      rcases z with ((z | z) | z) | z
      · cases z <;> exact ⟨trivial, fun _ u => ⟨by first | exact u | trivial, rfl⟩⟩
      · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
      · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
      · cases z
        · simp only [Sign.planted, Sign.real, Sign.Plant.read]
          split_ifs with e
          exacts [⟨fun _ => rfl, rfl⟩, ⟨trivial, fun _ _ => ⟨fun e' => (e e').elim, rfl⟩⟩]
        all_goals exact (keeps_all (all_beside h) _).mono fun _ _ => ⟨trivial, rfl⟩
    · rintro _ rfl
      refine (congrArg (fun pk => Keeps _ (Sign.Code.forges _ k.pk (some (msg, signature _ pk msg)) _) _) o.1).mp ?_
      exact keeps_forges _ (fun _ => ⟨trivial, fun _ u => u⟩) o.2
theorem under_core {B} (hB : ∀ A (i : Public E.toEngine), Keeps (onSign (E := E) (fixes g i.rho A)) (B i) (Gives g msg i.rho A i.T))
    (i : Sign.Given) : Keeps (onMid g) ((toCore E.toEngine).run B i) (Gives g msg i.1 i.2.1 i.2.2) :=
  Layer.keeps _ fun h x _ => by
    refine ⟨_, _, (· = _), hB i.2.1 _, rfl, ?_, fun _ _ u _ => u⟩
    rintro _ _ ⟨z, rfl⟩ rfl
    rcases z with ((z | z) | z) | z
    · cases z <;> exact ⟨⟨_, rfl⟩, fun _ u => ⟨u, rfl⟩⟩
    · exact ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩
    · exact ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩
    · refine Keeps.map ?_
      cases z <;> simp only [Sign.Plant.read] <;> split_ifs with e
      exacts [⟨fun _ => rfl, rfl⟩, ⟨trivial, fun _ _ => ⟨fun e' => (e e').elim, rfl⟩⟩, ⟨trivial, rfl⟩,
        ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩, ⟨trivial, rfl⟩, ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩]
theorem under_inner {B} (hB : ∀ i : Sign.Given, Keeps (onMid g) (B i) (Gives g msg i.1 i.2.1 i.2.2)) (i : Sign.Given) :
    Keeps (onInner g) (toInner.run B i) (Gives g msg i.1 i.2.1 i.2.2) :=
  Layer.keeps _ fun h => by
    refine ⟨_, _, (· = _), hB i, rfl, ?_, fun _ _ u _ => u⟩
    rintro _ _ ⟨z, rfl⟩ rfl
    rcases z with (z | z) | z
    · cases z <;> exact ⟨⟨_, rfl⟩, fun _ u => ⟨u, rfl⟩⟩
    · exact ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩
    · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
theorem under_blocks {B} (hB : ∀ g (i : Sign.Given), Keeps (onMid g) (B i) (Gives g msg i.1 i.2.1 i.2.2)) :
    Fed .free (toBlocks C E) B id id := fun h k m K _ => by
    have o := holders_opens m
    refine ⟨_, _, hB (ofHash fun y => h (.inl (.inl (.h y)))) _, ?_, ?_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      rcases z with (z | z) | z
      · cases z <;> exact ⟨trivial, fun _ u => ⟨by first | exact u | trivial, rfl⟩⟩
      · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
      · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
    · rintro _ rfl
      refine (congrArg (fun pk => Keeps _ (Sign.Code.forges _ k.pk (some (msg, signature _ pk msg)) _) _) o.1).mp ?_
      exact keeps_forges _ (fun _ => ⟨trivial, fun _ u => u⟩) o.2
theorem under_toLock {B} (hB : ∀ i : Sign.Given, Keeps (onInner g) (B i) (Gives g msg i.1 i.2.1 i.2.2)) :
    Fed (onLock g) (toLock C E) B id id := fun h k m => by
    have o := holders_opens m
    refine ⟨_, _, hB _, ?_, ?_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      rcases z with z | z
      · cases z <;> exact ⟨⟨_, rfl⟩, fun _ u => ⟨u, rfl⟩⟩
      · exact ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩
    · rintro _ rfl
      refine (congrArg (fun pk => Keeps _ (Sign.Code.forges _ k.pk (some (msg, signature _ pk msg)) _) _) o.1).mp ?_
      exact keeps_forges _ (fun _ => ⟨⟨_, rfl⟩, fun _ u => u⟩) o.2
theorem under_lock {B} (hB : ∀ g, Keeps (onLock (C := C) (E := E) g) (B ()) (· = true)) (m : Fin 5) :
    Keeps .free ((Lock.reduction (Sign.setup C E.toEngine) m).run B ()) (· = true) :=
  Layer.keeps _ fun h x _ => by
    refine ⟨_, _, (· = _), hB (ofHash fun y => h (.inl (.h y))), rfl, ?_, fun _ _ u _ => u⟩
    rintro _ _ ⟨z, rfl⟩ rfl
    rcases z with z | z
    · cases z <;> exact ⟨trivial, fun _ u => ⟨by first | exact u | trivial, rfl⟩⟩
    · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
theorem under_locked {B} (hB : ∀ g (i : Sign.Given), Keeps (onInner g) (B i) (Gives g msg i.1 i.2.1 i.2.2)) (m : Fin 5) :
    Keeps .free ((Lock.reduction (Sign.setup C E.toEngine) m).run ((toLock C E).run B) ()) (· = true) :=
  under_lock (fun g => (under_toLock (hB g)).run) m
theorem under_released {B} (hB : ∀ g (i : Sign.Given), Keeps (onInner g) (B i) (Gives g msg i.1 i.2.1 i.2.2)) (m : Fin 5) :
    Keeps .free ((Lock.reduction (Sign.setup C E.toEngine) m).run ((Release.toLock C E).run B) ()) (· = true) :=
  under_lock (fun g => (under_toLock (hB g)).noted) m
end

/-! ## The forger at the top, and the two outer reductions -/
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {msg : Bytes}
/-- Calls of H alone, which g answers. -/
def onMoves (g : (z : Oracle) → z.Ans) : Rule (Moves F T N) :=
  ⟨fun x => ∃ y, x = .oracle (.H y), fun | .oracle z, o => o = g z | _, _ => True⟩
theorem keeps_breaker (pk : PK) : Keeps (onMoves g) (breaker F T N pk msg) (· = forged T N g pk msg) :=
  ⟨⟨_, rfl⟩, fun _ e => by
    subst e; exact ⟨⟨_, rfl⟩, fun _ e => by
      subst e; exact ⟨⟨_, rfl⟩, fun _ e => by
        subst e; exact ⟨⟨_, rfl⟩, fun _ e => by subst e; exact rfl⟩⟩⟩⟩
variable (F T N msg) in
abbrev alone : Adversary F T N := fun y => breaker F T N y.1.pk msg
theorem under_wide {ρ A t} (y : Two.Up.Given (setup E T N C)) (e : y.1.rho = ρ) (e' : y.1.T = t) :
    Keeps (onWide (fixes g ρ A)) ((toWide F T N C).run (alone F T N msg) y) (Gives g msg ρ A t) :=
  Layer.keeps _ fun _ => ⟨.inl ⟨_, rfl⟩, fun _ a => ⟨.inl ⟨_, rfl⟩, fun _ _ => ⟨.inl ⟨_, rfl⟩, fun _ _ _ _ => ⟨.inr ⟨_, rfl⟩, fun _ _ =>
    ⟨_, _, fun _ => True, keeps_breaker _, trivial, by
      rintro _ s ⟨y, rfl⟩ -
      exact ⟨.inl ⟨_, rfl⟩, fun _ u => ⟨u, trivial⟩⟩, by
      rintro _ _ rfl -
      subst e e'
      obtain rfl := a rfl
      exact if_pos (by simp [forged, weight])⟩⟩⟩⟩⟩
theorem under_central (g A) (i : Public engine.toEngine) :
    Keeps (onSign (fixes g i.rho A)) (central F T N C (alone F T N msg) i) (Gives g msg i.rho A i.T) :=
  under_sign (under_held (under_handed (under_control under_wide))) i rfl rfl
theorem under_tableless (g) (i : Sign.Given) :
    Keeps (onMid g) (tableless F T N C (alone F T N msg) i) (Gives g msg i.1 i.2.1 i.2.2) := under_core (under_central g) i
theorem under_fresh (g) (i : Sign.Given) :
    Keeps (onInner g) (freshBlocks F T N C (alone F T N msg) i) (Gives g msg i.1 i.2.1 i.2.2) := under_inner (under_tableless g) i
theorem under_prf (few : #C < T) : Keeps .free ((toPrf F T N .opened C).run (alone F T N msg) ()) (· = true) :=
  Layer.keeps _ fun h => by
    have ask (z : Oracle) : Keeps ((Rule.free (R := PrfCall.Ans)).beside h) (call (R := Two PrfCall.Ans Oracle.Ans) (Sum.inr z)) (· = h z) :=
      ⟨trivial, fun _ u => u⟩
    refine Keeps.map (Keeps.map (((sure_deal (F := F) (T := T) (N := N)).keeps ask).mono ?_))
    rintro _ ⟨D, rfl, o⟩
    refine ⟨_, _, (· = _), keeps_breaker (g := h) _, rfl, ?_, ?_⟩
    · rintro _ _ ⟨y, rfl⟩ rfl
      exact ⟨trivial, fun _ u => ⟨u, rfl⟩⟩
    · rintro _ _ rfl rfl
      exact Keeps.map (((sure_wins (shape_start D) few o (fun _ _ _ _ _ => id) nofun).keeps ask).mono fun _ => decide_eq_true)
theorem under_collision : Keeps .free ((toCollision F T N C).run (alone F T N msg) ()) (· = none) :=
  Layer.keeps _ fun h => Keeps.map ((keeps_all (all_beside h) _).mono fun _ _ => by
    refine ⟨_, _, (· = _), keeps_breaker (g := fun z => h (.inl z)) _, rfl, ?_, by rintro _ _ - rfl; exact rfl⟩
    rintro _ _ ⟨y, rfl⟩ rfl
    exact ⟨trivial, fun _ u => ⟨u, rfl⟩⟩)

/-! ## The claims -/
theorem advantage_zero {Q : Type} {R : Q → Type} {Γ : Bool → Game Unit R Bool} (last : ∀ x b s, (Γ x).last b s = .ret b)
    {D : Prog Q R Bool} (h : Keeps .free D (· = true)) : advantage Γ D = 0 := by
  rw [advantage, chance_true _ (last _) h, chance_true _ (last _) h, sub_self, abs_zero]
theorem opening_zero : advOpening F T N C (alone F T N msg) = 0 :=
  advantage_zero (fun _ _ _ => rfl) (under_tabled under_central _).run
theorem circular_zero : advCircular F T N C (alone F T N msg) = 0 :=
  advantage_zero (fun _ _ _ => rfl) (under_tabled under_central _).run
theorem generator_zero : advGenerator F T N C (alone F T N msg) = 0 :=
  advantage_zero (fun _ _ _ => rfl) (under_blocks under_tableless).run
theorem lockLwe_zero {D} (h : Keeps .free D (· = true)) : advantage lockLwe D = 0 := advantage_zero (fun _ _ _ => rfl) h
set_option exponentiation.threshold 400 in
theorem lock_zero : advLock F T N C (alone F T N msg) = 0 := by
  have f (g i) := under_fresh (F := F) (T := T) (N := N) (C := C) (msg := msg) g i
  unfold advLock
  generalize freshBlocks F T N C (alone F T N msg) = B at f ⊢
  exact sum_eq_zero fun m _ => lockLwe_zero (@under_locked engine caps msg B f m)
theorem silent : Silent := fun _ _ _ _ _ _ few => ⟨advantage_zero (by rintro (_ | _) _ _ <;> rfl) (under_prf few),
  odds_zero (Keeps.map (under_collision.mono (by rintro _ rfl; simp))), opening_zero, circular_zero, generator_zero, lock_zero⟩
theorem released_central (g A) (i : Public engine.toEngine) :
    Keeps (onSign (fixes g i.rho A)) (Release.central F T N C (alone F T N msg) i) (Gives g msg i.rho A i.T) :=
  under_sign' (under_held (under_handed (under_control under_wide))) i rfl rfl
theorem released_tableless (g) (i : Sign.Given) :
    Keeps (onMid g) (Release.tableless F T N C (alone F T N msg) i) (Gives g msg i.1 i.2.1 i.2.2) := under_core (released_central g) i
set_option exponentiation.threshold 400 in
theorem released_lock : Release.advLock F T N C (alone F T N msg) = 0 := by
  have f (g i) : Keeps (onInner g) (Release.freshBlocks F T N C (alone F T N msg) i) (Gives g msg i.1 i.2.1 i.2.2) :=
    under_inner (released_tableless g) i
  unfold Release.advLock
  generalize Release.freshBlocks F T N C (alone F T N msg) = B at f ⊢
  exact sum_eq_zero fun m _ => lockLwe_zero (@under_released engine caps msg B f m)
theorem released_wins (few : #C < T) (D : Dealt) (o : ∃ s, Opens D.table.pk s) :
    Sure g (Release.goal F T N [] (forged T N g D.table.pk msg) (D.start F C)) id := by
  have h := sure_map.1 (sure_wins (F := F) (N := N) (g := g) (msg := msg) (shape_start D) few o (fun _ _ _ _ _ => id) nofun)
  refine sure_map.2 (h.mono fun _ u => ⟨u.1, fun y z k l t => u.2 y.1 k l ?_⟩)
  obtain ⟨r, a, enough, all, exact⟩ := t
  have less {c} (v : Release.Released F T N [] (D.start F C : Conf F T N).log y z c r) : False := let ⟨_, _, _, m⟩ := v; nomatch m
  exact ⟨r, a, enough.trans (card_le_card fun c m => mem_filter.2 ⟨(mem_filter.1 m).1, .inr ((mem_filter.1 m).2.resolve_left less)⟩),
    fun c m good => (less (all c m good)).elim, exact⟩
theorem released_prf (few : #C < T) : Keeps .free ((Release.toPrf F T N C).run (alone F T N msg) ()) (· = true) :=
  Layer.keeps _ fun h => by
    have ask (z : Oracle) : Keeps ((Rule.free (R := PrfCall.Ans)).beside h) (call (R := Two PrfCall.Ans Oracle.Ans) (Sum.inr z)) (· = h z) :=
      ⟨trivial, fun _ u => u⟩
    refine Keeps.map (Keeps.map (Keeps.map (((sure_deal (F := F) (T := T) (N := N)).keeps ask).mono ?_)))
    rintro _ ⟨D, rfl, o⟩
    refine ⟨_, _, (· = _), keeps_breaker (g := h) _, rfl, ?_, ?_⟩
    · rintro _ _ ⟨y, rfl⟩ rfl
      exact ⟨trivial, fun _ u => ⟨u, rfl⟩⟩
    · rintro _ _ rfl rfl
      exact Keeps.map (((released_wins few D o).keeps ask).mono fun _ => decide_eq_true)
theorem silentAtRelease : SilentAtRelease := fun _ F T N C msg few =>
  ⟨advantage_zero (by rintro (_ | _) _ _ <;> rfl) (released_prf few), by
    have a : Release.advOpening F T N C (alone F T N msg) = 0 := advantage_zero (fun _ _ _ => rfl) (under_tabled released_central _).noted
    have b : Release.advCircular F T N C (alone F T N msg) = 0 := advantage_zero (fun _ _ _ => rfl) (under_tabled released_central _).noted
    have c : Release.advGenerator F T N C (alone F T N msg) = 0 := advantage_zero (fun _ _ _ => rfl) (under_blocks released_tableless).noted
    rw [Release.machinery, a, b, c, released_lock]; simp⟩
theorem keyTermNeeded : KeyTermNeeded := fun claim => by
  let E : Evaluator :=
    { Block := Unit, eval := 0, passes := fun _ => False, ctNonce := 0, ctValue := 0, ctReject := 0,
      scaled := fun k m x => ⌊(2 : ℝ) ^ k * (m * (x.val / Q))⌋, scaled_near := fun k m x => ⟨0, by
        rw [Int.cast_zero, add_zero, abs_sub_comm, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
        linarith [Int.fract_lt_one ((2 : ℝ) ^ k * (m * (x.val / Q)))]⟩ }
  have right : E.Correct 0 := by
    have none : {κ | ¬ E.Right κ} = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
      h ⟨fun _ _ p => p.elim, fun _ _ _ _ p => p.elim, fun _ _ _ _ _ _ p => p.elim⟩
    rw [Evaluator.Correct, none]; simp
  let F : Primitives E := ⟨fun _ => 0, fun _ x => x.dist.support_nonempty.some⟩
  obtain ⟨few, one⟩ := won E F 1 1 ∅ [] (by simp)
  obtain ⟨a, b, c, d, e, f⟩ := silent E F 1 1 ∅ [] (by simp)
  have h := claim E F 1 1 ∅ 0 _ 4 0 le_rfl (by norm_num) (by simp) le_rfl right few
  rw [one, a, b, c, d, e, f] at h
  have up := (Sizes.rising (calls 4 0) (calls (2 ^ 84) (2 ^ 64)) 0 0 0 0 0 0 0 0 (by norm_num [calls]) le_rfl le_rfl le_rfl
    (by norm_num [calls]) le_rfl le_rfl le_rfl le_rfl).1
  have small : (2 : ℝ) ^ (-136.4 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  simp only [add_zero] at h
  exact absurd (h.trans (up.trans Sizes.floor.1)) small.not_ge
end Graupel.Control
