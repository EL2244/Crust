import Common.Hops.Proof.LawComp
import Moulin.Proof.Engine.TossLaw
import Moulin.Proof.Majority.Roster.FourTally
import Moulin.Proof.Majority.Roster.Hubs
import MoulinUnaided.Proof.Shared.Bridge
import MoulinUnaided.Proof.Shared.KeyCaughtWorld
import MoulinUnaided.Proof.Whole.Channels.LateFullBase
open _root_.Common Common.Hop Moulin.Engine Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Caught
open Classical Moulin.Engine.Redraw MoulinUnaided.Engine.Shared.Redraw
open _root_.Common (ofCoins Two lazy lazyT lazy_eq_map lazyT_bind lazy_map)
open _root_.Common (Layer Game Nothing)
open MoulinUnaided.Whole.Relaxed (keeping)
open Moulin.Engine.Maj (veils)
open Moulin.Engine.Bridge (served served_bind served_boxing serve_aside law_on closed fserve_bind)
open MoulinUnaided.Whole.BaseView (Can)
open Moulin.Proof.Tally (Tallies)
variable {G : Setup} {F : Face G} {α β γ δ N I Q I' Q' I'' Q'' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type}

def ending (L : Layer I R α I' R' β) (e : γ → L.σ → δ) : Layer I R γ I' R' δ :=
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, fun a s => pure (e a s)⟩
theorem ending_inner (L : Layer I R α I' R' β) (e : γ → L.σ → δ) (V : Z → Type) : (ending L e).inner V = L.inner V :=
  funext fun | .inl _ | .inr _ => rfl
theorem ending_below (L : Layer I R α I' R' α) (h : ∀ a s, L.last a s = pure a) (L' : Layer I' R' α I'' R'' β) (e : L'.σ → δ) :
    ending (L.comp L') (fun (_ : α) t => e t.2) = L.comp (ending L' fun _ => e) := by
  unfold Layer.comp
  rw [ending_inner]
  simp only [h]
  rfl
theorem ending_above {ε : Type} (L : Layer I R α I' R' β) (L' : Layer I' R' β I'' R'' γ) (e : ε → L.σ → δ) :
    ending (L.comp L') (fun a t => e a t.1) = (ending L e).comp (ending L' fun b _ => b) := by
  unfold Layer.comp
  rw [ending_inner]
  rfl
theorem chance_congr {Γ : Game I R α} {Γ' : Game I' R' β} {A A'} (h : Γ.run A = Γ'.run A') : Γ.chance A = Γ'.chance A' :=
  congrArg (fun p : Unit → _ => odds (p ())) h
theorem run_stack {I₃ Q₃ I₄ Q₄ : Type} {R₃ : Q₃ → Type} {R₄ : Q₄ → Type} (P : Layer I R α I' R' α) (h : ∀ a s, P.last a s = pure a)
    (L : Layer I' R' α I'' R'' α) (L' : Layer I'' R'' α I₃ R₃ α) (X : Layer I₃ R₃ α I₄ R₄ β) (e : L.σ → γ) (A) :
    (ending (P.comp (L.comp (L'.comp X))) fun (_ : α) t => e t.2.1).run A =
      (ending X fun b _ => b).run ((ending L' fun b _ => b).run ((ending L fun _ => e).run (P.run A))) := by
  rw [ending_below P h (L.comp (L'.comp X)) fun t => e t.1, ending_above L (L'.comp X) fun (_ : α) => e,
    ending_above L' X fun (b : γ) _ => b, composes, composes, composes]

variable (K : After F α) (n : (x : F.Q) → F.R x → N → N) (m₀ : N)
abbrev noting (last : β → K.σ × N → Bool) : After F β :=
  ⟨K.σ × N, K.Z, K.V, K.ν, (fun y => (y.1, y.2, m₀)) <$> K.init, fun x s => (fun r => (r.1, r.2, n x r.1 s.2)) <$> K.answer x s.1,
    fun v e s => (fun r => (r.1, r.2, s.2)) <$> K.enter v e s.1, fun b s => pure (last b s)⟩
theorem serve_tally (last : β → K.σ × N → Bool) (p : Prog F.Q F.R γ) (s m) :
    (p.serve (fun x m => (fun r => (r, n x r m)) <$> call x) m).serve K.answer s =
      (fun r => ((r.1, r.2.2), r.2.1)) <$> p.serve (noting K n m₀ last).answer (s, m) := by
  induction p generalizing s m with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s m)
  | ask x k ih =>
    refine Eq.trans ?_ (_root_.map_bind _ ((noting K n m₀ last).answer x (s, m)) _).symm
    refine Eq.trans ?_ (bind_map_left _ (K.answer x s) _).symm
    exact congrArg (K.answer x s >>= ·) (funext fun r => ih r.1 r.2 _)
theorem serve_forget (last : β → K.σ × N → Bool) (p : Prog F.Q F.R γ) (s m) :
    p.serve K.answer s = (fun r => (r.1, r.2.1)) <$> p.serve (noting K n m₀ last).answer (s, m) := by
  induction p generalizing s m with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s m)
  | ask x k ih =>
    refine Eq.trans ?_ (_root_.map_bind _ ((noting K n m₀ last).answer x (s, m)) _).symm
    refine Eq.trans ?_ (bind_map_left _ (K.answer x s) _).symm
    exact congrArg (K.answer x s >>= ·) (funext fun r => ih r.1 r.2 _)
theorem chance_tally (f : N → γ) (e : γ → Bool) (C : F.I → Prog F.Q F.R β) :
    (Game.on K.ν K.init K.answer fun (b : β × γ) _ => pure (e b.2)).chance (fun y => (fun r => (r.1, f r.2)) <$>
      (C y).serve (fun x m => (fun r => (r, n x r m)) <$> call x) m₀) =
    (noting K n m₀ fun _ s => e (f s.2)).ideal.chance C := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((law_on _ _ _ _ _).trans (Eq.trans ?_ (law_on _ _ _ _ C).symm))
  refine congrArg (lazy K.ν · fun _ => none) (Eq.trans (congrArg (K.init >>= ·) (funext fun y => ?_)) (bind_map_left _ K.init _).symm)
  dsimp only
  rw [← bind_pure_comp, fserve_bind, serve_tally K n m₀ fun (_ : β) s => e (f s.2), LawfulMonad.bind_assoc, bind_map_left]
  rfl
theorem chance_forget (C : F.I → Prog F.Q F.R Bool) :
    (Game.on K.ν K.init K.answer fun b _ => pure b).chance C = (noting K n m₀ fun b _ => b).ideal.chance C := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((law_on _ _ _ _ _).trans (Eq.trans ?_ (law_on _ _ _ _ C).symm))
  refine congrArg (lazy K.ν · fun _ => none) (Eq.trans (congrArg (K.init >>= ·) (funext fun y => ?_)) (bind_map_left _ K.init _).symm)
  rw [serve_forget K n m₀ (fun (b : Bool) _ => b) _ _ m₀, bind_map_left]
theorem tallies_served (τ : K.σ → N) (hK : ∀ x s, Common.Leaves (fun r => τ r.2 = n x r.1 (τ s)) (K.answer x s))
    {p : Prog (F.Q ⊕ Empty) (Two F.R Nothing) β} {s P} (h : Tallies (Tally.below n) p (τ s) P) :
    Common.Leaves (fun r => P r.1 (τ r.2)) (Bridge.served K p s) := by
  induction p generalizing s with
  | ret b => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | e
    · exact leaves_bind (hK x s) fun r e => ih r.1 (e ▸ h r.1)
    · exact e.elim

variable (ν : Naming G) (ρ : Rules G) (A : F.I × Crs ν.N → Prog (Move F) Move.Reply β)
def played : Prog K.Z K.V ((β × (Crs ν.N × Trapdoor ν.N) × World G) × K.σ) := K.init >>= fun y =>
  Bridge.served K ((Engine.Shared.simulator (α := β) ν ρ).first y.1 >>= fun z => (A z.1).serve (Engine.Shared.Bridge.simHost ν ρ) z.2) y.2
theorem served_end (p : Prog (F.Q ⊕ Empty) (Two F.R Nothing) γ) (f : γ → Prog (F.Q ⊕ Empty) (Two F.R Nothing) δ)
    (e : δ → α) (s : K.σ) : (Bridge.served K (p >>= fun z => f z >>= fun r => pure (e r)) s >>= fun r => K.last r.1 r.2) =
      Bridge.served K (p >>= f) s >>= fun r => K.last (e r.1) r.2 := by
  rw [← LawfulMonad.bind_assoc, served_bind, LawfulMonad.bind_assoc]
  rfl
attribute [local irreducible] crs trapdoors Engine.Shared.answer inIdeal in
theorem chance_played (e : β → (Crs ν.N × Trapdoor ν.N) × World G → α) :
    K.ideal.chance ((ending (Engine.Shared.simulator (α := β) ν ρ) e).run A) =
      (lazy K.ν (played K ν ρ A >>= fun r => K.last (e r.1.1 r.1.2) r.2) (fun _ => none) true).toReal := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((law_on _ _ _ _ _).trans ?_)
  refine congrArg (lazy K.ν · fun _ => none) (Eq.trans (congrArg (K.init >>= ·) (funext fun y => ?_)) (LawfulMonad.bind_assoc _ _ _).symm)
  have run : (ending (Engine.Shared.simulator (α := β) ν ρ) e).run A y.1 = Prod.fst <$> ((Engine.Shared.simulator (α := β) ν ρ).first y.1 >>= fun z =>
      (A z.1).serve (Engine.Shared.Bridge.simHost ν ρ) z.2 >>= fun r => pure (e r.1 r.2)).serve (keeps fun _ => pure ()) fun _ => none := rfl
  refine (congrArg (fun p => Prog.serve K.answer p y.2 >>= _) run).trans ?_
  refine (congrArg (· >>= _) (serve_aside (K := K) _ y.2 _)).trans ?_
  exact served_end K ((Engine.Shared.simulator (α := β) ν ρ).first y.1) (fun z => (A z.1).serve (Engine.Shared.Bridge.simHost ν ρ) z.2) (fun r => e r.1 r.2) _
theorem chance_mono {ν : (z : Z) → PMF (V z)} {p : Prog Z V β} {f g : β → Bool} (h : ∀ b, Can ν p b → f b → g b) :
    (lazy ν (p >>= fun b => pure (f b)) (fun _ => none) true).toReal ≤
      (lazy ν (p >>= fun b => pure (g b)) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [bind_pure_comp, bind_pure_comp, lazy_map, lazy_map, lazy_eq_map, PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (lazyT ν p fun _ => none).support
  · split_ifs with h1 h2
    exacts [le_rfl, absurd (h r.1 ⟨_, _, hr⟩ h1.symm).symm h2, bot_le, le_rfl]
  · rw [(PMF.apply_eq_zero_iff _ _).2 hr, ite_self, ite_self]
variable {K ν ρ} in
theorem moves_of_can {x t s r} (h : Can K.ν (Bridge.served K (Engine.Shared.Bridge.simHost ν ρ x t) s) r) :
    r.1.2.1 = t.1 ∧ Engine.Shared.Moves ρ (ν.str t.1.1) (Engine.Shared.hybrid ρ (ν.str t.1.1) (ν.keys t.1.2) ρ.nb) x t.2 r.1.2.2 := by
  obtain ⟨T, T', h⟩ := h
  rw [Engine.Shared.Bridge.simHost, served_boxing] at h
  have k : (r.1, r.2, T') ∈ (lawU 0 (Toss.up (closed K)) _ (s, T)).support :=
    Toss.lawU_upper (closed K) _ (s, T) ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, h, rfl⟩
  rw [lawU_map] at k
  obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).1 k
  rw [← show _ = r.1 from (Prod.ext_iff.1 e).1]
  exact ⟨rfl, Engine.Shared.moves_of_law hz⟩

def onHub : (x : (coordinator F).Q) → (coordinator F).R x → N → N | .inl x => n x | .inr _ => fun _ => id
def Due (S : Moulin.Engine.Task G → Crs G) (w : World G) : Prop :=
  ∃ c a κ out, AtGate w c a ∧ a.kept = some κ ∧ κ.out = some out ∧ (w.past ρ (S a.dg.1) a κ).Off
variable (l : N → List ℕ)
def Lists : Prop := (∀ β i m, Tallies (Tally.below (onHub n)) ((Engine.Shared.simulator (F := coordinator F) (α := β) ν ρ).first i) m
    fun z m' => z.2.2 = .empty ∧ m' = m) ∧
  ∀ x t m, Tallies (Tally.below (onHub n)) (Engine.Shared.Bridge.simHost (F := coordinator F) ν ρ x t) m fun _ m' => l m' = l m ∨ Due ρ (ν.str t.1.1) t.2
variable {n ν ρ l} (hG : G.Ok) (hρ : ρ.Ok) (hT : Tenth ρ) (hl : Lists n ν ρ l) (last : β → K.σ × N → Bool)
theorem hub_tally (x s) : Common.Leaves (fun r => r.2.1.2 = onHub n x r.1 s.1.2) ((coordinated (noting K n m₀ last)).answer x s) := by
  rcases x with x | _ | g
  exacts [leaves_bind (P := fun r : F.R x × K.σ × N => r.2.2 = n x r.1 s.1.2) (leaves_map _ fun _ => rfl) fun _ e => e, rfl, rfl]
variable (ν ρ) in
theorem played_last (last' : γ → K.σ × N → Bool) (A : F.I × Crs ν.N → Prog (Move (coordinator F)) Move.Reply δ) :
    played (coordinated (noting K n m₀ last)) ν ρ A = played (coordinated (noting K n m₀ last')) ν ρ A :=
  congrArg ((coordinated (noting K n m₀ last)).init >>= ·) (funext fun y => congrArg (Prog.serve · _ y.2)
    (funext fun | .inl (.inl _) | .inl (.inr none) | .inl (.inr (some _)) => rfl | .inr e => e.elim))
include hG hT hl in
theorem kept (p : Prog (Move (coordinator F)) Move.Reply γ) {t s r}
    (h : Engine.Shared.Reach ρ (ν.str t.1.1) (Engine.Shared.Redraw.mode (F := coordinator F) ρ (ν.str t.1.1) (ν.keys t.1.2) ρ.nb 0 false) t.2)
    (hs : l s.1.2 ≠ [] → Hit ρ veils (ν.str t.1.1) t.2)
    (hr : Can K.ν (Bridge.served (coordinated (noting K n m₀ last)) (p.serve (Engine.Shared.Bridge.simHost ν ρ) t) s) r) :
    l r.2.1.2 ≠ [] → Hit ρ veils (ν.str r.1.2.1.1) r.1.2.2 := by
  induction p generalizing t s with
  | ret b => cases hr.pure; exact hs
  | draw q k ih =>
    obtain ⟨T, T', hr⟩ := hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b h hs ⟨T, T', hr⟩
  | ask x k ih =>
    obtain ⟨z, hz, hr⟩ := Can.bind (served_bind _ _ _ ▸ hr)
    obtain ⟨e, m⟩ := moves_of_can (K := coordinated (noting K n m₀ last)) hz
    have m := moves_sim (u := 0) m
    have a := hz.leaves (tallies_served (coordinated (noting K n m₀ last)) (onHub n) (·.1.2) (hub_tally K m₀ last) (hl.2 x t _))
    refine ih _ (e ▸ h.step m) (fun ne => e ▸ hit_stays hG h m ?_) hr
    rcases a with a | ⟨c, a, κ, out, ha, hk, ho, off⟩
    exacts [hs (a ▸ ne), hit_of_gate hG h hT ha hk ho off]
attribute [local irreducible] crs trapdoors Engine.Shared.answer inIdeal Game.chance in
include hG hρ hT hl in
theorem listed_le (h₀ : l m₀ = []) (A : F.I × Crs ν.N → Prog (Move (coordinator F)) Move.Reply β) :
    (Game.on K.ν K.init K.answer fun (b : β × List ℕ) _ => pure (decide (b.2 ≠ []))).chance (fun y => (fun r => (r.1, l r.2)) <$>
      ((keeping F β).run ((Engine.Shared.simulator (F := coordinator F) ν ρ).run A) y).serve (fun x m => (fun r => (r, n x r m)) <$> call x) m₀) ≤
    (Game.on K.ν K.init K.answer fun b _ => pure b).chance ((keeping F Bool).run
      ((ending (Engine.Shared.simulator (F := coordinator F) (α := β) ν ρ) fun _ t => decide (Hit ρ veils (ν.str t.1.1) t.2)).run A)) := by
  rw [chance_tally K n m₀ l fun b => decide (b ≠ []), chance_forget K n m₀, ← Maj.Hub.boxed, ← Maj.Hub.boxed]
  refine (chance_played (coordinated (noting K n m₀ fun _ s => decide (l s.2 ≠ []))) ν ρ A fun b _ => b).trans_le (le_trans ?_
    (chance_played (coordinated (noting K n m₀ fun b _ => b)) ν ρ A fun _ t => decide (Hit ρ veils (ν.str t.1.1) t.2)).ge)
  rw [played_last K m₀ ν ρ _ fun (b : Bool) _ => b]
  refine chance_mono fun r hr ne => decide_eq_true ?_
  obtain ⟨y, hy, h₁⟩ := hr.bind
  obtain ⟨z, hz, h₂⟩ := Can.bind (served_bind _ _ _ ▸ h₁)
  obtain ⟨y₁, h₃, rfl⟩ := hy.map
  obtain ⟨y₂, -, rfl⟩ := h₃.map
  obtain ⟨e, e'⟩ := hz.leaves (tallies_served (coordinated (noting K n m₀ fun (b : Bool) _ => b)) (onHub n) (·.1.2) (hub_tally K m₀ _) (hl.1 β _ _))
  refine kept K m₀ hG hT hl (fun (b : Bool) _ => b) _ ?_ (fun ne => absurd ((congrArg l e').trans h₀) ne) h₂ (of_decide_eq_true ne)
  rw [e]; exact .empty hρ

open MoulinUnaided.Whole.SeedLayer (Taking pulled) in
open MoulinUnaided.Whole.KeyStore (Store) in
theorem boxed_on (D) (K : Taking F α) (k : M (Store D G)) : let K' := pulled K Store.ring k
    ending (boxedOn D K fun _ : Unit => k) (fun (b : Bool) _ => b) = Game.on K'.ν K'.init K'.answer fun b _ => pure b := rfl
open MoulinUnaided.Whole.SeedLayer (lower Taking pulled) in
open MoulinUnaided.Whole.KeyStore (Store) in
attribute [local irreducible] crs trapdoors Engine.Shared.answer inIdeal layer withTrapdoors Game.chance Layer.run in
theorem hitting_eq (D name gate) (K : Taking F α) (ρ : Rules G) (bad A) :
    let K' := pulled K Store.ring (withTrapdoors D); let E := SeedLayer.lower F (Slot G) (Store D G)
    hitting D name gate K ρ bad A = (Game.on K'.ν K'.init K'.answer fun b _ => pure b).chance ((keeping E Bool).run
      ((ending (Engine.Shared.simulator (F := coordinator E) (α := α) (naming D G) ρ) fun _ t => decide (Hit ρ bad ((naming D G).str t.1.1) t.2)).run
        ((plain D name gate ρ.nb).run A))) := by
  intro K' E
  let X := boxedOn D K fun _ : Unit => withTrapdoors D
  have a : bottom D name gate K ρ (fun _ => Hit ρ bad) (fun _ : Unit => withTrapdoors D) =
      ending ((plain D name gate ρ.nb).comp ((Engine.Shared.simulator (F := coordinator E) (naming D G) ρ).comp ((keeping E α).comp X)))
        fun _ t => decide (Hit ρ bad ((naming D G).str t.2.1.1.1) t.2.1.2) := rfl
  have b : ending (keeping E α) (fun (b : Bool) _ => b) = keeping E Bool := rfl
  have c : ending X (fun (b : Bool) _ => b) = Game.on K'.ν K'.init K'.answer fun b _ => pure b := boxed_on D K _
  have d := run_stack (plain D name gate ρ.nb) (fun _ _ => rfl) (Engine.Shared.simulator (F := coordinator E) (naming D G) ρ) (keeping E α) X
    (fun t => decide (Hit ρ bad ((naming D G).str t.1.1) t.2)) A
  rw [b, c] at d
  exact chance_congr ((congrArg (Layer.run · A) a).trans d)
end MoulinUnaided.Whole.CrsLayer.Caught
