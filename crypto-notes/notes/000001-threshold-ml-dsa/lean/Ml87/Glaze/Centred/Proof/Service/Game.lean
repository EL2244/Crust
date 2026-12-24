import Ml87.Glaze.Centred.Proof.Service.Count
-- A copy of `Glaze.Centred.Proof.Service.Game` at the constants of ML-DSA-87.
/-! # The client over the real service is the game -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist dist_pure dist_bind dist_map dist_sample dist_each closed_self via_closed pr_closed)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} (R₀ : ℕ) (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ))
  (list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK)

variable (D) in
/-- The scheme over the service. -/
abbrev remote := schemeOn (π := π) D test True True (passed R₀) (fun i _ => byService C asked i) list
/-- The moves of the adversary in this scheme. -/
def relayed : (x : Move (scheme₅ π D test)) → Prog (Move (remote D R₀ test C list)) Move.Reply x.Reply
  | .oracle z => call (Q := Move (remote D R₀ test C list)) (.oracle (.inr z))
  | .step i run y => call (Q := Move (remote D R₀ test C list)) (.step i run y)
  | .corrupt i => call (Q := Move (remote D R₀ test C list)) (.corrupt i)
  | .ideal c y => call (Q := Move (remote D R₀ test C list)) (.ideal c y)
theorem client_eq (n : Numbers) (Qr R : ℕ) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) (keys) : client R₀ C n Qr R A keys =
    aside laws₅ ((modelOn D test True True (passed R₀) (fun i _ => byService C asked i) (fun i k => if i ∈ C then k else keys i) R₀ n.Qa n.Qs Qr).game C (forgedOn (checkBy C asked) R)
      fun x => (A x).via (relayed R₀ test C _)) := rfl

variable {R₀ test C list}
/-- The log, read in the scheme on the parties' own keys. -/
def logOf (w : Log (remote D R₀ test C list)) : Log (scheme₅ π D test) :=
  ⟨(), w.events.map fun | .step i run x y notes => .step i run x y notes | .corrupt i => .corrupt i⟩
theorem corrupt_logOf (w : Log (remote D R₀ test C list)) : (logOf w).Corrupt = w.Corrupt := by
  funext i; refine propext ?_
  simp only [Log.Corrupt, logOf, List.mem_map]
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨e, h, he⟩; cases e <;> cases he; exact h
theorem started_logOf (w : Log (remote D R₀ test C list)) : (logOf w).Started = w.Started := by
  funext i run t; refine propext ?_
  simp only [Log.Started, logOf, List.mem_map]
  refine ⟨?_, fun ⟨o, n, h⟩ => ⟨o, n, _, h, rfl⟩⟩
  rintro ⟨o, n, e, h, he⟩; cases e <;> cases he; exact ⟨_, _, h⟩
theorem numbered_logOf (w : Log (remote D R₀ test C list)) : numbered (logOf w) = numbered w := by
  have e : (logOf w).events.filterMap opening = w.events.filterMap opening := by
    simp only [logOf, List.filterMap_map]
    congr 1; funext e
    rcases e with ⟨i, run, t | y, out, notes⟩ | i
    · rfl
    · cases y <;> first | rfl | cases out <;> rfl
    · rfl
  simp only [numbered_eq, corrupt_logOf, e]
theorem allows_logOf (Qa Qs Qr : ℕ) (w : Log (remote D R₀ test C list)) (i run x) :
    (modelOn D test True True _ _ _ R₀ Qa Qs Qr).allows (logOf w) i run x = (modelOn D test True True _ _ _ R₀ Qa Qs Qr).allows w i run x := by
  have u (kid) : under kid (logOf w) = under kid w := by
    simp only [under, logOf, List.filterMap_map]
    congr 2; funext e
    rcases e with ⟨i, run, t | y, out, notes⟩ | i
    · rfl
    · cases y <;> cases out <;> rfl
    · rfl
  rcases x with t | y
  · cases t <;> try rfl
    simp only [modelOn, logOf, List.countP_map]
    congr 2; funext e
    rcases e with ⟨i, run, t | y, out, notes⟩ | i
    · cases t <;> rfl
    · rfl
    · rfl
  · cases y <;> simp only [modelOn, u]
variable (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK)
/-- The state of the game, where honest parties hold the keys of the service. -/
def configOf (g : Config (remote D R₀ test C list)) : Config (scheme₅ π D test) :=
  ⟨logOf g.log, fun i => (if i ∈ C then (g.state i).1 else ((id i).2, (kem i).2), (g.state i).2), g.shared⟩
variable (C) in
/-- The corrupt parties are those of `C`, and the others hold and list the keys of the service. -/
def Holds (g : Config (scheme₅ π D test)) : Prop :=
  (∀ i, g.log.Corrupt i ↔ i ∈ C) ∧ Lists C id kem g.shared ∧ ∀ i ∉ C, (g.state i).1 = ((id i).2, (kem i).2)
variable (Qa Qs Qr : ℕ)
theorem answer_holds (x : Move (scheme₅ π D test)) (g) (h : Holds C id kem g) :
    Leaves (fun r => Holds C id kem r.2) ((modelOn D test True True _ _ _ R₀ Qa Qs Qr).answer x g) := by
  cases x with
  | oracle z => exact leaves_map (leaves_all _ fun _ => h)
  | corrupt i => simp only [Model.answer, modelOn, Model.static, false_and, if_false]; exact h
  | ideal c y =>
    simp only [Model.answer]; split
    next k =>
      refine leaves_map (leaves_mono (honest_keys_stay (C := C) y g.shared fun _ l hl => (h.1 l).1 (k l hl)) fun r e => ⟨h.1, fun l hl => ?_, h.2.2⟩)
      exact (e l hl).trans (h.2.1 l hl)
    next => exact h
  | step i run y =>
    simp only [Model.answer]; split
    next k =>
      have hi : i ∉ C := fun c => k.1 ((h.1 i).2 c)
      refine leaves_bind (P := fun _ => True) (leaves_all _ fun _ => trivial) fun u _ => ?_
      erw [step_host (u := u)]
      rw [h.2.2 i hi]
      refine leaves_bind (P := fun r => Lists C id kem r.2 ∧ r.1.2.1 = ((id i).2, (kem i).2)) (leaves_map ?_) ?_
      · exact leaves_mono (wired_late (R₀ := R₀) test C id kem hi _ run y _ h.2.1).2 fun r a => ⟨a, rfl⟩
      · rintro ⟨⟨y, s⟩, z⟩ ⟨a, b⟩
        refine ⟨fun l => ?_, a, fun l hl => ?_⟩
        · simpa [Log.Corrupt, Log.add] using h.1 l
        · by_cases e : l = i
          · subst e; simpa using b
          · simpa [e] using h.2.2 l hl
    next => exact h
theorem answer_eq (x : Move (scheme₅ π D test)) (g : Config (remote D R₀ test C list)) (h : Holds C id kem (configOf id kem g)) :
    (fun r => (r.1, configOf id kem r.2)) <$> (relayed R₀ test C list x).serve
      (fun x s => ((modelOn D test True True _ _ _ R₀ Qa Qs Qr).answer x s).via (down (late C id kem))) g =
      (modelOn D test True True _ _ _ R₀ Qa Qs Qr).answer x (configOf id kem g) := by
  cases x with
  | oracle z => simp only [relayed, serve_call, Model.answer, via_map, via_call, down, Functor.map_map]
  | corrupt i => simp only [relayed, serve_call, Model.answer, modelOn, Model.static, false_and, if_false]; rfl
  | ideal c y =>
    simp only [relayed, serve_call, Model.answer, configOf, corrupt_logOf]; split
    · simp only [via_map, via_register, Functor.map_map]
    · rfl
  | step i run y =>
    simp only [relayed, serve_call, Model.answer, configOf, corrupt_logOf, started_logOf, allows_logOf]
    split
    next k =>
      have hi : i ∉ C := fun c => k.1 (by have := (h.1 i).2 c; rwa [configOf, corrupt_logOf] at this)
      simp only [via_bind, via_sample, map_bind]
      refine congrArg _ (funext fun u => ?_)
      have a := congrArg (Prog.via (down (late (R₀ := R₀) C id kem))) (step_host (π := π) (D := D) (own := True) (binds := True) test (passed R₀)
        (use := fun i _ => byService C asked i) (list := list) g.log.Corrupt i run y u (g.state i) g.shared)
      conv at a => rhs; simp only [via_map, via_serve, via_host, via_call, down]
      rw [(wired_late test C id kem hi _ run y _ (z := g.shared) h.2.1).1] at a
      refine (congrArg (· >>= _) a).trans (Eq.trans ?_ (congrArg (· >>= _)
        (step_host test call g.log.Corrupt i run y u ((configOf id kem g).state i) g.shared)).symm)
      simp only [configOf, if_neg hi, bind_map_left, via_pure, map_pure]
      refine congrArg _ (funext fun r => ?_)
      congr 3
      funext l
      by_cases e : l = i
      · subst e; simp [hi]
      · simp [e]
    next => rfl

theorem goal_eq (R : ℕ) (a : Claimed π Γ) (g : Config (remote D R₀ test C list)) (h : Holds C id kem (configOf id kem g)) :
    (forgedOn (checkBy C asked) R a g).via (down (late C id kem)) = forgedOn (fun _ vk m s => pure (π.checks vk m s)) R a (configOf id kem g) := by
  obtain ⟨x, sigs, M, σ⟩ := a
  have e (l m s) := via_checkBy (R₀ := R₀) C id kem (l := l) (vk := (g.shared.keys l).1) (fun c => congrArg Prod.fst (h.2.1 l c)) m s
  simp only [forgedOn, via_bind, via_each, e, via_accepts', via_call, via_pure, down, configOf, numbered_logOf, started_logOf]
/-- The game after its set-up. -/
def played (n : Numbers) (Qr R : ℕ) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) : Prog (Hash₅ Γ π) (Hashes₅ Γ π) Prop :=
  let state (i) : (scheme₅ π D test).State := (((id i).2, (kem i).2), fun _ => (none, {}), {}, fun _ => none)
  (A ((), fun i => if i ∈ C then some (state i) else none)).serve (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).answer
    ⟨⟨(), C.toList.map .corrupt⟩, state, { keys i := ((id i).1, (kem i).1) }⟩ >>=
    fun r => forgedOn (fun _ vk m s => pure (π.checks vk m s)) R r.1 r.2
theorem game_eq (n : Numbers) (Qr R : ℕ) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) :
    (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).game C (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R) A = (do
      let id ← closed (each _ fun _ => π.sig.keygen); let kem ← closed (each _ fun _ => π.kem.keygen)
      played (R₀ := R₀) (C := C) id kem n Qr R A) := by
  simp only [Model.game, Model.play, bind_assoc, pure_bind, closed, via_each]; rfl
theorem remote_eq (n : Numbers) (Qr R : ℕ) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) :
    ((modelOn D test True True (passed R₀) (fun i _ => byService C asked i) (fun i k => if i ∈ C then k else ((id i).1, (kem i).1)) R₀ n.Qa n.Qs Qr).game C (forgedOn (checkBy C asked) R)
      fun x => (A x).via (relayed R₀ test C _)).via (down (late C id kem)) = (do
      let id' ← closed (each _ fun _ => π.sig.keygen); let kem' ← closed (each _ fun _ => π.kem.keygen)
      played (R₀ := R₀) (C := C) (fun i => if i ∈ C then id' i else id i) (fun i => if i ∈ C then kem' i else kem i) n Qr R A) := by
  simp only [Model.game, Model.play, bind_assoc, pure_bind, via_bind, via_each, via_closed, serve_via, via_serve]
  simp only [closed, via_each]
  refine congrArg _ (funext fun id' => congrArg _ (funext fun kem' => ?_))
  refine (serve_abs_inv (configOf id kem) (I := Holds C id kem) (answer_eq id kem _ _ _) (answer_holds id kem _ _ _)
    (f' := fun r => forgedOn (fun _ vk m s => pure (π.checks vk m s)) R r.1 r.2) 
    (f := fun r => (forgedOn (checkBy C asked) R r.1 r.2).via (down (late C id kem))) (goal_eq id kem R) _ ⟨fun i => ?_, fun l hl => ?_, fun l hl => ?_⟩).trans ?_
  · simp [configOf, logOf, Log.Corrupt]
  · simp [configOf, hl]
  · simp [configOf, hl]
  · unfold played
    congr 2
    · congr 2; funext i; by_cases h : i ∈ C <;> simp [h]
    · simp only [configOf, logOf, List.map_map]
      congr 1
      · funext i; by_cases h : i ∈ C <;> simp [h]
      · congr 1; funext i; by_cases h : i ∈ C <;> simp [h]
theorem served_of (once : ∀ (Γ : Setting) (π : Primitives) (D : Draws Γ.Δ Γ.R) test C n Qr R R₀ (A : Adversary (scheme₅ π D test) _), Once (client R₀ C n Qr R A)) : Served := by
  intro Γ π D test C n Qr R R₀ A
  have draw {β : Type} (p : Prog Empty Nil β) (f : β → Prog (Hash₅ Γ π) (Hashes₅ Γ π) Prop) :
      (Env.random laws₅).law (closed p >>= f) = (dist p).bind fun a => (Env.random laws₅).law (f a) :=
    (((closed_same p).left f).env_law _).trans (Env.law_sample_seq ..)
  rw [served_late C (once Γ π D test C n Qr R R₀ A), generated, game_eq, pr_closed, Env.Pr, ← mean_ind_true]
  simp only [dist_bind, mean_bind, client_eq, dist_aside, remote_eq, draw, dist_each]
  congr 1
  symm
  simp only [mean_comm (each _ fun _ => dist π.kem.keygen) (each _ fun _ => dist π.sig.keygen)]
  have mix (i) := mean_each_mix (fun _ => dist π.kem.keygen) (· ∈ C) fun k => mean ((Env.random laws₅).law (played (R₀ := R₀) (C := C) i k n Qr R A)) ind
  refine Eq.trans (congrArg _ (funext fun a => congrArg _ (funext fun b => by convert mix _))) ?_
  convert mean_each_mix (fun _ => dist π.sig.keygen) (· ∈ C) fun i => mean (each _ fun _ => dist π.kem.keygen) fun k =>
    mean ((Env.random laws₅).law (played (R₀ := R₀) (C := C) i k n Qr R A)) ind

end Glaze.Game.Generated.Serves
