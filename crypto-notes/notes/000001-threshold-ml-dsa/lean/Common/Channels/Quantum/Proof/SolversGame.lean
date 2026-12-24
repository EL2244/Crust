import Common.Channels.Quantum.Statement.Solvers
import Common.Tools.Prog
import Common.Tools.Same
/-! # The game that fills the table of `G` is the game that calls `G` as a private oracle -/
noncomputable section
namespace Common.Channels.Quantum.Hashing
open Classical Finset Function Common.Threshold Suite Prog
variable {τ : Types} [LinearOrder τ.Id] {O O' α β : Type} {RO : O → Type} {RO' : O' → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ} (ora : (x : O) → Prog O' RO' (RO x)) (src : Γ.Source O' RO')

abbrev GTab (Γ : Suite ρ) := ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com
abbrev own : (c : O' ⊕ ρ.Cx × τ.Id × Γ.Rnd) → GTab Γ → Prog O' RO' (Two RO' (fun _ => Γ.Com) c × GTab Γ) := keeps fun _ => unif Γ.Com
theorem own_up (p : Prog O' RO' β) (T : GTab Γ) : (up p).serve own T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem own_pre {γ δ : Type} (p : Prog O' RO' β) (f : β → γ) (K : γ → Hashed RO' Γ δ) (T : GTab Γ) :
    Prod.fst <$> (f <$> up p >>= K).serve own T = p >>= fun a => Prod.fst <$> (K (f a)).serve own T := by
  rw [serve_seq, serve_map, own_up, Functor.map_map, bind_map_left, _root_.map_bind]
theorem own_look (x : ρ.Cx × τ.Id × Γ.Rnd) (T : GTab Γ) : own (RO' := RO') (.inr x) T = lookup T x := by
  simp only [own, keeps, lookup]
  cases T x with
  | some v => rfl
  | none => congr
/-- The resources with the table `T`. -/
def withG (z : (P.onWire Γ ora src).Shared) (T : GTab Γ) : (P.onWire Γ ora src).Shared := (z.1, { z.2.1 with G := T }, z.2.2)
theorem resource_own (bad c) (x : P.Ask ⊕ Γ.Prim) (z : (P.onWire Γ ora src).Shared) (T : GTab Γ) :
    (fun r => (r.1.1, withG ora src r.1.2 r.2)) <$> (resource ora src bad c x z).serve own T =
      (P.onWire Γ ora src).ideal bad c x (withG ora src z T) := by
  rcases x with y | ⟨j, x⟩ | ⟨a, j, r⟩ | ⟨n, i, j, k⟩
  · simp only [resource, own_up, Functor.map_map]; rfl
  · simp only [resource, own_up, Functor.map_map, Suite.serve, withG]
    cases c with
    | none => rfl
    | some i => dsimp only; split_ifs <;> first | rfl | (simp only [Functor.map_map])
  · show _ <$> (own (.inr (a, j, r)) T >>= _) = _
    rw [own_look]
    simp only [Suite.serve, Functor.map_map, map_bind, withG, ← bind_pure_comp, LawfulMonad.bind_assoc]
    rfl
  · rfl
def joined (g : Config (P.onWire Γ ora src)) (T : GTab Γ) : Config (P.onWire Γ ora src) := { g with shared := withG ora src g.shared T }
variable (M : Model P.onBoard)
theorem host_own (x : Move (Real P Γ)) (g : Config (P.onWire Γ ora src)) (T : GTab Γ) :
    (fun r => (r.1.1, joined ora src r.1.2 r.2)) <$> (gameHost ora src M x g).serve own T =
      (carry x).serve (wired M).answer (joined ora src g T) := by
  cases x with
  | oracle x =>
    simp only [gameHost, carry, serve_map, own_up, Functor.map_map, serve_via]
    rw [← via_self (ora x), ← serve_still]
    simp only [via_self]
    rfl
  | corrupt i => rfl
  | ideal c x =>
    show _ = (wired (ora := ora) (src := src) M).answer (.ideal c x) (joined ora src g T) >>= pure
    rw [bind_pure, gameHost, Model.answer]
    by_cases h : ∀ i ∈ c, g.log.Corrupt i
    · rw [if_pos h, if_pos (show ∀ i ∈ c, (joined ora src g T).log.Corrupt i from h)]
      erw [← resource_own ora src g.log.Corrupt c x g.shared T]
      simp only [serve_map, Functor.map_map]
      rfl
    · rw [if_neg h, if_neg (show ¬ ∀ i ∈ c, (joined ora src g T).log.Corrupt i from h)]
      rfl
  | step i n x =>
    show _ = (wired (ora := ora) (src := src) M).answer (.step i n x) (joined ora src g T) >>= pure
    rw [bind_pure, gameHost, Model.answer]
    by_cases h : ¬ g.log.Corrupt i ∧ (wired M).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t)
    swap
    · rw [if_neg h]; erw [if_neg h]; rfl
    · rw [if_pos h]; erw [if_pos h]
      refine congrArg (Prog.draw _) (funext fun c => ?_)
      have key := serve_abs (fun u : (P.onWire Γ ora src).Shared × GTab Γ => withG ora src u.1 u.2)
        (h := fun y u => (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun
          | .inl o, z => .ask (.inl o) fun r => .ret (r, z)
          | .inr y, z => resource ora src g.log.Corrupt (some i) y z :
            (y : O' ⊕ (P.onWire Γ ora src).Ask) → (P.onWire Γ ora src).Shared → Hashed RO' Γ (Two RO' (P.onWire Γ ora src).Ans y × _)) y u.1).serve own u.2)
        (h' := (P.onWire Γ ora src).link g.log.Corrupt i) (by
          rintro (o | y) u
          · rfl
          · rw [Functor.map_map]; exact resource_own ora src _ _ y u.1 u.2)
        ((P.onWire Γ ora src).step i n x c (g.state i)) (g.shared, T)
      show _ <$> Prog.serve own (Prog.serve _ _ _ >>= _) T = Prog.serve _ _ _ >>= _
      erw [← key, serve_seq, serve_serve_pair, bind_map_left, bind_map_left, _root_.map_bind]
      refine congrArg _ (funext fun a => ?_)
      show (pure _ : Prog _ _ _) = pure _
      unfold joined
      congr!
variable (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α)
theorem game_own : (wired (ora := ora) (src := src) M).game C win.onWire (fun w => (A w).via carry) =
    (gameLayer ora src M C win).run A () := by
  have key (w) (g : Config (P.onWire Γ ora src)) (T) := serve_abs (fun u : Config (P.onWire Γ ora src) × GTab Γ => joined ora src u.1 u.2)
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (gameHost ora src M x u.1).serve own u.2)
    (h' := fun x g => (carry x).serve (wired M).answer g)
    (fun x u => by rw [Functor.map_map]; exact host_own ora src M x u.1 u.2) (A w) (g, T)
  show ((_ <$> P.setup.via ora >>= _) >>= _) = Prod.fst <$> Prog.serve own (_ <$> up (_ <$> P.setup.via ora) >>= _) _
  erw [own_pre, bind_map_left, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  show Prog.serve (wired (ora := ora) (src := src) M).answer ((A _).via carry) _ >>= _ =
    Prod.fst <$> Prog.serve own (Prog.serve (gameHost ora src M) (A _) _ >>= _) _
  erw [serve_via, serve_seq, serve_serve_pair,
    ← key _ ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, src.init⟩ fun _ => none]
  erw [bind_map_left, bind_map_left, _root_.map_bind]
  congr 1
  · congr!
  funext u
  erw [own_up, Functor.map_map]
  exact (id_map _).symm
theorem real_own : (wired M).game C win.onWire A = (realLayer M C win).run A () := by
  rw [realLayer, ← game_own]
  have e : (fun (x : Move (Real P Γ)) g => (carry x).serve (wired (Γ := Γ) (ora := fun x => call x) (src := Γ.keyed) M).answer g) =
      (wired M).answer := by
    funext x g
    cases x with
    | corrupt i => simp [carry, Model.answer, wired]
    | oracle x => rfl
    | ideal c x => exact bind_pure ((wired M).answer (.ideal c x) g)
    | step i n x => exact bind_pure ((wired M).answer (.step i n x) g)
  simp only [Model.game, Model.play, serve_via, e]
theorem open_own : openGame M C win A = (openLayer M C win).run A () := game_own _ _ M C win A
end Common.Channels.Quantum.Hashing
