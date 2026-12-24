import Common.Channels.Proof.Core
/-! # The open game, served by a source of streams, is the game on that source -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite Prog
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {P : Protocol τ O RO ρ} (src : Γ.Source O RO)

abbrev Opened (O : Type) (Γ : Suite ρ) := O ⊕ Γ.Handle × Γ.Input
abbrev OpenedAns (RO : O → Type) (Γ : Suite ρ) : Opened O Γ → Type := Two RO fun _ => Γ.Stream
abbrev oraL : (x : O) → Prog (Opened O Γ) (OpenedAns RO Γ) (RO x) := fun x => .ask (.inl x) .ret
abbrev openSrc : Γ.Source (Opened O Γ) (OpenedAns RO Γ) := ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
abbrev OpenS (P : Protocol τ O RO ρ) (Γ : Suite ρ) := P.onWire Γ oraL openSrc
abbrev On (P : Protocol τ O RO ρ) (src : Γ.Source O RO) := P.onWire Γ (fun x => call x) src
/-- The source as a host for the open calls. -/
def byHost : (c : Opened O Γ) → src.κ → Prog O RO (OpenedAns RO Γ c × src.κ)
  | .inl y, k => (·, k) <$> call y
  | .inr y, k => src.read y.1 y.2 k
theorem oraL_serve (p : Prog O RO β) (k : src.κ) : (p.via oraL).serve (byHost src) k = (·, k) <$> p := by
  induction p with
  | ret a => rfl
  | draw d f ih => simp only [via, Prog.serve, ih]; rfl
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem lookup_serve {Q Q' X Y σ : Type} {R : Q → Type} {R' : Q' → Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (lookup T x : Prog Q R _).serve h s = (·, s) <$> lookup T x := by
  unfold lookup; cases T x <;> rfl
def closeEv : Event (OpenS P Γ) → Event (On P src) | .step i n x o t => .step i n x o t | .corrupt i => .corrupt i
def closeLog (w : Log (OpenS P Γ)) : Log (On P src) := ⟨w.pub, w.events.map (closeEv src)⟩
def closeSh (z : (OpenS P Γ).Shared) (k : src.κ) : (On P src).Shared := (z.1, z.2.1, k)
def closed (u : Config (OpenS P Γ) × src.κ) : Config (On P src) := ⟨closeLog src u.1.log, u.1.state, closeSh src u.1.shared u.2⟩
theorem plain_close (w : Log (OpenS P Γ)) : plain (closeLog src w) = plain w := by
  simp only [plain, closeLog, List.map_map]
  congr 2; funext e; cases e <;> rfl
theorem corrupt_close (w : Log (OpenS P Γ)) : (closeLog src w).Corrupt = w.Corrupt := by
  funext i
  simp only [Log.Corrupt, closeLog, List.mem_map, eq_iff_iff]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem started_close (w : Log (OpenS P Γ)) (i n t) : (closeLog src w).Started i n t ↔ w.Started i n t := by
  simp only [Log.Started, closeLog, List.mem_map]
  exact ⟨fun ⟨o, m, e, h, c⟩ => by cases e <;> cases c; exact ⟨_, _, h⟩, fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩⟩

theorem ideal_close (bad : τ.Id → Prop) (c) (y : (OpenS P Γ).Ask) (z) (k : src.κ) :
    (fun r => (r.1.1, closeSh src r.1.2 r.2)) <$> ((OpenS P Γ).ideal bad c y z).serve (byHost src) k =
      (On P src).ideal bad c y (closeSh src z k) := by
  rcases y with y | y
  · simp only [serve_map, oraL_serve, via_self, Functor.map_map]; rfl
  · rcases y with ⟨j, x⟩ | ⟨a, j, r⟩ | ⟨n, i, j, key⟩
    · cases c with
      | none => rfl
      | some i =>
        simp only [Suite.serve, serve_map]
        split_ifs
        · rfl
        · rfl
        · simp only [serve_map, Functor.map_map]
          simp only [Prog.serve, byHost, map_eq, bind_assoc]; rfl
    · simp only [Suite.serve, serve_map, lookup_serve, Functor.map_map]; rfl
    · rfl
/-- Calls of the oracles go to the left part of the open oracles. -/
def widen : (y : O ⊕ P.Ask ⊕ Γ.Prim) → P.Wired Γ (O' := Opened O Γ) (RO' := OpenedAns RO Γ) (Two RO (Two P.Ans (Prim.Ans Γ)) y)
  | .inl y => .ask (.inl (.inl y)) .ret
  | .inr y => .ask (.inr y) .ret
theorem code_widen (p : Γ.Code β) : (P.code Γ (RO' := RO) p).via widen = P.code Γ p := by
  rw [Protocol.code, via_via]; rfl
theorem step_widen (i n x c s) : (OpenS P Γ).step i n x c s = ((On P src).step i n x c s).via widen := by
  have e (ok e) : (fun y t => (P.inStep Γ (fun x => call x) ok e y t).via widen) = P.inStep Γ oraL ok e := by
    funext y t; rcases y with (y | y) | y <;> rfl
  simp only [via_bind, code_widen, via_serve, e, via_pure]
theorem link_close (bad : τ.Id → Prop) (i) (p : P.Wired Γ (RO' := RO) β) (z) (k : src.κ) :
    (fun r => (r.1.1, closeSh src r.1.2 r.2)) <$> ((p.via widen).serve ((OpenS P Γ).link bad i) z).serve (byHost src) k =
      p.serve ((On P src).link bad i) (closeSh src z k) := by
  rw [serve_via, serve_serve_pair, Functor.map_map]
  refine serve_abs (fun u : _ × src.κ => closeSh src u.1 u.2) (fun x u => ?_) p (z, k)
  rcases x with x | x
  · rfl
  · refine Eq.trans ?_ (ideal_close src bad (some i) x u.1 u.2)
    rw [Functor.map_map]
    exact congrArg (fun p => _ <$> Prog.serve (byHost src) p u.2) (bind_pure ((OpenS P Γ).ideal bad (some i) x u.1))
theorem ite_close {γ : Type} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} (e : c ↔ c') {f : β × src.κ → γ}
    {p q : Prog (Opened O Γ) (OpenedAns RO Γ) β} {p' q' : Prog O RO γ} {k : src.κ}
    (h : f <$> p.serve (byHost src) k = p') (h' : f <$> q.serve (byHost src) k = q') :
    f <$> (if c then p else q).serve (byHost src) k = if c' then p' else q' := by
  by_cases a : c
  · rw [if_pos a, if_pos (e.1 a), h]
  · rw [if_neg a, if_neg (mt e.2 a), h']
variable (M : Model P.onBoard)
section
variable {O' : Type} {RO' : O' → Type} {ora : (x : O) → Prog O' RO' (RO x)} {src : Γ.Source O' RO'}
  (g : Config (P.onWire Γ ora src))
theorem carry_step (i n x) : (carry (.step i n x)).serve (wired M).answer g =
    (wired (ora := ora) (src := src) M).answer (.step i n x) g :=
  bind_pure ((wired (ora := ora) (src := src) M).answer (.step i n x) g)
theorem carry_ideal (c x) : (carry (.ideal c x)).serve (wired M).answer g =
    (wired (ora := ora) (src := src) M).answer (.ideal c x) g :=
  bind_pure ((wired (ora := ora) (src := src) M).answer (.ideal c x) g)
end
theorem move_close (x : Move (Real P Γ)) (g : Config (OpenS P Γ)) (k : src.κ) :
    (fun r => (r.1.1, closed src (r.1.2, r.2))) <$> ((carry x).serve (wired M).answer g).serve (byHost src) k =
      (carry x).serve (wired M).answer (closed src (g, k)) := by
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, x⟩
  · rfl
  · have l := fun c => link_close src g.log.Corrupt i ((On P src).step i n x c (g.state i)) g.shared k
    rw [carry_step, carry_step, Model.answer, Model.answer]
    refine ite_close src (by simp only [wired, closed, plain_close, corrupt_close, started_close]) ?_ rfl
    rw [serve_seq, serve_sample, bind_map_left, map_bind]
    refine congrArg (sample P.coins >>= ·) (funext fun c => ?_)
    rw [step_widen src, serve_seq, map_bind]
    simp only [closed, corrupt_close]
    rw [← l, bind_map_left]
    rfl
  · rfl
  · have l := ideal_close src g.log.Corrupt c x g.shared k
    rw [carry_ideal, carry_ideal, Model.answer, Model.answer]
    refine ite_close src (by simp only [closed, corrupt_close]) ?_ rfl
    rw [serve_map, Functor.map_map]
    show _ = _ <$> (On P src).ideal (closeLog src g.log).Corrupt c x (closeSh src g.shared k)
    rw [corrupt_close, ← l, Functor.map_map]
    rfl
theorem open_src (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) :
    Prod.fst <$> (openGame M C win A).serve (byHost src) src.init =
      (wired (ora := fun x => call x) (src := src) M).game C win.onWire fun w => (A w).via carry := by
  have key (w g k) := serve_abs (closed src) (h := fun x (u : _ × src.κ) => (fun r => (r.1.1, r.1.2, r.2)) <$>
    ((carry x).serve (wired M).answer u.1).serve (byHost src) u.2) (h' := fun x g => (carry x).serve (wired M).answer g)
    (fun x u => by rw [Functor.map_map]; exact move_close src M x u.1 u.2) (A w) (g, k)
  show Prod.fst <$> Prog.serve (byHost src) (((_ <$> P.setup.via oraL) >>= _) >>= _) _ = ((_ <$> P.setup.via call) >>= _) >>= _
  rw [via_self, bind_map_left, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, serve_seq, oraL_serve, bind_map_left, map_bind]
  refine congrArg (P.setup >>= ·) (funext fun r => ?_)
  have := fun w => key w
    ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ src.init
  rw [show closed src (⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩, src.init) =
    ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, src.init⟩ by
      simp only [closed, closeLog, closeSh, List.map_map]; rfl] at this
  rw [serve_seq]
  dsimp only
  rw [serve_via, serve_via]
  refine Eq.trans ?_ (congrArg (· >>= fun x => win.onWire x.1 x.2) (this _))
  rw [serve_serve_pair, bind_map_left, bind_map_left, map_bind]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  show Prod.fst <$> Prog.serve (byHost src) ((win u.1 (plain u.2.1.log)).via oraL) u.2.2 =
    (win u.1 (plain (closeLog src u.2.1.log))).via call
  rw [oraL_serve, via_self, plain_close, Functor.map_map, id_map']
theorem carry_self (x : Move (Real P Γ)) (g) : (carry x).serve (wired M).answer g = (wired M).answer x g := by
  rcases x with x | _ | i | _
  · rfl
  · exact carry_step M g ..
  · simp only [carry, serve_pure, Model.answer, wired, false_and, if_false]
  · exact carry_ideal M g ..
theorem glueKeys (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) : GlueKeys M E C win A := by
  have h (D : Prog (Opened O Γ) (OpenedAns RO Γ) Prop) :
      (toPrf D).serve (underKeys Γ.F) (fun _ => none) = D.serve (byHost Γ.keyed) (Γ.keyed : Γ.Source O RO).init := by
    rw [toPrf, serve_via]
    refine congrArg (fun h => D.serve h _) (funext fun y => funext fun T => ?_)
    rcases y with y | y
    · rfl
    · exact bind_pure (byHost Γ.keyed (.inr y) T)
  rw [GlueKeys]
  refine Eq.trans ?_ (congrArg E.Pr ((congrArg (Prod.fst <$> ·) (h _)).trans (open_src Γ.keyed M C win A))).symm
  simp only [Model.adv, Model.game, Model.play, serve_via, carry_self]
end Common.Channels
