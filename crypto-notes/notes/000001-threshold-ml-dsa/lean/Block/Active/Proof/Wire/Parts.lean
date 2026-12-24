import Block.Active.Proof.Wire.PartsToss
import Block.Active.Proof.Wire.PartsFair
import Common.Tools.Prog
/-! # The game and the compiler by parts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Function
open MoulinBlock.Engine (Rest)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} {Q : Type} {R : Q → Type}

/-- The program with its outer calls answered by `g`. -/
def folded {σ : Type} (g : (x : Q) → σ → PMF (R x × σ)) : (y : Q ⊕ Parts.Call Γ.tables) → σ →
    Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) (Two R (Parts.Call.Ans _) y × σ)
  | .inl y, s => sample (g y s)
  | .inr c, s => (·, s) <$> call c
theorem law_folded {σ T : Type} (g : (x : Q) → σ → PMF (R x × σ)) (h : (c : Parts.Call Γ.tables) → T → PMF (c.Ans × T))
    (p : WithTables Γ R β) (t : T) (s : σ) :
    lawWith g (Prod.fst <$> p.serve (keeping h) t) s = (lawWith h (p.serve (folded g) s) t).map Prod.fst := by
  refine ext_mean fun F => ?_
  rw [lawWith_map, mean_map, mean_map]
  induction p generalizing t s with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]
  | draw μ k ih => simp only [Prog.serve, lawWith, mean_bind, ih]
  | ask y k ih =>
    show mean (lawWith g (keeping h y t >>= _) s) _ = mean (lawWith h (folded g y s >>= _) t) _
    rw [lawWith_seq, lawWith_seq, mean_bind, mean_bind]
    simp only [ih]
    cases y <;> simp only [keeping, folded, lawWith_map, lawWith_call, lawWith_sample, mean_map]
abbrev wholly (p : WithTables Γ R β) (T : Parts.Wholes Γ.tables) : Prog Q R (β × Parts.Wholes Γ.tables) := p.serve (keeping Parts.atOnce) T
theorem parted_same (p : WithTables Γ R β) : (parted p).Same (Prod.fst <$> wholly p fun _ => none) := fun _ g s => by
  rw [parted, law_folded, law_folded, Parts.claim _ _ _ (fair_tables Γ)]
theorem wholly_outside (p : Prog Q R β) (T) : (toBase (Γ := Γ) p).serve (keeping Parts.atOnce) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem wholly_inside (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) β) (T) :
    (wholly (R := R) (toTables p) T).Same (sample (lawWith Parts.atOnce p T)) := fun _ g s => by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map (·, s) (a, T)).symm
  | draw μ k ih => rw [lawWith_sample, lawWith, PMF.map_bind]; exact congrArg (PMF.bind μ) (funext fun b => ih b T)
  | ask c k ih => rw [lawWith_sample, lawWith, PMF.map_bind]; exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)
theorem inside_law {γ : Type} {p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) β} {T} {f : β × Parts.Wholes Γ.tables → γ} {μ : PMF γ}
    (h : ∀ F, mean (lawWith Parts.atOnce p T) (fun y => F (f y)) = mean μ F) :
    (f <$> wholly (R := R) (toTables p) T).Same (sample μ) := ((wholly_inside p T).map f).trans fun _ g s => by
  rw [lawWith_map, lawWith_sample, lawWith_sample, PMF.map_comp]
  exact ext_mean fun F => by rw [mean_map, mean_map]; exact h fun y => F (y, s)
theorem two_maps {γ δ ε : Type} (μ : PMF γ) (g : γ → δ) (g' : γ → ε) {f : δ → Prog Q R β} {f' : ε → Prog Q R β}
    (h : ∀ a, f (g a) = f' (g' a)) : (Prog.draw (μ.map g) f).Same (Prog.draw (μ.map g') f') :=
  (Prog.Same.sample_map μ g f).trans (.trans (.of_eq (congrArg (Prog.draw μ) (funext h))) (Prog.Same.sample_map μ g' f').symm)

section
variable {S : Type} {φ : S → Parts.Wholes Γ.tables → S}
  {HP : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → S → WithTables Γ R (Asked F Γ x × S)}
  {H : (x : Op F ⊕ Prim Γ) → S → Prog Q R (Two (Op.Ans F) (Prim.Ans Γ) x × S)}
  (h1 : ∀ x z T, ((fun r => (r.1.1, φ r.1.2 r.2)) <$> wholly (HP (.inl x) z) T).Same (H x (φ z T)))
  (h2 : ∀ y z, HP (.inr y) z = .ask (.inr (.part y.1 y.2)) fun b => .ret (b, z))
  (h3 : ∀ s m z, HP (.inl (.inr (.toss (.G (.toss s m))))) z = .ask (.inr (.whole (.inl (s, m)))) fun b => .ret (b, z))
  (h4 : ∀ m z, HP (.inl (.inr (.toss (.G (.crs m))))) z = .ask (.inr (.whole (.inr m))) fun b => .ret (b, z))
include h1 in
theorem glue_code (q : Code F Γ β) (z T) : ((fun r => (r.1.1, φ r.1.2 r.2)) <$>
    wholly ((q.via fun y => .ask (.inl y) .ret).serve HP z) T).Same (q.serve H (φ z T)) := by
  induction q generalizing z T with
  | ret a => exact .refl _
  | draw μ k ih => exact Prog.Same.sample_right μ fun b _ => ih b z T
  | ask x k ih =>
    show (_ <$> wholly (HP (.inl x) z >>= _) T).Same (H x (φ z T) >>= _)
    rw [wholly, serve_seq, _root_.map_bind]
    refine .trans (.right _ fun r => ih r.1.1 r.1.2 r.2) (.trans (.of_eq ?_) ((h1 x z T).left _))
    rw [bind_map_left]
include h1 h2 h3 h4 in
theorem glue (L : Limits) (W) (g)
    (g1 : ∀ m, g (.inl m) = call m)
    (g2 : ∀ p i, g (.inr ⟨.inl p, i⟩) = ((entries G).e · i) <$> (call (Move.G (.toss p.1 p.2)) : Prog (Move F Γ) Move.Reply _))
    (g3 : ∀ m i, g (.inr ⟨.inr m, i⟩) = (elements.e · i) <$> (call (Move.G (.crs m)) : Prog (Move F Γ) Move.Reply _))
    (p : Prog (Move F Γ ⊕ Small Γ) (Two Move.Reply Small.Ans) β) (w z T) :
    ((fun r => (r.1.1, φ r.1.2 r.2)) <$> wholly ((p.serve (wiring L W) w).serve HP z) T).Same
      (((p.via g).serve (wire L W) w).serve H (φ z T)) := by
  induction p generalizing w z T with
  | ret a => exact .refl _
  | draw μ k ih => exact Prog.Same.sample_right μ fun b _ => ih b w z T
  | ask x k ih =>
    show (_ <$> wholly ((wiring L W x w >>= _).serve HP z) T).Same (((g x >>= _).serve (wire L W) w).serve H (φ z T))
    rw [wholly, serve_seq, serve_seq, serve_seq, serve_seq, _root_.map_bind]
    suffices h : ((fun r => (r.1.1, φ r.1.2 r.2)) <$> wholly ((wiring L W x w).serve HP z) T).Same
        (((g x).serve (wire L W) w).serve H (φ z T)) from
      .trans (.right _ fun r => ih r.1.1.1 r.1.1.2 r.1.2 r.2) (.trans (.of_eq (by rw [bind_map_left])) (h.left _))
    rcases x with m | ⟨p | m, i⟩
    · rw [g1, serve_call]; exact glue_code h1 _ z T
    · rw [g2, serve_map, serve_call, serve_map]
      refine .trans ?_ ((glue_code h1 (wire L W (.G (.toss p.1 p.2)) w) z T).map _)
      show (_ <$> wholly ((HP (.inr _) z).bind _) T).Same (_ <$> _ <$> wholly ((HP (.inl (.inr (.toss (.G (.toss p.1 p.2))))) z).bind _) T)
      rw [h2, h3]
      exact two_maps _ _ _ fun _ => rfl
    · rw [g3, serve_map, serve_call, serve_map]
      refine .trans ?_ ((glue_code h1 (wire L W (.G (.crs m)) w) z T).map _)
      show (_ <$> wholly ((HP (.inr _) z).bind _) T).Same (_ <$> _ <$> wholly ((HP (.inl (.inr (.toss (.G (.crs m))))) z).bind _) T)
      rw [h2, h4]
      exact two_maps _ _ _ fun _ => rfl
end

variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)
theorem steps_same (real : Bool) (x : Tosses.Call Γ.plan) (z T) : ((fun r => (r.1.1, Tosses.join r.1.2 r.2)) <$>
    wholly (R := R) (toTables (Tosses.steps _ _ real x z)) T).Same (sample (Tosses.host real x (Tosses.join z T))) :=
  inside_law (Tosses.steps_law z T real x)
theorem below_same (x : Op F ⊕ Prim Γ) (z : (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan) (T) :
    ((fun r => (r.1.1, r.1.2.1, r.1.2.2.1, Tosses.join r.1.2.2.2 r.2)) <$> wholly (belowParts ρ s K (.inl x) z) T).Same
      (below ρ s K x (z.1, z.2.1, Tosses.join z.2.2 T)) := by
  have away {x} (e : belowParts ρ s K (.inl x) z = toBase (below ρ s K x z))
      (e' : below ρ s K x (z.1, z.2.1, Tosses.join z.2.2 T) = (fun r => (r.1, r.2.1, r.2.2.1, Tosses.join r.2.2.2 T)) <$> below ρ s K x z) :
      ((fun r => (r.1.1, r.1.2.1, r.1.2.2.1, Tosses.join r.1.2.2.2 r.2)) <$> wholly (belowParts ρ s K (.inl x) z) T).Same
        (below ρ s K x (z.1, z.2.1, Tosses.join z.2.2 T)) := .of_eq (by rw [e, e', wholly, wholly_outside, Functor.map_map])
  rcases x with x | _ | _ | _ | _ | x | _
  case inr.toss =>
    refine .trans (.of_eq ?_) ((steps_same true x z.2.2 T).map fun r => (r.1, z.1, z.2.1, r.2))
    show _ <$> wholly (_ <$> _) T = _
    rw [wholly, serve_map, Functor.map_map, Functor.map_map]
  case inr.key => exact away rfl rfl
  all_goals exact away rfl (by simp only [below, primitives, via_map, Functor.map_map])
theorem tossing_same (S : Crs (naming L G).N) (x : Tosses.Call Γ.plan) (z T) : ((fun r => (r.1.1, Tosses.join r.1.2 r.2)) <$>
    wholly (tossingParts (F := F) L S x z) T).Same (tossing L S x (Tosses.join z T)) := by
  rcases x with x | _ | ⟨⟨s, e⟩, i, d⟩ | _
  case reveal =>
    show (_ <$> wholly (match z.vowed ((s, e), i) with | some (c, none) => _ | _ => _) T).Same
      (match z.vowed ((s, e), i) with | some (c, none) => _ | _ => _)
    rcases z.vowed ((s, e), i) with _ | ⟨c, _ | r⟩
    exacts [steps_same false _ z T, Prog.Same.call_right _ fun y => Prog.Same.call_right _ fun l => .sample_right _ fun v _ =>
      .sample_right _ fun u _ => inside_law (Tosses.writing_law z T _ _ _ _ _ _), steps_same false _ z T]
  all_goals exact steps_same false _ z T
def rejoin (z : (ℕ → Option ℕ) × Tables Γ) (T : Parts.Wholes Γ.tables) : (ℕ → Option ℕ) × Tables Γ :=
  (z.1, { z.2 with toss := Tosses.join z.2.toss T })
theorem compiling_same (S : Crs (naming L G).N) (x : Op F ⊕ Prim Γ) (z : (ℕ → Option ℕ) × Tables Γ) (T) :
    ((fun r => (r.1.1, rejoin r.1.2 r.2)) <$> wholly (compilingParts L S (.inl x) z) T).Same (compiling L S x (rejoin z T)) := by
  have away {x : Op F ⊕ Prim Γ} (e : compilingParts L S (.inl x) z = toBase (compiling L S x z))
      (e' : compiling L S x (rejoin z T) = (fun r => (r.1, rejoin r.2 T)) <$> compiling L S x z) :
      ((fun r => (r.1.1, rejoin r.1.2 r.2)) <$> wholly (compilingParts L S (.inl x) z) T).Same (compiling L S x (rejoin z T)) :=
    .of_eq (by rw [e, e', wholly, wholly_outside, Functor.map_map])
  rcases x with x | ⟨_, _, j, _⟩ | _ | ⟨_, _, j, _⟩ | _ | x | _
  case inr.toss =>
    refine .trans (.of_eq ?_) (.trans ((tossing_same L S x z.2.toss T).map fun r => (r.1, z.1, { z.2 with toss := r.2 }))
      (.of_eq (by simp only [compiling, simulated, rejoin, Functor.map_map])))
    show _ <$> wholly (_ <$> _) T = _
    rw [wholly, serve_map, Functor.map_map, Functor.map_map]; rfl
  case inl => exact away rfl (by simp only [compiling, Functor.map_map]; rfl)
  case inr.tag => exact away rfl (by by_cases h : j ∈ G.C <;> simp only [compiling, simulated, rejoin, h, if_true, if_false] <;> rfl)
  case inr.encrypt => exact away rfl (by by_cases h : j ∈ G.C <;> simp only [compiling, simulated, rejoin, h, if_true, if_false] <;> rfl)
  all_goals exact away rfl rfl
theorem wholly_constants (T) : (constants (G := G) : WithTables Γ R _).serve (keeping Parts.atOnce) T = (·, T) <$> constants := by
  have (p : M (Crs G)) : (draws p : WithTables Γ R _) = toBase (draws p) := by
    induction p with
    | ret a => rfl
    | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
    | ask x k ih => cases x; exacts [ih _, congrArg (Prog.draw _) (funext ih), congrArg (Prog.draw _) (funext ih)]
  rw [← wholly_outside, constants, constants, this, toBase, toBase, via_bind]; rfl
def asWhole : (y : Move F Γ ⊕ Small Γ) → Prog (Move F Γ) Move.Reply (Two Move.Reply Small.Ans y)
  | .inl m => call m
  | .inr ⟨.inl p, i⟩ => ((entries G).e · i) <$> (call (Move.G (.toss p.1 p.2)) : Prog (Move F Γ) Move.Reply _)
  | .inr ⟨.inr m, i⟩ => (elements.e · i) <$> (call (Move.G (.crs m)) : Prog (Move F Γ) Move.Reply _)
attribute [local irreducible] constants in
theorem actAlike : ActAlike := fun G α F K ρ Γ L A => by
  refine ⟨(parted_same _).trans ?_, fun x => (parted_same _).trans ?_⟩
  · rw [wholly, serve_seq, openGame]
    erw [wholly_constants, bind_map_left, _root_.map_bind]
    refine .right _ fun s => ?_
    erw [serve_seq, wholly_outside, bind_map_left, _root_.map_bind]
    refine .right _ fun ⟨i, k⟩ => ?_
    have := glue (φ := fun z T => (z.1, z.2.1, Tosses.join z.2.2 T)) (below_same ρ s K) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) L s.W asWhole (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (A (i, s)) ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩ ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _) fun _ => none
    refine .trans (.of_eq ?_) (.trans (this.left fun r => (· = true) <$> (K.last r.1.1 r.2.1.2).via fun y => .ask (.inl y) .ret) (.of_eq ?_))
    · erw [serve_seq, wiredParts, serve_map, serve_map, bind_map_left, _root_.map_bind, bind_map_left]
      refine congrArg _ (funext fun r => ?_)
      erw [serve_map, wholly_outside, Functor.map_map, Functor.map_map]
    · symm; unfold wired; dsimp only; erw [serve_map, bind_map_left]; rfl
  · have := glue (φ := rejoin) (compiling_same L x.2) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) L ((naming L G).str x.2 ⟨.make L.first⟩).W asWhole
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (A (x.1, (naming L G).str x.2 ⟨.make L.first⟩))
      ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩ (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩) fun _ => none
    refine .trans (.of_eq ?_) (.trans (this.map (·.1.1)) (.of_eq ?_))
    · simp only [wiredParts, wholly, serve_map, Functor.map_map]
    · simp only [compile, wired, serve_map, Functor.map_map]; rfl

theorem run_same {I X α I' X' α' : Type} {RX : X → Type} {RX' : X' → Type} (Λ : Layer I RX α I' RX' α') {B B' : I → Prog X RX α}
    (h : ∀ i, (B i).Same (B' i)) (i) : (Λ.run B i).Same (Λ.run B' i) :=
  Prog.Same.map (Prog.Same.serve (Prog.Same.right (Λ.first i) fun y => ((h y.1).serve Λ.host y.2).left fun r => Λ.last r.1 r.2) _ _) _
theorem learning_same {d N k m} {D D' : (Fin m → Fin k → O) × (Fin m → O) → Closed Bool} (h : ∀ x, (D x).Same (D' x)) :
    learning d N k m D = learning d N k m D' := by
  simp only [learning, odds, (Prog.Same.right _ h).fixed_eq]
theorem chance_same {I X α : Type} {RX : X → Type} (Λ : Game I RX α) {B B' : I → Prog X RX α} (h : ∀ i, (B i).Same (B' i)) :
    Λ.chance B = Λ.chance B' := by simp only [Game.chance, odds, (run_same Λ h ()).fixed_eq]
theorem Asks.bounded {A : Asker F Γ α} {n q} (h : Asks A n q) : Bounded (unparted A) n q := by
  refine ⟨fun x => ?_, fun x => ?_, h.tosses⟩
  · rw [← one_mul n]
    refine Prog.Calls.via ?_ (h.messages x)
    rintro ((_ | _ | _ | _ | _ | _ | _) | ⟨_ | _, _⟩) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rw [← one_mul q]
    refine Prog.Calls.via ?_ (h.hashes x)
    rintro ((_ | _ | _ | _ | _ | _ | _) | ⟨_ | _, _⟩) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem chance_parts (A : Asker F Γ α) : chanceParts ρ L K A = chance ρ L K (unparted A) :=
  ((((show Prog.Same _ _ from (actAlike G α F K ρ Γ L A).1).via _).serve _ _).map _).pr _
theorem cost_parts (A : Asker F Γ α) (n q) : costParts ρ L K A n q = cost ρ L K (unparted A) n q := by
  have h1 : Prog.Same _ _ := (actAlike G α F K ρ Γ L A).1
  unfold costParts cost prfMany collision toPrf toHash aside
  dsimp only
  rw [(((h1.via _).serve _ _).map _).pr _, (((h1.via _).serve _ _).map _).pr _, (((h1.serve _ _).left _).left _).pr _]
theorem terms_same (ν : Engine.Shared.Naming G) {B B' : F.I × Crs ν.N → Net F α} (h : ∀ x, (B x).Same (B' x)) :
    Engine.Shared.trapdoorTerms ν ρ K B = Engine.Shared.trapdoorTerms ν ρ K B' ∧
      Engine.Shared.hidingTerms ν ρ K B = Engine.Shared.hidingTerms ν ρ K B' := by
  simp only [Engine.Shared.trapdoorTerms, Engine.Shared.hidingTerms, learning_same (run_same _ h), and_self]
theorem realizesByParts (hC : Compiles) (hR : Realizes) : RealizesByParts := fun G α K D ρ Γ L A n q hG hρ hK hA hD => by
  have h2 : ∀ x, Prog.Same _ _ := (actAlike G α K.face (K.after ρ.lay) ρ Γ L A).2
  intro P P' ν B
  rw [chance_parts, cost_parts, (terms_same ρ P' ν h2).1, (terms_same ρ P' ν h2).2, chance_same _ h2, chance_same _ (run_same _ h2)]
  exact ⟨hC G α K ρ Γ L _ n q hG hρ hK hA.bounded, hR G α K D ρ Γ L _ n q hG hρ hK hA.bounded hD⟩
end MoulinBlock.EngineWire
