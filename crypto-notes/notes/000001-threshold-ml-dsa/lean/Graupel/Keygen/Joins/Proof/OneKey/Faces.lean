import Graupel.Keygen.Links.Proof.Own.Opens
import Graupel.Keygen.Links.Proof.Own.Quiet
/-! # A move that is no call of the later game and no pass runs alike before each later game -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinUnaided.EngineWire.Faces
open Common Common.Channels Moulin.Engine Classical Finset Function
open Graupel.Keygen.Links.Own (via_mapM)
variable {G : Setup} {Γ : Suite G} (F : Face G) {α β : Type}

variable (G) in
/-- The later game with no call. -/
@[reducible] def bare : Face G := ⟨Empty, Empty, Unit, Empty, Empty.elim, fun _ => False, fun _ x => by cases x <;> exact pure none⟩
def upTop : (x : Top (bare G)) → Prog (Top F) (Top.Reply F) (x.Reply _)
  | .draw b l => .ask (.draw b l) .ret | .base e => e.elim | .enter e _ => e.elim
def upOp : (x : Op (bare G)) → Prog (Op F ⊕ Prim Γ) (Two (Op.Ans F) (Prim.Ans Γ)) x.Ans
  | .look => op .look | .start j t W => op (.start j t W) | .step c r h v y => op (.step c r h v y) | .base e => e.elim | .pass _ e => e.elim
def upCode : (x : Op (bare G) ⊕ Prim Γ) → Code F Γ (Two (Op.Ans _) (Prim.Ans Γ) x) | .inl x => upOp F x | .inr y => prim y
def upAsked : (x : (Op (bare G) ⊕ Prim Γ) ⊕ Small Γ) → Prog _ (Asked F Γ) (Asked _ Γ x)
  | .inl x => (upCode F x).via fun y => .ask (.inl y) .ret | .inr y => .ask (.inr y) .ret
def upLines : (x : Top (bare G) ⊕ Read G) → Named.Lines F Γ (Two (Top.Reply _) (fun _ => Wide.Ans Γ) x)
  | .inl x => (upTop F x).via fun y => .ask (.inl y) .ret | .inr y => .ask (.inr y) .ret
def upMove : (x : Move (bare G) Γ ⊕ Small Γ) → Prog (Move F Γ ⊕ Small Γ) (Asking F Γ) (Asking _ Γ x)
  | .inl (.start j t) => .ask (.inl (.start j t)) .ret | .inl (.begin c ns) => .ask (.inl (.begin c ns)) .ret
  | .inl (.reply c r h u t) => .ask (.inl (.reply c r h u t)) .ret | .inl (.G x) => .ask (.inl (.G x)) .ret
  | .inl (.key n i j k) => .ask (.inl (.key n i j k)) .ret | .inr y => .ask (.inr y) .ret
  | .inl (.base e) => e.elim | .inl (.pass _ e _) => e.elim
def upPadding : (x : (Move (bare G) Γ ⊕ Small Γ) ⊕ Read G) → Named.Padding F Γ (Two (Asking _ Γ) (fun _ => Wide.Ans Γ) x)
  | .inl x => (upMove F x).via fun y => .ask (.inl y) .ret | .inr y => .ask (.inr y) .ret
variable (ρ : Rules G) (L : Limits) (s : Crs G)

theorem advance_up (e) (p : PartyProg G β) : ofCoins (advance (F := F) e p) = (ofCoins (advance (F := bare G) e p)).via (upTop F) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => cases x; exacts [congrArg (Prog.ask _) (funext ih), rfl]
theorem settle_up (w : World G) (c a p) :
    ofCoins (w.settle (real (F := F) ρ s) c a p) = (ofCoins (w.settle (real (F := bare G) ρ s) c a p)).via (upTop F) := by
  rw [World.settle, World.settle, ofCoins_seq, ofCoins_seq, via_bind, advance_up]
  refine congrArg _ (funext ?_)
  rintro ((_ | _) | ⟨_, _⟩) <;> rfl
theorem start_up (s' : Crs G) (j t w) : ofCoins (answer ρ s' (real (F := F) ρ s) (.start j t) w) =
    (ofCoins (answer ρ s' (real (F := bare G) ρ s) (.start j t) w)).via (upTop F) := by
  rw [answer, answer]
  dsimp only
  split_ifs
  all_goals first | rfl | skip
  all_goals
    rw [ofCoins_seq, ofCoins_seq, via_bind, advance_up]
    refine congrArg _ (funext ?_)
    rintro (_ | _)
    exacts [settle_up .., rfl]
theorem ground_up (x) (z : Held Γ) : (upAsked F x).serve (Named.ground ρ s) z = (Named.ground ρ s x z).via (upLines F) := by
  have left {γ : Type} (p : Prog (Top (bare G)) (Top.Reply _) γ) : ((p.via (upTop F)).via fun y => .ask (.inl y) .ret : Named.Lines F Γ γ) =
      (p.via fun y => .ask (.inl y) .ret).via (upLines F) := by
    rw [via_via, via_via]; exact congrArg (p.via ·) (funext fun y => (via_call (upLines F) (.inl y)).symm)
  rcases x with (x | x) | y
  · cases x with
    | base e => exact e.elim
    | pass _ e => exact e.elim
    | look => rfl
    | start j t W =>
      refine (serve_call ..).trans ?_
      rw [Named.ground, Named.ground, via_map, ← left, parties, parties, Parties.run, Parties.run, ofCoins_fmap, ofCoins_fmap, start_up]
      simp only [via_map]
    | step c r h v y =>
      refine (serve_call ..).trans ?_
      rw [Named.ground, Named.ground, via_map, ← left, parties, parties]
      congr 2
      split
      swap; · rfl
      split
      swap; · rfl
      rw [Parties.run, Parties.run, ofCoins_fmap, ofCoins_fmap, settle_up, via_map]
  · refine (serve_call ..).trans ?_
    cases x
    all_goals simp only [Named.ground, via_map, via_via, via_serve]
    all_goals rfl
  · rfl
theorem wire_up (W) (x : Move (bare G) Γ ⊕ Small Γ) (D) : (upMove F x).serve (wiring L W) D = (wiring L W x D).via (upAsked F) := by
  have left {γ : Type} (p : Code (bare G) Γ γ) : ((p.via (upCode F)).via fun y => .ask (.inl y) .ret : Prog _ (Asked F Γ) γ) =
      (p.via fun y => .ask (.inl y) .ret).via (upAsked F) := by
    rw [via_via, via_via]; exact congrArg (p.via ·) (funext fun y => (via_call (upAsked F) (.inl y)).symm)
  have pr (y : Prim Γ) : (prim y).via (upCode F) = prim y := via_call ..
  rcases x with x | y
  swap; · rfl
  cases x with
  | base e => exact e.elim
  | pass _ e => exact e.elim
  | G => rfl
  | key => rfl
  | start j t =>
    refine (serve_call ..).trans ((congrArg (Prog.via _) ?_).trans (left _))
    refine congrArg (Prog.ask _) (funext fun l => ?_)
    show (match D.matrices L W t with | some W => _ | _ => _) = Prog.via _ (match D.matrices L W t with | some W => _ | _ => _)
    split
    swap; · rfl
    rw [via_ite]
    refine congrArg (ite _ · _) (congrArg (Prog.ask _) (funext ?_))
    rintro (_ | _) <;> rfl
  | begin c ns =>
    refine (serve_call ..).trans ((congrArg (Prog.via _) ?_).trans (left _))
    refine congrArg (Prog.ask _) (funext fun l => ?_)
    show (match l[c]? with | some (i, d, _) => _ | _ => _) = Prog.via _ (match l[c]? with | some (i, d, _) => _ | _ => _)
    split
    swap; · rfl
    simp only [via_ite, via_bind, via_map, via_mapM, via_pure, pr]
  | reply c r held sum tags =>
    refine (serve_call ..).trans ((congrArg (Prog.via _) ?_).trans (left _))
    rw [wire, wire, via_bind]
    refine congrArg (Prog.ask _) (funext fun l => ?_)
    show (match l[c]? with | some (i, d, e) => _ | _ => _) = Prog.via _ (match l[c]? with | some (i, d, e) => _ | _ => _)
    split
    swap; · rfl
    split
    swap; · rfl
    rename_i i d e _ _ ns _
    have heard (r) : hear (F := F) i d r sum tags e = (hear i d r sum tags e).via (upCode F) := by
      rcases e with _ | e
      · rfl
      rw [Apart.hear_eq, Apart.hear_eq]
      simp only [tested, readToss, via_ite, via_bind, via_map, via_mapM, via_pure, pr]
      refine bind_congr fun _ => congrArg (ite _ · _) (bind_congr ?_)
      rintro (_ | _)
      · rfl
      · simp only [Option.elim, via_ite, via_map, via_pure, pr]
    have emitted (d) (m : Said G) : emit (F := F) (Γ := Γ) i d m = (emit i d m).via (upCode F) := by
      obtain ⟨body, _ | e, y⟩ := m
      · rfl
      rw [Apart.emit_eq, Apart.emit_eq]
      simp only [via_ite, via_bind, via_map, via_mapM, via_pure, pr]
    dsimp only
    rw [via_ite, via_bind, ← heard]
    refine congrArg (ite _ · _) (bind_congr ?_)
    rintro (_ | ⟨v, y⟩)
    · rfl
    refine congrArg (Prog.ask _) (funext ?_)
    rintro (_ | m)
    · rfl
    show (emit _ _ _ >>= _) = Prog.via _ (emit _ _ _ >>= _)
    rw [via_bind, ← emitted]; rfl
theorem carried_up (x) (z : Desk G × Held Γ) : (upPadding F x).serve (Named.carried ρ L s) z = (Named.carried ρ L s x z).via (upLines F) := by
  rcases x with x | y
  swap; · rfl
  have e : (upPadding F (.inl x)).serve (Named.carried ρ L s) z =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((upMove F x).serve (wiring L s.W) z.1).serve (Named.ground ρ s) z.2 := by
    rw [upPadding, serve_via, serve_serve_pair, Functor.map_map]
    exact (id_map _).symm.trans (congrArg₂ (· <$> ·) rfl (congrArg (Prog.serve · _ z) (funext₂ fun y u => serve_call ..)))
  rw [e, wire_up, serve_via, Named.carried, via_map, via_serve, funext₂ (ground_up F ρ s)]
variable (Φ : Wider Γ)
theorem padding_up (x : Move (bare G) Γ ⊕ Small Γ) (b) : (upMove F x).serve (Named.padding Φ) b = (Named.padding Φ x b).via (upPadding F) := by
  rcases x with x | y
  swap; · rfl
  cases x with
  | base e => exact e.elim
  | pass _ e => exact e.elim
  | reply c r held sum tags =>
    refine (serve_call ..).trans ?_
    rw [Named.padding, Named.padding]
    split
    swap; · rfl
    rw [via_ite, via_bind]
    refine congrArg (ite _ · _) (congrArg (· >>= _) ?_)
    simp only [Named.zeroShare, via_map, via_mapM, via_ite, via_pure]; rfl
  | _ => rfl
theorem lines_up (x : Move (bare G) Γ ⊕ Small Γ) (w) : (upMove F x).serve (Named.lines Φ ρ L s) w = (Named.lines Φ ρ L s x w).via (upLines F) := by
  have e : (upMove F x).serve (Named.lines Φ ρ L s) w =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((upMove F x).serve (Named.padding Φ) w.1).serve (Named.carried ρ L s) w.2 := by
    rw [serve_serve_pair, Functor.map_map]; exact (id_map _).symm
  rw [e, padding_up, serve_via, Named.lines, via_map, via_serve, funext₂ (carried_up F ρ L s)]
/-- What such a move does: it draws and reads streams. -/
def calm {Q : Type} {R : Q → Type} (read : Read G → Prog Q R (Wide.Ans Γ)) (x : Move (bare G) Γ ⊕ Small Γ) (w : Whole Γ) :
    Prog Q R (Asking _ Γ x × Whole Γ) := (Named.lines Φ ρ L s x w).via fun
  | .inl (.draw b l) => sample (l.pmf b) | .inl (.base e) => e.elim | .inl (.enter e _) => e.elim | .inr y => read y
theorem host_up {X : Type} {RX : X → Type} (K : After F α) (x : Move (bare G) Γ ⊕ Small Γ) (w k) :
    (upMove F x).serve (fun y => Named.host (RX := RX) Φ ρ L s K (.inl y)) (w, k) =
      (fun r => (r.1, r.2, k)) <$> calm ρ L s Φ (fun y => .ask (.inr (.inr y)) .ret) x w := by
  have e : (upMove F x).serve (fun y => Named.host (RX := RX) Φ ρ L s K (.inl y)) (w, k) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((upMove F x).serve (Named.lines Φ ρ L s) w).serve (Named.atop K) k := by
    rw [serve_serve_pair, Functor.map_map]; exact (id_map _).symm
  rw [e, lines_up, serve_via, calm]
  generalize Named.lines Φ ρ L s x w = p
  induction p with
  | ret a => rfl
  | draw μ g ih => exact congrArg _ (funext ih)
  | ask y g ih =>
    rcases y with (e | _ | e) | y
    exacts [e.elim, congrArg (Prog.draw _) (funext ih), e.elim, congrArg (Prog.ask _) (funext ih)]
end MoulinUnaided.EngineWire.Faces
