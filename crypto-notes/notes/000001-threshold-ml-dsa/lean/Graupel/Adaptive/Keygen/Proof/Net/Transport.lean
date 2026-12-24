import Graupel.Adaptive.Keygen.Proof.Net.Transport.Rounds
/-! # The code of a party in two setups -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Scene Front FirstDraws Field Part Relation Slot O Dist PartyProg Crs Quiet)
variable {N : ℕ} {C : Finset Party} (X : Known N C) (j : Seat N)
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Level Moulin.Engine.pos Moulin.Engine.cen Moulin.Engine.cut
  Moulin.Engine.padOf Moulin.Engine.near Moulin.Engine.uncell Moulin.Engine.cell Moulin.Engine.rounded Moulin.Engine.strand Moulin.Engine.low

/-! ## Draws -/
theorem secrets (l : Dist) : Sim (fun u u' => u.1 = u'.1 ∘ part ∧ u.2 = u'.2 ∘ relation)
    (Moulin.Engine.secrets (G := Base N) j l) (Moulin.Engine.secrets (G := setup N C) j l) := by
  have one (d : ℕ) (p : Prop) : Level (N := N) (C := C) (if p then Moulin.Engine.elt d (Moulin.Engine.draw l) else pure 0)
      (if p then Moulin.Engine.elt d (Moulin.Engine.draw l) else pure 0) := by
    split_ifs
    exacts [.elt _ (.draw _), .pure _]
  refine (Level.across (partE N ∅ C) fun x => ?_).bind fun _ _ e =>
    (Level.across (relationE N ∅ C) fun x => ?_).bind fun _ _ e' => .pure ⟨e, e'⟩
  · cases x <;> exact one _ _
  · cases x <;> exact one _ _
theorem first_draws : Sim (fun x x' => x = drawsDown x') (Moulin.Engine.drawn (G := Base N) j) (Moulin.Engine.drawn (G := setup N C) j) := by
  unfold Moulin.Engine.drawn
  refine (secrets j _).bind ?_
  rintro ⟨_, _⟩ ⟨w, e⟩ ⟨rfl, rfl⟩
  iterate 3 refine (Level.family fun _ => .elt _ (.draw _)).sim.bind ?_; rintro _ _ rfl
  refine (Level.family fun _ => .family fun _ => .draw _).sim.bind ?_; rintro _ _ rfl
  refine (Level.family fun _ => .family fun _ => .interval _).sim.bind ?_; rintro _ _ rfl
  refine (Level.family fun _ => .family fun _ => .draw _).sim.bind ?_; rintro _ _ rfl
  refine (Level.family fun _ => .elt _ (.below _)).sim.bind ?_; rintro _ _ rfl
  refine ((Level.unif _).bind fun _ => (Level.family fun _ => .draw _).bind fun _ => .pure _).sim.bind ?_; rintro _ _ rfl
  exact .pure rfl

/-! ## The two halves of a run -/
theorem tau_of {y : Relation (Base N) → O} {y' : Relation (setup N C) → O} (e : ∀ l, y l = y' (relation l)) (l) :
    Moulin.Engine.tau y l = Moulin.Engine.tau y' (relation l) := by
  cases l <;> exact congrArg _ (e _)
/-- What the final check reads in the two setups. -/
def Fronts (F : Front (Base N)) (F' : Front (setup N C)) : Prop :=
  (∃ Y : Known N C, F.D = Y.left ∧ F'.D = Y.right) ∧ Alike F.kept F'.kept ∧ (∀ p, F.w p = F'.w (part p)) ∧
    (∀ s, F.v s = F'.v (slot s)) ∧ F.os = F'.os ∧ F.on = F'.on ∧ F.ow = F'.ow ∧ F.pr = F'.pr
theorem front (x : FirstDraws (setup N C)) (m : Field (setup N C) → O) :
    Twin Fronts (X.left.front j (drawsDown x) (m ∘ field)) (X.right.front j x m) := by
  unfold Scene.front
  refine Twin.bind (exchange X j 1 (Heads.plain (b' := { ring := m }) rfl)) ?_
  rintro ⟨r1, _⟩ ⟨r1', _⟩ ⟨e1, V, rfl, rfl⟩
  refine Twin.bind (Twin.lift (Level.family fun _ => .family fun _ => .elt _ (.draw _)).sim) ?_
  rintro ga _ rfl
  refine toss_exchange _ j 2 (fun c y => ?_) ?_
  · refine ⟨ring_body fun f => ?_, rfl, fun _ h => Option.some.inj h ▸ .inl rfl, rfl, fun _ => ⟨y, rfl, rfl⟩⟩
    rw [show r1.held = r1'.held from e1.held.symm]
    rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  rintro ⟨r2, _⟩ ⟨r2', _⟩ ⟨e2, V2, rfl, rfl⟩
  refine Twin.bind (Twin.guard (Known.e1 _)) fun _ _ _ => ?_
  rw [show r2.coin = coins r2'.coin from e2.coin]
  refine Twin.bind (Twin.lift (Level.unif _).sim) ?_
  rintro u _ rfl
  refine Twin.bind (Twin.lift (Level.family fun _ => .elt _ (.draw _)).sim) ?_
  rintro pm _ rfl
  let Y : Known N C := { X with V := V2, c1 := r2'.coin.1 }
  refine Twin.bind (products Y j rfl (congrArg (_ + ·) (Y.proj_of fun s => ?_))) ?_
  · cases s <;> rfl
  rintro ⟨r3, _⟩ ⟨r3', _⟩ ⟨e3, V3, rfl, rfl⟩
  refine Twin.bind (middle _ j ?_ _ _ _ e3) ?_
  · exact congrArg (Sum.elim _) (funext fun y => congrArg (· - _) (congrFun (Known.back _ j e3.held) y))
  rintro ⟨kept, _⟩ ⟨kept', _⟩ ⟨e, Y, rfl, rfl⟩
  refine .pure ⟨⟨Y, rfl, rfl⟩, e, fun p => ?_, fun s => ?_, rfl, rfl, rfl, ?_⟩
  · cases p <;> rfl
  · cases s <;> rfl
  · rw [show r3'.body = _ from e3.body]; rfl
theorem back {F : Front (Base N)} {F' : Front (setup N C)} (e : Fronts F F') (x : FirstDraws (setup N C)) (m : Field (setup N C) → O)
    (mw : Part (setup N C) → O) (me : Relation (setup N C) → O) : Twin Alike
      (F.back j (drawsDown x) (m ∘ field) (mw ∘ part) (me ∘ relation) Moulin.Engine.toss) (F'.back j x m mw me Moulin.Engine.toss) := by
  obtain ⟨_, kept, w₀, v₀, _, _, _, _⟩ := F
  obtain ⟨_, kept', w, v, os, nn, ow, pr⟩ := F'
  dsimp only [Fronts] at e
  obtain ⟨⟨Y, rfl, rfl⟩, e, a, b, rfl, rfl, rfl, rfl⟩ := e
  obtain rfl : w₀ = w ∘ part := funext a
  obtain rfl : v₀ = v ∘ slot := funext b
  unfold Front.back
  refine Twin.bind (Twin.guard Iff.rfl) fun _ _ _ => ?_
  refine Twin.bind (Twin.lift (Level.family fun _ => .family fun _ => .elt _ (.interval _)).sim) ?_
  rintro cu _ rfl
  refine Twin.bind (Twin.lift (Level.family fun _ => .family fun _ => .elt _ (.draw _)).sim) ?_
  rintro ga _ rfl
  extract_lets mw₀ me₀ m₀ mw₁ me₁ m₁
  have hw (p) : mw₀ p = mw₁ (part p) := by cases p <;> rfl
  have he (l) : me₀ l = me₁ (relation l) := by cases l <;> rfl
  have hm (f) : m₀ f = m₁ (field f) := by
    rcases f with (_ | _ | _ | _ | _ | c) | _ | _ | _ | _ | _ | l | _
    case cl => exact congrArg (fun y => Moulin.Engine.pos _ (y + _)) (Y.xi ..)
    case tau => exact tau_of (fun l => congrArg₂ (· + ·) ((funext hw : mw₀ = mw₁ ∘ part) ▸ Y.map mw₁ l) (he l)) l
    all_goals rfl
  refine Twin.bind (exchange Y j 6 (Heads.plain (ring_body hm))) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨-, V, rfl, rfl⟩
  refine toss_opening (.inr (.inr rfl)) fun y => Twin.bind (Twin.guard Iff.rfl) fun _ _ _ => ?_
  exact Twin.bind (finish _ j _ (fun f => congrArg (_ + ·) (hm f)) (fun p => congrArg (· + _) (hw p)) _) fun _ _ _ => .pure e
theorem party (x : FirstDraws (setup N C)) : Twin Alike (X.left.party j (drawsDown x)) (X.right.party j x) := by
  unfold Scene.party
  rw [X.first]
  refine Twin.bind (front X j x _) fun F F' e => Twin.bind (Twin.lift (secrets j _)) ?_
  rintro ⟨_, _⟩ ⟨mw, me⟩ ⟨rfl, rfl⟩
  exact back j e ..

/-! ## The claim -/
theorem first_message {G : Moulin.Engine.Setup} (D : Scene G) (j : Moulin.Engine.Party G) (x : FirstDraws G) :
    ∃ k, (D.party j x).run = .ask (.send { body.ring := D.first x }) k := ⟨_, rfl⟩
theorem transports : Transports := fun N C n s j => by
  refine ⟨(first_draws j).bind ?_, fun a ha => ?_⟩
  · rintro _ x rfl
    refine Sim.mono (party ⟨s, 0, 0, 0, 0⟩ j x) fun _ _ r => ?_
    cases r with
    | some r => exact r
    | none => trivial
  · rw [code, ahead_quiet_bind (.drawn _), PMF.mem_support_bind_iff] at ha
    obtain ⟨x, -, ha⟩ := ha
    obtain ⟨k, e⟩ := first_message (Moulin.Engine.scene (Keygen.Program.rules N N C 0 n) s (task _)) j x
    rw [e] at ha
    exact ⟨_, k, (PMF.mem_support_pure_iff ..).1 ha, rfl⟩
end Graupel.Adaptive.Keygen.Net
