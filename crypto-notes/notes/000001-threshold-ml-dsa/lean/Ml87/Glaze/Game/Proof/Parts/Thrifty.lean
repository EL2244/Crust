import Ml87.Glaze.Game.Proof.Parts.ThriftyBelow
import Ml87.Glaze.Game.Proof.Parts.Heavy
-- A copy of `Glaze.Game.Proof.Parts.Thrifty` at the constants of ML-DSA-87.
/-! # The draws for one call -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine JointTest
open Moulin.Engine (Setup Face Crs Coin1 Piece)
open MoulinUnaided.EngineWire (Suite Asker naming)

theorem tablesLight (G : Setup) (Φ : Suite G) {b : ℕ} (l : 2 ^ 17 ≤ b) : TablesLight Φ b :=
  ⟨fun _ _ _ _ => (bits_commit ..).light l, fun _ _ _ => (bits_byParts ..).light l⟩
theorem oneDraw : OneDraw := thrifty_of fun G Φ => tablesLight G Φ le_rfl

section
variable {G : Setup} {Φ : Suite G} {F : Face G} {α : Type}
theorem whole_heavy (y : (MoulinUnaided.EngineWire.Name G × Moulin.Engine.Echo) × Piece) :
    ¬ Light (2 ^ 33) (MoulinUnaided.EngineWire.Parts.byParts (Λ := Φ.tables) (.whole (.inl y)) fun _ _ => none) := by
  let col : Fin 128 × Fin 6 ⊕ Fin 128 × Fin 6 → Moulin.Engine.Column G | .inl p => .rk p.1 p.2 | .inr p => .e2 p.1 p.2
  have inj : Injective col := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) e <;> cases e <;> rfl
  have many := Nat.card_le_card_of_injective col inj
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin] at many
  let σ := MoulinUnaided.EngineWire.entries G
  let put (v : Moulin.Engine.Coins G × Moulin.Engine.Coin) : (Moulin.Engine.Coins G × Moulin.Engine.Coin) × MoulinUnaided.EngineWire.Parts.Known Φ.tables :=
    (σ.e.symm (σ.e v), update (fun _ _ => none) (.inl y) fun i => some (σ.e v i))
  have law : MoulinUnaided.EngineWire.Parts.byParts (Λ := Φ.tables) (.whole (.inl y)) (fun _ _ => none) = (Common.unif _).map put := rfl
  rw [law]
  refine not_light ?_ (fun w : Coin1 G => put ((w, 0, 1, 0), 0)) (fun _ _ e => congrArg (·.1.1.1) e) (fun w => ?_)
    (card_words (card_words (card_words (c := 2) (Nat.card_fin _)))) (by simp only [Nat.card_fin]; omega)
  · rw [PMF.support_map]; exact (Set.toFinite _).image _
  · exact (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem light_of_heq {β γ : Type} {b : ℕ} {p : PMF β} {p' : PMF γ} (e : β = γ) (e' : HEq p p') (h : Light b p) : Light b p' := by
  cases e; cases e'; exact h
theorem compile_heavy {o : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ → Bool} (ho : ∀ s m, o (.inl (.G (.toss s m))))
    {a a' : α} (ne : a ≠ a') (x) : ¬ Frugal (2 ^ 33) o (fun _ => true) fun A : Asker F Φ α => compile A x := by
  rintro ⟨σ, first, host, last, e, k⟩
  obtain ⟨⟨i, s⟩, rfl⟩ : ∃ y, first = .ret y := by
    have : Prog.ret a = _ := e fun _ => .ret a
    cases first with
    | ret y => exact ⟨y, rfl⟩
    | draw => cases this
    | ask => cases this
  let y : (MoulinUnaided.EngineWire.Name G × Moulin.Engine.Echo) × Piece := (((⟨.make 0⟩, fun _ => .inl 0), .one), 0)
  let X : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ := .inl (.G (.toss y.1 y.2))
  have run (f : Moulin.Engine.Coins G × Moulin.Engine.Coin → α) : Prog.draw (MoulinUnaided.EngineWire.Parts.byParts (Λ := Φ.tables) (.whole (.inl y)) fun _ _ => none)
      (fun r => .ret (f r.1)) = host X s >>= fun r => last (f r.1, r.2) :=
    (e fun _ => .ask X fun v => .ret (f v)).trans (Prog.bind_assoc ..)
  have brief := k X s (ho ..)
  generalize host X s = p at run brief
  cases p with
  | ret r =>
    obtain ⟨v, hv⟩ : ∃ v : Moulin.Engine.Coins G × Moulin.Engine.Coin, v ≠ r.1 := exists_ne (α := Moulin.Engine.Coins G × Moulin.Engine.Coin) r.1
    have one : _ = last (a, r.2) := run fun _ => a
    have two : _ = last (if r.1 = r.1 then a else a', r.2) := run fun v => if v = r.1 then a else a'
    rw [if_pos rfl, ← one] at two
    injection two with _ _ h
    have := congrFun h (v, fun _ _ => none)
    rw [if_neg hv] at this
    injection this with this
    exact ne this.symm
  | draw μ j =>
    have := run fun _ => a
    injection this with e₁ e₂
    exact whole_heavy y (light_of_heq e₁.symm e₂.symm brief.1)
  | ask => cases run fun _ => a
theorem old_heavy (y : (MoulinUnaided.EngineWire.Name G × Moulin.Engine.Echo) × Piece) :
    ¬ Light (2 ^ 33) (MoulinUnaided.EngineWire.Tosses.host (P := Φ.plan) false (.G (.toss y.1 y.2)) (.init _)) := by
  let col : Fin 128 × Fin 6 ⊕ Fin 128 × Fin 6 → Moulin.Engine.Column G | .inl p => .rk p.1 p.2 | .inr p => .e2 p.1 p.2
  have inj : Injective col := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) e <;> cases e <;> rfl
  have many := Nat.card_le_card_of_injective col inj
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin] at many
  let put (v : Moulin.Engine.Coins G × Moulin.Engine.Coin) : (Moulin.Engine.Coins G × Moulin.Engine.Coin) × MoulinUnaided.EngineWire.Tosses.State Φ.plan :=
    (v, { MoulinUnaided.EngineWire.Tosses.State.init Φ.plan with toss := update (fun _ => none) y (some v) })
  have law : MoulinUnaided.EngineWire.Tosses.host (P := Φ.plan) false (.G (.toss y.1 y.2)) (.init _) = (Common.unif _).map put := by
    simp only [MoulinUnaided.EngineWire.Tosses.host, MoulinUnaided.EngineWire.Tosses.hash, MoulinUnaided.EngineWire.Tosses.State.init, MoulinUnaided.EngineWire.value, Option.elim, PMF.map_comp]
    congr 1; funext v; simp only [put, Function.comp, MoulinUnaided.EngineWire.Tosses.State.init]; congr!
  rw [law]
  refine not_light ?_ (fun w : Coin1 G => put ((w, 0, 1, 0), 0)) (fun _ _ e => congrArg (·.1.1.1) e) (fun w => ?_)
    (card_words (card_words (card_words (c := 2) (Nat.card_fin _)))) (by simp only [Nat.card_fin]; omega)
  · rw [PMF.support_map]; exact (Set.toFinite _).image _
  · exact (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem old_compiler_heavy {o : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ → Bool} (ho : ∀ y, o (.inr y)) {a a' : α} (ne : a ≠ a') (x) :
    ¬ Frugal (2 ^ 33) o (fun _ => true) fun A : Asker F Φ α => OnWire.compile (MoulinUnaided.EngineWire.unparted A) x := by
  rintro ⟨σ, first, host, last, e, k⟩
  obtain ⟨⟨i, s⟩, rfl⟩ : ∃ y, first = .ret y := by
    have : Prog.ret a = _ := e fun _ => .ret a
    cases first with
    | ret y => exact ⟨y, rfl⟩
    | draw => cases this
    | ask => cases this
  let y : (MoulinUnaided.EngineWire.Name G × Moulin.Engine.Echo) × Piece := (((⟨.make 0⟩, fun _ => .inl 0), .one), 0)
  let j : MoulinUnaided.EngineWire.Entry G := .inl (0, .sk, 0)
  let X : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ := .inr ⟨.inl y, j⟩
  have run (f : Fin 4 → α) : Prog.draw (MoulinUnaided.EngineWire.Tosses.host (P := Φ.plan) false (.G (.toss y.1 y.2)) (.init _))
      (fun r => .ret (f (r.1.1.1 0 .sk 0))) = host X s >>= fun r => last (f r.1, r.2) :=
    (e fun _ => .ask X fun v => .ret (f v)).trans (Prog.bind_assoc ..)
  have brief := k X s (ho _)
  generalize host X s = p at run brief
  cases p with
  | ret r =>
    obtain ⟨v, hv⟩ : ∃ v : Fin 4, v ≠ r.1 := exists_ne (α := Fin 4) r.1
    have one : _ = last (a, r.2) := run fun _ => a
    have two : _ = last (if r.1 = r.1 then a else a', r.2) := run fun v => if v = r.1 then a else a'
    rw [if_pos rfl, ← one] at two
    injection two with _ _ h
    have := congrFun h (((fun _ _ _ => v, 0, 1, 0), 0), .init _)
    rw [if_neg hv] at this
    injection this with this
    exact ne this.symm
  | draw μ j =>
    have := run fun _ => a
    injection this with e₁ e₂
    exact old_heavy y (light_of_heq e₁.symm e₂.symm brief.1)
  | ask => cases run fun _ => a
end
theorem wholeIsHeavy : WholeIsHeavy := fun Γ _ _ _ _ _ x =>
  have ne : (⟨holding 0, [], ⟨[], 0, fun _ => false⟩⟩ : Forgery (types Γ)) ≠ ⟨holding 0, [0], ⟨[], 0, fun _ => false⟩⟩ :=
    fun e => List.cons_ne_nil _ _ (congrArg Forgery.msg e).symm
  ⟨compile_heavy (fun _ _ => rfl) ne x, old_compiler_heavy (fun _ => rfl) ne x⟩

attribute [local irreducible] reduce solverParts overCheck overBoard Frugal in
theorem Form.fewDraws_of {Γ : Setting} {ω : Cut Γ.R.Word} {D : Draws Γ.Δ Γ.R} (F : Form ω D) (tw : ∀ i, Light (2 ^ 19) (ω.β i))
    (l : ∀ z, Light (2 ^ 19) (F.P.ν z))
    (h₁ : ∀ C x, Frugal (2 ^ 19) (onOracle fun _ => true) (spun plain₃ true) fun A => F.direct C A x)
    (h₂ : ∀ C x, Frugal (2 ^ 19) (onOracle (!F.twist ·)) (spun plain₃ false) fun A => F.direct C A x) : F.FewDraws := by
  have t (G Φ) := tablesLight G Φ (b := 2 ^ 19) (by norm_num)
  refine ⟨l, fun C R n Qr Φ r => ⟨fun U j o x => ?_, fun f x => ?_⟩⟩
  · exact (frugal_solver C tw n Qr U j o x).comp fun x => (h₂ C x).comp (frugal_reduce (t ..) _ r)
  · exact (frugal_tossed C tw _ _ _ x f).comp fun x => (frugal_board C _ _ _ x).comp fun x => (h₁ C x).comp (frugal_reduce (t ..) _ r)
theorem plain_of {Γ : Setting} (z : (glaze Γ).O) (m : !(z matches .inr (.inl (.inr (.tossOut ..))))) : plain₃ z := by
  rcases z with _ | (_ | z) | _
  case inr.inl.inr => cases z <;> exact m
  all_goals rfl
attribute [local irreducible] Frugal in
theorem seeded_few {Γ : Setting} {ω : Cut Γ.R.Word} (row : Γ.ρ ∈ rows) (tw : ∀ i, Light (2 ^ 19) (ω.β i)) (D : Draws Γ.Δ Γ.R) (oneKey d) :
    (seeded ω D oneKey d).FewDraws :=
  Form.fewDraws_of _ tw (seeded_light row tw D oneKey d) (fun C => frugal_seeded C (light_deal row) fun _ _ _ => .inr rfl)
    fun C => frugal_seeded C (light_deal row) fun z _ m => .inl (plain_of z (by
      rcases z with _ | (_ | z) | _
      case inr.inl.inr => cases z <;> exact m
      all_goals rfl))
attribute [local irreducible] Frugal in
theorem streamed_few {Γ : Setting} {ω : Cut Γ.R.Word} (row : Γ.ρ ∈ rows) (tw : ∀ i, Light (2 ^ 19) (ω.β i)) {P : Routine Γ.Δ Γ.R}
    {N : Tapes P.draws} {τ : Cut N.Tape} (h : ∀ i, Light (2 ^ 19) (τ.β i)) (oneKey d) : (streamed ω N τ oneKey d).FewDraws :=
  Form.fewDraws_of _ tw (streamed_light row tw h oneKey d)
    (fun C => frugal_streamed C (light_stream row h) (light_deal row) fun _ _ _ => .inr rfl)
    fun C => frugal_streamed C (light_stream row h) (light_deal row) fun z _ m => .inl (plain_of z (by
      rcases z with _ | (_ | z) | _
      case inr.inl.inr => cases z <;> exact m
      all_goals rfl))
theorem fewDraws : FewDraws := fun ρ row L oneKey d =>
  ⟨fun D => seeded_few (Γ := ρ.written L) row light_vectors D oneKey d,
    fun _ _ _ h => streamed_few (Γ := ρ.written L) row light_vectors h oneKey d,
    fun σ => light_tries (Γ := ρ.written L) fun t => light_base ((ρ.written L).row t) (σ t), light_blocks⟩
theorem twist_heavy : ¬ Light (2 ^ 19) Rotation.spec.twist := by
  obtain ⟨w, hw⟩ := Rotation.spec.law.support_nonempty
  have : Finite Rotation.spec.Word := inferInstanceAs (Finite (Fin 257 → Fin 129 → Spec.Words))
  have : Finite (Twist Rotation.spec) := Finite.of_injective (fun t => (t.word, t.coins, t.shift, t.shift')) fun x y e => by
    cases x; cases y; simpa using e
  refine not_light (Set.toFinite _) (fun c : Fin 257 → Fin 257 → Fin (2 ^ 26) => ⟨w, c, 0, 0⟩) (fun _ _ e => congrArg (·.coins) e) (fun c => ?_)
    (card_words (card_words (c := 26) (Nat.card_fin _))) (by simp only [Nat.card_fin]; norm_num)
  simp only [Rotation.twist, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨w, hw, c, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem old_heavy_twist (ρ : Row) (L) (D : Draws (ρ.written L).Δ (ρ.written L).R) (C Qa Qs Qr x) (l : Party (ρ.written L).ρ) :
    ¬ Frugal (R' := Move.Reply) (2 ^ 19) Sum.isRight (fun _ => true) fun A : Spinner (Γ := ρ.written L) vectors D.scheme Bool =>
      realize C Qa Qs Qr (extracting C Qa Qs Qr (D.recast (wholeTwists A))) x := by
  rintro ⟨σ, first, host, last, e, k⟩
  obtain ⟨⟨i, s⟩, rfl⟩ : ∃ y, first = .ret y := by
    have : Prog.ret true = _ := e fun _ => .ret true
    cases first with
    | ret y => exact ⟨y, rfl⟩
    | draw => cases this
    | ask => cases this
  let X : Move D.scheme ⊕ Spin (Γ := ρ.written L) vectors := .inr ⟨(0, l, 0), .inr (.inr ())⟩
  have run (f : ZMod 32 × ZMod 32 → Bool) : Prog.draw Rotation.spec.twist (fun r => .ret (f (r.shift, r.shift'))) = host X s >>= fun r => last (f r.1, r.2) :=
    (e fun _ => .ask X fun v => .ret (f v)).trans (Prog.bind_assoc ..)
  have brief := k X s rfl
  generalize host X s = p at run brief
  cases p with
  | ret r =>
    have : Nontrivial (ZMod 32 × ZMod 32) := ⟨(0, 0), (1, 0), by decide⟩
    obtain ⟨v, hv⟩ : ∃ v : ZMod 32 × ZMod 32, v ≠ r.1 := exists_ne (α := ZMod 32 × ZMod 32) r.1
    have one : _ = last (true, r.2) := run fun _ => true
    have two : _ = last (if r.1 = r.1 then true else false, r.2) := run fun v => if v = r.1 then true else false
    rw [if_pos rfl, ← one] at two
    injection two with _ _ h
    have := congrFun h ⟨Rotation.spec.law.support_nonempty.some, 0, v.1, v.2⟩
    rw [if_neg hv] at this
    cases this
  | draw μ j =>
    have := run fun _ => true
    injection this with e₁ e₂
    exact twist_heavy (light_of_heq e₁.symm e₂.symm brief.1)
  | ask => cases run fun _ => true
theorem twistIsHeavy : TwistIsHeavy := ⟨twist_heavy, fun ρ L D C Qa Qs Qr x h => old_heavy_twist ρ L D C Qa Qs Qr x ⟨0, h⟩⟩

end Glaze.Game.OnParts
