import Ml87.Glaze.Moulin.Proof.Engine.RedrawCalc
import Ml87.Glaze.Moulin.Proof.Engine.RedrawRear
-- A copy of `Moulin.Proof.Engine.RedrawMateCalc`, cut to what is used here, with no constant changed.
open Common.Coin Shared.Circuit
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

theorem quiet_run_lift {q : PartyProg G α} (hq : Quiet q) : Quiet (OptionT.lift q : Steps G α).run :=
  hq.bind fun _ => Quiet.pure _
theorem quiet_run_pure (a : α) : Quiet (pure a : Steps G α).run := Quiet.pure _
theorem quiet_run_guard (c : Prop) {_ : Decidable c} : Quiet (guard c : Steps G Unit).run := by
  unfold guard; split
  · exact Quiet.pure _
  · exact Quiet.pure _
theorem quiet_run_bind {p : Steps G α} {f : α → Steps G β} (hp : Quiet p.run) (hf : ∀ a, Quiet (f a).run) :
    Quiet (p >>= f).run := by
  refine Quiet.bind (f := fun o => match o with | some a => (f a).run | none => pure none) hp fun o => ?_
  cases o with
  | none => exact Quiet.pure _
  | some a => exact hf a
theorem quiet_grid' (s : ℝ) : Quiet (grid (G := G) s) := (Quiet.draw _).map _
theorem quiet_hint' {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} (h : Hidden d) (j : ℕ) (l : Dist) (d' : κ → ℕ)
    (f : (ι → O) → κ → O) : Quiet (h.hint (G := G) j l d' f).run :=
  quiet_run_lift ((Quiet.family fun _ => quiet_grid' _).bind fun _ => (Quiet.family fun _ => Quiet.draw _).map _)
theorem quiet_hintℤ' {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} (h : Hidden d) (j : ℕ) (l : Dist) (f : (ι → O) → κ → ℤ) :
    Quiet (h.hintℤ (G := G) j l f).run := by
  unfold Hidden.hintℤ
  exact quiet_run_bind (quiet_hint' _ _ _ _ _) fun _ => quiet_run_pure _
theorem quiet_times {ι : Type} [Fintype ι] {d : ι → ℕ} (h : Hidden d) (j : ℕ) (γ : O) : Quiet (h.times (G := G) j γ).run :=
  quiet_hint' _ _ _ _ _
theorem quiet_toss : Quiet (toss (G := G)).run := quiet_run_lift (Quiet.unif _)

theorem quiet_hidden' {ι : Type} [Fintype ι] (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) :
    Quiet (hidden (G := G) d a l μ).run :=
  quiet_run_lift ((Quiet.family fun _ => .draw _).bind fun _ => (Quiet.family fun _ => .family fun _ => quiet_grid' _).bind
    fun _ => (Quiet.family fun _ => .below _).bind fun _ => (Quiet.family fun _ => .draw _).bind fun _ => .pure _)
attribute [local irreducible] Quiet hidden interval in
theorem quiet_lists' : Quiet (lists (G := G)).run := by
  unfold lists covers
  iterate 4 refine quiet_run_bind (by exact quiet_hidden' _ _ _ _) fun _ => ?_
  refine quiet_run_bind (quiet_run_lift (.family fun _ => .family fun _ => .cube _)) fun _ => ?_
  refine quiet_run_bind (quiet_run_lift (.family fun _ => .elt _ (.cube _))) fun _ => ?_
  refine quiet_run_bind (quiet_run_guard _) fun _ => ?_
  exact quiet_run_bind (quiet_run_lift .flat) fun _ => quiet_run_pure _

theorem leaf_some {p : Steps G α} {f : α → Steps G β} {b : β} (h : Leaf (p >>= f).run (some b)) :
    ∃ a, Leaf p.run (some a) ∧ Leaf (f a).run (some b) := by
  obtain ⟨o, h1, h2⟩ := leaf_bind.1 h
  cases o with
  | none => cases h2
  | some a => exact ⟨a, h1, h2⟩
theorem leaf_some_pure {a b : α} (h : Leaf (pure a : Steps G α).run (some b)) : b = a := by cases h; rfl
theorem leaf_some_failure {b : α} (h : Leaf (failure : Steps G α).run (some b)) : False := by cases h
theorem leaf_some_guard {c : Prop} {_ : Decidable c} {b : Unit} (h : Leaf (guard c : Steps G Unit).run (some b)) : c := by
  by_contra hc
  rw [guard, if_neg hc] at h
  exact leaf_some_failure h
def Gives (b : β) (p : Steps G β) : Prop := ∀ b', Leaf p.run (some b') → b' = b
theorem Gives.bind {b : β} (p : Steps G α) {f : α → Steps G β} (h : ∀ a, Gives b (f a)) : Gives b (p >>= f) :=
  fun b' hb => let ⟨a, _, ha⟩ := leaf_some hb; h a b' ha
theorem Gives.pure (b : β) : Gives (G := G) b (Pure.pure b) := fun _ => leaf_some_pure

def Tw (Δ : Points G) (δ : Dealt) (N : Option β → Prop) (W : Option β → Option β → Prop) (p p' : Steps G β) : Prop :=
  N none → W none none → Twin Δ δ N N W p.run p'.run
variable {Δ : Points G} {δ : Dealt} {N : Option β → Prop} {W : Option β → Option β → Prop}
theorem tw_same {p : Steps G α} (hp : Quiet p.run) {f f' : α → Steps G β} (h : ∀ a, Tw Δ δ N W (f a) (f' a)) :
    Tw Δ δ N W (p >>= f) (p >>= f') := fun hN hW => Twin.run_bind hN hN hW <| Twin.still hp fun
  | none => .none
  | some a => .some (h a hN hW)
theorem tw_failure : Tw Δ δ N W (failure : Steps G β) failure := fun _ hW => .ret hW
theorem tw_pure {b b' : β} (h : W (some b) (some b')) : Tw Δ δ N W (pure b) (pure b') := fun _ _ => .ret h
theorem tw_apart {p p' : Steps G β} (h : ∀ b, Leaf p.run (some b) → N (some b)) (h' : ∀ b, Leaf p'.run (some b) → N (some b)) :
    Tw Δ δ N W p p' := fun hN _ => .apart (fun | none, _ => hN | some b, hb => h b hb) fun | none, _ => hN | some b, hb => h' b hb
theorem tw_call {m m' : Sent G} (hm : Alike Δ m m') {f f' : Got G → Steps G β}
    (h : ∀ r g, (m.echo = some .one → g = r.given + δ) → Tw Δ δ N W (f r) (f' { r with given := g })) :
    Tw Δ δ N W (OptionT.lift (call (Port.send m) : PartyProg G _) >>= f) (OptionT.lift (call (Port.send m') : PartyProg G _) >>= f') :=
  fun hN hW => .fly hm fun r r' hr => by have := h r r'.given hr.2 hN hW; rw [← hr.1] at this; exact this
theorem alike_self {m : Sent G} (h : m.echo = some .one → Δ = 0) : Alike Δ m m := by
  unfold Alike; split
  · rw [h ‹_›, add_zero]
  · rw [add_zero]
def took (D : Scene G) (n : ℕ) (r : Got G) : Scene G := { D with V := fun f => if f.step = n then r.body.ring f else D.V f }
theorem tw_fly (D : Scene G) (j : Party G) (n : ℕ) {m m' : Sent G} (hm : Alike Δ m m') {f f' : Got G × Scene G → Steps G β}
    (h : ∀ r g, (m.echo = some .one → g = r.given + δ) →
      Tw Δ δ N W (f (r, took D n r)) (f' ({ r with given := g }, took D n r))) :
    Tw Δ δ N W (D.exchange j n m >>= f) (D.exchange j n m' >>= f') := by
  have e : m'.body = m.body := by rw [hm]
  simp only [Scene.exchange, bind_assoc, pure_bind, e]
  exact tw_call hm fun r g hg => tw_same (quiet_run_guard _) fun _ => h r g hg
theorem tw_opening {e : Echo} (he : e ≠ .one) (c : Coins G) {f f' : Coins G → Steps G β}
    (h : ∀ c', Tw Δ δ N W (f c') (f' c')) : Tw Δ δ N W (opening e c >>= f) (opening e c >>= f') :=
  fun hN hW => .fly (alike_self fun h1 => absurd (Option.some.inj h1) he) fun r r' hr => by
    have := h r.coin hN hW
    rw [hr.1]; exact this
theorem tw_finish (D : Scene G) (j : Party G) (γ' : O) (B z pr) {f f' : Unit → Steps G β} (h : Tw Δ δ N W (f ()) (f' ())) :
    Tw Δ δ N W (D.finish j γ' B z pr >>= f) (D.finish j γ' B z pr >>= f') := by
  simp only [Scene.finish, bind_assoc]
  exact tw_same (quiet_run_guard _) fun _ => tw_fly _ _ _ (alike_self fun h => by cases h) fun _ _ _ =>
    tw_same (quiet_run_guard _) fun _ => h
theorem tw_products (D : Scene G) (j : Party G) (y pr) {f f' : Got G × Scene G → Steps G β}
    (h : ∀ r g, Tw Δ δ N W (f (r, took D 3 r)) (f' ({ r with given := g }, took D 3 r))) :
    Tw Δ δ N W (D.products j y pr >>= f) (D.products j y pr >>= f') := by
  simp only [Scene.products, bind_assoc, pure_bind]
  refine tw_same (quiet_run_guard _) fun _ => tw_fly _ _ _ (alike_self fun h1 => ?_) fun r g _ =>
    tw_same (quiet_run_guard _) fun _ => h r g
  dsimp only at h1; split at h1 <;> cases h1
end Moulin.Engine.Redraw
