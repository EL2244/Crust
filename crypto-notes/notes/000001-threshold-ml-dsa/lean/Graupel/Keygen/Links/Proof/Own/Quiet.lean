import Graupel.Keygen.Links.Proof.Own.Effect
import Graupel.Keygen.Links.Proof.Own.Plan
/-! # A move that is no call of the later game and no pass runs alike in both games -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
open Graupel.Keygen.Links (Broad)
open Graupel.Keygen.Links.Cut (session)
open Apart (leaves_map leaves_mono leaves_bind leaves_all link_same)
variable {G : Setup} {Γ : Suite G} {F : Face G} {α β : Type} {ρ : Rules G} {L : Limits} {s : Crs G}

section
variable {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}
theorem serve_abs_on (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, o x = false → h' x (abs s) = (fun r => (r.1, abs r.2)) <$> h x s) {p : Prog Q R β} (c : p.Calls o 0) (s : σ) :
    p.serve h' (abs s) = (fun r => (r.1, abs r.2)) <$> p.serve h s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, fun b => ih b (c b)]
  | hc x k ih =>
    have n (r) : (k r).Calls o 0 := Nat.zero_sub _ ▸ c.2 r
    simp only [serve_seq, serve_call, e x s (by simpa using c.1), bind_map_left, _root_.map_bind, fun r => ih r (n r)]
theorem calls_serve {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, o x = false → (h x s).Calls o' 0) {p : Prog Q R β}
    (c : p.Calls o 0) (s : σ) : (p.serve h s).Calls o' 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (c b) s
  | ask x k ih => exact (e x s (by simpa using c.1)).bind_le (fun r => ih r.1 (by simpa using c.2 r.1) r.2) le_rfl
theorem leaves_of_bind {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P (p >>= f)) : Leaves (fun a => Leaves P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
end

/-! ## No call of the later game, and no use of the list of passes -/
def loud : Top F → Bool | .draw .. => false | _ => true
def hot : Op F → Bool | .base _ | .pass .. => true | _ => false
theorem calls_advance (e) (p : PartyProg G β) : (ofCoins (advance (F := F) e p)).Calls loud 0 := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih => cases x; exacts [⟨le_rfl, ih⟩, trivial]
theorem calls_settle (μ : Mode F) (w : World G) (c a p) : (ofCoins (w.settle μ c a p)).Calls loud 0 := by
  rw [World.settle, ofCoins_seq]
  refine (calls_advance ..).bind_le (b := 0) ?_ le_rfl
  rintro ((_ | _) | ⟨_, _⟩) <;> trivial
theorem calls_parties (x : Op F) (hx : hot x = false) (h : Parties G) : (ofCoins (parties ρ s x h)).Calls loud 0 := by
  cases x <;> cases hx
  · trivial
  · rw [parties, Parties.run, ofCoins_fmap, answer]
    refine .map (iteInduction (motive := fun p => Prog.Calls loud (ofCoins p) 0) (fun _ => ?_) fun _ => trivial)
    rw [ofCoins_seq]
    refine (calls_advance ..).bind_le (b := 0) ?_ le_rfl
    rintro (_ | _)
    exacts [calls_settle .., trivial]
  · rw [parties]
    split
    swap; · trivial
    split
    swap; · trivial
    rw [Parties.run, ofCoins_fmap]
    exact (calls_settle ..).map
theorem parties_repass (l) (x : Op F) (hx : hot x = false) (h : Parties G) :
    parties ρ s x { h with passed := l } = (fun r => (r.1, { r.2 with passed := l })) <$> parties ρ s x h := by
  cases x <;> cases hx
  · rfl
  · simp only [parties, Parties.run, Functor.map_map]
  · simp only [parties]
    split
    swap; · rfl
    split
    swap; · rfl
    simp only [Parties.run, Functor.map_map]
abbrev hotter : (Op F ⊕ Prim Γ) ⊕ Small Γ → Bool := Sum.elim (Sum.elim hot fun _ => false) fun _ => false
abbrev louder : Top F ⊕ Probe (Read G) Γ.Tag → Bool := Sum.elim loud fun _ => false
theorem calls_ground (x) (z : Held Γ) (hx : hotter x = false) : (groundP (F := F) ρ s x z).Calls louder 0 := by
  have up {γ : Type} {p : Named.Lines F Γ γ} (h : p.Calls (Sum.elim loud fun _ => false) 0) :
      (p.via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (.inl y)) .ret : LinesP F Γ γ).Calls louder 0 :=
    Prog.Calls.via (k := 1) (by rintro (_ | _) <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) h
  rcases x with (x | x) | y
  · exact up (.map (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (calls_parties x hx _)))
  · cases x with
    | test => exact .map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
    | toss => exact up (.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _))
    | _ => exact up (.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)))
  · exact fun _ => trivial
def regive (l : List ℕ) (z : Held Γ) : Held Γ := ({ z.1 with passed := l }, z.2)
theorem ground_repass (l) (x) (z : Held Γ) (hx : hotter x = false) :
    groundP (F := F) ρ s x (regive l z) = (fun r => (r.1, regive l r.2)) <$> groundP ρ s x z := by
  rcases x with (x | x) | y
  · simp only [groundP, Named.ground, regive, parties_repass l x hx, ofCoins_fmap, via_map, Functor.map_map]
  · cases x <;> simp only [groundP, Named.ground, regive, via_map, Functor.map_map]
  · rfl
theorem calls_wiring (W) (x : Move F Γ ⊕ Small Γ) (hx : Still x) (D) : (wiring L W x D).Calls hotter 0 := by
  rcases x with x | y
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  let o : Op F ⊕ Prim Γ → Bool := Sum.elim hot fun _ => false
  refine Prog.Calls.via (o := o) (k := 1) (m := 0) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_
  have seq {γ δ : Type} {p : Code F Γ γ} {f : γ → Code F Γ δ} (a : p.Calls o 0) (b : ∀ r, (f r).Calls o 0) : (p >>= f).Calls o 0 :=
    a.bind_le b le_rfl
  have pr (y : Prim Γ) : (prim y).Calls o 0 := ⟨le_rfl, fun _ => trivial⟩
  have all {ι γ : Type} {f : ι → Code F Γ γ} (h : ∀ j, (f j).Calls o 0) (l : List ι) : (l.mapM f).Calls o 0 := calls_mem fun j _ => h j
  cases x with
  | base => cases hx
  | pass => cases hx
  | G => exact (pr _).map
  | key => exact (pr _).map
  | start j t =>
    refine ⟨le_rfl, fun l => ?_⟩
    show Prog.Calls o (match D.matrices L W t with | some W => _ | _ => _) 0
    split
    swap; · trivial
    refine .ite ⟨le_rfl, ?_⟩ trivial
    rintro (_ | _) <;> trivial
  | begin c ns =>
    refine ⟨le_rfl, fun l => ?_⟩
    show Prog.Calls o (match l[c]? with | some (i, d, _) => _ | _ => _) 0
    split
    swap; · trivial
    exact .ite (seq (all (fun _ => by exact .ite (pr _).map trivial) _).map fun _ => trivial) trivial
  | reply c r held sum tags =>
    rw [wire]
    refine seq ⟨le_rfl, fun _ => trivial⟩ fun l => ?_
    split
    swap; · trivial
    split
    swap; · trivial
    refine .ite (seq ?_ ?_) trivial
    · rename_i e _ _ _ _
      rcases e with _ | e
      · trivial
      rw [Apart.hear_eq]
      refine seq (Prog.Calls.map (all (fun _ => by exact pr _) _)) fun _ => .ite (seq (.ite (pr _) trivial) ?_) trivial
      rintro (_ | _)
      exacts [trivial, .map (.ite (pr _) trivial)]
    rintro (_ | ⟨v, y⟩)
    · trivial
    refine seq ⟨le_rfl, fun _ => trivial⟩ ?_
    rintro (_ | ⟨body, _ | e, y⟩)
    iterate 2 trivial
    refine seq ?_ fun _ => trivial
    rw [Apart.emit_eq]
    exact seq (.ite (pr _).map trivial) fun _ => seq (all (fun _ => by exact pr _) _) fun _ => .map (.ite (all (fun _ => by exact pr _) _) trivial)
variable (Φ : Wider Γ)
theorem calls_padding (x : Move F Γ ⊕ Small Γ) (hx : Still x) (b) :
    (Named.padding Φ x b).Calls (Sum.elim (fun y => decide ¬ Still y) fun _ => false) 0 := by
  simpa [hx] using Apart.calls_padding Φ (o := fun y => decide ¬ Still y) (fun _ _ _ _ _ _ => rfl) x b
theorem calls_lines (x : Move F Γ ⊕ Small Γ) (hx : Still x) (w) : (linesP Φ ρ L s x w).Calls louder 0 := by
  refine .map (calls_serve ?_ (calls_padding Φ x hx _) _)
  rintro (y | y) z c
  exacts [.map (calls_serve calls_ground (calls_wiring _ y (by simpa using c) _) _), ⟨le_rfl, fun _ => trivial⟩]
theorem lines_repass (l) (x : Move F Γ ⊕ Small Γ) (hx : Still x) (w) :
    linesP Φ ρ L s x (repass l w) = (fun r => (r.1, repass l r.2)) <$> linesP Φ ρ L s x w := by
  rw [linesP, linesP, Functor.map_map]
  refine (congrArg _ (serve_abs_on (fun z : Desk G × Held Γ => (z.1, regive l z.2)) ?_ (calls_padding Φ x hx _) w.2)).trans (Functor.map_map ..)
  rintro (y | y) z c
  swap; · rfl
  rw [carriedP, carriedP, Functor.map_map]
  exact (congrArg _ (serve_abs_on (regive l) (ground_repass l) (calls_wiring _ y (by simpa using c) _) z.2)).trans (Functor.map_map ..)

/-! ## From the store alone to both games -/
variable {J : Joint G} {X υ Z : Type} {RX : X → Type} {V : Z → Type} (K : After F α)
theorem leaves_moved {Z' : Type} {V' : Z' → Type} {y} {v : Store J} {P : _ × Store J → Prop} (h : Leaves P (probe y v : Prog Z V _)) :
    Leaves P (probe y v : Prog Z' V' _) := by
  rcases y with y | y
  swap; · exact h
  rw [probe, look, lookup] at h ⊢
  revert h
  cases v.2 (cell v.1 (side y)) <;> exact id
theorem link_still {h : (y : K.Z ⊕ X ⊕ Probe (Read G) Key) → υ × Store J → Prog Z V (Two K.V (Two RX (Probe.Ans (Wide.Ans J.engine))) y × υ × Store J)}
    (e : ∀ y u, h (.inr (.inr y)) u = (fun r => (r.1, u.1, r.2)) <$> probe y u.2) {p : LinesP F J.engine β} (c : p.Calls louder 0) {P} {v v'}
    (f : Fewer v v') (l : Leaves P (p.serve still v)) (k k' U) :
    Link (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = k ∧ r'.1.2 = k' ∧ r.2.1 = U ∧ r'.2.1 = U ∧ Fewer r.2.2 r'.2.2 ∧ P (r.1.1, r.2.2))
      ((p.serve (atopP K) k).serve h (U, v)) ((p.serve (atopP K) k').serve h (U, v')) := by
  induction p generalizing v v' with
  | ret a => exact .pure ⟨rfl, rfl, rfl, rfl, rfl, f, l⟩
  | draw μ g ih => exact .right (sample μ) fun b => ih b (c b) f (l b)
  | ask x g ih =>
    rcases x with (x | ⟨b, d⟩ | _) | y
    · cases c.1
    · exact .right (sample (d.pmf b)) fun r => ih r (c.2 r) f (l r)
    · cases c.1
    show Link _ (h (.inr (.inr y)) (U, v) >>= _) (h (.inr (.inr y)) (U, v') >>= _)
    rw [e, e, bind_map_left, bind_map_left]
    refine ((link_probe f y).and_leaves (leaves_moved (leaves_of_bind l))).bind ?_
    rintro ⟨r, v⟩ ⟨_, v'⟩ ⟨⟨rfl, f⟩, l⟩
    exact ih r (c.2 r) f l
end MoulinUnaided.EngineWire.Probed
namespace Graupel.Keygen.Links.Own
open Common MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
theorem quiets : Quiets := fun T N C R J loads _ F Q L n _ _ _ H S hS two s x w l k k' U v v' hx ok f => by
  rw [netP, hostP, hostP, lines_repass _ l x hx, serve_map, serve_map, serve_map, serve_map, Functor.map_map]
  rcases x with x | y
  · exact .map ((link_still _ (fun _ _ => rfl) (calls_lines _ _ hx w) f (lines_effect L hS two _ x hx w v ok) k k' U).mono
      fun _ _ ⟨a, b, c, d⟩ => ⟨congrArg (·.1) a, b, by rw [a, c], d⟩)
  · exact .map ((link_still _ (fun _ _ => rfl) (calls_lines _ _ hx w) f (lines_small L _ y w v) k k' U).mono
      fun _ _ ⟨a, b, c, d⟩ => ⟨congrArg (·.1) a, b, by rw [a, c], d⟩)
end Graupel.Keygen.Links.Own
