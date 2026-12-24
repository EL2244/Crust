import Glaze.Game.Proof.Keys.NamesTower
/-! # Names: the calls of tosses and of names -/
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game (B32)
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Ora₆ Ora₆.Ans Peers VeilInput Veil Widest Caller layered Tight Valid Clash Upper layer)
open scoped ENNReal
variable {G : Setup} {α β τ : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] (s : Crs G) (ρ : Rules G) (Ψ : Wider Φ)

/-- A mark on moves that weighs as the channel code does. -/
theorem calls_lower {o : Prim Φ → Bool} {a b c k : ℕ} (h : Weighs o a b c) {o₁ : Move F Φ → Bool} {t : Bool}
    (w : ∀ x, (256 * a + 4 * c) * (isMessage x).toNat + b * (isG x).toNat ≤ k * (o₁ x).toNat)
    (ho : ∀ c r h h' s t, o₁ (.reply c r h s t) = o₁ (.reply c r h' s t)) (ht : ∀ y, o₁ (.G y) → t) (x u) :
    (lower s Ψ x u).Calls (onPrim o) (k * (Sum.elim o₁ (fun _ => t) x).toNat) := by
  refine Prog.Calls.map (Prog.Calls.serve (o := o₁) (fun y D => (calls_wire h limits s.W y D).mono (w y)) ?_ _)
  rw [← one_mul (Bool.toNat _), ← one_mul (1 * _), ← one_mul (1 * _), ← one_mul (1 * _)]
  refine Prog.Calls.via (o := Sum.elim o₁ fun _ => t) (fun y => ?_) (Prog.Calls.serve (o := Sum.elim (Sum.elim o₁ fun _ => t) fun _ => false) (fun y T => ?_)
    (Prog.Calls.via (o := Sum.elim (Sum.elim o₁ fun _ => t) fun _ => false) (fun y => ?_) (calls_paddingParts Ψ ho x _)) _)
  · have one (y) : (call (Move.G y) : Prog (Move F Φ) Move.Reply _).Calls o₁ (1 * t.toNat) := (Prog.Calls.call _).mono (by
      have := ht y; cases t <;> cases e : o₁ (.G y) <;> simp_all)
    rcases y with y | ⟨_ | _, _⟩
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, (one _).map, (one _).map]
  · rcases y with y | y
    · exact Prog.Calls.map ⟨(one_mul _).ge, fun _ => trivial⟩
    · simp only [keeps]; split
      exacts [trivial, fun _ => trivial]
  · rcases y with y | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem calls_top {o : Prim Φ → Bool} {o₂ : Move F Φ ⊕ Small Φ → Bool} {k : ℕ} {n : Bool} (hk : n → 1 ≤ k)
    (h : ∀ x u, (lower s Ψ x u).Calls (onPrim o) (k * (o₂ x).toNat)) (x u) :
    (top s Ψ x u).Calls (Sum.elim (onPrim o) fun _ => n) (k * (Sum.elim o₂ (fun z => n && z matches .inl (.name _)) x).toNat) := by
  have other (z) m : ((u.1 z).elim ((fun v => (v, update u.1 z (some v), u.2)) <$> sample (laws z)) fun v => pure (v, u) : Opened F Φ _).Calls
      (Sum.elim (onPrim o) fun _ => n) m := by cases u.1 z; exacts [fun _ => trivial, trivial]
  rcases x with x | (_ | _ | _ | _ | y) | _
  · refine Prog.Calls.map ?_
    rw [← one_mul (k * _)]
    refine Prog.Calls.via (o := onPrim o) (fun y => ?_) (h x _)
    exact ⟨(one_mul _).ge, fun _ => trivial⟩
  any_goals exact other _ _
  exact ⟨by cases n <;> simp_all, fun _ => trivial⟩
variable {Ψ} (Ξ : Widest Ψ) (p : Fin G.n → Fin G.n → B32)
/-- The layer passes each move on once, beside keys, and reads one name for a pass. -/
theorem calls_layer {o₂ : Move F Φ ⊕ Small Φ → Bool} {n : Bool} (hk : ∀ a b c d, o₂ (.inl (.key a b c d)) = false)
    (hp : ∀ c v v' t, o₂ (.inl (.pass c v t)) = o₂ (.inl (.pass c v' t))) (hn : n → ∀ x, o₂ x = false) (x b) :
    (layer Ξ p x b).Calls (Sum.elim o₂ fun z => n && z matches .inl (.name _))
      (1 * (Sum.elim (fun y => o₂ y || n && y matches .inl (.pass ..)) (fun _ => n) x).toNat) := by
  rw [one_mul]
  let o : (Move F Φ ⊕ Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G → Bool := Sum.elim o₂ fun z => n && z matches .inl (.name _)
  have ps (x : Move F Φ) {m} (h : (o₂ (.inl x)).toNat ≤ m) : (Glaze.Game.OnKeys.pass x).Calls o m := ⟨h, fun _ => trivial⟩
  have pr (k) m : (Glaze.Game.OnKeys.ora (F := F) (Φ := Φ) (.pair k)).Calls o m := ⟨by simp [o], fun _ => trivial⟩
  have vl (i d) : (Glaze.Game.OnKeys.veil (F := F) Ξ p i d).Calls o 0 := by
    refine Prog.Calls.map ((calls_mapM (a := 0) (fun j => Prog.Calls.map ?_) _).mono (by simp))
    split_ifs
    exacts [(pr _ 0).map, ⟨by simp [o], fun _ => trivial⟩]
  have le (y : Move F Φ ⊕ Small Φ) (c : Bool) : (o₂ y).toNat ≤ (o₂ y || c).toNat := by cases o₂ y <;> cases c <;> simp
  rcases x with (x | y) | z
  rotate_left
  · exact ⟨le .., fun _ => trivial⟩
  · exact Prog.Calls.map ⟨by cases n <;> cases z <;> simp, fun _ => trivial⟩
  cases x with
  | key => trivial
  | base x => exact (ps _ (le ..)).map
  | G x => exact (ps _ (le ..)).map
  | begin c ns => exact (ps _ (le ..)).map
  | start j t =>
    simp only [layer]; split
    · refine Prog.Calls.bind_le (a := 0) ((calls_mapM (a := 0) (fun c => ?_) _).mono (by simp)) (fun _ => (ps _ (le ..)).map) (zero_add _).le
      exact (pr _ 0).bind_le (b := 0) (fun _ => ps _ (by simp [hk])) le_rfl
    · trivial
  | reply c r held sum tags =>
    simp only [layer]; split
    swap; · trivial
    refine Prog.Calls.bind_le (b := 0) (ps _ (le ..)) (fun m => ?_) le_rfl
    split
    swap; · trivial
    exact Prog.Calls.bind_le (b := 0) (vl ..) (fun _ => trivial) le_rfl
  | pass c v tags =>
    simp only [layer]; split
    swap; · trivial
    refine Prog.Calls.bind_le (a := n.toNat) (b := (o₂ (.inl (.pass c v tags))).toNat) ⟨by simp, fun _ => trivial⟩
      (fun id => (ps _ (by rw [hp c id v])).map) ?_
    cases n
    · simp
    · simp [hn rfl]
variable (K : After F α)
theorem calls_bottom {o : Prim Φ → Bool} {n : Bool} {o' : Tosses.Call Φ.plan ⊕ Last G → Bool} (h : ∀ x, o' (.inl x) = o (.toss x))
    (hn : ∀ y, o' (.inr y) = n) (x u) : (bottom s ρ K x u).Calls o' (1 * (Sum.elim (onPrim o) (fun _ => n) x).toNat) := by
  rcases x with (x | x) | y
  · exact fun _ => trivial
  · cases x
    case toss x => exact ⟨by simp [h, onPrim], fun _ => trivial⟩
    all_goals exact fun _ => trivial
  · exact ⟨by simp [hn], fun _ => trivial⟩
theorem calls_all {γ : Type} (K : After F γ) {A : Caller F Φ α} {o : Prim Φ → Bool} {a b c k m : ℕ} (h : Weighs o a b c) {o₁ : Move F Φ → Bool} {t n : Bool}
    (w : ∀ x, (256 * a + 4 * c) * (isMessage x).toNat + b * (isG x).toNat ≤ k * (o₁ x).toNat)
    (ho : ∀ c r h h' s t, o₁ (.reply c r h s t) = o₁ (.reply c r h' s t)) (ht : ∀ y, o₁ (.G y) → t) (hk : n → 1 ≤ k)
    (key : ∀ a b c d, o₁ (.key a b c d) = false) (hp : ∀ c v v' t, o₁ (.pass c v t) = o₁ (.pass c v' t))
    (hn : n → ∀ x : Move F Φ ⊕ Small Φ, Sum.elim o₁ (fun _ => t) x = false) {o' : Tosses.Call Φ.plan ⊕ Last G → Bool} (e : ∀ x, o' (.inl x) = o (.toss x))
    (e' : ∀ y, o' (.inr y) = n) {i} (hA : (A (i, s)).Calls
      (Sum.elim (fun y => Sum.elim o₁ (fun _ => t) y || n && y matches .inl (.pass ..)) fun _ => n) m) (T u) :
    ((opened s Ξ p A i T).serve (bottom s ρ K) u).Calls o' (k * m) := by
  have := Prog.Calls.serve (calls_bottom s ρ K e e') (Prog.Calls.serve (calls_top s Ψ hk (calls_lower s Ψ h w ho ht))
    (Prog.Calls.map (f := fun r => (r.1, r.2.twice)) (Prog.Calls.serve (calls_layer Ξ p key hp hn) hA ⟨[], fun _ _ => .inr 0, [], False⟩))
    (T, .init, fun _ => none, desk s)) u
  rw [one_mul, one_mul] at this
  exact this

end MoulinUnaided.EngineWire.PoolNames
