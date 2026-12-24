import Block.Active.Witness.Relay
import Block.Engine.Proof.Witness.Honest
import Block.Engine.Proof.Witness.Pad
import Block.Joined.Proof.Path.Told
import MoulinUnaided.Proof.Played.Walk
/-! # The tables of `G` on a path, and the claim on one session -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Engine.Witness.Small
open _root_.Common Common.Coin MoulinBlock.Engine Classical Finset
theorem matrix_zero : (0 : EngineWire.Matrix) ∈ EngineWire.matrix.support := by
  rw [EngineWire.matrix, lawM_eq]
  exact Can.family fun _ => Can.family fun _ => Can.elt_zero (by norm_num) (Can.below ⟨le_rfl, by norm_num⟩)
end MoulinBlock.Engine.Witness.Small
namespace MoulinBlock.EngineWire.Witness
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open MoulinBlock.Engine.Witness
open MoulinBlock.Engine.Witness.Enter (Hops Stop landed tagged sentOf)
variable {G : Setup} {α β γ : Type} {Γ : Suite G}
/-- Each commitment is 0 on the piece 0, and `P` holds of each value of a toss. -/
structure Flat (z : Tosses.State Γ.plan) (P : Echo → Coins G × Coin → Prop) : Prop where
  com : ∀ p y, z.com p = some y → y = (0, 0)
  vowed : ∀ p v, z.vowed p = some v → v = ((0, Γ.enc 0), some 0)
  done : ∀ s, z.done s = none
  toss : ∀ s m v, z.toss (s, m) = some v → P s.2 v
theorem value_can {X Y : Type} {μ : PMF Y} {T : X → Option Y} {x y} (h : ∀ y', T x = some y' → y' = y) (hy : y ∈ μ.support) :
    ∃ T', (y, T') ∈ (value μ T x).support ∧ ∀ p v, T' p = some v → T p = some v ∨ p = x ∧ v = y := by
  refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, ?_, rfl⟩, fun p v e => ?_⟩
  · rcases e : T x with _ | y'
    exacts [hy, by rw [h y' e]; exact (PMF.mem_support_pure_iff ..).2 rfl]
  · by_cases c : p = x
    · subst c; exact .inr ⟨rfl, by simpa using e.symm⟩
    · exact .inl (by simpa [c] using e)
variable {z : Tosses.State Γ.plan} {P : Echo → Coins G × Coin → Prop}
theorem mem_then {α β : Type} {p : PMF α} {f : α → PMF β} {a b} (ha : a ∈ p.support) (hb : b ∈ (f a).support) : b ∈ (p.bind f).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hb⟩
theorem Flat.hash (h : Flat z P) (s j r) : ∃ z', ((0, 0), z') ∈ (Tosses.hash (P := Γ.plan) (.commit s j r) z).support ∧ Flat z' P ∧ z'.vowed = z.vowed := by
  obtain ⟨T, h1, h2⟩ := value_can (μ := unif (Piece × Γ.W)) (h.com (s, j, r)) (PMF.mem_support_uniformOfFintype _)
  exact ⟨{ z with com := T }, (PMF.mem_support_map_iff ..).2 ⟨_, h1, rfl⟩,
    ⟨fun p y e => (h2 p y e).elim (h.com p y) (·.2), h.vowed, h.done, h.toss⟩, rfl⟩
theorem vow_can {P : Tosses.Plan} {z z' : Tosses.State P} {s j r y} (x : P.M) (h : (y, z') ∈ (Tosses.hash (.commit s j r) z).support) :
    ∃ V, ((y.1, y.2 + P.enc x), { z' with vowed := V }) ∈ (Tosses.vow s j z).support ∧
      ∀ p v, V p = some v → z.vowed p = some v ∨ v = ((y.1, y.2 + P.enc x), some r) := by
  refine ⟨_, mem_then (PMF.mem_support_uniformOfFintype x) (mem_then (PMF.mem_support_uniformOfFintype r)
    ((PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩)), fun p v e => ?_⟩
  by_cases c : p = (s, j)
  · subst c; exact .inr (by simpa using e.symm)
  · exact .inl (by simpa [c] using e)
theorem Flat.commit (h : Flat z P) (s j) : ∃ z', ((0, Γ.enc 0), z') ∈ (Tosses.host true (.commit s j) z).support ∧ Flat z' P := by
  rcases e : z.vowed (s, j) with _ | v <;> simp only [Tosses.host, e]
  · obtain ⟨z', h1, h2, h3⟩ := h.hash s j 0
    obtain ⟨V, h4, h5⟩ := vow_can (P := Γ.plan) 0 h1
    simp only [zero_add] at h4 h5
    exact ⟨{ z' with vowed := V }, by rw [if_pos (.inl trivial)]; exact h4, h2.com, fun p v e => (h5 p v e).elim (h.vowed p v) id, h2.done, h2.toss⟩
  · exact ⟨z, (PMF.mem_support_pure_iff ..).2 (by rw [h.vowed _ _ e]), h⟩
theorem Flat.total {s k o} : ∀ (l : List (Party G)) m {z : Tosses.State Γ.plan}, Flat z P → (∀ j ∈ l, (Γ.plan.list s k j).1 = 0) →
    ∃ m' z', (some m', z') ∈ (Tosses.total (P := Γ.plan) s k o l m z).support ∧ Flat z' P
  | [], m, z, h, _ => ⟨m, z, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | j :: l, m, z, h, hl => by
    obtain ⟨z', h1, h2, -⟩ := h.hash s j (o j)
    obtain ⟨m', z'', h3, h4⟩ := Flat.total (s := s) (k := k) (o := o) l _ h2 fun i m => hl i (by simp [m])
    exact ⟨m', z'', mem_then h1 (by dsimp only; rw [if_pos (hl j (by simp)).symm]; exact h3), h4⟩
theorem coins_bind {Q : Type} {R : Q → Type} (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) :
    ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
def view' (h : Parties G) := h.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
def echoOf : Stop G (Option (Kept G)) → Option Echo | .inl _ => some .final | .inr (m, _) => m.echo
theorem entryFor_map {S : Finset (Party G)} {j i} (hi : i ∈ S.erase j) (f : Party G → β) (d) :
    entryFor S j i (((S.erase j).sort (· ≤ ·)).map f) d = f i := by
  have := List.idxOf_lt_length_iff.2 ((mem_sort (· ≤ ·)).2 hi)
  rw [entryFor, List.getD, List.getElem?_map, List.getElem?_eq_getElem this, List.getElem_idxOf]; rfl
theorem mem_each' {α : Type} {n : ℕ} {P : Fin n → PMF α} {v : Fin n → α} (h : ∀ i, v i ∈ (P i).support) : v ∈ (each n P).support := by
  rw [PMF.mem_support_iff, each_apply]; exact prod_ne_zero_iff.2 fun i _ => h i
attribute [local irreducible] matrix in
theorem matrices_zero : (0 : Matrices) ∈ (each 128 fun _ => matrix).support := mem_each' fun _ => Small.matrix_zero
theorem bodies_cons (r : Common G) (cs : List (Common G)) : (r :: cs).reverse.map (·.body) = cs.reverse.map (·.body) ++ [r.body] := by simp
end MoulinBlock.EngineWire.Witness
namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset MoulinUnaided.Played
open MoulinBlock.Engine.Witness (honestRun Plain)
variable {G : Setup} {F : Face G} {Γ : Suite G}

/-- Draws take any value that can occur, streams are `g` under the handles in `ok`, and the later game takes each entry, which is logged. -/
def top (g : Handle G × (Input G Piece Piece ⊕ PadInput G) → (Γ.Tag × Dealt) × Pad) (ok : Handle G → Prop) (y : F.T) :
    Host (Two (Top.Reply F) fun _ : Handle G × (Input G Piece Piece ⊕ PadInput G) => (Γ.Tag × Dealt) × Pad) (List (F.W × Outputs G))
  | .inl (.base _), _, _, _ => False
  | .inl (.draw exact l), s, z, s' => z ∈ (l.pmf exact).support ∧ s' = s
  | .inl (.enter v e), s, r, s' => r = some y ∧ s' = (v, e) :: s
  | .inr x, s, r, s' => ok x.1 ∧ r = g x ∧ s' = s
/-- The entry holds what the honest parties hold. -/
def Holds (D : Scene G) (a : Party G → Kept G) (out : Results) (e : Outputs G) : Prop := e.t = D.t ∧ e.told = out.told ∧
  (∀ j ∈ D.t.old \ G.C, e.shares j = out.held.map (D.share j (a j).σ) ∧ e.wide j = (a j).lo.2.2) ∧ ∀ j ∈ D.t.new \ G.C, e.given j = (a j).given
/-- Under any pads that cancel, a run under the honest coordinator can end in outputs that meet `P`. -/
def Ends (D : Scene G) (P : (Party G → Kept G) → Results → Prop) : Prop :=
  ∀ v : Party G → Body G → Fin 728 → Cell → Moulin.Fp, (∀ b, pos QK (∑ j ∈ D.t.old, padOf (v j b)) = 0) → ∃ a out,
    (fun j => if j ∈ D.t.old ∪ D.t.new then some (a j) else none) ∈
      (honestRun D 0 fun j => .mk (Engine.Witness.naming (v j) (do D.party j (← drawn j D.L.block) : Steps G _).run)).support ∧
    (∀ j ∈ D.t.old, (a j).out = some out) ∧ P a out
/-- A party that receives no dealing is given nothing on real messages. -/
def trimmed (t : Task G) (j : Party G) (a : Kept G) : Kept G := if j ∈ t.new then a else { a with given := 0 }
/-- A session of the relay is a path of the network. `Idle w ts κ`: the state after sessions on the tasks `ts`, of which `κ` dealt. -/
def Plays : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G),
  ∃ Idle : Whole Γ → Set (Task G) → ℕ → Prop, Idle .init ∅ 0 ∧ ∀ g ok w ts κ (t : Task G) n P, let o := w.2.2.1.runs.length
    G.Ok → t.Ok → Idle w ts κ → t ∉ ts → (t.to.isSome → κ < G.R ∧ κ < L.tries) → o + #((t.old ∪ t.new) \ G.C) ≤ ρ.nb →
    w.2.1.matrices L s.W t = some s.W → (ρ.lay t).Fits t → Plain t (ρ.lay t) n →
    (∀ i ∈ (t.old ∪ t.new) \ G.C, ∀ j ∈ (t.old ∪ t.new) \ G.C, i < j → ok (keyOf (t, nonces t o) i j, i, j)) → Ends (scene ρ s t) P →
    ∃ a out e w' d told, (t.to = none → told = some out.told) ∧ P a out ∧ (∀ j ∈ t.old, (a j).out = some out) ∧ Holds (scene ρ s t) a out e ∧
      Idle w' (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧ w'.2.2.1.runs.length = o + #((t.old ∪ t.new) \ G.C) ∧
      (∀ c ∈ t.to, w'.2.1.seeded (c, κ + 1) = some 0) ∧ ∀ (v : Piece → F.W) y log, Walk (top g ok y)
        ((session Φ t o s ρ (n + 7) v).serve (lines Φ ρ L s) w) log
        ((some y, fun j => if j ∈ (t.old ∪ t.new) ∩ G.C then some (trimmed t j (a j)) else none, d, told), w') ((v d, e) :: log)
end MoulinBlock.EngineWire.Played

