import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.JoinCalls
import Ml87.Glaze.Joined.Proof.Wire.Track
-- A copy of `Glaze.Joined.Proof.Wire.PlaysRules` at the constants of ML-DSA-87.
/-! # The channel code on real messages, beside two states above it -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Common.Threshold Function Classical
open Moulin.Engine (World Crs Outputs Top PartyProg Steps Next Halt advance)
open Moulin.Engine.Redraw (runAfter tagsAfter after_eq)
open MoulinUnaided.EngineWire (Suite Parties prim tested hear emit)
open MoulinUnaided.EngineWire.Join (calls_mapM)
open MoulinUnaided.Joined (ofCoins_bind')
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {L L' α β : Type} {r : ℕ} {s : Crs (setup Γ C)}

/-- The samplers, and the entry of outputs. -/
def tops' (enter : Outputs (setup Γ C) → L → PMF L) : (y : Top (bare (setup Γ C))) → L → PMF (y.Reply _ × L)
  | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter _ e, u => (enter e u).map (some (), ·)
variable (enter : Outputs (setup Γ C) → L → PMF L)
theorem ops_op (y) (u : (Parties (setup Γ C) × L) × Keys Φ) : ops r s enter (.inl y) u =
    (lawWith (tops' enter) (ofCoins (MoulinUnaided.EngineWire.parties (F := bare _) (rules r) s y u.1.1)) u.1.2).map fun y => (y.1.1, (y.1.2, y.2), u.2) := rfl
theorem plays_law_advance (e : Bool) (p : PartyProg (setup Γ C) α) (l : L) : lawWith (tops' enter) (ofCoins (advance e p)) l = (upTo e p).map (·, l) := by
  induction p with
  | ret a => exact sure_map rfl
  | coin n f ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm
  | ask x f ih => cases x with
    | draw d => exact ((PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext ih))).trans (PMF.map_bind ..).symm
    | send m => exact sure_map rfl
abbrev plainly (r : ℕ) (s : Crs (setup Γ C)) : Moulin.Engine.Mode (bare (setup Γ C)) := Moulin.Engine.real (rules r) s
theorem plays_law_settle (w : World (setup Γ C)) (c a p) (l : L) : lawWith (tops' enter) (ofCoins (w.settle (plainly r s) c a p)) l = (settled (plainly r s) w c a p).map (·, l) := by
  rw [Moulin.Engine.settle_eq, ofCoins_map, lawWith_map, plays_law_advance, settled, PMF.map_comp, PMF.map_comp]; rfl
/-- What the channel code reads of a step. -/
def heardOf (h : Parties (setup Γ C)) (c : ℕ) (i : Party Γ.ρ) (y : Moulin.Engine.Seen (setup Γ C) × World (setup Γ C)) : Option (MoulinUnaided.EngineWire.Said (setup Γ C)) × Parties (setup Γ C) :=
  let τ := y.2.tags.head?; let d (j : Party Γ.ρ) := τ.elim 0 (·.dealing (some j))
  (y.1.map fun m => ⟨m.1, τ.map (·.echo), d⟩, ⟨y.2.runs, h.passed, update h.own c (d i)⟩)

variable (r s) (enter' : Outputs (setup Γ C) → L' → PMF L') (l : L) (l' : L')
/-- Both runs give one result, leave the states above alone, and end with `Q`. -/
def Runs (p : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ α) (h : Parties (setup Γ C)) (Q : α → Parties (setup Γ C) → Prop) : Prop := ∀ k : Keys Φ,
  Tied (fun a b => a.1 = b.1 ∧ a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 ∧ a.2.1.2 = l ∧ b.2.1.2 = l' ∧ Q a.1 a.2.1.1) (lawWith (ops r s enter) p ((h, l), k)) (lawWith (ops r s enter') p ((h, l'), k))
variable {r s enter enter' l l'} {h : Parties (setup Γ C)} {P : α → Parties (setup Γ C) → Prop} {Q : β → Parties (setup Γ C) → Prop}
theorem Runs.pure {a : α} (q : P a h) : Runs (Φ := Φ) r s enter enter' l l' (Pure.pure a) h P := fun _ => Tied.pure ⟨rfl, rfl, rfl, rfl, rfl, q⟩
theorem Runs.bind {p : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ α} {f : α → MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ β} (hp : Runs r s enter enter' l l' p h P) (hf : ∀ a h', P a h' → Runs r s enter enter' l l' (f a) h' Q) :
    Runs r s enter enter' l l' (p >>= f) h Q := fun k => by
  rw [lawWith_seq, lawWith_seq]
  refine (hp k).bind ?_
  rintro ⟨a, ⟨h₁, _⟩, k₁⟩ - ⟨_, ⟨_, _⟩, _⟩ - ⟨rfl, rfl, rfl, rfl, rfl, q⟩
  exact hf a h₁ q k₁
theorem Runs.mono {p : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ α} {P' : α → Parties (setup Γ C) → Prop} (hp : Runs r s enter enter' l l' p h P) (e : ∀ a h', P a h' → P' a h') :
    Runs r s enter enter' l l' p h P' := fun k => (hp k).mono fun _ _ _ _ t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, e _ _ t.2.2.2.2.2⟩
theorem Runs.map {p : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ α} {f : α → β} (hp : Runs r s enter enter' l l' p h fun a => Q (f a)) : Runs r s enter enter' l l' (f <$> p) h Q :=
  hp.bind fun _ _ q => .pure q
def isOp : MoulinUnaided.EngineWire.Op (bare (setup Γ C)) ⊕ MoulinUnaided.EngineWire.Prim Φ → Bool | .inl _ => true | .inr _ => false
/-- Primitives leave the runs alone. -/
theorem Runs.calm {p : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ α} {T : α → Prop} (hp : p.Calls isOp 0) (ht : Leaves T p) : Runs r s enter enter' l l' p h fun a h' => T a ∧ h' = h := by
  induction p with
  | ret a => exact .pure ⟨ht, rfl⟩
  | draw d f ih => exact fun k => Tied.draw d fun b _ => ih b (hp b) (ht b) k
  | ask x f ih =>
    rcases x with x | x
    · exact absurd hp.1 (by simp [isOp])
    · intro k
      refine Tied.bind (r := fun a b => a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ a.2.1 = (h, l) ∧ b.2.1 = (h, l')) (.both _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) ?_
      rintro ⟨a, _, k₁⟩ - ⟨_, _, _⟩ - ⟨rfl, rfl, rfl, rfl⟩
      exact ih a (hp.2 a) (ht a) k₁
theorem Runs.single {x : MoulinUnaided.EngineWire.Op (bare (setup Γ C))} {P : x.Ans → Parties (setup Γ C) → Prop} (ν : PMF (x.Ans × Parties (setup Γ C)))
    (e : ∀ {M : Type} (en : _ → M → PMF M) (m : M), lawWith (tops' en) (ofCoins (MoulinUnaided.EngineWire.parties (F := bare _) (rules r) s x h)) m = ν.map (·, m))
    (q : ∀ y ∈ ν.support, P y.1 y.2) : Runs (Φ := Φ) r s enter enter' l l' (MoulinUnaided.EngineWire.op x) h P := fun k => by
  have one {M : Type} (en : _ → M → PMF M) (m : M) : lawWith (ops r s en) (MoulinUnaided.EngineWire.op x : MoulinUnaided.EngineWire.Code _ Φ _) ((h, m), k) = ν.map fun y => (y.1, (y.2, m), k) :=
    (lawWith_call (ops r s en) (.inl x) _).trans (by rw [ops_op, e, PMF.map_comp]; rfl)
  rw [one, one]
  exact .both _ fun y hy => ⟨rfl, rfl, rfl, rfl, rfl, q y hy⟩
def looks (h : Parties (setup Γ C)) := h.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
theorem Runs.look : Runs (Φ := Φ) r s enter enter' l l' (MoulinUnaided.EngineWire.op .look) h fun y h' => y = looks h ∧ h' = h :=
  Runs.single (.pure (looks h, h)) (fun _ _ => sure_map rfl) fun _ hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ⟨rfl, rfl⟩
theorem Runs.start {j t W} : Runs (Φ := Φ) r s enter enter' l l' (MoulinUnaided.EngineWire.op (.start j t W)) h fun y h' =>
    (¬ (sheet h).Starts (rules r) j t ∧ y = none ∧ h'.runs = h.runs) ∨ (sheet h).Starts (rules r) j t ∧ ∃ x z, Next ((plainly r s).steps (rules r) { s with W := W } h.runs.length j t x).run z ∧
      x ∈ (Moulin.Engine.lawD false (Moulin.Engine.drawn j)).support ∧
      (y, h') = heardOf h h.runs.length j (((sheet h).push (.fresh j t x)).after (plainly r s) h.runs.length (.fresh j t x) z) := by
  by_cases hs : (sheet h).Starts (rules r) j t
  · refine Runs.single ((Moulin.Engine.lawD false (Moulin.Engine.drawn j)).bind fun x => (settled (plainly r s) ((sheet h).push (.fresh j t x)) h.runs.length (.fresh j t x)
      ((plainly r s).steps (rules r) { s with W := W } h.runs.length j t x)).map (heardOf h h.runs.length j)) (fun en m => ?_) fun y hy => ?_
    · show lawWith _ (ofCoins (heardOf h h.runs.length j <$> Moulin.Engine.answer (rules r) _ (plainly r s) (.start j t) (sheet h))) m = _
      rw [ofCoins_map, lawWith_map, Moulin.Engine.answer_start _ _ _ hs, ofCoins_bind', lawWith_seq, plays_law_advance, upTo_quiet (Moulin.Engine.Quiet.drawn j), PMF.map_comp, PMF.bind_map,
        PMF.map_bind, PMF.map_bind, show (decide ((Moulin.Engine.honest t.old).head? = some j) && (plainly r s).exact (sheet h).runs.length) = false from Bool.and_false _]
      refine congrArg _ (funext fun x => ?_)
      simp only [comp]
      rw [plays_law_settle, PMF.map_comp, PMF.map_comp]; rfl
    · obtain ⟨x, hx, h1⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨_, h2, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      exact .inr ⟨hs, x, z, next_upTo hz, hx, rfl⟩
  · refine Runs.single (.pure (heardOf h h.runs.length j (none, sheet h))) (fun en m => ?_) fun y hy => ?_
    · show lawWith _ (ofCoins (heardOf h h.runs.length j <$> Moulin.Engine.answer (rules r) _ (plainly r s) (.start j t) (sheet h))) m = _
      rw [Moulin.Engine.answer_start_not _ _ _ hs]; exact sure_map rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .inl ⟨hs, rfl, rfl⟩
theorem Runs.step {c x held v y a} (ha : h.runs[c]? = some a) : Runs (Φ := Φ) r s enter enter' l l' (MoulinUnaided.EngineWire.op (.step c x held v y)) h fun m h' =>
    (a.wait = none ∧ m = none ∧ h' = h) ∨ ∃ e k b g z, a.wait = some (e, k) ∧ Took { a with kept := none } { b with kept := none } x ∧ b.kept = a.kept ∧ b.first = a.first ∧ b.rest = a.rest ∧
      g.body = x.body ∧ (e ≠ some .four → g.g = 0) ∧ Next (k g).run z ∧ (m, h') = heardOf h c a.party ((sheet h).after (plainly r s) c b z) := by
  rcases hw : a.wait with _ | ⟨e, k⟩
  · refine Runs.single (.pure (none, h)) (fun en m => ?_) fun y hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .inl ⟨rfl, rfl, rfl⟩
    simp only [MoulinUnaided.EngineWire.parties, ha, hw]; exact sure_map rfl
  let given := if e = some .one then if a.party ∈ a.dg.1.new then y + (if a.party ∈ a.dg.1.old then h.own c else 0) else 0 else a.given
  let coin : Moulin.Engine.Coins _ := if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0)
  let b : Lane (setup Γ C) := { a with dg := (a.dg.1, x :: a.dg.2), given := given }
  let g : Moulin.Engine.Got (setup Γ C) := ⟨x.body, held, given, coin, if e = some .four then v.2 else 0, none⟩
  refine Runs.single ((settled (plainly r s) (sheet h) c b (k g)).map (heardOf h c a.party)) (fun en m => ?_) fun y hy => ?_
  · simp only [MoulinUnaided.EngineWire.parties, ha, hw]
    show lawWith _ (ofCoins (heardOf h c a.party <$> (sheet h).settle (plainly r s) c b (k g))) m = _
    rw [ofCoins_map, lawWith_map, plays_law_settle, PMF.map_comp, PMF.map_comp]; rfl
  · obtain ⟨_, h2, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    exact .inr ⟨e, k, b, g, z, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, fun n => if_neg n, next_upTo hz, rfl⟩

/-! ## Programs of primitives -/
theorem plays_calm_prim (x : MoulinUnaided.EngineWire.Prim Φ) : (prim x : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ _).Calls isOp 0 := ⟨le_rfl, fun _ => trivial⟩
theorem plays_calm_tested (i e d x tags) : (tested i e d x tags : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ _).Calls isOp 0 := by
  unfold tested
  exact Prog.Calls.map (calls_mapM (fun j => by exact plays_calm_prim _) _)
theorem plays_calm_hear (i d x sum tags e) : (hear i d x sum tags e : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ _).Calls isOp 0 := by
  cases e with
  | none => trivial
  | some e =>
    refine (plays_calm_tested i e d _ _).bind_le (b := 0) (fun ok => .ite (.ite ?_ ?_) trivial) le_rfl
    · refine (plays_calm_prim _).bind_le (b := 0) (fun v => ?_) le_rfl
      cases v with
      | none => trivial
      | some v => exact .ite ((plays_calm_prim _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((plays_calm_prim _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem plays_calm_emit (i d) (m : MoulinUnaided.EngineWire.Said (setup Γ C)) : (emit i d m : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ _).Calls isOp 0 := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Φ.Tag → MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ (MoulinUnaided.EngineWire.Message Φ)} (hk : ∀ y, (k y).Calls isOp 0) : Prog.Calls isOp
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact plays_calm_prim _) _) hk le_rfl
  have last {k : List Moulin.Engine.Dealt → MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ (MoulinUnaided.EngineWire.Message Φ)} (hk : ∀ y, (k y).Calls isOp 0) : Prog.Calls isOp
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (MoulinUnaided.EngineWire.nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact plays_calm_prim _) _) hk le_rfl
  refine .ite ((plays_calm_prim _).map.bind_le (b := 0) (fun x => ?_) le_rfl) ?_
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
theorem Runs.emit {i d} {m : MoulinUnaided.EngineWire.Said (setup Γ C)} : Runs (Φ := Φ) r s enter enter' l l' (emit i d m) h fun y h' => (m.echo = none → y.body = m.body ∧ y.listed = []) ∧ h' = h := by
  by_cases e : m.echo = none
  · obtain ⟨body, _, dealing⟩ := m; cases e; exact .pure ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
  · exact (Runs.calm (plays_calm_emit i d m) (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _)).mono fun _ _ q => ⟨fun n => absurd n e, q.2⟩

end Glaze.Game.Joined.OnEngine.Wire
