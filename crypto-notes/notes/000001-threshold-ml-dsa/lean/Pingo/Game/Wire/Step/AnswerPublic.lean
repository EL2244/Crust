import Pingo.Game.Wire.Logic
import Pingo.Game.Wire.Tables.Clash
import Pingo.Game.Inner.Ledger.Seats

/-! # Pingo: the public tests of the step Answer -/
noncomputable section
namespace Pingo.Game.Answer
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β ι : Type} {g : Table Γ}

/-- The steps call oracles alone, and `P` holds of their value and of each record that holds their calls. -/
def Shows (g : Table Γ) (c : Acts Γ α) (P : α → Rec Γ → Prop) : Prop :=
  ∃ a l, Pub g c a l ∧ ∀ s L, (∀ z ∈ l, Knows g s L z) → P a L
namespace Shows
variable {c : Acts Γ α} {P P' : α → Rec Γ → Prop}
theorem mono (h : Shows g c P) (k : ∀ a L, P a L → P' a L) : Shows g c P' :=
  let ⟨a, l, p, q⟩ := h; ⟨a, l, p, fun s L m => k _ _ (q s L m)⟩
theorem pure (a : α) : Shows g (pure a) fun b _ => a = b := ⟨a, [], .pure a, fun _ _ _ => rfl⟩
theorem bind {f : α → Acts Γ β} {Q : α → β → Rec Γ → Prop} (h : Shows g c P) (k : ∀ a, Shows g (f a) (Q a)) :
    Shows g (c >>= f) fun b L => ∃ a, P a L ∧ Q a b L :=
  let ⟨a, _, p, q⟩ := h; let ⟨b, _, p', q'⟩ := k a
  ⟨b, _, p.bind p', fun s L m => ⟨a, q s L fun z e => m z (List.mem_append_left _ e), q' s L fun z e => m z (List.mem_append_right _ e)⟩⟩
theorem every [Fintype ι] {f : ι → Acts Γ α} {P : ι → α → Rec Γ → Prop} (h : ∀ i, Shows g (f i) (P i)) :
    Shows g (every f) fun v L => ∀ i, P i (v i) L := by
  choose a l p q using h
  obtain ⟨l', p', m'⟩ := Pub.every p
  exact ⟨a, l', p', fun s L m i => q i s L fun z e => m z ((m' z).2 ⟨i, e⟩)⟩
theorem dig (p : Point Γ) : Shows g (dig p) fun d L => L.Gave p d := ⟨_, _, .dig p, fun _ _ m => (m _ List.mem_cons_self).2⟩
theorem twist (tr b k i) : Shows g (hash (.twist tr b k i)) fun w L => L.Has (.other (.twist tr b k i)) w :=
  ⟨_, _, .hash _, fun _ _ m => (m _ List.mem_cons_self).2⟩
theorem fips (y) : Shows g (hash (.fips y)) fun o L => ⟨.fips y, o⟩ ∈ L ∧ o = hashOn g y :=
  ⟨_, _, .hash _, fun _ _ m => ⟨m _ List.mem_cons_self, rfl⟩⟩
theorem view (v : View Γ) : Shows g (onOracles (call (R := Ora.Ans) (.view v))) fun a L => L.Has (.view v) a :=
  ⟨_, _, .onOracles (.call _), fun _ _ m => (m _ List.mem_cons_self).2⟩
theorem climb (pid b i) : ∀ (l : List Dig) (p x), Shows g (climb (nodeOf pid b i) p x l) fun r L => L.Climbs pid b i p x l r
  | [], _, _ => pure _
  | y :: l, p, x => by
    unfold Pingo.climb Rec.Climbs
    split_ifs <;> exact (dig _).bind (climb pid b i l _)
end Shows

theorem has_calls {L : Rec Γ} {z : Ora Γ} {a : z.Ans} (h : L.Has z a) : ⟨z, a⟩ ∈ L.calls := List.mem_filterMap.2 ⟨_, h, rfl⟩
theorem trace_levels : ∀ (r n : ℕ) (d : Dig) (v : Fin r → F × F), ∃ a l, Trace g (Folding.levels (S := Γ.shape) r n d v) a l ∧
    a.1 0 = d ∧ ∀ s L, (∀ z ∈ l, Knows g s L z) → ∀ i : Fin r, L.Has (.level (n + i) (a.1 i.castSucc) (v i)) (a.1 i.succ, a.2 i)
  | 0, _, _, _ => ⟨_, _, .pure _, rfl, fun _ _ _ i => i.elim0⟩
  | r + 1, n, d, v => by
    obtain ⟨a, l, t, e, k⟩ := trace_levels r (n + 1) (g (.level n d (v 0))).1 (Fin.tail v)
    refine ⟨_, _, (Trace.call _).bind (t.bind (.pure _)), rfl, fun s L m i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · have := (m _ List.mem_cons_self).2
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, e]
      exact this
    · have := k s L (fun z e => m z (by simp [e])) i
      rw [add_assoc, add_comm 1] at this
      exact this
theorem Shows.coins (π : Folding.Proof Γ.shape F) : Shows g (onOracles (Folding.coins π)) fun u L => Folding.Chain L.calls π u := by
  obtain ⟨a, l, t, e, k⟩ := trace_levels (g := g) 9 0 (g (.first π.y)).1 π.v
  refine ⟨_, _, .onOracles ((Trace.call _).bind (t.bind ((Trace.call _).bind (.pure _)))), fun s L m => ⟨?_, fun i => ?_, ?_⟩⟩
  · have := has_calls (m _ List.mem_cons_self).2
    dsimp only; rw [e]; exact this
  · have := has_calls (k s L (fun z e => m z (by simp [e])) i)
    rwa [zero_add] at this
  · exact has_calls (m (.last _ π.x) (by simp)).2

/-- What the tests on one proof show. -/
theorem Shows.checked (Y : Layout Γ) (j : Place Γ) (x : Pool Γ) (m tr b k ct c o p π) :
    Shows g (checked Y j x m tr b k ct c o p π) fun r L => ∃ w u, L.Has (.other (.twist tr b k (Y.S p))) w ∧
      Folding.Chain L.calls ⟨⟨⟨x.pid, b, Y.S p, ct, k, c.ct⟩, o, π.leaf, π.later⟩, π.pairs, π.last⟩ u ∧
      r.2 = ⟨⟨x.pid, b, Y.S p, ct, k, c.ct⟩, publicOf c.c w o, p, ((m p).kappa (turnOf j b)).getD 0, π, u⟩ ∧
      (r.1 → (⟨((m p).kappa (turnOf j b)).getD 0, π.leaf, π.later⟩ : Sent).Lengths Γ.row ∧ L.Opens Y m x.pid b k p π.leaf ∧
        ¬ Γ.tw.void w) := by
  refine ((dig _).bind fun d => (climb ..).bind fun r => (twist ..).bind fun w => (coins _).bind fun u => pure _).mono ?_
  rintro _ L ⟨d, hd, r, hr, w, hw, u, hu, rfl⟩
  refine ⟨w, u, hw, hu, rfl, fun ⟨a, e, b, c⟩ => ⟨a, ⟨_, d, _, r, hd, e, b, ?_⟩, c⟩⟩
  rwa [← e, List.take_length, e] at hr

/-- What a signer has found of the view `v` when it calls its vault. -/
structure Shown (L : Rec Γ) (Y : Layout Γ) (pid tr : Dig) (m : Place Γ → Roots Γ) (b : Serial) (v : View Γ) (vw : Dig) (γ : Slot Γ → F)
    (item : Slot Γ → Item Γ) : Prop where
  view : L.Has (.view v) (vw, γ)
  item : ∀ p, let z := item p
    L.Reads Y v p z ∧ (⟨z.κ, z.π.leaf, z.π.later⟩ : Sent).Lengths Γ.row ∧ L.Opens Y m pid b v.k z.p z.π.leaf ∧
    (m z.p).kappa (turnOf z.p b) = some z.κ ∧ ∃ w, L.Has (.other (.twist tr b v.k (Y.S z.p))) w ∧ ¬ Γ.tw.void w
end Pingo.Game.Answer
