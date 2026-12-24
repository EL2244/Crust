import Refine.MoulinHelped.Join.KeepsFrame
import Refine.MoulinHelped.Join.Moves
open MoulinHelped
/-! # Calls of the oracles and new committees keep the tie -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

theorem tied_first (seeds : Party G → Dig) : Tied k X Ready Signs 0 { seeds := seeds } ({}, []) (firstAt k seeds) := by
  have A := apart_of_nil (s := firstAt k seeds) rfl
  have no {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := fun _ h => nomatch h
  exact ⟨⟨A.1, A.2, coreBare_init rfl, ⟨no, no⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, List.nodup_nil, no, rfl, rfl, fun _ _ _ h => (nomatch h),
    fun _ _ _ _ h => (nomatch h), ⟨rfl, rfl⟩, no, .nil, .nil, no, no, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
    fun _ _ _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), no, no⟩
theorem tied_ora (T : Tied k X Ready Signs n w t s) (z) : Kept' k X Ready Signs n w t s ch u (.ora z) := ⟨rfl, T⟩
theorem tied_fn (T : Tied k X Ready Signs n w t s) (f) : Kept' k X Ready Signs n w t s ch u (.fn f) := by
  have e : relayAt k X ch (.fn f) t s ⟨List.ofFn u, 0⟩ = ((X.call f, t), s, ⟨List.ofFn u, 0⟩) := by
    show (let y := realAt k X ch (.fn f) s ⟨List.ofFn u, 0⟩; ((y.1, t), y.2)) = _
    unfold realAt; rw [wire_fn]; rfl
  unfold Kept'
  rw [e]
  exact ⟨rfl, T⟩
theorem Env.c32 (E : Env k X Ready Signs M) {ρ} (h : (G.members ρ).Nonempty) :
    (1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ) ∧ G.minBatch ρ ≤ #(G.members ρ) ∧ G.params ρ = .c32 ∧ #(G.members ρ) ≤ 128 := by
  obtain ⟨a, b⟩ := E.laid.ok
  obtain ⟨m, -, c⟩ := b ρ
  obtain ⟨c1, c2, c3⟩ := c.resolve_left h.ne_empty
  refine ⟨c1, c2, c3, ?_⟩
  have := Finset.card_le_card_of_injOn (s := G.members ρ) (t := Icc 1 128) G.point (fun j _ => by simpa using a j) m.injOn
  simpa using this
theorem tied_committee (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (ρ y) : Kept' k X Ready Signs n w t s ch u (.committee ρ y) := by
  unfold Kept'
  show (w.register k ρ y).1 = _ ∧ Tied k X Ready Signs (n + 1) (w.register k ρ y).2 _ _
  unfold World.register
  by_cases hρ : (G.members ρ).Nonempty
  swap
  · have e : relayAt k X ch (.committee ρ y) t s ⟨List.ofFn u, 0⟩ = ((none, t), s, ⟨List.ofFn u, 0⟩) := by
      unfold relayAt; simp only [relayed, if_neg hρ]; rfl
    rw [e, if_neg fun c => hρ c.2.2.1]
    exact ⟨rfl, T.more⟩
  obtain ⟨c1, c2, c3, c4⟩ := E.c32 hρ
  replace c2 := max_le_iff.1 c2
  have e : relayAt k X ch (.committee ρ y) t s ⟨List.ofFn u, 0⟩ = (let g := wireAt k X ch (.committee ρ y) s.1.1 (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩
      ((g.1, t), joined g.2.1, g.2.2)) := by
    unfold relayAt; simp only [relayed, if_pos hρ]; rfl
  have pk : s.1.1.pk = fun j => (k.K.gen (w.seeds j)).1 := T.seeds ▸ T.well.wirePk
  have W := T.well.move (ch := ch) (.committee ρ y) nofun ⟨List.ofFn u, 0⟩ _ rfl
  rw [e]
  rw [wire_committee] at W ⊢
  dsimp only at W ⊢
  have same : (y.take 4 = [G.threshold ρ, #(G.members ρ), Up.most (G.params ρ) + 40, G.f ρ].map (.ofNat 256) ∧ y.length = 4 + 1568 * #(G.members ρ) + 96 ∧
      ((List.range #(G.members ρ)).map fun p => (y.drop (4 + 1568 * p)).take 1568).Nodup ∧ List.ofFn (X.hashOf "cohort" [y]) ∉ s.1.1.barred ∧
      (∀ x ∈ s.1.1.committees, x.1 ≠ ρ ∧ x.2.1 ≠ y) ∧ ∀ j ∈ G.members ρ,
        if j ∈ G.corrupt then ∀ i, (y.drop (4 + 1568 * (G.point j - 1))).take 1568 ≠ s.1.1.pk (k.host i)
        else (y.drop (4 + 1568 * (G.point j - 1))).take 1568 = s.1.1.pk (k.host j)) ↔
      (Formed (G.threshold ρ) #(G.members ρ) (G.f ρ) y ∧ (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ y) ∧ (G.members ρ).Nonempty ∧ ∀ j ∈ G.members ρ,
        if j ∈ G.corrupt then ∀ i, keyIn y j ≠ (k.K.gen (w.seeds (k.host i))).1 else keyIn y j = (k.K.gen (w.seeds (k.host j))).1) := by
    rw [c3, T.well.barred, T.committees, pk]
    simp only [Formed, keyIn, List.not_mem_nil, not_false_eq_true, true_and, List.forall_mem_map, hρ, and_assoc]
    rfl
  by_cases c : Formed (G.threshold ρ) #(G.members ρ) (G.f ρ) y ∧ (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ y) ∧ (G.members ρ).Nonempty ∧ ∀ j ∈ G.members ρ,
      if j ∈ G.corrupt then ∀ i, keyIn y j ≠ (k.K.gen (w.seeds (k.host i))).1 else keyIn y j = (k.K.gen (w.seeds (k.host j))).1
  swap
  · rw [if_neg c, if_neg (mt same.1 c)]
    exact ⟨rfl, T.more⟩
  rw [if_pos c]
  rw [if_pos (same.2 c)] at W ⊢
  have short : y.length < 2 ^ 60 := by rw [c.1.2.1]; omega
  obtain ⟨v, hv, ev⟩ := w.after_spec (E.storage.committee (slice y)) fun
    | some c => (some [], { w with committees := (ρ, y, c) :: w.committees }) | none => (none, w)
  erw [ev]
  simp only [bytes_of_slice E.bits short] at hv
  have t0 : (y.getD 0 0).val = G.threshold ρ ∧ (y.getD 1 0).val = #(G.members ρ) ∧ (y.getD 3 0).val = G.f ρ := by
    have h := c.1.1
    rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, y⟩⟩⟩⟩ <;> simp at h ⊢
    rw [h.1, h.2.1, h.2.2.2]
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  rw [t0.1, t0.2.1, t0.2.2, if_pos ⟨c1.1, c1.2, by omega, by omega, c4, c.1⟩] at hv
  obtain ⟨cm, rfl, b1, b2⟩ := hv
  obtain ⟨W, F, L⟩ := W rfl rfl rfl
  have g : Grown Ready Signs t.2 none w s { w with committees := (ρ, y, cm) :: w.committees } _ :=
    .of_framed F T.well.names rfl (List.subset_cons_self _ _) rfl rfl rfl (List.prefix_refl _) rfl rfl rfl
  refine ⟨rfl, T.next g W T.whole T.count (congrArg (_ :: ·) T.committees) (List.nodup_cons.2 ⟨fun m => ?_, T.once⟩) (fun x hx => ?_) T.links T.seen
    (fun c e r a b => .inl ⟨nofun, a, b⟩) T.distinct T.lengths (fun x h => .inl h) (T.started.imp fun _ _ h => h.grow g) (fun τ h => .inl h)
    (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (T.runs.trans (Nat.le_succ _)) T.led T.rings (T.met.trans (by omega))
    (T.extra.same rfl rfl fun _ h => .inl h)⟩
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 m
    exact (c.2.1 x hx).1 e
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ⟨⟨b1, c.1, hρ, b2, c3⟩, fun j hj hC => by have := c.2.2.2 j hj; rwa [if_neg hC] at this⟩
    · exact .inl hx
end Refine.Helped
