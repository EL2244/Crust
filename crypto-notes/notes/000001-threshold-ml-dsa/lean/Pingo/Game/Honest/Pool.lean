import Pingo.Game.Honest.Rounds

/-! # Pingo, an honest run: steps 1 to 4 -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {Y : Crew Γ} {w w' : World Γ}
namespace Crew

/-- What the pool gives. -/
def Made (Y : Crew Γ) (w : World Γ) : Honest.Made Γ → Prop
  | .fault => False
  | .unfit pid m => (∃ j, m j = none) ∧ ∀ j, m j = none → ∃ n t, Y.J.L.Uses n ∧ Γ.Active n j ∧
      ¬ Relation.Fits (Relation.kappaSize + Γ.row.extra) (kappaOf w.z.tapes Y.J.L (Y.part (Y.J.L.S j) (Y.J.L.team n)) pid n j t)
  | .ready x => x.coins = w.z.coins x.pid Y.J.L ∧ ∀ j, (x.m j).kappa = (Y.X j).kappas w.z.tapes x.pid ∧
      Y.At w j (.ready (Y.pool x (Y.B w j)) x.m x.tr) ∧
      ∀ b < Y.J.L.blocks, (Y.X j).Rooted w.z.tapes x.pid b ((x.m j).root b) (Y.B w j b) (Y.V w j)
theorem can_passes {pid : Dig} {v} (none : ∀ i, w.z.passed pid Y.J.L i = none)
    (all : ∀ j, Y.J.L.S j ∉ Y.C → w.z.started pid Y.J.L (Y.J.L.S j))
    (c : Can Y.rel (every (β := Option Unit) fun j => resource (.pass pid Y.J.L (Y.J.L.S j) Y.J.dig)) w v w') :
    (∀ j, w'.z.passed pid Y.J.L (Y.J.L.S j) = some Y.J.dig) ∧ w'.st = w.st ∧ w'.begun = w.begun ∧ w'.z.started = w.z.started :=
  c.every (σ := World Γ) (Pre := fun j s => s.z.passed pid Y.J.L (Y.J.L.S j) = .none ∧ s.z.started = w.z.started)
    (Post := fun j _ s => s.z.passed pid Y.J.L (Y.J.L.S j) = some Y.J.dig)
    (L := fun s t => t.st = s.st ∧ t.begun = s.begun ∧ t.z.started = s.z.started) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩) (fun j s r t e k => by
      obtain ⟨-, rfl⟩ := (can_call.1 k).2 rfl
      simp only [Ideal.answer]
      rw [if_pos ⟨trivial, by rw [e.2]; exact all, e.1⟩]
      refine ⟨by simp, ⟨trivial, trivial, rfl⟩, fun j' n => ?_⟩
      have n' : Y.J.L.S j' ≠ Y.J.L.S j := fun e => n (Y.J.L.S.injective e)
      simp [n']) fun j => ⟨none _, rfl⟩
theorem unfit {j : Place Γ} {T : Tapes Γ} {pid : Dig} {m : Roots Γ} (e : m.kappa = (Y.X j).kappas T pid)
    (r : ∀ b, (m.root b).isSome ↔ b < Y.J.L.blocks ∧ Γ.Active b j) (h : ¬ m.Shaped Y.J.L j) : ∃ n t, Y.J.L.Uses n ∧ Γ.Active n j ∧
      ¬ Relation.Fits (Relation.kappaSize + Γ.row.extra) (kappaOf T Y.J.L (Y.part (Y.J.L.S j) (Y.J.L.team n)) pid n j t) := by
  by_contra k
  refine h ⟨fun n => ?_, r⟩
  rw [e, Ctx.kappas]
  split_ifs with a
  · exact ⟨by simp [a], fun v hv t => by cases hv; by_contra f; exact k ⟨n, t, a.1, a.2, f⟩⟩
  · exact ⟨by simpa using a, by simp⟩
theorem can_pool (fit : Y.J.Fit Y.C) (s : Y.Store w) (fresh : ∀ i n, ¬ w.begun i n) (none : ∀ p i, w.z.passed p Y.J.L i = none)
    {made : Honest.Made Γ} (c : Can Y.rel Y.J.pool w made w') : (∀ i, ¬ w'.begun i 1) ∧ Y.Made w' made := by
  obtain ⟨⟨sz, -, -⟩, -, few, f₁, f₂, -⟩ := fit
  rw [Job.pool] at c
  -- Name
  obtain ⟨v₁, w₁, r₁, c₁⟩ := can_bind.1 c
  obtain ⟨z₁, b₁, -, p₁⟩ := can_round injective_id (I := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (Step := fun j o q _ => ∃ x, o = some (.fresh x) ∧ q.desk.pool 0 = some ⟨Y.J.L, j, .named x⟩) (fun _ _ _ _ _ _ => id)
    (fun _ _ => fresh _ _) (fun j z o q z' _ k => let ⟨a, _, b⟩ := can_name ⟨f₁, f₂⟩ k; ⟨a.symm, b⟩) r₁
  choose _ q₁ list e₁ a₁ using p₁
  have s₁ := s.next r₁
  rw [needs_some (u := list) fun j => by rw [q₁, e₁]; rfl] at c₁
  -- Coins
  obtain ⟨v₂, w₂, r₂, c₂⟩ := can_bind.1 c₁
  obtain ⟨z₂, b₂, p₂⟩ := round_pool (I := fun z z' => z'.passed = z.passed ∧ ∀ p M i, z.started p M i → z'.started p M i)
    (fun _ => ⟨rfl, fun _ _ _ => id⟩) (fun _ _ _ a b => ⟨b.1.trans a.1, fun p M i k => b.2 p M i (a.2 p M i k)⟩)
    (Step := fun j o u _ z => o = some .done ∧ u = .started (digOf Y.g (.pool Y.J.L list)) ∧
      (Y.J.L.S j ∉ Y.C → z.started (digOf Y.g (.pool Y.J.L list)) Y.J.L (Y.J.L.S j)))
    (fun _ _ _ _ _ _ i k => ⟨k.1, k.2.1, fun n => i.2 _ _ _ (k.2.2 n)⟩) s₁ a₁ rfl (fun j z o u t _ k => by
      rw [pooling, if_pos rfl] at k
      obtain ⟨_, t', k₁, k₂⟩ := can_bind.1 ((gives_dig _).seq.1 k)
      obtain ⟨e, rfl⟩ := can_pure.1 k₂
      rw [(can_start k₁).2]
      exact ⟨⟨rfl, fun _ _ _ => .inl⟩, congrArg Prod.fst e, congrArg Prod.snd e, fun n => .inr ⟨rfl, rfl, rfl, n⟩⟩) r₂
  choose _ _ q₂ a₂ e₂ u₂ st₂ using p₂
  rw [needs_some (u := fun _ => ()) fun j => by rw [q₂, e₂]; rfl] at c₂
  replace c₂ := (gives_oracle _).seq.1 c₂
  generalize hp : digOf Y.g (.pool Y.J.L list) = pid at u₂ st₂
  rw [show Y.g (.other (.digest (.pool Y.J.L list))) = pid from hp] at c₂
  obtain ⟨_, w₃, r₃, c₃⟩ := can_bind.1 c₂
  obtain ⟨pass, st₃, b₃, z₃⟩ := can_passes (fun i => by rw [z₂.1, ← z₁, none]) st₂ r₃
  obtain ⟨j₀, h₀⟩ : ∃ j, Y.J.L.S j ∉ Y.C := by
    by_contra k
    have := card_le_card_of_injOn Y.J.L.S (s := univ) (t := Y.C) (fun j _ => by simpa using not_exists.1 k j) Y.J.L.S.injective.injOn
    simp at this; omega
  obtain ⟨d, w₄, r₄, c₄⟩ := can_bind.1 c₃
  obtain ⟨rfl, rfl⟩ := (can_call.1 r₄).2 rfl
  have s₃ := (s₁.next r₂).next r₃
  rw [show (some (w₃.z.answer (· ∈ Y.C) .none (.peek pid Y.J.L)).1).bind id = some (w₃.z.coins pid Y.J.L) from
    if_pos ⟨_, z₃ ▸ st₂ j₀ h₀⟩, Option.elim_some] at c₄
  -- Roots
  obtain ⟨v₅, w₅, r₅, c₅⟩ := can_bind.1 c₄
  obtain ⟨z₅, b₅, p₅⟩ := round_pool (w := w₃) (u := fun _ => .started pid) (I := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (Step := fun j o u v _ => ∃ m : Roots Γ, m.kappa = (Y.X j).kappas w₃.z.tapes pid ∧
      (∀ b, (m.root b).isSome ↔ b < Y.J.L.blocks ∧ Γ.Active b j) ∧ (¬ m.Shaped Y.J.L j ∧ o = .none ∨ m.Shaped Y.J.L j ∧
        o = some (.roots m) ∧ ∃ blk, u = .rooted ⟨pid, Y.J.dig, w₃.z.coins pid Y.J.L, blk⟩ m ∧
        ∀ b < Y.J.L.blocks, (Y.X j).Rooted w₃.z.tapes pid b (m.root b) (blk b) v))
    (fun _ _ _ _ _ _ _ => id) s₃ (fun j => by rw [At, st₃, ← u₂ j]; exact a₂ j) rfl (fun j z o u t i k => by
      subst i
      rw [pooling] at k
      replace k := (gives_result (X := Y.X j) pid).seq.1 k
      rw [pass j] at k
      exact (can_roots (X := Y.X j) k).imp_left Eq.symm) r₅
  choose o₅ u₅ q₅ a₅ m κ root e₅ using p₅
  have b₅' i : ¬ w₅.begun i 1 := fun k => (b₁ i 1 (b₂ i (b₃ ▸ b₅ i k))).elim (fresh i 1) one_ne_zero
  by_cases all : ∀ j, (m j).Shaped Y.J.L j
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 all
    have n j (hj : ¬ (m j).Shaped Y.J.L j) : v₅ j = .none := by rw [q₅, ((e₅ j).resolve_right fun k => hj k.1).2]; rfl
    rw [needs_none (n j hj)] at c₅
    obtain ⟨rfl, rfl⟩ := can_pure.1 c₅
    refine ⟨b₅', ⟨j, n j hj⟩, fun j e => z₅ ▸ unfit (κ j) (root j) fun k => ?_⟩
    rw [q₅, ((e₅ j).resolve_left fun k' => k'.1 k).2.1] at e
    cases e
  replace e₅ j := ((e₅ j).resolve_left fun k => k.1 (all j)).2
  choose e₅ blk u₅' rooted using e₅
  rw [needs_some (u := m) fun j => by rw [q₅, e₅]; rfl] at c₅
  -- Toss
  have s₅ := s₃.next r₅
  obtain ⟨v₆, w₆, r₆, c₆⟩ := can_bind.1 c₅
  obtain ⟨z₆, b₆, p₆⟩ := round_pool (I := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (Step := fun j o u v _ => let lst := digOf Y.g (.list pid m); let y := Γ.places.point (cellsAt w₅.z.tapes Y.J.L (.elem (.toss lst))) j
      o = some (.point y) ∧ u = .tossed ⟨pid, Y.J.dig, w₃.z.coins pid Y.J.L, blk j⟩ m lst y ∧ v = Y.V w₅ j)
    (fun _ _ _ _ _ _ _ => id) s₅ (fun j => u₅' j ▸ a₅ j) rfl (fun j z o u t i k => by
      subst i
      rw [pooling, if_pos ⟨rfl, all⟩] at k
      replace k := (gives_toss (X := Y.X j) _).seq.1 ((gives_dig _).seq.1 k)
      obtain ⟨e, rfl⟩ := can_pure.1 k
      exact ⟨rfl, congrArg Prod.fst e, congrArg Prod.snd e, rfl⟩) r₆
  choose _ _ q₆ a₆ e₆ u₆ V₆ using p₆
  rw [needs_some (u := Γ.places.point (cellsAt w₅.z.tapes Y.J.L (.elem (.toss (digOf Y.g (.list pid m))))))
    fun j => by rw [q₆, e₆]; rfl] at c₆
  -- Ready
  obtain ⟨v₇, w₇, r₇, c₇⟩ := can_bind.1 c₆
  obtain ⟨z₇, b₇, p₇⟩ := round_pool (I := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (Step := fun j o u v _ => o = some .done ∧ u = .ready ⟨pid, Y.J.dig, w₃.z.coins pid Y.J.L, blk j⟩ m (digOf Y.g
      (.turn (digOf Y.g (.list pid m)) Y.J.dig (w₃.z.coins pid Y.J.L)
        (coefficients (Γ.places.point (cellsAt w₅.z.tapes Y.J.L (.elem (.toss (digOf Y.g (.list pid m))))))))) ∧ v = Y.V w₆ j)
    (fun _ _ _ _ _ _ _ => id) (s₅.next r₆) (fun j => u₆ j ▸ a₆ j) rfl (fun j z o u t i k => by
      subst i
      rw [pooling, if_pos (coefficients_pass (by omega) _ j)] at k
      replace k := (gives_dig _).seq.1 k
      obtain ⟨e, rfl⟩ := can_pure.1 k
      exact ⟨rfl, congrArg Prod.fst e, congrArg Prod.snd e, rfl⟩) r₇
  choose _ _ q₇ a₇ e₇ u₇ V₇ using p₇
  rw [needs_some (u := fun _ => ()) fun j => by rw [q₇, e₇]; rfl] at c₇
  replace c₇ := (gives_oracle _).seq.1 ((gives_oracle _).seq.1 c₇)
  obtain ⟨rfl, rfl⟩ := can_pure.1 c₇
  have z : w'.z = w₃.z := (z₅.trans (z₆.trans z₇)).symm
  refine ⟨fun i k => b₅' i (b₆ i (b₇ i k)), by rw [z], fun j => ?_⟩
  have a := u₇ j ▸ a₇ j
  rw [z, a.B, V₇, V₆]
  exact ⟨κ j, a, rooted j⟩
end Crew
end Pingo.Honest
