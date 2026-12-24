import Spec.Shrincs.Member
/-! A SHRINCS key meets the five conditions. -/
namespace Upgrade.Shrincs
open ManyKeys Scheme

/-- The key with the choices `B`. -/
@[reducible] noncomputable def key (n tries : ℕ) (B : Build) : Key Word where
  toScheme := scheme n tries
  dfn := B.dfn n tries
  rank := Pos.rank
  limit := B.limit
  out_eq {p t} h := by
    rcases p with ⟨k, c, j⟩ | ⟨l, t, j, i⟩ | _ | ⟨t, k, j, i⟩ | _ | ⟨k, c, j⟩ | ⟨j, i⟩ <;> simp only [Build.dfn] at h <;>
      (try cases j using Fin.cases) <;> (repeat' split at h) <;> (try simp at h) <;> (try cases h) <;> rfl
  earlier {p t} i h := by
    rcases p with ⟨k, c, j⟩ | ⟨l, t, j, i⟩ | _ | ⟨t, k, j, i⟩ | _ | ⟨k, c, j⟩ | ⟨j, i⟩ <;> simp only [Build.dfn] at h <;>
      (try cases j using Fin.cases) <;> (repeat' split at h) <;> (try simp at h) <;> (try cases h) <;>
      simp [Pos.rank, Tw.ins]
    omega
  own {p p' a} h h' := by
    have f : ∀ p, B.dfn n tries p = .prf a → p = match (generalizing := false) a with
        | .wotsTwPrf k c => .wotsTwLink k c 0 | .forsPrf t k i => .forsSk t k i
        | .wotsCPrf p c => .wotsCLink p c 0 | .pruned l t z i => .xmssNode l t z i := fun p h => by
      rcases p with ⟨k, c, j⟩ | ⟨l, t, j, i⟩ | _ | ⟨t, k, j, i⟩ | _ | ⟨k, c, j⟩ | ⟨j, i⟩ <;> simp only [Build.dfn] at h <;>
        (try cases j using Fin.cases) <;> (repeat' split at h) <;> (try simp at h) <;> (try cases h) <;> rfl
    exact (f p h).trans (f p' h').symm
  apart {p t} i hp h := by
    rcases p with _ | _ | _ | ⟨t, k, j, i⟩ | _ | _ | _ <;> (try exact hp.elim) <;> simp only [Build.dfn] at h
    · cases h
    · cases j using Fin.cases <;> cases h <;> simp [isLink_iff, Tw.ins]
  links {k c j k' c' j'} h := by rcases k with _ | _ <;> rcases k' with _ | _ <;> cases h <;> rfl
  chains k := by cases k <;> simp [Tw.ar]
  start k c := by cases k <;> exact ⟨_, rfl⟩
  next k c j := by cases k <;> exact ⟨rfl, rfl, fun _ => rfl⟩
  last k c := by cases k <;> rfl
  lower k y y' h ne := by
    cases k
    · obtain ⟨c, hc, lt⟩ := lower_tw ne
      exact ⟨⟨c, hc⟩, by simpa [Fin.lt_def, Nat.mod_eq_of_lt (wotsTwIndex_lt _ _)] using lt⟩
    · obtain ⟨c, hc, lt⟩ := lower_c ne ((h trivial).1.trans (h trivial).2.symm)
      have := fun y => Nat.mod_eq_of_lt (show base2b y 128 4 c < 16 from base2b_lt _ _ 4 _)
      exact ⟨⟨c, hc⟩, by simpa [Fin.lt_def, this] using lt⟩
  climbs := by
    rintro (⟨l, t, k⟩ | ⟨⟨z, i⟩, h⟩)
    · simpa [Tw.out] using climbs_xmss (n := n) (tries := tries) l t 9 0 k rfl k.2
    · convert climbs_fxmss (n := n) (tries := tries) (255 - z) z i (by omega) h i.2 using 1
      simp [Tw.out]
  topF _ := rfl
  stacked d _ := by
    have : digestTree d < 2 ^ 36 := Nat.mod_lt _ (by positivity)
    refine ⟨rfl, ?_⟩
    exact stacks_hypertree 4 1 _ _ rfl (by omega) this rfl
  nodes := ⟨by simp [Node, isLink_iff], by simp [Node, isLink_iff], fun k => by
    dsimp only; split_ifs <;> simp [Node, isLink_iff]⟩
  fits d _ j := by
    have := base2b_lt (d.val / 2 ^ 120) 136 13 j
    have : j.1 < 10 := j.2
    refine ⟨?_, fits_forsPlan _ _ _ (by unfold forsIndex; omega) _ le_rfl⟩
    rw [pos_forsPlan _ _ _ _ le_rfl, forsIndex_div]; rfl
  reads d p _ := by
    refine ⟨?_, ?_⟩
    · simp only [Reads, reads_forsPlan, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map, eq_comm (b := p)]
      exact ⟨fun ⟨j, h, e⟩ => ⟨⟨j, h⟩, e⟩, fun ⟨j, e⟩ => ⟨j, j.2, e⟩⟩
    · simp only [List.mem_flatMap, List.mem_cons, List.mem_map]
      rintro ⟨j, -, rfl | ⟨z, -, rfl⟩⟩ <;> simp [isLink_iff]

/-- An unpruned key with the stateful tree `tree`, one try and the limit `2^40`. -/
noncomputable abbrev shrincs (n : ℕ) (tree : Fin 256 → Fin (2 ^ 64) → Place) : Key Word := key n 1 ⟨tree, fun _ _ _ _ => .kept, 2 ^ 40⟩

/-- The pruning of `pruning.py`: each tree of layer `l` keeps its first `kept l` one-time keys. -/
def keepFirst (kept : Fin 5 → ℕ) (l : Fin 5) (_ : Tree) (z : Fin 10) (i : Pair) : Cut :=
  if i * 2 ^ z.val < kept l then .kept else .prf

theorem own_forsPlan {n tries B} (t k i) : ∀ z τ, Calls (S := scheme n tries) τ (forsPlan t k i z) → (key n tries B).Own τ
  | 0, _, .inl e => e ▸ rfl
  | z + 1, _, .inl e => e ▸ rfl
  | z + 1, τ, .inr ⟨b, h⟩ => by
    dsimp only at h
    split_ifs at h
    exacts [own_forsPlan t k i z τ h, h.elim]

theorem live_inl {n tree} (k) : (shrincs n tree).Live (.inl k) := by
  obtain ⟨l, t, k⟩ := k
  have : ∀ m z i, ∀ e ∈ xmssPath l t m z i, (shrincs n tree).Own e.1 := fun m => by
    induction m with
    | zero => simp [xmssPath]
    | succ m ih => rintro z i e (_ | ⟨_, h⟩); exacts [rfl, ih _ _ e h]
  exact ⟨rfl, this 9 0 k⟩

/-- Without pruning, every digest is usable. -/
theorem usable {n tree} (d) : (shrincs n tree).Usable d := by
  refine ⟨trivial, ?_, fun k _ => live_inl k⟩
  rintro τ (rfl | ⟨j, h⟩)
  exacts [rfl, own_forsPlan _ _ _ _ _ h]

instance {n tree} : Nonempty (shrincs n tree).Draw := ⟨fun _ => ⟨0, usable _⟩⟩

end Upgrade.Shrincs
