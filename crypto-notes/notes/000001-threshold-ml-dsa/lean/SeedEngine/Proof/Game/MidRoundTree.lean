import SeedEngine.Proof.Game.MidRoundShape
/-! The calls of a dealer's tree, on the tape and on the helper. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {g : G.Dg} {j : G.H} {V : Vault G} {rid : G.Dg} {v : G.Seen} {Tp : Tape G}

theorem grow_succ {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z))
    (part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)) (c : ℕ) : grow ask g j part (c + 1) =
      grow ask g j part c >>= fun y => part c y.2.1 >>= fun b => ask (.link g j (c + 1) y.1 b) >>= fun a =>
        pure (a.1, update y.2.1 c a.2, update y.2.2 c b) := rfl

theorem Grown.reparts {T : Tb G} {part part' : ℕ → G.K.Λ × G.K.Λ} {c d z} (w : Grown T g j part c d z)
    (e : ∀ k < c, part' k = part k) : Grown T g j part' c d z := by
  induction w with
  | zero => exact .zero
  | succ _ t ih => exact .succ (ih fun k hk => e k (by omega)) (by rw [e _ (Nat.lt_succ_self _)]; exact t)

theorem tape_holds {z : G.Hash} {r} (hr : r ∈ (tape X (.hash z) Tp).support) : r.2.tab z = some r.1 := by
  simp only [tape, PMF.support_map, Set.mem_image] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  show o.2 z = some o.1
  cases e : Tp.tab z with
  | some a => rw [ro_some _ e] at ho; simp only [PMF.support_pure, Set.mem_singleton_iff] at ho; subst ho; exact e
  | none =>
    rw [ro_none _ e] at ho; simp only [PMF.support_map, Set.mem_image] at ho
    obtain ⟨a, -, rfl⟩ := ho; simp

theorem grow_tape_step (f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) (c : ℕ) :
    lawWith (tape X) (lift (grow call g j (fun k z => pure (f k z)) (c + 1))) Tp =
      (lawWith (tape X) (lift (grow call g j (fun k z => pure (f k z)) c)) Tp).bind fun y =>
        (tape X (.hash (.link g j (c + 1) y.1.1 (f c y.1.2.1))) y.2).map fun a =>
          ((a.1.1, update y.1.2.1 c a.1.2, update y.1.2.2 c (f c y.1.2.1)), a.2) := by
  rw [grow_succ, lift_bind, lawWith_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [pure_bind, lift_bind, lift_call, lawWith_call_seq]
  rfl

/-- What the calls of a tree with parts `f` leave: the table holds them, and the parts are those on the coins before them. -/
theorem mem_grow {g : G.Dg} {j : G.H} {f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ} {c : ℕ} {Tp : Tape G} {r}
    (hr : r ∈ (lawWith (tape X) (lift (grow call g j (fun k z => pure (f k z)) c)) Tp).support) :
    Grown r.2.tab g j r.1.2.2 c r.1.1 r.1.2.1 ∧ (∀ k, c ≤ k → r.1.2.1 k = 0 ∧ r.1.2.2 k = 0) ∧
      ∀ k < c, r.1.2.2 k = f k fun a => if a < k then r.1.2.1 a else 0 := by
  induction c generalizing r with
  | zero =>
    have : r = ((g, 0, 0), Tp) := mem_lawWith_pure.1 hr
    subst this
    exact ⟨.zero, fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ c ih =>
    rw [grow_tape_step] at hr
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hr
    obtain ⟨y, hy, a, ha, rfl⟩ := hr
    obtain ⟨h1, h2, h3⟩ := ih hy
    have cut : ∀ k ≤ c, (fun b => if b < k then update y.1.2.1 c a.1.2 b else 0) = fun b => if b < k then y.1.2.1 b else 0 :=
      fun k hk => funext fun b => by
        split_ifs with hb
        · exact update_of_ne (by omega) ..
        · rfl
    refine ⟨.succ ((h1.mono (tape_later _ _ a ha).tab).reparts fun k hk => update_of_ne (by omega) ..) ?_, fun k hk => ?_,
      fun k hk => ?_⟩
    · dsimp only; rw [update_self]; exact tape_holds ha
    · dsimp only; rw [update_of_ne (by omega), update_of_ne (by omega)]; exact h2 k (by omega)
    · dsimp only
      rw [cut k (by omega)]
      by_cases e : k = c
      · subst e
        rw [update_self]
        congr 1
        funext b
        split_ifs with hb
        · rfl
        · exact (h2 b (by omega)).1
      · rw [update_of_ne e]; exact h3 k (by omega)

theorem parts_zero (z pt) : V.parts rid j v 0 z pt = V := by
  unfold Vault.parts
  congr 1
  refine update_eq_self_iff.2 (funext fun y => ?_)
  cases y <;> simp

theorem parts_plus (hj : j ∈ G.plus.1) (c z pt) : V.parts rid j v c z pt = V := by
  unfold Vault.parts
  congr 1
  refine update_eq_self_iff.2 (funext fun y => ?_)
  cases y <;> simp [hj]

/-- The place of part `k`. -/
abbrev partSpot (j : G.H) (k : ℕ) : Finset G.Spot := {y | ∃ k', y = .part j k' ∧ k'.val = k}

theorem parts_succ (hj : j ∉ G.plus.1) {c : ℕ} {z pt} (hz : ∀ k, c ≤ k → z k = 0) (T : Tb G) (a : G.K.Λ) :
    (V.parts rid j v c z pt).told T rid (partSpot j c) v z ∅ =
      V.parts rid j v (c + 1) (update z c a) (update pt c ((revealed V rid (partSpot j c) v z).part j c)) := by
  have cut : ∀ k ≤ c, (fun b => if b < k then update z c a b else 0) = fun b => if b < k then z b else 0 :=
    fun k hk => funext fun b => by
      split_ifs with hb
      · exact update_of_ne (by omega) ..
      · rfl
  have all : (fun b => if b < c then z b else 0) = z := funext fun b => by
    split_ifs with hb
    · rfl
    · exact (hz b (by omega)).symm
  unfold Vault.told Vault.shown Vault.parts
  congr 1
  · dsimp only
    rw [update_idem, update_self]
    congr 1
    funext y
    cases y with
    | part l k =>
      dsimp only
      by_cases e : l = j ∧ k.val = c
      · obtain ⟨rfl, rfl⟩ := e
        rw [if_pos (mem_filter.2 ⟨mem_univ _, k, rfl, rfl⟩), if_neg (by simp), if_pos ⟨rfl, Nat.lt_succ_self _, hj⟩, cut _ le_rfl,
          all, update_self, Msg.part, dif_pos k.2]
        rfl
      · have : Spot.part l k ∉ partSpot j c := fun m => by
          obtain ⟨k', e1, e2⟩ := (mem_filter.1 m).2
          cases e1; exact e ⟨rfl, e2⟩
        rw [if_neg this]
        by_cases e' : l = j ∧ k.val < c
        · rw [if_pos ⟨e'.1, e'.2, hj⟩, if_pos ⟨e'.1, by omega, hj⟩, cut _ e'.2.le, update_of_ne e'.2.ne]
        · rw [if_neg fun x => e' ⟨x.1, x.2.1⟩, if_neg fun x => e' ⟨x.1, by
            have := x.2.1; have : k.val ≠ c := fun q => e ⟨x.1, q⟩; omega⟩]
    | _ => simp
  · simp
  · simp

/-- The tree on the helper is the tree on the tape, with the parts in the log. -/
theorem tree_law (mine val : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) (c : ℕ)
    (h1 : j ∈ G.plus.1 → ∀ k < c, ∀ z, mine k z = val k z)
    (h2 : j ∉ G.plus.1 → ∀ k < c, ∀ z, (revealed V rid (partSpot j k) v z).part j k = val k z ∧
      ∀ z' pt, Fair M (V.parts rid j v k z' pt) (.inr (.reveal rid (partSpot j k) v z ∅))) :
    lawWith (inner X M true) (grow (fun c => adv (.hash c)) g j (fun k z => if j ∈ G.plus.1 then pure (mine k z)
        else (·.part j k) <$> help (.reveal rid (partSpot j k) v z ∅)) c) (V, Tp) =
      (lawWith (tape X) (lift (grow call g j (fun k z => pure (val k z)) c)) Tp).map
        fun r => (r.1, V.parts rid j v c r.1.2.1 r.1.2.2, r.2) := by
  induction c with
  | zero =>
    show PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map, parts_zero]
  | succ c ih =>
    rw [grow_succ, lawWith_seq, ih (fun a k hk => h1 a k (by omega)) fun a k hk => h2 a k (by omega), grow_tape_step, PMF.bind_map,
      PMF.map_bind]
    refine bind_congr_support _ fun y hy => ?_
    have hz := (mem_grow hy).2.1
    simp only [Function.comp]
    by_cases hj : j ∈ G.plus.1
    · rw [if_pos hj, pure_bind, lawWith_seq, run_hash, PMF.bind_map, PMF.map_comp, h1 hj c (Nat.lt_succ_self _)]
      simp only [parts_plus hj]
      rfl
    · obtain ⟨e, fair⟩ := h2 hj c (Nat.lt_succ_self _) y.1.2.1
      rw [if_neg hj, ← bind_pure_comp, bind_assoc, seq_reveal (fair _ _), pure_bind, lawWith_seq, run_hash, PMF.bind_map,
        PMF.map_comp]
      have e' : (revealed (V.parts rid j v c y.1.2.1 y.1.2.2) rid (partSpot j c) v y.1.2.1).part j c = val c y.1.2.1 := e
      rw [e']
      refine congrArg _ (funext fun a => ?_)
      simp only [Function.comp]
      rw [parts_succ hj (fun k hk => (hz k hk).1) _ a.1.2, e]
      rfl

end SeedEngine.Proof.Game
