import MoulinUnaided.Proof.Box.NatTakes
import MoulinUnaided.Proof.Names.RunSpec
import MoulinUnaided.Proof.Names.Try
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout Shared.Games
open MoulinUnaided.Layout.Trail (nil takes shows)
variable {Ω : Type} {Z : States Ω} {V : View} {pre : Set Ω} {ω : Ω} {G : Setup}

def Open (V : View) : Set (Sign ⊕ Lab) := {y | y.elim (·.Uses V.k) fun x => V.Shows x ∧ ∀ m, x ≠ .tie m}

def blockN (b : Fin 8) : Set Key := signsN b ∪ ⋃ i, tryN (b, i)
def blockT (b : Fin 8) : Set (Sign ⊕ Lab) := signsT b ∪ ⋃ i, tryT (b, i)
theorem tryN_disjoint {i j : Tn} (h : i ≠ j) : Disjoint (tryN i) (tryN j) := by
  simp [tryN, noiseN, liveN, coverN, sN, numS, kN, mN, Set.disjoint_range_iff, h]
theorem free_mask {k : Kind} {m : Mask} (hu : m.Uses k) (hf : m.round k = 0) : Free k (.inl (.mask m)) :=
  ⟨hu, fun _ e => by cases e; exact hf⟩
theorem free_sign {k : Kind} {s : Sign} (hu : s.Uses k) : Free k (.inl (.sign s)) := ⟨hu, nofun⟩
theorem free_keys {k : Kind} {κ : Type} {ρ : κ → RowId} (hu : ∀ b, (ρ b).Uses k) : kN ρ ⊆ {x | Free k x} :=
  Set.range_subset_iff.2 fun _ => free_mask (first_uses (hu _) _) rfl
theorem free_signs {k : Kind} {κ : Type} {s : κ → Sign} (hu : ∀ b, (s b).Uses k) : sN s ⊆ {x | Free k x} :=
  Set.range_subset_iff.2 fun _ => free_sign (hu _)
theorem free_masks {k : Kind} {κ : Type} {m : κ → Mask} (hu : ∀ b, (m b).Uses k ∧ (m b).round k = 0) : mN m ⊆ {x | Free k x} :=
  Set.range_subset_iff.2 fun _ => free_mask (hu _).1 (hu _).2
theorem free_entry {k : Kind} (hk : k ≠ .keygen) : entryN k ⊆ {x | Free k x} := by
  refine Set.union_subset (Set.range_subset_iff.2 fun p => ?_) (free_keys fun _ => hk)
  cases k <;> first | exact absurd rfl hk | rcases p with ⟨b, a⟩ | l | x
  all_goals first
    | exact free_mask (m := .mask (.key b) _) hk (congrArg Prod.fst (if_pos a.2))
    | exact free_mask (first_uses (r := .tag) trivial l) rfl
    | exact ⟨.inr (.inl ⟨x, rfl⟩), nofun⟩
theorem free_move {k : Kind} (hk : k.Deals) : moveN ⊆ {x | Free k x} :=
  Set.union_subset (free_masks fun x => ⟨hk, congrArg Prod.fst (if_neg (show ¬ 1280 + x.2.val < 1280 by omega))⟩)
    (Set.union_subset (free_keys fun _ => hk) (Set.union_subset (free_masks fun _ => ⟨hk, rfl⟩) (free_keys fun _ => hk)))
theorem free_try {k : Kind} {i : Tn} (hb : k.Block i.1) : tryN i ⊆ {x | Free k x} := by
  simp only [tryN, noiseN, liveN, coverN, Set.union_subset_iff, Set.iUnion_subset_iff]
  exact ⟨⟨fun _ => free_signs fun _ => hb, free_signs fun _ => hb⟩, free_signs fun _ => hb, free_signs fun _ => hb,
    free_keys fun _ => hb, free_keys fun _ => hb, ⟨free_masks fun _ => ⟨hb, rfl⟩, free_keys fun _ => hb⟩,
    free_masks fun l => ⟨hb, congrArg Prod.fst (if_pos l.2)⟩, free_keys fun _ => hb⟩
theorem plays_batching (hp : pre ⊆ Aux Z V) (hq : V.Squares) {nb : ℕ} (hk : V.k = .batch nb) :
    Plays Z V pre (Box.batch V.r nb) {x | Free V.k x} (Open V) (batchFrom V.sh V.held nb) (.batching V nb) := by
  rw [Trail.batching, all_cons, all_cons, all_nil]
  have hm : V.k ≠ .keygen := hk ▸ nofun
  have hB (b : Fin 8) : V.k.Block b ↔ b.val < nb := ⟨fun ⟨_, e, h⟩ => by rw [hk] at e; cases e; exact h, fun h => ⟨nb, hk, h⟩⟩
  have hv : (entryFrom V.sh V.held).k.v = masks := by
    funext b a; simp only [entryFrom, Auth.v, Auth.of, Sum.elim_inl, uncurry, View.held, reduceCtorEq, if_false]; rfl
  refine ((plays_entering hp hm).bind (Plays.last (plays_each (R := fun b => if b.val < nb then blockN b else ∅)
    (T := fun b => if b.val < nb then blockT b else ∅) (a := curry (batchFrom V.sh V.held nb).attempts) (fun b => ?_) fun b b' h => ?_)
    (by exact plays_pure _)) ?_).mono ?_ ?_
  · by_cases hb : b.val < nb
    · simp only [if_pos hb, hv, all_cons, all_nil, app_nil]
      refine ((plays_block (fun _ h => hp h.1) hq b ((hB b).2 hb)).bind (plays_each (fun i =>
        plays_trying (fun _ h => hp h.1.1) hq (b, i) ((hB b).2 hb)) fun i j h => tryN_disjoint (by simpa using h)) ?_).eq ?_
      · simp [tryN, noiseN, liveN, coverN, sN, numS, kN, mN, Set.disjoint_range_iff, signsN, eS, lS]
      · exact funext fun i => (if_pos hb).symm
    · simp only [if_neg hb]
      exact (plays_pure _).eq (funext fun i => (if_neg hb).symm)
  · simp only [onFun]
    split_ifs
    · simp only [blockN, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      refine ⟨⟨?_, fun i => ?_⟩, fun i => ⟨?_, fun j => tryN_disjoint (by simp [h])⟩⟩
      all_goals simp [tryN, noiseN, liveN, coverN, sN, numS, kN, mN, Set.disjoint_range_iff, signsN, eS, lS, h]
    all_goals simp
  · simp only [Set.disjoint_iUnion_right]
    intro b
    split_ifs
    · simp [hk, entryN, blockN, tryN, noiseN, liveN, coverN, sN, numS, kN, mN, Set.disjoint_range_iff, signsN, eS, lS, Kind.base]
    · simp
  · refine Set.union_subset (free_entry hm) (Set.iUnion_subset fun b => ?_)
    split_ifs with hb
    · exact Set.union_subset (Set.union_subset (free_signs fun _ => (hB b).2 hb) (Set.union_subset
        (free_signs fun _ => (hB b).2 hb) (free_signs fun _ => (hB b).2 hb))) (Set.iUnion_subset fun i => free_try ((hB b).2 hb))
    · exact Set.empty_subset _
  · have e (b y) : (y ∈ if b.val < nb then blockT b else ∅) ↔ V.k.Block b ∧ y ∈ blockT b := by rw [hB]; split_ifs <;> simp [*]
    have hK : ¬ V.k.Deals := by rw [hk]; exact nofun
    ext y
    simp only [Set.empty_union, Set.mem_iUnion, e]
    rcases y with (_ | ⟨⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, c⟩ | _, _, _⟩ | ⟨⟨_, _⟩, _⟩ | _ | _ | _) | _ | (⟨⟨_, _⟩, c⟩ | _) | _ | _ | _
    all_goals try fin_cases c
    all_goals simp [Open, blockT, signsT, tryT, noiseT, candT, sT, eS, lS, numS, Sign.Uses, NumId.Uses, Cand.Uses,
      View.Shows, hm, hK]

def dealt (G : Setup) (t : ℕ) (V : View) : Dealt G Lin := ⟨fun l => V.sh (.Y l), fun o p =>
  V.base p + ∑ e : Fin (t - 1), node Moulin.Fp o ^ (e.val + 1) • atom (.loose (.ofNat 127 e) p)⟩
def dealN (k : Kind) : Set Key := (.range fun l : Fin 6 => .inl (k.base (.inr l))) ∪ .range .inr
def dealT : Set (Sign ⊕ Lab) := .range fun l => .inr (.Y l)
theorem plays_dealing {t : ℕ} (ht : t ≤ 128) :
    Plays Z V pre (dealing G t V.g fun p => V.base (.inl p)) (dealN V.k) dealT (dealt G t V) (.dealing V t) := by
  simp only [Trail.dealing, all_cons, all_nil]
  have e : ∀ p : Place, p.elim (fun p => V.base (.inl p)) (Key.atom ∘ fun l => .inl (V.k.base (.inr l))) = V.base p := by
    rintro (_ | _) <;> rfl
  refine ((plays_fresh (fun l : Fin 6 => .inl (V.k.base (.inr l))) fun _ _ h =>
    Sum.inr_injective (base_inj _ (Sum.inl_injective h))).bind ((plays_fresh
      (fun x : Fin (t - 1) × Place => .inr (.ofNat 127 x.1, x.2)) fun x y h => ?_).bind (R' := ∅) (T' := dealT) ?_
      (Set.disjoint_empty _)) ?_).mono (Set.union_subset_union_right _ ?_) (by simp)
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ofNat] at h
    have := x.1.2; have := y.1.2
    exact Prod.ext (Fin.ext (by omega)) h.2
  · simp only [e]
    refine Plays.last (plays_tell (fun l => V.sh (.Y l)) fun ω => Set.forall_mem_range.trans (forall_congr' fun l => ?_))
      (by exact plays_pure _)
    simp only [node, Option.elim_none, zero_pow (Nat.succ_ne_zero _), zero_smul, sum_const_zero, add_zero]
    rfl
  · simp [Set.disjoint_range_iff]
  · rintro _ (⟨x, rfl⟩ | h); exacts [⟨_, rfl⟩, h.elim]

theorem plays_handing (hG : G.Ok) (hp : pre ⊆ Aux Z V) (hk : V.k = .reshare) (ρ : ℕ) :
    Plays Z V pre (reshare G ρ V.g) {x | Free V.k x} (Open V)
      ⟨dealt G (G.t ρ) V, entryFrom V.sh V.held, moveFrom V.sh V.held⟩ (.handing V (G.t ρ)) := by
  simp only [Trail.handing, all_cons, all_nil]
  have hm : V.k ≠ .keygen := hk ▸ nofun
  have he : (entryFrom V.sh V.held).k = fun p => V.base (.inl p) := by
    rw [kap_eq hm]; simp only [entryFrom, View.held, reduceCtorEq, if_false]; rfl
  have hs : KeyVec.s (Auth.v fun p => V.base (.inl p)) = masks.s := by rw [kap_eq hm]; rfl
  have hmv := plays_moving (pre := pre ∩ Tr Z V ∅ ∩ Tr Z V dealT) (fun _ h => hp h.1.1) (.inr hk)
  rw [if_neg hm, ← hs, ← he] at hmv
  have d1 : Disjoint (dealN V.k) moveN := by simp [hk, dealN, moveN, kN, mN, Set.disjoint_range_iff, Kind.base]
  have d2 : Disjoint (entryN V.k) (dealN V.k ∪ moveN) := by
    simp [hk, entryN, dealN, moveN, kN, mN, Set.disjoint_range_iff, Kind.base]
  refine ((plays_entering hp hm).bind ((he ▸ plays_dealing (hG.small ρ)).bind (hmv.last (by exact plays_pure _)) d1) d2).mono ?_ ?_
  · refine Set.union_subset (free_entry hm) (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 fun l => ?_)
      (Set.range_subset_iff.2 fun _ => trivial)) (free_move (.inr hk)))
    rw [hk]; exact ⟨.inr (.inr ⟨rfl, l, rfl⟩), nofun⟩
  · ext y
    rcases y with (_ | ⟨_ | _ | _, _, _⟩ | _ | _ | _ | _) | _ | (_ | _) | _ | _ | _
    all_goals simp [Open, dealT, Sign.Uses, NumId.Uses, Cand.Uses, View.Shows, hk, Kind.Block, Kind.Deals]
end MoulinUnaided.Proof.Names
