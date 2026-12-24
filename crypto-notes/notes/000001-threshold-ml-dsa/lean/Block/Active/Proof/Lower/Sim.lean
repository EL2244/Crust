import Block.Active.Proof.Lower.Low
/-! # The moves that do not open toss 1 of a block -/
noncomputable section
namespace MoulinBlock.Active.Lower
open Common Common.Threshold Moulin Classical Block Block.Joined
open Block.Joined.Toss (Low St prep drop block_iff opens_iff)
open MoulinBlock.Engine (Crs Trapdoor World inTop Moves)
open MoulinBlock.Engine.Shared (Naming hybrid)
open MoulinBlock.Engine.Toss
open Block.Joined.Layout (signsOf)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps) (ν : Naming (Z.setup C R)) (n : ℕ)

abbrev Sim := (Crs ν.N × Trapdoor ν.N) × World (Z.setup C R)
abbrev Both := Sim ν × Low Q Z C R
variable {ν}
def simLaw (h : (x : (face Q Z C R).Q) → Low Q Z C R → PMF ((face Q Z C R).R x × Low Q Z C R)) :=
  under (side h) (Engine.Shared.simulator (α := Forgery τ) ν (rules n)).host
def tossLaw := under (side (lowR (Z := Z) (C := C) (R := R) Q)) (tossing Q ν n).host
abbrev mode (σ : Sim ν) := hybrid (F := face Q Z C R) (rules n) (ν.str σ.1.1) (ν.keys σ.1.2) n
theorem simLaw_eq (h x) (u : Both Q ν) : simLaw Q n h x u =
    (law h (Engine.Shared.answer (rules n) (ν.str u.1.1.1) (mode Q n u.1) x u.1.2) u.2).map fun r => (r.1.1, (u.1.1, r.1.2), r.2) := by
  refine (congrArg (PMF.map _) ((law_inIdeal _ _ _).trans (law_map _ _ _ _))).trans ?_
  rw [PMF.map_comp]; rfl
def drop2 (u : Both Q ν) : Both Q ν := (u.1, drop Q u.2)
/-- The list `G` holds the signs of each block that opened toss 1, and the resource holds those of the blocks that were joined. -/
structure Inside (D : Set ℕ) (m : ℕ) (u : Both Q ν) (G : List (ℕ × kit.Pub)) : Prop where
  inv : Inv (β := kit.Pub) signsOf (rules n) u.1.2 G
  coins : ∀ c, (prep u.2.1).coins.lookup c = if c ∈ (prep u.2.1).joined then G.lookup c else none
  done : ∀ y ∈ G, y.1 ∈ D
  count : {c ∈ (prep u.2.1).joined | (prep u.2.1).coins.lookup c = none}.encard + (prep u.2.1).coins.length + m ≤ Q.blocks
def Good (D : Set ℕ) (m : ℕ) (u : Both Q ν) : Prop := ∃ G, Inside Q n D m u G
omit p in
theorem shared_cases {G : Engine.Setup} {F : Engine.Face G} (ρ S) (μ : Engine.Mode F) (x : Engine.Move F) (w : World G) :
    (∃ s, Engine.Shared.answer ρ S μ x w = Engine.answer ρ s μ x w) ∨ ∃ r, Engine.Shared.answer ρ S μ x w = pure (r, w) := by
  cases x
  case coin e d =>
    simp only [Engine.Shared.answer]; split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  case start j t => exact .inl ⟨S t, rfl⟩
  all_goals exact .inl ⟨Engine.Shared.noStr, rfl⟩
variable {Q n} {D : Set ℕ} {m : ℕ} {x : Play Q Z C R} {u : Both Q ν} {G : List (ℕ × kit.Pub)}
theorem asks_box {L S X v y} (h : Fine (Z := Z) (C := C) (R := R) Q L S X (.inr (v, y))) :
    Asks (Fine Q L S X) (inTop (face Q Z C R) ((face Q Z C R).box v y)) :=
  ⟨fun _ e => Engine.Top.base.inj e ▸ h, fun _ => trivial⟩
theorem asks_mild (hu : Inside Q n D m u G) (hx : onNet Q x ≠ .bad) (s) :
    Asks (Fine Q (prep u.2.1).coins (prep u.2.1).joined {c | onNet Q x = .join c}) (Engine.answer (rules n) s (mode Q n u.1) x u.1.2) := by
  refine asks_answer (fun y e ho => ?_) (fun _ _ => asks_box trivial) fun c v a e ha hl => ?_
  · subst e
    rcases y with y | y
    exacts [⟨hx, fun _ h => h⟩, nomatch ho]
  subst e
  have hv : v.1 = c := by by_contra h; exact hx (if_neg h)
  show Asks _ ((if _ then _ else _ : _ → _) v)
  refine iteInduction (motive := fun f : _ → _ => Asks _ (f v)) (fun _ => ?_) fun _ => ?_
  · unfold World.finalCall
    cases hk : a.kept with
    | none => trivial
    | some κ =>
      dsimp only
      cases κ.out with
      | none => trivial
      | some out =>
        refine asks_box fun hb => ⟨Set.eq_empty_of_forall_notMem fun c' h => ?_, ?_⟩
        · simp [onNet, hv] at h
        have hB : Block a := block_iff.2 ⟨hb, hl⟩
        have hn : a.dg.2 ≠ [] := fun h0 => nomatch (hu.inv.zero c a ha hB h0).1.symm.trans hk
        rw [hv, hu.coins, (hu.inv.late c a ha hB hn).1 κ hk]; rfl
  · show Asks _ ((World.entry _ _ _ _).elim _ _)
    cases World.entry (rules n) _ u.1.2 a
    exacts [trivial, ⟨nofun, fun _ => trivial⟩]
omit p in
theorem few_joins (k : Mark) : {c | k = .join c}.encard ≤ k.isJoin.toNat := by
  cases k with
  | join c => simp [Mark.isJoin]
  | _ => simp
theorem Inside.wider (hu : Inside Q n D m u G) (D') : Inside Q n (D ∪ D') m u G := ⟨hu.inv, hu.coins, fun y h => .inl (hu.done y h), hu.count⟩
theorem mild_tracks (hu : Inside Q n D m u G) (h1 : onNet Q x ≠ .bad) (h2 : ∀ c ∈ D, onNet Q x ≠ .join c) (h3 : (onNet Q x).isJoin.toNat ≤ m)
    (h4 : ∀ c r held off a, x = .reply c r held off → u.1.2.runs[c]? = some a → Block a → a.dg.2 ≠ []) :
    Tracks (drop2 Q) (fun _ v => Inside Q n D (m - (onNet Q x).isJoin.toNat) v G) (simLaw Q n (lowR Q) x u) (simLaw Q n (lowL Q) x (drop2 Q u)) := by
  have keep {w t} (hw : Inv (β := kit.Pub) signsOf (rules n) w G)
      (ht : Holds Q (prep u.2.1).coins (prep u.2.1).joined {c | onNet Q x = .join c} t) :
      Inside Q n D (m - (onNet Q x).isJoin.toNat) ((u.1.1, w), t) G := by
    obtain ⟨e, lo, hi⟩ := ht
    refine ⟨hw, fun c => ?_, hu.done, ?_⟩
    · show (prep t.1).coins.lookup c = if c ∈ (prep t.1).joined then _ else _
      rw [e, hu.coins]
      by_cases hc : c ∈ (prep u.2.1).joined
      · rw [if_pos hc, if_pos (lo hc)]
      · rw [if_neg hc]
        split_ifs with hc'
        · refine (List.lookup_eq_none_iff.2 fun y hy => bne_iff_ne.2 fun e' => ?_).symm
          exact h2 c (e' ▸ hu.done y hy) ((hi hc').resolve_left hc)
        · rfl
    · show {c ∈ (prep t.1).joined | (prep t.1).coins.lookup c = none}.encard + (prep t.1).coins.length + _ ≤ _
      rw [e]
      have a : {c ∈ (prep t.1).joined | (prep u.2.1).coins.lookup c = none}.encard ≤
          {c ∈ (prep u.2.1).joined | (prep u.2.1).coins.lookup c = none}.encard + (onNet Q x).isJoin.toNat :=
        ((Set.encard_le_encard fun c hc => (hi hc.1).imp_left fun h => ⟨h, hc.2⟩).trans (Set.encard_union_le _ _)).trans
          (add_le_add_right (few_joins _) _)
      refine le_trans ?_ hu.count
      rw [show (m : ℕ∞) = (onNet Q x).isJoin.toNat + (m - (onNet Q x).isJoin.toNat : ℕ) by rw [← Nat.cast_add, Nat.add_sub_cancel' h3]]
      calc _ ≤ _ + ((onNet Q x).isJoin.toNat : ℕ∞) + _ + _ := by gcongr
        _ = _ := by ring
  have now : Holds Q (prep u.2.1).coins (prep u.2.1).joined {c | onNet Q x = .join c} u.2 := ⟨rfl, subset_rfl, Set.subset_union_left⟩
  rw [simLaw_eq, simLaw_eq]
  obtain ⟨s, e⟩ | ⟨r, e⟩ := shared_cases (rules n) (ν.str u.1.1.1) (mode Q n u.1) x u.1.2
  · erw [e]
    have h := law_abs (drop Q) (lows_track (Q := Q)) (asks_mild hu h1 s) now
    exact Tracks.map (I := fun r t => Holds Q _ _ _ t ∧ Moves (rules n) s (mode Q n u.1) x u.1.2 r.2)
      ⟨h.1, fun r hr => ⟨h.2 r hr, moves_of hr⟩⟩ fun r t ⟨ht, hm⟩ => ⟨rfl, keep (hu.inv.moves first_party (fun _ => rfl) hm h4) ht⟩
  · erw [e, law_pure, law_pure, PMF.pure_map, PMF.pure_map]
    exact .pure (s := ((u.1.1, u.1.2), u.2)) (keep hu.inv now)
end MoulinBlock.Active.Lower
