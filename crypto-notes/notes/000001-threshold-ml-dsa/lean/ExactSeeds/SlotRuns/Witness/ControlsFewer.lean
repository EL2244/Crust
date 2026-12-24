import ExactSeeds.SlotRuns.Witness.ControlsCovers
/-! # Control: packing among fewer than all preparers

Keys for covers belong to a family that the profile fixes for all preparers. If some preparers are absent, only the keys inside the online
set serve. A corrupt party and an absent one can meet each anchor. Then each key that serves has a corrupt holder, the covers are known,
and the bundle shows what it shows with no cover. With an honest anchor online the first honest points are uniform. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {u : G.Sight} {c : Rg} {n : Fin G.room}
  {C T : Finset G.H} {a : Fin G.most} {x : Seat Γ.σ} {h : Fin x.1.height} {ι : ℕ}

/-- Each key for covers among the online parties has a corrupt holder. -/
def Exposed (C : Finset G.H) (u : G.Sight) : Prop := ∀ B ∈ G.family, B ⊆ u.req.O → ¬ Disjoint B C
/-- The message of `j` for a bundle, less the cover that the known streams give. -/
def stripped (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (C : Finset G.H) (hid known : G.Streams) (u : G.Sight) (c : Rg) (n : Fin G.room)
    (j : G.H) : G.P c := (speech A t₀ d (hid.mix C known) u j).2.2 c n - covering known u j c n
/-- **Control.** If each key among the online parties has a corrupt holder, a message less its known cover is the message with no cover. -/
theorem fewer_points (e : Exposed C u) (b : (u.bundle t₀ c n).Nonempty) (hid known : G.Streams) {j : G.H} (hj : j ∈ u.req.O) :
    stripped A t₀ d C hid known u c n j = (speech A t₀ d (uncovered (hid.mix C known)) u j).2.2 c n := by
  have k : covering (hid.mix C known) u j c n = covering known u j c n := by
    simp only [covering, SeedEngine.Slots.cover, sum_filter]
    refine sum_congr rfl fun B hB => ?_
    split_ifs
    · simp only [Streams.mix, if_neg (e B (mem_filter.1 hB).1 (mem_filter.1 hB).2)]
    · rfl
  rw [stripped, speech_point hj b, speech_point hj b, point_uncovered, point, packet_eq, k, add_sub_cancel_right]
section Key
variable (e : Exposed C u) (f : 1 ≤ Γ.f) (p : ∀ x, G.packs .short x → Packable Γ .short x) (o : T ⊆ u.req.O)
  (l : #T = 2 * Γ.f + G.kappa)
include e f p o l
/-- So `2f + κ` online parties show the top coefficient of a bundle of Fetch, whatever the hidden streams are. -/
theorem fewer_top (b : (u.bundle t₀ .short n).Nonempty) (hid known : G.Streams) :
    topOf T (stripped A t₀ d C hid known u .short n) = leadForm t₀ d u n :=
  (sum_congr rfl fun _ hj => congrArg (_ * ·) (fewer_points e b hid known (o hj))).trans (covers_dropped f p b o l)
/-- **The control on the key, beside fill.** -/
theorem fewer_fill (i : ι < x.1.width) (s : u.bundle t₀ .short n = {(a, .fetch x h)}) : ∃ β : Fp, IsUnit β ∧
    ∀ (A : Mat) (key : Pair) (held : Held ρ) (hid known : G.Streams), (held.slot ((u.seen a).owner x.1) x.1 x.2).b = unit (some ι) →
      topOf T (stripped A t₀ ⟨Wire.value A key held, 0⟩ C hid known u .short n) = β * shiftsOf key (u.seen a).c x.1 h ι :=
  let ⟨β, k, z⟩ := leadForm_fill (ρ := ρ) s i
  ⟨β, k, fun A key held _ _ b => (fewer_top e f p o l (s ▸ singleton_nonempty _) ..).trans (z A key held b)⟩
/-- **The control on the key, at empty test slots.** -/
theorem fewer_empty (i : ι < x.1.width) (po : ∀ D h, ∀ y ∈ D, (G.pos .short D h y).2 < G.width .short ∧
      ∀ y' ∈ D, h y = h y' → G.pos .short D h y = G.pos .short D h y' → y = y')
    (hy : (a, .fetch x h) ∈ u.bundle t₀ .short n) {k : G.H} (hk : k ∈ G.plus.1) : ∃ β : Fp, IsUnit β ∧
    ∀ (A : Mat) (key : Pair) (held : Held ρ) (hid known : G.Streams),
      (∀ a x h, (a, .fetch x h) ∈ u.bundle t₀ .short n → (held.slot ((u.seen a).owner x.1) x.1 x.2).b = 0) →
      topOf T (stripped A t₀ ⟨Wire.value A key held, aimed k (.b ((u.seen a).owner x.1) x.1 x.2 ι) (u.home .short (a, .fetch x h))⟩
        C hid known u .short n) = β * shiftsOf key (u.seen a).c x.1 h ι :=
  let ⟨β, z, s⟩ := leadForm_empty (ρ := ρ) p po hy i hk
  ⟨β, z, fun A key held _ _ b => (fewer_top e f p o l ⟨_, hy⟩ ..).trans (s A key held b)⟩
end Key
/-- **Contrast.** Let keys have `κ + 1` holders, and let `κ` honest online parties share a key with each other honest online party. Then the
messages of at most `n_h - κ` honest online parties for a bundle are uniform, however many preparers are absent. -/
theorem anchor_online {O E : Finset G.H} (key : ∀ B ∈ G.family, #B = G.kappa + 1) (hO : O ⊆ u.req.O \ C) (cO : #O = G.kappa)
    (an : ∀ j ∈ u.req.O \ C, j ∉ O → insert j O ∈ G.family) (b : (u.bundle t₀ c n).Nonempty) (hE : E ⊆ u.req.O \ C)
    (few : #E + G.kappa ≤ #(u.req.O \ C)) (known : G.Streams) :
    (unif G.Streams).map (fun hid (j : E) => (speech A t₀ d (hid.mix C known) u j).2.2 c n) = unif (E → G.P c) := by
  rw [← anchored (A := A) (t₀ := t₀) (d := d) (c := c) (n := n) key hO cO an hE few known]
  exact congrArg (PMF.map · _) (funext fun hid => funext fun j => speech_point (mem_sdiff.1 (hE j.2)).1 b)

/-! ## Profiles and families -/

/-- `N` holders, all of them preparers, `f` corrupt and `T` online, with checks that fold and no round of approval. -/
@[reducible] def crowd (N f T : ℕ) : Profile where
  N := N; f := f; M := N; T := T; approvers := f + 1; σ := design
  fixed := true; carry := false; fast := false; approval := false; late := false
  Opens O _ P := O ⊆ P
theorem crowd_valid {N f T : ℕ} (h : 2 * f + 1 ≤ T) (h' : T ≤ N) (small : N ≤ 255) : (crowd N f T).Valid where
  online := ⟨h, h', le_rfl⟩
  approvers := ⟨le_rfl, by change f + 1 ≤ T; omega⟩
  meet := .inl rfl
  fast := nofun
  approval := nofun
  late := nofun
  opens O _ := ⟨subset_rfl, fun _ _ _ _ k p p' =>
    lt_of_lt_of_le (by change #O = T at k; change f < _; omega) (card_le_card (subset_inter p p'))⟩
  small := small
/-- The rules on keys for covers: their sizes and the anchors. -/
def Keyed (G : Engine Γ) : Prop := (∀ B ∈ G.family, #B = G.kappa + 1) ∧
  ∀ A : Finset G.H, Γ.M ≤ #A + Γ.f → ∃ O ⊆ A, #O = G.kappa ∧ ∀ j ∉ O, insert j O ∈ G.family
theorem spare_iff : G.Spare ↔ Γ.T = Γ.M ∧ 2 * Γ.f + G.kappa ≤ Γ.M ∧ G.kappa ≤ Γ.f + 1 ∧ Keyed G :=
  ⟨fun s => ⟨s.all, s.room, s.few, s.keys, s.anchors⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
/-- The keys of the two anchors `{0, 1}` and `{2, 3}` among five holders. -/
def twoAnchors : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {2, 3, 4}}
/-- **Four of five.** On two slots with one corrupt holder, this family meets all rules for packed places but that all preparers are online. If
holder 0 is corrupt and holder 2 is absent, each key among the online parties has a corrupt holder. If holder 1 is absent in its
place, the anchor `{2, 3}` is honest and online. -/
theorem four_of_five (G : Engine (crowd 5 1 4)) (k : G.kappa = 2) (e : G.family = twoAnchors) :
    (2 * 1 + G.kappa ≤ 4 ∧ G.kappa ≤ 1 + 1 ∧ Keyed G ∧ ¬ G.Spare) ∧
    (∀ u : G.Sight, u.req.O = {0, 1, 3, 4} → Exposed {0} u) ∧
    ∀ u : G.Sight, u.req.O = {0, 2, 3, 4} → ({2, 3} : Finset G.H) ⊆ u.req.O \ {0} ∧ ∀ j ∉ ({2, 3} : Finset G.H), insert j {2, 3} ∈ G.family := by
  have a : ∀ B ∈ twoAnchors, B ⊆ {0, 1, 3, 4} → ¬ Disjoint B {0} := by decide
  have b : ({2, 3} : Finset (Fin 5)) ⊆ {0, 2, 3, 4} \ {0} ∧ ∀ j ∉ ({2, 3} : Finset (Fin 5)), insert j {2, 3} ∈ twoAnchors := by decide
  have c : ∀ A : Finset (Fin 5), 5 ≤ #A + 1 → ∃ O ⊆ A, #O = 2 ∧ ∀ j ∉ O, insert j O ∈ twoAnchors := fun A hA =>
    ((by decide : ∀ A : Finset (Fin 5), 5 ≤ #A + 1 → {0, 1} ⊆ A ∨ {2, 3} ⊆ A) A hA).elim (⟨_, ·, by decide⟩) (⟨_, ·, by decide⟩)
  simp only [Keyed, Exposed, k, e]
  exact ⟨⟨le_rfl, le_rfl, ⟨by decide, c⟩, fun s => absurd s.all (by decide)⟩, fun u o => o ▸ a, fun u o => o ▸ b⟩
end ExactSeeds.SlotRuns.Witness
