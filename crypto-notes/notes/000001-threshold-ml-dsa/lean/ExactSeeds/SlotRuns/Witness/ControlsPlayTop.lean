import ExactSeeds.SlotRuns.Witness.ControlsBundles
/-! # A packed Top on messages

In the round of Top the bundles on bits hold bits of `w₁` only, in forms of degree `f`. The points of all online parties decode to these bits.
If the bits stand in one slot, the points of all but `κ - 1` online parties give them. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
variable {Γ : Profile} {G : Engine Γ}

/-- The place of bit `i` of coefficient `k` of the high bits, on the attempt at position `a`. -/
abbrev topAt (a : Fin G.most) (k : Fin (6 * 256)) (i : Fin 4) : Fin G.most × Place Γ.σ .two := (a, .top k i)
variable (G) in
/-- What a packed Top takes from the rules of an engine: Top is packed, each key for covers has `κ + 1` holders, coordinates read the bits
of a point back, and two packed places of one slot have two positions. -/
structure PacksTop : Prop where
  top : ∀ k i, G.packs .two (.top k i)
  keys : ∀ B ∈ G.family, #B = G.kappa + 1
  coords : ∀ b < G.wide, ∀ b' < G.wide, ∀ v, G.coordE b (G.θ b' * G.bit v) = if b = b' then v else 0
  pos : ∀ D h, ∀ y ∈ D, (G.pos .two D h y).2 < G.width .two ∧ ∀ y' ∈ D, h y = h y' → G.pos .two D h y = G.pos .two D h y' → y = y'
/-- A valid engine that packs Top has these. -/
theorem packsTop (V : G.Valid) (top : ∀ k i, G.packs .two (.top k i)) : PacksTop G :=
  ⟨top, (V.packs _ _ (top 0 0)).1.keys, V.coords, V.pos .two⟩

section Read
variable (t₀ : Vec 6 Fq) (u : G.Sight) (a : Fin G.most) (y : G.H → G.Packet)
/-- The bits that the points `y` of all online parties give at the places of Top. -/
def readAll (k : Fin (6 * 256)) (i : Fin 4) : ZMod 2 := G.coord .two (u.pos t₀ .two (topAt a k i)).2
  ((G.slots .two).decode u.req.O (y · .two (u.pos t₀ .two (topAt a k i)).1) (u.home .two (topAt a k i)))
/-- The bits that the points of `D` alone give, with zeros on all slots but the home of the place. -/
def readEarly (D : Finset G.H) (k : Fin (6 * 256)) (i : Fin 4) : ZMod 2 := G.coord .two (u.pos t₀ .two (topAt a k i)).2
  (early .two D (y · .two (u.pos t₀ .two (topAt a k i)).1) (u.home .two (topAt a k i)))
end Read

variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {a : Fin G.most} {n : Fin G.room}
theorem early_congr {c : Rg} {D : Finset G.H} {y y' : G.H → G.P c} (h : ∀ j ∈ D, y j = y' j) (s) : early c D y s = early c D y' s := by
  refine sum_congr rfl ?_
  rintro (i | i) hi
  exacts [rfl, congrArg (· * _) (h i (inr_mem_disjSum.1 hi))]
section Top
variable (h : u.step t₀ = .top)
include h
theorem bundle_top {y} (hy : y ∈ u.bundle t₀ .two n) : ∃ k i, y.2 = .top k i := by
  obtain ⟨b, ⟨k, i⟩ | x⟩ := y
  · exact ⟨k, i, rfl⟩
  · obtain ⟨-, side, e, -⟩ := (mem_bundle.1 hy).1.1
    rw [h] at e; cases e
/-- The joined parts have degree `f`. -/
theorem lies_joined_top (s : G.Sl) : LiesP .two s Γ.f (joinedAt A t₀ d t u .two n s) := lies_joined fun y hy => by
  obtain ⟨k, i, e⟩ := bundle_top h hy
  rw [e]; exact lies_top (laid d t _ s) A _ k i
/-- The coordinate of a place in the joined value is its bit. -/
theorem coord_top (p : PacksTop G) (act : u.Active a) (k i) :
    G.coord .two (u.pos t₀ .two (topAt a k i)).2 (joinedAt A t₀ d t u .two (u.pos t₀ .two (topAt a k i)).1 (u.home .two (topAt a k i)) none) =
      d.val .two (.top (u.seen a).name k i) := by
  let v (b : Fin G.most) : Place Γ.σ .two → ZMod 2 := fun | .top k i => d.val .two (.top (u.seen b).name k i) | _ => 0
  rw [joinedAt_none]
  refine Eq.trans (congrArg _ (sum_congr rfl fun y hy => ?_))
    (coord_joined (u := u) (t₀ := t₀) p.coords p.pos v (y := topAt a k i) (mem_filter.2 ⟨mem_univ _, ⟨h, act⟩, p.top k i⟩))
  obtain ⟨b, x⟩ := y
  obtain ⟨k, i, rfl⟩ := bundle_top h (mem_filter.1 hy).1
  simp only [net, Proof.formOn, Seen.cross, Seen.line, Seen.known, Hand.masked, zero_add, add_zero, sub_zero]
  rfl
theorem top_sent (p : PacksTop G) (act : u.Active a) (k i) {j : G.H} (hj : j ∈ u.req.O) :
    (speech A t₀ d t u j).2.2 .two (u.pos t₀ .two (topAt a k i)).1 = point A t₀ d t u .two (u.pos t₀ .two (topAt a k i)).1 j :=
  speech_point hj ⟨topAt a k i, mem_bundle.2 ⟨⟨⟨h, act⟩, p.top k i⟩, rfl⟩⟩
/-- **A packed Top opens.** The messages of all online parties decode to the bits. -/
theorem read_all (p : PacksTop G) (act : u.Active a) (l : Γ.f + G.kappa ≤ #u.req.O) {y : G.H → G.Packet}
    (hy : ∀ j ∈ u.req.O, y j = (speech A t₀ d t u j).2.2) (k i) : readAll t₀ u a y k i = d.val .two (.top (u.seen a).name k i) := by
  rw [readAll, SeedEngine.Proof.Cover.decode_congr _ fun j hj => (congrFun₂ (hy j hj) _ _).trans (top_sent h p act k i hj),
    decode_point (lies_joined_top h) p.keys l]
  exact coord_top h p act k i
/-- **It opens early.** If all bits stand in one slot, the messages of all but `κ - 1` online parties give them. -/
theorem read_early (p : PacksTop G) (act : u.Active a) (l : Γ.f + G.kappa ≤ #u.req.O) {D : Finset G.H} (hD : D ⊆ u.req.O)
    (many : #u.req.O < #D + G.kappa) {s : G.Sl} (one : ∀ b, u.Active b → ∀ k i, (u.seen b).lay.1.top k i = s) {y : G.H → G.Packet}
    (hy : ∀ j ∈ D, y j = (speech A t₀ d t u j).2.2) (k i) : readEarly t₀ u a y D k i = d.val .two (.top (u.seen a).name k i) := by
  rw [readEarly, early_congr fun j hj => (congrFun₂ (hy j hj) _ _).trans (top_sent h p act k i (hD hj)),
    early_eq (lies_joined_top h) p.keys l hD many fun y hy => ?_]
  · exact coord_top h p act k i
  · obtain ⟨b, x⟩ := y
    obtain ⟨k', i', rfl⟩ := bundle_top h hy
    exact (one b (mem_bundle.1 hy).1.1.2 k' i').trans (one a act k i).symm
end Top
/-- A corrupt party has its points for bundles from the named points and the known streams. -/
theorem speech_known {C : Finset G.H} (hC : C ⊆ G.plus.1) {j : G.H} (hj : j ∈ C) (hid known : G.Streams) :
    (message A t₀ (d.named j) known u j).2.2 = (speech A t₀ d (hid.mix C known) u j).2.2 :=
  funext₂ fun _ _ => ite_congr rfl (fun _ => (point_known hC hj hid known).symm) fun _ => rfl
end ExactSeeds.SlotRuns.Witness
