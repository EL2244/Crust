import ExactSeeds.SlotRuns.Witness.ControlsBase
/-! # Tools for the controls on slots: bundles

The points of a bundle are a bare point plus a cover. The bare points lie on one polynomial, whose values on the slots join the true
replies. Covers from keys of `κ + 1` online parties vanish on the slots, and hidden keys move the covers by each word that is zero at the
corrupt parties. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open SeedEngine.Proof
variable {Γ : Profile} {G : Engine Γ}

section Defs
variable (A : Mat) (t₀ : Vec 6 Fq) (w : G.Wires) (d : Dealt G) (t : G.Streams) (u : G.Sight)
/-- The point of `j` for a bundle with no cover. -/
def bare (j : G.H) : G.Packet := fun c n => ∑ s, (G.slots c).basis s ((G.pts c).x j) *
  u.joined t₀ c n (fun a x => (u.seen a).part A (hand w t (u.seen a).tag (some j)) c x s) s
/-- The keys for covers among the online parties. -/
def keys : Finset (Finset G.H) := {B ∈ G.family | B ⊆ u.req.O}
/-- The cover of `j`. -/
def covering (j : G.H) : G.Packet := fun c n => (G.slots c).cover u.req.O (keys u) (t.cover (u.round + 1 : ℕ) u.g · c n) j
theorem packet_eq (j : G.H) (c n) : packet A t₀ w t u j c n = bare A t₀ w t u j c n + covering t u j c n := rfl
/-- The joined parts of a bundle in the slot `s`, on the points of a holder or on values. -/
def joinedAt (c : Rg) (n : Fin G.room) (s : G.Sl) (o : Option G.H) : G.P c :=
  u.joined t₀ c n (fun a x => (u.seen a).part A (d.hand t (u.seen a).tag o) c x s) s
/-- The point of `j` for a bundle, from its own points on the wires. -/
def point (c : Rg) (n : Fin G.room) (j : G.H) : G.P c := packet A t₀ (d.at (some j)) t u j c n
/-- The form less the mask of a place, on values. -/
def net (a : ℕ) (c : Rg) (x : Place Γ.σ c) : G.P c := Proof.formOn A (u.seen a) (d.flat t (u.seen a).tag) Γ.fast c x
end Defs

variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {c : Rg} {n : Fin G.room}
theorem bare_eq (j : G.H) : bare A t₀ (d.at (some j)) t u j c n =
    ∑ s, (G.slots c).basis s ((G.pts c).x j) * joinedAt A t₀ d t u c n s (some j) := rfl
/-- An online party sends its point for each bundle that has a place. -/
theorem speech_point {j : G.H} (hj : j ∈ u.req.O) (b : (u.bundle t₀ c n).Nonempty) :
    (speech A t₀ d t u j).2.2 c n = point A t₀ d t u c n j := if_pos ⟨hj, b⟩
theorem mem_bundle {y} : y ∈ u.bundle t₀ c n ↔ (u.Holds t₀ y.1 (.plain c y.2) ∧ G.packs c y.2) ∧ (u.pos t₀ c y).1 = n := by
  simp only [Sight.bundle, Sight.packed, mem_filter, mem_univ, true_and]
/-- If the part of each place of the bundle has degree `k`, so have the joined parts. -/
theorem lies_joined {k : ℕ} {s : G.Sl}
    (h : ∀ y ∈ u.bundle t₀ c n, LiesP c s k fun o => (u.seen y.1).part A (d.hand t (u.seen y.1).tag o) c y.2 s) :
    LiesP c s k (joinedAt A t₀ d t u c n s) := Shares.sum _ fun y hy => (h y (mem_filter.1 hy).1).const_mul _
/-- If only places that may be packed are packed, the degree is at most `2f`. -/
theorem lies_joined_two (p : ∀ x, G.packs c x → Packable Γ c x) (s : G.Sl) : LiesP c s (2 * Γ.f) (joinedAt A t₀ d t u c n s) :=
  lies_joined fun _ hy => lies_part (laid d t _ s) A _ (p _ (mem_bundle.1 hy).1.2)
/-- On values, a packed place has its whole form less the mask at home. -/
theorem part_home (s : G.Seen) (v : G.Hand) {x} (p : G.packs c x) :
    s.part A (fun _ => v) c x (s.home c x) = Proof.formOn A s v Γ.fast c x := by
  rw [← Proof.sum_part, sum_eq_single_of_mem (s.home c x) (mem_univ _) fun _ _ ne => Proof.part_away A s _ p ne.symm]
/-- On values, the joined parts join the forms less the masks. -/
theorem joinedAt_none (s : G.Sl) : joinedAt A t₀ d t u c n s none = u.joined t₀ c n (fun a => net A d t u a c) s := by
  simp only [joinedAt, Sight.joined, Dealt.hand_none, net]
  refine sum_congr rfl fun y hy => ?_
  rw [← part_home _ _ (mem_bundle.1 (mem_filter.1 hy).1).1.2, ← (mem_filter.1 hy).2, Sight.home]
/-- The bare points lie on one polynomial of degree at most `κ - 1 + k`, whose value in each slot is the joined value. -/
theorem bare_shares {k : ℕ} (h : ∀ s, LiesP c s k (joinedAt A t₀ d t u c n s)) (s : G.Sl) :
    (G.pts c).Shares ((G.slots c).a s) Set.univ (G.kappa - 1 + k) (fun j => bare A t₀ (d.at (some j)) t u j c n)
      (joinedAt A t₀ d t u c n s none) := Packing.shares_joined (G.slots c) h s
theorem keys_card (h : ∀ B ∈ G.family, #B = G.kappa + 1) : ∀ B ∈ keys u, B ⊆ u.req.O ∧ #B = G.kappa + 1 :=
  fun B hB => ⟨(mem_filter.1 hB).2, h B (mem_filter.1 hB).1⟩
theorem kappa_pos : 0 < G.kappa := Fintype.card_pos_iff.2 ⟨G.base⟩
/-- **A whole bundle.** The points of all online parties decode to the joined values. -/
theorem decode_point {k : ℕ} (h : ∀ s, LiesP c s k (joinedAt A t₀ d t u c n s)) (key : ∀ B ∈ G.family, #B = G.kappa + 1)
    (l : k + G.kappa ≤ #u.req.O) : (G.slots c).decode u.req.O (point A t₀ d t u c n) = fun s => joinedAt A t₀ d t u c n s none := by
  have := kappa_pos (G := G)
  refine (Cover.decode_add (G.slots c) _ (fun j => covering t u j c n)).trans ?_
  rw [show (G.slots c).decode u.req.O (fun j => covering t u j c n) = 0 from Cover.decode_cover _ (keys_card key) _, add_zero]
  exact funext fun s => Packing.decode_eq _ ((bare_shares h s).of_univ _) (by omega)
/-- **A bundle completes early.** The points of `D` and the joined values on the slots `Z` give the joined value in each slot, if they
are as many as the online parties. -/
theorem completes {k : ℕ} (h : ∀ s, LiesP c s k (joinedAt A t₀ d t u c n s)) (key : ∀ B ∈ G.family, #B = G.kappa + 1)
    (l : k + G.kappa ≤ #u.req.O) {Z : Finset G.Sl} {D : Finset G.H} (hD : D ⊆ u.req.O) (many : #u.req.O ≤ #Z + #D) (s : G.Sl) :
    SeedEngine.lagrange (Sum.elim (G.slots c).a (G.pts c).x) (Z.disjSum D)
      (Sum.elim (fun s => joinedAt A t₀ d t u c n s none) (point A t₀ d t u c n)) ((G.slots c).a s) = joinedAt A t₀ d t u c n s none := by
  have := kappa_pos (G := G)
  have e (s) := (Cover.decode_eq (G.slots c) ..).symm.trans (congrFun (decode_point h key l) s)
  have deg := Cover.degree_through (G.pts c) u.req.O (point A t₀ d t u c n)
  rw [← e s, SeedEngine.Interp.eval_eq (Sum.elim (G.slots c).a (G.pts c).x) (Z.disjSum D) ?_ _ ?_, SeedEngine.lagrange]
  · refine sum_congr rfl ?_
    rintro (i | i) hi
    · rw [mul_comm, Sum.elim_inl, Sum.elim_inl, e]; congr!
    · rw [mul_comm, Sum.elim_inr, Sum.elim_inr, Cover.through_point _ _ (hD (inr_mem_disjSum.1 hi))]; congr!
  · rintro (i | i) - (k | k) - ne
    · exact (G.slots c).apart i k fun e => ne (e ▸ rfl)
    · exact (G.slots c).slot i k
    · exact ((G.slots c).slot k).symm i
    · exact (G.pts c).apart i k fun e => ne (e ▸ rfl)
  · rw [card_disjSum]
    by_cases z : Cover.through (G.pts c) u.req.O (point A t₀ d t u c n) = 0
    · rw [z, Polynomial.natDegree_zero]; omega
    · exact ((Polynomial.natDegree_lt_iff_degree_lt z).2 deg).trans_le many
/-- A slot in which the bundle has no place holds zero. -/
theorem joinedAt_fill {s : G.Sl} (h : ∀ y ∈ u.bundle t₀ c n, u.home c y ≠ s) (o) : joinedAt A t₀ d t u c n s o = 0 :=
  sum_eq_zero fun y hy => absurd (mem_filter.1 hy).2 (h y (mem_filter.1 hy).1)
/-- What the points of `D` give at the slot `s` if all other slots hold zero. -/
def early (c : Rg) (D : Finset G.H) (y : G.H → G.P c) (s : G.Sl) : G.P c :=
  SeedEngine.lagrange (Sum.elim (G.slots c).a (G.pts c).x) ((univ.erase s).disjSum D) (Sum.elim 0 y) ((G.slots c).a s)
/-- If all places of a bundle stand in one slot, the points of all but `κ - 1` online parties give the joined value there. -/
theorem early_eq {k : ℕ} (h : ∀ s, LiesP c s k (joinedAt A t₀ d t u c n s)) (key : ∀ B ∈ G.family, #B = G.kappa + 1)
    (l : k + G.kappa ≤ #u.req.O) {D : Finset G.H} (hD : D ⊆ u.req.O) (many : #u.req.O < #D + G.kappa) {s : G.Sl}
    (fill : ∀ y ∈ u.bundle t₀ c n, u.home c y = s) : early c D (point A t₀ d t u c n) s = joinedAt A t₀ d t u c n s none := by
  rw [← completes h key l (Z := univ.erase s) hD (by rw [card_erase_of_mem (mem_univ _), card_univ]; change _ ≤ G.kappa - 1 + _; omega) s]
  refine sum_congr rfl ?_
  rintro (i | i) hi
  · exact congrArg (· * _) (joinedAt_fill (fun y hy e => ne_of_mem_erase (inl_mem_disjSum.1 hi) (e.symm.trans (fill y hy))) none).symm
  · rfl
/-- A coordinate of the joined value at the home of a place gives the value of this place back. -/
theorem coord_joined (co : ∀ b < G.wide, ∀ b' < G.wide, ∀ v, G.coordE b (G.θ b' * G.bit v) = if b = b' then v else 0)
    (po : ∀ D h, ∀ y ∈ D, (G.pos c D h y).2 < G.width c ∧ ∀ y' ∈ D, h y = h y' → G.pos c D h y = G.pos c D h y' → y = y')
    (v : Fin G.most → Place Γ.σ c → c.V) {y} (hy : y ∈ u.packed t₀ c) :
    G.coord c (u.pos t₀ c y).2 (u.joined t₀ c (u.pos t₀ c y).1 (fun a x => G.up c (v a x)) (u.home c y)) = v y.1 y.2 := by
  have one : ∀ b < G.width c, ∀ b' < G.width c, ∀ v, G.coord c b (G.theta c b' * G.up c v) = if b = b' then v else 0 := by
    cases c
    · exact co
    all_goals
      intro b hb b' hb' v
      rw [if_pos ((Nat.lt_one_iff.1 hb).trans (Nat.lt_one_iff.1 hb').symm)]
      exact one_mul v
  rw [Sight.joined, map_sum]
  refine (sum_eq_single_of_mem y ?_ fun y' h' ne => ?_).trans ((one _ (po _ _ y hy).1 _ (po _ _ y hy).1 _).trans (if_pos rfl))
  · exact mem_filter.2 ⟨mem_filter.2 ⟨hy, rfl⟩, rfl⟩
  obtain ⟨h', e⟩ := mem_filter.1 h'
  obtain ⟨h', e'⟩ := mem_filter.1 h'
  exact (one _ (po _ _ y hy).1 _ (po _ _ y' h').1 _).trans (if_neg fun z => ne ((po _ _ y' h').2 y hy e (Prod.ext e' z.symm)))

/-! ## What reads which stream -/

/-- A bare point reads masks only. -/
theorem bare_congr {t' : G.Streams} (e : t.mask = t'.mask) (w : G.Wires) (j : G.H) : bare A t₀ w t u j = bare A t₀ w t' u j := by
  have h (g) : hand w t g (some j) = hand w t' g (some j) := by unfold hand; rw [e]
  funext c n; simp only [bare, h]
/-- A corrupt party has its point from the named points and the known streams. -/
theorem point_known {C : Finset G.H} (hC : C ⊆ G.plus.1) {j : G.H} (hj : j ∈ C) (hid known : G.Streams) :
    point A t₀ d (hid.mix C known) u c n j = packet A t₀ (d.named j) known u j c n := by
  rw [point, at_known (hC hj), packet_eq, packet_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [bare, hand_known (hC hj)]
  · simp only [covering, SeedEngine.Slots.cover, sum_filter]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with hB
    · simp only [Streams.mix, if_neg (show ¬ Disjoint B C from fun h => disjoint_left.1 h hB hj)]
    · rfl
/-- The streams that hold `e` at the covers of one bundle under the digest of `u`, and zeros elsewhere. -/
def oneCover (u : G.Sight) (c : Rg) (n : Fin G.room) (e : Finset G.H → G.P c) : G.Streams :=
  ⟨0, 0, 0, 0, 0, fun _ g B => if g = u.g then Pi.single c (Pi.single n (e B)) else 0⟩
/-- Such a shift of the hidden streams moves the points of this bundle by the cover from the hidden keys, and no point under another
digest. -/
theorem point_shift (C : Finset G.H) (hid known : G.Streams) (e : Finset G.H → G.P c) (v : G.Sight) (j : G.H) :
    point A t₀ d ((shift (oneCover u c n e) hid).mix C known) v c n j = point A t₀ d (hid.mix C known) v c n j +
      if v.g = u.g then (G.slots c).cover v.req.O {B ∈ keys v | Disjoint B C} e j else 0 := by
  rw [point, point, packet_eq, packet_eq, add_assoc, bare_congr (t' := hid.mix C known) (by simp [Streams.mix, shift, oneCover])]
  refine congrArg _ ?_
  split_ifs with g
  · simp only [covering, SeedEngine.Slots.cover, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    simp only [Streams.mix, shift, oneCover, Equiv.coe_fn_mk, Pi.add_apply, if_pos g]
    split_ifs <;> simp [add_mul]
  · simp only [covering, Streams.mix, shift, oneCover, Equiv.coe_fn_mk, Pi.add_apply, if_neg g, add_zero]
/-- With an honest anchor among the online parties, hidden keys give each word that is zero at the corrupt parties. -/
theorem hidden_span {C O : Finset G.H} (key : ∀ B ∈ G.family, #B = G.kappa + 1) (hO : O ⊆ u.req.O \ C) (cO : #O = G.kappa)
    (an : ∀ j ∈ u.req.O \ C, j ∉ O → insert j O ∈ G.family) {z : G.H → G.P c} (hz : (G.slots c).decode u.req.O z = 0)
    (hC : ∀ j ∈ u.req.O ∩ C, z j = 0) :
    ∃ e : Finset G.H → G.P c, ∀ j ∈ u.req.O, (G.slots c).cover u.req.O {B ∈ keys u | Disjoint B C} e j = z j := by
  refine Cover.covers_span (G.slots c) (fun B hB => keys_card key B (mem_filter.1 hB).1) cO (T := (u.req.O \ C) \ O) (fun l hl => ?_) hz
    fun l hl a b => hC l (mem_inter.2 ⟨hl, by_contra fun k => b (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hl, k⟩, a⟩)⟩)
  obtain ⟨a, b⟩ := mem_sdiff.1 hl
  have sub : insert l O ⊆ u.req.O \ C := insert_subset a hO
  have : insert l O ∈ {B ∈ keys u | Disjoint B C} :=
    mem_filter.2 ⟨mem_filter.2 ⟨an l a b, sub.trans sdiff_subset⟩, disjoint_of_subset_left sub sdiff_disjoint⟩
  exact ⟨b, by convert this⟩
end ExactSeeds.SlotRuns.Witness
