import GyreHelped.Engine.Proof.Carry.Sign.Reads
import GyreHelped.Engine.Proof.Deal.Moves
/-! # A move of one take, as a shift of the table

`Deal.Moves` realizes a change of the random sharings and covers of a take by a shift of the streams between honest helpers. Placed
in the table at the take's places (`embed`), the shift moves the streams of that take alone, as each process of the run reads them
(`exists_take_shift`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {κ : ℕ}

/-- Streams among helpers, placed in the table at take `k` of the dealing `d` of run `r`. -/
def embed (r : Run p) (d : Dealing p) (k : ℕ) : Deal.Streams p.M →+ Table p L :=
  AddMonoidHom.mk' (fun δ => (fun sl => if sl.1 = r ∧ sl.2.1 = d ∧ sl.2.2.1.val = k then
      (match sl.2.2.2.1, sl.2.2.2.2.1 with | .inl i, .inl j => δ i j sl.2.2.2.2.2.val | _, _ => 0) else 0, 0))
    fun a b => by
      refine Prod.ext (funext fun sl => ?_) (add_zero _).symm
      obtain ⟨r', d', k', x, y, z⟩ := sl
      simp only [Prod.fst_add, Pi.add_apply]
      split_ifs
      · rcases x with x | x <;> rcases y with y | y <;> simp
      · simp

theorem embed_snd (r : Run p) (d : Dealing p) (k : ℕ) (δ : Deal.Streams p.M) : (embed (L := L) r d k δ).2 = 0 := rfl
theorem embed_off (r : Run p) (d : Dealing p) (k : ℕ) (δ : Deal.Streams p.M) {sl : Slot p}
    (h : ¬ (sl.1 = r ∧ sl.2.1 = d ∧ sl.2.2.1.val = k)) : (embed (L := L) r d k δ).1 sl = 0 := if_neg h

theorem streams_embed (ω : Table p L) (r : Run p) (d : Dealing p) {k : ℕ} (hk : k < 8) {δ : Deal.Streams p.M}
    (hδ : ∀ i j x, p.len ≤ x → δ i j x = 0) (i j : Fin p.M) :
    (ω + embed r d k δ).streams r d k (.inl i) (.inl j) = ω.streams r d k (.inl i) (.inl j) + δ i j := by
  funext x
  simp only [Table.streams, Pi.add_apply]
  split_ifs with h
  · simp [embed]
  · rw [hδ i j x (by omega), add_zero]
theorem streams_embed_ne (ω : Table p L) (r : Run p) (d : Dealing p) {k k' : ℕ} (hk : k' ≠ k) (δ : Deal.Streams p.M) :
    (ω + embed r d k δ).streams r d k' = ω.streams r d k' := by
  funext a b x
  simp only [Table.streams]
  split_ifs with h
  · rw [Prod.fst_add, Pi.add_apply, embed_off r d k δ (fun e => hk e.2.2), add_zero]
  · rfl

theorem proc_streams_embed (ω : Table p L) {r : Run p} (d : Dealing p) {k : ℕ} (hk : k < 8) {δ : Deal.Streams p.M}
    (hδ : ∀ i j x, i ∈ p.Ch ∨ j ∈ p.Ch ∨ p.len ≤ x → δ i j x = 0) (x : Proc p κ) (hx : x.run = r) :
    x.streams (ω + embed r d k δ) d k = x.streams ω d k + δ := by
  funext i j
  simp only [Proc.streams, Proc.stream, Pi.add_apply]
  split_ifs with h1 h2
  · rw [show δ i j = 0 from funext fun y => hδ i j y (.inl h1.2), add_zero]
  · rw [show δ i j = 0 from funext fun y => hδ i j y (.inr (.inl h2.2)), add_zero]
  · rw [hx, streams_embed ω r d hk fun i j y hy => hδ i j y (.inr (.inr hy))]
theorem proc_streams_embed_ne (ω : Table p L) {r : Run p} (d : Dealing p) {k k' : ℕ} (hk : k' ≠ k) (δ : Deal.Streams p.M)
    (x : Proc p κ) (hx : x.run = r) : x.streams (ω + embed r d k δ) d k' = x.streams ω d k' := by
  funext i j
  simp only [Proc.streams, Proc.stream]
  rw [hx, streams_embed_ne ω r d hk]

/-! ## The places of a take lie in the table -/

theorem dealings_le {g : Geometry} (hg : g.Ok) (n : ℕ) : Deal.dealings g n ≤ n ∧ n ≤ (g.M - g.h) * Deal.dealings g n := by
  have hf := Deal.ok_facts hg
  unfold Deal.dealings
  obtain ⟨m, hm⟩ : ∃ m, g.M - g.h = m + 1 := ⟨g.M - g.h - 1, by omega⟩
  rw [hm]
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (Nat.div_eq_of_lt (by omega)).le
    · refine Nat.div_le_of_le_mul ?_
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have := Nat.zero_le (m * n')
      simp only [add_mul, mul_add, one_mul, mul_one]
      omega
  · have h1 := Nat.div_add_mod (n + (m + 1) - 1) (m + 1)
    have h2 : (n + (m + 1) - 1) % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
    generalize (m + 1) * ((n + (m + 1) - 1) / (m + 1)) = A at h1 ⊢
    omega

theorem place_lt {g : Geometry} (hg : g.Ok) {c : Deal.Count} (hc : c.random + c.cover ≤ 2 ^ 25) {x : ℕ}
    (hx : x ∈ Deal.batchPlaces g c) : x < 2 ^ 60 := by
  have h1 := (dealings_le hg c.random).1
  have h2 := (dealings_le hg c.cover).1
  have key : ∀ t y : ℕ, t ≤ 2 → y < 2 ^ 25 → Nat.pair t y < 2 ^ 60 := fun t y ht hy =>
    (Nat.pair_lt_max_add_one_sq t y).trans_le ((Nat.pow_le_pow_left (show max t y + 1 ≤ 2 ^ 26 by omega) 2).trans (by norm_num))
  simp only [Deal.batchPlaces, mem_union, mem_image, mem_range] at hx
  rcases hx with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩ <;> exact key _ y (by simp [Deal.Use.tag]) (by omega)

theorem checkCounts_le (κ pairs : ℕ) : (checkCounts κ pairs).1 + (checkCounts κ pairs).2 ≤ 2 ^ 25 := by
  have key : ∀ fuel len, (scheduleTo fuel len).length ≤ fuel ∧ keptOf (scheduleTo fuel len) ≤ 32 * fuel := by
    intro fuel
    induction fuel with
    | zero => intro len; simp [scheduleTo, keptOf]
    | succ fuel ih =>
      intro len
      unfold scheduleTo
      split_ifs
      · obtain ⟨h1, h2⟩ := ih ((len + 15) / 16)
        refine ⟨by simpa using h1, ?_⟩
        revert h2
        cases scheduleTo fuel ((len + 15) / 16) with
        | nil => simp [keptOf]
        | cons a s => simp [keptOf, List.getLast?_cons_cons]; omega
      · simp [keptOf]; omega
  have hs : coinShares κ ≤ 16 := by
    unfold coinShares
    rcases Nat.eq_zero_or_pos κ with rfl | h
    · simp
    · exact Nat.div_le_of_le_mul (by omega)
  obtain ⟨h1, h2⟩ := key 8 pairs
  have h3 := Nat.mul_le_mul (show (scheduleTo 8 pairs).length + 1 ≤ 9 by omega) hs
  unfold keptOf at h2
  unfold checkCounts
  rw [schedule_min]
  dsimp only
  omega

/-! ## The shift of one take -/

/-- A change of a take's random sharings by polynomials of degree at most `D₀` that are zero at the corrupt helpers, and of its covers
by vectors that are zero there and have zero lanes. -/
def TakeMove (g : Geometry) (Ch : Finset (Fin g.M)) (Δ : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)) : Prop :=
  (∀ x, (Δ.1 x).natDegree ≤ g.D₀ ∧ ∀ j ∈ Ch, (Δ.1 x).eval (helperPt j) = 0) ∧
    ∀ x, (∀ j ∈ Ch, Δ.2 x j = 0) ∧ throughLanes g.κ univ (Δ.2 x) = 0

/-- **A move of take `k` of a dealing is a shift of the table** at that take's places, additive in the move: each process of the run
reads the streams of its other takes as before; and under a move of the allowed kind each honest dealer sends as before, and each
honest receiver's random sharings and covers, as many as the take's counts, move by the move at its point. -/
theorem exists_take_shift (hg : (⟨p.M, p.h, κ⟩ : Geometry).Ok) (hCh : #p.Ch ≤ p.h) (hlen : 2 ^ 60 ≤ p.len) (r : Run p)
    (d : Dealing p) {k : ℕ} (hk : k < 8) (c : Deal.Count) (hc : c.random + c.cover ≤ 2 ^ 25) :
    ∃ S : ((ℕ → Fq[X]) × (ℕ → Fin p.M → Fq)) →+ Table p L,
      (∀ Δ, (S Δ).2 = 0 ∧ ∀ sl : Slot p, ¬ (sl.1 = r ∧ sl.2.1 = d ∧ sl.2.2.1.val = k) → (S Δ).1 sl = 0) ∧
      (∀ Δ (ω : Table p L) (x : Proc p κ) k', x.run = r → k' ≠ k → x.streams (ω + S Δ) d k' = x.streams ω d k') ∧
      ∀ Δ, TakeMove ⟨p.M, p.h, κ⟩ p.Ch Δ → ∀ (ω : Table p L) (x : Proc p κ), x.run = r →
        (∀ i j, i ∉ p.Ch → Deal.sent ⟨p.M, p.h, κ⟩ c (x.streams (ω + S Δ) d k) i j = Deal.sent ⟨p.M, p.h, κ⟩ c (x.streams ω d k) i j) ∧
        ∀ (got : Fin p.M → List Fq) j, j ∉ p.Ch →
          (∀ u < (p.M - p.h) * Deal.dealings ⟨p.M, p.h, κ⟩ c.random, Deal.tape ⟨p.M, p.h, κ⟩ (x.streams (ω + S Δ) d k) got j u =
            Deal.tape ⟨p.M, p.h, κ⟩ (x.streams ω d k) got j u + (Δ.1 u).eval (helperPt j)) ∧
          ∀ u < (p.M - p.h) * Deal.dealings ⟨p.M, p.h, κ⟩ c.cover, Deal.covers ⟨p.M, p.h, κ⟩ c (x.streams (ω + S Δ) d k) got j u =
            Deal.covers ⟨p.M, p.h, κ⟩ c (x.streams ω d k) got j u + Δ.2 u j := by
  obtain ⟨δ, hδ⟩ := Deal.moves ⟨p.M, p.h, κ⟩ c p.Ch hg hCh
  have hz : ∀ Δ i j x, i ∈ p.Ch ∨ j ∈ p.Ch ∨ p.len ≤ x → δ Δ i j x = 0 := fun Δ i j x h =>
    (hδ Δ).1 i j x (h.imp_right fun h => h.imp_right fun h hx => by have := place_lt hg hc hx; omega)
  refine ⟨(embed r d k).comp δ, fun Δ => ⟨rfl, fun sl h => embed_off r d k _ h⟩,
    fun Δ ω x k' hx hk' => proc_streams_embed_ne ω d hk' _ x hx, fun Δ hΔ ω x hx => ?_⟩
  have e : x.streams (ω + ((embed r d k).comp δ) Δ) d k = x.streams ω d k + δ Δ := proc_streams_embed ω d hk (hz Δ) x hx
  rw [e]
  exact (hδ Δ).2 hΔ.1 hΔ.2 _
end GyreHelped.Engine.SignLift
