import GyreHelped.Engine.Witness.Relay.Claims
/-! # Tables for the relay

The random sharings of a take have degree at most `D₀`, and each helper that is given what the dealers sent extracts its points of
them (`tape_sent`). A key batch that is not void gives the key and seed of some draw, and a live lane the values of some draw
(`exists_drawsKey`, `exists_drawsLane`). From any table, a shift of streams between honest helpers gives any draw of a key and of an
attempt, and keeps every key `Kᵢ`, every blind, every cover, all other streams and the points of `h` helpers (`exists_table`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image
open Gyre.Circuit (KeyDraw)

variable {p : Setup} {L : Layer.LockField}

/-! ## The polynomials of a take -/

theorem tapePoly_natDegree {g : Geometry} (hg : g.Ok) (st : Deal.Streams g.M) (x : ℕ) : (tapePoly g st x).natDegree ≤ g.D₀ :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (Deal.natDegree_randomPoly hg st i _)

theorem tape_sent {g : Geometry} (hg : g.Ok) (c : Deal.Count) (st : Deal.Streams g.M) (j : Fin g.M) {x : ℕ} (hx : x < c.random) :
    Deal.tape g st (fun i => Deal.sent g c st i j) j x = (tapePoly g st x).eval (helperPt j) := by
  show Deal.extract g (fun i => Deal.takenRandom g st i j (Deal.sent g c st i j)) x = _
  rw [Deal.extract_eq, tapePoly, eval_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, Deal.takenRandom_sent hg c st i j (Deal.div_lt_of_lt_mul (hx.trans_le (dealings_le hg _).2))]

/-- A shift of the streams between helpers outside `C` moves the random sharings of a take by any polynomials of degree at most `D₀`
that are zero on `C`. -/
theorem tapePoly_shift {g : Geometry} (hg : g.Ok) {n : ℕ} (hn : n ≤ 2 ^ 25) {C : Finset (Fin g.M)} (hC : #C ≤ g.h) {Δ : ℕ → Fq[X]}
    (hΔ : ∀ x, (Δ x).natDegree ≤ g.D₀ ∧ ∀ j ∈ C, (Δ x).eval (helperPt j) = 0) :
    ∃ δ : Deal.Streams g.M, (∀ i j x, i ∈ C ∨ j ∈ C ∨ 2 ^ 60 ≤ x → δ i j x = 0) ∧ (∀ i j u, δ i j (Deal.place .cover u) = 0) ∧
      ∀ st, ∀ x < n, tapePoly g (st + δ) x = tapePoly g st x + Δ x := by
  have hf := Deal.ok_facts hg
  obtain ⟨D, hD, hcard⟩ := exists_subset_card_eq (s := univ \ C) (n := g.M - g.h)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
  have hG : Deal.Good g C D (Δ, 0) :=
    ⟨fun i hi => (mem_sdiff.1 (hD hi)).2, fun x => (hΔ x).1, fun x => (hΔ x).2, fun _ _ _ => rfl, fun _ => map_zero _⟩
  refine ⟨Deal.shift g ⟨n, 0⟩ C D (Δ, 0), fun i j x h => Deal.shift_support i j x (h.imp_right (Or.imp_right fun hx hb => ?_)),
    fun i j u => Deal.shift_support i j _ (.inr (.inr fun hb => ?_)), fun st x hx => ?_⟩
  · exact absurd (place_lt hg (c := ⟨n, 0⟩) (by simpa using hn) hb) (by omega)
  · have h0 : Deal.dealings g 0 = 0 := by unfold Deal.dealings; exact Nat.div_eq_of_lt (by omega)
    simp [Deal.batchPlaces, h0, Deal.place, Deal.Use.tag, Nat.pair_eq_pair] at hb
  · have hu : x / (g.M - g.h) < Deal.dealings g n := Deal.div_lt_of_lt_mul (hx.trans_le (dealings_le hg _).2)
    have ho : x % (g.M - g.h) < #D := by rw [hcard]; exact Nat.mod_lt _ (by omega)
    have e := Deal.sum_comb (Deal.hM hg) D Δ (x / (g.M - g.h)) ho
    rw [show x / (g.M - g.h) * #D + x % (g.M - g.h) = x by rw [hcard]; exact Nat.div_add_mod' x _] at e
    rw [tapePoly, tapePoly, ← e, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Deal.randomPoly_shift (c := ⟨n, 0⟩) hg hG st i hu, mul_add, smul_eq_C_mul]

/-! ## Draws -/

theorem exists_drawsKey {τ : ℕ → Fin 1 → Fq} (h : (Key.circuit LinearMap.id τ).run.2 ≠ none) : ∃ k, DrawsKey τ k := by
  obtain ⟨Ψ, hΨ⟩ := Key.generates.1
  let T : Key.Tape := fun i => τ i.val 0
  have e : Key.circuit LinearMap.id τ = Key.circuit LinearMap.id (Key.clear T) := Key.circuit_reads _ _ _ fun i hi => by
    funext s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    simp [Key.clear, Gyre.Circuit.nth, hi, T]
  obtain ⟨⟨τ₀, k⟩, hx⟩ := Ψ.surjective (T, (0, 0, fun _ => 0))
  have h2 := (hΨ τ₀ k).2.1
  rw [hx, ← e] at h2
  rw [h2] at h
  cases ho : (Key.circuit LinearMap.id (Key.clear τ₀)).run.2 with
  | none => rw [ho] at h; exact (h rfl).elim
  | some o => exact ⟨k, o, by rw [h2, ho]; rfl⟩

theorem exists_drawsLane {κ : ℕ} (A : Mat) (τ : ℕ → Fin κ → Fq) (l : Fin κ)
    (h : ((Circuit.groups LinearMap.id 1 A τ).run.2 0).void l = false) :
    ∃ δ, DrawsLane A ((Circuit.groups LinearMap.id 1 A τ).run.2 0) l δ := by
  obtain ⟨Θ, -, hΘ⟩ := Circuit.prepares κ 1 A Finset.univ
  obtain ⟨⟨τ₀, δ⟩, hx⟩ := Θ.surjective (τ, fun _ => (0, 0, 0, 0))
  obtain ⟨-, h0⟩ := hΘ τ₀ δ
  obtain ⟨h1, h2, h3⟩ := h0 0
  simp only [hx] at h1 h2 h3
  refine ⟨δ (0, l), h, ?_⟩
  rw [(h3 l).1, if_pos ⟨Finset.mem_univ _, h2 ▸ h⟩, h1]

/-! ## Shifts of a table -/

/-- The table that holds the streams `δ` among helpers at take `k` of the dealing `d` of run `r`, and zero elsewhere. -/
def slotShift (r : Run p) (d : Dealing p) (k : ℕ) (δ : Deal.Streams p.M) : Table p L :=
  tableOf fun r' d' k' => if r' = r ∧ d' = d ∧ k' = k then δ else 0

theorem streams_add (ω ω' : Table p L) (r : Run p) (d : Dealing p) (k : ℕ) (a b : Role p) :
    (ω + ω').streams r d k a b = ω.streams r d k a b + ω'.streams r d k a b := by
  funext x
  simp only [Table.streams, Pi.add_apply]
  split_ifs
  · rfl
  · simp

variable {r r' : Run p} {d d' : Dealing p} {k k' : ℕ} {δ : Deal.Streams p.M}
theorem streams_shift_ne (ω : Table p L) (h : ¬ (r' = r ∧ d' = d ∧ k' = k)) (a b : Role p) :
    (ω + slotShift r d k δ).streams r' d' k' a b = ω.streams r' d' k' a b := by
  rw [streams_add, slotShift, tableOf_zero _ r' d' (if_neg h), add_zero]
theorem streams_shift_at (hp : p.Ok) (ω : Table p L) (hk : k < 8) (hδ : ∀ i j x, 2 ^ 60 ≤ x → δ i j x = 0) (i j : Fin p.M) :
    (ω + slotShift r d k δ).streams r d k (.inl i) (.inl j) = ω.streams r d k (.inl i) (.inl j) + δ i j := by
  have := tableOf_streams (L := L) hp (fun r' d' k' => if r' = r ∧ d' = d ∧ k' = k then δ else 0) r d hk (by simpa using hδ)
  rw [streams_add, slotShift, congrFun (congrFun this i) j]
  simp
theorem streams_shift_cases (hp : p.Ok) (ω : Table p L) (hk : k < 8) {C : Finset (Fin p.M)}
    (hδ : ∀ i j x, i ∈ C ∨ j ∈ C ∨ 2 ^ 60 ≤ x → δ i j x = 0) {a b : Role p}
    (h : (ω + slotShift r d k δ).streams r' d' k' a b ≠ ω.streams r' d' k' a b) :
    (r' = r ∧ d' = d ∧ k' = k) ∧ ∃ i j, a = .inl i ∧ b = .inl j ∧ i ∉ C ∧ j ∉ C := by
  by_cases e : r' = r ∧ d' = d ∧ k' = k
  swap; · exact (h (streams_shift_ne ω e a b)).elim
  refine ⟨e, ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := e
  have z {a b : Role p} (hab : a.isRight ∨ b.isRight) : (slotShift (L := L) r' d' k' δ).streams r' d' k' a b = 0 := by
    funext x
    unfold Table.streams
    split_ifs
    · rcases a with i | i <;> rcases b with j | j <;> first | rfl | simp at hab
    · rfl
  rcases a with i | i
  · rcases b with j | j
    · refine ⟨i, j, rfl, rfl, fun hi => h ?_, fun hj => h ?_⟩ <;>
        rw [streams_shift_at hp ω hk fun i j x hx => hδ i j x (.inr (.inr hx))]
      · rw [show δ i j = 0 from funext fun x => hδ i j x (.inl hi), add_zero]
      · rw [show δ i j = 0 from funext fun x => hδ i j x (.inr (.inl hj)), add_zero]
    · exact (h (by rw [streams_add, z (by simp), add_zero])).elim
  · exact (h (by rw [streams_add, z (by simp), add_zero])).elim
theorem streams_shift_cover (hp : p.Ok) (ω : Table p L) (hk : k < 8) {C : Finset (Fin p.M)}
    (hδ : ∀ i j x, i ∈ C ∨ j ∈ C ∨ 2 ^ 60 ≤ x → δ i j x = 0) (hc : ∀ i j u, δ i j (Deal.place .cover u) = 0) (a b : Role p) (u : ℕ) :
    (ω + slotShift r d k δ).streams r' d' k' a b (Deal.place .cover u) = ω.streams r' d' k' a b (Deal.place .cover u) := by
  by_cases h : (ω + slotShift r d k δ).streams r' d' k' a b = ω.streams r' d' k' a b
  · rw [h]
  obtain ⟨⟨rfl, rfl, rfl⟩, i, j, rfl, rfl, -⟩ := streams_shift_cases hp ω hk hδ h
  rw [streams_shift_at hp ω hk fun i j x hx => hδ i j x (.inr (.inr hx)), Pi.add_apply, hc, add_zero]

variable (w : Own p L)
theorem among_shift_ne (ω : Table p L) (h : ¬ (r' = r ∧ d' = d ∧ k' = k)) :
    w.among (ω + slotShift r d k δ) r' d' k' = w.among ω r' d' k' := by
  funext i j
  simp only [Own.among, Own.mix, streams_shift_ne ω h]
theorem among_shift_at (hp : p.Ok) (ω : Table p L) (hk : k < 8) (hδ : ∀ i j x, i ∈ p.Ch ∨ j ∈ p.Ch ∨ 2 ^ 60 ≤ x → δ i j x = 0) :
    w.among (ω + slotShift r d k δ) r d k = w.among ω r d k + δ := by
  funext i j
  simp only [Own.among, Own.mix, Pi.add_apply]
  split_ifs with h
  · rw [show δ i j = 0 from funext fun x => hδ i j x (h.imp_right .inl), add_zero]
  · exact streams_shift_at hp ω hk (fun i j x hx => hδ i j x (.inr (.inr hx))) i j

theorem geo_ok (hp : p.Ok) : (Key.geo p.M p.h).Ok := by
  obtain ⟨h1, h2, h3, h4⟩ := hp.1
  refine ⟨le_rfl, by simp, ?_, h4⟩
  unfold Geometry.D₀ at *; simp only; omega

/-- A shift at one take, between helpers outside `C'`, that adds any values to the lanes of the first `n` random sharings and keeps the
points of `C'` and every place of a cover. -/
theorem exists_shift' (hp : p.Ok) {κ : ℕ} (hg : Geometry.Ok ⟨p.M, p.h, κ⟩) (r : Run p) (d : Dealing p) (hk : k < 8) {n : ℕ}
    (hn : n ≤ 2 ^ 25) (v : ℕ → Fin κ → Fq) :
    ∃ δ : Deal.Streams p.M, (∀ i j x, i ∈ p.C' ∨ j ∈ p.C' ∨ 2 ^ 60 ≤ x → δ i j x = 0) ∧ (∀ i j u, δ i j (Deal.place .cover u) = 0) ∧
      ∀ (ω : Table p L), ∀ x < n,
      w.lanes (ω + slotShift r d k δ) κ r d k x = w.lanes ω κ r d k x + v x ∧
      ∀ j ∈ p.C', (w.tape (ω + slotShift r d k δ) κ r d k x).eval (helperPt j) = (w.tape ω κ r d k x).eval (helperPt j) := by
  have hC : #p.C' ≤ p.h := by
    have := OneKey.card_firstOut p.Ch (n := p.h - #p.Ch) (by have := OneKey.h_lt_M hp; omega)
    exact (Finset.card_union_le _ _).trans (by have := hp.2.2.2.2.1; omega)
  have hM := Deal.hM hg
  have hκ := Deal.hκ hg
  obtain ⟨δ, h1, hc, h2⟩ := tapePoly_shift hg hn (C := p.C') hC (Δ := fun x => Deal.lift p.C' (v x)) fun x =>
    ⟨(Deal.natDegree_lift hM hκ _ _).trans (by unfold Geometry.D₀; simp only; omega), fun j hj => Deal.lift_eval_helper hM hκ _ _ hj⟩
  refine ⟨δ, h1, hc, fun ω x hx => ?_⟩
  have e : w.tape (ω + slotShift r d k δ) κ r d k x = w.tape ω κ r d k x + Deal.lift p.C' (v x) := by
    unfold Own.tape
    rw [among_shift_at w hp ω hk fun i j x h => h1 i j x (h.imp (Finset.mem_union_left _) (Or.imp_left (Finset.mem_union_left _)))]
    exact h2 _ x hx
  refine ⟨?_, fun j hj => by rw [e, eval_add, Deal.lift_eval_helper hM hκ _ _ hj, add_zero]⟩
  simp only [Own.lanes, comp_apply, e, map_add]
  congr 1
  exact funext fun s => Deal.lift_eval_lane hM hκ _ _ s

theorem exists_shift (hp : p.Ok) {κ : ℕ} (hg : Geometry.Ok ⟨p.M, p.h, κ⟩) (r : Run p) (d : Dealing p) (hk : k < 8) {n : ℕ}
    (hn : n ≤ 2 ^ 25) (v : ℕ → Fin κ → Fq) :
    ∃ δ : Deal.Streams p.M, (∀ i j x, i ∈ p.C' ∨ j ∈ p.C' ∨ 2 ^ 60 ≤ x → δ i j x = 0) ∧ ∀ (ω : Table p L), ∀ x < n,
      w.lanes (ω + slotShift r d k δ) κ r d k x = w.lanes ω κ r d k x + v x ∧
      ∀ j ∈ p.C', (w.tape (ω + slotShift r d k δ) κ r d k x).eval (helperPt j) = (w.tape ω κ r d k x).eval (helperPt j) :=
  (exists_shift' w hp hg r d hk hn v).imp fun _ h => ⟨h.1, h.2.2⟩

/-- A table that `Keeps` another has its covers: each dealer's cover of each take is the same polynomial. -/
theorem Keeps.coverPoly {ω₁ ω : Table p L} {rid : Rid p} (h : Keeps w ω₁ ω rid) (κ : ℕ) (r : Run p) (d : Dealing p) (k : ℕ)
    (i : Fin p.M) (u : ℕ) :
    Deal.coverPoly ⟨p.M, p.h, κ⟩ (w.among ω r d k) i u = Deal.coverPoly ⟨p.M, p.h, κ⟩ (w.among ω₁ r d k) i u := by
  have e (j : Fin p.M) : w.among ω r d k i j (Deal.place .cover u) = w.among ω₁ r d k i j (Deal.place .cover u) := by
    simp only [Own.among, Own.mix]
    split_ifs
    exacts [rfl, h.covers ..]
  simp only [Deal.coverPoly, e]

attribute [local irreducible] Circuit.groups Key.circuit in
/-- **Tables for any draws.** From any table, one that keeps it but for honest streams of two takes, off the places of covers, gives any draw of a key and a seed,
and any draw of an attempt in every lane of a batch of one group. -/
theorem exists_table (hp : p.Ok) (ω₁ : Table p L) (rid : Rid p) (ht : rid.task.val = 1) (E : Rho → Mat) (k : KeyDraw)
    (δ : Circuit.Draw) : ∃ ω, Keeps w ω₁ ω rid ∧ DrawsKey (w.lanes ω 1 rid.run (.inr ()) 1) k ∧
      ∀ l, DrawsLane (E k.2.2) ((Circuit.groups LinearMap.id rid.task.val (E k.2.2)
        (w.lanes ω p.κ rid.run (ridDealing rid) 0)).run.2 ⟨0, by omega⟩) l δ := by
  obtain ⟨r, ⟨t, ht'⟩, ns⟩ := rid
  obtain rfl : t = 1 := ht
  set rid : Rid p := ⟨r, ⟨1, ht'⟩, ns⟩
  obtain ⟨Ψ, hΨ⟩ := Key.generates.1
  obtain ⟨τ₀, h₀⟩ := Key.premisesExist.2
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h₀
  obtain ⟨τ, hτ⟩ := exists_signTape p.κ (E k.2.2) δ
  have hs : Circuit.size p.κ ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
  obtain ⟨δ₁, a1, ac, a2⟩ := exists_shift' w hp (geo_ok hp) r (.inr ()) (k := 1) (by norm_num) (n := Key.tapeLen)
    (by norm_num [Key.tapeLen]) fun x => Key.clear (Ψ (τ₀, k)).1 x - w.lanes ω₁ 1 r (.inr ()) 1 x
  obtain ⟨δ₂, b1, bc, b2⟩ := exists_shift' w hp hp.1 r (ridDealing rid) (k := 0) (by norm_num) (n := 1 * Circuit.size p.κ)
    (by omega) fun x => τ x - w.lanes ω₁ p.κ r (ridDealing rid) 0 x
  have t1 : w.tape (ω₁ + slotShift r (.inr ()) 1 δ₁ + slotShift r (ridDealing rid) 0 δ₂) 1 r (.inr ()) 1 =
      w.tape (ω₁ + slotShift r (.inr ()) 1 δ₁) 1 r (.inr ()) 1 := by
    unfold Own.tape; rw [among_shift_ne w _ (by simp)]
  have t2 : w.tape (ω₁ + slotShift r (.inr ()) 1 δ₁) p.κ r (ridDealing rid) 0 = w.tape ω₁ p.κ r (ridDealing rid) 0 := by
    unfold Own.tape; rw [among_shift_ne w _ (by simp)]
  refine ⟨ω₁ + slotShift r (.inr ()) 1 δ₁ + slotShift r (ridDealing rid) 0 δ₂, ⟨?_, fun r' d' k' a b h => ?_,
    fun r' d' k' a b u => (streams_shift_cover hp _ (by norm_num) b1 bc a b u).trans (streams_shift_cover hp _ (by norm_num) a1 ac a b u),
    fun j hj x hx => ?_, fun j hj x hx => ?_⟩, ⟨o, ?_⟩, fun l => ?_⟩
  · exact (congrArg (· + (0 : (Run p × Fin p.N × Fin L.ℓ → L.F) × (Run p × Fin p.M × Fin 16 → Fq))) (add_zero ω₁.2)).trans (add_zero _)
  · by_cases e : (ω₁ + slotShift r (.inr ()) 1 δ₁).streams r' d' k' a b = ω₁.streams r' d' k' a b
    · obtain ⟨⟨h1, h2⟩, h3⟩ := streams_shift_cases hp _ (by norm_num) b1 (e ▸ h)
      exact ⟨h1, .inr h2, h3⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := streams_shift_cases hp _ (by norm_num) a1 e
      exact ⟨h1, .inl h2, h3⟩
  · exact (congrArg (fun f => (f x).eval (helperPt j)) t1).trans ((a2 ω₁ x hx).2 j hj)
  · exact ((b2 _ x hx).2 j hj).trans (congrArg (fun f => (f x).eval (helperPt j)) t2)
  · rw [Key.circuit_reads _ _ (Key.clear (Ψ (τ₀, k)).1) fun x hx => ?_, (hΨ τ₀ k).2.1, ho]
    · rfl
    · refine (congrArg (fun f => toLanes 1 (f x)) t1).trans (((a2 ω₁ x hx).1).trans ?_)
      exact add_sub_cancel _ _
  · have e : Circuit.groups LinearMap.id 1 (E k.2.2) (w.lanes (ω₁ + slotShift r (.inr ()) 1 δ₁ + slotShift r (ridDealing rid) 0 δ₂)
        p.κ r (ridDealing rid) 0) = Circuit.groups LinearMap.id 1 (E k.2.2) τ :=
      Circuit.reads _ _ _ _ _ _ fun x hx => by
        rw [(b2 _ x hx).1, show w.lanes (ω₁ + slotShift r (.inr ()) 1 δ₁) p.κ r (ridDealing rid) 0 x =
          w.lanes ω₁ p.κ r (ridDealing rid) 0 x from congrArg (fun f => toLanes p.κ (f x)) t2]
        exact add_sub_cancel _ _
    exact (congrArg (fun c : Circ p.κ _ (Fin 1 → _) => DrawsLane (E k.2.2) (c.run.2 0) l δ) e).mpr (hτ l)
end GyreHelped.Engine.Witness
