import Refine.SeedEngine.Proof.Honest.LevelsSpread
/-! # The levels on parts and the levels of the model -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
variable {R : Type} [CommRing R] {C : Checks R}

theorem after_cons (p : Parts R) (b : ℕ) (bs : List ℕ) (apart : ℕ → Bool) (step : ℕ → List R × R) (l : ℕ) :
    p.after C (b :: bs) apart step (l + 1) =
      (p.next C b (apart 0) (step 0).1 (step 0).2).after C bs (fun i => apart (i + 1)) (fun i => step (i + 1)) l := by
  induction l with
  | zero => simp [Parts.after]
  | succ l ih => rw [Parts.after, ih, Parts.after, List.getElem!_cons_succ]
theorem model_cons (ν : ℕ → R) (c : Triple Unit R) (b : ℕ) (bs : List ℕ) (step : ℕ → (ℕ → R) × R) (l : ℕ) :
    modelAfter ν c (b :: bs) step (l + 1) = modelAfter ν (c.next ν b bs.prod () (step 0).1 (step 0).2) bs (fun i => step (i + 1)) l := by
  induction l with
  | zero => simp [modelAfter]
  | succ l ih => rw [modelAfter, ih, modelAfter, List.getElem!_cons_succ, List.drop_succ_cons]
theorem model_levels (ν : ℕ → R) (bs : List ℕ) : ∀ (c : Triple Unit R) step, modelAfter ν c bs step bs.length = Triple.levels ν () bs c step := by
  induction bs with
  | nil => exact fun _ _ => rfl
  | cons b bs ih => exact fun c step => by rw [List.length_cons, model_cons, ih, Triple.levels]
theorem kept_iff (ν : ℕ → R) (bs : List ℕ) : ∀ (c : Triple Unit R) step, c.Kept ν () bs step ↔ ∀ l < bs.length, ∀ m ∈ Ico 1 (2 * bs[l]! - 1),
    (step l).1 m = (modelAfter ν c bs step l).part ν bs[l]! (bs.drop (l + 1)).prod (ν m) () := by
  induction bs with
  | nil => simp [Triple.Kept]
  | cons b bs ih =>
    intro c step
    rw [Triple.Kept, ih, List.length_cons, Nat.forall_lt_succ_left]
    simp only [model_cons, List.getElem!_cons_succ, List.getElem!_cons_zero, List.drop_succ_cons, List.drop_zero, univ_unique, sum_singleton]
    rfl

/-- Two claims have the same first N entries. -/
def Alike (N : ℕ) (c c' : Triple Unit R) : Prop := (∀ k < N, c.X () k = c'.X () k) ∧ (∀ k < N, c.Y () k = c'.Y () k) ∧ c.Z () = c'.Z ()
theorem next_flat (p : Parts R) (b : ℕ) (apart : Bool) (kept : List R) (z : R) : let p' := p.next C b apart kept z
    p'.xs ++ p'.xw = blend (basisAt C b z) (p.near C b) p.xs ++ blend (basisAt C b z) (p.far b) p.xw ∧
    p'.ys ++ p'.yw = blend (basisAt C b z) (p.near C b) p.ys ++ blend (basisAt C b z) (p.far b) p.yw := by
  cases apart <;> simp [next_apart, next_joined]

theorem core (p0 : 0 < C.pack) (bs : List ℕ) : (∀ b ∈ bs, 0 < b) → ∀ (apart : ℕ → Bool) (g w : ℕ), ∃ e, ∀ (p : Parts R) step,
    p.xs.length = C.pack * g → p.ys.length = C.pack * g → p.xw.length = w → p.yw.length = w →
    (p.after C bs apart step bs.length).size C 1 ≤ 1 → Once e (C.pack * g + w) bs.prod ∧ ∀ c, Alike bs.prod c (p.placed e) →
      (∀ l < bs.length, ∀ z, let a := p.after C bs apart step l
        (a.laid C bs[l]!).part C.nodes bs[l]! (a.size C bs[l]!) z () =
          (modelAfter C.nodes c bs (byNode step) l).part C.nodes bs[l]! (bs.drop (l + 1)).prod z ()) ∧
      Alike 1 ((p.after C bs apart step bs.length).laid C 1) (modelAfter C.nodes c bs (byNode step) bs.length) := by
  induction bs with
  | nil =>
    refine fun _ apart g w => ⟨fun _ => 0, fun p step h1 h2 h3 h4 h => ?_⟩
    have e1 : p.near C 1 = C.pack * g := by rw [Parts.near, upto_one, h1, Nat.mul_div_cancel_left _ p0]
    have e2 : p.far 1 = w := by rw [Parts.far, upto_one, h3]
    have h : C.pack * g + w ≤ 1 := by simpa only [List.length_nil, Parts.after, Parts.size, e1, e2] using h
    have one : ∀ a c : List R, a.length = C.pack * g → c.length = w → lay (C.pack * g) w a c 0 = spread (fun _ => 0) (a ++ c) 0 := by
      intro a c ha hc
      rcases a with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> rcases c with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil] at ha hc <;>
        first | omega | simp [← ha, ← hc, lay, spread]
    refine ⟨⟨fun i hi j hj _ => by simp only [Set.mem_Iio] at hi hj; omega, fun _ _ => by simp⟩, fun c hc => ⟨by simp, ?_, ?_, hc.2.2.symm⟩⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [List.length_nil, modelAfter, hc.1 0 (by simp)]
      simp only [Parts.after, Parts.laid, Parts.placed, e1, e2, one _ _ h1 h3]
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [List.length_nil, modelAfter, hc.2.1 0 (by simp)]
      simp only [Parts.after, Parts.laid, Parts.placed, e1, e2, one _ _ h2 h4]
  | cons b bs ih =>
    intro hb apart g w
    have b0 := hb b (by simp)
    obtain ⟨e, he⟩ := ih (fun a m => hb a (by simp [m])) (fun i => apart (i + 1)) (if apart 0 then upto g b else 0)
      (if apart 0 then upto w b else C.pack * upto g b + upto w b)
    refine ⟨before (C.pack * g) (C.pack * upto g b) (upto w b) bs.prod e, fun p step h1 h2 h3 h4 h => ?_⟩
    have e1 : p.near C b = C.pack * upto g b := by rw [Parts.near, h1, Nat.mul_div_cancel_left _ p0]
    have e2 : p.far b = upto w b := by rw [Parts.far, h3]
    have l1 : C.pack * g ≤ b * (C.pack * upto g b) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (le_mul_upto g b0)
    have l2 := le_mul_upto w b0
    rw [List.length_cons, after_cons] at h
    obtain ⟨o, next⟩ := he _ (fun i => step (i + 1)) (by cases apart 0 <;> simp [next_apart, next_joined, e1])
      (by cases apart 0 <;> simp [next_apart, next_joined, e1]) (by cases apart 0 <;> simp [next_apart, next_joined, e1, e2])
      (by cases apart 0 <;> simp [next_apart, next_joined, e1, e2]) h
    have o : Once e (C.pack * upto g b + upto w b) bs.prod := by cases k : apart 0 <;> simpa [k] using o
    refine ⟨once_before l1 l2 o, fun c hc => ?_⟩
    have fx : ∀ z, ∀ k < bs.prod, fold C.nodes b bs.prod (c.X ()) z k =
        spread e (blend (basisAt C b z) (p.near C b) p.xs ++ blend (basisAt C b z) (p.far b) p.xw) k := fun z k hk => by
      rw [e1, e2]; exact fold_before z (h1 ▸ l1) (h3 ▸ l2) o (by rw [h1]; exact hc.1) hk
    have fy : ∀ z, ∀ k < bs.prod, fold C.nodes b bs.prod (c.Y ()) z k =
        spread e (blend (basisAt C b z) (p.near C b) p.ys ++ blend (basisAt C b z) (p.far b) p.yw) k := fun z k hk => by
      rw [e1, e2]; exact fold_before z (h2 ▸ l1) (h4 ▸ l2) o (by rw [h2]; exact hc.2.1) hk
    obtain ⟨n1, n2⟩ := next (c.next C.nodes b bs.prod () (byNode step 0).1 (byNode step 0).2)
      ⟨fun k hk => (fx _ k hk).trans (congrArg (spread e · k) (next_flat p b _ _ _).1.symm),
        fun k hk => (fy _ k hk).trans (congrArg (spread e · k) (next_flat p b _ _ _).2.symm), by
          simp only [Triple.next, hc.2.2, Parts.placed, Parts.next, Parts.laid, byNode]⟩
    refine ⟨fun l hl z => ?_, by rw [List.length_cons, after_cons, model_cons]; exact n2⟩
    cases l with
    | zero =>
      simp only [Parts.after, modelAfter, List.getElem!_cons_zero, List.drop_succ_cons, List.drop_zero, Triple.part]
      rw [← dot_blend, ← inner_spread (e := e) (N := bs.prod) (by simpa [e1, e2] using o) (by simp)]
      exact sum_congr rfl fun k hk => by rw [fx z k (mem_range.1 hk), fy z k (mem_range.1 hk)]
    | succ l =>
      rw [after_cons, model_cons, List.getElem!_cons_succ, List.drop_succ_cons]
      exact n1 l (by simpa using hl) z

theorem _root_.Refine.SeedEngine.Batch.Proof.oneLayout_holds : OneLayout := fun R _ C p0 bs hb apart g w => by
  obtain ⟨e, he⟩ := core p0 bs hb apart g w
  refine ⟨e, fun p step h1 h2 h3 h4 h => ?_⟩
  obtain ⟨o, all⟩ := he p step h1 h2 h3 h4 h
  obtain ⟨a1, a2⟩ := all (p.placed e) ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  have len : (p.xs ++ p.xw).length = C.pack * g + w := by simp [h1, h3]
  refine ⟨len ▸ o, ?_, a1, ?_, model_levels .., ?_⟩
  · rw [error_eq p ⟨g, h1⟩, ← dot_append (h1.trans h2.symm), ← inner_spread (len ▸ o) (by simp [h1, h2, h3, h4])]
    simp [Triple.error, Parts.placed]
  · rw [kept_iff]
    refine forall₂_congr fun l hl => ⟨fun k m hm => ?_, fun k m hm => ?_⟩
    · have := k (m + 1) (mem_Ico.2 (by omega))
      rw [← a1 l hl] at this
      rw [Parts.values, List.range'_eq_map_range, List.map_map, getD_range_map, if_pos hm, Function.comp, Nat.add_comm 1 m, ← this]
      rfl
    · obtain ⟨m1, m2⟩ := mem_Ico.1 hm
      have := k (m - 1) (by omega)
      rw [Parts.values, List.range'_eq_map_range, List.map_map, getD_range_map, if_pos (by omega), Function.comp,
        show 1 + (m - 1) = m by omega, a1 l hl] at this
      exact this
  · rw [model_levels] at a2
    exact ⟨a2.1 0 (by simp), a2.2.1 0 (by simp), a2.2.2⟩

variable {P : Plan} {f : Folds}
theorem claimIn_still {x : Mem} {w : List R} {s : ℕ} {now now' : ℕ → Vec} (h : ∀ a, Factor P f a → now a = now' a) :
    claimIn C P f x w s now = claimIn C P f x w s now' := by
  have k : ∀ l ∈ (smalls C P f w).filter (inSlot s), lefts C now l = lefts C now' l ∧ rights C now l = rights C now' l := fun l hl => by
    obtain ⟨k, hk, e⟩ := mem_smalls (List.mem_filter.1 hl).1
    have m : (order f)[k]! ∈ nats f.small.val := by rw [order_small hk]; exact List.mem_map_of_mem (List.getElem_mem hk)
    constructor <;> refine List.flatMap_congr fun p hp => ?_
    · rw [h _ ⟨_, m, p, e ▸ hp, .inl rfl⟩]
    · rw [h _ ⟨_, m, p, e ▸ hp, .inr rfl⟩]
  simp only [claimIn, List.flatMap_congr fun l hl => (k l hl).1, List.flatMap_congr fun l hl => (k l hl).2]
theorem mirrors_in (p0 : 0 < C.pack) (ne : C.small ≠ C.whole) (pl : PlainRing C.small ∧ PlainRing C.whole) (hf : FoldsOk C P f) (h1 : P.parties.folds = true → P.terms.slots.val = 1) :
    MirrorsIn C P f := fun h0 => by
  have len := nats_length f.blocks.val
  obtain ⟨e, he⟩ := oneLayout_holds R C p0 (nats f.blocks.val) (fun b hb => by have := ((blocks_facts hf.counts h0).2.1 b hb).1; omega)
    (fun l => f.split && l == 0) (groups C P f) (singles C P f + 1)
  refine ⟨e, fun x t i j σ e0 steps => ?_⟩
  intro Still still p apart step n
  have s0 := first_shape hf ne (plain_grouped pl) (h1 (folds_of hf h0)) h0 (small_starless pl hf) e0 (x 0).points
  have ends := ends_of p0 ne (plain_grouped pl) hf h1 h0 x t i j σ (small_starless pl hf) e0 steps
  obtain ⟨⟨w, j'⟩, -, e0⟩ := Option.map_eq_some_iff.1 e0
  have m0 : ∀ now, (σ 0).main now = claimIn C P f (x 0) w 0 now := fun now => by rw [← (Prod.mk.inj e0).1]; simp [h0]
  have run : ∀ l ≤ f.blocks.val.length, ∀ now, Still l now → (σ l).main now = p.after C (nats f.blocks.val) apart step l := fun l => by
    induction l with
    | zero => exact fun _ now h => by rw [Parts.after, m0]; exact (claimIn_still (h ⟨h0, .inl rfl⟩)).trans (m0 _).symm
    | succ l ih =>
      intro hl now h
      obtain ⟨a, d, e⟩ := Option.map_eq_some_iff.1 (steps l hl)
      have e := (Prod.mk.inj e).1
      split at e
      · cases e
      rw [← Option.some.inj e, Parts.after, ← ih (by omega) (if (f.split && l == 0) = true then now else (x (l + 1)).points)]
      · simp only [step, d, Option.elim]; rfl
      · split
        · next k =>
          simp only [Bool.and_eq_true, beq_iff_eq] at k
          obtain ⟨k, rfl⟩ := k
          exact fun _ => h ⟨h0, .inr ⟨rfl, k⟩⟩
        · exact still l
  have y : p.ys.length = p.xs.length ∧ p.yw.length = p.xw.length := by
    simp only [p, m0, claimIn, List.length_append, List.length_map, List.length_flatMap, lefts_length, rights_length, stars_length, dot_lengths, and_self]
  have mir : Mirrors C p (nats f.blocks.val) apart step e := he p step s0.1 (y.1.trans s0.1) s0.2 (y.2.trans s0.2) (by
    rw [len, ← run _ le_rfl (x 0).points fun _ _ _ => rfl, ends])
  have l : (p.xs ++ p.xw).length = n + 1 := by rw [List.length_append, s0.1, s0.2]; rfl
  have l' : (p.ys ++ p.yw).length = n + 1 := by rw [List.length_append, y.1, y.2, ← List.length_append, l]
  refine ⟨mir, run, l, fun a ha => ?_⟩
  have last : ∀ (u : List R) (b : R), (u ++ [b]).length = n + 1 → (u ++ [b]).getD n 0 = b := fun u b h => by
    rw [List.getD_append_right _ _ _ _ (by simp at h; omega), show n - u.length = 0 by simp at h; omega]; rfl
  have ha : f.last = some a := ha
  simp only [Parts.placed]
  rw [spread_at mir.once.1 (by omega), spread_at (l' ▸ l ▸ mir.once.1) (by omega)]
  simp only [p, m0, claimIn, ha, Option.toList_some, List.map_cons, List.map_nil, ← List.append_assoc] at l l' ⊢
  exact ⟨last _ _ l, last _ _ l'⟩
theorem _root_.Refine.SeedEngine.Batch.Proof.levelsModel_holds : LevelsModel := fun P hP h f hf => by
  split
  · next r => exact mirrors_in (by decide) (by simp [checkK]) ⟨.inl rfl, .inr (.inr (.inl rfl))⟩ (foldsK h hf r) h.1
  · next r =>
    exact mirrors_in (by decide) (by simp [checkF]) ⟨.inr (.inl rfl), .inr (.inr (.inr rfl))⟩
      (foldsF h hf ((hP.rings_whole (List.mem_map_of_mem hf)).resolve_left r)) h.1

end Refine.SeedEngine.Batch.Check.Proof
