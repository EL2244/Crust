import GyreHelped.Engine.Proof.Carry.Key.Build
import GyreHelped.Engine.Proof.Carry.Key.Cell
/-! # The cell's plan, phase by phase

What the cell's plan sends inside batch 1 and batch 2 is what the batch sends, with the covers of its own takes
(`sends_prefix`). After batch 1 the plan runs the rest of key generation on batch 1's result along the common view
(`cellPlan_rest`); after both sealed lists it runs batch 2 and the last echo, unless a test on the view alone has stopped it
(`rest_two`). What a helper keeps at its last echo is then read from the cell (`Kept`, `last_form`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {α β : Type}

theorem coversUsed_append (P U : List (Input κ)) (h : 1 ≤ takesIn U) : coversUsed (P ++ U) = coversUsed U := by
  induction U using List.reverseRecOn with
  | nil => simp [takesIn] at h
  | append_singleton U i ih =>
    rw [takesIn_snoc] at h
    unfold coversUsed at ih ⊢
    rw [← List.append_assoc, List.reverse_append, List.reverse_append (as := U), List.reverse_singleton, List.singleton_append,
      List.singleton_append, List.takeWhile_cons, List.takeWhile_cons]
    cases i <;> simp at h ih ⊢ <;> exact ih h

/-- A plan that stands after `P ++ U` where `c` stands after `U` sends what `c` sends, with the covers of the takes after `P`. -/
theorem sends_prefix {d : Plan κ Fq β} {c : Plan κ Fq β} {P U : List (Input κ)} (h : d.run (P ++ U) = c.run U)
    (hs : ∀ v k, c.run U = .show v k → 1 ≤ takesIn U) (cv : ℕ → ℕ → Fq) :
    Hide.sends d cv (P ++ U) = Hide.sends c (fun i => cv (takesIn P + i)) U := by
  unfold Hide.sends
  rw [h]
  split
  · rename_i v k e
    have := hs v k e
    rw [coversUsed_append P U this, takesIn_append, show takesIn P + takesIn U - 1 = takesIn P + (takesIn U - 1) by omega]
  all_goals rfl
theorem sends_bind {c : Plan κ Fq α} {k : α → Plan κ Fq β} {U : List (Input κ)} (h : (c.bind k).run U = (c.run U).bind k)
    (hp : ∀ a, c.run U ≠ .pass a) (cv : ℕ → ℕ → Fq) : Hide.sends (c.bind k) cv U = Hide.sends c cv U := by
  unfold Hide.sends
  rw [h]
  cases e : c.run U <;> first | rfl | exact absurd e (hp _)
theorem run_pass_cases {S : Type} (a : α) (U : List (Input κ)) :
    (Plan.pass a : Plan κ S α).run U = .pass a ∨ (Plan.pass a : Plan κ S α).run U = .stop := by
  rcases U with _ | ⟨i, U⟩
  · exact .inl rfl
  · exact .inr (by cases i <;> exact Shape.run_stop U)
/-- A plan followed by a last echo and its end sends what the plan sends. -/
theorem sends_bind_last (c : Plan κ Fq α) (f : α → β) (U : List (Input κ)) (cv : ℕ → ℕ → Fq) :
    Hide.sends (c.bind fun x => .echo (.pass (f x))) cv U = Hide.sends c cv U := by
  rcases bind_run_cases c (fun x => Plan.echo (.pass (f x))) U with ⟨U₁, U₂, a, rfl, ha, e⟩ | ⟨e, hp⟩
  · unfold Hide.sends
    rw [e, Shape.run_append, ha]
    rcases U₂ with _ | ⟨i, U₂⟩
    · rfl
    · rw [show (Plan.pass a : Plan κ Fq α).run (i :: U₂) = .stop by cases i <;> exact Shape.run_stop U₂]
      cases i with
      | echoed => rcases run_pass_cases (S := Fq) (f a) U₂ with e | e <;> simp only [Shape.run_cons, Plan.after, e]
      | _ => simp only [Shape.run_cons, Plan.after, Shape.run_stop]
  · exact sends_bind e hp cv
theorem batch_show_take {S : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ}
    {τ τ' : ℕ → S} {c : Circ g.κ S α} {k : α → Plan g.κ S β} {U : List (Input g.κ)} {v k'}
    (h : ((batch g pub n nC τ τ' c).bind k).run U = .show v k') : 1 ≤ takesIn U := by
  unfold batch at h
  split_ifs at h
  · rw [show (Plan.stop : Plan g.κ S α).bind k = .stop from rfl, Shape.run_stop] at h; cases h
  · exact show_after_take h
/-- A plan that never stands at a sealed list, and has not stopped, has read none. -/
theorem sealedIn_eq_zero {S : Type} {c : Plan κ S α} {U : List (Input κ)} (hc : ∀ W v k, c.run W ≠ .sealed v k)
    (hU : c.run U ≠ .stop) : sealedIn U = 0 := by
  induction U using List.reverseRecOn with
  | nil => rfl
  | append_singleton U i ih =>
    have e : c.run (U ++ [i]) = (c.run U).after i := by rw [Shape.run_append]; rfl
    have h0 : c.run U ≠ .stop := fun h => hU (by rw [e, h]; cases i <;> rfl)
    rw [sealedIn_snoc, ih h0]
    cases i with
    | sealed ps =>
      refine absurd ?_ hU
      rw [e]
      cases h : c.run U <;> first | rfl | exact absurd h (hc _ _ _)
    | _ => rfl
/-- A plan stands at an echo that ends it after one prefix of a view at most. -/
theorem last_unique {S : Type} {c : Plan κ S α} {W W' V : List (Input κ)} {a a' : α} (hW : W <+: V) (hW' : W' <+: V)
    (h : c.run W = .echo (.pass a)) (h' : c.run W' = .echo (.pass a')) : W = W' := by
  have key : ∀ {W W' : List (Input κ)} {a a' : α}, W <+: W' → c.run W = .echo (.pass a) → c.run W' = .echo (.pass a') → W = W' := by
    rintro W _ a a' ⟨T, rfl⟩ h h'
    rcases T with _ | ⟨i, T⟩
    · simp
    rw [Shape.run_append, h] at h'
    cases i with
    | echoed => rcases run_pass_cases (S := S) a T with e | e <;> simp [Shape.run_cons, Plan.after, e] at h'
    | _ => simp [Shape.run_cons, Plan.after, Shape.run_stop] at h'
  rcases List.prefix_or_prefix_of_prefix hW hW' with e | e
  exacts [key e h h', (key e h' h).symm]

/-! ## The rest of key generation -/

section Rest
variable (sl : Key.Slots L) (E : Rho → Mat)
/-- The tests on the view alone that let batch 2 begin. -/
def TwoBegins (p : Setup) (pc pf pr pt : List Fq[X]) : Prop :=
  pc.length = 16 ∧ pf.length = 16 + p.levels.length * 16 ∧ Key.LaneTest p.levels pf ∧ pr.length = 32 ∧
    (∀ b, (Key.atZero 32 pr b).val < 256) ∧ pt.length = 6 * 256
theorem rest_two (b : Fin p.M) (F : Key.Forms Fq p.N p.M L.ℓ sl.d) (τ τ' : ℕ → Fq) (o : Key.Out1 Fq) (pc : List Fq[X]) (δ : Ext Fq)
    (pf pr pt : List Fq[X]) (U : List (Input 1)) :
    (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run
        (.listed pc :: .coin δ :: .echoed :: .listed pf :: .sealed pr :: .sealed pt :: U) =
      if TwoBegins p pc pf pr pt then
        ((batchTwo sl b F.key (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) o.s1) τ τ').bind fun x => .echo (.pass
          (⟨o.s1, Key.sigmaOf sl p.N x, F.keyAt, Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt⟩ : KeyOut p L sl))).run U
      else .stop := by
  have hl : ((List.ofFn (F.shareComb δ)).map (·, p.h) ++ p.levels.flatMap fun l =>
      (List.ofFn (F.levelComb l δ)).map (·, l + p.h - 1)).length = 16 + p.levels.length * 16 := by
    simp only [List.length_append, List.length_map, List.length_ofFn, List.length_flatMap, List.map_const', List.sum_replicate,
      smul_eq_mul]
  simp only [Key.rest, Key.formPlan, Shape.run_cons, Plan.after, List.length_map, List.length_ofFn, TwoBegins]
  by_cases h1 : pc.length = 16
  swap
  · simp only [h1, if_false, false_and, Plan.after, Shape.run_stop]
  simp only [h1, if_true, Plan.after, hl, true_and]
  by_cases h2 : pf.length = 16 + p.levels.length * 16
  swap
  · simp only [h2, if_false, false_and, Plan.after, Shape.run_stop]
  by_cases h3 : Key.LaneTest p.levels pf
  swap
  · simp only [h2, h3, if_true, if_false, false_and, and_false, Plan.after, Shape.run_stop]
  simp only [h2, h3, if_true, Plan.after, List.length_map, List.length_ofFn, true_and]
  by_cases h4 : pr.length = 32
  swap
  · simp only [h4, if_false, false_and, Plan.after, Shape.run_stop]
  by_cases h5 : ∀ b, (Key.atZero 32 pr b).val < 256
  swap
  · simp only [h4, h5, if_true, if_false, false_and, and_false, Plan.after, Shape.run_stop]
  simp only [h4, if_pos h5, if_true, Plan.after, List.length_map, List.length_ofFn, true_and]
  by_cases h6 : pt.length = 6 * 256
  · rw [if_pos h6, if_pos ⟨h5, h6⟩]; rfl
  · rw [if_neg h6, if_neg fun h => h6 h.2, Shape.run_stop]

section Early
variable {sl E} {b : Fin p.M} {F : Key.Forms Fq p.N p.M L.ℓ sl.d} {τ τ' : ℕ → Fq} {o : Key.Out1 Fq} {pc : List Fq[X]} {δ : Ext Fq}
theorem rest_nil : ∃ k, (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run [] =
    .list ((List.ofFn o.coins).map (·, p.h)) k := ⟨_, rfl⟩
theorem rest_toss : (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run [.listed pc] = .stop ∨
    ∃ t k, (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run [.listed pc] = .coin t k := by
  simp only [Key.rest, Key.formPlan, Shape.run_cons, Plan.after]
  split_ifs
  exacts [.inr ⟨_, _, rfl⟩, .inl rfl]
theorem rest_coinEcho : (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run [.listed pc, .coin δ] = .stop ∨
    ∃ k, (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run [.listed pc, .coin δ] = .echo k := by
  simp only [Key.rest, Key.formPlan, Shape.run_cons, Plan.after]
  split_ifs
  exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem rest_form (h : (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run [.listed pc, .coin δ, .echoed] ≠ .stop) :
    ∃ k, (Key.rest sl p.N p.M p.h p.levels E (pubAt b) F τ τ' (some o)).run [.listed pc, .coin δ, .echoed] =
      .list ((List.ofFn (F.shareComb δ)).map (·, p.h) ++ p.levels.flatMap fun l =>
        (List.ofFn (F.levelComb l δ)).map (·, l + p.h - 1)) k := by
  simp only [Key.rest, Key.formPlan, Shape.run_cons, Plan.after] at h ⊢
  split_ifs at h ⊢
  exacts [⟨_, rfl⟩, absurd rfl h]
end Early

/-- Batch 2's result along a view: each product's mask plus the lane that opened. -/
theorem batchTwo_pass {b : Fin p.M} {K K' : Fin p.N → Fin L.ℓ → Fin sl.d → Fq} {B B' : Fin 256 → Fin sl.d → Fq}
    {τ τ' τ₁ τ₁' : ℕ → Fq} {U : List (Input 1)} {x x' : Fin p.N → Fin 256 → Fin sl.d → Fq}
    (h : (batchTwo sl b K B τ τ').run U = .pass x) (h' : (batchTwo sl b K' B' τ₁ τ₁').run U = .pass x') :
    p.N * 256 * sl.d + p.N * 256 * sl.d ≤ 2 ^ 24 ∧
      ∀ i s c, x i s c - τ (Key.prodPlace sl.d i s c) = x' i s c - τ₁ (Key.prodPlace sl.d i s c) := by
  refine ⟨(SignLift.batch_follow _ _ _ _ _ _ _ h).1, fun i s c => ?_⟩
  have e := passOut_of_pass h
  have e' := passOut_of_pass h'
  have hlt : Key.prodPlace sl.d i s c < p.N * 256 * sl.d := by
    have h1 : i.val * 256 + s.val + 1 ≤ p.N * 256 := by have := i.2; have := s.2; omega
    have := Nat.mul_le_mul_right sl.d h1
    have := c.2
    unfold Key.prodPlace; rw [Nat.succ_mul] at *; omega
  unfold passOut Key.products at e e'
  rcases hV : U.drop 2 with _ | ⟨i₀, W⟩ <;> rw [hV] at e e'
  · simp [Circ.bind, follow_ask_nil] at e
  cases i₀ <;> simp only [Circ.bind, Circ.follow, Option.map_none, reduceCtorEq] at e e'
  rename_i o
  split_ifs at e e' with h1 h2
  · simp only [Option.map_some, Option.some.injEq] at e e'
    rw [List.length_mapIdx, KeyProd.length_prodShows] at h1
    rw [← e, ← e']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem (h1 ▸ hlt), Option.map_some,
      Option.getD_some, kept]
    ring
  · simp at e'
  · simp at e
  · simp at e
end Rest

/-! ## The cell's plan after batch 1 -/

section Cell
variable {sl : Key.Slots L} {E : Rho → Mat} {π : State p L} {r : Run p} {U₁ : List (Input 1)} {pc pf pr pt : List Fq[X]} {δ : Ext Fq}
theorem cellBatch1_run (hc : CellShape π r U₁ pc δ pf pr pt) (ω : Table p L) (b : Fin p.M) :
    (cellBatch1 sl ω π r b).run (U₁ ++ [.echoed]) = .pass (some (cellOne sl π r (U₁ ++ [.echoed]) ω b)) := by
  obtain ⟨o, ho⟩ := hc.pass
  rw [cellBatch1, batch1_pass ho, pubAt_one]; rfl
theorem cellPlan_rest (hc : CellShape π r U₁ pc δ pf pr pt) (ω : Table p L) (b : Fin p.M) (R : List (Input 1)) :
    (cellPlan E sl ω π r b).run (.dealt :: .taken :: (U₁ ++ .echoed :: R)) =
      (Key.rest sl p.N p.M p.h p.levels E (pubAt b) (cellForms sl ω π r b) (cellTape sl ω π r b 3) (cellTape sl ω π r b 4)
        (some (cellOne sl π r (U₁ ++ [.echoed]) ω b))).run R := by
  rw [cellPlan_run_head, show U₁ ++ .echoed :: R = (U₁ ++ [.echoed]) ++ R by simp,
    Plan.run_bind_pass _ _ _ _ _ (cellBatch1_run hc ω b)]
theorem sealedIn_one (hc : CellShape π r U₁ pc δ pf pr pt) : sealedIn U₁ = 0 := by
  obtain ⟨o, ho⟩ := hc.pass
  exact sealedIn_eq_zero (fun W v k => Shape.batch_not_sealed _ _ _ _ _ _ _) (not_last_before ho List.prefix_rfl).2.1

variable (E sl π r) in
/-- Helper `b` keeps `o` at its last echo on the table `ω`, at a prefix of its view in the cell. -/
def Kept (ω : Table p L) (b : Fin p.M) (o : KeyOut p L sl) : Prop :=
  ∃ y W, π.keyProc (.inl b) r = some y ∧ W <+: y.view ∧ (cellPlan E sl ω π r b).run W = .echo (.pass o)
/-- At its last echo a helper has passed batch 2 on its view, after both sealed lists, and keeps these values. -/
theorem last_form (hc : CellShape π r U₁ pc δ pf pr pt) {ω : Table p L} {b : Fin p.M} (hb : b ∉ p.Ch) {y : Proc p 1}
    (hy : π.keyProc (.inl b) r = some y) {W : List (Input 1)} (hW : W <+: y.view) {o : KeyOut p L sl}
    (h : (cellPlan E sl ω π r b).run W = .echo (.pass o)) :
    ∃ U x, W = twoPre U₁ pc δ pf pr pt ++ U ∧
      (batchTwo sl b (cellForms sl ω π r b).key (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr)))
        (cellOne sl π r (U₁ ++ [.echoed]) ω b).s1) (cellTape sl ω π r b 3) (cellTape sl ω π r b 4)).run U = .pass x ∧
      o = ⟨(cellOne sl π r (U₁ ++ [.echoed]) ω b).s1, Key.sigmaOf sl p.N x, (cellForms sl ω π r b).keyAt,
        Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt⟩ := by
  have hk := cellPlan_run_skel E sl ω π r b W
  rw [h] at hk
  have h5 := five_takes_of_last hk.symm
  have h2 := hc.takesIn_twoPre
  have t0 : takesIn (twoPre U₁ pc δ pf pr pt) = takesIn U₁ + 1 := by simp [twoPre, takesIn]
  rcases hc.phase E sl hb hy hW with hp | hs
  swap
  · rw [hs] at hk; cases hk
  cases hp with
  | two U hU =>
    have e : twoPre U₁ pc δ pf pr pt ++ U = .dealt :: .taken :: (U₁ ++ .echoed :: .listed pc :: .coin δ :: .echoed :: .listed pf ::
        .sealed pr :: .sealed pt :: U) := by simp [twoPre]
    rw [e, cellPlan_rest hc, rest_two] at h
    split_ifs at h
    rcases bind_run_cases _ _ U with ⟨W₁, W₂, x, rfl, hx, e'⟩ | ⟨e', hp⟩ <;> rw [e'] at h
    · rcases W₂ with _ | ⟨i, W₂⟩
      · rw [List.append_nil]
        exact ⟨W₁, x, rfl, hx, by cases h; rfl⟩
      · cases i with
        | echoed => rw [Shape.run_cons, Plan.after] at h; rcases run_pass_cases (S := Fq) _ W₂ with e | e <;> rw [e] at h <;> cases h
        | _ => simp [Shape.run_cons, Plan.after, Shape.run_stop] at h
    · exfalso
      revert h hp
      generalize Plan.run _ U = c
      intro h hp
      cases c with
      | echo k => cases k <;> simp [Plan.bind] at h
      | pass a => exact hp a rfl
      | _ => simp [Plan.bind] at h
  | one U hU => have := takesIn_mono hU; rw [takesIn_head] at h5; omega
  | _ => simp [takesIn] at h5 h2 t0 <;> omega
end Cell
end GyreHelped.Engine.KeyLink
