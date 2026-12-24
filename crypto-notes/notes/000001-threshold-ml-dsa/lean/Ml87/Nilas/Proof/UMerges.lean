import Ml87.Nilas.Proof.UOneGame
-- A copy of `Nilas.Proof.UMerges` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step B, second part: a run outside the group leaves its signer unused -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {u : ℕ} {g : ℕ × ℕ}
  {γ : (z : All P I) → All.Ans P I z} {α β : Type}

/-! ## Code that never names signer `u` -/
def names (u : ℕ) : Many.Move (Pad P.b) (Mat × Pad P.b) ⊕ Local P I → Bool | .inl (.signer j _) => j = u | _ => false
abbrev Avoids (u : ℕ) (p : Low P I α) : Prop := p.Calls (names u) 0
theorem avoids_bind {p : Low P I α} {f : α → Low P I β} (h : Avoids u p) (h' : ∀ a, Avoids u (f a)) : Avoids u (p >>= f) :=
  Prog.Calls.bind (a := 0) (b := 0) h h'
theorem avoids_side (z) : Avoids u (side P I z) := Prog.Calls.call (o := names u) (.inr z)
theorem avoids_many {x} (h : names (P := P) (I := I) u (.inl x) = false) : Avoids u (many P I x) :=
  (Prog.Calls.call (o := names u) (.inl x)).mono (by simp [h])
theorem avoids_serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Low P I (R x × σ)} (k : ∀ x s, Avoids u (h x s))
    (p : Prog Q R α) (s : σ) : Avoids u (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask x f ih => exact avoids_bind (k x s) fun r => ih r.1 r.2
theorem avoids_via {Q : Type} {R : Q → Type} {h : (x : Q) → Low P I (R x)} (k : ∀ x, Avoids u (h x)) (p : Prog Q R α) :
    Avoids u (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x f ih => exact avoids_bind (k x) ih
theorem avoids_boxed (J) (p : Steps.Boxed P I U α) (b) : Avoids u (boxed P I U J p b) := by
  refine avoids_serve (fun x b => ?_) p b
  rcases x with c | x
  · exact avoids_via (fun _ => avoids_side _) _
  · cases x <;> first | exact (avoids_many rfl).map | exact (avoids_side _).map
theorem avoids_plain (J) (x : Move P I) (d : Desk P I U) : Avoids u (plain P I J x d) := (avoids_boxed ..).map
theorem avoids_padOf (b : Box P U) (x d) : Avoids u (padOf P I b x d) := by
  unfold padOf; split
  · trivial
  · exact avoids_side _
theorem avoids_mapM {ι : Type} {f : ι → Low P I α} (h : ∀ x, Avoids u (f x)) (l : List ι) : Avoids u (l.mapM f) :=
  (calls_mapM (c := 0) fun x _ => h x).mono (by simp)
theorem avoids_map {p : Low P I α} (f : α → β) (h : Avoids u p) : Avoids u (f <$> p) := h.map
theorem avoids_others (b : Box P U) (h S ds r place) :
    Avoids u (othersShare P I b h S ds r place) ∧ Avoids u (othersNonce P I b h S ds r place) := by
  constructor
  · refine avoids_bind (avoids_mapM (fun x => ?_) _) fun _ => trivial
    split_ifs
    · trivial
    · exact avoids_map (α := Vec 8 Fq) (p := padOf P I b (.share h x.1.1) x.1.2) _ (avoids_padOf b (.share h x.1.1) x.1.2)
  · refine avoids_bind (avoids_mapM (fun x => ?_) _) fun _ => trivial
    split_ifs
    · trivial
    · exact avoids_map (α := Pad P.b) (p := padOf P I b (.nonce h x.1.1) x.1.2) _ (avoids_padOf b (.nonce h x.1.1) x.1.2)
theorem avoids_host (J pick) {start} (l : u < start) (x : Move P I) (d : Desk P I U) : Avoids u (host P I J pick start x d) := by
  have sg {ℓ} (h : start ≤ ℓ) (m) : Avoids u (many P I (.signer ℓ m)) := avoids_many (decide_eq_false (by omega))
  cases x with
  | point x => exact (avoids_boxed ..).map
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · split_ifs with c
      · refine avoids_bind (avoids_boxed ..) fun y => ?_
        split
        · exact avoids_bind (avoids_boxed ..).map fun _ => avoids_bind (avoids_others ..).1 fun _ => avoids_bind (sg c.1 _)
            fun _ => avoids_bind (fun _ => trivial) fun _ => trivial
        · trivial
      · exact avoids_plain ..
    · exact avoids_plain ..
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    · refine Prog.Calls.map ?_
      by_cases c : start ≤ ℓ ∧ d.InGroup ℓ ∧ Run.p ‹_› ∉ d.s.2.corrupt
      · rw [if_pos c]
        refine avoids_bind (avoids_boxed ..) fun y => ?_
        split
        · exact avoids_bind (avoids_boxed ..).map fun _ => avoids_bind (avoids_others ..).2 fun _ => avoids_bind (sg c.1 _)
            fun _ => avoids_bind (fun _ => trivial) fun _ => trivial
        · trivial
      · rw [if_neg c]; exact avoids_plain ..
    · exact avoids_plain ..
  | answer ℓ n ops =>
    refine avoids_bind (avoids_plain ..) fun y => ?_
    split_ifs with c
    · exact avoids_bind (sg c.1 _) fun _ => trivial
    · trivial
  | commit ℓ => exact avoids_plain ..
  | other p ctx M => exact avoids_plain ..
  | offer p L i => exact (avoids_plain ..).map
  | finish ℓ ops => exact (avoids_plain ..).map
  | corrupt p => exact (avoids_plain ..).map

/-! ## Such code runs alike whether signer `u` is real or ideal -/
/-- The signers agree but for signer `u`. -/
def Alike (u : ℕ) (t t' : Signers P) : Prop :=
  t.1 = t'.1 ∧ t.2.table = t'.2.table ∧ t.2.next = t'.2.next ∧ ∀ j ≠ u, t.2.slots j = t'.2.slots j
theorem avg_le_any {A B : Type} {p : PMF A} {q : PMF B} {F : A → ℝ≥0∞} {F' : B → ℝ≥0∞} (h : ∀ a b, F a ≤ F' b) : avg p F ≤ avg q F' :=
  (avg_le_avg fun a _ => (avg_const q (F a)).ge.trans (avg_le_avg fun b _ => h a b)).trans (avg_const ..).le
theorem alike_step (x : Many.Move (Pad P.b) (Mat × Pad P.b)) (hx : names (P := P) (I := I) u (.inl x) = false) {t t' : Signers P}
    (h : Alike u t t') (F F' : x.Reply × Signers P → ℝ≥0∞) (H : ∀ r t t', Alike u t t' → F (r, t) ≤ F' (r, t')) :
    avg (ran U W γ (u + 1) (many P I x) t) F ≤ avg (ran U W γ u (many P I x) t') F' := by
  obtain ⟨a, T, sl, sh, nx⟩ := t
  obtain ⟨a', T', sl', sh', nx'⟩ := t'
  obtain ⟨e1, e2, e3, e4⟩ := h
  dsimp only at e1 e2 e3 e4
  subst e1 e2 e3
  have up (j : ℕ) (v) : ∀ k ≠ u, update sl j v k = update sl' j v k := fun k hk => by
    by_cases c : k = j
    · rw [c, update_self, update_self]
    · rw [update_of_ne c, update_of_ne c, e4 k hk]
  rw [ran_many, ran_many]
  cases x with
  | hash y =>
    simp only [manyHost, Many.simHost, fixed_map, avg_map]
    exact avg_le_avg fun _ _ => H _ _ _ ⟨rfl, rfl, rfl, e4⟩
  | new =>
    simp only [manyHost, Many.simHost, fixed_map, avg_map]
    split_ifs with c
    · simp only [fixed_bind, avg_bind, fixed_pure, avg_pure, Function.comp_def]
      by_cases k : nx = u
      · refine avg_le_any fun m m' => H _ _ _ ⟨rfl, rfl, rfl, fun j hj => ?_⟩
        show update sl nx _ j = update sl' nx _ j
        rw [update_of_ne (k ▸ hj), update_of_ne (k ▸ hj), e4 j hj]
      · have : Many.Plan.makeAt (signer P) W (u + 1) nx = Many.Plan.makeAt (signer P) W u nx := by
          simp only [Many.Plan.makeAt, show nx < u + 1 ↔ nx < u by omega]
        rw [this]
        exact avg_le_avg fun m _ => H _ _ _ ⟨rfl, rfl, rfl, up _ _⟩
    · simp only [fixed_pure, avg_pure, Function.comp_def]
      exact H _ _ _ ⟨rfl, rfl, rfl, e4⟩
  | signer j m =>
    have ne : j ≠ u := of_decide_eq_false hx
    simp only [manyHost, Many.simHost, ← e4 j ne]
    split <;> simp only [fixed_map, avg_map]
    · exact avg_le_avg fun _ _ => H _ _ _ ⟨rfl, rfl, rfl, up _ _⟩
    · exact avg_le_avg fun _ _ => H _ _ _ ⟨rfl, rfl, rfl, up _ _⟩
    · exact avg_le_avg fun _ _ => H _ _ _ ⟨rfl, rfl, rfl, e4⟩
theorem alike_ran {p : Low P I α} (hp : Avoids u p) : ∀ {t t' : Signers P}, Alike u t t' → ∀ F F' : α × Signers P → ℝ≥0∞,
    (∀ r t t', Alike u t t' → F (r, t) ≤ F' (r, t')) → avg (ran U W γ (u + 1) p t) F ≤ avg (ran U W γ u p t') F' := by
  induction p with
  | ret a => exact fun h F F' H => (avg_pure ..).trans_le ((H _ _ _ h).trans_eq (avg_pure ..).symm)
  | draw l f ih => exact fun h F F' H => (avg_bind ..).trans_le ((avg_le_avg fun b _ => ih b (hp b) h F F' H).trans_eq (avg_bind ..).symm)
  | ask x f ih =>
    intro t t' h F F' H
    have hx : names u x = false := by have := hp.1; cases c : names u x <;> simp_all
    have next (r) : Avoids u (f r) := by have := hp.2 r; simpa using this
    rcases x with x | z
    · have e (s t) : ran U W γ s (.ask (.inl x) f) t = (ran U W γ s (many P I x) t).bind fun y => ran U W γ s (f y.1) y.2 :=
        ran_bind U W γ s (many P I x) f t
      rw [e, e, avg_bind, avg_bind]
      exact alike_step x hx h _ _ fun r t t' k => ih r (next r) k F F' H
    · have e (s t) : ran U W γ s (.ask (.inr z) f) t = ran U W γ s (f (γ (.inl z))) t :=
        (ran_bind U W γ s (side P I z) f t).trans (PMF.pure_bind ..)
      rw [e, e]; exact ih _ (next _) h F F' H

/-! ## The comparison -/
theorem host_other {d : Desk P I U} (e : d.grp = some g) (no : ¬ Owns u g d) (x : Move P I)
    (ho : ∀ p L i, x = .offer p L i → g = (p, rank L i) → d.s.2.next ≠ u) : host P I ∅ u u x d = host P I ∅ (u + 1) (u + 1) x d := by
  have k (ℓ) : (u ≤ ℓ ∧ d.InGroup ℓ) ↔ (u + 1 ≤ ℓ ∧ d.InGroup ℓ) :=
    ⟨fun c => ⟨Nat.lt_of_le_of_ne c.1 fun q => no (q ▸ (inGroup_iff e ℓ).1 c.2), c.2⟩, fun c => ⟨by omega, c.2⟩⟩
  have k' (ℓ) (q : Prop) : (u ≤ ℓ ∧ d.InGroup ℓ ∧ q) ↔ (u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ q) := by rw [← and_assoc, k, and_assoc]
  cases x with
  | offer p L i =>
    have : (u ≤ d.s.2.next ∧ g = (p, rank L i)) ↔ (u + 1 ≤ d.s.2.next ∧ g = (p, rank L i)) :=
      ⟨fun c => ⟨Nat.lt_of_le_of_ne c.1 (ho p L i rfl c.2).symm, c.2⟩, fun c => ⟨by omega, c.2⟩⟩
    simp only [host, e, reduceCtorEq, false_and, if_false, Option.some.injEq, this]
  | _ => simp only [host, k, k']
theorem rest_le (n) (𝒜 : Adversary P I) : part U W n (some g) (u + 1) (u + 1) (u + 1) (¬ Owns u g ·) 𝒜 ≤
    part U W n (some g) u u u (¬ Owns u g ·) 𝒜 := by
  refine on_le_until _ (fun e => u < e.1.s.2.next ∧ Owns u g e.1)
    (fun _ e e' => e'.1 = e.1 ∧ Alike u e.2 e'.2 ∧ e.1.grp = some g ∧ (Owns u g e.1 → u < e.1.s.2.next))
    (fun γ F F' H => ?_) (fun γ x e b y hy => ?_) (fun γ o e b => endIf_zero n o (.inr (not_not.2 b.2)))
    (fun γ x e e' F F' R nb z H => ?_) (fun γ o e e' R nb => ?_) 𝒜
  · simp only [startAt, fixed_bind, avg_bind, fixed_map, avg_map]
    refine avg_le_avg fun y _ => ?_
    have l : Leaves (fun r => r.2.grp = some g ∧ ¬ Owns u g r.2) (first P I U n (some g) y.1) :=
      leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure ⟨rfl, nofun⟩
    refine (avg_le_avg (F' := fun r => if r.1.2.grp = some g ∧ ¬ Owns u g r.1.2 then F (r.1.1, r.1.2, r.2) else 0) fun r hr =>
      (if_pos (ran_leaves l _ r hr)).ge).trans (alike_ran ?_ ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ _ _ fun r t t' k => ?_)
    · exact avoids_bind ((Prog.Calls.each fun _ => avoids_many rfl).mono (by simp)) fun _ => avoids_bind
        ((Prog.Calls.each fun _ => avoids_via (fun _ => avoids_many rfl) _).mono (by simp)) fun _ => trivial
    · dsimp only
      split_ifs with c
      · exact H _ _ _ ⟨rfl, k, c.1, fun o => (c.2 o).elim⟩
      · exact zero_le
  · obtain ⟨-, -, k⟩ := step_leaves (post_out (u := u) _ _ x e.1) y hy
    exact ⟨(k b.1).1, (k b.1).2.trans b.2⟩
  · obtain ⟨d, t⟩ := e
    obtain ⟨d', t'⟩ := e'
    dsimp only at R nb
    obtain ⟨rfl, al, e, lt⟩ := R
    have no : ¬ Owns u g d' := fun o => nb ⟨lt o, o⟩
    rw [avg_step, avg_step]
    by_cases ho : ∀ p L i, x = .offer p L i → g = (p, rank L i) → d'.s.2.next ≠ u
    · rw [host_other e no x ho]
      have l : Leaves (fun r => r.2.grp = some g ∧ (Owns u g r.2 → u < r.2.s.2.next)) (host P I ∅ (u + 1) (u + 1) x d') := by
        by_cases hx : Move.isOffer' x
        swap
        · exact (calm_host _ _ _ x hx d').mono fun y k => ⟨k.2.1.trans e, fun o => (no ((k.1.1.who u).symm.trans o)).elim⟩
        cases x with
        | offer p L i =>
          refine (made_host _ _ _ p L i d').mono fun y k => ?_
          obtain ⟨-, k⟩ := k
          by_cases c : y.1.isOk
          · rw [if_pos c] at k
            refine ⟨by rw [k.2, e, if_neg nofun], fun o => ?_⟩
            rw [Owns, k.1.who] at o
            split_ifs at o with q
            · rw [k.1.next]; omega
            · exact (no o).elim
          · rw [if_neg c] at k
            exact ⟨k.2.2.trans e, fun o => (no ((k.1.who u).symm.trans o)).elim⟩
        | _ => exact hx.elim
      refine (avg_le_avg (F' := fun r => if r.1.2.grp = some g ∧ (Owns u g r.1.2 → u < r.1.2.s.2.next) then
        F (r.1.1, r.1.2, r.2) else 0) fun r hr => (if_pos (ran_leaves l _ r hr)).ge).trans
        (alike_ran (avoids_host _ _ (Nat.lt_succ_self u) x d') al _ _ fun r t t' k => ?_)
      dsimp only
      split_ifs with c
      · exact H _ _ _ ⟨rfl, k, c⟩
      · exact zero_le
    push Not at ho
    obtain ⟨p, L, i, rfl, rfl, nx⟩ := ho
    simp only [host, e, reduceCtorEq, false_and, if_false, ran_map, avg_map, Function.comp_def]
    refine (offer_either p L i d' t _ (if u ≤ d'.s.2.next ∧ True then Set.univ else ∅)
      (fun y => if y.1.isOk then regroup (some (p, rank L i)) y.2 else y.2) (fun y => y.2) F
      (fun y => if y.2.1.grp = some (p, rank L i) ∧ ¬ Owns u (p, rank L i) y.2.1 ∧ ¬ y.1.isOk then F y else 0) (fun y hy c => ?_) fun y hy c => ?_).trans
      (alike_ran (avoids_plain ..) al _ _ fun r t t' k => ?_)
    · have k := (ran_leaves (offer_out _ p L i d') _ y hy).1
      rw [if_pos c] at k ⊢
      exact z _ _ ⟨by show u < y.1.2.s.2.next; rw [k.next]; omega, by show who y.1.2.s.2 u = _; rw [k.who, if_pos nx.symm]⟩
    · obtain ⟨k, k'⟩ := ran_leaves (offer_out _ p L i d') _ y hy
      rw [if_neg c] at k ⊢
      exact (if_pos ⟨k'.1.trans e, fun o => no ((k.1.who u).symm.trans o), c⟩).ge
    · dsimp only
      split_ifs with c c'
      · exact (c.2.2 c').elim
      · exact H _ _ _ ⟨rfl, k, c.1, fun o => (c.2.1 o).elim⟩
      · exact zero_le
      · exact zero_le
  · obtain ⟨d, t⟩ := e
    obtain ⟨d', t'⟩ := e'
    dsimp only at R
    obtain ⟨rfl, al, -⟩ := R
    rw [endIf_true, endIf_true]
    exact alike_ran (avoids_bind (avoids_side _) fun _ => avoids_bind (avoids_via (fun _ => avoids_many rfl) _)
      fun _ => by exact trivial) al _ _ fun _ _ _ _ => le_rfl

theorem merges : Merges := by
  intro P I U W n 𝒜 u _
  refine ⟨∑ g ∈ groups n, part U W n (some g) (u + 1) (u + 1) (u + 1) (¬ Owns u g ·) 𝒜,
    Finset.sum_nonneg fun _ _ => part_nonneg .., ?_, ?_⟩
  · rw [worth_groups U W n none, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => (worth_split U W n _ _ _ _ (Owns u g) 𝒜).trans_le
      (add_le_add (part_le_one_game (Nat.le_succ u) n _ 𝒜) le_rfl)
  · rw [worth_groups U W n none, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => (add_le_add (one_game_le_part le_rfl n u 𝒜) (rest_le n 𝒜)).trans
      (worth_split U W n _ _ _ _ (Owns u g) 𝒜).ge
end Nilas.U
