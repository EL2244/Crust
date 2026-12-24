import Aggregate.Outer.Statement.FirstMessage
import Aggregate.Outer.Statement.Queries

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace Local
variable {Row S T : Type}

theorem tree_after (q : T → Iop Row S) (ws : ℕ → ℕ → Row) :
    ∀ p : Prot T, (Iop.after p q).tree ws = p.bind fun s => (q s).tree ws
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (Prot.send M) (funext fun m => tree_after q ws (k m))
  | .chal C μ k => congrArg (Prot.chal C μ) (funext fun c => tree_after q ws (k c))

theorem ordered_after {q : T → Iop Row S} {n : ℕ} (h : ∀ s, (q s).Ordered n) :
    ∀ p : Prot T, (Iop.after p q).Ordered n
  | .done none => trivial
  | .done (some s) => h s
  | .send _ k => fun m => ordered_after h (k m)
  | .chal _ _ k => fun c => ordered_after h (k c)

theorem bind_done : ∀ p : Prot S, (p.bind fun u => Prot.done (some u)) = p
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (Prot.send M) (funext fun m => bind_done (k m))
  | .chal C μ k => congrArg (Prot.chal C μ) (funext fun c => bind_done (k c))

theorem check_bind (b : Prop) [Decidable b] (p : Prot T) (q : T → Prot S) :
    (check b p).bind q = check b (p.bind q) := by
  unfold check
  split <;> rfl

theorem ground_bind (gv : ℕ) (C : Type) [Fintype C] [Nonempty C] (q : C → Prot S) :
    (ground gv C ret).bind q = ground gv C q :=
  congrArg (Prot.chal _ _) (funext fun c => check_bind _ (ret c.2) q)

theorem points_bind {C : Type} [Fintype C] [Nonempty C] (b : C → Prop) (q : C → Prot S) :
    (draw C fun c => check (b c) (ret c)).bind q = draw C fun c => check (b c) (q c) :=
  congrArg (Prot.chal _ _) (funext fun c => check_bind _ (ret c) q)

theorem tree_congr (q : Iop Row S) : ∀ n ws ws', q.Ordered n → (∀ i < n, ws' i = ws i) →
    q.tree ws' = q.tree ws := by
  induction q with
  | done o => exact fun _ _ _ _ _ => rfl
  | send M k ih => exact fun n ws ws' ho h => congrArg (Prot.send M) (funext fun m => ih m n _ _ (ho m) h)
  | commit i M k ih =>
      rintro n ws ws' ⟨rfl, ho⟩ h
      refine congrArg (Prot.send _) (funext fun m => ih m.2 (i + 1) _ _ (ho _) fun j hj => ?_)
      by_cases e : j = i
      · rw [e, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne e, Function.update_of_ne e, h j (by omega)]
  | chal C μ k ih =>
      exact fun n ws ws' ho h => congrArg (Prot.chal C μ) (funext fun c => ih c n _ _ (ho c) h)
  | read i t xs k ih =>
      intro n ws ws' ho h
      rw [Iop.tree, Iop.tree, h i ho.1]
      exact ih _ n _ _ (ho.2 _) h

section Flat
variable {U Y : Type}

theorem message_local {ws ws' : ℕ → ℕ → Row} (q : FlatQ U Y Row S) : ∀ m,
    (∀ a ∈ q.reads ws m, ws' a.1 a.2 = ws a.1 a.2) →
      q.reads ws' m = q.reads ws m ∧ (∀ y, q.step ws' y m = q.step ws y m) ∧
        q.ends ws' m = q.ends ws m := by
  induction q with
  | done o => exact fun _ _ => ⟨rfl, fun _ => rfl, rfl⟩
  | send M parse k ih => exact fun m h => ih _ _ h
  | commit i M parse k ih => exact fun m h => ih _ _ h
  | chal C μ take k ih => exact fun _ _ => ⟨rfl, fun _ => rfl, rfl⟩
  | read i t xs k ih =>
      intro m h
      have e : (fun h => ws' i (xs h)) = fun h => ws i (xs h) :=
        funext fun x => h (i, xs x) (Or.inl ⟨x, rfl⟩)
      obtain ⟨h1, h2, h3⟩ := ih _ m fun a ha => h a (Or.inr ha)
      simp only [FlatQ.reads, FlatQ.step, FlatQ.ends, e, h1, h2, h3, implies_true, and_self]

theorem walk_local {ws ws' : ℕ → ℕ → Row} (m : ℕ → U) :
    ∀ (tr : List ((ℕ → U) × Y)) (q : FlatQ U Y Row S),
      (∀ a ∈ q.places ws tr m, ws' a.1 a.2 = ws a.1 a.2) →
      q.places ws' tr m = q.places ws tr m ∧ q.walk ws' tr = q.walk ws tr ∧
        (q.walk ws' tr).ends ws' m = (q.walk ws tr).ends ws m
  | [], q, h => ⟨(message_local q m h).1, rfl, (message_local q m h).2.2⟩
  | a :: tr, q, h => by
      obtain ⟨h1, h2, -⟩ := message_local (ws' := ws') q a.1 fun b hb => h b (Or.inl hb)
      obtain ⟨h3, h4, h5⟩ := walk_local m tr (q.step ws a.2 a.1) fun b hb => h b (Or.inr hb)
      simp only [FlatQ.places, FlatQ.walk, h1, h2, h3]
      exact ⟨trivial, h4, h5⟩

variable [Fintype Y] [Nonempty Y]

theorem walk_sends (ws : ℕ → ℕ → Row) (q : FlatQ U Y Row S) : ∀ m, q.Fair →
    ((Sends (q.iop.tree ws) (.done (q.ends ws m)) ∧ ∀ y, q.step ws y m = .done none) ∨
      ∃ (C : Type) (μ : PMF C) (k : C → Prot S) (take : Y → C),
        Sends (q.iop.tree ws) (.chal C μ k) ∧ (PMF.uniformOfFintype Y).map take = μ ∧
        q.ends ws m = none ∧ ∀ y, (q.step ws y m).iop.tree ws = k (take y)) ∧
    ∀ y, (q.step ws y m).Fair := by
  induction q with
  | done o => exact fun _ _ => ⟨Or.inl ⟨Sends.refl _, fun _ => rfl⟩, fun _ => trivial⟩
  | send M parse k ih =>
      intro m hq
      obtain ⟨h1, h2⟩ := ih (parse (m 0)) (fun i => m (i + 1)) (hq _)
      exact ⟨h1.imp (fun h => ⟨Sends.step (parse (m 0)) h.1, h.2⟩)
        fun ⟨C, μ, k', take, h3, h4⟩ => ⟨C, μ, k', take, Sends.step (parse (m 0)) h3, h4⟩, h2⟩
  | commit i M parse k ih =>
      intro m hq
      obtain ⟨h1, h2⟩ := ih (parse (m 0)) (fun i => m (i + 1)) (hq _)
      have hs : ∀ p, Sends ((k (parse (m 0))).iop.tree ws) p →
          Sends ((FlatQ.commit i M parse k).iop.tree ws) p := fun p hp =>
        Sends.step (k := fun x : (ℕ → Row) × M => (k x.2).iop.tree (Function.update ws i x.1))
          (ws i, parse (m 0)) (by simpa only [Function.update_eq_self] using hp)
      exact ⟨h1.imp (fun h => ⟨hs _ h.1, h.2⟩)
        fun ⟨C, μ, k', take, h3, h4⟩ => ⟨C, μ, k', take, hs _ h3, h4⟩, h2⟩
  | chal C μ take k ih =>
      exact fun m hq => ⟨Or.inr ⟨C, μ, fun c => (k c).iop.tree ws, take, Sends.refl _, hq.1, rfl,
        fun _ => rfl⟩, fun y => hq.2 _⟩
  | read i t xs k ih => exact fun m hq => ih _ m (hq _)

omit [Fintype Y] [Nonempty Y] in
theorem accepts_cons {ws : ℕ → ℕ → Row} {q q' : FlatQ U Y Row S} (u : U)
    (hs : ∀ y m, q.step ws y (fun i => Nat.casesOn i u m) = q'.step ws y m)
    (he : ∀ m, q.ends ws (fun i => Nat.casesOn i u m) = q'.ends ws m)
    {tr : List ((ℕ → U) × Y)} {m : ℕ → U} (h : q'.Accepts ws tr m) :
    ∃ tr' m', q.Accepts ws tr' m' := by
  cases tr with
  | nil => exact ⟨[], fun i => Nat.casesOn i u m, by
      show (q.ends ws _).isSome
      rw [he]
      exact h⟩
  | cons a tr => exact ⟨(fun i => Nat.casesOn i u a.1, a.2) :: tr, m, by
      show ((FlatQ.walk ws tr (q.step ws a.2 _)).ends ws m).isSome
      rw [hs]
      exact h⟩

theorem accepts_of_not_doomed [Nonempty U] {δ : ENNReal} (q : FlatQ U Y Row Unit) :
    ∀ n ws, q.Fair → q.Covers → q.iop.Ordered n → ¬ Doomed δ (fun _ => True) (q.iop.tree ws) →
      ∃ ws' tr m, (∀ i < n, ws' i = ws i) ∧ q.Accepts ws' tr m := by
  induction q with
  | done o =>
      intro n ws _ _ _ h
      cases o with
      | none => exact absurd trivial h
      | some s => exact ⟨ws, [], Classical.arbitrary _, fun _ _ => rfl, rfl⟩
  | send M parse k ih =>
      intro n ws hf hc ho h
      obtain ⟨m, hm⟩ := not_forall.1 h
      obtain ⟨u, hu⟩ := hc.1 m
      obtain ⟨ws', tr, m', h1, h2⟩ := ih (parse u) n ws (hf _) (hc.2 _) (ho _) (by rw [hu]; exact hm)
      obtain ⟨tr', m'', h3⟩ := accepts_cons (q := .send M parse k) u (fun _ _ => rfl) (fun _ => rfl) h2
      exact ⟨ws', tr', m'', h1, h3⟩
  | commit i M parse k ih =>
      rintro n ws hf hc ⟨rfl, ho⟩ h
      obtain ⟨⟨w, m⟩, hm⟩ := not_forall.1 h
      obtain ⟨u, hu⟩ := hc.1 m
      obtain ⟨ws', tr, m', h1, h2⟩ := ih (parse u) (i + 1) (Function.update ws i w) (hf _) (hc.2 _)
        (ho _) (by rw [hu]; exact hm)
      obtain ⟨tr', m'', h3⟩ :=
        accepts_cons (q := .commit i M parse k) u (fun _ _ => rfl) (fun _ => rfl) h2
      refine ⟨ws', tr', m'', fun j hj => ?_, h3⟩
      rw [h1 j (by omega), Function.update_of_ne (Nat.ne_of_lt hj)]
  | chal C μ take k ih =>
      intro n ws hf hc ho h
      have hy : ∃ y, ¬ Doomed δ (fun _ => True) ((k (take y)).iop.tree ws) := by
        by_contra hn
        apply h
        show Pr μ _ ≤ δ
        rw [← hf.1, Pr_map]
        have he : take ⁻¹' {c | ¬ Doomed δ (fun _ => True) ((k c).iop.tree ws)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy => hn ⟨y, hy⟩
        rw [he]
        simp [Pr]
      obtain ⟨y, hy⟩ := hy
      obtain ⟨ws', tr, m, h1, h2⟩ := ih (take y) n ws (hf.2 _) (hc _) (ho _) hy
      exact ⟨ws', (Classical.arbitrary _, y) :: tr, m, h1, h2⟩
  | read i t xs k ih =>
      intro n ws hf hc ho h
      obtain ⟨ws', tr, m, h1, h2⟩ := ih (fun h => ws i (xs h)) n ws (hf _) (hc _) (ho.2 _) h
      refine ⟨ws', tr, m, h1, ?_⟩
      rw [← h1 i ho.1] at h2
      cases tr <;> exact h2

end Flat

variable {E : Type} [Field E] [Fintype E] {nz : ℕ}

theorem tree_levelsQ (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ∀ (ls : List Lv) (i before : ℕ) (st : St E nz) (ws : ℕ → ℕ → ℕ → E),
      (levelsQ cm om0 i before ls st).tree ws = levels cm om0 before ls (ws i) st
  | [], _, _, _, _ => rfl
  | [lv], i, before, st, ws => by
      rw [levelsQ, levels, tree_after]
      refine congrArg _ (funext fun s => congrArg (Prot.send _) (funext fun Go => ?_))
      rw [tree_after, ground_bind]
      refine congrArg _ (funext fun d => ?_)
      rw [Iop.tree, tree_after]
      exact bind_done _
  | lv :: lv' :: rest, i, before, st, ws => by
      rw [levelsQ, levels, tree_after]
      refine congrArg _ (funext fun s => congrArg (Prot.send _) (funext fun go => ?_))
      rw [tree_after, points_bind]
      refine congrArg _ (funext fun pt => congrArg _ (congrArg (Prot.send _) (funext fun hv => ?_)))
      rw [tree_after, ground_bind]
      refine congrArg _ (funext fun d => ?_)
      rw [Iop.tree, tree_levelsQ cm om0 (lv' :: rest), Function.update_self,
        Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i))]

theorem ordered_levelsQ (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ∀ (ls : List Lv) (i before : ℕ) (st : St E nz),
      (levelsQ cm om0 i before ls st).Ordered (i + 1)
  | [], _, _, _ => trivial
  | [lv], i, before, st => by
      rw [levelsQ]
      refine ordered_after (fun s Go => ?_) _
      refine ordered_after (fun d => ?_) _
      refine ⟨Nat.lt_succ_self i, fun rows => ?_⟩
      refine ordered_after (fun u => ?_) _
      trivial
  | lv :: lv' :: rest, i, before, st => by
      rw [levelsQ]
      refine ordered_after (fun s => ?_) _
      refine ⟨rfl, fun o => ordered_after (fun pt hv => ?_) _⟩
      refine ordered_after (fun d => ?_) _
      exact ⟨by omega, fun _ => ordered_levelsQ cm om0 (lv' :: rest) _ _ _⟩

omit [Fintype E] in
theorem enc_congr {n : ℕ} {G G' : ℕ → E} (h : ∀ j < 2 ^ n, G' j = G j) : enc n G' = enc n G :=
  funext fun _ => sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]

omit [Fintype E] in
theorem above_congr {n k : ℕ} {o o' : ℕ → E} (h : ∀ j < k, o' j = o j) :
    above n k o' = above n k o :=
  funext fun _ => congrArg _ (sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)])

theorem final_congr (om0 : (ℕ → E) → E) {n : ℕ} {G G' : ℕ → E} (h : ∀ j < 2 ^ n, G' j = G j) :
    ∀ (i : ℕ) (st : St E nz), final om0 n G' i st = final om0 n G i st
  | 0, st => by
      have e : ∀ p : ℕ → E, ∑ j ∈ range (2 ^ n), eqv n p j * G' j =
          ∑ j ∈ range (2 ^ n), eqv n p j * G j :=
        fun p => sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]
      simp only [final, e]
  | i + 1, st => by simp only [final, final_congr om0 h i]

end Local

theorem open_tree : OpenTreeStmt := by
  intro E _ _ nz cm kd front
  refine ⟨fun ws => ?_, ?_⟩
  · rw [outerCheckQ, outerCheck, Local.tree_after, Local.points_bind]
    refine congrArg _ (funext fun pt => congrArg _ (congrArg (Prot.send _) (funext fun hv => ?_)))
    rw [Local.tree_after]
    exact congrArg _ (funext fun o => Local.tree_levelsQ _ _ _ _ _ _ _)
  · rw [outerCheckQ]
    refine Local.ordered_after (fun pt hv => ?_) _
    exact Local.ordered_after (fun o => Local.ordered_levelsQ _ _ _ 0 _ _) _

theorem open_walk : WalkStmt := by
  intro U Y Row S _ _ q ws m hq
  obtain ⟨h1, h2⟩ := Local.walk_sends ws q m hq
  refine ⟨h1, h2, fun κ R hd => ?_⟩
  rcases h1 with ⟨hs, hn⟩ | ⟨C, μ, k, take, hs, hμ, he, hk⟩
  · refine ⟨?_, fun s h => ?_⟩
    · have h0 : {y | ¬ Doomed κ R ((q.step ws y m).iop.tree ws)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hy (by rw [hn y]; trivial)
      rw [h0]
      simp [Pr]
    · have h3 := hd.sends hs
      rw [h] at h3
      exact h3
  · refine ⟨?_, fun s h => by rw [he] at h; cases h⟩
    have h3 := doomed_chal.1 (hd.sends hs)
    rw [← hμ, Pr_map] at h3
    simp only [hk]
    exact h3

theorem flatQ_accepts : FlatQAcceptsStmt := fun _ _ _ _ _ _ q n ws _ =>
  Local.accepts_of_not_doomed q n ws

end Aggregate.Iop
