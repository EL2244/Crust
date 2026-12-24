import Refine.Seed.Proof.Bridge.Games

/-! # The true table of a record is well formed -/

namespace Refine.Seed.Bridge.Proof.Records
open Classical Finset
section Gen
open _root_.Seed _root_.Seed.Session
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types}

/-- At least T dealers count, and the listed files are 2f + 1 whole ones if a party is missing. -/
def Rec (s : S) (c : F → Option (Dealing (F := F) τ)) (fl : F → Option (File p τ)) : Prop :=
  p.T s ≤ #(dom (p := p) s c) ∧ #(dom (p := p) s fl) = (if p.committee s \ dom (p := p) s c = ∅ then 0 else 2 * p.f s + 1) ∧
  ∀ h y, fl h = some y → dom (p := p) s y = p.committee s \ dom (p := p) s c

/-- From the echo on a member holds such a record, and before it no file. -/
def Good (s : S) (m : Member p τ) : Prop :=
  (Rec (p := p) s m.counted m.files ∧ (m.last = some .echo ∨ m.last = some .coin ∨ m.last = some .spread ∨ m.last = some .gather ∨ m.last = some .show)) ∨
  (m.files = (fun _ => none) ∧ m.passed = false ∧
    (m.last = some .file → p.T s ≤ #(dom (p := p) s m.counted) ∧ p.committee s \ dom (p := p) s m.counted ≠ ∅) ∧
    (m.last = none ∨ m.last = some .join ∨ m.last = some .deal ∨ m.last = some .state ∨ m.last = some .answer ∨ m.last = some .file))

theorem settle_good (q : Plan p τ) (e : Env p τ) (m : Member p τ) (h1 : m.files = fun _ => none) (h2 : m.passed = false)
    {m' y} (h : settle q e m = some (m', y)) : Good e.s m' := by
  unfold settle at h
  simp only [plain] at h
  split_ifs at h with a b
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    refine .inl ⟨⟨not_lt.1 a, ?_, fun h y e => ?_⟩, .inl rfl⟩
    · have b' := b
      unfold missing dealers at b'
      rw [if_pos b']
      show #(dom (p := p) e.s m.files) = 0
      rw [h1]; simp [dom]
    · rw [show _ = m.files h from rfl, h1] at e; cases e
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨h1, h2, fun _ => ⟨not_lt.1 a, b⟩, by simp⟩

theorem round_good (q : Plan p τ) (hq : ∀ n M, n ≤ #M → q.low n M ⊆ M ∧ #(q.low n M) = n) (e : Env p τ) (m : Member p τ) (x)
    (g : Good e.s m) {m' y} (h : Session.round q e m x = some (m', y)) : Good e.s m' := by
  unfold Session.round at h
  rcases g with ⟨g, l | l | l | l | l⟩ | ⟨g1, g2, g3, l | l | l | l | l | l⟩ <;> rw [l] at h <;> dsimp only at h
  · unfold coin at h
    simp only [plain] at h
    split_ifs at h <;> (obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact .inl ⟨g, by simp⟩)
  · unfold spread at h
    obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact .inl ⟨g, by simp⟩
  · unfold Session.gather at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inl ⟨g, by simp⟩
  · unfold «show» at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inl ⟨g, by simp⟩
  · cases h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨g1, g2, by simp, by simp⟩
  · unfold deal at h
    extract_lets m2 at h
    split_ifs at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨g1, g2, by simp [m2], by simp [m2]⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨g1, g2, by simp, by simp⟩
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · refine settle_good q e _ ?_ ?_ h
      exacts [g1, g2]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inr ⟨g1, g2, by simp, by simp⟩
  · unfold file at h
    refine settle_good q e _ ?_ ?_ h
    exacts [g1, g2]
  · obtain ⟨t1, t2⟩ := g3 l
    unfold echo at h
    extract_lets whole listed m2 at h
    split_ifs at h with a
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨s1, s2⟩ := hq _ _ (not_lt.1 a)
    refine .inl ⟨⟨t1, ?_, fun h y ey => ?_⟩, .inl rfl⟩
    · rw [if_neg t2, ← s2]
      congr 1
      ext j
      simp only [dom, mem_filter, m2]
      constructor
      · rintro ⟨-, b⟩
        by_contra c
        rw [if_neg (show j ∉ listed from c)] at b; cases b
      · intro b
        have := mem_filter.1 (s1 b)
        exact ⟨this.1, by rw [if_pos (show j ∈ listed from b)]; exact this.2⟩
    · simp only [m2] at ey
      split_ifs at ey
      simp only [whole] at ey
      split at ey
      · split_ifs at ey with c
        obtain rfl := Option.some.inj ey
        exact c.2
      · cases ey
end Gen

section Game
open _root_.Seed _root_.Seed.Session _root_.Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y Dg : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr]
def Inv (σ : State w Dg) : Prop := (∀ π, Good (p := p) (τ := Real.τ w Dg) (w.attempt π) (σ.mem π)) ∧
  ∀ r D, σ.record r = some D → Rec (p := p) (τ := Real.τ w Dg) r.1 D.1 D.2
theorem inv0 : Inv ({} : State w Dg) := ⟨fun _ => .inr ⟨rfl, rfl, by simp, .inl rfl⟩, fun _ _ h => by cases h⟩
theorem inv_step (hq : ∀ n M, n ≤ #M → w.base.low n M ⊆ M ∧ #(w.base.low n M) = n) (z : Draws w Dg Y) (σ : State w Dg) rule x
    (h : Inv σ) : Inv (step z σ rule x) := by
  cases x
  case round π x =>
    simp only [step]
    split
    · rename_i m y e
      have g : Good (p := p) (τ := Real.τ w Dg) (w.attempt π) m := by
        unfold out at e
        extract_lets x' J at e
        split_ifs at e
        exact round_good (plan z) hq (env z π J) _ _ (h.1 π) e
      refine ⟨fun ρ => ?_, fun r D e => ?_⟩
      · by_cases c : ρ = π
        · subst c; simpa using g
        · simpa [Function.update_of_ne c] using h.1 ρ
      · dsimp only at e
        split_ifs at e with c
        · obtain rfl := Option.some.inj e
          obtain ⟨c1, rfl, -⟩ := c
          rcases g with g | g
          · exact g.1
          · rw [g.2.1] at c1; cases c1
        · exact h.2 r D e
    · exact h
  case fix t => simp only [step]; split_ifs <;> exact h
  case hash x => cases x <;> exact h
  all_goals exact h
end Game


section Fin
open Aeneas Aeneas.Std varve Refine.Seed Refine.Seed.Session Refine.Seed.Bridge Refine.Seed.Proof Refine.Seed.Session.Proof
open _root_.Seed.Session (Frame Kinds dom)
open _root_.Seed.Session.Real (Draws State trueTable step Call)
theorem inv_fold {st : setup.Setup} {Pr G Col : Type} [Fintype Pr] {A : Kinds} {k : ℕ} (w : Frame (model st) Pr A Key G Col k)
    (z : Draws w Dig Key) rule (hl : w.base.low = Session.low) :
    ∀ xs : List (Call w Dig), Inv (xs.foldr (fun x σ => step z σ rule x) ({} : State w Dig))
  | [] => inv0
  | x :: xs => inv_step (fun n M h => hl ▸ Params.low_spec h) z _ rule x (inv_fold w z rule hl xs)
/-- In each state that the game reaches, a record's true table is well formed, for ciphertexts of 1,568 bytes. -/
theorem formed_reached {st : setup.Setup} {Pr G Col : Type} [Fintype Pr] {A : Kinds} {k : ℕ} (w : Frame (model st) Pr A Key G Col k)
    (ct : A.Ct → List ℕ) (z : Draws w Dig Key) rule (xs : List (Call w Dig)) (hl : w.base.low = Session.low)
    r D (h : (xs.foldr (fun x σ => step z σ rule x) {}).record r = some D)
    (hc : ∀ h, ∀ y ∈ D.2 h, ∀ j, ∀ u ∈ y j, (ct u.1).length = 1568) :
    Formed (down ct (trueTable z (xs.foldr (fun x σ => step z σ rule x) {}) r D)) := by
  obtain ⟨a, b, c⟩ := (inv_fold w z rule hl xs).2 r D h
  generalize xs.foldr (fun x σ => step z σ rule x) ({} : State w Dig) = σ at *
  obtain ⟨⟨⟩, L⟩ := r
  refine ⟨dom_sub _, dom_sub _, a, ?_, fun v j hj => ?_, fun j hj h hh => ?_⟩
  · refine b.trans ?_
    have key : ∀ (P Q : Prop) (i : Decidable P) (j : Decidable Q) (x y : ℕ), (P ↔ Q) → @ite _ P i x y = @ite _ Q j x y :=
      fun P Q i j x y h => by by_cases c : P <;> simp [c, ← h]
    refine key _ _ _ _ _ _ ?_
    simp only [Finset.eq_empty_iff_forall_notMem, others, mem_sdiff]
    rfl
  · have hj' : j ∈ Session.low st.t.val (dom (p := model st) () D.1) := hj
    have hd : j ∈ dom (p := model st) () D.1 := mem_rising.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj'))
    refine (congrArg Prod.fst ((if_pos rfl).trans (if_pos hd))).trans ?_
    show (_root_.Seed.through (w.base.low st.t.val (dom (p := model st) () D.1))
      (fun i => (_root_.Seed.Session.Real.truth σ ((), L) D i 0).1) j v).1 - _ = 0
    rw [hl, Games.through_node _ hj', sub_self]
  · obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (show h ∈ dom (p := model st) () D.2 from hh)).2
    have hj' : j ∈ dom (p := model st) () y := by
      rw [c h y ey]
      have : j ∈ (model st).committee () \ dom (p := model st) () D.1 := hj
      simpa using this
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj').2
    refine ⟨ct u.1, ?_, hc h y ey j u eu⟩
    show (((D.2 h).bind (· j)).map (·.1)).map ct = _
    rw [ey, Option.bind_some, eu]; rfl
end Fin

end Refine.Seed.Bridge.Proof.Records

theorem Refine.Seed.Bridge.Proof.true_formed : Refine.Seed.Bridge.TrueFormed :=
  fun _ _ _ _ _ _ _ w ct z rule xs r D hl h hc => Refine.Seed.Bridge.Proof.Records.formed_reached w ct z rule xs hl r D h hc
