import Aggregate.Circuit.Proof.Fidelity.FoldCells
import Aggregate.Unregistered.Statement.Fidelity.Fold
open Aggregate.Circuit.Rounds Aggregate.Iop.ClaimFold

open Finset Classical

namespace Aggregate.Iop.Fidelity.Fold.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.ClaimFold Aggregate.Iop.Oracle
open Aggregate.Iop.FoldGame (State)
open Aggregate.Iop.FoldGame.Any (Reader state)

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {T : Sorts}

noncomputable def played (X : Model K R) (φ : R →ₐ[K] E) (f : FoldGame.Any.Fold T E) :
    List (List K × (Fin 224 → K)) → State (Fin (f.MU + f.M + 6)) E
  | [] => ⟨0, [], 0, 0⟩
  | [c] => ⟨el X φ [c.2 0, c.2 1, c.2 2, c.2 3], order f.MU f.M f.Cz,
      fill (zOf f.MU f.M f.Cz) ClaimFold.bit fun _ => 0, batch (el X φ [c.2 0, c.2 1, c.2 2, c.2 3]) f.v⟩
  | c :: d :: older =>
    let s := played X φ f (d :: older)
    let e := el X φ [c.2 0, c.2 1, c.2 2, c.2 3]
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e,
        ClaimFold.nextClaim s.claim (el X φ (c.1.take 4)) (el X φ (c.1.drop 4)) e⟩

theorem state_played {F : Reader T E} {D ch cs} (f : FoldGame.Any.Fold T E) (h : Carries X φ F D ch cs) :
    ch.round + 1 = cs.length ∧
      ∀ u, D ch.last = some u → state F f ch (ch.vals D) (F.draw u) = played X φ f cs := by
  induction h with
  | first st c h => exact ⟨rfl, fun u hu => by rw [h u hu]; rfl⟩
  | @next ch older k m c _ hs hp hd ih =>
    obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.1 hs
    obtain _ | ⟨d, older⟩ := older
    · simp at ih
    refine ⟨by simp [Chain.round, ih.1], fun u hu => ?_⟩
    simp only [state, Chain.vals, played, List.tail_cons, List.headD_cons, hu0, Option.elim_some,
      ih.2 u0 hu0, hp, hd u hu]
    cases (played X φ f (d :: older)).todo <;> rfl

theorem runs_later [Fintype E] (f : FoldGame.Any.Fold T E) (iv : List K) (γ : E) (ks : List (Fin (f.MU + f.M + 6)))
    (Q c) (m : Mach K) (out m') (hp : m.pend = []) (hd : m.drawn = true) (hc : m.cap = cv X iv m.log)
    (hn : m.log ≠ []) (hs : played X φ f (cells X iv m.log).reverse = ⟨γ, ks, Q, c⟩)
    (h : Runs X (ClaimFold.rounds f.S γ f.P ks Q c) (later X φ ks.length) m out m') :
    ∃ rs, rs.length = ks.length ∧ (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧ m'.ended = rs ++ m.log ∧
      let s := played X φ f (cells X iv m'.ended).reverse
      out.1 = s.Q ∧ out.2 * ClaimFold.weight f.S s.γ f.P s.Q = s.claim := by
  induction ks generalizing Q c m with
  | nil =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 4 := hl
      by_cases t : el X φ ws * ClaimFold.weight f.S γ f.P Q = c
      · simp only [Prot.check, if_pos t] at h
        cases h
        have e : (absorbs X [.e 1, .boundary] m ws).ended = m.log := by
          have : 0 < ws.length := by omega
          simp [absorbs, Op.run, Op.len, List.take_of_length_le hl.le, element_small ws m hl (by simp [hp]),
            Mach.boundary, hp, this, Mach.call, hd, Mach.ended]
        exact ⟨[], rfl, by simp, e, by rw [e, hs]; exact ⟨rfl, t⟩⟩
      · simp only [Prot.check, if_neg t] at h
        cases h
  | cons k ks ih =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 8 := hl
      cases h with
      | @draw _ _ _ _ _ _ _ _ er m₁ _ _ hq h =>
        have e : absorbs X [.e 2] m ws = { m with pend := ws } := by
          simp [absorbs, Op.run, Op.len, List.range_succ, List.take_of_length_le hl.le,
            element_small (ws.take 4) m (by simp [hl]) (by simp [hp]), hp,
            List.take_of_length_le (show (ws.drop 4).length ≤ 4 by simp [hl])]
          rw [element_small _ _ (by simp [hl]) (by simp [hl])]; simp
        have p : 0 < ws.length := by omega
        simp only [e, squeezes, Mach.squeeze, p, true_or, if_true, Mach.call, hd] at hq
        simp only [show ¬¬(1 ≤ 4 ∧ 4 ≤ 7) by decide, if_false, Option.bind_some, Option.map_some,
          Option.some.injEq, Prod.mk.injEq, List.append_nil, List.drop_zero] at hq
        obtain ⟨rfl, rfl⟩ := hq
        obtain ⟨d, older, eo⟩ : ∃ d older, (cells X iv m.log).reverse = d :: older := by
          obtain ⟨a, l, hm⟩ := List.exists_cons_of_ne_nil hn
          simp [hm, cells]
        obtain ⟨rs, a, b, c', d'⟩ := ih _ _ _ rfl rfl (by simp [cv, enter, hc]) (by simp) (by
          rw [eo] at hs
          simp [cells, eo, played, hs, ahead, squeezes, take_buf, stream, enter, hc]
          congr!) h
        exact ⟨rs ++ [[ws]], by simp [a], fun r hr => (List.mem_append.1 hr).elim (b r)
          fun hr => ⟨ws, by simpa using hr, hl⟩, by simpa using c', d'⟩

theorem fold_cells : CellsStmt := by
  intro K R E _ _ _ _ _ _ X φ T f salt lv kk out m ⟨_, ls, hs, h⟩
  have e0 := early_block (X := X) (iv := ivFs X salt (lv + 1)) (X.wd (6 * f.k) :: kk)
    (.init X salt (lv + 1)) [] (kk.length + 1) (by simp [Early, Mach.init, enter]) (by simp [Mach.init])
    (by simp [Mach.init])
  obtain ⟨⟨a, -, -, d, e⟩, z⟩ := early_pieces _ (pieces_ok hs) _ _ e0.1 e0.2
  set cs := (chunks 16 (kk.length + 1) (X.wd (6 * f.k) :: kk) ++ pieces ls).reverse with hcs
  have ec : (pieces ls).reverse ++ ((chunks 16 (kk.length + 1)
      ((Mach.init X salt (lv + 1)).pend ++ X.wd (6 * f.k) :: kk)).reverse ++ []) = cs := by
    simp [hcs, Mach.init]
  rw [ec] at d e
  obtain ⟨e1, e2, e3, e4⟩ := e (by simp [hcs, chunks])
  change (opened X salt lv kk ls).drawn = _ at a
  change (opened X salt lv kk ls).cap = _ at d
  change (opened X salt lv kk ls).called = _ at e1
  change (opened X salt lv kk ls).sq = _ at e2
  change (opened X salt lv kk ls).log = _ at e3
  change (opened X salt lv kk ls).buf = _ at e4
  change (opened X salt lv kk ls).pend = _ at z
  generalize opened X salt lv kk ls = m0 at *
  cases h with
  | @draw _ _ _ _ _ _ _ _ g m₁ _ _ hq h =>
    simp only [squeezes, Mach.squeeze, z, e1, e2] at hq
    simp at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨rs, r1, r2, r3, r4⟩ := runs_later f (ivFs X salt (lv + 1)) _ _ _ _ _ _ _ rfl rfl
      (by simp [cv, d, e3]) (by simp [e3])
      (by simp [cells, e3, e4, played, ahead, squeezes, take_buf, stream, cv]) h
    refine ⟨⟨ls, rs, hs, r1, r2, by simpa [e3, hcs] using r3⟩, fun F D ch hc => ?_⟩
    obtain ⟨c1, c2⟩ := state_played f hc
    refine ⟨?_, fun u hu => by rw [c2 u hu]; exact r4⟩
    have len : ∀ l, (cells X (ivFs X salt (lv + 1)) l).length = l.length := fun l => by
      induction l <;> simp [cells, *]
    simp [len, r3, e3, r1] at c1
    exact c1

end Aggregate.Iop.Fidelity.Fold.Any
