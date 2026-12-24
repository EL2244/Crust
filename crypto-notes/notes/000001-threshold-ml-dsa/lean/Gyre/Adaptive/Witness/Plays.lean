import Gyre.Adaptive.Proof.Top
import Gyre.Engine.Witness.Armed
/-! # The game can be played, a fall shows the shares, and one fall too many gives the key -/
noncomputable section
namespace Gyre.Adaptive.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s s' : State p}

theorem returns_extra {α : Type} {c : Act p Empty (fun _ => Unit) α} {y} (e) (h : Returns c y) : Returns (withExtra e c) y := by
  induction c with
  | ret a => exact h
  | draw q k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ y) (k b) from h)
    exact fun hl => ih b hb (hl b)
  | ask x k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ y) (k b) from h)
    rcases x with x | x | x
    · exact x.elim
    · exact fun hl => ih b hb (hl b)
    · refine fun hl => ih b hb ?_
      have := hl (b - e x)
      change Leaves _ (withExtra e (k (b - e x + e x))) at this
      rwa [sub_add_cancel] at this
theorem returns_of_map {Z α β : Type} {V : Z → Type} {c : Prog Z V α} {f : α → β} {a} (h : Returns c a) : Returns (f <$> c) (f a) := by
  induction c with
  | ret b => cases returns_pure.1 h; exact returns_pure.2 rfl
  | draw q k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ a) (k b) from h)
    exact fun hl => ih b hb (hl b)
  | ask x k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ a) (k b) from h)
    exact fun hl => ih b hb (hl b)
/-- One move of the real game with nobody fallen. -/
def Quiet (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (s s' : State p) : Prop :=
  ∃ mv r, Returns (host Γ H E mv ((s, ⟨∅, ω, 0⟩), ())) (r, (s', ⟨∅, ω, 0⟩), ())
theorem quiet_of_next (h0 : p.C = ∅) (B : Engine.Basic Γ H E ω s) (h : Engine.Next Γ H E ω s s') : Quiet Γ H E ω s s' := by
  obtain ⟨mv, r, h⟩ := h
  change Returns _ _ at h
  have run := returns_of_map (f := fun y : List Fq × State p × Unit => (y.1, (y.2.1, (⟨∅, ω, 0⟩ : Inner p)), y.2.2)) (returns_extra 0 h)
  have idle : s' = s → Quiet Γ H E ω s s' := fun e => ⟨.old (.vote s.procs.length), [], by
    simp only [host, answer, Engine.Move.proc, List.getElem?_eq_none le_rfl, e]; exact returns_pure.2 rfl⟩
  suffices a : Quiet Γ H E ω s s' ∨ Returns (host Γ H E (.old mv) ((s, ⟨∅, ω, 0⟩), ())) (r, (s', ⟨∅, ω, 0⟩), ()) from
    a.elim id fun a => ⟨_, _, a⟩
  cases hx : s.procs[mv.proc]? with
  | none =>
    cases mv
    case hash | pad | start => exact .inr (by simpa only [host, answer, notMem_empty, or_self, if_false] using run)
    all_goals
      simp only [Engine.answer, hx] at h
      exact .inl (idle (state_of_pure h))
  | some x =>
    cases mv
    case deal n M =>
      have e : Engine.answer (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω (.deal n M) (s, ()) =
          (fun y => (y.1, y.2, ())) <$> deal ⟨∅, ω, 0⟩ n x M s := by
        simp only [Engine.answer, hx, deal, h0]
        split <;> simp [toList_empty]
      obtain ⟨⟨a, b⟩, h', e'⟩ := returns_map' (e ▸ h)
      cases e'
      exact .inl ⟨.old (.deal n M), a, by simpa only [host, answer, hx, notMem_empty, if_false] using returns_of_map h'⟩
    case test n D hd =>
      have e : Engine.answer (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω (.test n D hd) (s, ()) =
          (fun y => ([], y, ())) <$> test ⟨∅, ω, 0⟩ n x D hd s := by
        simp only [Engine.answer, hx, test]
        cases hM : x.members with
        | none => rfl
        | some M =>
          simp only [Option.elim_some, step]
          split
          · rfl
          rename_i hc
          have hv : x.view = [] := by by_contra a; exact hc (.inr a)
          rw [_root_.map_bind]; congr 1; funext γ
          rw [map_pure, apply_ite fun x' : Proc p => ({ s with procs := s.procs.set n x' } : State p), hv, List.nil_append, ← hM]
          congr 3
          refine if_congr (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_) rfl rfl
          by_cases hi : i ∈ D
          swap
          · rw [if_neg hi, if_neg hi]
          rw [if_pos hi, if_pos hi]
          refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ => ?_
          simp only [h0, notMem_empty, if_false, false_and, false_or]
          refine exists_congr fun m => and_congr_right fun hm => exists_congr fun y => and_congr_right fun hy => ⟨fun a => ?_, (·.2.2)⟩
          obtain ⟨y', hy', b⟩ := ((B.honest _ x hx).2.2.2 M hM).2.2.2.2 i (by simp [h0]) m hm
          cases (Option.mem_def.1 hy).symm.trans hy'
          exact ⟨b.1, b.2, a⟩
      obtain ⟨b, h', e'⟩ := returns_map' (e ▸ h)
      cases e'
      exact .inl ⟨.old (.test n D hd), [], by simpa only [host, answer, hx, notMem_empty, if_false] using returns_of_map h'⟩
    all_goals exact .inr (by simpa only [host, answer, hx, notMem_empty, or_self, if_false] using run)
/-- Witness. Each state that the static game reaches with nobody corrupt is reached here, a finished signature among them. -/
theorem plays (G : Γ.Good) (hp : p.Ok) (h0 : p.C = ∅) (h : Engine.Reached Γ H E ω s) :
    Relation.ReflTransGen (Quiet Γ H E ω) ⟨[], [], [], [], []⟩ s := by
  induction h with
  | refl => exact .refl
  | tail a b ih => exact ih.tail (quiet_of_next h0 ((reaches p Γ G H E ω hp).2 _ a) b)
/-- A fall within the bound shows each stored share of the party. -/
theorem fall_shows {u : Inner p} {j name v} (hj : j ∉ u.fallen) (hc : #u.fallen < p.f) (hd : (j, name, v) ∈ s.disk) :
    ∃ r, host Γ H E (.fall j) ((s, u), ()) = pure (r, (s, { u with fallen := insert j u.fallen }), ()) ∧ List.ofFn v <:+: r := by
  refine ⟨history u.coins s j, by simp only [host, answer, if_pos (And.intro hj hc)], ?_⟩
  refine List.IsInfix.trans ?_ (List.suffix_append _ _).isInfix
  obtain ⟨a, b, e⟩ := List.append_of_mem hd
  rw [e, List.flatMap_append, List.flatMap_cons, if_pos rfl]
  exact ⟨_, _, List.append_assoc ..⟩
/-- Control: the shares of `f + 1` parties fix the key, so the bound on falls is needed. -/
theorem too_many (G : Γ.Good) {F J : Finset (Party p)} (hp : Bound F) (R : Reached Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s)
    (hJ : p.f < #J) {name} {v : Party p → Vec 5 Fq} (hd : ∀ j ∈ J, (j, name, v j) ∈ s.disk) (i) :
    ∑ j ∈ J, weight J j * v j i = (keyPoly Γ H E ω name i).eval 0 := by
  have B := R.basic hp (skel_of_natural natural G)
  obtain ⟨j₀, hj₀⟩ := card_pos.1 (Nat.zero_lt_of_lt hJ)
  rw [← sum_weight_eval hp.ok.1 J (((B.keyPoly_spec natural G hp hL (hd j₀ hj₀) ω).1 i).trans_lt hJ)]
  exact sum_congr rfl fun j hj => by rw [(B.keyPoly_spec natural G hp hL (hd j hj) ω).2.2 rfl]
end Gyre.Adaptive.Witness
