import KeyMoves.Proof.LoadsWeights
import KeyMoves.Proof.KeyLoads

/-! # The move of one blind of Verdict, with the pads that keep all messages -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st : State T} {j v v' : ℕ} {K : Com T}
  {su name name' : T.Name} {x : Setup T} {F : T.A → T.V} {a : T.B} {e : T.V}

variable (T) in
/-- What the move reads of a course: logs and records, the name of the load, the line that tests, and the polynomial of the source. -/
structure Mark where (last : State T) (name : T.Name) (v : ℕ) (F : T.A → T.V)
namespace Mark
variable (m : Mark T) (D C t)
/-- The true term of preparer `j` under the reply `e`, for one unit of the hidden piece of the blind. -/
def term (e : T.V) (j : ℕ) : T.B := let o := D.orderOf m.name; let R := D.ring o.K
  R.weight o.preparers.toFinset j 0 • R.off (starOf D C o.su) j •
    R.weigh (t (weightsAt D (m.name, e))).2 (m.F (R.pt j) - m.last.sumAt D t o.su (.mask m.name) (·.1.1) (R.pt j) - e)
def factor : Word T → T.B
  | .seed su U (.blind name v) => if U = starOf D C su ∧ name = m.name ∧ v = m.v then 1 else 0
  | .link _ a b (.verdict g v) => match D.word g with
    | .chain name e => if name = m.name ∧ v = m.v then (if b = v then - m.term D C t e a else if a = v then m.term D C t e b else 0) else 0
    | _ => 0
  | _ => 0
def delta (a : T.B) (z : Pos T) : Val T := match z.1 with
  | none => 0
  | some key => if m.last.Knows D key then 0 else ofCheck (a * m.factor D C t (D.word z.2))
variable {m D C t}
theorem delta_known {key n} (h : m.last.Knows D key) : m.delta D C t a (some key, n) = 0 := if_pos h
theorem delta_zero (hH : Injective D.H) {key w} (h : m.factor D C t w = 0) : m.delta D C t a (some key, D.H w) = 0 := by
  simp only [delta, Design.word_H hH, h, mul_zero]; split <;> rfl
theorem delta_eq (hH : Injective D.H) {key w} (h : m.last.Knows D key → m.factor D C t w = 0) :
    (m.delta D C t a (some key, D.H w)).1.2 = a * m.factor D C t w := by
  simp only [delta, Design.word_H hH]
  split_ifs with e
  exacts [by rw [h e, mul_zero]; rfl, rfl]
theorem delta_vec (z) : (m.delta D C t a z).1.1 = 0 := by
  unfold delta; split
  · rfl
  · split <;> rfl
end Mark
/-- Weights and masks stand still. -/
def blindMover (hH : Injective D.H) (C : Picks T) (a : T.B) : Mover (Mark T) T where
  still _ := {z | (∃ g, z.2 = D.H (.weights g)) ∨ ∃ su U name, z.2 = D.H (.seed su U (.mask name))}
  by_ m t := m.delta D C t a
  zero m t := by rintro ⟨_ | key, _⟩ (⟨g, rfl⟩ | ⟨su, U, name, rfl⟩) <;> first | rfl | exact Mark.delta_zero hH rfl
  reads m t t' h := by
    have : m.term D C t = m.term D C t' := by
      funext e j; unfold Mark.term
      simp only [h (weightsAt D _) (.inl ⟨_, rfl⟩), State.sumAt_congr (t := t) (t' := t') fun key U => h _ (.inr ⟨_, _, _, rfl⟩)]
    funext z; unfold Mark.delta Mark.factor; rw [this]

theorem Held.drawn_blind (hH : Injective D.H) (hC : C.Ok D) (H : Held D st j K su x) (hk : x.kind ≠ .pairs) (R : Rings T) :
    x.drawnV D ((Mark.mk st.blank name v F).delta D C t a) R su (D.forest K x.kind x.L) j (.blind name' v') (·.1.2) =
      if name' = name ∧ v' = v then R.off (starOf D C su) j • a else 0 := by
  obtain ⟨u, b, -⟩ := H.family hC hk
  have mem : starOf D C su ∈ (D.forest K x.kind x.L).members := List.mem_filter.2 ⟨H.fits.2.2.2.2.2.1 _ u, by simpa using u⟩
  have nd : (D.forest K x.kind x.L).members.Nodup := H.fits.2.2.2.2.1.filter _
  unfold Setup.drawnV
  by_cases hj : j ∈ starOf D C su
  · rw [R.off_mem hj, zero_smul, ite_self]
    refine List.sum_eq_zero fun _ h => ?_
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 h
    have : U ≠ starOf D C su := by rintro rfl; simpa [hj] using (List.mem_filter.1 hU).2
    rw [Mark.delta_zero hH (by simp [Mark.factor, this])]; simp
  · rw [list_single (nd.filter _) _ (starOf D C su) (fun U _ ne => by rw [Mark.delta_zero hH (by simp [Mark.factor, ne])]; simp)
      fun n => (n (List.mem_filter.2 ⟨mem, by simpa using hj⟩)).elim]
    beta_reduce
    rw [Mark.delta_eq hH fun e => absurd e (by exact H.seeds _ u hj b)]
    simp [Mark.factor]
theorem Held.padding_blind (hH : Injective D.H) (H : Held D st j K su x) {P : List ℕ} (hP : P.Nodup) (hL : ∀ l ∈ P, l ∈ x.L) {m : Mark T}
    (hm : m = ⟨st.blank, name, v, F⟩) (h : name' = name → v ∈ P ∧ v ∉ K.bad D ∧ ∀ l ∈ P, l ∈ K.bad D → m.term D C t e l = 0) :
    x.paddingV D (m.delta D C t a) su P j (.verdict (D.H (.chain name' e)) v') (·.1.2) = if name' = name ∧ v' = v then
      (if j = v then ∑ l ∈ P.toFinset.erase v, a * m.term D C t e l else - (a * m.term D C t e j)) else 0 := by
  subst hm
  unfold Setup.paddingV
  split_ifs with c hj
  rotate_right
  · refine List.sum_eq_zero fun _ h => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    rw [Mark.delta_zero hH (by simp only [Mark.factor, Design.word_H hH, c, if_false])]
    simp
  all_goals
    obtain ⟨rfl, rfl⟩ := c
    obtain ⟨hv, good, bad⟩ := h rfl
    have each (l) (hl : l ∈ (P.filter (· ≠ j)).toFinset) : (let y := (Mark.delta D C t ⟨st.blank, name', v', F⟩ a
        (some (x.pair l), D.H (.link su (min j l) (max j l) (.verdict (D.H (.chain name' e)) v')))).1.2; if j < l then y else - y) =
        if j = v' then a * Mark.term D C t ⟨st.blank, name', v', F⟩ e l else if l = v' then - (a * Mark.term D C t ⟨st.blank, name', v', F⟩ e j) else 0 := by
      obtain ⟨hl, ne⟩ := List.mem_filter.1 (List.mem_toFinset.1 hl)
      replace ne : l ≠ j := by simpa using ne
      rw [Mark.delta_eq hH fun kn => ?_]
      · simp only [Mark.factor, Design.word_H hH, and_self, if_true]
        rcases lt_or_gt_of_ne ne with o | o <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, o.le, o, o.not_gt, if_true, if_false] <;>
          split_ifs <;> simp_all
      · have b : l ∈ K.bad D := by_contra fun n => H.pairs l (mem_erase.2 ⟨ne, mem_sdiff.2 ⟨hL l hl, n⟩⟩) kn
        have : l ≠ v' := by rintro rfl; exact good b
        simp only [Mark.factor, Design.word_H hH, and_self, if_true]
        rcases le_total j l with o | o <;> simp [o, this, bad l hl b]
    rw [← List.sum_toFinset _ (hP.filter _), sum_congr rfl each]
  · subst hj; simp only [if_true]; congr 1; ext; simp [and_comm]
  · simp [hj, hv, Ne.symm hj]

end KeyMoves
