import SeedEngine.Setup.Proof.Asked
/-! Repeated salts and guessed MACs are rare. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting Function
open scoped ENNReal

section Tools
variable {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}
/-- A potential that no answer raises in the mean, on the states of an invariant. -/
theorem potential_inv {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → ℝ≥0∞} {Inv : σ → Prop}
    (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (hh : ∀ x s, Inv s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s)
    (p : Prog Q R α) {s : σ} (hs : Inv s) : mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).le
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b hs)
  | ask x k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hi x s hs r hr)).trans (hh x s hs))

/-- A point that the table lacks gets a given value with at most its mass. -/
theorem ro_point (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T : Tab V} {z : Z} (h : T z = none) (y : V z) :
    mean (lawWith (ro ν) p T) (fun r => ind (r.2 z = some y)) ≤ ν z y := by
  let Ψ (T : Tab V) : ℝ≥0∞ := if T z = none then ν z y else ind (T z = some y)
  have a := mean_lawWith_le_potential (h := ro ν) (Ψ := Ψ) (fun x T => ?_) p T
  · refine (mean_mono _ fun r _ => ?_).trans (a.trans_eq (if_pos h))
    by_cases e : r.2 z = none
    · rw [ind_neg (by simp [e])]; exact zero_le
    · exact (if_neg e).ge
  cases e : T x with
  | some v => rw [ro_some ν e, mean_pure]
  | none =>
    rw [ro_none ν e, mean_map]
    by_cases c : z = x
    · subst c
      simp only [Ψ, update_self, reduceCtorEq, if_false, Option.some.injEq, e, if_true]
      exact (mean_ind_eq _ _).le
    · simp only [Ψ, update_of_ne c, mean_const, le_refl]
end Tools

variable {G : Setting} {L O α : Type}

theorem mid_start {s : G.State (G.Link O)} {m i τ} (T : Plains G O) (h : s m = .unused) (a : i ∉ G.corrupt)
    (b : i ∈ G.holders τ) : mid (.inl (.start m i τ)) (s, T) =
      (unif G.Dg).map fun a => (some a, update s m (.salted i τ a), T) := by
  simp only [mid, under]
  rw [honest_start h a b, via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl

/-- A run that is in use keeps its salt and stays in use. -/
theorem Move.salt {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (f : Fine s) (m) (k : s m ≠ .unused) :
    saltOf (s' m) = saltOf (s m) ∧ s' m ≠ .unused := by
  cases h with
  | idle | result | read => exact ⟨rfl, k⟩
  | name n salts i τ e =>
    by_cases c : m = n
    · subst c
      rw [update_self, e]
      exact ⟨by simp [saltOf, Run.input, naming, (f m i τ (by rw [e]; rfl)).2], nofun⟩
    · rw [update_of_ne c]; exact ⟨rfl, k⟩
  | start n _ _ _ e | deal n _ _ _ _ e d | echo n _ _ _ e d | finish n _ _ e =>
    by_cases c : m = n
    · subst c
      first
        | exact absurd e k
        | (rw [update_self, e]; subst_vars; first | exact ⟨rfl, nofun⟩ | (split_ifs <;> exact ⟨rfl, nofun⟩))
    · rw [update_of_ne c]; exact ⟨rfl, k⟩
theorem Move.repeat {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (f : Fine s) (k : Repeat s) : Repeat s' := by
  obtain ⟨m, m', y, ne, a, b⟩ := k
  have used {n} (e : saltOf (s n) = some y) : s n ≠ .unused := fun c => by rw [c] at e; cases e
  exact ⟨m, m', y, ne, (h.salt f m (used a)).1.trans a, (h.salt f m' (used b)).1.trans b⟩
/-- Only a start puts a run to use. -/
theorem Move.unused {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (n : ¬ ∃ m i τ, c = .inl (.start m i τ) ∧ Acts s c) (m)
    (k : s m = .unused) : s' m = .unused := by
  cases h with
  | idle | result | read => exact k
  | start j i τ _ e a b => exact (n ⟨j, i, τ, rfl, e, a, b⟩).elim
  | name j _ _ _ e | deal j _ _ _ _ e | echo j _ _ _ e | finish j _ _ e =>
    rwa [update_of_ne fun c : m = j => by rw [← c, k] at e; cases e]

theorem rareSalt (ok : G.Ok) : RareSalt G O := fun α A => by
  let δ : ℝ≥0∞ := (Fintype.card G.Id : ℝ≥0∞) / Fintype.card G.Dg
  let Ψ (u : G.State (G.Link O) × Plains G O) : ℝ≥0∞ := ind (Repeat u.1) + (#{m | u.1 m = .unused} : ℕ) * δ
  have a := potential_inv (h := mid) (Ψ := Ψ) (Asked.step ok) (fun c u hu => ?_) A asked_blank
  · refine (mean_mono _ fun r _ => le_self_add).trans (a.trans_eq ?_)
    have : ¬ Repeat (blank G (G.Link O)) := fun ⟨_, _, _, _, e, _⟩ => nomatch e
    simp only [Ψ, ind_neg this, zero_add, filter_true_of_mem, mem_univ, implies_true, card_univ, δ, pow_two, mul_div_assoc]
  obtain ⟨s, T⟩ := u
  by_cases n : ∃ m i τ, c = .inl (.start m i τ) ∧ Acts s c
  · obtain ⟨m, i, τ, rfl, e, a, b⟩ := n
    rw [mid_start T e a b, mean_map]
    have cnt (a : G.Dg) : #{n | update s m (Run.salted i τ a) n = .unused} + 1 = #{n | s n = .unused} := by
      rw [← card_erase_add_one (s := {n | s n = .unused}) (a := m) (by simpa using e)]
      congr 2; ext n
      by_cases c : n = m
      · simp [c]
      · simp [c]
    let S : Set G.Dg := Set.range fun n => ((saltOf (s n)).bind Prod.snd).getD (Classical.arbitrary _)
    have hS : S.encard ≤ (Fintype.card G.Id : ℕ) := by
      rw [show S = (fun n => ((saltOf (s n)).bind Prod.snd).getD (Classical.arbitrary _)) '' Set.univ from Set.image_univ.symm]
      exact (Set.encard_image_le _ _).trans (by simp)
    calc _ ≤ mean (unif G.Dg) fun a => ind (a ∈ S) + (ind (Repeat s) + (#{n | s n = .unused} - 1 : ℕ) * δ) := by
          refine mean_mono _ fun a _ => ?_
          rw [← cnt a, Nat.add_sub_cancel, ← add_assoc]
          refine add_le_add ((ind_mono ?_).trans (ind_or_le _ _)) le_rfl
          rintro ⟨p, p', y, ne, h1, h2⟩
          dsimp only at h1 h2
          by_cases c : p = m
          · subst c
            rw [update_self] at h1; rw [update_of_ne ne.symm] at h2
            cases h1
            exact .inl ⟨p', by simp [h2]⟩
          · by_cases c' : p' = m
            · subst c'
              rw [update_self] at h2; rw [update_of_ne ne] at h1
              cases h2
              exact .inl ⟨p, by simp [h1]⟩
            · rw [update_of_ne c] at h1; rw [update_of_ne c'] at h2
              exact .inr ⟨p, p', y, ne, h1, h2⟩
      _ ≤ δ + (ind (Repeat s) + (#{n | s n = .unused} - 1 : ℕ) * δ) := by
          rw [mean_add_const]
          gcongr
          refine (mean_ind_mem_le _ (ε := (Fintype.card G.Dg : ℝ≥0∞)⁻¹) (fun a => (unif_apply a).le) S _ hS).trans_eq ?_
          simp only [δ, div_eq_mul_inv]
      _ = Ψ (s, T) := by
          simp only [Ψ]
          rw [← cnt (Classical.arbitrary _), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  · refine mean_le _ fun r hr => ?_
    obtain ⟨g, hg⟩ := exists_fits r.2.2
    obtain ⟨-, W, mv, -⟩ := mid_move hr hg
    have same (m) : saltOf (r.2.1 m) = saltOf (s m) ∧ (r.2.1 m = .unused ↔ s m = .unused) := by
      by_cases k : s m = .unused
      · rw [mv.unused n m k, k]; exact ⟨rfl, Iff.rfl⟩
      · exact ⟨(mv.salt hu.1 m k).1, iff_of_false (mv.salt hu.1 m k).2 k⟩
    simp only [Ψ, Repeat, same, le_refl]

/-- A run that has tested its MACs stays so. -/
theorem Move.done {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (m) (k : doneOf (s' m) = none) : doneOf (s m) = none := by
  cases h with
  | idle | result | read => exact k
  | start j _ _ _ e | name j _ _ _ e | deal j _ _ _ _ e | echo j _ _ _ e | finish j _ _ e =>
    by_cases c : m = j
    · rw [c, e]; rfl
    · rwa [update_of_ne c] at k

/-- The input of a MAC that its sender has not sent is new. -/
theorem fresh {s : G.State (G.Link O)} {T : Plains G O} (h : Asked (s, T)) (n : ¬ Repeat s) {m r l} (e : s m = .echoed r)
    (k : ¬ Matched s r l) : T ((r.links l).1, (r.input l (.inl (.echo l r.party (r.both l)))).2) = none := by
  by_contra c
  obtain ⟨_, ⟨m', r', l', w, h1, h2, rfl, h3⟩, -, d⟩ := h.2 _ c
  simp only [Live.input, Prod.mk.injEq] at d
  obtain ⟨d1, d2, -, rfl⟩ := d
  obtain ⟨b1, b2, ⟨rfl, b3⟩ | ⟨-, b3, b4⟩⟩ := h3
  · exact k ⟨m', r', b2, rfl, d2.symm, by rw [b3, d1], by rw [b3, b1]⟩
  · refine n ⟨m, m', _, fun x => ?_, salt_of_input (i := r.party) (x := r.named) (by rw [e]; rfl), ?_⟩
    · subst x; dsimp only at b4; rw [e] at b4; cases b4
    · rw [b3, d2]; exact salt_of_input (input_of_live h1)

/-- A pass that no MAC of a peer backs needs a guess. -/
theorem forge_le {s : G.State (G.Link O)} {T : Plains G O} (h : Asked (s, T)) (n : ¬ Repeat s) (c : G.Call (G.Link O)) :
    mean (mid c (s, T)) (fun r => ind (Forges c (s, T) r.1)) ≤ (Fintype.card G.K : ℝ≥0∞)⁻¹ := by
  by_cases k : ∃ m macs r l, c = .inl (.finish m macs) ∧ s m = .echoed r ∧ l ∈ r.peers ∧ l ∉ G.corrupt ∧ ¬ Matched s r l
  · obtain ⟨m, macs, r, l, rfl, e, h1, h2, h3⟩ := k
    let y := r.input l (.inl (.echo l r.party (r.both l)))
    have q : Quiet y.2.2.1 := fun j hj => by
      rcases Sym2.mem_iff.1 hj with rfl | rfl
      exacts [(h.1 m _ _ (by dsimp only; rw [e]; rfl)).1, h2]
    have p := ro_point (fun y : O × G.Plain => unif y.2.Ans) ((honest (.inl (.finish m macs)) s).via plain)
      (z := (y.1.1, y.2)) (fresh h n e h3) (macs l)
    refine le_trans (mean_ind_mono _ (E' := fun u => u.2.2 (y.1.1, y.2) = some (macs l)) fun u hu f => ?_) ?_
    · obtain ⟨g, hg⟩ := exists_fits u.2.2
      obtain ⟨-, W, mv, d⟩ := mid_move hu hg
      obtain ⟨a, s', T'⟩ := u
      dsimp only at mv d hg f ⊢
      cases mv with
      | idle _ i => exact (i ⟨r, e⟩).elim
      | finish _ _ r' e' =>
        obtain rfl : r' = r := by rw [e] at e'; cases e'; rfl
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((d (y.1.1, y.2)).2 (.inr ⟨y, ⟨l, h1, rfl⟩, q, rfl⟩))
        rw [hv, ← hg _ _ hv, f.1 l h1]
        exact congrArg some (if_pos q).symm
    · simp only [mid, under, mean_map]
      exact p.trans (unif_apply _).le
  · refine ((mean_ind_eq_zero _ _).2 fun r _ f => k ?_).trans_le zero_le
    rcases c with (_ | _ | _ | _ | ⟨m, macs⟩) | _
    all_goals first | exact f.elim | skip
    obtain ⟨-, u, e, l, h1, h2, h3⟩ := f
    exact ⟨m, macs, u, l, rfl, e, h1, h2, h3⟩

theorem rareMac (ok : G.Ok) : RareMac G O := fun α A => by
  let δ : ℝ≥0∞ := (Fintype.card G.K : ℝ≥0∞)⁻¹
  let Ψ (u : (G.State (G.Link O) × Plains G O) × Prop) : ℝ≥0∞ :=
    ind (u.2 ∧ ¬ Repeat u.1.1) + (#{m | doneOf (u.1.1 m) = none} : ℕ) * δ
  have a := potential_inv (h := flag mid Forges) (Ψ := Ψ) (Inv := fun u => Asked u.1) (fun c u hu r hr => ?_) (fun c u hu => ?_) A
    (s := ((blank G _, fun _ => none), False)) asked_blank
  · refine (mean_mono _ fun r _ => le_self_add).trans (a.trans_eq ?_)
    simp [Ψ, δ, doneOf, div_eq_mul_inv]
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact Asked.step ok c _ hu v hv
  obtain ⟨⟨s, T⟩, b⟩ := u
  rw [flag, mean_map]
  have mv {r} (hr : r ∈ (mid c (s, T)).support) : ∃ g W, Move g s c r.1 r.2.1 W := by
    obtain ⟨g, hg⟩ := exists_fits r.2.2
    obtain ⟨-, W, mv, -⟩ := mid_move hr hg
    exact ⟨_, W, mv⟩
  by_cases k : ¬ Repeat s ∧ ∃ m macs r, c = .inl (.finish m macs) ∧ s m = .echoed r
  · obtain ⟨n, m, macs, r, rfl, e⟩ := k
    have pos : 1 ≤ #{m | doneOf (s m) = none} := card_pos.2 ⟨m, mem_filter.2 ⟨mem_univ _, by rw [e]; rfl⟩⟩
    calc _ ≤ mean (mid (.inl (.finish m macs)) (s, T)) fun u => ind (Forges (.inl (.finish m macs)) (s, T) u.1) +
          (ind (b ∧ ¬ Repeat s) + (#{m | doneOf (s m) = none} - 1 : ℕ) * δ) := by
          refine mean_mono _ fun u hu' => ?_
          rw [← add_assoc]
          refine add_le_add ((ind_mono fun f => f.1.symm.imp id fun x => ⟨x, n⟩).trans (ind_or_le _ _)) ?_
          obtain ⟨g, W, mv⟩ := mv hu'
          have sub : ({j | doneOf (u.2.1 j) = none} : Finset _) ⊆ ({j | doneOf (s j) = none} : Finset _).erase m := fun j hj => by
            replace hj := (mem_filter.1 hj).2
            refine mem_erase.2 ⟨fun x => ?_, mem_filter.2 ⟨mem_univ _, mv.done j hj⟩⟩
            subst x
            obtain ⟨a, s', T'⟩ := u
            dsimp only at mv hj
            cases mv with
            | idle _ i => exact i ⟨r, e⟩
            | finish => rw [update_self] at hj; split_ifs at hj <;> cases hj
          have := (card_le_card sub).trans_eq (card_erase_of_mem (mem_filter.2 ⟨mem_univ _, by rw [e]; rfl⟩))
          dsimp only
          gcongr
      _ ≤ δ + (ind (b ∧ ¬ Repeat s) + (#{m | doneOf (s m) = none} - 1 : ℕ) * δ) := by
          rw [mean_add_const]
          exact add_le_add (forge_le hu n _) le_rfl
      _ = _ := by
          simp only [Ψ]
          conv_rhs => rw [← Nat.sub_add_cancel pos, Nat.cast_add, Nat.cast_one]
          ring
  · refine mean_le _ fun u hu' => ?_
    obtain ⟨g, W, mv⟩ := mv hu'
    refine add_le_add (ind_mono fun f => ?_) ?_
    · have n : ¬ Repeat s := fun x => f.2 (mv.repeat hu.1 x)
      refine ⟨f.1.resolve_right fun x => k ⟨n, ?_⟩, n⟩
      rcases c with (_ | _ | _ | _ | ⟨m, macs⟩) | _
      all_goals first | exact x.elim | skip
      obtain ⟨-, r, e, -⟩ := x
      exact ⟨m, macs, r, rfl, e⟩
    · have : #{j | doneOf (u.2.1 j) = none} ≤ #{j | doneOf (s j) = none} :=
        card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, mv.done j (mem_filter.1 hj).2⟩
      dsimp only
      gcongr

end SeedEngine.Setup.Proof
