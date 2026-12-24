import Pingo.Folding.Proof.Logs

/-! # Clashes of digests under all labels -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal
variable {S : Shape} {F α : Type}

theorem chance_leaves {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {P : Prog (Call S F) (Ans S F) α}
    {E E' : Log S F → Prop} (h : Leaves (fun r => E r.2 → E' r.2) (logs P [])) : chance D ν O P E ≤ chance D ν O P E' := by
  refine mean_ind_mono _ fun r hr => ?_
  obtain ⟨T, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves h T t ht

theorem leaves_imp {Z : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (hp : Leaves P p) (h : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

variable (out : (z : S.Other) → S.Reply z → Option S.Digest) (held : Call S F → List S.Digest)

theorem load_cons (e : Entry S F) (L : Log S F) : load held (e :: L) = load held L + max 1 (held e.1).length := by
  simp [load, add_comm]
theorem load_mono {A L : Log S F} (h : A <:+ L) : load held A ≤ load held L := by
  obtain ⟨B, rfl⟩ := h; simp [load]

/-- All digests that the calls of a log gave or held. -/
def known (L : Log S F) : List S.Digest := L.flatMap fun e => (givesAll out e).toList ++ held e.1

theorem length_known : ∀ L : Log S F, (known out held L).length ≤ 2 * load held L
  | [] => by simp [known]
  | e :: L => by
    have ih := length_known L
    have : (givesAll out e).toList.length ≤ 1 := by cases givesAll out e <;> simp
    simp only [known, List.flatMap_cons, List.length_append, load_cons] at ih ⊢
    omega

theorem mean_givesAll {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {η : ℝ≥0∞} (hD : ∀ d, D d ≤ η)
    (hO : ∀ z d, mean (O z) (fun r => ind (out z r = some d)) ≤ η) (l : List S.Digest) (c : Call S F) :
    mean (answers D ν O c) (fun a => ind (∃ d ∈ l.toFinset, givesAll out ⟨c, a⟩ = some d)) ≤ l.length * η := by
  refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ η fun d _ => ?_).trans ?_)
  · rcases c with y | ⟨l, h, v⟩ | ⟨h, x⟩ | u | z
    · exact (mean_first D ν O y _).le.trans (by simpa [givesAll, gives, mean_ind_eq] using hD d)
    · exact (mean_level D ν O l h v _).le.trans (by simpa [givesAll, gives, mean_ind_eq] using hD d)
    · simp [givesAll, gives]
    · exact (mean_view D ν O u _).le.trans (by simpa [givesAll, mean_ind_eq] using hD d)
    · exact hO z d
  · rw [nsmul_eq_mul]; gcongr; exact l.toFinset_card_le

theorem clashesAll (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z)) (η : ℝ≥0∞) (hD : ∀ d, D d ≤ η)
    (hO : ∀ z d, mean (O z) (fun r => ind (out z r = some d)) ≤ η) (P : Prog (Call S F) (Ans S F) α) (Q : ℕ)
    (hP : Leaves (fun r => load held r.2 ≤ Q) (logs P [])) : chance D ν O P (ClashAll out held) ≤ Q ^ 2 * η := by
  let Ev (L : Log S F) : Prop := ∃ A e d, Enters L A e ∧ load held (e :: A) ≤ Q ∧ givesAll out e = some d ∧
    d ∈ held e.1 ++ known out held A
  have first : chance D ν O P (ClashAll out held) ≤ chance D ν O P Ev := by
    refine chance_leaves (leaves_imp hP fun r hr ⟨A, e, d, x, g, y⟩ => ⟨A, e, d, x, (load_mono held x.1).trans hr, g, ?_⟩)
    simp only [known, List.mem_append, List.mem_flatMap, Option.mem_toList, Option.mem_def]
    rcases y with ⟨e', m, z⟩ | ⟨e', m, z⟩
    · exact .inr ⟨e', m, .inl z⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact .inl z
      · exact .inr ⟨e', m, .inr z⟩
  refine first.trans ?_
  rw [chance_eq]
  refine (mean_le_budget (o := fun _ => false) (Ψ := fun _ u => ind (Ev u.1) + (Q ^ 2 - load held u.1 ^ 2 : ℕ) * η)
    (φ := fun u => ind (Ev u.1)) agree_host ?_ (fun _ _ _ => le_self_add) (Prog.Calls.none P 0) agree_start).trans ?_
  · rintro c ⟨L, T⟩ - hu
    have fall : ∀ a, ((Q ^ 2 - load held (⟨c, a⟩ :: L) ^ 2 : ℕ) : ℝ≥0∞) * η ≤ (Q ^ 2 - load held L ^ 2 : ℕ) * η := fun a => by
      gcongr
      exact load_mono held (List.suffix_cons _ _)
    rcases e : T c with _ | a
    · rw [mean_host_none e fun u => ind (Ev u.1) + (Q ^ 2 - load held u.1 ^ 2 : ℕ) * η]
      by_cases room : load held L + max 1 (held c).length ≤ Q
      · simp only [load_cons, mean_add_const]
        calc _ ≤ ind (Ev L) + (held c ++ known out held L).length * η +
              (Q ^ 2 - (load held L + max 1 (held c).length) ^ 2 : ℕ) * η := by
              refine add_le_add ((mean_mono _ fun a _ => (ind_mono ?_).trans (ind_or_le (Ev L)
                (∃ d ∈ (held c ++ known out held L).toFinset, givesAll out ⟨c, a⟩ = some d))).trans ?_) le_rfl
              · rintro ⟨A, e', d, x, y, g, z⟩
                rcases enters_cons x with x | ⟨rfl, rfl, -⟩
                · exact .inl ⟨A, e', d, x, y, g, z⟩
                · exact .inr ⟨d, List.mem_toFinset.2 z, g⟩
              · rw [mean_add, mean_const]
                exact add_le_add le_rfl (mean_givesAll out hD hO _ c)
          _ ≤ _ := by
              rw [add_assoc, ← add_mul, ← Nat.cast_add]
              gcongr
              have a := length_known out held L
              have b := Nat.pow_le_pow_left room 2
              have one : 1 ≤ max 1 (held c).length := le_max_left _ _
              have len : (held c).length ≤ max 1 (held c).length := le_max_right _ _
              rw [List.length_append]
              generalize max 1 (held c).length = w at *
              have : load held L ^ 2 + (w + 2 * load held L) ≤ (load held L + w) ^ 2 := by nlinarith
              omega
      · refine mean_le _ fun a _ => add_le_add (ind_mono ?_) (fall a)
        rintro ⟨A, e', d, x, y, g, z⟩
        rcases enters_cons x with x | ⟨rfl, rfl, -⟩
        · exact ⟨A, e', d, x, y, g, z⟩
        · exact absurd ((load_cons held _ _).symm.trans_le y) room
    · rw [mean_host_some e fun u => ind (Ev u.1) + (Q ^ 2 - load held u.1 ^ 2 : ℕ) * η]
      refine add_le_add (ind_mono ?_) (fall a)
      rintro ⟨A, e', d, x, y⟩
      rcases enters_cons x with x | ⟨-, -, n⟩
      · exact ⟨A, e', d, x, y⟩
      · exact absurd n (hu.not_new e)
  · rw [ind_neg (by rintro ⟨A, e, d, x, -⟩; simpa using x.1)]
    simp [load]

theorem digests : Digests := by
  intro S F out held
  refine ⟨clashesAll out held, fun L A e d hC h g A' e' h' => ⟨fun g' => ?_, fun m => ?_⟩, fun hh L ⟨A, e, d, x, g, e', m, y⟩ => ?_⟩
  · rcases h'.cases h with x | x | x
    · exact x
    · exact absurd ⟨A, e, d, h, g, .inl ⟨e', x.subset List.mem_cons_self, g'⟩⟩ hC
    · exact absurd ⟨A', e', d, h', g', .inl ⟨e, x.subset List.mem_cons_self, g⟩⟩ hC
  · rcases h.cases h' with x | x | x
    · exact absurd ⟨A, e, d, h, g, .inr ⟨e, List.mem_cons_self, x.1 ▸ m⟩⟩ hC
    · exact x
    · exact absurd ⟨A, e, d, h, g, .inr ⟨e', List.mem_cons_of_mem _ (x.subset List.mem_cons_self), m⟩⟩ hC
  · have all : ∀ e : Entry S F, gives e = some d → givesAll out e = some d := fun e g => by
      obtain ⟨_ | _ | _ | _ | _, a⟩ := e <;> first | exact g | cases g
    exact ⟨A, e, d, x, all e g, y.imp (fun y => ⟨e', m, all e' y⟩) fun y => ⟨e', List.mem_cons_of_mem _ m, hh _ _ y⟩⟩

end Pingo.Folding
