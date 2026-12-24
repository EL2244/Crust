import Pingo.Folding.Statement.FiatShamir
import Pingo.Folding.Proof.Algebra

/-! # Logs of runs on random oracles, and clashes of digests -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal
variable {S : Shape} {F α : Type}

/-- A potential that may read the count of calls that are left. -/
theorem mean_le_budget {Q σ : Type} {R : Q → Type} {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : ℕ → σ → ℝ≥0∞}
    {Inv : σ → Prop} {φ : σ → ℝ≥0∞} (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hh : ∀ x s m, Inv s → mean (h x s) (fun r => Ψ m r.2) ≤ Ψ (m + (o x).toNat) s) (he : ∀ s m, Inv s → φ s ≤ Ψ m s)
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) {s : σ} (hs : Inv s) : mean (lawWith h p s) (fun r => φ r.2) ≤ Ψ m s := by
  induction p generalizing s m with
  | ret a => exact (mean_pure _ _).le.trans (he s m hs)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) hs)
  | ask x k ih =>
    refine (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 _) (hi x s hs r hr)).trans ?_)
    simpa [Nat.sub_add_cancel hp.1] using hh x s (m - (o x).toNat) hs

/-- An entry of a log. -/
abbrev Entry (S : Shape) (F : Type) := Σ c : Call S F, Ans S F c

/-- Random oracles with a log. -/
def host (ν : (c : Call S F) → PMF (Ans S F c)) (c : Call S F) (u : Log S F × Tab (Ans S F)) :
    PMF (Ans S F c × Log S F × Tab (Ans S F)) := (ro ν c u.2).map fun r => (r.1, ⟨c, r.1⟩ :: u.1, r.2)

theorem under_log (ν : (c : Call S F) → PMF (Ans S F c)) :
    under (ro ν) (fun c (L : Log S F) => (fun a => (a, ⟨c, a⟩ :: L)) <$> call c) = host ν := by
  funext c u
  simp only [under, host, lawWith_map, lawWith_call, PMF.map_comp]
  rfl

theorem mean_logs (ν : (c : Call S F) → PMF (Ans S F c)) (P : Prog (Call S F) (Ans S F) α) (L : Log S F)
    (T : Tab (Ans S F)) (φ : (α × Log S F) × Tab (Ans S F) → ℝ≥0∞) :
    mean (lawWith (ro ν) (logs P L) T) φ = mean (lawWith (host ν) P (L, T)) fun r => φ ((r.1, r.2.1), r.2.2) := by
  rw [logs, mean_lawWith_serve, under_log]

theorem chance_eq (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z)) (P : Prog (Call S F) (Ans S F) α)
    (E : Log S F → Prop) :
    chance D ν O P E = mean (lawWith (host (answers D ν O)) P ([], fun _ => none)) fun r => ind (E r.2.1) := by
  rw [chance, Env.mean_law]
  exact (mean_pure _ _).trans (mean_logs _ P [] _ fun r => ind (E r.1.2))

/-- The log and the table hold the same calls with the same answers. -/
def Agree (u : Log S F × Tab (Ans S F)) : Prop := ∀ c a, ⟨c, a⟩ ∈ u.1 ↔ u.2 c = some a

/-- The log lacks the call. -/
def New (L : Log S F) (c : Call S F) : Prop := ∀ e ∈ L, e.1 ≠ c

theorem agree_start : Agree (S := S) (F := F) ([], fun _ => none) := fun c a => by simp
theorem Agree.single {u : Log S F × Tab (Ans S F)} (h : Agree u) : Single u.1 := fun c a a' e e' =>
  Option.some.inj (((h c a).1 e).symm.trans ((h c a').1 e'))
theorem Agree.not_new {u : Log S F × Tab (Ans S F)} (h : Agree u) {c a} (e : u.2 c = some a) : ¬ New u.1 c :=
  fun n => n _ ((h c a).2 e) rfl

theorem agree_host {ν : (c : Call S F) → PMF (Ans S F c)} (c : Call S F) (u : Log S F × Tab (Ans S F)) (h : Agree u) :
    ∀ r ∈ (host ν c u).support, Agree r.2 := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨e1, e2⟩ := mem_ro ν ht
  intro c' a'
  simp only [e1, List.mem_cons]
  by_cases e : c' = c
  · subst e
    rw [update_self, h c' a']
    exact ⟨fun x => x.elim (fun x => by cases x; rfl) fun x => by rw [e2 a' x], fun x => .inl (by cases x; rfl)⟩
  · rw [update_of_ne e, ← h c' a']
    exact ⟨fun x => x.resolve_left fun x => e (congrArg Sigma.fst x), .inr⟩

theorem mean_host_none {ν : (c : Call S F) → PMF (Ans S F c)} {c : Call S F} {L : Log S F} {T : Tab (Ans S F)}
    (e : T c = none) (φ : Log S F × Tab (Ans S F) → ℝ≥0∞) :
    mean (host ν c (L, T)) (fun r => φ r.2) = mean (ν c) fun a => φ (⟨c, a⟩ :: L, update T c (some a)) := by
  simp only [host, ro_none ν e, mean_map]
theorem mean_host_some {ν : (c : Call S F) → PMF (Ans S F c)} {c : Call S F} {L : Log S F} {T : Tab (Ans S F)} {a}
    (e : T c = some a) (φ : Log S F × Tab (Ans S F) → ℝ≥0∞) :
    mean (host ν c (L, T)) (fun r => φ r.2) = φ (⟨c, a⟩ :: L, T) := by
  simp only [host, ro_some ν e, mean_map, mean_pure]

theorem chance_mono {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {P : Prog (Call S F) (Ans S F) α}
    {E E' : Log S F → Prop} (h : ∀ L, Single L → E L → E' L) : chance D ν O P E ≤ chance D ν O P E' := by
  rw [chance_eq, chance_eq]
  exact mean_ind_mono _ fun r hr => h _ (lawWith_inv agree_host P agree_start r hr).single

/-! ## New calls -/

theorem Enters.mono {L L' A : Log S F} {e : Entry S F} (h : Enters L A e) (l : L <:+ L') : Enters L' A e :=
  ⟨h.1.trans l, h.2⟩
theorem Enters.self {L A : Log S F} {e : Entry S F} (h : Enters L A e) : Enters (e :: A) A e := ⟨List.suffix_rfl, h.2⟩
theorem Enters.mem {L A : Log S F} {e : Entry S F} (h : Enters L A e) : e ∈ L := h.1.subset List.mem_cons_self
theorem enters_cons {L A : Log S F} {e e' : Entry S F} (h : Enters (e :: L) A e') :
    Enters L A e' ∨ e' = e ∧ A = L ∧ New L e.1 := by
  rcases List.suffix_cons_iff.1 h.1 with x | x
  · obtain ⟨rfl, rfl⟩ := List.cons.inj x
    exact .inr ⟨rfl, rfl, h.2⟩
  · exact .inl ⟨x, h.2⟩
theorem exists_enters : ∀ {L : Log S F} {e : Entry S F}, Single L → e ∈ L → ∃ A, Enters L A e
  | e₀ :: L, ⟨c, a⟩, hS, he => by
    by_cases n : New L c
    · obtain rfl := (List.mem_cons.1 he).resolve_right fun x => n _ x rfl
      exact ⟨L, List.suffix_rfl, n⟩
    · simp only [New, not_forall, not_not] at n
      obtain ⟨⟨c', a'⟩, x, rfl⟩ := n
      have e := hS _ _ _ he (List.mem_cons_of_mem _ x)
      rw [e]
      obtain ⟨A, hA⟩ := exists_enters (fun c a a' y y' => hS c a a' (List.mem_cons_of_mem _ y) (List.mem_cons_of_mem _ y')) x
      exact ⟨A, hA.mono (List.suffix_cons _ _)⟩
theorem Enters.cases {L A A' : Log S F} {e e' : Entry S F} (h : Enters L A e) (h' : Enters L A' e') :
    (e = e' ∧ A = A') ∨ e :: A <:+ A' ∨ e' :: A' <:+ A := by
  rcases List.suffix_or_suffix_of_suffix h.1 h'.1 with x | x <;> rcases List.suffix_cons_iff.1 x with y | y
  · exact .inl (List.cons.inj y)
  · exact .inr (.inl y)
  · exact .inl (List.cons.inj y.symm)
  · exact .inr (.inr y)
theorem Clash.mono {L L' : Log S F} (h : Clash L) (l : L <:+ L') : Clash L' :=
  let ⟨A, e, d, x, y⟩ := h; ⟨A, e, d, x.mono l, y⟩
/-- With no clash, one new call gives a digest. -/
theorem enters_unique {L A A' : Log S F} {e e' : Entry S F} {d : S.Digest} (hC : ¬ Clash L) (h : Enters L A e)
    (h' : Enters L A' e') (g : gives e = some d) (g' : gives e' = some d) : e = e' ∧ A = A' := by
  rcases h.cases h' with x | x | x
  · exact x
  · exact absurd ⟨A', e', d, h', g', e, x.subset List.mem_cons_self, .inl g⟩ hC
  · exact absurd ⟨A, e, d, h, g, e', x.subset List.mem_cons_self, .inl g'⟩ hC
/-- With no clash, a call that holds a digest follows the call that gives it. -/
theorem enters_after {L A A' : Log S F} {e e' : Entry S F} {d : S.Digest} (hC : ¬ Clash L) (h : Enters L A e)
    (h' : Enters L A' e') (g : gives e = some d) (g' : e'.1.holds = some d) (ne : e.1 ≠ e'.1) : e :: A <:+ A' := by
  rcases h.cases h' with x | x | x
  · exact absurd (congrArg Sigma.fst x.1) ne
  · exact x
  · exact absurd ⟨A, e, d, h, g, e', x.subset List.mem_cons_self, .inr g'⟩ hC

/-! ## The answers -/
section
variable (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z))
theorem mean_first (y : S.In) (g : S.Digest × (Fin S.m → F) → ℝ≥0∞) :
    mean (answers D ν O (.first y)) g = mean D fun d => mean (each S.m fun _ => ν) fun w => g (d, w) :=
  (mean_bind _ _ _).trans (congrArg _ (funext fun _ => (mean_bind _ _ _).trans (congrArg _ (funext fun _ => mean_pure _ _))))
theorem mean_level (l : ℕ) (h : S.Digest) (v : F × F) (g : S.Digest × F → ℝ≥0∞) :
    mean (answers D ν O (.level l h v)) g = mean D fun d => mean ν fun s => g (d, s) :=
  (mean_bind _ _ _).trans (congrArg _ (funext fun _ => (mean_bind _ _ _).trans (congrArg _ (funext fun _ => mean_pure _ _))))
theorem mean_view (u : S.View) (g : S.Digest × (Fin S.k → F) → ℝ≥0∞) :
    mean (answers D ν O (.view u)) g = mean D fun d => mean (each S.k fun _ => ν) fun w => g (d, w) :=
  (mean_bind _ _ _).trans (congrArg _ (funext fun _ => (mean_bind _ _ _).trans (congrArg _ (funext fun _ => mean_pure _ _))))
end

/-! ## Clashes -/

/-- The digests that the calls of a log gave or held. -/
def seen (L : Log S F) : Set S.Digest := {d | ∃ e ∈ L, gives e = some d ∨ e.1.holds = some d}
/-- The count of calls under fold and view in a log. -/
def count (L : Log S F) : ℕ := L.countP fun e => e.1.counts

theorem count_cons (e : Entry S F) (L : Log S F) : count (e :: L) = count L + e.1.counts.toNat := by
  simp only [count, List.countP_cons]; cases e.1.counts <;> simp
theorem encard_some (o : Option S.Digest) : {d | o = some d}.encard ≤ 1 :=
  Set.encard_le_one_iff.2 fun _ _ x y => Option.some.inj (x.symm.trans y)
theorem encard_seen : ∀ L : Log S F, (seen L).encard ≤ (2 * count L : ℕ)
  | [] => by simp [seen]
  | e :: L => by
    have ih := encard_seen L
    rw [count_cons]
    cases hc : e.1.counts
    · refine le_trans (Set.encard_le_encard fun d ⟨e', x, y⟩ => ?_) ih
      rcases List.mem_cons.1 x with rfl | x
      · obtain ⟨_ | _ | _ | _ | _, a⟩ := e' <;> simp_all [Call.counts, gives, Call.holds]
      · exact ⟨e', x, y⟩
    · calc (seen (e :: L)).encard ≤ (seen L ∪ ({d | gives e = some d} ∪ {d | e.1.holds = some d})).encard :=
            Set.encard_le_encard fun d ⟨e', x, y⟩ => by
              rcases List.mem_cons.1 x with rfl | x
              · exact .inr y
              · exact .inl ⟨e', x, y⟩
        _ ≤ (2 * count L : ℕ) + (1 + 1) := (Set.encard_union_le _ _).trans
            (add_le_add ih ((Set.encard_union_le _ _).trans (add_le_add (encard_some _) (encard_some _))))
        _ = _ := by simp only [Bool.toNat_true]; norm_cast

theorem mean_gives {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {η : ℝ≥0∞} (hD : ∀ d, D d ≤ η)
    (B : Set S.Digest) (t : ℕ) (hB : B.encard ≤ t) (c : Call S F) :
    mean (answers D ν O c) (fun a => ind (∃ d, gives ⟨c, a⟩ = some d ∧ d ∈ B)) ≤ c.counts.toNat * (t * η) := by
  rcases c with y | ⟨l, h, v⟩ | ⟨h, x⟩ | u | z
  · refine (mean_first D ν O y _).le.trans ?_
    simpa [gives, Call.counts] using mean_ind_mem_le D hD B t hB
  · refine (mean_level D ν O l h v _).le.trans ?_
    simpa [gives, Call.counts] using mean_ind_mem_le D hD B t hB
  all_goals simp [gives]

theorem clashes : Clashes := by
  intro S F α D ν O η hD P Q hP
  rw [chance_eq]
  refine (mean_le_budget (Ψ := fun m u => ind (Clash u.1) + (m * (2 * count u.1 + m) : ℕ) * η) (φ := fun u => ind (Clash u.1))
    agree_host ?_ (fun _ _ _ => le_self_add) hP agree_start).trans ?_
  · rintro c ⟨L, T⟩ m hu
    have grow : ((c.counts.toNat * (2 * count L) : ℕ) : ℝ≥0∞) * η + (m * (2 * (count L + c.counts.toNat) + m) : ℕ) * η ≤
        ((m + c.counts.toNat) * (2 * count L + (m + c.counts.toNat)) : ℕ) * η := by
      rw [← add_mul, ← Nat.cast_add]
      gcongr
      cases c.counts <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> nlinarith
    rcases e : T c with _ | a
    · rw [mean_host_none e fun u => ind (Clash u.1) + (m * (2 * count u.1 + m) : ℕ) * η]
      simp only [count_cons, mean_add_const]
      refine le_trans ?_ (add_le_add le_rfl grow)
      rw [← add_assoc]
      gcongr
      refine le_trans (mean_mono _ fun a _ => (ind_mono ?_).trans
        (ind_or_le (Clash L) (∃ d, gives ⟨c, a⟩ = some d ∧ d ∈ seen L))) ?_
      · rintro ⟨A, e', d, x, y, z⟩
        rcases enters_cons x with x | ⟨rfl, rfl, -⟩
        · exact .inl ⟨A, e', d, x, y, z⟩
        · exact .inr ⟨d, y, z⟩
      · rw [mean_add, mean_const, Nat.cast_mul, mul_assoc]
        gcongr
        exact mean_gives hD _ _ (encard_seen L) c
    · rw [mean_host_some e fun u => ind (Clash u.1) + (m * (2 * count u.1 + m) : ℕ) * η]
      simp only [count_cons]
      refine add_le_add (ind_mono ?_) (le_add_self.trans grow)
      rintro ⟨A, e', d, x, y, z⟩
      rcases enters_cons x with x | ⟨-, -, n⟩
      · exact ⟨A, e', d, x, y, z⟩
      · exact absurd n (hu.not_new e)
  · rw [ind_neg (by rintro ⟨A, e, d, x, -⟩; simpa using x.1)]
    simp [count, sq]

end Pingo.Folding
