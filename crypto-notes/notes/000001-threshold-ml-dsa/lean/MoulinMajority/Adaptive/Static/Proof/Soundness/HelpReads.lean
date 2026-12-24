-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpReads`.
import MoulinMajority.Adaptive.Static.Proof.FlowBase
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
import MoulinMajority.Adaptive.Static.Proof.PostPlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup}

abbrev Stop.topOf (P : Plan) : Bool → ℕ := fun b => if b then P.kept else P.signs + P.masks
theorem Stop.outside_of_below {P : Plan} {x : Affine} (h : Below (Stop.topOf P) x) : P.Outside x := fun v v' e =>
  h v v' fun b k hk => e b k fun hc => by
    obtain ⟨rfl, h1, -⟩ := hc
    simp only [Stop.topOf, Bool.false_eq_true, if_false] at hk
    omega
theorem Stop.below_cell {n : Bool → ℕ} {b : Bool} {k : ℕ} (h : k < n b) : Below n (cell b k) := fun _ _ e => e b k h
theorem Stop.outside_zero (P : Plan) : P.Outside (0 : Affine) := fun _ _ _ => rfl
theorem Stop.outside_sub {P : Plan} {x y : Affine} (hx : P.Outside x) (hy : P.Outside y) : P.Outside (x - y) :=
  fun v v' e => by
    show x v' - y v' = x v - y v
    rw [hx v v' e, hy v v' e]
theorem Stop.mem_zipWith_of {α β γ : Type} {f : α → β → γ} : ∀ {l : List α} {l' : List β} {x : γ},
    x ∈ List.zipWith f l l' → ∃ a ∈ l, ∃ b ∈ l', x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', x, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self .., b, List.mem_cons_self .., rfl⟩
    · obtain ⟨a', ha, b', hb, rfl⟩ := Stop.mem_zipWith_of h
      exact ⟨a', List.mem_cons_of_mem _ ha, b', List.mem_cons_of_mem _ hb, rfl⟩
theorem Stop.assign_le (c : List (Relation Affine)) : ∀ (n : Bool → ℕ) (b : Bool), n b ≤ (assign c n).2 b := by
  induction c with
  | nil => intro n b; simp [assign]
  | cons x l ih =>
    intro n b
    simp only [assign]
    refine le_trans ?_ (ih _ b)
    split <;> omega
theorem Stop.assign_mem (c : List (Relation Affine)) : ∀ (n : Bool → ℕ) (m : Affine), m ∈ (assign c n).1 →
    m = 0 ∨ ∃ b k, m = cell b k ∧ k < (assign c n).2 b := by
  induction c with
  | nil => intro n m h; simp [assign] at h
  | cons x l ih =>
    intro n m h
    simp only [assign, List.mem_cons] at h
    rcases h with rfl | h
    · rcases e : x.mask with _ | b
      · exact .inl (by simp)
      · refine .inr ⟨b, n b, by simp, ?_⟩
        simp only [assign]
        refine lt_of_lt_of_le ?_ (Stop.assign_le l _ b)
        simp [e]
    · simpa [assign] using ih _ m h

theorem Stop.walk_reads {β : Type} {P : Plan} {last : β → Prop} (p : Program Affine β) :
    ∀ (n : Bool → ℕ) (s cl pr : ℕ) (seen : List OpenedRelation) (γ : List (Broadcast G)) y,
    p.Within (Stop.topOf P) last n s cl pr → P.Reads seen → walk p n seen γ = some y → P.Reads y.2.1 := by
  induction p with
  | done b =>
    intro n s cl pr seen γ y _ hs h
    simp only [walk, Option.some.injEq] at h
    subst h
    exact hs
  | fail => intro n s cl pr seen γ y _ _ h; cases γ <;> simp [walk] at h
  | step c k ih =>
    intro n s cl pr seen γ y hw hs h
    cases γ with
    | nil => simp [walk] at h
    | cons r γ =>
      simp only [walk] at h
      obtain ⟨-, -, -, -, hcur, hbel, hk⟩ := hw
      have hy : ((List.range c.length).map fun j => (r.sum j).1).length = c.length := by simp
      refine ih _ _ _ _ _ _ _ _ (hk _ hy) ?_ h
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hs e he
      · obtain ⟨he1, -⟩ := List.of_mem_zip he
        obtain ⟨x, hx, m, hm, he'⟩ := Stop.mem_zipWith_of he1
        rw [he']
        have hb := hbel x hx
        refine ⟨fun z hz => ⟨Stop.outside_of_below (hb.2 z hz).1, Stop.outside_of_below (hb.2 z hz).2⟩, ?_⟩
        refine Stop.outside_sub (Stop.outside_of_below hb.1) ?_
        rcases Stop.assign_mem c n m hm with rfl | ⟨b, kk, rfl, hkk⟩
        · exact Stop.outside_zero P
        · exact Stop.outside_of_below (Stop.below_cell (lt_of_lt_of_le hkk (hcur b)))
theorem Stop.reads_trace_help {P : Plan} {d : Transcript G} (hF : P.Fits d.task) {y} (h : P.trace d = some y) :
    P.Reads y.2.1 := by
  unfold Plan.trace at h
  split_ifs at h with h3
  refine Stop.walk_reads _ _ _ _ _ _ _ _ (hF.within (d.reply 3).sum (d.reply 3)) ?_ h
  intro e he
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨n, hn, rfl⟩ := he
  have hbel : Below (Stop.topOf P) (cell false n) := Stop.below_cell (by simp only [Stop.topOf, Bool.false_eq_true, if_false]; omega)
  refine ⟨fun z hz => ?_, Stop.outside_zero P⟩
  simp only [List.mem_singleton] at hz
  subst hz
  exact ⟨Stop.outside_of_below hbel, Stop.outside_of_below hbel⟩
end MoulinMajority.Adaptive
