import Flurry.Proof.BudgetBase
/-! # The budget machine: each move keeps the invariant -/
namespace Flurry.Budget
open Finset Function
variable {n : ℕ} {I V : Type} {B : Board n I} {X : Finset (Fin n)} {s : State n I V}

theorem inv_start : Inv B X (.start : State n I V) := by
  refine ⟨?_, ?_, ?_, ?_, fun P => ?_, ?_, ?_, ?_, ?_⟩ <;> simp [State.start, State.budget, State.paid, State.owed]
theorem cost_pos (hE : 0 < B.E) (ct : I) : 0 < cost B all ct B.E := charge_pos hE _
/-- A new state at `p`, or none, with an invitation that is new if it has one. -/
theorem Inv.replace (h : Inv B X s) {s' : State n I V} {p : ℕ} {o : Option (Proc n V)}
    (e : s'.procs = update s.procs p o) (eg : s'.gifts = s.gifts) (eb : s'.bound = s.bound) (es : s'.settled = s.settled)
    (ho : s'.opened.Nodup ∧ ∀ i ∈ s'.opened, i ∈ B.D ∧ i ∉ B.C) (so : s.opened ⊆ s'.opened) (si : s.invited ⊆ s'.invited)
    (ha : ∀ a, o = some a → a.i ∈ s'.opened ∧ (a.checked → a.budget = 0) ∧
      ∀ nu, a.nu = some nu → nu ∈ s'.invited ∧ nu ∉ s.invited)
    (hr : o.elim 0 (·.worth X) + s.fund B X ≤ s'.fund B X) : Inv B X s' := by
  have W : s.Whole B → s'.Whole B := fun w j hj => so (w j hj)
  have ow : s'.owed X ≤ s.owed X := owed_le eg fun nu => by
    rintro (x | ⟨q, b, hq, x⟩)
    · exact .inl fun y => x (si y)
    · rw [e] at hq
      rcases at_update hq with ⟨_, y⟩ | ⟨_, y⟩
      · exact .inl ((ha b y).2.2 nu x).2
      · exact .inr ⟨q, b, y, x⟩
  refine ⟨fun q b hq => ?_, ho, fun q b nu hq hb => ?_, fun q q' b b' nu hq hq' x x' => ?_, fun P => ?_,
    fun b m => (h.inside b (eb ▸ m)).imp id W, fun q b hq c r => ?_, fun g m r => W (h.gift g (eg ▸ m) r), es ▸ eb ▸ h.once⟩
  · rw [e] at hq
    rcases at_update hq with ⟨_, x⟩ | ⟨_, x⟩
    exacts [(ha b x).1, so (h.party q b x)]
  · rw [e] at hq
    rcases at_update hq with ⟨_, x⟩ | ⟨_, x⟩
    exacts [((ha b x).2.2 nu hb).1, si (h.held q b nu x hb)]
  · rw [e] at hq hq'
    rcases at_update hq with ⟨rfl, y⟩ | ⟨_, y⟩ <;> rcases at_update hq' with ⟨rfl, y'⟩ | ⟨_, y'⟩
    · rfl
    · exact absurd (h.held _ _ nu y' x') ((ha b y).2.2 nu x).2
    · exact absurd (h.held _ _ nu y x) ((ha b' y').2.2 nu x').2
    · exact h.uniq _ _ _ _ nu y y' x x'
  · have := budgets_le (X := X) e P; have := h.budget (P.erase p)
    have : s'.paid B X = s.paid B X := by simp [State.paid, eb]
    have : s'.back B X = s.back B X := by simp [State.back, es]
    omega
  · rw [e] at hq
    rcases at_update hq with ⟨_, x⟩ | ⟨_, x⟩
    · have := (ha b x).2.1 c; omega
    · exact W (h.whole q b x c r)
/-- Take: the gifts to `nu` stop being owed, and they cover the entries of givers outside `X`. -/
theorem Inv.taken (h : Inv B X s) {p : ℕ} {a : Proc n V} {nu : V} (hp : s.procs p = some a) (hn : a.nu = some nu)
    {J : Finset (Fin n)} {γ : Fin n → ℕ} (hJ : ∀ j ∈ J \ X, (j, a.i, nu, γ j) ∈ s.gifts) (r : ℕ) :
    ∑ j ∈ J \ X, γ j + (s.put p { a with budget := r, nu := none }).owed X ≤ s.owed X := by
  classical
  set s' := s.put p { a with budget := r, nu := none }
  have dead : ¬ s'.Live nu := by
    rintro (x | ⟨q, b, hq, x⟩)
    · exact x (h.held p a nu hp hn)
    · rcases at_update hq with ⟨_, y⟩ | ⟨e, y⟩
      · cases y; cases x
      · exact e (h.uniq _ _ _ _ nu y hp x hn)
  have h1 := sum_le_list (fun g : Fin n × Fin n × V × ℕ => if g.2.2.1 = nu then out X g.1 g.2.2.2 else 0) s.gifts
    ((J \ X).image fun j => (j, a.i, nu, γ j)) (forall_mem_image.2 hJ)
  rw [sum_image fun _ _ _ _ e => (Prod.ext_iff.1 e).1] at h1
  simp only [if_true] at h1
  rw [sum_congr rfl fun j hj => out_eq (mem_sdiff.1 hj).2 (γ j)] at h1
  refine (Nat.add_le_add_right h1 _).trans ?_
  unfold State.owed
  rw [show s'.gifts = s.gifts from rfl, ← List.sum_map_add]
  refine List.sum_le_sum fun g _ => ?_
  by_cases e : g.2.2.1 = nu
  · rw [e, if_pos rfl, if_neg dead, if_pos (.inr ⟨p, a, hp, hn⟩)]; rfl
  · rw [if_neg e, zero_add]
    split_ifs with x y
    exacts [le_rfl, absurd (live_change (s' := s') (a' := { a with budget := r, nu := none }) hp rfl rfl (.inr rfl) _ x) y, Nat.zero_le _, le_rfl]
theorem Inv.step (hC : B.C ⊆ X) (hX : #X < B.T) (hE : 0 < B.E) (h : Inv B X s) (m : Move n I V) (ok : Ok B all s m) :
    Inv B X (next B all s m) := by
  cases m with
  | «open» p i =>
    obtain ⟨h1, h2, h3⟩ := ok
    refine h.replace (p := p) rfl rfl rfl rfl ⟨List.nodup_cons.2 ⟨h3 rfl, h.opened.1⟩, ?_⟩ (List.subset_cons_self ..)
      (fun _ x => x) ?_ ?_
    · simpa [next, State.put, h1, h2] using h.opened.2
    · rintro a ⟨⟩; simp [next]
    · simp [next, State.fund, Proc.worth]
  | enter p i nu =>
    refine h.replace (p := p) rfl rfl rfl rfl h.opened (fun _ x => x) (List.subset_cons_self ..) ?_
      (by simp [next, State.put, State.fund, Proc.worth, out])
    rintro a ⟨⟩; exact ⟨ok.1, fun _ => rfl, by rintro _ ⟨⟩; exact ⟨List.mem_cons_self, ok.2 rfl⟩⟩
  | drop p =>
    exact h.replace (p := p) (o := none) rfl rfl rfl rfl h.opened (fun _ x => x) (fun _ x => x) (by simp)
      (by simp [next, State.fund])
  | check p =>
    obtain ⟨a, hp, w⟩ := ok
    have hp : s.procs p = some a := hp
    simp only [next, hp, Option.elim_some]
    have := owed_le (X := X) (s := s) (s' := s.put p { a with checked := true }) rfl (live_change hp rfl rfl (.inl rfl))
    exact h.change hp rfl rfl rfl rfl (.inl rfl) (Nat.add_le_add_right (Nat.add_le_add_left this _) _) h.inside
      (fun _ _ => w rfl) h.gift h.once
  | reveal p ct =>
    obtain ⟨a, hp, c, -, d, -, r⟩ := ok
    have hp : s.procs p = some a := hp
    have r := r rfl
    simp only [next, hp, Option.elim_some]
    set s' : State n I V := { s.put p { a with budget := a.budget - cost B all ct B.E } with bound := (a.i, ct) :: s.bound }
    have := owed_le (X := X) (s := s) (s' := s') rfl (live_change hp rfl rfl (.inl rfl))
    have pd : s'.paid B X = out X a.i (cost B all ct B.E) + s.paid B X := by simp [s', State.paid]
    have bk : s'.back B X = s.back B X := rfl
    have := out_sub X r a.i
    have w := h.whole p a hp (c rfl) ((cost_pos hE ct).trans_le r)
    refine h.change hp rfl rfl rfl rfl (.inl rfl) (by simp only [Proc.worth]; omega)
      (List.forall_mem_cons.2 ⟨⟨d rfl, w⟩, h.inside⟩) (fun _ _ => w) h.gift
      ⟨h.once.1, fun x hx => List.mem_cons_of_mem _ (h.once.2 x hx)⟩
  | answer p ct e =>
    obtain ⟨a, hp, c, d⟩ := ok
    have hp : s.procs p = some a := hp
    simp only [next, hp, Option.elim_some]
    set s' : State n I V := { s.put p { a with budget := a.budget + (cost B all ct B.E - cost B all ct e) } with
      settled := (a.i, ct, e) :: s.settled }
    have := owed_le (X := X) (s := s) (s' := s') rfl (live_change hp rfl rfl (.inl rfl))
    have pd : s'.paid B X = s.paid B X := rfl
    have bk : s'.back B X = out X a.i (cost B all ct B.E - cost B all ct e) + s.back B X := by simp [s', State.back]
    have := out_add X a.i a.budget (cost B all ct B.E - cost B all ct e)
    refine h.change hp rfl rfl rfl rfl (.inl rfl) (by simp only [Proc.worth]; omega) h.inside (fun _ _ => (h.inside _ c).2)
      h.gift ⟨List.nodup_cons.2 ⟨fun m => ?_, h.once.1⟩, List.forall_mem_cons.2 ⟨c, h.once.2⟩⟩
    obtain ⟨x, hx, y⟩ := List.mem_map.1 m
    exact d rfl x hx y
  | give p j nu γ =>
    obtain ⟨a, hp, c, r⟩ := ok
    have hp : s.procs p = some a := hp
    have r := r rfl
    simp only [next, hp, Option.elim_some, if_true]
    set s₁ : State n I V := s.put p { a with budget := a.budget - γ }
    set s' : State n I V := { s₁ with gifts := (a.i, j, nu, γ) :: s.gifts }
    have := owed_le (X := X) (s := s) (s' := s₁) rfl (live_change hp rfl rfl (.inl rfl))
    have ow : s'.owed X ≤ out X a.i γ + s₁.owed X := by
      unfold State.owed; simp only [s', List.map_cons, List.sum_cons]
      exact Nat.add_le_add (by split_ifs <;> simp) le_rfl
    have pd : s'.paid B X = s.paid B X := rfl
    have bk : s'.back B X = s.back B X := rfl
    have := out_sub X r a.i
    refine h.change hp rfl rfl rfl rfl (.inl rfl) (by simp only [Proc.worth]; omega) h.inside
      (fun _ x => h.whole p a hp (c rfl) (by simp only at x; omega)) (fun g m x => ?_) h.once
    rcases List.mem_cons.1 m with rfl | m
    exacts [h.whole p a hp (c rfl) (x.trans_le r), h.gift g m x]
  | take p J γ =>
    obtain ⟨a, hp, nu, hn, hJ⟩ := ok
    have hp : s.procs p = some a := hp
    have hJ := hJ rfl
    simp only [next, hp, Option.elim_some, if_true]
    have g0 := gain_le ((card_le_card hC).trans_lt hX) (h.opened.2 _ (h.party p a hp)).2 J γ
    have g1 : out X a.i (gain B.T a.i J γ) ≤ ∑ j ∈ J \ X, γ j := by
      unfold out; split_ifs with c; exacts [Nat.zero_le _, gain_le hX c J γ]
    have g2 := h.taken hp hn (fun j hj => hJ j (sdiff_subset_sdiff subset_rfl hC hj)) (a.budget + gain B.T a.i J γ)
    have := out_add X a.i a.budget (gain B.T a.i J γ)
    refine h.change hp rfl rfl rfl rfl (.inr rfl) ?_ h.inside (fun c x => ?_) h.gift h.once
    · show out X a.i (a.budget + gain B.T a.i J γ) + s.paid B X + _ + _ ≤ out X a.i a.budget + _ + _ + s.back B X
      omega
    · by_cases r : 0 < a.budget
      · exact h.whole p a hp c r
      · obtain ⟨j, hj, x⟩ := exists_ne_zero_of_sum_ne_zero (s := J \ B.C) (f := γ) (by simp only at x; omega)
        exact h.gift _ (hJ j hj) (Nat.pos_of_ne_zero x)
theorem Reach.inv (hC : B.C ⊆ X) (hX : #X < B.T) (hE : 0 < B.E) (h : Reach B all s) : Inv B X s := by
  induction h with
  | start => exact inv_start
  | step m _ ok ih => exact ih.step hC hX hE m ok
end Flurry.Budget
