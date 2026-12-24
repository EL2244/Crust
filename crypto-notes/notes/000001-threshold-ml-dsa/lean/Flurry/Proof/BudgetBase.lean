import Flurry.Statement.Budget
/-! # The budget machine: sums over lists and sets, and the invariant that each move keeps -/
namespace Flurry
open Finset Function

theorem sum_le_list {α : Type} (f : α → ℕ) (l : List α) : ∀ F : Finset α, (∀ x ∈ F, x ∈ l) → ∑ x ∈ F, f x ≤ (l.map f).sum := by
  classical
  induction l with
  | nil => intro F h; rw [eq_empty_of_forall_notMem (s := F) fun x hx => by simpa using h x hx]; simp
  | cons a l ih =>
    intro F h
    have h1 := ih (F.erase a) fun x hx => (List.mem_cons.1 (h x (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
    by_cases ha : a ∈ F
    · rw [← add_sum_erase _ _ ha]; simpa using h1
    · rw [erase_eq_of_notMem ha] at h1; simp only [List.map_cons, List.sum_cons]; omega
theorem charge_pos {e : ℕ} (he : 0 < e) (h : ℕ) : 0 < charge e (h + 1) :=
  Nat.div_pos (by omega) (by positivity)
theorem le_charge (e h : ℕ) : e ≤ charge e (h + 1) * (h + 1) ^ 2 := by
  have h0 : 0 < (h + 1) ^ 2 := by positivity
  have := Nat.lt_div_mul_add (a := e + (h + 1) ^ 2 - 1) h0
  unfold charge; omega
theorem charge_mono {e e' : ℕ} (l : e ≤ e') (h : ℕ) : charge e h ≤ charge e' h := Nat.div_le_div_right (by omega)
/-- Costs `c` and refunds `f`, at most one refund for each key, fit the reserves `r`. -/
theorem refunds_le {K X : Type} [DecidableEq K] (r c : K → ℕ) (key : X → K) (f : X → ℕ) (hc : ∀ k, c k ≤ r k) (l : List X)
    (hl : (l.map key).Nodup) (hf : ∀ x ∈ l, c (key x) + f x ≤ r (key x)) :
    ∀ U : Finset K, (∀ x ∈ l, key x ∈ U) → ∑ k ∈ U, c k + (l.map f).sum ≤ ∑ k ∈ U, r k := by
  induction l with
  | nil => intro U _; simpa using sum_le_sum fun k _ => hc k
  | cons a l ih =>
    intro U hU
    rw [List.map_cons, List.nodup_cons] at hl
    have h1 := ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (U.erase (key a)) fun x hx =>
      mem_erase.2 ⟨fun e => hl.1 (e ▸ List.mem_map_of_mem hx), hU x (List.mem_cons_of_mem _ hx)⟩
    have h2 := hf a List.mem_cons_self
    rw [← add_sum_erase _ c (hU a List.mem_cons_self), ← add_sum_erase _ r (hU a List.mem_cons_self)]
    simp only [List.map_cons, List.sum_cons]; omega
variable {n : ℕ}
theorem less_le {t : ℕ} {C : Finset (Fin n)} (hC : #C < t) (J : Finset (Fin n)) (γ : Fin n → ℕ) :
    less t J γ ≤ ∑ j ∈ J \ C, γ j := by
  have h1 : ∑ j ∈ J ∩ C, γ j ≤ (J.powerset.filter (#· < t)).sup fun K => ∑ j ∈ K, γ j :=
    le_sup (f := fun K => ∑ j ∈ K, γ j) (mem_filter.2 ⟨mem_powerset.2 inter_subset_left,
      (card_le_card inter_subset_right).trans_lt hC⟩)
  have h2 := sum_inter_add_sum_sdiff J C γ
  unfold less; omega
theorem gain_le {t : ℕ} {C : Finset (Fin n)} (hC : #C < t) {i : Fin n} (hi : i ∉ C) (J : Finset (Fin n)) (γ : Fin n → ℕ) :
    gain t i J γ ≤ ∑ j ∈ J \ C, γ j := by
  have h1 := less_le hC (J.erase i) γ
  unfold gain
  split_ifs with h
  · rw [← add_sum_erase _ _ (mem_sdiff.2 ⟨h, hi⟩), ← erase_sdiff_comm]; omega
  · rw [erase_eq_of_notMem h] at h1 ⊢; omega

namespace Budget
variable {I V : Type} (B : Board n I) (X : Finset (Fin n)) (s : State n I V)
abbrev all : Rule → Bool := fun _ => true
/-- An amount of party `i` counts if `i` lies outside `X`. -/
def out (i : Fin n) (a : ℕ) : ℕ := if i ∈ X then 0 else a
theorem out_le (i : Fin n) (a : ℕ) : out X i a ≤ a := by unfold out; split_ifs <;> omega
theorem out_eq {X : Finset (Fin n)} {i : Fin n} (h : i ∉ X) (a : ℕ) : out X i a = a := if_neg h
theorem out_add (i : Fin n) (a b : ℕ) : out X i (a + b) = out X i a + out X i b := by unfold out; split_ifs <;> omega
theorem out_sub {a b : ℕ} (h : b ≤ a) (i : Fin n) : out X i (a - b) + out X i b = out X i a := by
  unfold out; split_ifs <;> omega
/-- An invitation can still be taken: it is not yet drawn, or a process holds it. -/
def State.Live (nu : V) : Prop := nu ∉ s.invited ∨ ∃ p a, s.procs p = some a ∧ a.nu = some nu
open Classical in
/-- The gifts to invitations that can still be taken. -/
noncomputable def State.owed (s : State n I V) (X : Finset (Fin n)) : ℕ :=
  (s.gifts.map fun g => if s.Live g.2.2.1 then out X g.1 g.2.2.2 else 0).sum
/-- The reserves, the refunds and the first budgets of the parties outside `X`. -/
def State.paid (s : State n I V) (B : Board n I) (X : Finset (Fin n)) : ℕ :=
  (s.bound.map fun b => out X b.1 (cost B all b.2 B.E)).sum
def State.back (s : State n I V) (B : Board n I) (X : Finset (Fin n)) : ℕ :=
  (s.settled.map fun x => out X x.1 (cost B all x.2.1 B.E - cost B all x.2.1 x.2.2)).sum
def State.fund (s : State n I V) (B : Board n I) (X : Finset (Fin n)) : ℕ :=
  (s.opened.map fun i => out X i (initial B.T B.B #B.D)).sum
def Proc.worth (a : Proc n V) (X : Finset (Fin n)) : ℕ := out X a.i a.budget
def State.budget (s : State n I V) (X : Finset (Fin n)) (p : ℕ) : ℕ := (s.procs p).elim 0 (·.worth X)
structure Inv : Prop where
  party : ∀ p a, s.procs p = some a → a.i ∈ s.opened
  opened : s.opened.Nodup ∧ ∀ i ∈ s.opened, i ∈ B.D ∧ i ∉ B.C
  held : ∀ p a nu, s.procs p = some a → a.nu = some nu → nu ∈ s.invited
  uniq : ∀ p p' a a' nu, s.procs p = some a → s.procs p' = some a' → a.nu = some nu → a'.nu = some nu → p = p'
  budget : ∀ P : Finset ℕ, ∑ p ∈ P, s.budget X p + s.paid B X + s.owed X ≤ s.fund B X + s.back B X
  inside : ∀ b ∈ s.bound, B.S b.2 ⊆ B.D ∧ s.Whole B
  whole : ∀ p a, s.procs p = some a → a.checked → 0 < a.budget → s.Whole B
  gift : ∀ g ∈ s.gifts, 0 < g.2.2.2 → s.Whole B
  once : (s.settled.map fun x => (x.1, x.2.1)).Nodup ∧ ∀ x ∈ s.settled, (x.1, x.2.1) ∈ s.bound
variable {B X s} {s' : State n I V}
theorem owed_le (hg : s'.gifts = s.gifts) (h : ∀ nu, s'.Live nu → s.Live nu) : s'.owed X ≤ s.owed X := by
  unfold State.owed; rw [hg]
  refine List.sum_le_sum fun g _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h _ h1) h2, Nat.zero_le _, le_rfl]
/-- The budgets after a change at the number `p`. -/
theorem budgets_le {p : ℕ} {o : Option (Proc n V)} (hp : s'.procs = update s.procs p o) (P : Finset ℕ) :
    ∑ q ∈ P, s'.budget X q ≤ ∑ q ∈ P.erase p, s.budget X q + o.elim 0 (·.worth X) := by
  have h1 : ∑ q ∈ P.erase p, s'.budget X q = ∑ q ∈ P.erase p, s.budget X q :=
    sum_congr rfl fun q hq => by simp [State.budget, hp, update_of_ne (ne_of_mem_erase hq)]
  by_cases h : p ∈ P
  · rw [← add_sum_erase _ _ h, h1]; simp [State.budget, hp, add_comm]
  · rw [erase_eq_of_notMem h] at h1 ⊢; omega
theorem Inv.budget_at (h : Inv B X s) {p : ℕ} {a : Proc n V} (hp : s.procs p = some a) (P : Finset ℕ) :
    ∑ q ∈ P.erase p, s.budget X q + a.worth X + s.paid B X + s.owed X ≤ s.fund B X + s.back B X := by
  have := h.budget (insert p (P.erase p))
  rw [sum_insert (notMem_erase p P)] at this
  simp only [State.budget, hp, Option.elim_some] at this ⊢; omega
theorem at_update {p q : ℕ} {o : Option (Proc n V)} {a : Proc n V} {f : ℕ → Option (Proc n V)}
    (h : update f p o q = some a) : q = p ∧ o = some a ∨ q ≠ p ∧ f q = some a := by
  by_cases e : q = p
  · subst e; exact .inl ⟨rfl, by simpa using h⟩
  · exact .inr ⟨e, by simpa [update_of_ne e] using h⟩
/-- A change at `p` that keeps the party, keeps or clears the invitation, and opens and invites nothing. -/
theorem Inv.change (h : Inv B X s) {p : ℕ} {a a' : Proc n V} (hp : s.procs p = some a)
    (e : s'.procs = update s.procs p (some a')) (eo : s'.opened = s.opened) (ei : s'.invited = s.invited)
    (hi : a'.i = a.i) (hn : a'.nu = a.nu ∨ a'.nu = none)
    (hb : a'.worth X + s'.paid B X + s'.owed X + s.back B X ≤ a.worth X + s.paid B X + s.owed X + s'.back B X)
    (hin : ∀ b ∈ s'.bound, B.S b.2 ⊆ B.D ∧ s.Whole B)
    (hw : a'.checked → 0 < a'.budget → s.Whole B) (hg : ∀ g ∈ s'.gifts, 0 < g.2.2.2 → s.Whole B)
    (ho : (s'.settled.map fun x => (x.1, x.2.1)).Nodup ∧ ∀ x ∈ s'.settled, (x.1, x.2.1) ∈ s'.bound) : Inv B X s' := by
  have nu' : ∀ nu, a'.nu = some nu → a.nu = some nu := fun nu x => by rcases hn with y | y <;> simp_all
  have W : s.Whole B → s'.Whole B := fun w => by simpa [State.Whole, eo] using w
  refine ⟨fun q b hq => ?_, eo ▸ h.opened, fun q b nu hq hb => ?_, fun q q' b b' nu hq hq' x x' => ?_, fun P => ?_,
    fun b m => ⟨(hin b m).1, W (hin b m).2⟩, fun q b hq c r => W ?_, fun g m r => W (hg g m r), ho⟩
  · rw [e] at hq; rw [eo]
    rcases at_update hq with ⟨_, x⟩ | ⟨_, x⟩
    · cases x; exact hi ▸ h.party p a hp
    · exact h.party q b x
  · rw [e] at hq; rw [ei]
    rcases at_update hq with ⟨_, x⟩ | ⟨_, x⟩
    · cases x; exact h.held p a nu hp (nu' nu hb)
    · exact h.held q b nu x hb
  · rw [e] at hq hq'
    rcases at_update hq with ⟨rfl, y⟩ | ⟨_, y⟩ <;> rcases at_update hq' with ⟨rfl, y'⟩ | ⟨_, y'⟩
    · rfl
    · cases y; exact h.uniq _ _ _ _ nu hp y' (nu' nu x) x'
    · cases y'; exact h.uniq _ _ _ _ nu y hp x (nu' nu x')
    · exact h.uniq _ _ _ _ nu y y' x x'
  · have := budgets_le (X := X) e P; have := h.budget_at hp P
    have : s'.fund B X = s.fund B X := by simp only [State.fund, eo]
    simp only [Option.elim_some] at *; omega
  · rw [e] at hq
    rcases at_update hq with ⟨_, x⟩ | ⟨_, x⟩
    · cases x; exact hw c r
    · exact h.whole q b x c r
/-- Such a change makes no invitation live that was not. -/
theorem live_change {p : ℕ} {a a' : Proc n V} (hp : s.procs p = some a) (e : s'.procs = update s.procs p (some a'))
    (ei : s'.invited = s.invited) (hn : a'.nu = a.nu ∨ a'.nu = none) (nu : V) : s'.Live nu → s.Live nu := by
  rintro (x | ⟨q, b, hq, x⟩)
  · exact .inl (ei ▸ x)
  · rw [e] at hq
    rcases at_update hq with ⟨_, y⟩ | ⟨_, y⟩
    · cases y; exact .inr ⟨p, a, hp, by rcases hn with z | z <;> simp_all⟩
    · exact .inr ⟨q, b, y, x⟩
end Budget
end Flurry
