import MoulinHelped.Adaptive.Counted.Unread
import MoulinHelped.Adaptive.Counted.Witness.Short
import MoulinMajority.Proof.AlgFit
/-! # Rules for steps that go on alike under trimmed replies -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Front
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Counted.Witness (mem_participants)
variable {G : Setup} {O Q α β : Type} {R : Q → Type} {t : Task G} {f : O → O} {S : α → α → Prop} {S' : β → β → Prop}

theorem cut_at {n : ℕ × ℕ} (x : Vals) {k : ℕ} (h₁ : k < n.1) (h₂ : k < n.2) : MoulinMajority.cut n x k = x k := Prod.ext (if_pos h₁) (if_pos h₂)
theorem head_at (x : Vals) {k : ℕ} (h : k < 2 ^ 22) : head x k = x k := cut_at x h h
theorem cut_head {n : ℕ × ℕ} (x : Vals) (h₁ : n.1 ≤ 2 ^ 22) (h₂ : n.2 ≤ 2 ^ 22) : MoulinMajority.cut n (head x) = MoulinMajority.cut n x := funext fun k =>
  Prod.ext (ite_congr rfl (fun _ => by rw [head_at x (by omega)]) fun _ => rfl) (ite_congr rfl (fun _ => by rw [head_at x (by omega)]) fun _ => rfl)
theorem skip_head (n : ℕ × ℕ) (x : Vals) : skip n (head x) = MoulinMajority.cut (2 ^ 22 - n.1, 2 ^ 22 - n.2) (skip n x) := funext fun _ =>
  Prod.ext (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl)
theorem heads_at {j : Party G} (h : j ∈ participants t) (l : Party G → Vals) : heads t l j = head (l j) := if_pos h
theorem cut_curve (n : ℕ × ℕ) (d : ℕ) (c : ℕ → Vals) (e : ℕ) : MoulinMajority.cut n (curve d c e) = curve d (fun k => MoulinMajority.cut n (c k)) e := by
  funext i
  simp only [curve, MoulinMajority.cut, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp

theorem Alike.bind {g g' : α → PartySteps G O Q R β} (hg : ∀ a a', S a a' → Alike t f S' (g a) (g' a')) :
    ∀ {p p' : PartySteps G O Q R α}, Alike t f S p p' → Alike t f S' (p >>= g) (p' >>= g')
  | .fail, _, _ => trivial
  | .done a, .done a', h => hg a a' h
  | .send .., .send .., h => ⟨h.1, fun r l => Alike.bind hg (h.2 r l)⟩
  | .ask .., _, ⟨_, rfl, h⟩ => ⟨_, rfl, fun y => Alike.bind hg (h y)⟩
  | .done _, .fail, h | .done _, .send .., h | .done _, .ask .., h | .send .., .done _, h | .send .., .fail, h | .send .., .ask .., h => h.elim
theorem Alike.map {g g' : α → β} {p p' : PartySteps G O Q R α} (h : Alike t f S p p') (hg : ∀ a a', S a a' → S' (g a) (g' a')) :
    Alike t f S' (g <$> p) (g' <$> p') := Alike.bind (g := fun a => .done (g a)) (g' := fun a => .done (g' a)) hg h
theorem alike_exchange {m m' : Outgoing G O} (h : ∀ o, m'.body (f o) = m.body o) (e : Akin m m' := by exact ⟨rfl, rfl⟩) :
    Alike t f (fun y y' => y' = (trimmed t y.1, heads t y.2)) (exchange m : PartySteps G O Q R _) (exchange m') := ⟨⟨e, h⟩, fun _ _ => rfl⟩
theorem alike_require {p p' : Prop} (h : p → p') : Alike t f (fun _ _ => p) (require p : PartySteps G O Q R _) (require p') := by
  unfold require; by_cases e : p
  · rw [if_pos e, if_pos (h e)]; exact e
  · rw [if_neg e]; trivial
theorem alike_listing (i : Party G) (s e : Finset (Party G)) {x x' : O → Vals} (h : ∀ o, x' (f o) = x o) (y : Step := .other) :
    Alike t f (fun l l' => l' = heads t l) (listing i s e x y : PartySteps G O Q R _) (listing i s e x' y) :=
  (alike_exchange fun o => by simp only [h]).map fun _ _ u => congrArg Prod.snd u
/-- Entries that fit still fit when they are cut, and the coefficients are cut with them. -/
theorem alike_fitted (hG : G.Fit) {s : Finset (Party G)} {ρ d : ℕ} (hs : s ⊆ G.members ρ) (hd : d + 1 ≤ #s) (n : ℕ × ℕ) {l l' : Party G → Vals}
    (h : ∀ j ∈ s, l' j = MoulinMajority.cut n (l j)) :
    Alike t f (fun c c' => ∀ k ≤ d, c' k = MoulinMajority.cut n (c k)) (fitted s d l : PartySteps G O Q R _) (fitted s d l') := by
  unfold fitted
  cases e : fit G.point s d l with
  | none => trivial
  | some c =>
    have u : ∀ j ∈ s, l' j = curve d (fun k => MoulinMajority.cut n (c k)) (G.point j) := fun j m => by rw [h j m, fit_spec e j m, cut_curve]
    obtain ⟨c', e'⟩ := fit_of_curve u
    rw [e']
    exact curve_unique ((hG.2 ρ).1.injOn.mono hs) (fun a _ => (hG.1 a).2) hd fun j m => (fit_spec e' j m).symm.trans (u j m)
/-- The form for a list of the session. -/
theorem alike_fitted_heads (hG : G.Fit) {s : Finset (Party G)} {ρ d : ℕ} (hs : s ⊆ G.members ρ) (hd : d + 1 ≤ #s) (ht : ∀ j ∈ s, j ∈ participants t) (l : Party G → Vals) :
    Alike t f (fun c c' => ∀ k ≤ d, c' k = head (c k)) (fitted s d l : PartySteps G O Q R _) (fitted s d (heads t l)) :=
  alike_fitted hG hs hd _ fun j m => heads_at (ht j m) l
theorem f_lt_threshold (hG : G.Fit) {ρ : ℕ} (h : (G.members ρ).Nonempty) : G.f ρ + 1 ≤ G.threshold ρ ∧ 2 * G.f ρ + 1 ≤ #(G.members ρ) :=
  have u := (hG.2 ρ).2.2.resolve_left h.ne_empty
  ⟨u.1.2, (le_max_right ..).trans u.2.1⟩
/-- A run has at least f + 1 parties. -/
theorem parties_many (hG : G.Fit) (ht : t.Ok) : t.f + 1 ≤ #t.parties := by
  have := (f_lt_threshold hG (ht.2.1.mono ht.1)).1
  cases t
  exacts [this.trans ((le_max_left ..).trans ht.2.2.1), this.trans ((le_max_left ..).trans ht.2.2.1.1), this.trans ht.2.2.1]
theorem alike_parties (hG : G.Fit) (ht : t.Ok) (l : Party G → Vals) :
    Alike t f (fun c c' => ∀ k ≤ t.f, c' k = head (c k)) (fitted t.parties t.f l : PartySteps G O Q R _) (fitted t.parties t.f (heads t l)) :=
  alike_fitted_heads hG ht.1 (parties_many hG ht) (fun _ m => mem_participants.2 (.inl m)) l
end MoulinHelped.Adaptive.Counted.Front
