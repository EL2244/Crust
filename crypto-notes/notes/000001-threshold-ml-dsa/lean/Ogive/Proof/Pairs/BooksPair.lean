import Ogive.Proof.Pairs.BooksAsk
/-! # Books for two pairs: the prices of pairs of handles -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {ℓ : Trace slots Γ} {A : Mat} {s : Pair} {g : Table slots Γ} {facts : List (terms slots Γ A s).Fact}

def kindAt : Ora slots Γ → ℕ
  | .inr (.inr (.pool ..)) => 0 | .inr (.inl (.token ..)) => 1 | .inr (.inr (.gate ..)) => 2 | .inr (.inr (.link ..)) => 3 | .inr (.inr (.tag ..)) => 4
  | .inr (.inl (.stream ..)) => 5 | .inr (.inl (.across ..)) | .inr (.inl (.start ..)) | .inr (.inl (.key ..)) => 6 | .inr (.inl (.commit ..)) => 7
  | .inr (.inl (.shift ..)) => 8 | .inr (.inl (.begin ..)) => 9 | .inr (.inl (.chain ..)) => 10 | .inr (.inl (.shows ..)) => 11
  | .inr (.inl (.body ..)) => 12 | .inr (.inl (.slot ..)) => 13 | _ => 14
def kind : Hd slots Γ → ℕ
  | .key .. => 0 | .tok .. => 1 | .gate .. => 2 | .pad .. => 3 | .tag .. => 4 | .str .. => 5 | .under .. => 6 | .com .. => 7 | .shf .. => 8
  | .ch _ _ _ .first => 9 | .ch .. => 10 | .sho .. => 11 | .bod .. => 12 | .slo .. => 13
theorem kind_point (h : Hd slots Γ) (a : Vals slots Γ) : kindAt (h.point a) = kind h := by
  rcases h with _ | _ | _ | _ | _ | _ | ⟨_, _, _, _, _ | _ | _⟩ | _ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _ <;> rfl
/-- The chain value in a point. -/
def headOf : Ora slots Γ → Hash
  | .inr (.inl (.chain x ..)) | .inr (.inl (.shows x ..)) | .inr (.inl (.body x ..)) | .inr (.inl (.slot x ..)) => x | _ => 0
theorem Ctx.chains (c : Ctx ℓ A s g facts) {h h' : Hd slots Γ} {pid S d e pid' S' d' e'} (hf : ∀ a, headOf (h.point a) = chainAt a pid S d e)
    (hf' : ∀ a, headOf (h'.point a) = chainAt a pid' S' d' e') (inl : ∀ x, e = .inl x → e' = .inl x → ∀ a, h.point a ≠ h'.point a)
    (inr : ∀ x, e = .inr x → e' = .inr x → pid = pid' → S = S' → d = d' → ∀ a, h.point a ≠ h'.point a) {p : ℝ≥0∞} :
    (Terms.price facts fun a => (terms slots Γ A s).point h a = (terms slots Γ A s).point h' a) ≤ p + 1 / 2 ^ 512 := by
  have eq (a : Vals slots Γ) (k : h.point a = h'.point a) : chainAt a pid S d e = chainAt a pid' S' d' e' := by rw [← hf, ← hf', k]
  refine le_trans ?_ le_add_self
  rcases e with x | x <;> rcases e' with x' | x'
  · exact never fun a k => inl x rfl (congrArg _ (eq a k).symm) a k
  · exact (c.ch pid' S' d' x').fixed _ rfl x fun a k => (eq a k).symm
  · exact (c.ch pid S d x).fixed _ rfl x' fun a k => eq a k
  · by_cases k : Hd.ch pid' S' d' x' = .ch pid S d x
    · cases k; exact never (inr x rfl rfl rfl rfl rfl)
    · exact (c.ch pid S d x).value _ rfl (· (.ch pid' S' d' x')) (fun _ _ e => e _ k) fun a k => eq a k
theorem Ctx.unders (c : Ctx ℓ A s g facts) {pid : Hash} {S : Seats slots Γ} {l l' δ δ' x} (st : .mark (.seat pid S) ∈ ℓ) (u : S l ≠ Γ.u) (n : l ≠ l') :
    (Terms.price facts fun a => (terms slots Γ A s).point (.under pid S l δ x) a = (terms slots Γ A s).point (.under pid S l' δ' x) a) ≤ 1 / 2 ^ 256 := by
  refine (c.link st u).value _ (.inl rfl) (fun a => a (.str pid S (.link (S l'))) + δ' - δ) (fun a a' e => ?_) fun a e => ?_
  · rw [e _ (by simp [(seated_inj (seated c.sound st)).eq_iff, n.symm])]
  · exact eq_sub_of_add_eq (at_both (Sum.inl.inj (Sum.inr.inj e))).2
theorem pricePair : PricePair slots Γ A s := by
  intro g ℓ facts c h h' ne pr pr' op t t'
  have sd := c.sound
  by_cases k : kind h = kind h'
  swap
  · exact never fun a e => k (by rw [← kind_point h a, ← kind_point h' a]; exact congrArg kindAt e)
  have same (e : ∀ a, h.point a = h'.point a → h = h') {p : ℝ≥0∞} :
      (Terms.price facts fun a => (terms slots Γ A s).point h a = (terms slots Γ A s).point h' a) ≤ p := never fun a k => ne (e a k)
  rcases h with ⟨G, pid⟩ | ⟨pid, a, K, i⟩ | _ | _ | ⟨pid, a, K, i⟩ | ⟨pid, S, x⟩ | ⟨pid, S, l, δ, x⟩ | ⟨pid, S, p, a, K⟩ | ⟨pid, S, d, κ, n⟩ |
      ⟨pid, S, d, _ | ⟨x, n⟩ | ⟨e, f, n⟩⟩ | ⟨pid, S, d, e, n⟩ | ⟨pid, S, d, e, p, x⟩ | ⟨pid, S, d, e, n, p, x⟩ <;>
    rcases h' with ⟨G', pid'⟩ | ⟨pid', a', K', i'⟩ | _ | _ | ⟨pid', a', K', i'⟩ | ⟨pid', S', x'⟩ | ⟨pid', S', l', δ', x'⟩ | ⟨pid', S', p', a', K'⟩ |
      ⟨pid', S', d', κ', n'⟩ | ⟨pid', S', d', _ | ⟨x', n'⟩ | ⟨e', f', n'⟩⟩ | ⟨pid', S', d', e', n'⟩ | ⟨pid', S', d', e', p', x'⟩ |
      ⟨pid', S', d', e', n', p', x'⟩ <;> (try exact absurd k (by simp only [kind]; decide)) <;> clear k
  · exact same fun a e => by simpa [Hd.point] using e
  · exact same fun a e => by simpa [Hd.point] using e
  · exact same fun a e => by simpa [Hd.point] using e
  · exact same fun a e => by simpa [Hd.point] using e
  · refine Terms.price_le_of_zero (𝒯 := terms slots Γ A s) fun v fit e => ne ?_
    have e₁ : v (.tok pid a K i) = _ := fit _ t
    have e₂ : v (.tok pid' a' K' i') = _ := fit _ t'
    obtain ⟨rfl, e⟩ : i = i' ∧ v (.tok pid a K i) = v (.tok pid' a' K' i') := Keyed.tag.inj (Sum.inr.inj (Sum.inr.inj e))
    obtain ⟨rfl, rfl, rfl⟩ := token_eq sd pr.2 ((e₁.symm.trans (e.trans e₂)) ▸ pr'.2)
    rfl
  · refine same fun a e => ?_
    obtain ⟨-, rfl, -, rfl⟩ : _ ∧ pid = pid' ∧ _ ∧ x = x' := by simpa [Hd.point] using e
    rw [seat_eq sd pr pr']
  · by_cases tw : x = x'
    swap
    · exact never fun a e => tw (at_both (Sum.inl.inj (Sum.inr.inj e))).1
    subst tw
    obtain ⟨rfl, rfl⟩ := home_eq sd pr.2.1 pr'.2.1
    by_cases n : l = l'
    · subst n; exact same fun a e => by rw [add_left_cancel (at_both (Sum.inl.inj (Sum.inr.inj e))).2]
    refine le_trans ?_ le_self_add
    rw [if_pos (show Twin (.under pid S l δ x) (.under pid S l' δ' x) from rfl)]
    rcases op with u | u
    exacts [c.unders (home_seat sd pr.2.1) u n, Terms.price_symm.trans_le (c.unders (home_seat sd pr.2.1) u (Ne.symm n))]
  · refine same fun v e => ?_
    obtain ⟨rfl, rfl, rfl, e, -⟩ : pid = pid' ∧ a = a' ∧ K = K' ∧ S p = S' p' ∧ _ := by simpa [Hd.point] using e
    obtain rfl := seat_eq sd pr.2.1 pr'.2.1
    rw [seated_inj (seated sd pr.2.1) e]
  · refine same fun v e => ?_
    obtain ⟨-, rfl, rfl⟩ : _ ∧ d = d' ∧ n = n' := by simpa [Hd.point] using e
    obtain ⟨rfl, rfl⟩ := home_eq sd pr.1 pr'.1
    rw [known_eq sd pr.2 pr'.2]
  · refine same fun v e => ?_
    obtain ⟨rfl, -⟩ : d = d' ∧ _ := by simpa [Hd.point] using e
    obtain ⟨rfl, rfl⟩ := home_eq sd pr.1 pr'.1
    rfl
  · refine c.chains (e := .inl x) (e' := .inl x') (pid := pid) (S := S) (d := d) (pid' := pid') (S' := S') (d' := d') (fun _ => rfl) (fun _ => rfl)
      (fun y k k' a _ => ne ?_) nofun
    cases k; cases k'
    obtain ⟨rfl, rfl⟩ := link_eq sd pr.2.1 pr'.2.1
    obtain ⟨rfl, rfl⟩ := home_eq sd pr.1 pr'.1
    rfl
  · exact c.chains (e := .inl x) (e' := .inr e') (pid := pid) (S := S) (d := d) (fun _ => rfl) (fun _ => rfl) nofun nofun
  · exact c.chains (e := .inr e) (e' := .inl x') (pid' := pid') (S' := S') (d' := d') (fun _ => rfl) (fun _ => rfl) nofun nofun
  · refine c.chains (e := .inr e) (e' := .inr e') (fun _ => rfl) (fun _ => rfl) nofun fun y k k' k₁ k₂ k₃ a r => ne ?_
    cases k; cases k'; subst k₁ k₂ k₃
    obtain ⟨rfl, -⟩ : f = f' ∧ _ := by simpa [Hd.point] using r
    rw [step_eq sd pr.2.1 pr'.2.1]
  · refine c.chains (fun _ => rfl) (fun _ => rfl) (fun y k k' a _ => ne ?_) fun y k k' k₁ k₂ k₃ a r => ne ?_
    · subst k k'
      obtain ⟨rfl, rfl⟩ := link_eq sd pr.2.1 pr'.2.1
      obtain ⟨rfl, rfl⟩ := home_eq sd pr.1 pr'.1
      rfl
    · subst k k' k₁ k₂ k₃; rw [step_eq sd pr.2.1 pr'.2.1]
  · refine c.chains (e := .inr e) (e' := .inr e') (fun _ => rfl) (fun _ => rfl) nofun fun y k k' k₁ k₂ k₃ a r => ne ?_
    cases k; cases k'; subst k₁ k₂ k₃
    obtain ⟨r', rfl⟩ : S p = S p' ∧ x = x' := by simpa [Hd.point] using r
    rw [seated_inj (seated sd (home_seat sd pr.1)) r']
  · refine c.chains (fun _ => rfl) (fun _ => rfl) (fun y k k' a r => ne ?_) fun y k k' k₁ k₂ k₃ a r => ne ?_
    · subst k k'
      obtain ⟨rfl, rfl⟩ := link_eq sd pr.2.1 pr'.2.1
      obtain ⟨rfl, rfl⟩ := home_eq sd pr.1 pr'.1
      obtain ⟨r', rfl⟩ : S p = S p' ∧ x = x' := by simpa [Hd.point] using r
      rw [seated_inj (seated sd (home_seat sd pr.1)) r']
    · subst k k' k₁ k₂ k₃
      obtain rfl := step_eq sd pr.2.1 pr'.2.1
      obtain ⟨r', rfl⟩ : S p = S p' ∧ x = x' := by simpa [Hd.point] using r
      rw [seated_inj (seated sd (home_seat sd pr.1)) r']
end Ogive.Pairs.Sym.Ledger
