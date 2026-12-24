import Model.AK.CcaA
/-! The key and the coins of the challenge are drawn first. -/
namespace E2E.AK.Cca
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {g g' : Dist (K.EK × K.DK)} {d d' : Dist Ky} {bad bad' : Option K.CT} {nk cm u t : Nat} {s : HS K} {q : OQ K} {p : Party}

theorem no_supp {α : Type} {x : α} (h : (Dist.zero : Dist α).Supp x) : False := by obtain ⟨w, h, _⟩ := h; cases h
def Src (u : Nat) (k : KS K) (p : Party) : Prop := k.1.keys p = none ∧ k.2 = none ∧ k.1.nk = u
theorem key_supp {k : KS K} {r} (h : (keyAt g nk u k p).Supp r) : r.1.1.cnt = k.1.cnt ∧ r.1.1.keys p = some r.2 ∧
    (∀ a, k.1.keys a ≠ none → r.1.1.keys a = k.1.keys a) ∧ ((r.1.2 = k.2 ∧ ¬ Src u k p) ∨ (Src u k p ∧ r.1.2 = some p ∧ g.Supp r.2)) := by
  have n : k.1.keys p = none → ∀ x a, k.1.keys a ≠ none → (newKey k.1 p x).keys a = k.1.keys a := fun e x a z => if_neg fun w : a = p => z (w ▸ e)
  unfold keyAt at h; split at h
  · rename_i x e; rw [supp_pure h]; exact ⟨rfl, e, fun _ _ => rfl, .inl ⟨rfl, fun z => by rw [z.1] at e; cases e⟩⟩
  · rename_i e
    split at h
    · exact (no_supp h).elim
    · split at h <;> obtain ⟨x, a, rfl⟩ := supp_map h
      · exact ⟨rfl, if_pos rfl, n e x, .inr ⟨⟨e, ‹_›⟩, rfl, a⟩⟩
      · exact ⟨rfl, if_pos rfl, n e x, .inl ⟨rfl, fun z => absurd z.2 ‹_›⟩⟩
theorem key_off {k : KS K} (h : ¬ Src u k p) : keyAt g nk u k p = keyAt g' nk u k p := by
  unfold keyAt; split
  · rfl
  · rename_i e; rw [if_neg fun z => h ⟨e, z⟩, if_neg fun z : k.2 = none ∧ _ => h ⟨e, z⟩]
theorem after_supp {y x r} (h : (after d bad cm t s y x q).Supp r) : r.2.k = y ∨ ∃ p, r.2.k = (bump y.1 p, y.2) := by
  cases q <;> dsimp only [after] at h
  case enc p =>
    split at h
    · exact (no_supp h).elim
    · obtain ⟨m, _, rfl⟩ := supp_map h; exact .inr ⟨p, rfl⟩
  case dec =>
    split at h
    · exact (no_supp h).elim
    · rw [supp_pure h]; exact .inl rfl
  all_goals rw [supp_pure h]; exact .inl rfl
theorem one_supp {r} (h : (one g d bad nk cm u t s q).Supp r) : (who q = none ∧ r.2.k = s.k) ∨
    ∃ p y, who q = some p ∧ (keyAt g nk u s.k p).Supp y ∧ (after d bad cm t s y.1 y.2 q).Supp r := by
  cases q
  case test => rw [supp_pure h]; exact .inl ⟨rfl, rfl⟩
  all_goals exact let ⟨y, a, b⟩ := supp_bind h; .inr ⟨_, y, rfl, a, b⟩
theorem one_test (h : who q = none) : one g d bad nk cm u t s q = one g' d' bad' nk cm u t s q := by cases q <;> first | rfl | cases h
theorem star_after {y x r} (h : (after d bad cm t s y x q).Supp r) : r.2.k.2 = y.2 := by
  rcases after_supp h with e | ⟨_, e⟩ <;> rw [e]
theorem plant_key (hg : g.mass = 1) (D) (hs : s.k.2 = none) :
    W (one g d bad nk cm u t) D s = g.E fun x => W (one (.pure x) d bad nk cm u t) D s := by
  have off : ∀ x (s : HS K) q, (∀ p, who q = some p → ¬ Src u s.k p) →
      Eqv (one (.pure x) d bad nk cm u t s q) (one g d bad nk cm u t s q) ∧ ∀ r, (one g d bad nk cm u t s q).Supp r → r.2.k.2 = s.k.2 :=
    fun x s q h => ⟨fun G => by
      cases e : who q with
      | none => rw [one_test e]
      | some p => rw [one_key e, one_key e, key_off (h p e)], fun r hr => by
      rcases one_supp hr with ⟨_, e⟩ | ⟨p, y, a, b, c⟩
      · rw [e]
      · rw [star_after c]; exact ((key_supp b).2.2.2.resolve_right fun z => h p a z.1).1⟩
  refine QK.plant_eq g hg (Pre := fun s => s.k.2 = none) (Post := fun s => s.k.2 ≠ none) (fun x s q h => ?_) (fun s q h => ?_) _ s hs _
  · have := off x s q fun _ _ z => h z.2.1
    exact ⟨this.1, fun r hr => by rw [this.2 r hr]; exact h⟩
  · by_cases c : ∃ p, who q = some p ∧ Src u s.k p
    · obtain ⟨p, a, b⟩ := c
      refine .inr ⟨fun G => ?_, fun x r hr => ?_⟩
      · simp only [E_bind, one_key a, keyAt, b.1, if_pos b.2]; split
        · simp [E_zero]
        · simp only [E_map, E_pure]
      · rcases one_supp hr with ⟨e, _⟩ | ⟨p', y, e, z, w⟩ <;> rw [a] at e <;> cases e
        rw [star_after w, ((key_supp z).2.2.2.resolve_left fun v => v.2 b).2.1]; nofun
    · have := fun x => off x s q fun p a b => c ⟨p, a, b⟩
      refine .inl ⟨fun x => (this x).1, fun r hr => ?_⟩
      rcases one_supp hr with ⟨_, e⟩ | ⟨p, y, a, b, z⟩
      · rw [e]; exact h
      · rw [(this y.2).2 r hr]; exact h
def Past (t : Nat) (k : KS K) : Prop := ∃ p, k.2 = some p ∧ t < k.1.cnt p
theorem past_key {k : KS K} {y} (h : Past t k) (b : (keyAt g nk u k p).Supp y) : Past t y.1 := by
  obtain ⟨a, c, e⟩ := h
  have := key_supp b
  exact ⟨a, (this.2.2.2.resolve_right fun z => by rw [z.1.2.1] at c; cases c).1.trans c, this.1 ▸ e⟩
theorem bump_le (k : RO.KSt K.toKem) (p a) : k.cnt a ≤ (bump k p).cnt a := by
  show _ ≤ upd _ _ _ _; unfold upd; split
  · rename_i z; rw [z]; omega
  · exact Nat.le_refl _
theorem past (D) (h : Past t s.k) : W (one g d bad nk cm u t) D s = W (one g d' bad' nk cm u t) D s := by
  refine QK.run_post (Post := fun s => Past t s.k) (fun s q h => ⟨fun G => ?_, fun r hr => ?_⟩) _ s h _
  · cases e : who q with
    | none => rw [one_test e]
    | some p =>
      rw [one_key e, one_key e]
      refine E_congr_supp fun y b => ?_
      obtain ⟨a, c, z⟩ := past_key h b
      have n : ∀ p, ¬ (y.1.2 = some p ∧ y.1.1.cnt p ≤ t) := fun p v => by rw [c] at v; cases v.1; omega
      cases q <;> dsimp only [after]
      · rw [if_neg fun v : _ ∧ _ => n _ ⟨v.1, Nat.le_of_eq v.2⟩, if_neg fun v : _ ∧ _ => n _ ⟨v.1, Nat.le_of_eq v.2⟩]
      · rw [if_neg fun v : _ ∧ _ ∧ _ => n _ ⟨v.1, v.2.1⟩, if_neg fun v : _ ∧ _ ∧ _ => n _ ⟨v.1, v.2.1⟩]
  · rcases one_supp hr with ⟨_, e⟩ | ⟨p, y, _, b, z⟩
    · rw [e]; exact h
    · obtain ⟨a, c, v⟩ := past_key h b
      rcases after_supp z with e | ⟨p', e⟩ <;> rw [e]
      · exact ⟨a, c, v⟩
      · exact ⟨a, c, Nat.lt_of_lt_of_le v (bump_le ..)⟩
theorem ar1 {a b p g n n' : Rat} (h : a ≤ b + p) (h' : p ≤ g) (e : n = n' + 1) : a + n' * g ≤ b + n * g := by subst e; grind
theorem plant_coins (c : Ky → K.CT) {γ : Rat} (hγ : 0 ≤ γ) (hc : ∀ ct, (unifT Ky).Pr (fun m => decide (c m = ct)) ≤ γ) (D) :
    ∀ n (s : HS K), Prog.Budget OQ.isUse D n → W (one g (unifT Ky) none nk cm u t) D s ≤
      (unifT Ky).E (fun m => W (one g (.pure m) (some (c m)) nk cm u t) D s) + n * γ := by
  have nn := fun n : Nat => SB.D.cast_nn n hγ
  induction D with
  | ret x => intro n s _; cases x; simp only [W_ret, E_zero, Rat.zero_add]; exact nn n
  | coin e f ih => intro n s h; simp only [W_coin]; rw [E_comm]; exact SB.D.E_le_add e (nn n) fun b hb => ih b n s (h b hb)
  | ask q f ih =>
    intro n s h
    simp only [W_ask]
    have a0 : ∀ r, nx (one g (unifT Ky) none nk cm u t) f r ≤
        (unifT Ky).E (fun m => nx (one g (.pure m) (some (c m)) nk cm u t) f r) + (n - q.isUse : Nat) * γ := fun r => by
      unfold nx; split
      · rw [PF.E_one PF.unifT_mass]; have := nn (n - q.isUse); grind
      · exact ih _ _ _ (h.2 _)
    have a := fun r => Rat.le_trans (a0 r) (Rat.add_le_add_left.2 (SB.D.cast_le (Nat.sub_le n q.isUse) hγ))
    cases e : who q with
    | none => cases q <;> cases e; simp only [one, E_pure]; exact a _
    | some p =>
      simp only [one_key e]; rw [E_comm]
      refine SB.D.E_le_add _ (nn n) fun y _ => ?_
      cases q <;> cases e <;> dsimp only [after]
      · simp only [E_pure]; exact a _
      · split
        · simp only [E_zero_dist, E_zero, Rat.zero_add]; exact nn n
        · split
          · rename_i z
            simp only [E_map, E_pure]
            refine SB.D.E_le_add _ (nn n) fun m _ => ?_
            have := nn n
            unfold nx; rw [past (d' := .pure m) (bad' := some (c m)) _ ⟨p, z.1, by simp [encH, bump, upd, z.2]⟩]; grind
          · simp only [E_map]; rw [E_comm]; exact SB.D.E_le_add _ (nn n) fun m _ => a _
      · rename_i ct
        rw [if_neg fun z => (nomatch z.2.2), E_pure]
        refine Rat.le_trans (a0 _) ?_
        suffices ∀ F F' : Ky → Rat, (∀ m, F m ≤ 1) → (∀ m, 0 ≤ F' m) → (∀ m, decide (c m = ct) = false → F m ≤ F' m) →
            (unifT Ky).E F + (n - 1 : Nat) * γ ≤ (unifT Ky).E F' + n * γ from
          this _ _ (fun _ => nx_le ..) (fun _ => E_nonneg _ fun _ => nx_nn ..) fun m z => by
            rw [if_neg fun v : _ ∧ _ ∧ some (c m) = some ct => of_decide_eq_false z (Option.some.inj v.2.2), E_pure]; exact Rat.le_refl
        intro F F' b1 b2 b3
        have h1 : 1 ≤ n := h.1
        have e1 : (n : Rat) = (n - 1 : Nat) + 1 := by rw [show (1 : Rat) = (1 : Nat) from rfl, ← Rat.natCast_add]; congr 1; omega
        exact ar1 (QK.E_le_off (d := unifT Ky) _ b1 b2 b3) (hc ct) e1
      · simp only [E_pure]; exact a _

end E2E.AK.Cca
