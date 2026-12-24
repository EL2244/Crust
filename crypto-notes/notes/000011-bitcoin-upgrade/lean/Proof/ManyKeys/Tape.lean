import Proof.ManyKeys.Plain
/-! Drawing the digests in advance: at each request whose digest nothing has read, it changes places with a drawn one. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V} (ω : K.Cells) (s : K.Past)

def TouchL (m : K.Msg) : Prop := Demanded s ∨ slotL s m ≠ none ∨
  Queried s (.hashL (ω.rl m) (K.bind .hashL ω.roots m)) ∨ ∃ b j, Queried s (.prfL (ω.seed K.seedL) b j)
def TouchF (p : K.KF) (m : K.Msg) : Prop :=
  Demanded s ∨ SlotF s p m ∨ Queried s (.hashF (ω.rf p m) p (K.bind .hashF ω.roots m))
/-- The same cells but for the digests. -/
def redo (dl : K.Msg → {d // K.Us d}) (df : K.KF → K.Msg → K.DF) (tl : Fin K.limit → {d // K.Us d}) (tf : K.KF → K.DF) :
    K.Cells := { ω with dl := dl, df := df, tl := tl, tf := tf }
def Base (x y : K.Cells) : Prop := ∃ dl df tl tf, y = x.redo dl df tl tf
def RelA (x y : K.Cells) : Prop :=
  Base x y ∧ (∀ m, x.TouchL s m → x.dl m = y.dl m) ∧ ∀ p m, x.TouchF s p m → x.df p m = y.df p m

def swap (c : K.Call) (x : K.Cells) : K.Cells :=
  match c with
  | .signL m => if h : count s < K.limit ∧ ¬ x.TouchL s m then
      x.redo (update x.dl m (x.tl ⟨_, h.1⟩)) x.df (update x.tl ⟨_, h.1⟩ (x.dl m)) x.tf else x
  | .signF p m => if (K.Live (.inr p) ∧ ¬ Used s p) ∧ ¬ x.TouchF s p m then
      x.redo x.dl (update x.df p (update (x.df p) m (x.tf p))) x.tl (update x.tf p (x.df p m)) else x
  | _ => x
def eff : K.Past → K.Cells → K.Cells
  | [], ω => ω
  | e :: s, ω => swap s e.1 (eff s ω)
/-- The answers when the digests are drawn in advance. -/
def ansT (c : K.Call) : K.Answer c := (swap s c (eff s ω)).ansN s c

variable {ω s}
theorem touchL_redo {a b c d m} : (ω.redo a b c d).TouchL s m ↔ ω.TouchL s m := Iff.rfl
theorem touchF_redo {a b c d p m} : (ω.redo a b c d).TouchF s p m ↔ ω.TouchF s p m := Iff.rfl
theorem swap_inv (c : K.Call) : Involutive (swap s c) := fun x => by
  cases c with
  | signL m =>
    by_cases h : count s < K.limit ∧ ¬ x.TouchL s m
    · simp only [swap, touchL_redo, dite_eq_left h]; simp [redo]
    · simp only [swap, dite_eq_right h]
  | signF p m =>
    by_cases h : (K.Live (.inr p) ∧ ¬ Used s p) ∧ ¬ x.TouchF s p m
    · simp only [swap, touchF_redo, ite_eq_left h]; simp [redo]
    · simp only [swap, ite_eq_right h]
  | _ => rfl
theorem eff_inj (s : K.Past) : Injective (eff s) := by
  induction s with
  | nil => exact injective_id
  | cons e s ih => exact (swap_inv e.1).injective.comp ih
theorem Base.rfl : Base ω ω := ⟨_, _, _, _, Eq.refl _⟩
theorem fresh (c : K.Call) (x : K.Cells) : RelA s x (swap s c x) := by
  have r : RelA s x x := ⟨.rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  cases c with
  | signL m =>
    simp only [swap]; split_ifs with h
    exacts [⟨⟨_, _, _, _, rfl⟩, fun m' t => (update_of_ne (by rintro rfl; exact h.2 t) ..).symm, fun _ _ _ => rfl⟩, r]
  | signF p m =>
    simp only [swap]; split_ifs with h
    swap; · exact r
    refine ⟨⟨_, _, _, _, rfl⟩, fun _ _ => rfl, fun p' m' t => ?_⟩
    by_cases e : p' = p
    · subst e; simp only [redo, update_self]; exact (update_of_ne (by rintro rfl; exact h.2 t) ..).symm
    · simp only [redo, update_of_ne e]
  | _ => exact r
theorem base_eff (ω : K.Cells) (s : K.Past) : Base ω (eff s ω) := by
  induction s with
  | nil => exact .rfl
  | cons e s ih =>
    obtain ⟨_, _, _, _, h⟩ := ih
    obtain ⟨_, _, _, _, k⟩ := (fresh (s := s) e.1 (eff s ω)).1
    exact ⟨_, _, _, _, k.trans (by rw [h]; rfl)⟩

theorem RelA.anti {e x y} (h : RelA (e :: s) x y) : RelA s x y :=
  ⟨h.1, fun m t => h.2.1 m (t.imp (dem_cons.2 ∘ .inr) <| .imp (fun a b => a (slotL_none b)) <|
    .imp (queried_cons.2 ∘ .inr) fun ⟨b, j, k⟩ => ⟨b, j, queried_cons.2 (.inr k)⟩),
   fun p m t => h.2.2 p m (t.imp (dem_cons.2 ∘ .inr) <| .imp .inl (queried_cons.2 ∘ .inr))⟩

theorem RelA.same {c a x y} (h : RelA (⟨c, a⟩ :: s) x y) : x.ansN s c = y.ansN s c := by
  obtain ⟨⟨dl, df, tl, tf, rfl⟩, hl, hf⟩ := h
  by_cases d : Demanded s
  · obtain rfl : x.dl = dl := funext fun m => hl m (.inl (dem_cons.2 (.inr d)))
    obtain rfl : x.df = df := funext₂ fun p m => hf p m (.inl (dem_cons.2 (.inr d)))
    simp only [ansN, ite_eq_left d]; rfl
  simp only [ansN, ite_eq_right d]
  cases c with
  | pub => rw [hidden_pub, hidden_pub]; rfl
  | demand => rfl
  | signL m =>
    rw [hidden_signL, hidden_signL]; split_ifs with k
    swap; · rfl
    obtain ⟨j, e⟩ := slotL_new (m := m) (a := a) k
    rw [hl m (.inr (.inl (by simp [e])))]; rfl
  | signF p m =>
    rw [hidden_signF, hidden_signF]; split_ifs with k
    swap; · rfl
    rw [hf p m (.inr (.inl (.inr ⟨rfl, k⟩)))]; rfl
  | query i =>
    cases i with
    | prfL z b j =>
      by_cases e : z = x.seed K.seedL
      · obtain rfl : x.dl = dl := funext fun m => hl m (.inr (.inr (.inr ⟨b, j, queried_cons.2 (.inl (e ▸ rfl))⟩)))
        rfl
      · exact (x.table_prfL_ne e).trans ((x.redo dl df tl tf).table_prfL_ne e).symm
    | hashL r b =>
      by_cases e : ∃ m, b = K.bind .hashL x.roots m
      · obtain ⟨m, rfl⟩ := e
        refine (x.hashL_eq r m).trans (.trans ?_ ((x.redo dl df tl tf).hashL_eq r m).symm)
        by_cases e : r = x.rl m
        · subst e
          exact (ite_eq_left rfl).trans (.trans (congrArg _ (hl m (.inr (.inr (.inl (queried_cons.2 (.inl rfl))))))) (ite_eq_left rfl).symm)
        · exact (ite_eq_right e).trans (ite_eq_right e).symm
      · exact (dite_eq_right e).trans (Eq.symm (a := (x.redo dl df tl tf).hashL r b) (dite_eq_right e))
    | hashF r p b =>
      by_cases e : ∃ m, b = K.bind .hashF x.roots m ∧ r = x.rf p m
      · obtain ⟨m, rfl, rfl⟩ := e
        exact (x.table_hashF p m).trans ((hf p m (.inr (.inr (queried_cons.2 (.inl rfl))))).trans
          ((x.redo dl df tl tf).table_hashF p m).symm)
      · exact (dite_eq_right e).trans (Eq.symm (a := (x.redo dl df tl tf).table (.hashF r p b)) (dite_eq_right e))
    | _ => rfl

theorem tl_eff (j : Fin K.limit) (h : count s ≤ j) : (eff s ω).tl j = ω.tl j := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [count_cons] at h
    rw [← ih (by omega)]
    obtain ⟨c, a⟩ := e
    cases c with
    | signL m =>
      simp only [eff, swap]; split_ifs
      swap; · rfl
      refine update_of_ne ?_ ..
      rintro rfl; simp at h
    | signF p m => simp only [eff, swap]; split_ifs <;> rfl
    | _ => rfl
theorem tf_eff (p : K.KF) (h : ¬ Used s p) : (eff s ω).tf p = ω.tf p := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [used_cons, not_or] at h
    rw [← ih h.2]
    obtain ⟨c, a⟩ := e
    cases c with
    | signL m => simp only [eff, swap]; split_ifs <;> rfl
    | signF p' m =>
      simp only [eff, swap]; split_ifs
      swap; · rfl
      simp only [redo]
      exact update_of_ne (by rintro rfl; exact h.1 ⟨_, rfl⟩) ..
    | _ => rfl
end Upgrade.ManyKeys.Key.Cells
