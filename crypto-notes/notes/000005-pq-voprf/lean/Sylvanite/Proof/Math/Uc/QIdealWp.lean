import Sylvanite.Proof.Math.Uc.QIdealDefs
/-! What a call of the POPRF ideal world can do to the books, as a weakest precondition. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

/-- Every run of the program along the transitions ends in the postcondition. -/
def Comp.Wp {G : Type} {RG : G → Type} {A β : Type} (Tr : ∀ q, RG q → A → A → Prop) :
    Comp G RG β → A → (β → A → Prop) → Prop
  | .pure b, a, post => post b a
  | .query q k, a, post => ∀ r a', Tr q r a a' → Wp Tr (k r) a' post
  | .sample p k, a, post => ∀ b ∈ p.support, Wp Tr (k b) a post

namespace Comp.Wp
variable {G : Type} {RG : G → Type} {A β γ : Type} {Tr : ∀ q, RG q → A → A → Prop}

theorem bind_iff (c : Comp G RG β) (k : β → Comp G RG γ) (a : A) (post) :
    Wp Tr (c >>= k) a post ↔ Wp Tr c a fun b a' => Wp Tr (k b) a' post := by
  induction c generalizing a with
  | pure b => rfl
  | query q f ih => exact forall₃_congr fun r a' _ => ih r a'
  | sample p f ih => exact forall₂_congr fun b _ => ih b a

theorem map_iff (f : β → γ) (c : Comp G RG β) (a : A) (post) :
    Wp Tr (f <$> c) a post ↔ Wp Tr c a fun b a' => post (f b) a' := bind_iff ..

theorem pure_iff (b : β) (a : A) (post) : Wp Tr (.pure b) a post ↔ post b a := Iff.rfl
theorem pure_iff' (b : β) (a : A) (post) : Wp Tr (Pure.pure b) a post ↔ post b a := Iff.rfl
theorem coin_iff (p : PMF β) (a : A) (post) : Wp Tr (coin p) a post ↔ ∀ b ∈ p.support, post b a := Iff.rfl

theorem mono {c : Comp G RG β} {a : A} {p p' : β → A → Prop} (h : Wp Tr c a p)
    (hp : ∀ b a', p b a' → p' b a') : Wp Tr c a p' := by
  induction c generalizing a with
  | pure b => exact hp _ _ h
  | query q f ih => exact fun r a' t => ih r (h r a' t)
  | sample p f ih => exact fun b hb => ih b (h b hb)

theorem sound {σ : Type} {h : ∀ q, σ → PMF (RG q × σ)} (φ : σ → A)
    (hh : ∀ q s, ∀ o ∈ (h q s).support, Tr q o.1 (φ s) (φ o.2)) {c : Comp G RG β} {s post}
    (w : Wp Tr c (φ s) post) : ∀ o ∈ (c.run h s).support, post o.1 (φ o.2) := by
  induction c generalizing s with
  | pure b => intro o ho; simp at ho; subst ho; exact w
  | query q f ih =>
    intro o ho
    rw [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih x.1 (w _ _ (hh q s x hx)) o ho
  | sample p f ih =>
    intro o ho
    rw [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih x (w x hx) o ho
end Comp.Wp

theorem Comp.Leaves.under {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type} {p : α → Prop}
    {c : Comp Q R α} (hc : c.Leaves p) (h : ∀ q, σ → Comp Q' R' (R q × σ)) (s : σ) :
    (c.sim h s).Leaves fun o => p o.1 := by
  induction hc generalizing s with
  | pure a => exact .pure a
  | query _ ih => exact .bind _ fun o => ih _ _
  | sample _ ih => exact .sample fun b => ih b s

/-- An invariant of the handler's state. -/
theorem Comp.Leaves.inv {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type} (I : σ → Prop)
    {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hI : ∀ q s, I s → (h q s).Leaves fun o => I o.2)
    (c : Comp Q R α) {s : σ} (hs : I s) : (c.sim h s).Leaves fun o => I o.2 := by
  have hb : ∀ {β γ : Type} {p : β → Prop} {p' : γ → Prop} {c : Comp Q' R' β}, c.Leaves p →
      ∀ {k : β → Comp Q' R' γ}, (∀ b, p b → (k b).Leaves p') → (c >>= k).Leaves p' := by
    intro β γ p p' c hc k hk
    induction hc with
    | pure a => exact hk _ a
    | query _ ih => exact .query ih
    | sample _ ih => exact .sample ih
  induction c generalizing s with
  | pure a => exact .pure hs
  | query q k ih => exact hb (hI q s hs) fun o ho => ih _ ho
  | sample p k ih => exact .sample fun b => ih b hs

theorem Comp.Leaves.then {Q : Type} {R : Q → Type} {β γ : Type} {p : β → Prop} {p' : γ → Prop}
    {c : Comp Q R β} (hc : c.Leaves p) {k : β → Comp Q R γ} (hk : ∀ b, p b → (k b).Leaves p') :
    (c >>= k).Leaves p' := by
  induction hc with
  | pure a => exact hk _ a
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem Comp.Leaves.imp {Q : Type} {R : Q → Type} {β : Type} {p p' : β → Prop}
    {c : Comp Q R β} (hc : c.Leaves p) (h : ∀ b, p b → p' b) : c.Leaves p' := by
  induction hc with
  | pure a => exact .pure (h _ a)
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem Comp.Leaves.eval {Q : Type} {R : Q → Type} {β : Type} {p : β → Prop}
    {c : Comp Q R β} (hc : c.Leaves p) (H : ∀ q, R q) : ∀ o ∈ (c.eval H).support, p o := by
  induction hc with
  | pure a => simpa using a
  | query _ ih => exact ih _
  | sample _ ih => simpa using fun _ _ _ => ih _ _

theorem Comp.Leaves.true {Q : Type} {R : Q → Type} {β : Type} (c : Comp Q R β) :
    c.Leaves fun _ => True := by
  induction c with
  | pure a => exact .pure trivial
  | query _ _ ih => exact .query ih
  | sample _ _ ih => exact .sample ih

namespace Final.Uc.Wrap
open Model
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {β : Type}

/-- The book, the purchases and the guess flag. -/
abbrev Abs := Book × Final.Fn × Prop

/-- Purchases only grow and stay paid for under the book. -/
def Grow (S : Scheme Q R Leak) (b b' : Book) (f f' : Final.Fn) : Prop :=
  f.used ⊆ f'.used ∧ (S.Paid b f → S.Paid b' f')

def Move (S : Scheme Q R Leak) (M : Model Q R) : ∀ q : (M.E ⊕ Q) ⊕ Srv,
    SumR (SumR M.RE R) (Srv.Ans Leak) q → Abs → Abs → Prop
  | .inl _, _, a, a' => a'.1 = a.1 ∧ Grow S a.1 a.1 a.2.1 a'.2.1 ∧ (a'.2.2 ↔ a.2.2)
  | .inr q, r, a, a' => a'.1 = S.note a.1 q r ∧ Grow S a.1 a'.1 a.2.1 a'.2.1 ∧
      (a'.2.2 ↔ a.2.2 ∨ Guess (M := M) a.1 a'.2.1 (.inr q) r)

theorem Grow.refl (b f) : Grow S b b f f := ⟨List.Subset.refl _, id⟩
theorem Grow.trans {b b' b'' f f' f''} (h : Grow S b b' f f') (h' : Grow S b' b'' f' f'') :
    Grow S b b'' f f'' := ⟨List.Subset.trans h.1 h'.1, h'.2 ∘ h.2⟩
theorem Grow.book {b b' f} (h : ∀ i t, b.cnt i t ≤ b'.cnt i t) : Grow S b b' f f :=
  ⟨List.Subset.refl _, fun p i t => (p i t).trans (Nat.mul_le_mul_right _ (h i t))⟩

theorem grow_simStep (b : Book) (q) (s : X.σ × Final.Fn) :
    (S.simStepO X b q s).Leaves fun o => Grow S b b s.2 o.2.2 := by
  rw [Scheme.simStepO, wrap_eq]
  refine Leaves.map' (Leaves.inv (Grow S b b s.2) ?_ _ (.refl ..)) fun _ h => h
  rintro (q | p) f h
  · exact .map _ fun _ => h
  · simp only [wrapH, Scheme.limitedO]
    split_ifs with c1 c2
    · exact .map _ fun _ => h
    · refine .map _ fun _ => h.trans ⟨List.subset_cons_self _ _, fun hp i t => ?_⟩
      have := hp i t
      dsimp only
      rw [List.countP_cons]
      split_ifs with c
      · obtain ⟨rfl, rfl⟩ : p.1 = i ∧ p.2.1 = t := by simpa using c
        omega
      · exact this
    · exact .pure h

theorem grow_call (b : Book) (q : Srv) (s : X.σ × Final.Fn) :
    (S.idealCallO X b q s).Leaves fun o => Grow S b (S.note b q o.1) s.2 o.2.2 := by
  have up : ∀ {r f f'}, Grow S b b f f' → Grow S b (S.note b q r) f f' := fun h =>
    h.trans (.book (Scheme.note_le b q _).2.2)
  cases q with
  | corrupt i =>
    exact (grow_simStep (X := X) _ (.inr (.corrupt i)) s).imp fun _ h => (Grow.book (Scheme.note_le b (.corrupt i) none).2.2).trans h
  | eval i t req =>
    refine (grow_simStep b _ s).then fun o h => ?_
    split_ifs
    · exact .pure (up h)
    · exact (grow_simStep _ _ _).map' fun _ h' =>
        (h.trans (.book (b.answer_le (i, t, S.reqId req)).2.2)).trans h'
  | value i t x =>
    refine (grow_simStep b _ s).then fun o h => ?_
    split_ifs
    · exact .pure (up h)
    · exact .map _ fun _ => up h
  | check i t x y =>
    exact (grow_simStep b _ s).then fun o h => .bind _ fun _ =>
      (grow_simStep _ _ _).map' fun _ h' => up (h.trans h')
  | session i t xs shown =>
    refine (grow_simStep b _ s).then fun o h => ?_
    split_ifs
    · exact .pure (up h)
    · exact .map _ fun _ => up h
  | key src => exact (grow_simStep (X := X) b (.inr (.key src)) s).imp fun _ h => up h
  | upkeep i => exact (grow_simStep (X := X) b (.inr (.upkeep i)) s).imp fun _ h => up h
  | start i t xs => exact (grow_simStep (X := X) b (.inr (.start i t _)) s).imp fun _ h => up h
  | finish j r => exact (grow_simStep (X := X) b (.inr (.finish j r)) s).imp fun _ h => up h

abbrev abs (s : PSt X) : Abs := (s.1.1, s.1.2.2, s.2.2)

theorem tr_stepP (q) (s : PSt X) : (stepP (S := S) K X q s).Leaves fun o => Move S M q o.1 (abs s) (abs o.2) := by
  rcases q with q | q
  · exact (((grow_simStep s.1.1 (.inl q) s.1.2).map' (p := fun o => o.2.1 = s.1.1 ∧
      Grow S s.1.1 s.1.1 s.1.2.2 o.2.2.2) fun _ h => ⟨rfl, h⟩).under _ _).map'
      fun _ h => ⟨h.1, h.2, by simp [Guess]⟩
  · exact (((grow_call s.1.1 q s.1.2).map' (p := fun o => o.2.1 = S.note s.1.1 q o.1 ∧
      Grow S s.1.1 o.2.1 s.1.2.2 o.2.2.2) fun _ h => ⟨rfl, h⟩).under _ _).map'
      fun _ h => ⟨h.1, h.2, Iff.rfl⟩

theorem wp_sound {c : M.Adv Srv (Srv.Ans Leak) β} {s : PSt X} {post} (T : Triple → O)
    (w : c.Wp (Move S M) (abs s) post) :
    ∀ o ∈ ((c.sim (stepP (S := S) K X) s).eval T).support, post o.1 (abs o.2) := by
  rw [eval_sim]
  exact Wp.sound abs (fun q s => (tr_stepP q s).eval T) w

/-- The book is unchanged. -/
def Quiet (S : Scheme Q R Leak) (a a' : Abs) : Prop :=
  a'.1 = a.1 ∧ Grow S a.1 a.1 a.2.1 a'.2.1 ∧ (a'.2.2 ↔ a.2.2)

theorem Quiet.trans {a b c} (h : Quiet S a b) (h' : Quiet S b c) : Quiet S a c :=
  ⟨h'.1.trans h.1, h.2.1.trans (h.1 ▸ h'.2.1), h'.2.2.trans h.2.2⟩

theorem wp_hon {c : Comp Q R β} {p} (hc : c.Leaves p) {a} {post : β → Abs → Prop}
    (h : ∀ r a', p r → Quiet S a a' → post r a') :
    (alone (hon c) : M.Adv Srv (Srv.Ans Leak) β).Wp (Move S M) a post := by
  induction hc generalizing a with
  | pure x => exact h _ _ x ⟨rfl, .refl .., Iff.rfl⟩
  | query _ ih => exact fun r a' t => ih r fun r' a'' x y => h _ _ x (Quiet.trans t y)
  | sample _ ih => exact fun b _ => ih b h

/-- The guess flag stays up. -/
theorem wp_guess (c : M.Adv Srv (Srv.Ans Leak) β) {a : Abs} (h : a.2.2) :
    c.Wp (Move S M) a fun _ a' => a'.2.2 := by
  induction c generalizing a with
  | pure => exact h
  | query q k ih =>
    rcases q with q | q
    exacts [fun r a' t => ih r (t.2.2.2 h), fun r a' t => ih r (t.2.2.2 (.inl h))]
  | sample p k ih => exact fun b _ => ih b h

end Final.Uc.Wrap
end Sylvanite
