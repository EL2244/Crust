import Common.Hops.Statement.LastCall
import Common.Hops.Proof.LawVal
import Quantum.Proof.BaseTop
import Quantum.Proof.BaseLaw
/-! # Routines that end by adding pass through layers -/
noncomputable section
namespace Common.Hop.Last
open Classical Function Quantum
variable {Q Q' Q'' Z Z' T' G : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type}
  [AddCommGroup G] {n : ℕ}
theorem ends_add {o : Q → Bool} {enc : (x : Q) → R x → G} {x : Q} {k : R x → Prog Q R G} (h : o x) (l : 1 ≤ n) (b : G)
    (e : ∀ r, k r = .ret (b + enc x r)) : Ends o enc (.ask x k) n := by
  refine ⟨h, ?_⟩
  split_ifs with c
  · exact ⟨b, e⟩
  · exact ⟨by omega, fun r => by rw [e]; trivial⟩
theorem ends_mark {o o₂ : Q → Bool} {enc : (x : Q) → R x → G} {p : Prog Q R G} (h : Ends o enc p n) (i : ∀ x, o x → o₂ x) :
    Ends o₂ enc p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact h
  | ask x k ih =>
    refine ⟨i x h.1, ?_⟩
    have := h.2
    split_ifs at this ⊢ with c
    exacts [this, ⟨this.1, fun r => ih r (this.2 r)⟩]
theorem ends_mono {o : Q → Bool} {enc : (x : Q) → R x → G} {p : Prog Q R G} {m : ℕ} (h : Ends o enc p n) (l : n ≤ m) :
    Ends o enc p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact h
  | ask x k ih =>
    have := h.2
    split_ifs at this with c
    · obtain ⟨b, e⟩ := this; exact ends_add h.1 (by omega) b e
    · exact ⟨h.1, (if_neg (by omega)).mpr ⟨by omega, fun r => ih r (this.2 r) (by omega)⟩⟩
/-- Any m calls may come first. -/
theorem ends_bind {β : Type} {o : Q → Bool} {enc : (x : Q) → R x → G} {p : Prog Q R β} {f : β → Prog Q R G} {m : ℕ}
    (h : Law.Plain o p m) (l : 1 ≤ n) (h' : ∀ b, Ends o enc (f b) n) : Ends o enc (p >>= f) (m + n) := by
  show Ends o enc (p.bind f) _
  induction p generalizing m with
  | ret a => exact ends_mono (h' a) (Nat.le_add_left ..)
  | draw p k ih => exact h
  | ask x k ih =>
    have := h.2.1
    exact ⟨h.1, (if_neg (by omega)).mpr ⟨by omega, fun r => ends_mono (ih r (h.2.2 r)) (by omega)⟩⟩
variable {enc' : (y : Q') → R' y → G} {enc'' : (y : Q'') → R'' y → G} {side : (z : Z) → V z → G} {side' : (z : Z') → V' z → G}
theorem ends_right {a : Q'' → Bool} {p : Prog (Q'' ⊕ Z') (Two R'' V') G} (h : Ends (Sum.elim a fun _ => true) (codes enc'' side') p n) :
    Ends (Sum.elim a fun _ => true) (codes enc'' (codes side side')) (right (V₀ := V) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact h
  | ask x k ih =>
    have := h.2
    rcases x with y | z <;> refine ⟨h.1, ?_⟩ <;> split_ifs at this ⊢ with c
    · exact this.imp fun b e r => (congrArg right (e r)).trans rfl
    · exact ⟨this.1, fun r => ih r (this.2 r)⟩
    · exact this.imp fun b e r => (congrArg right (e r)).trans rfl
    · exact ⟨this.1, fun r => ih r (this.2 r)⟩
theorem ends_side {ans' : T' → (y : Q') → Prog (Q'' ⊕ Z') (Two R'' V') (R' y)} {t : T'} {p : Prog (Q' ⊕ Z) (Two R' V) G}
    (h : Ends (onSide fun _ => true) (codes enc' side) p n) :
    Ends (onSide fun _ => true) (codes enc'' (codes side side')) (p.via (readsBoth ans' t)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact h
  | ask x k ih =>
    rcases x with y | z
    · exact absurd h.1 (by simp)
    have := h.2
    refine ⟨rfl, ?_⟩
    split_ifs at this ⊢ with c
    · exact this.imp fun b e r => (congrArg (Prog.via _) (e r)).trans rfl
    · exact ⟨this.1, fun r => ih r (this.2 r)⟩
theorem ends_none {a : Q'' → Bool} {p : Prog (Q'' ⊕ Z') (Two R'' V') G} (h : Ends (onSide fun _ => true) (codes enc'' side') p n) :
    Ends (Sum.elim a fun _ => true) (codes enc'' side') p n := ends_mark h fun | .inl _, h => nomatch h | .inr _, _ => rfl
omit [AddCommGroup G] in
theorem forward {x : Q} {y : Q'} {enc : R x → G} {m : R' y → R x} (e : ∀ r, enc (m r) = enc' y r)
    (ans' : T' → (y : Q') → Prog (Q'' ⊕ Z') (Two R'' V') (R' y)) (t : T') :
    enc <$> (Prog.ask (R := Two R' V) (.inl y) fun r => .ret (m r)).via (readsBoth ans' t) = right (enc' y <$> ans' t y) := by
  rw [right_map]
  exact (Law.bind_assoc ..).trans (congrArg _ (funext fun r => congrArg Prog.ret (e r)))
theorem lasts (u : UnrollLast) : Lasts := by
  refine ⟨fun Q Q' Z T G R R' V _ o o' enc enc' side ans j l s => ⟨fun t x hx => ?_, fun Q'' Z' T' R'' V' o'' enc'' side' ans' =>
    ⟨fun a t x hx => ?_, fun a t x hx => ?_⟩⟩, ?_⟩
  · rcases s t x hx with ⟨y, m, hy, e, c⟩ | h
    · rw [e]; exact ends_add (x := Sum.inl y) hy l 0 fun r => congrArg Prog.ret ((c r).trans (zero_add _).symm)
    · exact ends_none h
  · rcases s t.1 x hx with ⟨y, m, hy, e, c⟩ | h
    · simp only [e, forward c]; exact ends_right (a t.2 y hy)
    · rw [← via_map]; exact ends_none (ends_side h)
  · rcases s t.1 x hx with ⟨y, m, hy, e, c⟩ | h
    · rcases a t.2 y hy with ⟨y', m', hy', e', c'⟩ | h'
      · refine .inl ⟨y', m ∘ m', hy', ?_, fun r => (c _).trans (c' r)⟩
        simp only [e, Prog.via, readsBoth, e']; rfl
      · refine .inr ?_
        simp only [e, forward c]; exact ends_right (a := fun _ => false) h'
    · exact .inr (by rw [← via_map]; exact ends_side h)
  intro I Q α I' Q' α' T R R' L o o' data ans c fits i A enc enc' side j q d h rd ad l inj us W mark
  have m : W.Meets (fun _ => false) (Ends mark (codes enc' side) · j) q d 0 :=
    wrap_meets (L.wrap fits ans data i) us fun f s ⟨x, hx, e⟩ => by
      have : Prod.fst <$> f.serve L.host s = enc x <$> ans (data s) x := by
        subst e
        show Prod.fst <$> (L.host x s).bind _ = _
        rw [rd.host s x hx]; exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
      exact this ▸ ad (data s) x hx
  obtain ⟨B, e, h1, h2, h3, h4⟩ := u _ _ _ _ W mark _ j q d 0 (codes enc' side) l inj m.1 m.2
  refine ⟨B, e, ⟨h1, h2⟩, h3 (), h4 (), fun ν K => ?_⟩
  have same (g : (y : Q' ⊕ L.Z) → Two R' L.V y) : fixed g (B.shadow () >>= K) = fixed g (W.shadow () >>= K) :=
    (fixed_bind ..).trans (.trans (congrArg (PMF.bind · _) ((fixed_eq_lawWith g _).trans (.trans
      (congrArg (PMF.map _) (h4 () _ _ _ fun y _ _ => ⟨g y, rfl⟩)) (fixed_eq_lawWith g _).symm))) (fixed_bind ..).symm)
  have le (p p' : Prog _ (Two R' L.V) Bool) (e : ∀ g, fixed g p = fixed g p') :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [e, one_mul, add_zero]; exact le_self_add
  exact le_antisymm (le _ _ same) (le _ _ fun g => (same g).symm)
end Common.Hop.Last
