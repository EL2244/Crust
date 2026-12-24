import Model.SB.OpenC
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat}

theorem reveal_ok {α : Type} (l : List (KN K × Bytes)) (s : ISt K) (f : ISt K → KP K α)
    (h1 : ∀ x ∈ l, ∀ c b, c.kind = x.1.opens → (.key x.2 c, b) ∉ s.ro) (h2 : ∀ x ∈ l, ∀ e ∈ s.opened, ¬ (e.2 = x.2 ∧ e.1.opens = x.1.opens))
    (h3 : l.Pairwise fun x y => ¬ (x.2 = y.2 ∧ x.1.opens = y.1.opens)) :
    ISt.reveal l s f = f { s with opened := l.reverse ++ s.opened } := reveal_ok' l s f h1 h2 h3
section
variable {α : Type} {F : RS K → Rat} (hF : Fn F) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
include hF hΨ hB
theorem U_expose (H : Inv s g) {n : KN K} (hn : Carried s n) (f : ISt K → KP K α)
    (IH : ∀ s', Ext s g s' g 0 → Mild s s' → (s'.bytes n).isSome → U s' g k F ≤ IV nk cm (f s') k Ψ + B) :
    U s g k F ≤ IV nk cm (s.expose n f) k Ψ + B := U_expose' hF Ψ hΨ hB H hn f IH
theorem U_exposeAll (l : List (KN K)) (H : Inv s g) (hl : ∀ a ∈ l, Carried s a) (f : ISt K → KP K α)
    (IH : ∀ s', Ext s g s' g 0 → Mild s s' → (∀ a ∈ l, (s'.bytes a).isSome) → U s' g k F ≤ IV nk cm (f s') k Ψ + B) :
    U s g k F ≤ IV nk cm (ISt.exposeAll l s f) k Ψ + B := by
  induction l generalizing s with
  | nil => exact IH s (Ext.rfl' H 0) (Mild.rfl' s) fun _ h => nomatch h
  | cons n l ih =>
    refine U_expose' hF Ψ hΨ hB H (hl n List.mem_cons_self) _ fun s1 e1 m1 p1 =>
      ih e1.inv (fun a ha => (hl a (List.mem_cons_of_mem _ ha)).more_o e1) fun s2 e2 m2 p2 => IH s2 (e1.trans e2) (m1.trans m2) fun a ha => ?_
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨v, p⟩ := Option.isSome_iff_exists.1 p1; rw [e2.bytes p]; rfl
    · exact p2 a ha
theorem U_tieAll (l : List (KN K × KN K)) (H : Inv s g) (hl : ∀ x ∈ l, Carried s x.1 ∧ Carried s x.2) (f : ISt K → List Bytes → KP K α)
    (IH : ∀ s' ds, Ext s g s' g 0 → Mild s s' → All₂ (fun x d => Tied s' x.1 x.2 d) l ds → U s' g k F ≤ IV nk cm (f s' ds) k Ψ + B) :
    U s g k F ≤ IV nk cm (ISt.tieAll l s f) k Ψ + B := by
  induction l generalizing s f with
  | nil => exact IH s [] (Ext.rfl' H 0) (Mild.rfl' s) .nil
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    exact U_tie' hF Ψ hΨ hB H hx.1 hx.2 _ fun s1 d e1 m1 p1 =>
      ih e1.inv (fun y hy => ⟨(hl y (List.mem_cons_of_mem _ hy)).1.more_o e1, (hl y (List.mem_cons_of_mem _ hy)).2.more_o e1⟩) _
        fun s2 ds e2 m2 p2 => IH s2 (d :: ds) (e1.trans e2) (m1.trans m2) (.cons (p1.ext e2 hx.1.k64 hx.2.k64) p2)
end
theorem vals_eq {l : List (KN K)} (h : ∀ a ∈ l, (s.bytes a).isSome) (G : Gv K) : s.vals l = l.map (sval s G) :=
  List.map_congr_left fun a ha => by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h a ha); rw [e, sval_opened e]; rfl

end E2E.SB
