import KeyMoves.Bytes.Proof.RunKit
import KeyMoves.Bytes.Proof.PlanKeeps

/-! # Slots in an act that makes encapsulations -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {C : Picks (On T)} {k : ℕ → T.V} {S : Term T → Prop} {u v : Store F} {s s' s₁ : State (On T)} {tr tr₁ : List (State (On T))}
  {p q i j n : ℕ} {own K K' : Com (On T)} {x : F.Slot}
theorem slot_some (e : slot X.G.P F p own K j n = some x) : x.1.val = p ∧ x.2.1.val = n ∧ x.2.2.1 = decide (K = own) ∧ owner X.G.P F K j = some x.host := by
  unfold slot at e
  split at e
  · obtain ⟨q, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨rfl, rfl, rfl, a⟩
  · cases e
theorem toward_slot (seat : (s.place p).seat = some (own, i)) (side : K = own ∨ K = K') (ok : K.Ok F.design) (e : slot X.G.P F p own K j n = some x) :
    towardOf X.G s p K' x = .kept p (X.G.com K) j n := by
  obtain ⟨-, rfl, flag, o⟩ := slot_some e
  have hK : (if x.2.2.1 then ((s.place p).seat.map (·.1)).getD K' else K') = K := by
    rw [flag, seat]; by_cases c : K = own
    · simp [c]
    · rw [decide_eq_false c]; exact (side.resolve_left c).symm
  have no : ¬ (x.2.2.1 = false ∧ (s.place p).seat.map (·.1) = some K') := by
    rw [flag, seat]; rintro ⟨a, c⟩
    have a : K ≠ own := by simpa using a
    exact a ((side.resolve_left a).trans (Option.some.inj c).symm)
  have h : ∃ j, owner X.G.P F K j = some x.host := ⟨j, o⟩
  simp only [towardOf, if_neg no, hK, dif_pos h]
  rw [ok.line_inj (X.G.owner_eq.1 h.choose_spec) (X.G.owner_eq.1 o) rfl]
theorem toward_inv (seat : (s.place p).seat = some (own, i)) (e : towardOf X.G s p K' x = .kept q (X.G.com K) j n) : q = p ∧ x.2.2.1 = decide (K = own) := by
  by_cases no : x.2.2.1 = false ∧ (s.place p).seat.map (·.1) = some K'
  · simp only [towardOf, if_pos no] at e; cases e
  simp only [towardOf, if_neg no] at e
  obtain ⟨rfl, a, -⟩ := KeyMoves.Key.kept.inj e
  replace a := X.G.com_inj a
  rw [seat] at a no
  refine ⟨rfl, ?_⟩
  cases c : x.2.2.1 <;> simp only [c, Option.map_some, true_and, Option.some.injEq, Option.getD_some, if_true, Bool.false_eq_true, if_false] at a no
  · subst a; simpa using Ne.symm no
  · simp [a]
variable (b : X.Base C k u s s' tr) (sits : X.Sits s s' p own i) (m : u.mode.toward = towardOf X.G s p K') (g : X.Grows S u v) (w : X.Wf v) (f : X.Fine v.book)
include b sits m g w f
theorem slot_now {own'} (seat : (s'.place q).seat = some (X.G.com own', j)) {l} (e : slot X.G.P F q own' K l n = some x)
    (h : v.book.Has (.cap (.kept q (X.G.com K) l n))) :
    v.links x = some ((X.G.capsule (.kept q (X.G.com K) l n) (X.raw (.cap (.kept q (X.G.com K) l n)))).1, (X.raw (.sec (.kept q (X.G.com K) l n))).secret) := by
  by_cases old : u.book.Has (.cap (.kept q (X.G.com K) l n))
  · exact g.links _ _ (b.linked.slot q own' j K l n x seat e old)
  obtain ⟨a₁, a₂, a₃, a₄⟩ := slot_some e
  have one {k' : KeyMoves.Key (On T)} (h' : v.book.Has (.cap k')) (c : (X.G.capsule (.kept q (X.G.com K) l n) (X.raw (.cap (.kept q (X.G.com K) l n)))).1 =
      (X.G.capsule k' (X.raw (.cap k'))).1) : k' = .kept q (X.G.com K) l n :=
    Term.cap.inj (f.one _ _ _ (f.toFit.shows.2 ⟨h', rfl⟩) (f.toFit.shows.2 ⟨h, congrArg some c⟩))
  rcases w.terms _ h with ⟨p₁, K₁, j₁, n₁, c, d⟩ | ⟨y, link, K₁, j₁, c, d⟩
  · obtain ⟨a, d⟩ := Option.isSome_iff_exists.1 d
    exact ((w.coins _ _ _ _ a d).2.2 (c ▸ by simp [Scene.IsSlot, X.G.host_owner.2 a₄])).elim
  obtain ⟨c₁, rfl, rfl, c₂⟩ := KeyMoves.Key.kept.inj c
  rcases g.newLinks y _ link with o | ⟨-, o, o'⟩
  · obtain ⟨K₂, j₂, -, o₁, o₂⟩ := b.wf.links y _ o
    exact (old (one (o₁.up g.le) (Prod.mk.inj o₂).1 ▸ o₁)).elim
  have t := one o (Prod.mk.inj o').1
  rw [m] at t
  obtain ⟨rfl, flag⟩ := toward_inv sits.seat t
  obtain rfl : own' = own := X.G.com_inj (congrArg Prod.fst (Option.some.inj (seat.symm.trans sits.seat')))
  have : x = y := Prod.ext (Fin.ext (a₁.trans c₁)) (Prod.ext (Fin.ext (a₂.trans c₂)) (Prod.ext (a₃.trans flag.symm)
    (Fin.ext (Option.some.inj ((X.G.host_owner.2 a₄).symm.trans d)))))
  rw [this]; exact link
/-- The kept or the next encapsulation toward a line of a list that the act names may be made. -/
theorem aimed_of (side : K = own ∨ K = K') (ok : K.Ok F.design) (hn : n = ((s.place p).kept K j).getD (s.place p).count)
    (hS : S (.cap (.kept p (X.G.com K) j n)) ∧ S (.sec (.kept p (X.G.com K) j n))) : X.Aimed S v p own K j n := by
  refine ⟨.inr hS, fun x e => ?_⟩
  by_cases h : v.book.Has (.cap (.kept p (X.G.com K) j n))
  · exact .inl ⟨h, slot_now b sits m g w f sits.seat' e h⟩
  have t := toward_slot (K' := K') sits.seat side ok e
  refine .inr ⟨h, ?_, by rw [g.mode, m, t]⟩
  rcases c : v.links x with _ | a
  · rfl
  rcases g.newLinks x a c with o | ⟨-, o, -⟩
  · obtain ⟨a₁, a₂, -⟩ := slot_some e
    have lt := b.linked.early x (by simp [o])
    have L := b.rel.place p
    rw [a₁, a₂, L.count] at lt
    rcases d : (s.place p).kept K j with _ | n' <;> rw [d] at hn <;> subst hn
    · exact (lt_irrefl _ lt).elim
    · exact (h ((L.caps _ _ _ ((L.kept K j).trans d)).up g.le)).elim
  · exact (h (by rwa [m, t] at o)).elim
theorem linked_after (seats : ∀ q, (s₁.place q).seat = (s'.place q).seat) (counts : ∀ q, (s'.place q).count ≤ (s₁.place q).count)
    (hS : ∀ q K j n, S (.cap (.kept q K j n)) → n < (s₁.place q).count) : X.Linked s₁ v where
  early x e := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨K, j, -, h, -⟩ := w.links x a e
    exact (g.new _ h).elim (fun o => (b.sound _ o _ _ _ _ rfl).1.trans_le (counts _)) (hS _ _ _ _)
  slot q own' j K l n x seat e h := slot_now b sits m g w f (seats q ▸ seat) e h
end Case

end KeyMoves.Bytes
