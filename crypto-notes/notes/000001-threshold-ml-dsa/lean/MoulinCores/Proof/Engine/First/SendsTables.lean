import MoulinCores.Proof.Engine.First.Right
import MoulinCores.Proof.Engine.First.SendsTerms
import MoulinCores.Proof.Engine.Basic

/-! # Code on two families of tables that differ by the shift of the pads -/
noncomputable section
namespace MoulinCores.Run.Sends
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame Over Core Client
open Wire.First (Lot Label Tag Twin Named Products tagKey tagOf look hidden cover joined)
variable [D : Draws] {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {α β γ δ : Type}
  {k₀ k : p.Party → F.Weights} {s : First.Copy F C C'}

attribute [-instance] instDecidableEqSum
abbrev run (q : W F C C' α) (T : Tab (YV F C C')) : PMF (α × Tab (YV F C C')) := lawWith (ro law) q T
variable (k₀ k s) in
/-- The two pieces of code give related results and keep the tables related. -/
def Twins (R : α → β → Prop) (q : W F C C' α) (q' : W F C C' β) : Prop := ∀ T T', Tables k₀ k s T T' →
  Coupled (fun r r' => R r.1 r'.1 ∧ Tables k₀ k s r.2 r'.2) 1 0 (run q T) (run q' T')
namespace Twins
theorem ret {R : α → β → Prop} {a b} (h : R a b) : Twins k₀ k s R (pure a) (pure b) := fun _ _ t => Coupled.pure ⟨h, t⟩
theorem seq {R : α → β → Prop} {R' : γ → δ → Prop} {q q' f f'} (h : Twins k₀ k s R q q') (h' : ∀ a b, R a b → Twins k₀ k s R' (f a) (f' b)) :
    Twins k₀ k s R' (q >>= f) (q' >>= f') := fun T T' t => by
  rw [run, run, lawWith_seq, lawWith_seq]
  exact coupled_seq (h T T' t) fun r r' e => h' _ _ e.1 _ _ e.2
theorem map {R : α → β → Prop} {R' : γ → δ → Prop} {q q'} {f : α → γ} {f' : β → δ} (h : Twins k₀ k s R q q') (h' : ∀ a b, R a b → R' (f a) (f' b)) :
    Twins k₀ k s R' (f <$> q) (f' <$> q') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.seq fun a b e => ret (h' a b e)
theorem cell (z : Y F C C') (hz : ∀ l, z ≠ .inr (.pads l)) : Twins k₀ k s Eq (call z) (call z) := fun T T' t => by
  rw [run, run, lawWith_call, lawWith_call]
  rcases h : T z with _ | v
  · rw [ro_none _ h, ro_none _ ((t.other z hz).trans h)]
    refine coupled_maps _ fun v _ => ⟨rfl, ?_, fun y hy => ?_, fun l => ?_⟩
    · dsimp only; rw [update_of_ne (by rintro rfl; simp [t.keys] at h)]; exact t.keys
    · dsimp only
      by_cases e : y = z
      · subst e; rw [update_self, update_self]
      · rw [update_of_ne e, update_of_ne e]; exact t.other y hy
    · dsimp only; rw [update_of_ne (hz l).symm, update_of_ne (hz l).symm]; exact t.pads l
  · rw [ro_some _ h, ro_some _ ((t.other z hz).trans h)]; exact Coupled.pure ⟨rfl, t⟩
theorem keys : Twins k₀ k s (fun a b : p.Party → F.Weights => a = k₀ ∧ b = k₀) (call (R := YV F C C') (.inr .tagKeys))
    (call (R := YV F C C') (.inr .tagKeys)) := fun T T' t => by
  rw [run, run, lawWith_call, lawWith_call, ro_some _ t.keys, ro_some _ ((t.other _ fun _ e => by cases e).trans t.keys)]; exact Coupled.pure ⟨⟨rfl, rfl⟩, t⟩
theorem pads (l : Label F.rings) (hl : s.more.named l.attempt.1 ≠ none) : Twins k₀ k s (fun a b : Sym2 p.Party → l.Msg => b = a + padShift k s l)
    (call (R := YV F C C') (.inr (.pads l))) (call (R := YV F C C') (.inr (.pads l))) := fun T T' t => by
  rw [run, run, lawWith_call, lawWith_call]
  have e := (t.pads l).1
  rcases h : T (.inr (.pads l)) with _ | v <;> rw [h] at e
  · rw [ro_none _ h, ro_none _ e]
    have c : Coupled (fun a b : Sym2 p.Party → l.Msg => a + padShift k s l = b) 1 0 (law (C := C) (C' := C') (.inr (.pads l)))
        (law (C := C) (C' := C') (.inr (.pads l))) := by
      generalize padShift k s l = w
      cases l <;> exact coupled_unif (Equiv.addRight w)
    refine Coupled.map (c.mono (fun a b e' => ⟨e'.symm, ?_, fun y hy => ?_, fun l' => ?_⟩) le_rfl le_rfl)
    · dsimp only; rw [update_of_ne (by simp)]; exact t.keys
    · dsimp only; rw [update_of_ne (hy l), update_of_ne (hy l)]; exact t.other y hy
    · dsimp only
      by_cases e : l' = l
      · subst e; rw [update_self, update_self, ← e']; exact ⟨rfl, fun _ => hl⟩
      · rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e)]; exact t.pads l'
  · rw [ro_some _ h, ro_some _ e]; exact Coupled.pure ⟨rfl, t⟩
theorem hashes (q : P α) : Twins k₀ k s Eq (q.via hashY) (q.via hashY) := by
  induction q using Prog.induction_do with
  | hp a => exact ret rfl
  | hs β l f ih => exact fun T T' t => coupled_binds l fun b _ => ih b T T' t
  | hc x f ih => rw [via_bind, via_call]; exact (cell _ fun _ e => by cases e).seq fun a b e => e ▸ ih a
end Twins

theorem onFirst_pure (a : α) : onFirst (C := C) (C' := C') (pure a : Wire.First.Code F.rings α) = pure a := rfl
theorem onFirst_bind (q : Wire.First.Code F.rings α) (f : α → Wire.First.Code F.rings β) :
    onFirst (C := C) (C' := C') (q >>= f) = onFirst q >>= fun a => onFirst (f a) := via_bind ..
theorem onFirst_map (f : α → β) (q : Wire.First.Code F.rings α) : onFirst (C := C) (C' := C') (f <$> q) = f <$> onFirst q := via_map ..
theorem onFirst_look (z : Wire.First.Table F.rings) : onFirst (C := C) (C' := C') (look z) = call (R := YV F C C') (.inr z) := via_call ..
theorem twins_look (z : Wire.First.Table F.rings) (hz : ∀ l, z ≠ .pads l) : Twins k₀ k s Eq (onFirst (look z)) (onFirst (look z)) := by
  rw [onFirst_look]; exact .cell _ fun l e => hz l (Sum.inr.inj e)
theorem twins_hidden (κ : Name) : Twins k₀ k s (fun a b => a = b ∧ a.tagKeys = k₀) (onFirst (hidden κ)) (onFirst (hidden κ)) := by
  simp only [Wire.First.hidden, onFirst_bind, onFirst_pure]
  refine (twins_look _ fun _ e => by cases e).seq fun a b e => ?_
  subst e
  rw [onFirst_look]
  exact Twins.keys.seq fun a b e => (twins_look _ fun _ e => by cases e).seq fun c d e' => .ret ⟨by rw [e.1, e.2, e'], e.1⟩
theorem twins_cover (c ξ j) (l : Label F.rings) {m m' : l.Msg} {d} (h : m' = m + onTags l d) :
    Twins k₀ k s (fun u u' => u' = u + onTags l d) (onFirst (cover c ξ j l m)) (onFirst (cover c ξ j l m')) := by
  cases l with
  | answer a v e =>
    obtain rfl : m' = m := h.trans (add_zero _)
    simp only [Wire.First.cover, onFirst_bind, onFirst_pure]
    exact (twins_look _ fun _ e => by cases e).seq fun a b e => (twins_look _ fun _ e => by cases e).seq fun c d e' => .ret (by rw [e, e']; exact (add_zero _).symm)
  | _ => exact .ret h
/-- A message, if the gathered terms differ by `d` on tags. -/
theorem twins_send {c m m' s₂ x o ζ y n j d} (l : Label F.rings) (hl : s.more.named l.attempt.1 ≠ none)
    (h : ∀ (u : Wire.First.Hidden F.rings) hand ξ (pads : Sym2 p.Party → l.Msg), u.tagKeys = k₀ →
      (l.gather c j fun O => Wire.First.term panel C'.1 c m' u o y hand ξ j l O + ∑ i ∈ (O \ C).erase j, signed j i ((pads + padShift k s l) s(j, i))) =
        (l.gather c j fun O => First.ownTerm panel C'.1 c m u s₂ x ζ y hand ξ j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))) + onTags l d) :
    Twins k₀ k s (fun u u' => u' = u + onTags l d) (onFirst (First.ownSend panel C C'.1 c m s₂ x ζ y n j l))
      (onFirst (Wire.First.send panel C C'.1 c m' o y n j l)) := by
  have hands {M : Type} (z : Lot) (g : (Wire.First.Table.hands (R := F.rings) z).Val → M) :
      Twins k₀ k s Eq (onFirst (g <$> look (.hands z))) (onFirst (g <$> look (.hands z))) := by
    rw [onFirst_map]; exact (twins_look _ fun _ e => by cases e).map fun a b e => e ▸ rfl
  have rest (hand ξ) : Twins k₀ k s (fun u u' => u' = u + onTags l d)
      (onFirst (hidden l.kit >>= fun u => look (.pads l) >>= fun pads => cover c ξ j l (l.gather c j fun O =>
        First.ownTerm panel C'.1 c m u s₂ x ζ y hand ξ j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)))))
      (onFirst (hidden l.kit >>= fun u => look (.pads l) >>= fun pads => cover c ξ j l (l.gather c j fun O =>
        Wire.First.term panel C'.1 c m' u o y hand ξ j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))))) := by
    simp only [onFirst_bind, onFirst_look]
    refine (twins_hidden _).seq fun u u' e => (Twins.pads l hl).seq fun w w' e' => ?_
    obtain ⟨rfl, e⟩ := e
    subst e'
    exact twins_cover _ _ _ _ (h u hand ξ w e)
  simp only [First.ownSend, Wire.First.send, onFirst_bind]
  refine (hands _ _).seq fun a _ e => e ▸ (hands _ _).seq fun b _ e => e ▸ (hands _ _).seq fun c _ e => e ▸ ?_
  cases l with
  | answer a' v e' =>
    simp only [← onFirst_bind, bind_map_left]
    rw [onFirst_bind, onFirst_bind]
    exact (twins_look _ fun _ e => by cases e).seq fun u _ e => e ▸ rest _ _
  | _ => exact rest _ _
/-- A deposit, if the products agree. -/
theorem twins_give {c m m' x o κ j} (y : Lot) (h : ∀ u, (First.ownProducts C'.1 (panel c) m u x j).part y = (Wire.First.products C'.1 (panel c) m' u o j).part y) :
    Twins k₀ k s Eq (onFirst (First.ownGive panel C C'.1 c m x κ j y)) (onFirst (Wire.First.give panel C C'.1 c m' o κ j y)) := by
  simp only [First.ownGive, Wire.First.give, onFirst_bind, onFirst_pure]
  exact (twins_look _ fun _ e => by cases e).seq fun a _ e => e ▸ (twins_hidden _).seq fun u _ e => e.1 ▸ .ret (by rw [h])

/-- Calls of the hash that were made give the same result again. -/
theorem twice (q : P α) (hq : NoDraw q) (f : α → α → W F C C' β) (T) :
    run (q.via hashY >>= fun a => q.via hashY >>= f a) T = run (q.via hashY >>= fun a => f a a) T := by
  have grows {γ : Type} (c : W F C C' γ) {T} : ∀ r ∈ (run c T).support, ∀ z v, T z = some v → r.2 z = some v :=
    lawWith_inv (h := ro law) (Inv := fun T' => ∀ z v, T z = some v → T' z = some v)
      (fun _ _ a _ hr z v e => (ro_keeps hr).1 z v (a z v e)) c fun _ _ e => e
  have again {T} : ∀ r ∈ (run (q.via hashY) T).support, ∀ T' : Tab (YV F C C'), (∀ z v, r.2 z = some v → T' z = some v) →
      run (q.via hashY) T' = .pure (r.1, T') := by
    induction q generalizing T with
    | ret a => intro r hr T' _; rw [show r = (a, T) from (PMF.mem_support_pure_iff _ _).1 hr]; rfl
    | draw => exact hq.elim
    | ask z g ih =>
      intro r hr T' e
      have eq (T) : run ((Prog.ask z g).via hashY : W F C C' α) T = (ro law (.inl (.inl (.inr z))) T).bind fun u => run ((g u.1).via hashY) u.2 := by
        show run (hashY z >>= fun u => (g u).via hashY) T = _
        rw [run, lawWith_seq]; exact congrArg (PMF.bind · _) (lawWith_call ..)
      rw [eq] at hr ⊢
      obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      rw [ro_some law (e _ _ (grows _ r hr _ _ (ro_keeps hu).2)), PMF.pure_bind]
      exact ih u.1 (hq u.1) r hr T' e
  rw [run, run, lawWith_seq, lawWith_seq]
  refine bind_congr_support _ fun r hr => ?_
  rw [lawWith_seq, show lawWith (ro law) (q.via hashY) r.2 = _ from again r hr r.2 fun _ _ e => e, PMF.pure_bind]

end MoulinCores.Run.Sends
