import Gyre.Keyed.Quantum.Proof.KeptDrive
/-! # A dealing keeps the invariant, and so does each call -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π} {α β : Type} {g : Stage} {ω : Late.Draws (kinds p π)}
theorem leaves_both {Z : Type} {V : Z → Type} {P P' : α → Prop} {c : Prog Z V α} (h : Leaves P c) (h' : Leaves P' c) : Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem onT_bind (c : Tabs p π α) (f : α → Tabs p π β) : onT T (c >>= f) = onT T c >>= fun a => onT T (f a) := via_bind ..
theorem onT_map (c : Tabs p π α) (f : α → β) : onT T (f <$> c) = f <$> onT T c := via_map ..
theorem leaves_inside {ν inlaid} {c : Code p π α} {P : (α × Log p π) × Book p.N π → Prop}
    (h : W T z ν inlaid m c m.book l fun a b l' => P ((a, l'), b)) : Leaves P (onT T (inside z ν inlaid m (logged c l))) := by
  rw [onT_inside]; exact Late.leaves_seq h fun _ h => h
theorem Post.sound {ν inlaid A} (S : Sound T z ν inlaid enc m l) (af : After T l l' A) : Sound T z ν inlaid enc m l' :=
  S.grow (.refl m) af (fun _ _ => .inl) (fun _ => .inl) (fun a b => (b a).elim) S.forged (fun _ => .inl) S.early
theorem parcelV_eq {ν inlaid} {x : Proc p π} {sid M} {o : Party p → Sigs p π} {m' : Mem p π} (e : m'.book.links = m.book.links) :
    parcelV T z ν inlaid m' m.book x sid M o (T.keys (sid, x.party)) (fun l t => (polyAt T z ν inlaid m' (rows x.job M) sid M x.party t).at l -
      streamAt T z ν inlaid m' (rows x.job M) sid x.party l t) =
    parcelAt T z ν inlaid m' (rows x.job M) ⟨sid, M, {y | (o y.1 y.2).isSome}⟩ x.party := by
  funext a
  have : decide ((a, x.party) ∈ ({y | (o y.1 y.2).isSome} : Finset (Party p × Party p))) = (o a x.party).isSome := by simp
  unfold parcelV parcelAt
  dsimp only
  rw [this, linkOf_congr e]
  simp only [mem_filter, mem_univ, true_and]
theorem Sound.through {ν inlaid} {m' : Mem p π} (G : Grow m m') (h : Grow m m' → Sound T z ν inlaid enc m' l) : Sound T z ν inlaid enc m' l := h G
theorem dealt_of {ν inlaid} {m' : Mem p π} {b : Batch p π} {x : Proc p π} (e : m'.streams = m.streams) (e' : m'.book.links = m.book.links)
    (h : let r := rows x.job b.M
    (x.out, x.coins) = T.keys (b.sid, x.party) ∧ x.own = some (headAt T z ν inlaid m r b x.party, parcelAt T z ν inlaid m r b x.party) ∧
    (x.mine = fun t => (polyAt T z ν inlaid m r b.sid b.M x.party t).at x.party) ∧
    ∀ a, (b.M a).isSome → (.parcel (parcelAt T z ν inlaid m r b x.party a), T.hash (.parcel (parcelAt T z ν inlaid m r b x.party a))) ∈ l) :
    let r := rows x.job b.M
    (x.out, x.coins) = T.keys (b.sid, x.party) ∧ x.own = some (headAt T z ν inlaid m' r b x.party, parcelAt T z ν inlaid m' r b x.party) ∧
    (x.mine = fun t => (polyAt T z ν inlaid m' r b.sid b.M x.party t).at x.party) ∧
    ∀ a, (b.M a).isSome → (.parcel (parcelAt T z ν inlaid m' r b x.party a), T.hash (.parcel (parcelAt T z ν inlaid m' r b x.party a))) ∈ l := by
  obtain ⟨c₁, c₂, c₃⟩ := made_congr (T := T) (z := z) (ν := ν) (inlaid := inlaid) (b := b) (j := x.party) (congrFun e _) e' (rows x.job b.M)
  dsimp only at h ⊢
  rw [c₁, c₂, c₃]; exact h
theorem deal_kept (S : Sound T z (nth ω.2) (g = 3) enc m l) (he : Function.Injective enc) (hν : Apart p (nth ω.2)) {c n x}
    (hr : m.state.record = some c) (hx : m.state.procs[n]? = some x) (M a o) :
    Leaves (fun y => Clash y.2.2 ∨ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2) (onT T (dealAt g z ω enc c n x M a o m l)) := by
  have F := S.procs n x hx
  have hm := List.mem_of_getElem? hx
  obtain ⟨l₁, e₁, a₁⟩ := gives_checkList (T := T) (z := z) (ν := nth ω.2) (inlaid := g = 3) (m := m) (b := m.book) enc c F.honest.1 M a o l
  replace a₁ : After T l l₁ _ := a₁
  unfold dealAt
  rw [onT_bind, onT_inside, e₁]
  by_cases ok : listV T z enc m.book c x M a o
  swap
  · rw [if_neg ok]; exact .inr S
  rw [if_pos ok] at a₁ ⊢
  intro u
  generalize hs : T.hash (.list x.task M {y | (o y.1 y.2).isSome}) = sid
  let m' : Mem p π := { m with streams := Function.update m.streams (sid, x.party) (rows x.job M, fun l t =>
    (trim (rows x.job M) (ω.1.of n) t).at l - gaps (rows x.job M) (listed M) x.party u l t) }
  have b' : m'.book = m.book := rfl
  show Leaves _ (onT T (inside z _ _ m' (logged _ l₁) >>= _))
  rw [onT_bind]
  refine Late.leaves_seq (P := fun y : ((Sent p π × Proc p π) × Log p π) × Book p.N π => Clash y.1.2 ∨ Sound T z (nth ω.2) (g = 3) enc
    { m' with book := y.2, state := { m.state with procs := m.state.procs.set n y.1.1.2 } } y.1.2) (leaves_inside ?_) fun ⟨⟨⟨_, _⟩, _⟩, _⟩ h => h
  rw [b']
  refine .gives (Gives.each (A := fun _ => ∅) (a := streamAt T z _ _ m' (rows x.job M) sid x.party) fun l => (Gives.ask _).map _) fun l₂ a₂ => ?_
  refine .gives (gives_parcels F.honest.1 sid M o _ _) fun l₃ a₃ => .gives (gives_gamma _ _ _) fun l₄ a₄ => ?_
  have pe := parcelV_eq (T := T) (z := z) (ν := nth ω.2) (inlaid := g = 3) (x := x) (sid := sid) (M := M) (o := o) (congrArg Book.links b')
  refine (W.signOn enc F.honest.1 _ _ (Q := fun σ b l₅ => ∃ k, After T l₄ l₅ {.head sid x.party k} ∧
    k = headAt T z (nth ω.2) (g = 3) m' (rows x.job M) ⟨sid, M, {y | (o y.1 y.2).isSome}⟩ x.party ∧
    b = { m.book with signed := (x.party, enc (.header, T.hash (.head sid x.party k))) :: m.book.signed }) fun σ l₅ a₅ =>
      ⟨_, a₅, by unfold headAt; rw [← pe]; rfl, rfl⟩).bind fun σ b l₅ ⟨k, a₅, ek, eb⟩ => .pure ?_
  by_cases hc : Clash l₅
  · exact .inl hc
  have af := (((a₁.trans a₂).trans a₃).trans a₄).trans a₅
  obtain ⟨⟨hb, hM, hv⟩, s₁, s₂, s₃⟩ := ok
  have hl : (Node.list x.task M {y | (o y.1 y.2).isSome}, sid) ∈ l₅ := hs ▸ af.2.1 _ (by simp)
  have fresh (y) : ¬ Dealer m.state sid x.party y := fun hy => by
    obtain ⟨b₀, hb₀, e⟩ := Option.map_eq_some_iff.1 hy.2.2
    obtain ⟨n', hn', F'⟩ := S.fine hy.1
    have := (Node.list.inj (same hc (af.1.subset (F'.listed b₀ hb₀).1) (e ▸ hl))).2.1
    have h₂ := (F'.listed b₀ hb₀).2.1
    rw [this, hy.2.1, hM] at h₂
    cases hν n n' F.honest.2.1 F'.honest.2.1 (by rw [← F.honest.2.2, ← F'.honest.2.2]; exact (Prod.mk.inj (Option.some.inj h₂)).1)
    cases hx.symm.trans hn'; rw [hb] at hb₀; cases hb₀
  subst eb
  dsimp only
  refine .inr ?_
  have key {y : Proc p π} {mm : Mem p π} (e : mm.state = { m.state with procs := m.state.procs.set n y } ∧
      mm.book.links = m.book.links ∧ mm.streams = m'.streams) (lk : Like x y) : Grow m mm :=
    ⟨fun _ h => e.1 ▸ h, fun _ => e.2.1, e.1 ▸ like_set hx lk, e.1 ▸ List.prefix_refl _, e.1 ▸ fun _ => id, fun sid' i w hw =>
      e.2.2 ▸ Function.update_of_ne (by rintro h; cases h; exact fresh w hw) _ _⟩
  have ym (y : Proc p π) : y ∈ m.state.procs.set n y := List.mem_of_getElem? (i := n) (by simp [(List.getElem?_eq_some_iff.1 hx).1])
  refine Sound.through (m := m) (key ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, fun _ => id, fun _ h => by simp [hb] at h, id⟩) fun G =>
    S.grow G af (fun k w h => ?_) (fun a ha => (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl)
    (fun a _ => by simp [a] at hx) S.forged (fun _ => .inl) fun h => by cases hr.symm.trans h
  · refine (get_set h).imp id ?_
    rintro ⟨rfl, rfl⟩
    have F₁ := F.stay G af.1.subset hm
    have idle := F.idle hb
    refine ⟨F.honest, F₁.task, fun h => (by cases h), fun b h => ?_, fun b h => ?_, F.objected, fun b _ i _ k hk => ?_, fun b _ d hd => ?_, fun b _ d hd => ?_,
      F.seen, F₁.approved⟩
    · cases h
      refine ⟨hl, hM, s₁, s₂, fun i hi e he' => ?_, fun e he' => ?_, fun j hj => (s₃ j hj).imp (by simp) id⟩
      · have he' : M i = some e := he'
        have := hv.1 i; rw [he'] at this
        obtain ⟨w, hw, h₁, h₂, h₃⟩ := S.hello he af hc hi (.inl (.inl (.inl (.inl (.inr (.inl ⟨i, e, he', rfl⟩)))))) this
        obtain ⟨w', hw', k⟩ := G.procs w hw
        exact ⟨w', hw', k.1.trans h₁, k.2.1.trans h₂, by rw [k.2.2.1, k.2.2.2.1]; exact h₃⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (mem_filter.1 he').2
        have := hv.2 e.1 e.2; rw [ht] at this
        refine ⟨this.2.1, this.2.2.1, this.2.2.2, or_iff_not_imp_left.2 fun h => S.objection he af hc hr (List.ne_nil_of_mem hm) h ?_ this.1⟩
        exact .inl (.inl (.inl (.inl (.inr (.inr ⟨e.1, e.2, by rw [ht]; rfl, rfl⟩)))))
    · cases h
      refine dealt_of (m := m') rfl rfl ⟨rfl, ?_, rfl, fun j hj => af.2.1 _ (.inl (.inl (.inr ⟨j, hj, by rw [← pe]; rfl⟩)))⟩
      unfold headAt; rw [← pe]; rfl
    · exact absurd hk (by simp [idle.2.2.2.2.1])
    · exact absurd hd (by simp [idle.2.2.1])
    · exact absurd hd (by simp [idle.2.2.1])
  · subst e
    refine ⟨F.honest.1, _, _, rfl, _, ym _, rfl, _, rfl, _, rfl, ?_⟩
    have := af.2.1 _ (.inr rfl)
    rw [ek] at this ⊢; unfold headAt at this ⊢; rw [← pe] at this ⊢; exact this
theorem move_after (mat Γ H E) (mv : Move p π) : Leaves (fun y => l <:+ y.2.2) (onT T (moveAt g z ω enc mat Γ H E mv m l)) := by
  have ins {α : Type} (m : Mem p π) (c : Code p π α) (l) : Leaves (fun y => l <:+ y.1.2) (onT T (inside z (nth ω.2) (g = 3) m (logged c l))) :=
    leaves_inside ((W.after c _ l).mono fun _ _ _ a => a.1)
  unfold moveAt
  split
  · unfold dealAt
    rw [onT_bind]
    refine Late.leaves_seq (ins _ _ _) fun ⟨⟨o, l₁⟩, _⟩ h => ?_
    cases o with
    | none => exact List.suffix_refl _
    | some sid =>
      intro u
      show Leaves _ (onT T (inside z _ _ _ (logged _ l₁) >>= _))
      rw [onT_bind]
      exact Late.leaves_seq (ins _ _ _) fun ⟨⟨⟨_, _⟩, _⟩, _⟩ h' => h.trans h'
  · rw [onT_map]; exact Late.leaves_seq (ins _ _ _) fun _ h => h
theorem move_kept (S : Sound T z (nth ω.2) (g = 3) enc m l) (he : Function.Injective enc) (hν : Apart p (nth ω.2)) (mat Γ H E) (mv : Move p π) :
    Leaves (fun y => Clash y.2.2 ∨ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2) (onT T (moveAt g z ω enc mat Γ H E mv m l)) := by
  unfold moveAt
  split
  · exact deal_kept S he hν ‹_› ‹_› _ _ _
  rename_i mv _ _ _ hd
  rw [onT_map]
  refine Late.leaves_seq (P := fun y : ((Sent p π × State p π) × Log p π) × Book p.N π => Post T z (nth ω.2) (g = 3) enc m y.1.1.2 y.2 y.1.2 ∧
      ∀ n τ, mv = .disclose n τ → Clash y.1.2 ∨ (y.1.1.1.keys ≠ [] → ∀ x ∈ m.state.procs[n]?, x.halted = true))
    (leaves_inside ?_) fun y h => or_iff_not_imp_left.2 fun hc => ?_
  · obtain ⟨mv', A, h, e, e₂⟩ : ∃ mv' A, Gives T z (nth ω.2) (g = 3) m m.book (if g.val < 2 then pure mv else sieve Γ H E m mv) mv' A ∧
        (∀ n M a o, mv' = .deal n M a o → mv' = mv) ∧ ∀ n τ, mv = .disclose n τ → ∃ τ', mv' = .disclose n τ' := by
      split
      exacts [⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩⟩, gives_sieve Γ H E _ mv]
    have e₀ : ∀ f : Move p π → Code p π (Sent p π × State p π), (if g.val < 2 then pure mv >>= f else sieve Γ H E m mv >>= f) =
        (if g.val < 2 then pure mv else sieve Γ H E m mv) >>= f := fun f => by split <;> rfl
    erw [e₀]
    refine .gives h fun l₁ a₁ => leaves_both (w_drive (Post.sound S a₁) he hν mat Γ H E mv' fun n M a o e' => ?_) ?_
    · cases (e n M a o e').symm.trans e'
      by_contra hn
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hn).1
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hn).2
      exact hd n M a o c x rfl hc hx
    · by_cases d : ∃ n τ, mv = .disclose n τ
      · obtain ⟨n, τ, rfl⟩ := d
        obtain ⟨τ', rfl⟩ := e₂ n τ rfl
        exact leaves_mono (fun y h n' τ'' e => by cases e; exact h) (w_disclose (Post.sound S a₁) mat Γ H E n τ')
      · exact leaves_all _ fun _ n τ e => (d ⟨n, τ, e⟩).elim
  obtain ⟨G, S'⟩ := h.1.resolve_left hc
  have cl (a) (ha : a ∈ if (mv matches .disclose ..) ∧ y.1.1.1.keys ≠ [] then
      (m.state.procs[mv.proc]?.bind fun x => x.batch.map (·.sid, x.party)).toList ++ m.opened else m.opened) :
      ∃ x, Dealer y.1.1.2 a.1 a.2 x ∧ x.halted = true := by
    by_cases c : (mv matches .disclose ..) ∧ y.1.1.1.keys ≠ []
    · rw [if_pos c] at ha
      refine (List.mem_append.1 ha).elim (fun ha => ?_) (S'.closed a)
      simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
      obtain ⟨x, hx, b, hb, rfl⟩ := ha
      obtain ⟨n, τ, rfl⟩ : ∃ n τ, mv = .disclose n τ := by cases mv <;> first | exact ⟨_, _, rfl⟩ | cases c.1
      obtain ⟨w, hw, -, k⟩ := G.dealer (sid := b.sid) ⟨List.mem_of_getElem? hx, rfl, by rw [hb]; rfl⟩
      exact ⟨w, hw, k ((h.2 n τ rfl).resolve_left hc c.2 x hx)⟩
    · rw [if_neg c] at ha; exact S'.closed a ha
  refine ⟨S'.log, S'.signed, fun n x h => ?_, S'.record, S'.forged, fun a ha => (cl a ha).imp fun _ => And.left, S'.early, cl⟩
  have F := S'.procs n x h
  exact ⟨F.honest, F.task, F.idle, F.listed, fun b hb => dealt_of (m := { m with state := y.1.1.2, book := y.2 }) rfl rfl (F.dealt b hb),
    F.objected, F.keys, F.said, F.halts, F.seen, F.approved⟩
/-- A process whose address is opened has halted. -/
theorem Sound.halted {ν inlaid} (S : Sound T z ν inlaid enc m l) (hν : Apart p ν) (hc : ¬ Clash l) {x b} (hx : x ∈ m.state.procs) (hb : x.batch = some b)
    (h : (b.sid, x.party) ∈ m.opened) : x.halted = true := by
  obtain ⟨y, hy, hh⟩ := S.closed _ h
  rwa [S.dealer_eq hν hc (x := x) ⟨hx, rfl, by rw [hb]; rfl⟩ hy]
theorem kept : Kept := by
  intro p π g z ω enc mat Γ H E T x s he hν
  have stay {β : Type} (c : Tabs p π β) : Leaves (fun y : β × Mem p π × Log p π => s.2 <:+ y.2.2 ∧ (Sound T z (nth ω.2) (g = 3) enc s.1 s.2 →
      Clash y.2.2 ∨ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2)) (onT T ((·, s) <$> c)) := by
    rw [onT_map]; exact leaves_bind_all _ fun _ => ⟨List.suffix_refl _, .inr⟩
  rcases x with x | mv
  · cases x <;> first | exact stay _ | exact ⟨List.suffix_refl _, .inr⟩
  · unfold host
    dsimp only
    split
    · exact ⟨List.suffix_refl _, .inr⟩
    rw [onT_map]
    by_cases S : Sound T z (nth ω.2) (g = 3) enc s.1 s.2
    · refine Late.leaves_seq (leaves_both (move_after mat Γ H E mv) (move_kept S he (apart_of hν) mat Γ H E mv)) fun y h => ?_
      by_cases c : Clash y.2.2
      · show _ ∧ _
        simp only [if_pos c]; exact ⟨h.1, fun _ => .inl c⟩
      · show _ ∧ _
        simp only [if_neg c]; exact ⟨h.1, fun _ => h.2⟩
    · refine Late.leaves_seq (move_after mat Γ H E mv) fun y h => ?_
      by_cases c : Clash y.2.2
      · show _ ∧ _
        simp only [if_pos c]; exact ⟨h, fun a => (S a).elim⟩
      · show _ ∧ _
        simp only [if_neg c]; exact ⟨h, fun a => (S a).elim⟩
end Gyre.Keyed.Typed.Lifted
