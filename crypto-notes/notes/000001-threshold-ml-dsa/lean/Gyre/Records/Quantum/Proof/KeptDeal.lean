import Gyre.Records.Quantum.Proof.KeptDrive
/-! # A dealing keeps the invariant, and so does each call -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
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
theorem leaves_keysAt (x : Proc p π) (sid M) :
    Leaves (fun k => ∀ j, (M j).isSome → k.1 j = T.keys (sid, x.num x.party) (x.num j)) (onT T (keysAt x sid M)) :=
  fun _ _ hj => if_pos hj
theorem parcelV_eq {ν inlaid} {x : Proc p π} {sid M links} {o : Party p → Sigs p π} {k : (Party p → Key) × (Party p → Key)} {y : Proc p π}
    (e : y = { x with out := k.1, coins := k.2 })
    (h : ∀ j, links j = if (M j).isSome ∧ (o j x.party).isNone then linkFor z m x (x.duty.who.keys j) else none) :
    parcelV T z ν inlaid m x sid M o links k (fun l t => x.duty.who.com.at (polyAt T z ν inlaid m y ⟨sid, M, {y | (o y.1 y.2).isSome}⟩ t) l -
      streamAt T z ν inlaid m y ⟨sid, M, {y | (o y.1 y.2).isSome}⟩ l t) = parcelAt T z ν inlaid m y ⟨sid, M, {y | (o y.1 y.2).isSome}⟩ := by
  subst e
  funext a
  have : decide ((a, x.party) ∈ ({y | (o y.1 y.2).isSome} : Finset (Party p × Party p))) = (o a x.party).isSome := by simp
  unfold parcelV parcelAt
  dsimp only
  rw [this, h a]
  simp only [mem_filter, mem_univ, true_and]
  cases M a with
  | none => rfl
  | some _ => cases o a x.party <;> rfl
theorem noted_cases (Γ H E) (m : Mem p π) (mv : Move p π) : noted z Γ H E m mv = m ∨ ∃ n x b v k a cs share, mv = .release n ∧
    m.state.procs[n]? = some x ∧ x.batch = some b ∧ (place Γ H E x).1 = .tell v k ∧ x.duty.job = .reshare a cs ∧
    ∀ m' : Mem p π, m'.state = m.state →
      noted z Γ H E m' mv = { m' with gifts := Function.update m'.gifts (b.sid, x.num x.party) share } := by
  unfold noted
  split
  · split
    · split
      · rename_i n _ x hx _ _ _ v k a cs b hp hj hb
        exact .inr ⟨n, x, b, v, k, a, cs, _, rfl, hx, hb, hp, hj, fun m' e => by simp only [e, hx, hp, hj, hb]; rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl
theorem noted_twice (Γ H E) (m : Mem p π) (mv : Move p π) : noted z Γ H E (noted z Γ H E m mv) mv = noted z Γ H E m mv := by
  rcases noted_cases (z := z) Γ H E m mv with e | ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, e⟩
  · rw [e, e]
  · rw [e m rfl, e]; exacts [by simp only [Function.update_idem], rfl]
theorem state_noted (Γ H E) (m : Mem p π) (mv : Move p π) : (noted z Γ H E m mv).state = m.state := by
  rcases noted_cases (z := z) Γ H E m mv with e | ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, e⟩
  · rw [e]
  · rw [e m rfl]
variable [Inhabited π.kem.EK]
omit [Inhabited π.kem.EK] in
theorem Like.trans {x y w : Proc p π} (h : Like x y) (h' : Like y w) : Like x w :=
  ⟨h'.party.trans h.party, h'.duty.trans h.duty, h'.slot.trans h.slot, h'.nonce.trans h.nonce, h'.spare.trans h.spare, fun _ q => h'.said (h.said q),
    fun b hb => let ⟨a, c, d⟩ := h.batch b hb; let ⟨a', c', d'⟩ := h'.batch b a; ⟨a', c'.trans c, d'.trans d⟩, h'.halted ∘ h.halted, h'.told ∘ h.told⟩
omit [Inhabited π.kem.EK] in
theorem Grow.trans {m' m'' : Mem p π} (G : Grow z m m') (G' : Grow z m' m'') : Grow z m m'' :=
  ⟨G.links.trans G'.links, G.seeds.trans G'.seeds, fun x hx => let ⟨y, hy, k⟩ := G.procs x hx; let ⟨w, hw, k'⟩ := G'.procs y hy; ⟨w, hw, k.trans k'⟩,
    G.disk.trans G'.disk, fun _ q => G'.approved (G.approved q), fun _ q => G'.dealt (G.dealt q),
    fun a x d => let ⟨y, hy, _⟩ := G.dealerAt d; (G'.streams a y hy).trans (G.streams a x d),
    fun a x d t => let ⟨y, hy, k⟩ := G.dealerAt d; (G'.gifts a y hy (k.told t)).trans (G.gifts a x d t)⟩
/-- The shares of a release are noted at the address of a giver that has not sent them. -/
theorem Sound.note {ν inlaid} (S : Sound T z ν inlaid enc m l) (hν : Nonces p ν) (hc : ¬ Clash l) (Γ H E) (mv : Move p π) :
    Grow z m (Lifted.noted z Γ H E m mv) ∧ Sound T z ν inlaid enc (Lifted.noted z Γ H E m mv) l := by
  rcases noted_cases (z := z) Γ H E m mv with e | ⟨n, x, b, v, k, a, cs, share, -, hx, hb, hp, hj, e⟩
  · rw [e]; exact ⟨.refl m, S⟩
  rw [e m rfl]
  have d := dealerAt_self (List.mem_of_getElem? hx) hb
  have G : Grow z m { m with gifts := Function.update m.gifts (b.sid, x.num x.party) share } :=
    ⟨.refl _ _, List.prefix_refl _, fun x h => ⟨x, h, .refl x⟩, List.prefix_refl _, fun _ => id, fun _ => id, fun _ _ _ => rfl, fun a y hy t =>
      Function.update_of_ne (by rintro rfl; exact tell_once hj hp (S.dealerAt_eq hν hc hy d ▸ t)) _ _⟩
  refine ⟨G, S.grow G (.refl l) (fun _ _ => .inl) (fun _ => .inl) (S.seeded (fun _ => id) rfl rfl) (S.shelved G (fun _ => id) rfl) (fun _ => .inl)
    (fun _ => .inl) fun a' => ?_⟩
  by_cases q : a' = (b.sid, x.num x.party)
  · exact .inr ⟨x, q ▸ d, a, cs, hj⟩
  · exact .inl (Function.update_of_ne q _ _)
theorem Sound.through {ν inlaid} {m' : Mem p π} (G : Grow z m m') (h : Grow z m m' → Sound T z ν inlaid enc m' l) :
    Grow z m m' ∧ Sound T z ν inlaid enc m' l := ⟨G, h G⟩
/-- No process has dealt at the address of a new dealer. -/
theorem Sound.fresh {ν inlaid A} (S : Sound T z ν inlaid enc m l) (hν : Nonces p ν) (af : After T l l' A) (hc : ¬ Clash l') {n : ℕ} {x M a o}
    (hx : m.state.procs[n]? = some x) (ok : listV T z enc m.book x M a o) (hA : listNode x M o ∈ A) (y) :
    ¬ DealerAt m.state (T.hash (listNode x M o), x.num x.party) y := fun hy => by
  have F := S.procs n x hx
  obtain ⟨b₀, hb₀, e⟩ := hy.1.batch
  obtain ⟨n', hn', F'⟩ := S.fine hy.1.1
  obtain ⟨e₁, e₂, -⟩ := Node.list.inj (same hc (af.1.subset (F'.listed b₀ hb₀).1) (by rw [e]; exact af.2.1 _ hA))
  have w := S.job_eq (fun q => hc (q.mono af.1.subset)) hy.1.1 (List.mem_of_getElem? hx) e₁
  rw [w.who] at e₂
  have e₃ := Reading.hellos_inj F.ok (w.who ▸ F'.within b₀ hb₀) ok.2.2.1 e₂
  have e₄ : y.party = x.party := F.num_inj (w.who ▸ F'.member) F.member (w.num ▸ hy.2)
  have h₂ := (F'.listed b₀ hb₀).2.1
  rw [e₃, e₄, ok.2.1] at h₂
  cases hν n n' F.honest.2.1 F'.honest.2.1 (by rw [← F.honest.2.2, ← F'.honest.2.2]; exact (Prod.mk.inj (Option.some.inj h₂)).1)
  cases hx.symm.trans hn'; rw [ok.1] at hb₀; cases hb₀
theorem deal_kept (S : Sound T z (nth ω.2) (g = 3) enc m l) (he : Function.Injective enc) (hν : Nonces p (nth ω.2)) {n x}
    (hx : m.state.procs[n]? = some x) (M a o) :
    Leaves (fun y => Clash y.2.2 ∨ Grow z m y.2.1 ∧ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2) (onT T (dealAt g z ω enc n x M a o m l)) := by
  have F := S.procs n x hx
  have hm := List.mem_of_getElem? hx
  unfold dealAt
  rw [onT_bind]
  refine Late.leaves_seq (leaves_inside (P := fun y => Wraps z m.book y.2 ∧ After T l y.1.2 (if y.1.1.isSome then listA x M o else ∅) ∧
    ∀ r ∈ y.1.1, listV T z enc m.book x M a o ∧ r.1 = T.hash (listNode x M o) ∧ sizedV x M o r.2 ∧ ∀ j, r.2 j = if (M j).isSome ∧ (o j x.party).isNone then
      linkOf z m.state.seeds y.2 x.slot x.party x.duty.purpose x.duty.who.com (x.duty.who.keys j) else none) (w_checkList enc _ x M a o l))
    fun ⟨⟨r, l₁⟩, b₁⟩ ⟨wr, a₁, hr⟩ => ?_
  rcases r with _ | ⟨sid, links⟩
  · exact Post.signs S a₁ (s := m.state) ⟨rfl, rfl, rfl, fun _ => id, wr.holding _⟩ fun a ha => .inl (wr.signed ▸ ha)
  obtain ⟨ok, hs, sized, lk⟩ := hr _ rfl
  replace a₁ : After T l l₁ (listA x M o) := a₁
  dsimp only at hs sized lk wr ⊢
  rw [onT_bind]
  refine Late.leaves_seq (leaves_keysAt x sid M) fun k hk u => ?_
  let m' : Mem p π := { m.deals x sid M (fun l t => x.duty.who.com.at (trim (x.duty.rows M) (dealt ω.1 x.duty.who.com n) t) l -
    gaps (x.duty.rows M) x.duty.who.com (listed M) x.party u l t) with book := b₁ }
  let B : Batch p π := ⟨sid, M, {y | (o y.1 y.2).isSome}⟩
  let y₀ : Proc p π := { x with out := k.1, coins := k.2 }
  show Leaves _ (onT T (inside z _ _ m' (logged _ l₁) >>= _))
  rw [onT_bind]
  refine Late.leaves_seq (P := fun y : ((Sent p π × Proc p π) × Log p π) × Book p.N π => Clash y.1.2 ∨
    Grow z m { m' with book := y.2, state := { m.state with procs := m.state.procs.set n y.1.1.2 } } ∧ Sound T z (nth ω.2) (g = 3) enc
    { m' with book := y.2, state := { m.state with procs := m.state.procs.set n y.1.1.2 } } y.1.2) (leaves_inside ?_) fun ⟨⟨⟨_, _⟩, _⟩, _⟩ h => h
  refine .gives (Gives.each (A := fun _ => ∅) (a := streamAt T z (nth ω.2) (g = 3) m' y₀ B) fun j => ?_) fun l₂ a₂ => ?_
  · unfold streamAt; split
    exacts [(Gives.ask _).map _, .pure _]
  refine .gives (gives_parcels x sid M o links k _) fun l₃ a₃ => .gives (gives_gamma _ _ _) fun l₄ a₄ => ?_
  have pe := parcelV_eq (T := T) (ν := nth ω.2) (inlaid := g = 3) (m := m') (sid := sid) (y := y₀) rfl lk
  refine (W.signOn enc F.honest.1 _ _ (Q := fun σ b l₅ => ∃ h, After T l₄ l₅ {.head sid (x.num x.party) (h.lines x.duty.who.com)} ∧
    h = headAt T z (nth ω.2) (g = 3) m' y₀ B ∧
    b = { b₁ with signed := (x.party, enc (.header, T.hash (.head sid (x.num x.party) (h.lines x.duty.who.com)))) :: b₁.signed }) fun σ l₅ a₅ =>
      ⟨_, a₅, by unfold headAt; rw [← pe]; rfl, rfl⟩).bind fun σ b l₅ ⟨h, a₅, eh, eb⟩ => .pure ?_
  by_cases hc : Clash l₅
  · exact .inl hc
  have af := (((a₁.trans a₂).trans a₃).trans a₄).trans a₅
  have fresh := S.fresh hν af hc hx ok (.inl (.inl (.inl (.inl (.inl rfl)))))
  obtain ⟨hb, hM, within, hv⟩ := ok
  have hl : (listNode x M o, sid) ∈ l₅ := hs ▸ af.2.1 _ (.inl (.inl (.inl (.inl (.inl rfl)))))
  rw [← hs] at fresh
  subst eb
  refine .inr ?_
  generalize hy : ({ x with
    batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := _, mine := _ } : Proc p π) = y
  replace hy : y = { y₀ with
      batch := some B, own := some (headAt T z (nth ω.2) (g = 3) m' y₀ B, parcelAt T z (nth ω.2) (g = 3) m' y₀ B)
      mine := fun t => x.duty.who.com.at (polyAt T z (nth ω.2) (g = 3) m' y₀ B t) x.party } := by
    rw [← hy]; unfold headAt; rw [← pe]; rfl
  dsimp only
  generalize hb₂ : ({ b₁ with signed := _ } : Book p.N π) = b₂
  have bk : b₂.shown = b₁.shown ∧ b₂.wraps = b₁.wraps ∧
      b₂.signed = (x.party, enc (.header, T.hash (.head sid (x.num x.party) (h.lines x.duty.who.com)))) :: m.book.signed := by
    rw [← hb₂, ← wr.signed]; exact ⟨rfl, rfl, rfl⟩
  have last := Lasting.of_eq (z := z) (σ := m.state.seeds) ⟨bk.1, bk.2.1⟩
  have ym : y ∈ m.state.procs.set n y := List.mem_of_getElem? (i := n) (by simp [(List.getElem?_eq_some_iff.1 hx).1])
  have like : Like x y := by rw [hy]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => id, fun _ h => by simp [hb] at h, id, id⟩
  have yb : y.batch = some B := by rw [hy]
  refine Sound.through (m := m) ⟨(wr.stays _).trans last, List.prefix_refl _, like_set hx like, List.prefix_refl _, fun _ => id,
    List.subset_cons_self _ _, fun a w hw => Function.update_of_ne (by rintro rfl; exact fresh w hw) _ _, fun _ _ _ _ => rfl⟩ fun G =>
    S.grow G af (fun k w h => ?_) (fun a ha => (List.mem_cons.1 (bk.2.2 ▸ ha)).elim (fun e => .inr ?_) .inl)
    (S.seeded af.1.subset rfl (bk.1.trans wr.shown)) (S.shelved G af.1.subset rfl)
    (fun a ha => (List.mem_cons.1 ha).elim (fun e => .inr ⟨y, ?_, ?_⟩) .inl) (fun _ => .inl) fun _ => .inl rfl
  · refine (get_set h).imp id ?_
    rintro ⟨rfl, rfl⟩
    have F₁ := F.stay G af.1.subset hm
    have idle := F.idle hb
    have linked (j) (hj : (M j).isSome) (no : (j, x.party) ∉ B.objections) : ∃ e, linkFor z m' y₀ (x.duty.who.keys j) = some e := by
      have no : ¬ (o j x.party).isSome := fun q => no (mem_filter.2 ⟨mem_univ _, q⟩)
      have := (sized.2.2 j hj).resolve_left no
      rw [lk, if_pos ⟨hj, by simpa using no⟩] at this
      exact Option.isSome_iff_exists.1 this
    obtain ⟨c₁, c₂, c₃⟩ := made_congr (T := T) (ν := nth ω.2) (inlaid := g = 3) (x := y₀) (y := w) (b := B) (m := m')
      (m' := { m' with book := b₂, state := { m.state with procs := m.state.procs.set k w } }) (by rw [hy]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      ⟨⟨_, List.mem_cons_self, rfl⟩, ⟨_, List.mem_cons_self, rfl⟩⟩ rfl fun j hj no => by
        obtain ⟨e, q⟩ := linked j hj no
        rw [q, hy]; exact last _ _ _ _ _ _ q
    subst hy
    refine ⟨F.honest, F₁.task, F.member, F.covers, F.slot, F.share, F₁.newcomers, fun h => (by cases h), fun b h => ?_, fun b h => ?_, fun b h => ?_,
      fun b h => ?_, F.objected, fun b _ i _ k hk => ?_, fun b _ i hk => ?_, fun b _ d hd => ?_, fun b _ d hd => ?_, F.seen, F.dealers, F₁.approved⟩
    · cases h
      refine ⟨hl, hM, sized.1, sized.2.1, fun i hi e he' => ?_, fun e he' => ?_,
        fun j hj => or_iff_not_imp_left.2 fun no => ?_⟩
      · have he' : M i = some e := he'
        have := hv.1 i; rw [he'] at this
        obtain ⟨w, hw, h₁, h₂, h₃⟩ := S.hello he af hc hi (.inl (.inl (.inl (.inl (.inr (.inl ⟨i, e, he', rfl⟩)))))) this
        obtain ⟨w', hw', k⟩ := G.procs w hw
        exact ⟨w', hw', k.party.trans h₁, k.duty ▸ h₂, by rw [k.nonce, k.spare]; exact h₃⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (mem_filter.1 he').2
        have := hv.2 e.1 e.2; rw [ht] at this
        refine ⟨this.2.1, this.2.2.1, this.2.2.2, or_iff_not_imp_left.2 fun h => S.objection he af hc hm h (within _ this.2.2.2) ?_ this.1⟩
        exact .inl (.inl (.inl (.inl (.inr (.inr ⟨e.1, e.2, by rw [ht]; rfl, rfl⟩)))))
      · obtain ⟨e, q⟩ := linked j hj no
        exact Option.isSome_iff_exists.2 ⟨e, last _ _ _ _ _ _ q⟩
    · cases h; exact within
    · cases h
      rw [c₁, c₂, c₃]
      exact ⟨hk, rfl, rfl, fun j hj => af.2.1 _ (.inl (.inl (.inr ⟨j, hj, by rw [← pe]; rfl⟩)))⟩
    · cases h; exact List.mem_cons_self
    · exact absurd hk (by simp [y₀, idle.2.2.2.2.1])
    · exact absurd hk (by simp [y₀, idle.2.2.2.2.1])
    · exact absurd hd (by simp [y₀, idle.2.2.1])
    · exact absurd hd (by simp [y₀, idle.2.2.1])
  · subst e
    refine ⟨F.honest.1, _, _, rfl, y, ym, like.party, B, yb, (_, _), by rw [hy]; rfl, ?_⟩
    rw [like.num, like.duty, ← eh]; exact af.2.1 _ (.inr rfl)
  · rw [e, ← like.num, ← like.party]; exact dealerAt_self ym yb
  · rw [e, like.num, like.duty]; rfl
theorem move_after (mat Γ H E) (mv : Move p π) : Leaves (fun y => l <:+ y.2.2) (onT T (moveAt g z ω enc mat Γ H E mv m l)) := by
  have ins {α : Type} (m : Mem p π) (c : Code p π α) (l) : Leaves (fun y => l <:+ y.1.2) (onT T (inside z (nth ω.2) (g = 3) m (logged c l))) :=
    leaves_inside ((W.after c _ l).mono fun _ _ _ a => a.1)
  unfold moveAt
  split
  · unfold dealAt
    rw [onT_bind]
    refine Late.leaves_seq (ins _ _ _) fun ⟨⟨o, l₁⟩, _⟩ h => ?_
    rcases o with _ | ⟨sid, links⟩
    · exact h
    · intro k u
      show Leaves _ (onT T (inside z _ _ _ (logged _ l₁) >>= _))
      rw [onT_bind]
      exact Late.leaves_seq (ins _ _ _) fun ⟨⟨⟨_, _⟩, _⟩, _⟩ h' => h.trans h'
  · rw [onT_map]; exact Late.leaves_seq (ins _ _ _) fun _ h => h
theorem move_kept (S : Sound T z (nth ω.2) (g = 3) enc m l) (he : Function.Injective enc) (hν : Nonces p (nth ω.2)) (hz : Apart z) (hc₀ : ¬ Clash l)
    (mat Γ H E) (mv : Move p π) :
    Leaves (fun y => Clash y.2.2 ∨ Grow z m y.2.1 ∧ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2) (onT T (moveAt g z ω enc mat Γ H E mv m l)) := by
  unfold moveAt
  split
  · exact deal_kept S he hν ‹_› _ _ _
  rename_i mv _ _ hd
  have tw := noted_twice (z := z) Γ H E m mv
  obtain ⟨G₀, S⟩ := S.note hν hc₀ Γ H E mv
  refine leaves_mono (P := fun y : Sent p π × Mem p π × Log p π => Clash y.2.2 ∨ Grow z (noted z Γ H E m mv) y.2.1 ∧ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2)
    (fun _ h => h.imp id fun h => ⟨G₀.trans h.1, h.2⟩) ?_
  clear G₀
  rw [← state_noted (z := z) Γ H E m mv] at hd ⊢
  generalize noted z Γ H E m mv = m at S tw hd ⊢
  dsimp only
  rw [onT_map]
  refine Late.leaves_seq (P := fun y : ((Sent p π × State p π) × Log p π) × Book p.N π => Post T z (nth ω.2) (g = 3) enc m y.1.1.2 y.2 y.1.2 ∧
      ∀ n τ, mv = .disclose n τ → Clash y.1.2 ∨ (y.1.1.1.keys ≠ [] → ∀ x ∈ m.state.procs[n]?, x.halted = true))
    (leaves_inside ?_) fun y h => or_iff_not_imp_left.2 fun hc => ?_
  · obtain ⟨mv', A, h, e, e₂, e₃⟩ : ∃ mv' A, Gives T z (nth ω.2) (g = 3) m m.book (if g.val < 2 then pure mv else sieve Γ H E m mv) mv' A ∧
        (∀ n M a o, mv' = .deal n M a o → mv' = mv) ∧ (∀ n τ, mv = .disclose n τ → ∃ τ', mv' = .disclose n τ') ∧
        ∀ n, mv' = .release n → mv' = mv := by
      split
      exacts [⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩, fun _ _ => rfl⟩, gives_sieve Γ H E _ mv]
    have e₀ : ∀ f : Move p π → Code p π (Sent p π × State p π), (if g.val < 2 then pure mv >>= f else sieve Γ H E m mv >>= f) =
        (if g.val < 2 then pure mv else sieve Γ H E m mv) >>= f := fun f => by split <;> rfl
    erw [e₀]
    refine .gives h fun l₁ a₁ => leaves_both (w_drive (Post.sound S a₁) he hz mat Γ H E mv' (fun n M a o e' => ?_) fun n e' => by rw [e₃ n e', tw]) ?_
    · cases (e n M a o e').symm.trans e'
      by_contra hn
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn
      exact hd n M a o x rfl hx
    · by_cases d : ∃ n τ, mv = .disclose n τ
      · obtain ⟨n, τ, rfl⟩ := d
        obtain ⟨τ', rfl⟩ := e₂ n τ rfl
        exact leaves_mono (fun y h n' τ'' e => by cases e; exact h) (w_disclose (Post.sound S a₁) mat Γ H E n τ')
      · exact leaves_all _ fun _ n τ e => (d ⟨n, τ, e⟩).elim
  obtain ⟨G, S'⟩ := h.1.resolve_left hc
  refine And.imp_left G.trans <| Sound.through (m := { m with state := y.1.1.2, book := y.2 }) ⟨.refl _ _, List.prefix_refl _, fun x h => ⟨x, h, .refl x⟩,
    List.prefix_refl _, fun _ => id, fun _ => id, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ fun G' => S'.grow G' (.refl _) (fun _ _ => .inl) (fun _ => .inl)
    (S'.seeded (fun _ => id) rfl rfl) (S'.shelved G' (fun _ => id) rfl) (fun _ => .inl) (fun a ha => ?_) fun _ => .inl rfl
  dsimp only at ha
  split_ifs at ha with c
  · refine (List.mem_append.1 ha).symm.imp id fun ha => ?_
    simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨x, hx, b, hb, rfl⟩ := ha
    obtain ⟨n, τ, rfl⟩ : ∃ n τ, mv = .disclose n τ := by cases mv <;> first | exact ⟨_, _, rfl⟩ | cases c.1
    obtain ⟨w, hw, k⟩ := G.dealerAt (dealerAt_self (List.mem_of_getElem? hx) hb)
    exact ⟨w, hw, k.halted ((h.2 n τ rfl).resolve_left hc c.2 x hx)⟩
  · exact .inl ha
/-- A process whose address is opened has halted. -/
theorem Sound.halted {ν inlaid} (S : Sound T z ν inlaid enc m l) (hν : Nonces p ν) (hc : ¬ Clash l) {x b} (hx : x ∈ m.state.procs)
    (hb : x.batch = some b) (h : (b.sid, x.num x.party) ∈ m.opened) : x.halted = true := by
  obtain ⟨y, hy, hh⟩ := S.closed _ h
  rwa [S.dealerAt_eq hν hc (dealerAt_self hx hb) hy]
omit [Inhabited π.kem.EK] in
theorem kept : Kept := by
  intro p π _ g z ω enc mat Γ H E T x s he hν hz
  have stay {β : Type} (c : Tabs p π β) : Leaves (fun y : β × Mem p π × Log p π => s.2 <:+ y.2.2 ∧ (Clash s.2 ∨ Touch z s.1.book → y.2 = s) ∧
      (Sound T z (nth ω.2) (g = 3) enc s.1 s.2 → Clash y.2.2 ∨ Touch z y.2.1.book ∨ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2))
      (onT T ((·, s) <$> c)) := by
    rw [onT_map]; exact leaves_bind_all _ fun _ => ⟨List.suffix_refl _, fun _ => rfl, fun h => .inr (.inr h)⟩
  rcases x with x | mv
  · cases x <;> first | exact stay _ | exact ⟨List.suffix_refl _, fun _ => rfl, fun h => .inr (.inr h)⟩
  · unfold host
    dsimp only
    split
    · exact ⟨List.suffix_refl _, fun _ => rfl, fun h => .inr (.inr h)⟩
    rename_i go
    rw [onT_map]
    have kept : Leaves (fun y => Sound T z (nth ω.2) (g = 3) enc s.1 s.2 → Clash y.2.2 ∨ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2)
        (onT T (moveAt g z ω enc mat Γ H E mv s.1 s.2)) := by
      by_cases S : Sound T z (nth ω.2) (g = 3) enc s.1 s.2
      · exact leaves_mono (fun _ h _ => h.imp id And.right) (move_kept S he (apart_of hν) hz (not_or.1 go).1 mat Γ H E mv)
      · exact leaves_all _ fun _ h => (S h).elim
    refine Late.leaves_seq (leaves_both (move_after mat Γ H E mv) kept) fun y h => ?_
    show _ ∧ _
    by_cases c : Clash y.2.2 ∨ Touch z y.2.1.book
    · simp only [if_pos c]; exact ⟨h.1, fun q => (go q).elim, fun _ => c.imp id .inl⟩
    · simp only [if_neg c]; exact ⟨h.1, fun q => (go q).elim, fun S => (h.2 S).imp id .inr⟩
end Gyre.Records.Typed.Lifted
