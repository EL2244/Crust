import MoulinTables.Proof.Use.Once
import MoulinTables.Proof.Three

/-! # The strong rules of use, under a fixed hash -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {k : Public} {B B' : Book p}

abbrev strongUser (Q : ℕ) (H : Bytes → Out) (k : Public) : Monitor p :=
  ⟨Seen₃ p, fun x r => r = H x, fun s x => s.Rules Q x.use, fun s x r s' => ∃ o, s.Gives H k x r o ∧ s' = s.note x.use (x.up r) o⟩
theorem Abides.keeps {α : Type} {P} {c : Code p α} {s} (h : Abides (strongUser Q H k) P c s) : Keeps Q H k c s := by
  induction c generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact ih _ (h _ rfl)
    | inr x => exact ⟨h.1, fun r o e => ih r (h.2 r _ ⟨o, e, rfl⟩)⟩

theorem Book.Left.fades {l i} (h : Left C' B l i) (f : Fades C C' B B') : Left C' B' l i := by
  obtain ⟨j, a, b, c, d, e⟩ := h
  refine ⟨j, a, b, f.called ▸ c, by_contra fun z => ?_, f.called ▸ e⟩
  obtain ⟨o, z⟩ := Option.ne_none_iff_exists'.1 z
  rw [(f.lists j _ o z).1] at d; cases d
theorem Book.Left.send {l i j n o f} (h : Left C' B l i) (hn : l.base ∈ B.called j → B.lists j l.coin = none → l.coin ≠ n)
    (ho : o.view.list.coin = n) : Left C' ((B.setMarks j f).send j n o) l i := by
  obtain ⟨t, a, b, c, d, e⟩ := h
  refine ⟨t, a, b, (send_called ..).2 (.inr c), ?_, fun v x y => ?_⟩
  · rw [send_lists, if_neg]; exact d
    rintro ⟨rfl, z⟩; exact hn c d z
  · rcases (send_called ..).1 x with ⟨rfl, rfl⟩ | x
    exacts [(hn c d (y ▸ ho)).elim, e v x y]

/-- Pick gave `c` on the shift that the table holds. -/
def PickedAt (H : Bytes → Out) (k : Public) (l : Listing p) (κ : Toss) (i : ℕ) (c : Option Chal) (s : Seen₃ p) : Prop :=
  ∀ x : Position, l.positions[i]? = some x → ∃ y, s.shifts (κ, l, i) = some y ∧ c = pickAt (p := p) H k l.msg x.commit y
/-- The record of a complete list. -/
def Entered (H : Bytes → Out) (k : Public) (r : Record p) (s : Seen₃ p) (n : Name) : Prop :=
  ∃ picks, s.lists n = some ⟨r.list, picks, r.asked, r.passed⟩ ∧ picks.length = r.list.positions.length ∧
    (∀ i c, picks[i]? = some c → PickedAt H k r.list r.toss i c s) ∧
    ∀ (i : ℕ) (y : Chal × Fp), r.masks[i]? = some y → r.true ∨ i < r.ready → picks[i]? = some (some y.1)
structure Linked (C' : Finset p.Party) (H : Bytes → Out) (k : Public) (B : Book p) (s : Seen₃ p) : Prop where
  key : ∀ k', B.key = some k' → k' = k
  covers : ∀ a, s.covers a ≠ none ↔ .attempt a ∈ B.made
  faces : ∀ κ, s.faces κ ≠ none ↔ .kit κ ∈ B.made
  coins : ∀ n, n ∈ s.coins ↔ .coin n ∈ B.made
  commits : ∀ a, s.commits a ≠ none ↔ a ∈ B.committed
  tries : s.tries = B.tries
  none : ∀ n, B.records n = none → s.lists n = none
  some : ∀ n r, B.records n = some r → Entered H k r s n
  masks : Masked B s.masks
  home : ∀ n r i κ, B.records n = .some r → r.list.At i (.kit κ) → s.home κ = .some (n, i) ∨ B.Dead r.list i ∧ Left C' B r.list i

theorem wide (ok : p.Ok) (hC : #C ≤ p.f) (split : Split p) (a) : (split.moves C a).Wide .three := by
  obtain ⟨d₁, d₂, w₁, w₂⟩ := ok.widths
  have (S : Finset p.Party) (T : ℕ) (d V : ℝ) (hS : #S = T) (hd : 0 ≤ d) (h : V ≤ (T - p.f : ℕ) * d ^ 2) :
      0 ≤ √(#(S \ C)) * d ∧ V ≤ (√(#(S \ C)) * d) ^ 2 := by
    have := le_card_sdiff C S
    refine ⟨by positivity, h.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    gcongr; omega
  exact ⟨fun i => this _ _ _ _ ((ok.panels a).1 i) d₁ w₁, fun i => this _ _ _ _ ((ok.panels a).2 i) d₂ w₂⟩
theorem idx_kit {l : Listing p} (nd : l.items.Nodup) {κ} :
    (∀ i, l.At i (.kit κ) → (l.positions.map (·.kit)).idxOf? κ = some i) ∧ (.kit κ ∉ l.items → (l.positions.map (·.kit)).idxOf? κ = none) := by
  have back {i} (e : (l.positions.map (·.kit)).idxOf? κ = some i) : l.At i (.kit κ) := by
    obtain ⟨h, e, -⟩ := List.idxOf?_eq_some_iff.1 e
    rw [List.length_map] at h
    exact ⟨l.positions[i], List.getElem?_eq_getElem h, .inr (by rw [← e, List.getElem_map])⟩
  refine ⟨fun i a => ?_, fun a => ?_⟩
  · cases e : (l.positions.map (·.kit)).idxOf? κ with
    | none =>
      obtain ⟨x, hx, rfl⟩ := a.kit
      exact (List.idxOf?_eq_none_iff.1 e (List.mem_map.2 ⟨x, List.mem_of_getElem? hx, rfl⟩)).elim
    | some j => rw [(back e).unique nd a]
  · cases e : (l.positions.map (·.kit)).idxOf? κ with
    | none => rfl
    | some j => exact (a (Listing.mem_items.2 ⟨j, back e⟩)).elim
theorem PickedAt.plus {o} {l κ i c l' κ' i' y} {s : Seen₃ p} (h : PickedAt H k l κ i c s) (g : s.Gives H k (.plus κ' l' i') y o) :
    PickedAt H k l κ i c (s.note (.plus κ' l' i') y o) := fun x e =>
  let ⟨y', a, b⟩ := h x e
  ⟨y', by
    show update s.shifts _ _ _ = _
    rw [update_apply]; split_ifs with z
    exacts [congrArg _ (g y' (z ▸ a)), a], b⟩
theorem Linked.plus {s κ l i y o} (h : Linked C' H k B s) (g : s.Gives H k (.plus κ l i) y o) : Linked C' H k B (s.note (.plus κ l i) y o) :=
  { h with some := fun n r e => let ⟨ps, a, b, c, d⟩ := h.some n r e; ⟨ps, a, b, fun i c' e => (c i c' e).plus g, d⟩ }

theorem follows_strong (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) :
    Follows (strongUser Q H k) C C' Q k (Linked C' H k) (PickedAt H k) where
  fades _ f a b c d h := ⟨d ▸ h.key, a ▸ h.covers, a ▸ h.faces, a ▸ h.coins, b ▸ h.commits, c ▸ h.tries, f.records ▸ h.none, f.records ▸ h.some,
    ⟨f.records ▸ h.masks.source, f.records ▸ h.masks.value⟩, fun n r i κ x y => (h.home n r i κ (f.records ▸ x) y).imp id
      fun z => ⟨by simpa only [Dead, f.records] using z.1, z.2.fades f⟩⟩
  nonce {B s a _} _ h e := ⟨by_contra fun z => e ((h.covers a).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    covers := fun a' => by have := h.covers a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, Ask.use]
    faces := fun _ => (h.faces _).trans (by simp), coins := fun _ => (h.coins _).trans (by simp), masks := { h.masks with } }⟩
  kit {B s κ _} _ h e := ⟨by_contra fun z => e ((h.faces κ).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    faces := fun a' => by have := h.faces a'; by_cases z : a' = κ <;> simp_all [Seen.note, Seen.after, Ask.use]
    covers := fun _ => (h.covers _).trans (by simp), coins := fun _ => (h.coins _).trans (by simp), masks := { h.masks with } }⟩
  coin {B s n} _ h e := ⟨fun z => e ((h.coins n).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    coins := fun a' => by have := h.coins a'; simp_all [Seen.note, Seen.after, Ask.use]
    covers := fun _ => (h.covers _).trans (by simp), faces := fun _ => (h.faces _).trans (by simp), masks := { h.masks with } }⟩
  commit {B s a split} _ h m e lt sums :=
    have hc := (card_le_card hC).trans hf
    ⟨⟨(h.covers a).2 m, by_contra fun z => e ((h.commits a).1 z), h.tries ▸ lt, ⟨hc, sums⟩, wide ok hc split a⟩, fun _ _ ⟨_, _, e⟩ => e ▸ { h with
      commits := fun a' => by have := h.commits a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, Ask.use]
      tries := congrArg (· + 1) h.tries, masks := { h.masks with } }⟩
  plus h := ⟨trivial, fun _ _ ⟨_, g, e⟩ => e ▸ h.plus g⟩
  list {B s j l} hs h t := { h with
    masks := { h.masks with }
    home := fun n r i κ x y => (h.home n r i κ x y).imp id fun z => ⟨z.1, z.2.send (fun c _ => hs.toLocal.fresh t c) rfl⟩ }
  step {B s j n o toss reply more chals} hs h ho := { h with
    masks := { h.masks with }
    home := fun m r i κ x y => (h.home m r i κ x y).imp id fun z => ⟨z.1, z.2.send (fun _ c d => by rw [d, ho] at c; cases c) (hs.opened j n o ho).2.1⟩ }
  complete {B s j l} hs h t a := by
    have un := hs.untossed ok hC hf t a
    refine ⟨⟨(h.coins _).2 (hs.honest j _ (by simp [t.coin])).2, h.none _ un, t.valid.2.2.2.1, t.valid.2.2.2.2, fun x hx => ?_⟩,
      fun κ _ ⟨o, ⟨len, g⟩, e⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      have m₁ := Listing.mem_items.2 ⟨i, Listing.at_attempt hi⟩; have m₂ := Listing.mem_items.2 ⟨i, Listing.at_kit hi⟩
      refine ⟨(h.commits _).2 (hs.free j _ (t.items _ m₁)), (h.faces _).2 (hs.honest j _ (by simp [t.items _ m₂])).2, by_contra fun e => ?_,
        fun n e i' y z₁ z₂ z₃ => ?_⟩
      · obtain ⟨n, r, i', b₁, b₂, b₃⟩ := h.masks.source _ e
        exact absurd ((hs.earlier ok hC hf t a b₁ b₂ m₂).2 _ rfl).1 (not_le.2 b₃)
      · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 fun w => by rw [h.none n w] at z₁; cases z₁
        obtain ⟨ps, w, -⟩ := h.some n r hr
        obtain rfl := Option.some.inj (w.symm.trans z₁)
        have rn := (hs.records n r hr).1
        rcases z₃ with z | z
        exacts [(hs.earlier ok hC hf t a hr (Listing.at_attempt z₂) (z ▸ m₁)).1.passed (rn ▸ hr),
          (hs.earlier ok hC hf t a hr (Listing.at_kit z₂) (z ▸ m₂)).1.passed (rn ▸ hr)]
    · subst e
      have rc (m) : Book.records { (B.listed j l).note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed } m =
          if m = l.coin then some { list := l, toss := κ } else B.records m := note_records ..
      refine { h with none := fun n e => ?_, some := fun n r e => ?_, masks := h.masks.note rfl (.inl ⟨un, rfl⟩), home := fun n r i κ' e y => ?_ }
      · rw [rc] at e; split_ifs at e with z
        exact (update_of_ne z ..).trans (h.none n e)
      · rw [rc] at e; split_ifs at e with z
        · obtain rfl := Option.some.inj e
          refine ⟨o.map (·.2), z ▸ update_self .., by simpa using len, fun i c w x hx => ?_, by simp⟩
          obtain ⟨d, u, rfl⟩ : ∃ d, o[i]? = some d ∧ d.2 = c := by simpa using w
          exact ⟨d.1, by simp [Seen.note, Seen.after, Ask.use, Ask.up, u], (g i x d hx u).1⟩
        · obtain ⟨ps, a₁, a₂, a₃, a₄⟩ := h.some n r e
          refine ⟨ps, (update_of_ne z ..).trans a₁, a₂, fun i c w x hx => ?_, a₄⟩
          obtain ⟨y, b₁, b₂⟩ := a₃ i c w x hx
          exact ⟨y, (if_neg fun u => z ((hs.records n r e).1.symm.trans (congrArg _ u.2))).trans b₁, b₂⟩
      · show ((l.positions.map (·.kit)).idxOf? κ').elim (s.home κ') (fun i => some (l.coin, i)) = _ ∨ _
        rw [rc] at e; split_ifs at e with z
        · obtain rfl := Option.some.inj e
          exact .inl (by rw [(idx_kit t.valid.2.2.2.2).1 i y, z]; rfl)
        · by_cases w : .kit κ' ∈ l.items
          · obtain ⟨d₁, d₂⟩ := hs.earlier ok hC hf t a e y w
            exact .inr ⟨d₁.note rfl (.inl un), (d₂ _ rfl).2⟩
          · rw [(idx_kit t.valid.2.2.2.2).2 w]
            exact (h.home n r i κ' e y).imp id fun u => ⟨u.1.note rfl (.inl un), u.2.send (fun c _ => hs.toLocal.fresh t c) rfl⟩
  pick {B s l κ i} h := by
    unfold MoulinTables.pick
    split
    · next e => exact ⟨h, fun x z => (by cases e.symm.trans z), fun _ _ e => e⟩
    · next x hx =>
      simp only [digest, Abides.seq_iff, Abides.map_iff, Abides.vault_iff, Abides.hash_iff, Abides.pure_iff]
      refine ⟨trivial, fun y s' ⟨o, g, e⟩ a ha b hb => ?_⟩
      subst e ha hb
      refine (Abides.each (M := strongUser Q H k) _ (fun j c => c = sampleInBall (H (take 48 (H (take 64 (H (take 64 (H k.pk.encode) ++ l.msg)) ++
        w1Encode (p.candidate k.1.2 x.commit y j)))))) fun j => ?_).mono fun v _ ⟨e, hv⟩ => e ▸ ⟨h.plus g, fun x' z => ?_, fun _ _ e => e.plus g⟩
      · simp only [challengeOf, Abides.seq_iff, Abides.map_iff, Abides.hash_iff, Abides.pure_iff]
        rintro _ rfl _ rfl; exact ⟨trivial, rfl⟩
      · obtain rfl := Option.some.inj (hx.symm.trans z)
        exact ⟨y, update_self .., by rw [funext hv]; rfl⟩
  masks {B s j n o toss reply more chals r} hs h ho hm hc hr ha pk T _ hT := by
    obtain ⟨rl, rm⟩ := hs.aligned ho hm hc hr ha
    obtain ⟨ps, a₁, a₂, a₃, a₄⟩ := h.some n r hr
    obtain ⟨rn, -, -, -, -, -, rr, -⟩ := hs.records n r hr
    refine (mask_loop (M := strongUser Q H k) (·.masks) (fun s' => ∃ m c, s' = { s with masks := m, calls := c }) ok hC hf hs ho hm hc hr ha h.masks
      ⟨_, _, rfl⟩ (fun s' t x c ⟨m, u, e⟩ e₁ e₂ un => ?_) T (if T then o.chals.length else r.ready)).mono fun D s' ⟨⟨m, u, e⟩, b, c⟩ => ⟨?_, b⟩
    · subst e
      have lt : t < more := hc ▸ (List.getElem?_eq_some_iff.1 e₂).1
      obtain ⟨y, -, w⟩ := pk t c e₂ x e₁
      refine ⟨⟨fit_first w.symm, un, ⟨r.list, ps, r.asked, r.passed⟩, o.chals.length + t, ?_, rn ▸ a₁, x, rl ▸ e₁, rfl, rfl⟩,
        fun D _ ⟨_, _, e⟩ => e ▸ ⟨⟨_, _, rfl⟩, rfl⟩⟩
      exact rn ▸ (h.home n r _ _ hr (rl ▸ Listing.at_kit e₁)).resolve_right fun z =>
        (hs.unmasked ok hC hf ho hm hc hr ha (by omega) (by omega) (Listing.at_kit e₁)).2 (rl ▸ z.2)
    · subst e
      refine { h with none := fun m e => ?_, some := fun m r' e => ?_, masks := c, home := fun m r' i κ e y => ?_ }
      · rw [note_records] at e; split_ifs at e
        exact h.none m e
      · rw [note_records] at e
        by_cases z : m = n
        · rw [if_pos z] at e
          obtain rfl := Option.some.inj e
          refine ⟨ps, z ▸ a₁, a₂, a₃, fun i y w v => ?_⟩
          rcases lt_or_ge i r.masks.length with lt | ge
          · rw [List.getElem?_append_left lt] at w
            by_cases t : T
            · exact a₄ i y w (.inl (hT t).1)
            · exact a₄ i y w (.inr (by simpa [t] using v))
          · have t : T := by_contra fun t => by simp [t] at v; omega
            rw [List.getElem?_append_right ge, List.getElem?_zip_eq_some] at w
            have lt : i - r.masks.length < more := hc ▸ (List.getElem?_eq_some_iff.1 w.1).1
            have li : i < r.list.positions.length := by rw [rl]; omega
            obtain ⟨y₁, b₁, b₂⟩ := pk _ _ w.1 r.list.positions[i] (by rw [← rl, ← List.getElem?_eq_getElem li]; congr 1; omega)
            obtain ⟨y₂, c₁, c₂⟩ := a₃ i ps[i] (List.getElem?_eq_getElem (a₂ ▸ li)) _ (List.getElem?_eq_getElem li)
            rw [(hT t).2, ← rl, show o.chals.length + (i - r.masks.length) = i by omega, c₁] at b₁
            rw [List.getElem?_eq_getElem (a₂ ▸ li), c₂, b₂, Option.some.inj b₁, ← rl]
        · rw [if_neg z] at e; exact h.some m r' e
      · have left {l i} (z : Left C' B l i) : Left C' (B.stepped j n o toss reply more chals) l i :=
          z.send (fun _ c d => by rw [d, ho] at c; cases c) (hs.opened j n o ho).2.1
        rw [note_records] at e
        by_cases z : m = n
        · rw [if_pos z] at e
          obtain rfl := Option.some.inj e
          exact (h.home m r i κ (z ▸ hr) y).imp id fun u => ⟨u.1.note rfl (.inr ⟨r, hr, rfl, fun _ e => e⟩), left u.2⟩
        · rw [if_neg z] at e
          exact (h.home m r' i κ e y).imp id fun u => ⟨u.1.note rfl (.inr ⟨r, hr, rfl, fun _ e => e⟩), left u.2⟩
  ask {B s n r x y} hs h hr hx hy lt hp := by
    obtain ⟨ps, a₁, a₂, a₃, a₄⟩ := h.some n r hr
    have rn := (hs.records n r hr).1
    have hm : s.home x.kit = some (n, r.asked) := (h.home n r _ _ hr (Listing.at_kit hx)).resolve_right fun z => by
      obtain ⟨_, -, d⟩ := z.1.passed (rn ▸ hr); rw [hp] at d; cases d
    refine ⟨⟨h.masks.value n r _ x y hr hx hy, ⟨r.list, ps, r.asked, r.passed⟩, ⟨rn ▸ hm, rn ▸ a₁, x, hx, rfl, rfl⟩, hp, a₄ _ y hy (.inr lt)⟩,
      fun z _ ⟨o, _, e⟩ => ?_⟩
    subst e
    have ls (m) : (s.note (Ask.verdict x.attempt x.kit y.1 y.2).use ((Ask.verdict x.attempt x.kit y.1 y.2).up z) o).lists m =
        if m = n then some ⟨r.list, ps, r.asked + 1, z.map fun _ => r.asked⟩ else s.lists m := by
      by_cases w : m = n
      · simp [Seen.note, Seen.after, Ask.use, Ask.up, hm, w, a₁]
      · simp [Seen.note, Seen.after, Ask.use, Ask.up, hm, w, Ne.symm w]
    have dead {l i} (u : B.Dead l i) : (B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }).Dead l i :=
      u.note rfl (.inr ⟨r, hr, rfl, by simp [hp]⟩)
    refine { h with none := fun m e => ?_, some := fun m r' e => ?_, masks := h.masks.note rfl (.inr ⟨r, hr, rfl, rfl⟩), home := fun m r' i κ e v => ?_ }
    · rw [note_records] at e; split_ifs at e with w
      rw [ls, if_neg w]; exact h.none m e
    · rw [note_records] at e; split_ifs at e with w
      · obtain rfl := Option.some.inj e
        exact ⟨ps, by rw [ls, if_pos w], a₂, a₃, a₄⟩
      · obtain ⟨ps', b₁, b₂⟩ := h.some m r' e
        exact ⟨ps', by rw [ls, if_neg w]; exact b₁, b₂⟩
    · rw [note_records] at e; split_ifs at e with w
      · obtain rfl := Option.some.inj e
        exact (h.home m r i κ (w ▸ hr) v).imp id fun u => ⟨dead u.1, u.2⟩
      · exact (h.home m r' i κ e v).imp id fun u => ⟨dead u.1, u.2⟩

theorem strongUse : StrongUse := fun p C C' Q _ A H k ok hC hf => Abides.keeps <|
  Abides.serve (M := strongUser Q H k) (fun B s => B.Sound C C' ∧ Linked C' H k B s) _ (fun x B s h => by
    rcases x with x | x
    · exact fun _ _ => h
    · show Abides _ _ (Book.step C C' Q x B) s
      unfold Book.step
      split
      · next k' e => exact h.2.key k' e ▸ (follows_strong ok hC hf).act ok hC hf h.1 h.2 x
      · split
        · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
          exact ⟨fun _ => h, fun _ => ⟨trivial, fun r _ ⟨_, g, e⟩ => e ▸ ⟨h.1.fades (.grow h.1.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e),
            { h.2 with
              key := fun k' z => g.elim (fun g => by cases g.symm.trans z) fun g => Option.some.inj (z.symm.trans g)
              masks := { h.2.masks with } }⟩⟩⟩
        · exact h) A {} {} ⟨Sound.first ok hC hf, by simp, by simp, by simp, by simp, by simp, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp⟩

end MoulinTables
