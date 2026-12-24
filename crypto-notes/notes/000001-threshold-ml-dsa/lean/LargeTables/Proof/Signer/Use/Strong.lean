import LargeTables.Proof.Signer.Use.Masked
import LargeTables.Proof.Signer.Large

/-! # The strong rules of use, under a fixed hash -/
noncomputable section
namespace LargeTables.Signer.Using
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fit firstAdmitted pickAt)
open MoulinTables.Listing (mem_items at_attempt at_kit)
open MoulinCores (Chal)
variable {p : Profile} {C : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {k : Public} {B B' : Book p}

abbrev strongUser (Q : ℕ) (H : Bytes → Out) (k : Public) : Monitor p :=
  ⟨Seen₁ p, fun x r => r = H x, fun s x => s.Rules Q x.use, fun s x r s' => ∃ o, s.Gives H k x r o ∧ s' = s.note x.use (x.up r) o⟩
theorem Abides.keeps {α : Type} {P} {c : Code p α} {s} (h : Abides (strongUser Q H k) P c s) : Keeps Q H k c s := by
  induction c generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact ih _ (h _ rfl)
    | inr x => exact ⟨h.1, fun r o e => ih r (h.2 r _ ⟨o, e, rfl⟩)⟩

/-- Pick gave `c` on the shift that the table holds. -/
def PickedAt (H : Bytes → Out) (k : Public) (l : Listing p) (κ : p.Toss) (i : ℕ) (c : Option Chal) (s : Seen₁ p) : Prop :=
  ∀ x : Position, l.positions[i]? = some x → ∃ y, s.shifts (κ, l, i) = some y ∧ c = pickAt (p := p.base) H k l.msg x.commit y
/-- The record of a complete list. -/
def Entered (H : Bytes → Out) (k : Public) (r : Record p) (s : Seen₁ p) (n : Name) : Prop :=
  ∃ picks, s.lists n = some ⟨r.list, picks, r.asked, r.passed⟩ ∧ picks.length = r.list.positions.length ∧
    (∀ i c, picks[i]? = some c → PickedAt H k r.list r.toss i c s) ∧
    ∀ (i : ℕ) (y : Chal × Long), r.numbers[i]? = some y → r.true → picks[i]? = some (some y.1)
structure Linked (H : Bytes → Out) (k : Public) (B : Book p) (s : Seen₁ p) : Prop where
  key : ∀ k', B.key = some k' → k' = k
  covers : ∀ a, s.covers a ≠ none ↔ .attempt a ∈ B.made
  faces : ∀ κ, s.faces κ ≠ none ↔ .kit κ ∈ B.made
  coins : ∀ n, n ∈ s.coins ↔ .coin n ∈ B.made
  commits : ∀ a, s.commits a ≠ none ↔ a ∈ B.committed
  tries : s.tries = B.tries
  none : ∀ n, B.records n = none → s.lists n = none
  some : ∀ n r, B.records n = some r → Entered H k r s n
  masks : Masked B s.masks
  home : ∀ n r i κ, B.records n = .some r → r.list.At i (.kit κ) → s.home κ = .some (n, i)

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
    | some j => exact (a (mem_items.2 ⟨j, back e⟩)).elim
theorem PickedAt.plus {o} {l κ i c l' κ' i' y} {s : Seen₁ p} (h : PickedAt H k l κ i c s) (g : s.Gives H k (.plus κ' l' i') y o) :
    PickedAt H k l κ i c (s.note (.plus κ' l' i') y o) := fun x e =>
  let ⟨y', a, b⟩ := h x e
  ⟨y', by
    show update s.shifts _ _ _ = _
    rw [update_apply]; split_ifs with z
    exacts [congrArg _ (g y' (z ▸ a)), a], b⟩
theorem Linked.plus {s κ l i y o} (h : Linked H k B s) (g : s.Gives H k (.plus κ l i) y o) : Linked H k B (s.note (.plus κ l i) y o) :=
  { h with some := fun n r e => let ⟨ps, a, b, c, d⟩ := h.some n r e; ⟨ps, a, b, fun i c' e => (c i c' e).plus g, d⟩ }

/-- A record changes and keeps its list. -/
theorem Linked.note {s n r r'} (h : Linked H k B s) {s' : Seen₁ p} (hr : B.records n = .some r) (e : r'.list = r.list) (c₁ : s'.covers = s.covers)
    (c₂ : s'.faces = s.faces) (c₃ : s'.coins = s.coins) (c₄ : s'.commits = s.commits) (c₅ : s'.tries = s.tries) (c₆ : s'.home = s.home)
    (c₇ : s'.shifts = s.shifts) (ls : ∀ m, m ≠ n → s'.lists m = s.lists m) (en : Entered H k r' s' n) (ms : Masked (B.note n r') s'.masks) :
    Linked H k (B.note n r') s' := by
  refine ⟨h.key, c₁ ▸ h.covers, c₂ ▸ h.faces, c₃ ▸ h.coins, c₄ ▸ h.commits, c₅ ▸ h.tries, fun m x => ?_, fun m t x => ?_, ms, fun m t i κ x y => ?_⟩ <;>
    rw [note_records] at x <;> split_ifs at x with w
  · rw [ls m w]; exact h.none m x
  · obtain rfl := Option.some.inj x; exact w ▸ en
  · obtain ⟨ps, b₁, b₂, b₃, b₄⟩ := h.some m t x
    exact ⟨ps, (ls m w).trans b₁, b₂, by simpa only [PickedAt, c₇] using b₃, b₄⟩
  · obtain rfl := Option.some.inj x
    rw [c₆]; exact h.home m r i κ (w ▸ hr) (e ▸ y)
  · rw [c₆]; exact h.home m t i κ x y

theorem follows_strong (ok : p.Ok) (hf : #C ≤ p.f) : Follows (strongUser Q H k) C Q k (Linked H k) (PickedAt H k) where
  fades h f a b c d := ⟨d ▸ h.key, a ▸ h.covers, a ▸ h.faces, a ▸ h.coins, b ▸ h.commits, c ▸ h.tries, f ▸ h.none, f ▸ h.some,
    ⟨f ▸ h.masks.source, f ▸ h.masks.value⟩, f ▸ h.home⟩
  nonce {B s a} h e := ⟨by_contra fun z => e ((h.covers a).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    covers := fun a' => by have := h.covers a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, Ask.use]
    faces := fun _ => (h.faces _).trans (by simp), coins := fun _ => (h.coins _).trans (by simp), masks := { h.masks with } }⟩
  kit {B s κ} h e := ⟨by_contra fun z => e ((h.faces κ).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    faces := fun a' => by have := h.faces a'; by_cases z : a' = κ <;> simp_all [Seen.note, Seen.after, Ask.use]
    covers := fun _ => (h.covers _).trans (by simp), coins := fun _ => (h.coins _).trans (by simp), masks := { h.masks with } }⟩
  coin {B s n} h e := ⟨fun z => e ((h.coins n).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    coins := fun a' => by have := h.coins a'; simp_all [Seen.note, Seen.after, Ask.use]
    covers := fun _ => (h.covers _).trans (by simp), faces := fun _ => (h.faces _).trans (by simp), masks := { h.masks with } }⟩
  commit {B s a split} h m e lt sums :=
    ⟨⟨(h.covers a).2 m, by_contra fun z => e ((h.commits a).1 z), h.tries ▸ lt, ⟨hf, sums⟩, wide ok hf split a⟩, fun _ _ ⟨_, _, e⟩ => e ▸ { h with
      commits := fun a' => by have := h.commits a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, Ask.use]
      tries := congrArg (· + 1) h.tries, masks := { h.masks with } }⟩
  plus h := ⟨trivial, fun _ _ ⟨_, g, e⟩ => e ▸ h.plus g⟩
  complete {B s j l} hs h t a := by
    have un := hs.untossed ok hf t a
    refine ⟨⟨(h.coins _).2 (hs.honest j _ (by simp [t.coin])).2, h.none _ un, t.valid.2.2.1.trans (by unfold Profile.most; split_ifs <;> omega),
      t.valid.2.2.2, fun x hx => ?_⟩, fun κ _ ⟨o, ⟨len, g⟩, e⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      have m₁ := at_attempt hi; have m₂ := at_kit hi
      refine ⟨(h.commits _).2 (hs.free j _ (t.at m₁)), (h.faces _).2 (hs.honest j _ (by simp [t.at m₂])).2, by_contra fun e => ?_,
        fun n e i' y z₁ z₂ z₃ => ?_⟩
      · obtain ⟨n, r, i', b₁, b₂, -⟩ := h.masks.source _ e
        exact (hs.earlier ok hf t a b₁ b₂ m₂).2 _ rfl
      · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 fun w => by rw [h.none n w] at z₁; cases z₁
        obtain ⟨ps, w, -⟩ := h.some n r hr
        obtain rfl := Option.some.inj (w.symm.trans z₁)
        have rn := (hs.records n r hr).1
        rcases z₃ with z | z
        exacts [(hs.earlier ok hf t a hr (at_attempt z₂) (z ▸ m₁)).1.passed (rn ▸ hr),
          (hs.earlier ok hf t a hr (at_kit z₂) (z ▸ m₂)).1.passed (rn ▸ hr)]
    · subst e
      refine { h with none := fun n e => ?_, some := fun n r e => ?_, masks := h.masks.note rfl (.inl ⟨un, rfl⟩), home := fun n r i κ' e y => ?_ }
      · rw [note_records] at e; split_ifs at e with z
        exact (update_of_ne z ..).trans (h.none n e)
      · rw [note_records] at e; split_ifs at e with z
        · obtain rfl := Option.some.inj e
          refine ⟨o.map (·.2), z ▸ update_self .., by simpa using len, fun i c w x hx => ?_, by simp⟩
          obtain ⟨d, u, rfl⟩ : ∃ d, o[i]? = some d ∧ d.2 = c := by simpa using w
          exact ⟨d.1, by simp [Seen.note, Seen.after, Ask.use, Ask.up, u], (g i x d hx u).1⟩
        · obtain ⟨ps, a₁, a₂, a₃, a₄⟩ := h.some n r e
          refine ⟨ps, (update_of_ne z ..).trans a₁, a₂, fun i c w x hx => ?_, a₄⟩
          obtain ⟨y, b₁, b₂⟩ := a₃ i c w x hx
          exact ⟨y, (if_neg fun u => z ((hs.records n r e).1.symm.trans (congrArg _ u.2))).trans b₁, b₂⟩
      · show ((l.positions.map (·.kit)).idxOf? κ').elim (s.home κ') (fun i => some (l.coin, i)) = _
        rw [note_records] at e; split_ifs at e with z
        · obtain rfl := Option.some.inj e
          rw [(idx_kit t.valid.2.2.2).1 i y, z]; rfl
        · rw [(idx_kit t.valid.2.2.2).2 fun w => let ⟨_, w⟩ := mem_items.1 w; (hs.earlier ok hf t a e y w).2 _ rfl]
          exact h.home n r i κ' e y
  pick {B s l κ i} h := by
    unfold LargeTables.pick
    split
    · next e => exact ⟨h, fun x z => (by cases e.symm.trans z), fun _ _ e => e⟩
    · next x hx =>
      simp only [digest, Abides.seq_iff, Abides.map_iff, Abides.vault_iff, Abides.hash_iff, Abides.pure_iff]
      refine ⟨trivial, fun y s' ⟨o, g, e⟩ a ha b hb => ?_⟩
      subst e ha hb
      refine (Abides.each (M := strongUser Q H k) _ (fun j c => c = sampleInBall (H (take 48 (H (take 64 (H (take 64 (H k.pk.encode) ++ l.msg)) ++
        w1Encode (p.base.candidate k.1.2 x.commit y j)))))) fun j => ?_).mono fun v _ ⟨e, hv⟩ => e ▸ ⟨h.plus g, fun x' z => ?_, fun _ _ e => e.plus g⟩
      · simp only [challengeOf, Abides.seq_iff, Abides.map_iff, Abides.hash_iff, Abides.pure_iff]
        rintro _ rfl _ rfl; exact ⟨trivial, rfl⟩
      · obtain rfl := Option.some.inj (hx.symm.trans z)
        exact ⟨y, update_self .., by rw [funext hv]; rfl⟩
  numbers {B s n r t chals} hs h hr rm hc _ pk := by
    obtain ⟨ps, a₁, a₂, a₃, a₄⟩ := h.some n r hr
    have rn := (hs.records n r hr).1
    refine (number_loop (M := strongUser Q H k) (·.masks) (fun s' => ∃ m c, s' = { s with masks := m, calls := c }) ok hf hs hr rm hc h.masks
      ⟨_, _, rfl⟩ (fun s' i x c ⟨m, u, e⟩ e₁ e₂ un => ?_) (t = r.toss)).mono fun D s' ⟨⟨m, u, e⟩, b, c⟩ => ⟨?_, b⟩
    · subst e
      obtain ⟨y, -, w⟩ := pk i c e₂ x e₁
      exact ⟨⟨fit_first w.symm, un, ⟨r.list, ps, r.asked, r.passed⟩, i, rn ▸ h.home n r _ _ hr (at_kit e₁), rn ▸ a₁, x, e₁, rfl, rfl⟩,
        fun D _ ⟨_, _, e⟩ => e ▸ ⟨⟨_, _, rfl⟩, rfl⟩⟩
    · subst e
      refine h.note hr rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) ⟨ps, a₁, a₂, a₃, fun i y w v => ?_⟩ c
      rw [List.getElem?_zip_eq_some] at w
      have li : i < r.list.positions.length := hc ▸ (List.getElem?_eq_some_iff.1 w.1).1
      obtain ⟨y₁, b₁, b₂⟩ := pk _ _ w.1 r.list.positions[i] (List.getElem?_eq_getElem li)
      obtain ⟨y₂, c₁, c₂⟩ := a₃ i ps[i] (List.getElem?_eq_getElem (a₂ ▸ li)) _ (List.getElem?_eq_getElem li)
      rw [show t = r.toss from v, c₁] at b₁
      rw [List.getElem?_eq_getElem (a₂ ▸ li), c₂, b₂, Option.some.inj b₁]
  ready u h hr := h.note hr rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (have := h.some _ _ hr; this) (h.masks.note rfl (.inr ⟨_, hr, rfl, rfl⟩))
  ask {B s n r x y} hs h hr hx hy lt hp := by
    obtain ⟨ps, a₁, a₂, a₃, a₄⟩ := h.some n r hr
    obtain ⟨rn, -, -, -, -, rt, -⟩ := hs.records n r hr
    have hm : s.home x.kit = some (n, r.asked) := h.home n r _ _ hr (at_kit hx)
    refine ⟨⟨h.masks.value n r _ x y hr hx hy, ⟨r.list, ps, r.asked, r.passed⟩, ⟨rn ▸ hm, rn ▸ a₁, x, hx, rfl, rfl⟩, hp, a₄ _ y hy (rt (by omega))⟩,
      fun z _ ⟨o, _, e⟩ => ?_⟩
    subst e
    have ls (m) : (s.note (Ask.verdict x.attempt x.kit y.1 y.2).use ((Ask.verdict x.attempt x.kit y.1 y.2).up z) o).lists m =
        if m = n then some ⟨r.list, ps, r.asked + 1, z.map fun _ => r.asked⟩ else s.lists m := by
      by_cases w : m = n
      · simp [Seen.note, Seen.after, Ask.use, Ask.up, hm, w, a₁]
      · simp [Seen.note, Seen.after, Ask.use, Ask.up, hm, w, Ne.symm w]
    exact h.note hr rfl rfl rfl rfl rfl rfl rfl rfl (fun m w => (ls m).trans (if_neg w)) ⟨ps, (ls n).trans (if_pos rfl), a₂, a₃, a₄⟩
      (h.masks.note rfl (.inr ⟨r, hr, rfl, rfl⟩))

theorem _root_.LargeTables.Signer.strongUse : StrongUse := fun p C Q _ A H k ok hf => Abides.keeps <|
  Abides.serve (M := strongUser Q H k) (fun B s => Sound C B ∧ Linked H k B s) _ (fun x B s h => by
    rcases x with x | x
    · exact fun _ _ => h
    · show Abides _ _ (Book.step C Q x B) s
      unfold Book.step
      split
      · next k' e => exact h.2.key k' e ▸ (follows_strong ok hf).act ok hf h.1 h.2 x
      · split
        · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
          exact ⟨fun _ => h, fun _ => ⟨trivial, fun r _ ⟨_, g, e⟩ => e ▸ ⟨h.1.fades (.grow h.1.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e),
            { h.2 with
              key := fun k' z => g.elim (fun g => by cases g.symm.trans z) fun g => Option.some.inj (z.symm.trans g)
              masks := { h.2.masks with } }⟩⟩⟩
        · exact h) A {} {} ⟨Sound.first ok hf, by simp, by simp, by simp, by simp, by simp, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp⟩

end LargeTables.Signer.Using
