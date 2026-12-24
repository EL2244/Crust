import Flurry.Proof.KeepDefs
import Flurry.Proof.KeepMoves
import Common.Basic
import Common.MLDSA
/-! # Keeping: each move keeps the fields of `Base` and of `Agreed` -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting} {s : Mem G}

theorem upd_some {α : Type} {f : ℕ → Option α} {p q : ℕ} {o : Option α} {a : α} (h : update f p o q = some a) :
    q = p ∧ o = some a ∨ q ≠ p ∧ f q = some a := by
  by_cases e : q = p
  · subst e; exact .inl ⟨rfl, by simpa using h⟩
  · exact .inr ⟨e, by simpa [update_of_ne e] using h⟩
theorem upd_none {α : Type} {f : ℕ → Option α} {p q : ℕ} {o : Option α} (h : f q = none) (e : q ≠ p) :
    update f p o q = none := by simpa [update_of_ne e] using h
namespace Mem.Base
variable (h : s.Base)
include h
theorem fresh_keys : s.keys s.next = none := by
  cases e : s.keys s.next with
  | none => rfl
  | some k => exact absurd (h.keys _ _ e).1 (lt_irrefl _)
theorem fresh_tokens : s.tokens s.next = none := by
  cases e : s.tokens s.next with
  | none => rfl
  | some k => exact absurd (h.tokens _ _ e).1 (lt_irrefl _)
/-- A change of one held key that keeps its fixed fields, beside longer lists of finished keys, tags and vouches. -/
theorem rekey {κ k} (hk : s.keys κ = some k) (dn) (ce : Bool) (rm nu fin lis giv) (hf : s.finished ⊆ fin)
    (hc : ce → dn ≠ none) (hn : dn = none → k.done = none) (hd : ∀ d, dn = some d → (k.i, k.grp, k.vouch d.1, k.ds) ∈ fin)
    (h1 : ∀ i grp r ds, (i, grp, r, ds) ∈ fin → ∃ e, (i, r.kid, e) ∈ s.opened ∧ e.Gives grp r.D r.terms ds)
    (h2 : ∀ i r, (i, r) ∈ lis → ∃ grp ds, (i, grp, r, ds) ∈ fin) (h3 : ∀ e ∈ giv, ∃ i o, (i, e.1, o) ∈ s.opened) :
    Mem.Base { s with
      keys := update s.keys κ (some { k with done := dn, checked := ce, budget := rm, nu := nu })
      finished := fin, vouched := lis, given := giv } := by
  refine ⟨fun o a ho => ?_, fun κ' x hx => ?_, fun τ a ha => ?_, h.opened, h1, h2, ⟨h.revealed.1, fun i r msg ct m => ?_⟩,
    h.answered, h.invited, h3, h.loose⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.offers o a ho
    exact ⟨a1, a2, upd_none a3 (by rintro rfl; simp [hk] at a3), a4⟩
  · rcases upd_some hx with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
      obtain ⟨a1, a2, a3, a4, a5, -, ⟨e, b1, b2, b3⟩, -⟩ := h.keys _ _ hk
      exact ⟨a1, a2, a3, a4, a5, hc, ⟨e, b1, b2, fun n => b3 (hn n)⟩, hd⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.keys _ _ e
      exact ⟨a1, a2, a3, a4, a5, a6, a7, fun d x => hf (a8 d x)⟩
  · obtain ⟨a1, x, hx, a2⟩ := h.tokens τ a ha
    have back : ∀ n y, update s.keys κ (some { k with done := dn, checked := ce, budget := rm, nu := nu }) n = some y →
        ∃ y', s.keys n = some y' ∧ y'.i = y.i := fun n y hy => by
      rcases upd_some hy with ⟨rfl, e⟩ | ⟨_, e⟩
      · cases e; exact ⟨k, hk, rfl⟩
      · exact ⟨y, e, rfl⟩
    by_cases e : a.key = κ
    · rw [e, hk] at hx; cases hx
      refine ⟨a1, _, by rw [e]; exact update_self .., fun ct hc => ?_⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 ct hc
      exact ⟨b1, b2, b3, b4, b5, b6, b7, fun τ' a' y m1 m2 m3 m4 =>
        let ⟨y', n1, n2⟩ := back _ y m3; b8 τ' a' y' m1 m2 n1 (n2.trans m4)⟩
    · refine ⟨a1, x, (update_of_ne e ..).trans hx, fun ct hc => ?_⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 ct hc
      exact ⟨b1, b2, b3, b4, b5, b6, b7, fun τ' a' y m1 m2 m3 m4 =>
        let ⟨y', n1, n2⟩ := back _ y m3; b8 τ' a' y' m1 m2 n1 (n2.trans m4)⟩
  · obtain ⟨a1, a2, a3, a4, a5, ⟨grp, ds, a6⟩, a7⟩ := h.revealed.2 i r msg ct m
    exact ⟨a1, a2, a3, a4, a5, ⟨grp, ds, hf a6⟩, a7⟩
/-- A new key at a number `p` that holds no key or token. -/
theorem newKey {p n} {k : Key G} {off op inv} (hp : s.keys p = none) (ht : s.tokens p = none) (hn : s.next ≤ n) (hl : p < n)
    (ho : ∀ o a, off o = some a → s.offers o = some a ∧ o ≠ p) (hs : s.opened ⊆ op)
    (hk : k.i ∉ G.C ∧ k.i ∈ k.D ∧ G.T ≤ #k.D ∧ (k.checked → k.done ≠ none) ∧
      (∃ e, (k.i, k.kid, e) ∈ op ∧ e.Gives k.grp k.D k.terms k.ds ∧ (k.done = none → e = k.toOpening)) ∧
      ∀ d, k.done = some d → (k.i, k.grp, k.vouch d.1, k.ds) ∈ s.finished)
    (h1 : op.length ≤ G.U ∧ (op.map fun e => (e.1, e.2.1)).Nodup ∧ (∀ e ∈ op, ∀ e' ∈ op, e.2.1 = e'.2.1 → e.2.2 = e'.2.2) ∧
      ∀ e ∈ op, e.1 ∉ G.C ∧ e.1 ∈ e.2.2.D ∧ G.T ≤ #e.2.2.D) (h2 : List.Nodup inv) :
    Mem.Base { s with next := n, offers := off, keys := update s.keys p (some k), opened := op, invited := inv } := by
  refine ⟨fun o a x => ?_, fun κ' x hx => ?_, fun τ a ha => ?_, h1, fun i grp r ds m => ?_, h.vouched,
    ⟨h.revealed.1, fun i r msg ct m => ?_⟩, h.answered, h2, fun e m => ?_, h.loose⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.offers o a (ho o a x).1
    exact ⟨a1.trans_le hn, a2, upd_none a3 (ho o a x).2, a4⟩
  · rcases upd_some hx with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; exact ⟨hl, hk.1, hk.2.1, hk.2.2.1, ht, hk.2.2.2⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, ⟨e, b1, b2⟩, a8⟩ := h.keys _ _ e
      exact ⟨a1.trans_le hn, a2, a3, a4, a5, a6, ⟨e, hs b1, b2⟩, a8⟩
  · obtain ⟨a1, x, hx, a2⟩ := h.tokens τ a ha
    have ne : ∀ τ a, s.tokens τ = some a → a.key ≠ p := fun τ a ha e => by
      obtain ⟨-, x, hx, -⟩ := h.tokens τ a ha; rw [e, hp] at hx; cases hx
    refine ⟨a1.trans_le hn, x, (update_of_ne (ne τ a ha) ..).trans hx, fun ct hc => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 ct hc
    exact ⟨b1, b2, b3, b4, b5, b6, b7, fun τ' a' y m1 m2 m3 m4 =>
      b8 τ' a' y m1 m2 ((update_of_ne (ne τ' a' m1) ..).symm.trans m3) m4⟩
  · obtain ⟨e, a1, a2⟩ := h.finished i grp r ds m; exact ⟨e, hs a1, a2⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.revealed.2 i r msg ct m
    exact ⟨a1, a2, a3, a4, a5, a6, fun j hj => let ⟨e, x⟩ := a7 j hj; ⟨e, hs x⟩⟩
  · obtain ⟨i, o, x⟩ := h.given e m; exact ⟨i, o, hs x⟩
theorem drop (τ) : Mem.Base { s with tokens := update s.tokens τ none } := by
  have back : ∀ n a, update s.tokens τ none n = some a → s.tokens n = some a := fun n a x => by
    rcases upd_some x with ⟨_, e⟩ | ⟨_, e⟩
    exacts [(nomatch e), e]
  have gone : ∀ n, s.tokens n = none → update s.tokens τ none n = none := fun n x => by
    by_cases e : n = τ
    exacts [e ▸ update_self .., upd_none x e]
  refine ⟨fun o a x => ?_, fun κ k x => ?_, fun n a ha => ?_, h.opened, h.finished, h.vouched, h.revealed, h.answered,
    h.invited, h.given, h.loose⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.offers o a x; exact ⟨a1, a2, a3, gone _ a4⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.keys κ k x; exact ⟨a1, a2, a3, a4, gone _ a5, a6⟩
  · obtain ⟨a1, x, hx, a2⟩ := h.tokens n a (back n a ha)
    refine ⟨a1, x, hx, fun ct hc => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 ct hc
    exact ⟨b1, b2, b3, b4, b5, b6, b7, fun τ' a' y m1 => b8 τ' a' y (back _ _ m1)⟩
theorem answer {τ a ct k} (ha : s.tokens τ = some a) (hc : a.bound = some ct) (hk : s.keys a.key = some k) :
    Mem.Base { s with tokens := update s.tokens τ none, answered := (k.i, ct) :: s.answered } := by
  have d := h.drop τ
  obtain ⟨-, x, hx, a2⟩ := h.tokens τ a ha
  rw [hk] at hx; cases hx
  obtain ⟨-, -, -, -, -, c6, c7, c8⟩ := a2 ct hc
  refine ⟨d.offers, d.keys, fun n b hb => ?_, d.opened, d.finished, d.vouched, d.revealed,
    ⟨List.nodup_cons.2 ⟨c7, h.answered.1⟩, fun i c m => ?_⟩, d.invited, d.given, d.loose⟩
  · obtain ⟨a1, y, hy, a2⟩ := d.tokens n b hb
    refine ⟨a1, y, hy, fun c hc' => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 c hc'
    refine ⟨b1, b2, b3, b4, b5, b6, fun m => ?_, b8⟩
    rcases List.mem_cons.1 m with e | m
    · obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
      rcases upd_some hb with ⟨_, z⟩ | ⟨ne, z⟩
      exacts [(nomatch z), ne (c8 n b y z hc' hy e1)]
    · exact b7 m
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact c6
    · exact h.answered.2 i c m
/-- A new offer or fresh token at the next number. -/
theorem grow {off tok} (ho : ∀ o a, off o = some a → s.offers o = some a ∨ o = s.next ∧ a.i ∉ G.C ∧ tok o = none)
    (ht : ∀ n, n ≠ s.next → tok n = s.tokens n)
    (hn : ∀ a, tok s.next = some a → a.bound = none ∧ ∃ k, s.keys a.key = some k) :
    Mem.Base { s with next := s.next + 1, offers := off, tokens := tok } := by
  refine ⟨fun o a x => ?_, fun κ k x => ?_, fun n a ha => ?_, h.opened, h.finished, h.vouched, h.revealed, h.answered,
    h.invited, h.given, h.loose⟩
  · rcases ho o a x with x | ⟨rfl, x1, x2⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h.offers o a x
      exact ⟨Nat.lt_succ_of_lt a1, a2, a3, (ht o a1.ne).trans a4⟩
    · exact ⟨Nat.lt_succ_self _, x1, h.fresh_keys, x2⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.keys κ k x
    exact ⟨Nat.lt_succ_of_lt a1, a2, a3, a4, (ht κ a1.ne).trans a5, a6⟩
  · by_cases e : n = s.next
    · subst e; obtain ⟨x, k, hk⟩ := hn a ha
      exact ⟨Nat.lt_succ_self _, k, hk, fun ct hc => by simp [x] at hc⟩
    · obtain ⟨a1, x, hx, a2⟩ := h.tokens n a ((ht n e).symm.trans ha)
      refine ⟨Nat.lt_succ_of_lt a1, x, hx, fun ct hc => ?_⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 ct hc
      refine ⟨b1, b2, b3, b4, b5, b6, b7, fun τ' a' y m1 m2 => b8 τ' a' y ?_ m2⟩
      by_cases e' : τ' = s.next
      · subst e'; simp [(hn a' m1).1] at m2
      · exact (ht τ' e').symm.trans m1
/-- A fresh token of a held key is bound to a request that its party has not bound. -/
theorem bind {τ k d a msg} {ct : Request G} {l : Prop} (hk : s.keys a.key = some k) (hd : k.done = some d)
    (ha : s.tokens τ = some a) (h1 : ct.kid = k.kid) (h2 : G.T ≤ #ct.S) (h3 : ct.S ⊆ k.D) (h4 : k.i ∈ ct.S)
    (h5 : a.cm = ct.L k.i) (h6 : ¬ s.Bound ct k.i) (w : ∀ j ∈ k.D \ G.C, s.Opened k.kid j) (hl : ¬ l) :
    Mem.Base { s with
      tokens := update s.tokens τ (some { a with bound := some ct })
      revealed := (k.i, k.vouch d.1, msg, ct) :: s.revealed, loose := l } := by
  have more : ∀ c j, s.Bound c j → ∃ r m, (j, r, m, c) ∈ (k.i, k.vouch d.1, msg, ct) :: s.revealed :=
    fun c j ⟨r, m, x⟩ => ⟨r, m, List.mem_cons_of_mem _ x⟩
  have old : ∀ n b y, s.tokens n = some b → b.bound = some ct → s.keys b.key = some y → y.i ≠ k.i := fun n b y x1 x2 x3 e => by
    obtain ⟨-, y', hy, z⟩ := h.tokens n b x1
    rw [x3] at hy; cases hy; exact h6 (e ▸ (z ct x2).2.2.2.2.2.1)
  refine ⟨fun o b x => ?_, fun κ y x => ?_, fun n b hb => ?_, h.opened, h.finished, h.vouched, ⟨?_, fun i r m c x => ?_⟩,
    ⟨h.answered.1, fun i c x => more c i (h.answered.2 i c x)⟩, h.invited, h.given, hl⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.offers o b x
    exact ⟨a1, a2, a3, upd_none a4 (by rintro rfl; simp [ha] at a4)⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.keys κ y x
    exact ⟨a1, a2, a3, a4, upd_none a5 (by rintro rfl; simp [ha] at a5), a6⟩
  · rcases upd_some hb with ⟨rfl, e⟩ | ⟨ne, e⟩
    · cases e
      refine ⟨(h.tokens _ _ ha).1, k, hk, ?_⟩
      rintro _ ⟨⟩
      refine ⟨h1, h2, h3, h4, h5, ⟨_, _, List.mem_cons_self⟩, fun m => h6 (h.answered.2 _ _ m), fun τ' a' y m1 m2 m3 m4 => ?_⟩
      rcases upd_some m1 with ⟨e, _⟩ | ⟨_, e⟩
      exacts [e, absurd m4 (old τ' a' y e m2 m3)]
    · obtain ⟨a1, x, hx, a2⟩ := h.tokens n b e
      refine ⟨a1, x, hx, fun c hc => ?_⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 c hc
      refine ⟨b1, b2, b3, b4, b5, more _ _ b6, b7, fun τ' a' y m1 m2 m3 m4 => ?_⟩
      rcases upd_some m1 with ⟨_, z⟩ | ⟨_, z⟩
      · cases z; cases m2; rw [show s.keys _ = _ from hk] at m3; cases m3
        exact absurd m4.symm (old n b x e hc hx)
      · exact b8 τ' a' y z m2 m3 m4
  · refine List.nodup_cons.2 ⟨fun m => h6 ?_, h.revealed.1⟩
    obtain ⟨⟨i, r, m', c⟩, x, e⟩ := List.mem_map.1 m
    cases e; exact ⟨r, m', x⟩
  · rcases List.mem_cons.1 x with e | x
    · cases e
      obtain ⟨-, a2, -, -, -, -, -, a8⟩ := h.keys _ _ hk
      exact ⟨h1, h2, h3, h4, a2, ⟨_, _, a8 d hd⟩, w⟩
    · exact h.revealed.2 i r m c x
/-- The lists of sums and charges, and the named keys, are not read. -/
theorem aside (nm sm ch) : Mem.Base { s with named := nm, sums := sm, charged := ch } :=
  ⟨h.offers, h.keys, h.tokens, h.opened, h.finished, h.vouched, h.revealed, h.answered, h.invited, h.given, h.loose⟩
end Mem.Base
namespace Mem.Agreed
variable (h : s.Agreed)
include h
theorem opened {j kid x} (m : (j, kid, x) ∈ s.sums) : s.Opened kid j := by
  have : (j, kid) ∈ s.opened.map fun e => (e.1, e.2.1) := h.sums ▸ List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) m
  obtain ⟨⟨_, _, e⟩, y, z⟩ := List.mem_map.1 this
  cases z; exact ⟨e, y⟩
/-- A change of one held key that keeps its fixed fields. -/
theorem rekey {s' : Mem G} {κ k} (hk : s.keys κ = some k) {dn} {ce : Bool} {rm nu}
    (e : s'.keys = update s.keys κ (some { k with done := dn, checked := ce, budget := rm, nu := nu }))
    (eo : s'.opened = s.opened) (es : s'.sums = s.sums) (ev : s'.vouched = s.vouched) (hn : dn = none → k.done = none)
    (hc : ce → k.checked ∨ ∀ j ∈ k.D \ G.C, (j, k.kid, k.sum) ∈ s.sums)
    (hg : ∀ kid i j x, (kid, i, j, .agree x) ∈ s'.given → (kid, i, j, .agree x) ∈ s.given)
    (ha : s'.charged.map (fun e => (e.1, e.2.1)) = s'.answered) : s'.Agreed := by
  refine ⟨es ▸ eo ▸ h.sums, fun κ' x hx => ?_, fun _ _ _ _ m => es ▸ h.agreed _ _ _ _ (hg _ _ _ _ m),
    es ▸ ev ▸ h.backed, ha⟩
  rw [e] at hx; rw [es]
  rcases upd_some hx with ⟨rfl, y⟩ | ⟨_, y⟩
  · cases y
    obtain ⟨a1, a2⟩ := h.made _ _ hk
    exact ⟨fun n => a1 (hn n), fun m => ⟨(a2 m).1, fun c => (hc c).elim (a2 m).2 id⟩⟩
  · exact h.made _ _ y
end Mem.Agreed
end Flurry
