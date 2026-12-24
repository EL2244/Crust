import Rime.Mldsa87.Proof.BoxCall
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {b : Book ρ W} {n m tk : Fin W.qC} {i j : Fin ρ.n} {S : SignerSet (Gs ρ W)} {a : Slot ρ W}
  {mu ct : Dig} {c : Content ρ W} {f : Fin ρ.K → Bool}
theorem Leads.unique (h : Leads i S) (h' : Leads j S) : i = j := le_antisymm (h.2 j h'.1) (h'.2 i h.1)
namespace Book
structure Ok (b : Book ρ W) : Prop where
  tok : ∀ n x, b.toks n = some x → n.val < b.next ∧ x.1 ∈ honest x.2
  slot : ∀ tk a, b.slots tk = some a → ∃ i, b.toks tk = some (i, a.S) ∧ Leads i a.S ∧ a.mates i = some tk
  mate : ∀ tk a j n, b.slots tk = some a → a.mates j = some n → b.toks n = some (j, a.S)
  asked : ∀ n ∈ b.asked, (b.toks n).isSome
  said : ∀ n x, b.said n = some x → n ∈ b.asked
  onto : ∀ n tk mu f, b.said n = some (.inl (tk, mu), f) → ∃ a i, b.slots tk = some a ∧ a.mates i = some n
  apart : ∀ n m ct f f' x y, b.said n = some (.inr ct, f) → b.said m = some (.inr ct, f') → n ≠ m → b.toks n = some x →
    b.toks m = some y → x.2 = y.2 ∧ x.1 ≠ y.1
  few : #b.contents ≤ W.qS
theorem mem_contents : c ∈ b.contents ↔ ∃ n f, b.said n = some (c, f) := by
  simp only [contents, mem_biUnion, mem_univ, true_and, Option.mem_toFinset, Option.mem_def, Option.map_eq_some_iff]
  exact ⟨fun ⟨n, x, h, e⟩ => ⟨n, x.2, e ▸ h⟩, fun ⟨n, f, h⟩ => ⟨n, _, h, rfl⟩⟩
theorem ok_empty : (empty : Book ρ W).Ok := by
  refine ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, ?_⟩
  rw [eq_empty_of_forall_notMem (s := (empty : Book ρ W).contents) fun c h => by obtain ⟨_, _, h⟩ := mem_contents.1 h; cases h]; exact Nat.zero_le _
theorem fresh_val (h : b.fresh = some n) : n.val = b.next := by
  unfold fresh at h; split_ifs at h; cases h; rfl
theorem Ok.fresh_none (ok : b.Ok) (h : b.fresh = some n) : b.toks n = none := by
  cases e : b.toks n with
  | none => rfl
  | some x => have := (ok.tok n x e).1; rw [fresh_val h] at this; exact (lt_irrefl _ this).elim
theorem may_iff : b.may n tk mu = some (i, a) ↔ (∃ S, b.toks n = some (i, S)) ∧ b.slots tk = some a ∧ a.mates i = some n ∧
    n ∉ b.asked ∧ b.Room (.inl (tk, mu)) := by
  unfold may
  cases b.toks n with
  | none => simp
  | some x => cases b.slots tk with
    | none => simp
    | some a' =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
      split_ifs with h
      · exact ⟨fun e => by cases e; exact ⟨⟨x.2, rfl⟩, rfl, h⟩, fun ⟨⟨S, e⟩, e', _⟩ => by cases e; cases e'; rfl⟩
      · exact ⟨nofun, fun ⟨⟨S, e⟩, e', k⟩ => by cases e; cases e'; exact (h k).elim⟩
theorem mayOff_iff : b.mayOff n ct = some (i, S) ↔ b.toks n = some (i, S) ∧ ¬ Leads i S ∧ n ∉ b.asked ∧ b.Room (.inr ct) ∧
    ∀ m f, b.said m = some (.inr ct, f) → ∀ y, b.toks m = some y → y.2 = S ∧ y.1 ≠ i := by
  simp only [mayOff, Option.filter_eq_some_iff, decide_eq_true_eq, Option.map_eq_some_iff, Option.mem_def]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h m f e => h m ⟨_, e, rfl⟩, fun h m ⟨x, e, e'⟩ => h m x.2 (e' ▸ e)⟩
theorem Ok.may_seat (ok : b.Ok) (h : b.may n tk mu = some (i, a)) :
    b.toks n = some (i, a.S) ∧ i ∈ honest a.S ∧ (n = tk ↔ Leads i a.S) := by
  obtain ⟨-, hs, hm, -⟩ := may_iff.1 h
  have e := ok.mate tk a i n hs hm
  obtain ⟨j, ht, hl, hj⟩ := ok.slot tk a hs
  refine ⟨e, (ok.tok n _ e).2, fun x => ?_, fun x => ?_⟩
  · subst x; rw [e] at ht; cases ht; exact hl
  · cases x.unique hl; exact Option.some.inj (hm.symm.trans hj)
theorem Ok.made (ok : b.Ok) (h : b.fresh = some n) {x} (hx : ∀ y ∈ x, y.1 ∈ honest y.2) : (b.made n x).Ok := by
  have z := ok.fresh_none h
  have old {m y} (e : b.toks m = some y) : update b.toks n x m = some y := by
    rw [update_of_ne fun k => by rw [k, z] at e; cases e]; exact e
  have back {m f} (e : b.said m = some f) : update b.toks n x m = b.toks m :=
    update_of_ne (fun k => by have := ok.asked m (ok.said m f e); rw [k, z] at this; cases this) ..
  refine ⟨fun m y e => ?_, fun tk a e => ?_, fun tk a j m e e' => old (ok.mate tk a j m e e'), fun m hm => ?_, ok.said, ok.onto,
    fun n m ct f f' x y e e' k p q => ok.apart n m ct f f' x y e e' k ((back e).symm.trans p) ((back e').symm.trans q), ok.few⟩
  · by_cases k : m = n
    · subst k; exact ⟨by rw [fresh_val h]; exact Nat.lt_succ_self _, hx y (by simpa [Book.made] using e)⟩
    · have := ok.tok m y (by simpa [Book.made, k] using e); exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
  · obtain ⟨i, p, q⟩ := ok.slot tk a e; exact ⟨i, old p, q⟩
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (ok.asked m hm); exact Option.isSome_iff_exists.2 ⟨y, old e⟩
theorem activate_false {total lists} (h : (b.activate tk total lists).1 = false) : (b.activate tk total lists).2 = b := by
  unfold activate at h ⊢; split at h
  · split_ifs at h ⊢; rfl
  · rfl
theorem activate_true {total lists} (h : (b.activate tk total lists).1 = true) : ∃ i S, b.toks tk = some (i, S) ∧ Leads i S ∧
    b.slots tk = none ∧ (b.activate tk total lists).2 = { b with slots := update b.slots tk (some
      ⟨S, total, fun j => if j = i then some tk else (lists j).filter (b.toks · = some (j, S))⟩) } := by
  unfold activate at h ⊢; split at h
  · rename_i i S e; split_ifs at h ⊢ with k; exact ⟨i, S, e, k.1, k.2, rfl⟩
  · cases h
theorem Ok.activate (ok : b.Ok) (tk total lists) : (b.activate tk total lists).2.Ok := by
  cases h : (b.activate tk total lists).1
  · rw [activate_false h]; exact ok
  obtain ⟨i, S, ht, hl, hs, e⟩ := activate_true h
  rw [e]
  refine ⟨ok.tok, fun t a p => ?_, fun t a j m p q => ?_, ok.asked, ok.said, fun m t mu f p => ?_, ok.apart, ok.few⟩
  · by_cases k : t = tk
    · subst k; simp only [update_self, Option.some.injEq] at p; subst p; exact ⟨i, ht, hl, if_pos rfl⟩
    · exact ok.slot t a (by simpa [k] using p)
  · by_cases k : t = tk
    · subst k; simp only [update_self, Option.some.injEq] at p; subst p
      dsimp only at q ⊢; split_ifs at q with u
      · cases q; exact u ▸ ht
      · simpa using (Option.filter_eq_some_iff.1 q).2
    · exact ok.mate t a j m (by simpa [k] using p) q
  · obtain ⟨a, j, p, q⟩ := ok.onto m t mu f p
    exact ⟨a, j, (update_of_ne (fun k => by rw [k, hs] at p; cases p) ..).trans p, q⟩
theorem Ok.stop (ok : b.Ok) (h : (b.toks n).isSome) : (b.stop n).Ok :=
  ⟨ok.tok, ok.slot, ok.mate, fun m hm => (mem_insert.1 hm).elim (· ▸ h) (ok.asked m),
    fun m x e => mem_insert_of_mem (ok.said m x e), ok.onto, ok.apart, ok.few⟩
theorem Ok.said_none (ok : b.Ok) (h : n ∉ b.asked) : b.said n = none := by
  cases e : b.said n with
  | none => rfl
  | some x => exact (h (ok.said n x e)).elim
theorem contents_note (h : b.said n = none) : (b.note n c f).contents = insert c b.contents := by
  ext d; rw [mem_insert, mem_contents, mem_contents]
  refine ⟨fun ⟨m, g, e⟩ => ?_, fun e => e.elim (fun e => ⟨n, f, by simp [note, e]⟩) fun ⟨m, g, e⟩ => ⟨m, g, ?_⟩⟩
  · by_cases k : m = n
    · subst k; simp only [note, update_self, Option.some.injEq, Prod.mk.injEq] at e; exact .inl e.1.symm
    · exact .inr ⟨m, g, by simpa [note, k] using e⟩
  · exact (update_of_ne (fun k => by rw [k, h] at e; cases e) ..).trans e
theorem Ok.note (ok : b.Ok) (ht : (b.toks n).isSome) (hn : n ∉ b.asked) (hr : b.Room c)
    (h₁ : ∀ tk mu, c = .inl (tk, mu) → ∃ a i, b.slots tk = some a ∧ a.mates i = some n)
    (h₂ : ∀ ct m g x y, c = .inr ct → b.said m = some (.inr ct, g) → b.toks n = some x → b.toks m = some y → y.2 = x.2 ∧ y.1 ≠ x.1) :
    (b.note n c f).Ok := by
  have split {m x} (e : (b.note n c f).said m = some x) : m = n ∧ x = (c, f) ∨ m ≠ n ∧ b.said m = some x := by
    by_cases k : m = n
    · subst k; exact .inl ⟨rfl, by simpa [Book.note] using e.symm⟩
    · exact .inr ⟨k, by simpa [Book.note, k] using e⟩
  refine ⟨ok.tok, ok.slot, ok.mate, fun m hm => (mem_insert.1 hm).elim (· ▸ ht) (ok.asked m), fun m x e => ?_,
    fun m t mu g e => ?_, fun m m' ct g g' x y e e' k p q => ?_, ?_⟩
  · rcases split e with ⟨rfl, -⟩ | ⟨-, e⟩
    exacts [mem_insert_self .., mem_insert_of_mem (ok.said m x e)]
  · rcases split e with ⟨rfl, u⟩ | ⟨-, e⟩
    exacts [h₁ t mu (Prod.mk.inj u).1.symm, ok.onto m t mu g e]
  · rcases split e with ⟨rfl, u⟩ | ⟨-, e₁⟩ <;> rcases split e' with ⟨rfl, u'⟩ | ⟨-, e₂⟩
    · exact (k rfl).elim
    · have := h₂ ct m' g' x y (Prod.mk.inj u).1.symm e₂ p q; exact ⟨this.1.symm, this.2.symm⟩
    · exact h₂ ct m g y x (Prod.mk.inj u').1.symm e₁ q p
    · exact ok.apart m m' ct g g' x y e₁ e₂ k p q
  · rw [contents_note (ok.said_none hn)]
    rcases hr with hr | hr
    · rw [insert_eq_of_mem hr]; exact ok.few
    · exact (card_insert_le ..).trans hr
theorem Ok.note_on (ok : b.Ok) (h : b.may n tk mu = some (i, a)) (f) : (b.note n (.inl (tk, mu)) f).Ok := by
  obtain ⟨⟨S, ht⟩, hs, hm, hn, hr⟩ := may_iff.1 h
  exact ok.note (by rw [ht]; rfl) hn hr (fun _ _ e => by cases e; exact ⟨a, i, hs, hm⟩) nofun
theorem Ok.note_off (ok : b.Ok) (h : b.mayOff n ct = some (i, S)) (f) : (b.note n (.inr ct) f).Ok := by
  obtain ⟨ht, -, hn, hr, hx⟩ := mayOff_iff.1 h
  refine ok.note (by rw [ht]; rfl) hn hr nofun fun _ m g x y e p q r => ?_
  cases e; rw [ht] at q; cases q; exact hx m g p y r
theorem Ok.give (ok : b.Ok) (h : b.may n tk mu = some (i, a)) (f x) : (b.give n a (.inl (tk, mu)) f x).Ok :=
  let o := ok.note_on h f; ⟨o.tok, o.slot, o.mate, o.asked, o.said, o.onto, o.apart, o.few⟩
theorem released_give {x k} : (b.give n a c f x).Released a c k ↔ (b.note n c f).Released a c k := Iff.rfl
theorem card_honest (S : SignerSet (Gs ρ W)) : ρ.t - #W.C ≤ #(honest S) ∧ #(honest S) ≤ min ρ.t (ρ.n - #W.C) := by
  refine ⟨by have := le_card_sdiff W.C S.1; rwa [S.2] at this, le_min ((card_le_card sdiff_subset).trans S.2.le) ?_⟩
  have := card_le_card (sdiff_subset_sdiff (subset_univ S.1) (subset_refl W.C))
  rwa [card_univ_sdiff, Fintype.card_fin] at this
def answers (b : Book ρ W) (c : Content ρ W) : Finset (Fin W.qC) := univ.filter fun n => ∃ f, b.said n = some (c, f)
theorem Ok.answers_le (ok : b.Ok) (c : Content ρ W) : #(b.answers c) ≤ min ρ.t (ρ.n - #W.C) := by
  rcases (b.answers c).eq_empty_or_nonempty with e | ⟨n, hn⟩
  · rw [e]; exact Nat.zero_le _
  have tok {m} (hm : m ∈ b.answers c) : ∃ x, b.toks m = some x := by
    obtain ⟨f, e⟩ := (mem_filter.1 hm).2; exact Option.isSome_iff_exists.1 (ok.asked m (ok.said m _ e))
  have key {m m' x y} (hm : m ∈ b.answers c) (hm' : m' ∈ b.answers c) (p : b.toks m = some x) (q : b.toks m' = some y) :
      x.2 = y.2 ∧ (x.1 = y.1 → m = m') := by
    obtain ⟨f, e⟩ := (mem_filter.1 hm).2; obtain ⟨f', e'⟩ := (mem_filter.1 hm').2
    rcases c with ⟨tk, mu⟩ | ct
    · obtain ⟨a, i, s, u⟩ := ok.onto m tk mu f e; obtain ⟨a', i', s', u'⟩ := ok.onto m' tk mu f' e'
      rw [s] at s'; cases s'
      rw [ok.mate tk a i m s u] at p; rw [ok.mate tk a i' m' s u'] at q; cases p; cases q
      exact ⟨rfl, fun k => by cases k; exact Option.some.inj (u.symm.trans u')⟩
    · by_cases k : m = m'
      · subst k; rw [p] at q; cases q; exact ⟨rfl, fun _ => rfl⟩
      · have := ok.apart m m' ct f f' x y e e' k p q; exact ⟨this.1, fun u => (this.2 u).elim⟩
  obtain ⟨x, hx⟩ := tok hn
  refine (card_le_card_of_injOn (t := honest x.2) (fun m => ((b.toks m).getD x).1) (fun m hm => ?_) fun m hm m' hm' e => ?_).trans
    (card_honest x.2).2
  · obtain ⟨y, hy⟩ := tok hm
    simp only [hy, Option.getD_some, mem_coe]; rw [(key hn hm hx hy).1]; exact (ok.tok m y hy).2
  · obtain ⟨y, hy⟩ := tok hm; obtain ⟨y', hy'⟩ := tok hm'
    simp only [hy, hy', Option.getD_some] at e; exact (key hm hm' hy hy').2 e
end Book
end Rime.Mldsa87.Box
