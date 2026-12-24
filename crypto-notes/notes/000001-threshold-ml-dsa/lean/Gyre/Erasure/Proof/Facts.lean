import Gyre.Erasure.Proof.Bind
/-! # Erasure: what the events say -/
noncomputable section
namespace Gyre.Erasure
open Common Classical Gyre.Party
variable {O : Oracles} {honest : Bytes → Prop} {ab : Share → Committee → Task → Bytes → Prop} {h : History} {e : Event}

theorem Run.mem (r : Run O honest ab h) (he : e ∈ h) : ∃ pre, e :: pre <:+ h ∧ Allowed O honest ab pre e := by
  induction h with
  | nil => cases he
  | cons a h ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h, List.suffix_refl _, r.2⟩
    · obtain ⟨pre, s, al⟩ := ih r.1 he; exact ⟨pre, s.trans (List.suffix_cons ..), al⟩
theorem before {pre : History} (s : e :: pre <:+ h) : pre ⊆ h := ((List.suffix_cons ..).trans s).subset
theorem Holds.stored {vk s} (a : Holds h vk s) : Stored h vk s := by
  induction h with
  | nil => cases a
  | cons e h ih =>
    rcases a with a | a
    · exact ⟨e, List.mem_cons_self, a⟩
    · obtain ⟨e', m, b⟩ := ih a.1; exact ⟨e', List.mem_cons_of_mem _ m, b⟩
theorem Stored.mono {g : History} {vk s} (a : Stored g vk s) (sub : g ⊆ h) : Stored h vk s := let ⟨e, m, b⟩ := a; ⟨e, sub m, b⟩
theorem Stored.holds {vk s} (a : Stored h vk s) (n : ∀ e ∈ h, ¬ e.Erases vk s) : Holds h vk s := by
  induction h with
  | nil => obtain ⟨_, m, _⟩ := a; cases m
  | cons e h ih =>
    obtain ⟨e', m, b⟩ := a
    rcases List.mem_cons.1 m with rfl | m
    · exact .inl b
    · exact .inr ⟨ih ⟨e', m, b⟩ fun x hx => n x (List.mem_cons_of_mem _ hx), n e List.mem_cons_self⟩

theorem parties_some {b : Bytes} {i : ℕ} {w l : List ℕ} (e : parties b i w = some l) : l.Nodup ∧ ∀ a ∈ l, a ∈ w := by
  unfold parties at e
  simp only at e
  split at e
  · rename_i q; cases e; exact ⟨q.2.2.1.imp ne_of_lt, fun a ha => (q.2.2.2 a ha).2⟩
  · cases e
/-- What a newcomer that stores has checked. -/
structure Took (O : Oracles) (me : Identity) (x : Task) (j : ℕ) (link b : Bytes) (s : Share) (o : Sharing) (c : Committee) (l : List ℕ)
    (g : List (ℕ × List Fq)) : Prop where
  (valid : x.Valid O) (old : x.sharing = some o) (next : x.target = some c) (party : j ∈ c.all) (own : key c j = me.vk)
  (link_eq : O.kemKey (O.linkKemSeed link) = c.linkKey j) (givers : parties b 128 x.who.all = some l) (long : 128 ≤ b.length)
  (sub : (g.map (·.1)).Sublist l) (many : 2 * x.who.f + 1 ≤ g.length) (on : OnCurves x.who.f 1280 g)
  (opened : ∀ a ∈ g, ∃ k < l.length, l.getD k 0 = a.1 ∧ unwrap O x (count x) j link a.1 b (place l.length k (giftSize x)) = some a.2)
  (share : s = ⟨made O (b.take 64) (cut b 64 64) o.rho o.t, c.name O, j, x.wide,
    ((through ((g.take (x.who.f + 1)).map (·.1)) (g.map (·.2)) 0 1280).getD · 0), link⟩)
theorem sub_fst {α : Type} (l : List ℕ) (f : ℕ → ℕ → Option α) :
    (((l.mapIdx fun k i => (f k i).map (i, ·)).filterMap id).map (·.1)).Sublist l := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.mapIdx_cons, List.filterMap_cons]
    cases f 0 a with
    | none => exact (ih fun k => f (k + 1)).cons _
    | some v => exact (ih fun k => f (k + 1)).cons₂ _
theorem took_of {me x j link b s r} (a : Receives O me x j link none b (.ok (s, r))) : ∃ o c l g, Took O me x j link b s o c l g := by
  unfold Receives at a
  split at a
  · cases a
  · rename_i L o c hL ho hc
    obtain ⟨d, dec, e⟩ := a
    cases d with
    | none => cases e
    | some g =>
      obtain ⟨sub, many, on⟩ := dec.1 g rfl
      simp only [Option.elim_some, Except.ok.injEq, Prod.mk.injEq] at e
      simp only [gifts, ho, hc, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hL
      split at hL
      · cases hL
      rename_i q
      rw [not_not] at q
      split at hL
      swap
      · cases hL
      rename_i l hl
      split at hL
      · cases hL
      rename_i len
      rw [ne_eq, not_not] at len
      cases hL
      refine ⟨o, c, l, g, q.1, ho, hc, q.2.1, q.2.2.1, q.2.2.2.2, hl, by omega, (sub.map _).trans (sub_fst ..), many, on, fun a ha => ?_, e.1⟩
      obtain ⟨y, hy, e'⟩ := List.mem_filterMap.1 (sub.subset ha)
      obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hy
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e'
      exact ⟨k, hk, List.getD_eq_getElem _ _ hk, by simpa only [count, giftSize, place, hc, Option.elim_some] using hv⟩
  · cases a
theorem unwrap_some {x n j link g b i v} (e : unwrap O x n j link g b i = some v) :
    let parcel := cut b (i + 64 * n + sigBytes) (kemBytes + packedLen 1280)
    O.digest 23 parcel = cut b (i + 64 * (j - 1)) 64 ∧ Gave O x g b i n ∧ ∃ u secret, unpack parcel kemBytes 1280 = some u ∧
      O.decapsulate (O.linkKemSeed link) (parcel.take kemBytes) = some secret ∧
      v = u.mapIdx fun c a => a - O.givePad secret (b.take 64) g j (cut b 64 64) (parcel.take kemBytes) c := by
  simp only [unwrap, bind, pure] at e
  split at e
  · cases e
  rename_i q
  rw [not_not] at q
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨u, hu, secret, hs, rfl⟩ := e
  exact ⟨q.1, q.2, u, secret, hu, hs, rfl⟩
end Gyre.Erasure
