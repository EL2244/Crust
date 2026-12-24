import Refine.GyreHelpedBatch.Proof.Play.BatchShape
import Refine.GyreHelpedBatch.Proof.Play.Slots
/-! # The oracles that serve a helper, and the model's streams -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

section Near
variable {g : Geometry} {me : Fin g.M} {st st' : Deal.Streams g.M}
/-- Two families of streams agree where helper `me` deals, and where it takes. -/
def Out (me : Fin g.M) (st st' : Deal.Streams g.M) : Prop := ∀ b u i, u < 3 → st me b (Nat.pair u i) = st' me b (Nat.pair u i)
def Into (me : Fin g.M) (st st' : Deal.Streams g.M) : Prop := ∀ a u i, u < 3 → st a me (Nat.pair u i) = st' a me (Nat.pair u i)
theorem Out.random (h : Out me st st') (u) : Deal.randomPoly g st me u = Deal.randomPoly g st' me u := by
  unfold Deal.randomPoly; congr 1; funext j; exact h j 0 u (by omega)
theorem Out.cover (h : Out me st st') (u) : Deal.coverPoly g st me u = Deal.coverPoly g st' me u := by
  unfold Deal.coverPoly; congr 2; funext j; exact h j 1 u (by omega)
theorem Out.sent (h : Out me st st') (cnt) : Deal.sent g cnt st me = Deal.sent g cnt st' me := by
  funext j
  unfold Deal.sent
  simp only [h.random, h.cover]
  congr 2; funext x v; exact congrArg _ (h j 2 x (by omega))
theorem Out.own (h : Out me st st') {x cnt} (o : IsOwn x cnt st me) : IsOwn x cnt st' me :=
  ⟨by simpa only [h.random] using o.randoms, by simpa only [h.cover] using o.covers⟩
theorem Out.tape (h : Out me st st') (h' : Into me st st') (got) : Deal.tape g st got me = Deal.tape g st' got me := by
  unfold Deal.tape; congr 1; funext i u
  unfold Deal.takenRandom
  split_ifs with e
  · rw [e, h.random]
  · exact h' i 0 u (by omega)
  · exact congrArg _ (h' i 2 u (by omega))
theorem Out.covers (h : Out me st st') (h' : Into me st st') (cnt got) : Deal.covers g cnt st got me = Deal.covers g cnt st' got me := by
  unfold Deal.covers; congr 1; funext i u
  unfold Deal.takenCover
  by_cases e : i = me
  · rw [if_pos e, if_pos e, e, h.cover]
  rw [if_neg e, if_neg e]
  by_cases e' : me ∈ Deal.solved g i
  · rw [if_pos e', if_pos e']; exact congrArg _ (h' i 2 _ (by omega))
  · rw [if_neg e', if_neg e']; exact h' i 1 u (by omega)

variable {α P : Type} {O₁ O₂ : Oracles} {w : Part g α} {I : shows.Program P} {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g}
/-- The two oracles give the helper the same streams in both takes. -/
def Near (O₁ O₂ : Oracles) (w : Part g α) (y : Helper g) : Prop := ∀ k < 2,
  Out w.me (y.streams O₁ w k) (y.streams O₂ w k) ∧ Into w.me (y.streams O₁ w k) (y.streams O₂ w k)
theorem Near.held (h : Near O₁ O₂ w y) {k} (hk : k < 2) : y.held O₁ w k = y.held O₂ w k := by
  unfold Helper.held
  rw [(h k hk).1.tape (h k hk).2, (h k hk).1.covers (h k hk).2]
theorem Near.node (h : Near O₁ O₂ w y) : y.node O₁ w = y.node O₂ w := by
  rw [node_eq, node_eq, h.held (by omega), h.held (k := 1) (by omega)]
theorem inv_congr (h : Inv O₁ w I Y x y) (hn : w.nonce O₁ = w.nonce O₂) (hs : y.stage = .running ∨ y.stage = .passed → Near O₁ O₂ w y) :
    Inv O₂ w I Y x y := by
  have co (h : GyreHelpedBatch.Core O₁ w x) : GyreHelpedBatch.Core O₂ w x := { h with nonce := hn ▸ h.nonce }
  have ea (h : Early O₁ w I Y x) : Early O₂ w I Y x := { h with core := co h.core }
  have ra {τ cv l} (h : Ran O₁ w x y τ cv l) : Ran O₂ w x y τ cv l :=
    { h with core := co h.core, held := ((hs (.inl h.stage)).held (by omega)).symm.trans h.held }
  have ch {τ τ' cv l a} (h : Checking O₁ w Y x y τ τ' cv l a) : Checking O₂ w Y x y τ τ' cv l a :=
    { h with core := co h.core, held := ((hs (.inl h.stage)).held (by omega)).symm.trans h.held }
  have fo {τ τ' cv l a c} (h : Folding O₁ w Y x y τ τ' cv l a c) : Folding O₂ w Y x y τ τ' cv l a c :=
    { h with toChecking := ch h.toChecking }
  have nd (s : y.stage = .running) : y.node O₂ w = y.node O₁ w := (hs (.inl s)).node.symm
  unfold Inv at h ⊢
  cases e : x.step <;> rw [e] at h <;> simp only [] at h ⊢
  · exact ⟨ea h.1, h.2⟩
  · exact ⟨ea h.1, h.2⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨ea h1, h2, h3, h4, h5, h6, h7, h8, (hs (.inl h3) 0 (by omega)).1.own h9⟩
  · obtain ⟨τ, cv, l, lg, xs, k, i, h1, h2⟩ := h
    exact ⟨τ, cv, l, lg, xs, k, i, { h1 with toRan := ra h1.toRan }, h2⟩
  · obtain ⟨τ, cv, l, a, h1, h2, h3, h4, h5⟩ := h
    exact ⟨τ, cv, l, a, ra h1, h2, h3, (hs (.inl h1.stage) 1 (by omega)).1.own h4, h5⟩
  · obtain ⟨τ, τ', cv, l, a, h1, h2⟩ := h
    rw [nd h1.stage]; exact ⟨τ, τ', cv, l, a, ch h1, h2⟩
  · split_ifs at h ⊢
    · obtain ⟨τ, τ', cv, l, a, h1, h2⟩ := h
      rw [nd h1.stage]; exact ⟨τ, τ', cv, l, a, ch h1, h2⟩
    · obtain ⟨τ, τ', cv, l, a, c, hl, h1, h2⟩ := h
      rw [nd h1.stage]; exact ⟨τ, τ', cv, l, a, c, hl, fo h1, h2⟩
  · obtain ⟨τ, τ', cv, l, a, c, h1, h2⟩ := h
    rw [nd h1.stage]; exact ⟨τ, τ', cv, l, a, c, fo h1, h2⟩
  · obtain ⟨τ, τ', cv, l, a, c, hl, h1, h2⟩ := h
    rw [nd h1.stage]; exact ⟨τ, τ', cv, l, a, c, hl, fo h1, h2⟩
  · obtain ⟨τ, τ', cv, l, a, F, G, H, ρ, h1, h2⟩ := h
    rw [nd h1.stage]; exact ⟨τ, τ', cv, l, a, F, G, H, ρ, ch h1, h2⟩
  · rw [nd h.2.2.1]; exact ⟨co h.1, h.2⟩
  · rw [nd h.2.2.1]; exact ⟨co h.1, h.2⟩
  · rw [← (hs (.inr h.2.2.1)).node]; exact h
  · exact h
end Near

variable {O key} {ω : Table c.p lock} {n : ℕ} {e e' : Entry c} {O' O'' : Oracles} {A : Mat}
/-- The input of a stream between the helper and `b`. -/
def dealInp (key : Keys c) (e : Entry c) (t u : ℕ) (b x y : Fin c.M) : Inp :=
  (label "deal", [ofFn (key e.r (.inl e.j) (.inl b)), e.y.rid, [.ofNat 256 (t + 1), .ofNat 256 u], le 4 x, le 4 y])
/-- The oracles `O'` give helper `n` its nonce, the digests of `O`, and the table's streams with honest helpers. -/
structure Serves (O : Oracles) (key : Keys c) (ω : Table c.p lock) (n : ℕ) (e : Entry c) (O' : Oracles) : Prop where
  nonce : O'.digest (label "nonce") [ofFn (key e.r (.inl e.j) (.inl e.j)), le 4 e.j, ofFn (c.seed (.inl e.given.1)), ofFn e.given.2] = nonceAt n e.given.2
  batch : O'.digest (label "batch") = O.digest (label "batch")
  common : O'.digest (label "common") = O.digest (label "common")
  deal : ∀ t < 2, ∀ u < 3, ∀ b x y, (x = e.j ∧ y = b ∨ x = b ∧ y = e.j) →
    O'.values (dealInp key e t u b x y).1 (dealInp key e t u b x y).2 = if b ∈ c.Ch then
      O.values (dealInp key e t u b x y).1 (dealInp key e t u b x y).2
    else fun i => ω.streams e.r (.inl (e.t, e.ns)) t (.inl x) (.inl y) (Nat.pair u i)
theorem Serves.of (h : Serves O key ω n e O') (f : e'.j = e.j ∧ e'.r = e.r ∧ e'.t = e.t ∧ e'.ns = e.ns ∧ e'.y.rid = e.y.rid)
    (hs : e'.given = e.given := by rfl) : Serves O key ω n e' O' := by
  obtain ⟨j, r, t, ns, y, _, _, sd⟩ := e
  obtain ⟨j', r', t', ns', y', _, _, sd'⟩ := e'
  obtain rfl : sd' = sd := hs
  obtain ⟨rfl, rfl, rfl, rfl, f⟩ := f
  replace f : y'.rid = y.rid := f
  exact ⟨h.nonce, h.batch, h.common, fun t ht u hu b x z hb => by simpa only [dealInp, f] using h.deal t ht u hu b x z hb⟩
theorem mem_dealt {z} : z ∈ dealt key ω e ↔ ∃ t < 2, ∃ u < 3, ∃ b ∉ c.Ch, ∃ x y, (x = e.j ∧ y = b ∨ x = b ∧ y = e.j) ∧
    z = (dealInp key e t u b x y, fun i => ω.streams e.r (.inl (e.t, e.ns)) t (.inl x) (.inl y) (Nat.pair u i)) := by
  simp only [dealt, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨t, ht, u, hu, b, hb, p, rfl | rfl, rfl⟩
    · exact ⟨t, ht, u, hu, b, hb, _, _, .inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨t, ht, u, hu, b, hb, _, _, .inr ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨t, ht, u, hu, b, hb, x, y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨t, ht, u, hu, _, hb, _, .inl rfl, rfl⟩
    · exact ⟨t, ht, u, hu, _, hb, _, .inr rfl, rfl⟩
theorem dealInp_inj {t u b x y t' u' b' x' y'} (ht : t < 2) (ht' : t' < 2) (hu : u < 3) (hu' : u' < 3)
    (h : dealInp key e t u b x y = dealInp key e t' u' b' x' y') : t = t' ∧ u = u' ∧ x = x' ∧ y = y' := by
  simp only [dealInp, Prod.mk.injEq, List.cons.injEq, true_and, and_true, Fin.ext_iff, Fin.val_ofNat] at h
  obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨by omega, by omega, Fin.ext (le4_inj (helper_lt _) (helper_lt _) h3), Fin.ext (le4_inj (helper_lt _) (helper_lt _) h4)⟩
/-- The oracles of a call before its MACs are set. -/
def withCoin (O : Oracles) (key : Keys c) (ω : Table c.p lock) (n : ℕ) (e : Entry c) (more : List (Inp × (ℕ → Fq))) : Oracles :=
  (dealt key ω e ++ more).foldl setValues
    (setDigest O (label "nonce", [ofFn (key e.r (.inl e.j) (.inl e.j)), le 4 e.j, ofFn (c.seed (.inl e.given.1)), ofFn e.given.2]) (nonceAt n e.given.2))
theorem setDigest_ne (O : Oracles) (x : Inp) (v) {l} (h : l ≠ x.1) : (setDigest O x v).digest l = O.digest l := by
  funext p
  simp only [setDigest]
  rw [if_neg fun e => h (by rw [← e])]
theorem serves_withCoin (hj : e.j ∉ c.Ch) {more} (hm : ∀ z ∈ more, z.1.1 ≠ label "deal") : Serves O key ω n e (withCoin O key ω n e more) := by
  refine ⟨?_, ?_, ?_, fun t ht u hu b x y hb => ?_⟩
  · rw [withCoin, foldl_digest]; exact if_pos rfl
  · rw [withCoin, foldl_digest]; exact setDigest_ne _ _ _ (by dsimp only; decide)
  · rw [withCoin, foldl_digest]; exact setDigest_ne _ _ _ (by dsimp only; decide)
  · split_ifs with bad
    · refine foldl_miss _ fun z hz same => ?_
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨t', ht', u', hu', b', hb', x', y', hx, rfl⟩ := mem_dealt.1 hz
        obtain ⟨-, -, rfl, rfl⟩ := dealInp_inj ht' ht hu' hu same
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst_vars <;> contradiction
      · exact hm z hz (congrArg Prod.fst same)
    · refine foldl_hit _ (List.mem_append_left _ (mem_dealt.2 ⟨t, ht, u, hu, b, bad, x, y, hb, rfl⟩)) fun z hz same => ?_
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨t', ht', u', hu', b', hb', x', y', hx, rfl⟩ := mem_dealt.1 hz
        obtain ⟨rfl, rfl, rfl, rfl⟩ := dealInp_inj ht' ht hu' hu same
        rfl
      · exact absurd (congrArg Prod.fst same) (hm z hz)
theorem serves_base (hj : e.j ∉ c.Ch) : Serves O key ω n e (base O key ω n e) := by
  have := serves_withCoin (O := O) (key := key) (ω := ω) (n := n) hj (more := []) (by simp)
  rwa [withCoin, List.append_nil] at this
theorem Serves.part_nonce (h : Serves O key ω n e O') : (e.part key A).nonce O' = ofFn (nonceAt n e.given.2) := congrArg ofFn h.nonce
theorem streams_out (O : Oracles) {y : Helper c.g} (hy : y.rid = e.y.rid) (t u i b) : y.streams O (e.part key A) t e.j b (Nat.pair u i) =
    O.values (dealInp key e t u b e.j b).1 (dealInp key e t u b e.j b).2 i := by
  simp only [Helper.streams, GyreHelpedBatch.streams, Entry.part, if_true, Nat.unpair_pair, hy, dealInp]
theorem streams_in (O : Oracles) {y : Helper c.g} (hy : y.rid = e.y.rid) (t u i a) : y.streams O (e.part key A) t a e.j (Nat.pair u i) =
    O.values (dealInp key e t u a a e.j).1 (dealInp key e t u a a e.j).2 i := by
  simp only [Helper.streams, GyreHelpedBatch.streams, Entry.part, Nat.unpair_pair, hy, dealInp]
  congr 6
  exact ite_eq_right_iff.2 Eq.symm
theorem Serves.near (h : Serves O key ω n e O') (h' : Serves O key ω n e O'') : Near O' O'' (e.part key A) e.y := fun k hk =>
  ⟨fun b u i hu => by
    show e.y.streams O' _ k e.j b _ = e.y.streams O'' _ k e.j b _
    rw [streams_out _ rfl, streams_out _ rfl, h.deal k hk u hu b _ _ (.inl ⟨rfl, rfl⟩), h'.deal k hk u hu b _ _ (.inl ⟨rfl, rfl⟩)],
  fun a u i hu => by
    show e.y.streams O' _ k a e.j _ = e.y.streams O'' _ k a e.j _
    rw [streams_in _ rfl, streams_in _ rfl, h.deal k hk u hu a _ _ (.inr ⟨rfl, rfl⟩), h'.deal k hk u hu a _ _ (.inr ⟨rfl, rfl⟩)]⟩

/-- The streams that the model's process deals from are those of the serving oracles. -/
theorem Serves.out (h : Serves O key ω n e O') (hj : e.j ∉ c.Ch) {m : Proc c.p c.k} (hp : m.party = .inl e.j) (hr : m.run = e.r) {t}
    (ht : t < 2) (hd : m.dealNamed[t]? = some (e.named O key t true)) :
    Out (g := c.g) e.j (e.y.streams O' (e.part key A) t) (m.streams ω (.inl (e.t, e.ns)) t) := fun b u i hu => by
  rw [streams_out _ rfl, h.deal t ht u hu b _ _ (.inl ⟨rfl, rfl⟩), Proc.streams, Proc.stream, hp, hr,
    if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl e.j)) fun z => hj z.2]
  by_cases bad : b ∈ c.Ch
  · rw [if_pos bad, if_pos ⟨rfl, bad⟩, List.getD_eq_getElem?_getD, hd, ← streams_out (A := 0) O rfl]; rfl
  · rw [if_neg bad, if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl b)) fun z => bad z.2]
theorem Serves.into (h : Serves O key ω n e O') (hj : e.j ∉ c.Ch) {m : Proc c.p c.k} (hp : m.party = .inl e.j) (hr : m.run = e.r) {t}
    (ht : t < 2) (hd : m.takeNamed[t]? = some (e.named O key t false)) :
    Into (g := c.g) e.j (e.y.streams O' (e.part key A) t) (m.streams ω (.inl (e.t, e.ns)) t) := fun a u i hu => by
  rw [streams_in _ rfl, h.deal t ht u hu a _ _ (.inr ⟨rfl, rfl⟩), Proc.streams, Proc.stream, hp, hr]
  by_cases bad : a ∈ c.Ch
  · rw [if_pos bad, if_pos ⟨rfl, bad⟩, List.getD_eq_getElem?_getD, hd, ← streams_in (A := 0) O rfl]; rfl
  · rw [if_neg bad, if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl a)) fun z => bad z.2, if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl e.j)) fun z => hj z.2]
/-- The counts of takes and dealings fit the view. -/
def Entry.Counted (e : Entry c) : Prop := e.y.got.length = takesIn e.y.view ∧ takesIn e.y.view ≤ e.y.counts.length
theorem Serves.held (h : Serves O key ω n e O') (hj : e.j ∉ c.Ch) (hc : e.Counted) (pk) {t} (ht : t < 2) :
    e.y.held O' (e.part key A) t = (procOf O key e pk).held ω (.inl (e.t, e.ns)) e.y.view t := by
  unfold Helper.held Proc.held
  simp only [procOf]
  split_ifs with lt
  swap
  · rfl
  have o := h.out (A := A) hj (m := procOf O key e pk) rfl rfl ht (by simp [procOf, lt.trans_le hc.2])
  have i := h.into (A := A) hj (m := procOf O key e pk) rfl rfl ht (by simp [procOf, hc.1 ▸ lt])
  have g : (fun a => (e.y.got.map fun v => (Sum.elim v fun _ => [] : Role c.p → List Fq)).getD t (fun _ => []) (.inl a)) =
      e.y.got.getD t fun _ => [] := by
    funext a
    rw [List.getD_eq_getElem _ _ (by simpa [hc.1] using lt), List.getD_eq_getElem _ _ (hc.1 ▸ lt), List.getElem_map]; rfl
  rw [g]
  exact Prod.ext (o.tape i _) (o.covers i _ _)
theorem Serves.node (h : Serves O key ω n e O') (hj : e.j ∉ c.Ch) (hc : e.Counted) (pk) :
    e.y.node O' (e.part key (GyreHelped.expand pk.1)) = (procOf O key e pk).signAt GyreHelped.expand ω e.y.view := by
  rw [node_part, h.held hj hc pk (by omega), h.held hj hc pk (t := 1) (by omega)]; rfl
theorem counted_of {s : Rec c} (r : Reach ω s) {pk} (hm : s.batches[n]? = some (procOf O key e pk)) : e.j ∉ c.Ch ∧ e.Counted := by
  obtain ⟨j, h1, h2, -⟩ := r.basic.batches n _ hm
  obtain ⟨h3, -, -, h4⟩ := r.basic.counted _ (List.mem_of_getElem? hm)
  obtain rfl : e.j = j := Sum.inl.inj h1
  exact ⟨h2, by simpa [procOf] using h3, h4⟩
/-- **The node under `base` is the model's.** -/
theorem node_base {s : Rec c} (r : Reach ω s) {m : Proc c.p c.k} (hm : s.batches[n]? = some m) (h : Live O key ω e m) {pk}
    (f : m.party = .inl e.j ∧ m.run = e.r ∧ m.task = e.t ∧ m.pk = pk) :
    HEq (m.signAt GyreHelped.expand ω m.view) (e.y.node (base O key ω n e) (e.part key (GyreHelped.expand pk.1))) := by
  obtain rfl := h.eq f
  obtain ⟨hj, hc⟩ := counted_of r hm
  exact heq_of_eq ((serves_base hj).node hj hc pk).symm
end Refine.GyreHelpedBatch.Play
