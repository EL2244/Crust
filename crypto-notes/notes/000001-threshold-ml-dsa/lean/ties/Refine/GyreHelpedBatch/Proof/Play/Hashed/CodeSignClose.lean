import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeSignBase
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
/-! # Rounds of signing: the invariant after a round -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {τ : Bool} {B B' : Back c}
  {i : Fin c.N} {r : Run c.p} {z z' : Holder c} {A : Engine.Name c.p → Prop}

theorem sign_num_step {q v} (M : Mirror D ω k t B) (h : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) :
    Numbered D k' t' ∧ Solid ω B' ∧ (∀ z, Spot.dig z ∈ t'.read → (z, D.u (.dig z)) ∈ k'.seen) ∧
      (k'.helpers = B'.s.batches.length ∧ k'.nonces = B'.s.nonces.length) ∧
      (∀ y ∈ k'.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t'.read) ∧ Stable k k' :=
  let x := num_step M h nb; ⟨x.numbered, x.solid, x.noted, x.counts, x.seen, x.stable⟩

/-- A round of signer `i` changes its entry, the digests seen, pads and values of `G`, and the rounds of the attempts in `A`. -/
structure SignMoved (D : Lot c) (i : Fin c.N) (r : Run c.p) (z z' : Holder c) (A : Engine.Name c.p → Prop) (k k' : Notes c) (B B' : Back c) : Prop where
  here : k.signers i r = some z
  book : k' = { k.put i r z' with seen := k'.seen }
  same : z'.live = z.live ∧ z'.issued = z.issued
  cells : B'.C = B.C
  le : B.T.Le B'.T
  streams : ∀ lab g a j, B'.T (.stream lab g a j) = B.T (.stream lab g a j)
  coins : ∀ y, B'.T (.coin y) = B.T (.coin y)
  touch : Touch A i B.s B'.s
  run : ∀ a, A a → a.1.rid.run = r
  keys : B'.s.keys = B.s.keys ∧ B'.s.born = B.s.born ∧ B'.s.accepted = B.s.accepted
  ex : Extends B.s B'.s
  held : (∀ h ∈ z'.held, ∃ a d, HeldOk D k' B'.s i r h a d) ∧ (z'.held.map (·.1)).Nodup
variable (m : SignMoved D i r z z' A k k' B B')
include m
theorem SignMoved.self : k'.signers i r = some z' := by rw [m.book]; simp [Notes.put, Book.put]
theorem SignMoved.off {j q} (ne : j ≠ i ∨ q ≠ r) : k'.signers j q = k.signers j q := by rw [m.book]; exact sign_update k.signers i r _ ne.symm
theorem SignMoved.mirror {q v} (M : Mirror D ω k t B) (h : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) :
    Mirror D ω k' t' B' := by
  obtain ⟨n1, n2, n3, n4, n5, st⟩ := sign_num_step M h nb
  have gr : Grows t t' := steady_grows.step _ _ _ _ _ _ _ h
  obtain ⟨t1, t2, t3, t4, t5⟩ := m.touch.same
  refine ⟨n1, n2, n3, n4, n5, fun ρ tk u a b e => (M.cells ρ tk u a b (m.cells ▸ e)).imp fun _ h => h.mono st, fun C' lc => ?_⟩
  have G := M.good C' (m.cells ▸ lc)
  refine ⟨n2.later lc, G.procs.frame G.reach m.ex (t1 ▸ List.prefix_rfl) t2 (fun _ _ _ => by rw [t3]) (by rw [m.book]; rfl) (by rw [m.book]; rfl)
      st m.le (m.cells ▸ .refl _), G.labels.frame (fun _ _ => by rw [t3]) (by rw [m.book]; rfl) (by rw [m.book]; rfl) st m.le m.streams gr,
    fun j q w hw => ?_, fun j q => by rw [m.keys.2.2, ← G.signers.stored, m.book]; rfl, fun j q l lab e => ?_, fun j lab nm e => ?_⟩
  · by_cases e : j ≠ i ∨ q ≠ r
    · rw [m.off e] at hw
      have old := G.signers.ok j q w hw
      refine old.frame G.reach m.ex st (fun _ _ _ _ hm => t4 ▸ hm) fun u hu a ha => m.touch.rest a j ?_
      obtain ⟨a', d, H⟩ := old.2.2.2.1 u hu
      obtain rfl : a' = a := Option.some.inj (H.named.1.symm.trans ha)
      exact e.imp id fun ne y => ne (H.named.2.1.symm.trans (m.run _ y))
    · obtain ⟨rfl, rfl⟩ : j = i ∧ q = r := by simpa using e
      rw [m.self] at hw; cases hw
      obtain ⟨hi, h1, ⟨h2, h2'⟩, -⟩ := G.signers.ok j q z m.here
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
      refine ⟨hi, by rw [Links.holderKey_stable G.reach.core m.ex hy]; rfl, ⟨m.same.1 ▸ h2, fun b hb => ?_⟩, m.held⟩
      obtain ⟨n, e1, e2⟩ := h2' b (m.same.1 ▸ hb)
      exact ⟨n, st.lists.2.2.2.2.subset e1, t4 ▸ e2⟩
  · obtain ⟨y, h1, h2, h3, h4, h5⟩ := G.signers.taken j q l lab (by rw [m.book] at e; exact e)
    exact ⟨y, h1.mono st, h2, h3, h4, t5 ▸ h5⟩
  · obtain ⟨l, hl⟩ := G.signers.takes j lab nm (t5 ▸ e); exact ⟨l, st.lists.2.2.1.subset hl⟩

/-- The crate's attempt holds the book's, with the model's public value and share. -/
abbrev SignSame (D : Lot c) (k : Notes c) (s : Rec c) (T : Tab c) (i : Fin c.N) (r : Run c.p) {pk}
    (u : Attempt (c.setting r pk) × GyreHelped.Stage) (h : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage) : Prop :=
  u.1.id = h.1 ∧ u.1.S = h.2.1 ∧ u.2 = h.2.2 ∧ ∀ a d, HeldOk D k s i r h a d →
    u.1.d = d ∧ u.1.share.flat h.2.1 = Share.flat h.2.1 (shareAt T a i (namedAt D.O D.zero i r h.2.1 h.1.1))
theorem SignMoved.coded {a reply step} (hc : Calls D.key ω i r a reply @step) (M : Mirror D ω k t B) (sb : Stable k k') {st : State c}
    (X : Coded D ω k st B) {v : Except Abort Bytes} {v₀} {nt : a.Reply → Code c → State c → State c} (pads : PadsOk D k' B'.T)
    (note : ∀ x, ∃ l, nt (reply v) x { st with code := x } = { st with code := x, answered := l } ∧ Logs D k' B'.s { st with code := x, answered := l })
    (main : ∀ share pk (sp : Signer (c.setting r pk)), holderKey GyreHelped.expand slots (tableOf ω B.C) B.s i r = some (share, pk) →
      Play.Keyed D.key ω i r share sp → List.Forall₂ (SignSame D k B.s B'.T i r) sp.held z.held → (step D.O sp).1 = v ∧
        ∃ l, (step D.O sp).2 = { sp with held := l } ∧ List.Forall₂ (SignSame D k' B'.s B'.T i r) l z'.held) :
    (perform D.key D.g ω a .plain v₀ st nt).1 = reply v ∧ Coded D ω k' (perform D.key D.g ω a .plain v₀ st nt).2 B' := by
  have G := M.good _ (.refl _)
  obtain ⟨hi, hk, -, old, -⟩ := G.signers.ok i r z m.here
  obtain ⟨⟨share, pk⟩, hk⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨⟨pub, y⟩, e, ok₀⟩ := (X.parties _ (.refl _)).signers i r z m.here share pk hk
  obtain ⟨hp, sp, hs, ky, e1, e2, f⟩ := ok₀.frame (s' := B.s) G.labels hi m.le (.refl k) old
  obtain ⟨y', q1, q2⟩ := hc.present D.O st.record .plain st.code pub y _ sp e hp hs
  obtain ⟨m1, l, m2, m3⟩ := main share pk sp hk ky f
  rw [m1] at q1
  rw [m2] at q2
  obtain ⟨t1, t2, t3, t4, t5⟩ := m.touch.same
  unfold perform
  erw [some?_ok q1]
  obtain ⟨L, n1, n2⟩ := note (st.code.swap i r (pub, y'))
  refine ⟨rfl, ?_⟩
  show Coded D ω k' (nt (reply v) _ _) B'
  rw [n1]
  refine ⟨X.live, ⟨by rw [m.keys.1, m.keys.2.1, m.keys.2.2]; exact X.keys.same, fun a z kz => by rw [t3]; exact X.keys.said a z kz⟩,
    by rw [m.book]; exact X.counts, X.coins.frame sb m.le fun _ _ => m.coins _, m.cells ▸ X.cells.frame sb, X.masks.frame sb m.streams, pads, n2,
    fun C' lc => ?_⟩
  have G' := M.good C' (m.cells ▸ lc)
  refine (X.parties C' (m.cells ▸ lc)).frame G' m.ex sb m.le none (some (i, r)) (fun n _ => ⟨by rw [m.book]; rfl, rfl, fun _ => by rw [t1]⟩)
    (fun j q ne => ?_) (by simp) ?_
  · have ne' : j ≠ i ∨ q ≠ r := by by_contra x; push Not at x; exact ne (by rw [x.1, x.2])
    exact ⟨m.off ne', sign_update st.code.signers i r _ ne'.symm⟩
  · rintro _ ⟨⟩
    refine ⟨fun w hw sh pk' hk' => ?_, fun no => by rw [m.self] at no; cases no⟩
    rw [m.self] at hw; cases hw
    have := Links.holderKey_stable G'.reach.core m.ex (((keyAgree_tableOf (C := B.C) (C' := C') r).holderKey_eq GyreHelped.expand slots B.s i).symm.trans hk)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (this.symm.trans hk'))
    exact ⟨(pub, y'), by simp [Code.swap], hp, _, q2, ky, e1.trans m.same.1.symm, e2.trans m.same.2.symm, m3⟩
omit m

/-! ## The attempts of one signer -/
variable {s s' : Rec c} {T : Tab c}
theorem sign_place' {pk} {sp : Signer (c.setting r pk)} (h : List.Forall₂ (SignSame D k s T i r) sp.held z.held) (n) : sp.place n = z.place n := by
  unfold Signer.place Holder.place
  generalize sp.held = l at h
  generalize z.held = l' at h
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [List.findIdx_cons, e.1, ih]
theorem sign_find' {pk} {sp : Signer (c.setting r pk)} (f : List.Forall₂ (SignSame D k s T i r) sp.held z.held) (n) :
    (sp.held[sp.place n]? = none ∧ z.held[z.place n]? = none) ∨
      ∃ u h, sp.held[sp.place n]? = some (u, h.2.2) ∧ z.held[z.place n]? = some h ∧ SignSame D k s T i r (u, h.2.2) h := by
  rw [sign_place' f]
  rcases sign_at f (z.place n) with e | ⟨⟨u, st⟩, h, e1, e2, e⟩
  · exact .inl e
  · obtain rfl : st = h.2.2 := e.2.2.1
    exact .inr ⟨u, h, e1, e2, e⟩
theorem sign_found' {pk} {sp : Signer (c.setting r pk)} (f : List.Forall₂ (SignSame D k s T i r) sp.held z.held) {n h}
    (e : z.held[z.place n]? = some h) : ∃ u, sp.held[sp.place n]? = some (u, h.2.2) ∧ SignSame D k s T i r (u, h.2.2) h := by
  rcases sign_find' f n with ⟨-, e'⟩ | ⟨u, h', e1, e2, q⟩
  · rw [e] at e'; cases e'
  · rw [e] at e2; cases e2; exact ⟨u, e1, q⟩
section Moved
variable {p : ℕ} {h₀ a d} (held : ∀ h ∈ z.held, ∃ a d, HeldOk D k s i r h a d) (nd : (z.held.map (·.1)).Nodup) (hp : z.held[p]? = some h₀)
  (H : HeldOk D k s i r h₀ a d) (tc : Touch (· = a) i s s') (sb : Stable k k') (lb : Labels D k s T t)
include held nd hp H tc sb lb
theorem sign_others' {q h} (ne : q ≠ p) (hq : z.held[q]? = some h) : ∃ a d, HeldOk D k' s' i r h a d := by
  obtain ⟨a', d', H'⟩ := held h (List.mem_of_getElem? hq)
  refine ⟨a', d', H'.frame sb (tc.same.2.2.2.2 ▸ List.prefix_rfl) (tc.rest a' i (.inr fun e => ne ?_))⟩
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  refine (nd.getElem_inj_iff (i := q) (j := p) (hi := by simpa using l1) (hj := by simpa using l2)).1 ?_
  rw [List.getElem_map, List.getElem_map]
  exact (NameOf.unique lb (e ▸ H'.named.2.2) H.named.2.2).1
theorem sign_set' {st} (new : HeldOk D k' s' i r (h₀.1, h₀.2.1, st) a d) :
    (∀ h ∈ z.held.set p (h₀.1, h₀.2.1, st), ∃ a d, HeldOk D k' s' i r h a d) ∧ ((z.held.set p (h₀.1, h₀.2.1, st)).map (·.1)).Nodup := by
  refine ⟨fun h m => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := List.getElem?_of_mem m
    by_cases c : p = q
    · subst c
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hp).1] at hq
      cases hq; exact ⟨a, d, new⟩
    · rw [List.getElem?_set_ne c] at hq
      exact sign_others' held nd hp H tc sb lb (Ne.symm c) hq
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    rw [List.map_set]
    convert nd using 1
    exact List.ext_getElem (by simp) fun j _ _ => by rw [List.getElem_set]; split_ifs with e <;> simp [*]
theorem sign_drop' : (∀ h ∈ z.held.eraseIdx p, ∃ a d, HeldOk D k' s' i r h a d) ∧ ((z.held.eraseIdx p).map (·.1)).Nodup := by
  refine ⟨fun h m => ?_, nd.sublist ((List.eraseIdx_sublist _ _).map _)⟩
  obtain ⟨q, ne, hq⟩ := List.mem_eraseIdx_iff_getElem?.1 m
  exact sign_others' held nd hp H tc sb lb ne hq
omit nd hp H tc lb in
theorem sign_same' {T' pk} {l : List (Attempt (c.setting r pk) × GyreHelped.Stage)} (f : List.Forall₂ (SignSame D k s T' i r) l z.held) :
    List.Forall₂ (SignSame D k' s' T' i r) l z.held := sign_imp f fun u h m e => ⟨e.1, e.2.1, e.2.2.1, fun a' d' H' => by
  obtain ⟨a, d, H⟩ := held h m
  obtain ⟨rfl, rfl⟩ := H.unique H' sb
  exact e.2.2.2 a d H⟩
omit held nd hp tc lb in
theorem SignSame.set {T' pk} {u : Attempt (c.setting r pk)} {st} (e : SignSame D k s T' i r (u, h₀.2.2) h₀) :
    SignSame D k' s' T' i r (u, st) (h₀.1, h₀.2.1, st) := ⟨e.1, e.2.1, rfl, fun a' d' H' => by
  obtain rfl : a = a' := Option.some.inj ((Notes.attempt_mono sb H.named.1).symm.trans H'.named.1)
  obtain rfl : d = d' := (Prod.mk.inj (Option.some.inj (H.pub.symm.trans H'.pub))).2
  exact e.2.2.2 _ _ H⟩
end Moved
end Refine.GyreHelpedBatch.Play.Hashed
