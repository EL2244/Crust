import KeyMoves.Proof.Facts
import KeyMoves.Proof.NodeForm

/-! # The runs behind an admitted set-up agree -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m j : ℕ} {su rid : T.Name}
  {x : Setup T} {K : Com T} {r r' : Run T} {kind : Kind} {L : Finset ℕ} {list : List ((ℕ × ℕ) × T.Name)}

theorem pairs_nodup (L : Finset ℕ) : (pairs L).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => ((rising_nodup L).filter _).map fun _ _ e => (Prod.mk.inj e).2, (rising_nodup L).imp fun ne => ?_⟩
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨_, _, rfl⟩ ⟨_, _, e⟩; exact ne (Prod.mk.inj e).1.symm
theorem Layout.Fits.holders {y : Layout} (h : y.Fits D L K kind) (hK : K.Ok D) {U} (hU : U ∈ y.family) : K.f + 1 ≤ #(L \ U) := by
  have := le_card_sdiff U L
  have := hK.2.2.1
  cases kind
  · obtain ⟨a, -, b⟩ := h.2.1 rfl
    rw [a] at hU; have := (mem_powersetCard.1 hU).2; omega
  · obtain ⟨a, b, -, c⟩ := h.2.2.1 rfl
    have := (b U hU).2; omega
  · rw [h.2.2.2.1 rfl] at hU; simp at hU

/-- The members outside `C` have accepted with the runs `who`. -/
structure Accord (D : Design T) (st : State T) (tr : List (State T)) (su : T.Name) (K : Com T) (kind : Kind) (L : Finset ℕ) (rid : T.Name)
    (list : List ((ℕ × ℕ) × T.Name)) (who : ℕ → ℕ × ℕ × Run T) : Prop where
  (adm : K.Admissible D) (fits : (D.forest K kind L).Fits D L K kind) (lines : L ⊆ K.all)
  (name : su = D.H (.su rid list)) (task : ∃ heard, rid = D.H (.rid (.setup K kind L) heard)) (shut : rid ∉ st.past.opened)
  all : list.map Prod.fst = pairs L
  run : ∀ l ∈ L \ K.bad D, Was (st :: tr) (who l).1 (who l).2.1 (who l).2.2 ∧ (who l).2.2.step = 4 ∧ (who l).2.2.Sets D K kind L ∧
    (who l).2.2.me = ⟨false, l⟩ ∧ (who l).2.2.rid = rid ∧ (∀ l' ∈ L.erase l, (who l).2.2.entry D (D.forest K kind L) l' ∈ list) ∧
    st.past.accepted su l = some ((who l).2.2.written D K kind)
  only : ∀ j x, st.past.accepted su j = some x → j ∈ L \ K.bad D
  seats : ∀ l ∈ L \ K.bad D, ∃ q, K.line l = some (q, q) ∧ (st.place q).seat = some (K, l)
theorem Took.sets (hH : Injective D.H) (h : Trace D C k tr) (a : Took D tr su j x p n r list) {heard list'} (e : su = suOf D K kind L heard list') :
    r.Sets D K kind L ∧ r.me = ⟨false, j⟩ ∧ r.rid = D.H (.rid (.setup K kind L) heard) ∧ list = list' ∧ x = r.written D K kind := by
  obtain ⟨I, hI⟩ := a.invite
  have b := (h.fine a.was).sets (by have := a.step; omega) hI
  obtain ⟨heard', hr⟩ := b.name
  have := a.name.symm.trans e
  simp only [suOf, hH.eq_iff, Word.su.injEq] at this
  obtain ⟨e1, rfl⟩ := this
  have e2 := hr.symm.trans e1
  simp only [hH.eq_iff, Word.rid.injEq, Task.setup.injEq] at e2
  obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := e2
  exact ⟨b, by rw [← a.me, ← b.old], e1, rfl, a.form⟩
theorem Trace.accord (hH : Injective D.H) (h : Trace D C k (st :: tr)) (e : su ∈ st.past.admitted) : ∃ K kind L rid list who, Accord D st tr su K kind L rid list who := by
  obtain ⟨K, kind, L, heard, list, j, x, hs, hx, sig⟩ := h.record hH e
  have from_ {j x} (hx : st.past.accepted su j = some x) : ∃ z : ℕ × ℕ × Run T, Was (st :: tr) z.1 z.2.1 z.2.2 ∧ z.2.2.step = 4 ∧ z.2.2.Sets D K kind L ∧
      z.2.2.me = ⟨false, j⟩ ∧ z.2.2.rid = D.H (.rid (.setup K kind L) heard) ∧ (∀ l' ∈ L.erase j, z.2.2.entry D (D.forest K kind L) l' ∈ list) ∧
      x = z.2.2.written D K kind ∧ list.map Prod.fst = pairs L := by
    obtain ⟨p, n, r, list', a⟩ := h.took hx
    obtain ⟨b, c, d, rfl, rfl⟩ := a.sets hH h hs
    have own := a.own; have all := a.all; rw [b.sets] at own all
    exact ⟨(p, n, r), a.was, a.step, b, c, d, own, rfl, all⟩
  have mem (l) : ∃ z : ℕ × ℕ × Run T, l ∈ L \ K.bad D → Was (st :: tr) z.1 z.2.1 z.2.2 ∧ z.2.2.step = 4 ∧ z.2.2.Sets D K kind L ∧
      z.2.2.me = ⟨false, l⟩ ∧ z.2.2.rid = D.H (.rid (.setup K kind L) heard) ∧ (∀ l' ∈ L.erase l, z.2.2.entry D (D.forest K kind L) l' ∈ list) ∧
      st.past.accepted su l = some (z.2.2.written D K kind) := by
    by_cases hl : l ∈ L \ K.bad D
    · obtain ⟨q, -, -, hq⟩ := h.claim_good hH (mem_sdiff.1 hl).2 (sig l (mem_sdiff.1 hl).1)
      obtain ⟨x, hx, -⟩ := h.signed_accept hH hq
      obtain ⟨z, a, b, c, d, e, f, rfl, -⟩ := from_ hx
      exact ⟨z, fun _ => ⟨a, b, c, d, e, f, hx⟩⟩
    · obtain ⟨z, -⟩ := from_ hx; exact ⟨z, fun h => absurd h hl⟩
  choose who hwho using mem
  obtain ⟨z, a, b, c, -, d, -, -, all⟩ := from_ hx
  refine ⟨K, kind, L, _, list, who, c.adm, c.fits, c.lines, hs, ⟨_, rfl⟩, fun ho => ?_, all, hwho, fun j x hx => ?_, fun l hl => ?_⟩
  · obtain ⟨p, n, r, w, h2, hr, no⟩ := h.opened_origin hH ho
    obtain ⟨e1, -, e2, -⟩ := h.same_rid hH w a h2 (by omega) (hr.trans d.symm)
    obtain ⟨I, hI⟩ := c.invite
    have g := ((h.fine w).sets h2 (e1.trans hI)).good
    have : r.sets = z.2.2.sets := by simp only [Run.sets, e2]
    rw [this, c.sets] at g
    have := (hwho _ g).2.2.2.2.2.2
    rw [hs, suOf, no] at this; cases this
  · obtain ⟨z, -, -, c, d, -⟩ := from_ hx
    have := c.good; rwa [d] at this
  · obtain ⟨q, a, b, -⟩ := h.claim_good hH (mem_sdiff.1 hl).2 (sig l (mem_sdiff.1 hl).1); exact ⟨q, a, b⟩

variable {who : ℕ → ℕ × ℕ × Run T} {a b : ℕ}
/-- Two ends outside `C` hold one run key, and one seed for each member that holds neither. -/
theorem Accord.ends (hH : Injective D.H) (c : Accord D st tr su K kind L rid list who) (ha : a ∈ L \ K.bad D) (hb : b ∈ L \ K.bad D) (ne : a ≠ b) :
    (who a).2.2.key D ⟨false, b⟩ = (who b).2.2.key D ⟨false, a⟩ ∧
      ∀ U ∈ (D.forest K kind L).family, a ∉ U → b ∉ U → (who a).2.2.node U = (who b).2.2.node U := by
  obtain ⟨-, -, -, ma, ra, ea, -⟩ := c.run a ha
  obtain ⟨-, -, -, mb, rb, eb, -⟩ := c.run b hb
  have e := List.inj_on_of_nodup_map (c.all ▸ pairs_nodup L) (ea b (mem_erase.2 ⟨ne.symm, (mem_sdiff.1 hb).1⟩)) (eb a (mem_erase.2 ⟨ne, (mem_sdiff.1 ha).1⟩))
    (by simp only [Run.entry, ma, mb, min_comm a b, max_comm a b])
  simp only [Run.entry, Run.pairKey, ma, mb, min_comm b a, max_comm b a, Prod.mk.injEq, true_and, hH.eq_iff, Word.entry.injEq, Key.prf.injEq,
    List.map_inj_left] at e
  refine ⟨e.2.2.1, fun U hU na nb => (e.2.1 U (List.mem_filter.2 ⟨Layout.mem_members.2 ⟨c.fits.2.2.2.2.2.1 U hU, hU⟩, ?_⟩))⟩
  rcases le_total a b with h | h <;> simp [h, na, nb]

end KeyMoves
