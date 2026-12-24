import Consensus.Proof.Term
/-! Paths of notarized blocks inside one epoch, and safety inside one epoch. -/
namespace Consensus
open Common Finset Classical

variable (G : Setting) (L s : Log) (T : Term)

/-- A link inside the term: a child that passed its test, on a parent that is the turn or no turn. -/
def TLink (y x : Header) : Prop := Link G y x ∧ (y = T.turn ∨ ¬ y.IsTurn) ∧ Hashed L y ∧ Hashed L x
abbrev TExt := Relation.ReflTransGen (TLink G L T)
/-- The epoch e starts right after the header o. -/
def Opens (o : Header) (e : ℕ) : Prop :=
  epochOf G.length (o.height + 1) = e ∧ (IsLast G.length o.height ∨ o.height = 0)
/-- Each view between the parent view and the view of p is nullified. -/
def Nulls (p : Proposal) : Prop := ∀ w : U64, p.parent < w → w < p.view → Carried L s T s (.nullify p.epoch w)

/-- The proposal p is notarized with the block x, which stands by links of notarized blocks on the header o where its
epoch opens. -/
inductive Path : Header → Proposal → Header → Prop
  | first0 {o p x} : Carried L s T s (.notarize p) → (p.parent : ℕ) = 0 → 0 < (p.view : ℕ) → Nulls L s T p →
      Opens G o p.epoch → (o = T.turn ∨ ¬ o.IsTurn) → Link G o x → p.payload = (digest (S G) x).1 →
      epochOf G.length x.height = p.epoch → Hashed L o → Hashed L x → Path o p x
  | first {o p r x y} : Carried L s T s (.notarize p) → 0 < (p.parent : ℕ) → (p.parent : ℕ) < p.view → Nulls L s T p →
      r.epoch = p.epoch → r.view = p.parent → Path o r y → Link G y x → p.payload = (digest (S G) x).1 →
      epochOf G.length x.height = p.epoch → Hashed L x → Path o p x
  | again {o p r x} : Carried L s T s (.notarize p) → 0 < (p.parent : ℕ) → (p.parent : ℕ) < p.view → Nulls L s T p →
      r.epoch = p.epoch → r.view = p.parent → Path o r x → IsLast G.length x.height → p.payload = (digest (S G) x).1 →
      epochOf G.length x.height = p.epoch → Path o p x

variable {G L s T}

theorem epoch_succ (hL : 2 ≤ G.length) {h : ℕ} (hl : IsLast G.length h) :
    epochOf G.length (h + 1) = epochOf G.length h + 1 := by
  unfold IsLast at hl; unfold epochOf
  have e1 := Nat.div_add_mod h G.length
  have h1 : h + 1 = G.length * (h / G.length + 1) := by rw [Nat.mul_add, mul_one]; omega
  rw [h1, Nat.mul_div_cancel_left _ (by omega)]

theorem epoch_same (hL : 2 ≤ G.length) {h : ℕ} (hl : ¬ IsLast G.length h) :
    epochOf G.length (h + 1) = epochOf G.length h := by
  unfold IsLast at hl; unfold epochOf
  have h1 := Nat.mod_lt h (show 0 < G.length by omega)
  have e1 := Nat.div_add_mod h G.length
  have e2 := Nat.div_add_mod (h + 1) G.length
  have h3 : (h + 1) % G.length = h % G.length + 1 := by
    rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have := Nat.mod_lt (h + 1) (show 0 < G.length by omega)
  nlinarith [Nat.div_le_self h G.length]

structure PathFacts (o : Header) (p : Proposal) (x : Header) : Prop where
  ext : TExt G L T o x
  lt : (o.height : ℕ) < x.height
  epoch : epochOf G.length x.height = p.epoch
  opens : Opens G o p.epoch
  payload : p.payload = (digest (S G) x).1
  hx : Hashed L x
  ho : Hashed L o
  carried : Carried L s T s (.notarize p)
  view : (p.parent : ℕ) < p.view
  turn : x.IsTurn → IsLast G.length x.height

theorem Path.facts (hL : 2 ≤ G.length) {o p x} (hp : Path G L s T o p x) : PathFacts (G := G) (L := L) (s := s) (T := T) o p x := by
  induction hp with
  | first0 hc h0 hv hn hop hot hch hpay hep hho hhx =>
    exact ⟨.single ⟨hch, hot, hho, hhx⟩, by have := hch.1.1; omega, hep, hop, hpay, hhx, hho, hc, by omega, hch.1.2.2⟩
  | @first p r x y hc h0 hv hn hre hrv hpr hch hpay hep hhx ih =>
    have hy : y = T.turn ∨ ¬ y.IsTurn := by
      right; intro ht
      have h1 := epoch_succ hL (ih.turn ht)
      have h2 : x.height.val = y.height + 1 := hch.1.1
      have := ih.epoch; have := hep; rw [hre] at *
      rw [← h2] at h1; omega
    exact ⟨ih.ext.tail ⟨hch, hy, ih.hx, hhx⟩, by have := hch.1.1; have := ih.lt; omega, hep, hre ▸ ih.opens, hpay, hhx,
      ih.ho, hc, hv, hch.1.2.2⟩
  | again hc h0 hv hn hre hrv hpr hlast hpay hep ih =>
    exact ⟨ih.ext, ih.lt, hep, hre ▸ ih.opens, hpay, ih.hx, ih.ho, hc, hv, fun _ => hlast⟩


section safe
variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hs : s <:+ L) (hF : Few s T) (hT : T.Fits (S G))
include hS hC hA hs hF hT

/-- A carried finalize vote has a carried notarize vote under it. -/
theorem notarized_of_finalized {p : Proposal} (hfin : Carried L s T s (.finalize p)) :
    Carried L s T s (.notarize p) := by
  obtain ⟨j, i, g, hg, hv⟩ := one_good hF hT.2.2.1 p.epoch hfin hs
  obtain ⟨r, t', hv', -, hl, hrule, -⟩ := vote_rule hS hC hA hs (List.suffix_refl s) hv
  obtain ⟨l, hl', he⟩ := List.mem_map.1 hrule
  exact (he ▸ hl l hl').mono ((List.suffix_cons _ _).trans hv')

omit hS hC hs hF hT in
/-- One block for a digest, among hashed headers. -/
theorem eq_of_digest {x y : Header} (hx : Hashed L x) (hy : Hashed L y)
    (e : (digest (S G) x).1 = (digest (S G) y).1) : x = y :=
  Header.input_inj (congrArg Prod.snd (hA _ hx _ hy (Subtype.ext e)))

omit hS hC hA in
theorem conflict_free {sub sub' : Subject} (h : Carried L s T s sub) (h' : Carried L s T s sub') (e : U64) :
    ¬ Conflict e sub sub' :=
  no_conflict hF hT.2.2.1 hs (List.suffix_refl s) (List.suffix_refl s) h h'

/-- Safety in one epoch: the block of a finalized proposal lies under the block of each notarized proposal of a view
at least as high. -/
theorem epoch_safe (hL : 2 ≤ G.length) {o p x} (hfin : Carried L s T s (.finalize p)) (hp : Path G L s T o p x)
    {o' p' x'} (hp' : Path G L s T o' p' x') (he : p'.epoch = p.epoch) (hv : (p.view : ℕ) ≤ p'.view) :
    TExt G L T x x' := by
  have fx := hp.facts hL
  have hnp := notarized_of_finalized hS hC hA hs hF hT hfin
  -- the same view: one proposal, one block
  have same : ∀ {q : Proposal} {z : Header}, Carried L s T s (.notarize q) → q.epoch = p.epoch → q.view = p.view →
      q.payload = (digest (S G) z).1 → Hashed L z → TExt G L T x z := by
    intro q z hq hqe hqv hpay hz
    by_cases hpq : p = q
    · subst hpq
      rw [eq_of_digest hA fx.hx hz (fx.payload.symm.trans hpay)]
    · exact absurd ⟨rfl, hqe, hqv.symm, hpq⟩ (conflict_free hs hF hT hnp hq p.epoch)
  -- a view above p's that skips it would nullify it
  have skip : ∀ {q : Proposal}, Nulls L s T q → q.epoch = p.epoch → (q.parent : ℕ) < p.view → (p.view : ℕ) < q.view →
      False := by
    intro q hq hqe h1 h2
    have hn := hq p.view h1 h2
    rw [hqe] at hn
    exact conflict_free hs hF hT hn hfin p.epoch ⟨rfl, rfl, rfl⟩
  induction hp' with
  | @first0 q z hq h0 hv0 hn hop hot hch hpay hep hho hhz =>
    rcases Nat.lt_or_ge (p.view : ℕ) q.view with h | h
    · exact (skip hn he (by have := fx.view; omega) h).elim
    · exact same hq he (Fin.ext (by omega)) hpay hhz
  | @first q r z y hq h0 hqv hn hre hrv hpr hch hpay hep hhz ih =>
    rcases Nat.lt_or_ge (p.view : ℕ) q.view with h | h
    · rcases Nat.lt_or_ge (q.parent : ℕ) p.view with h' | h'
      · exact (skip hn he h' h).elim
      · have fy := hpr.facts hL
        have hy : y = T.turn ∨ ¬ y.IsTurn := by
          right; intro ht
          have h1 := epoch_succ hL (fy.turn ht)
          have h2 : (z.height : ℕ) = y.height + 1 := hch.1.1
          rw [← h2, hep, fy.epoch, hre] at h1; omega
        exact (ih (hre.trans he) (by rw [hrv]; exact h')).tail ⟨hch, hy, fy.hx, hhz⟩
    · exact same hq he (Fin.ext (by omega)) hpay hhz
  | @again q r z hq h0 hqv hn hre hrv hpr hlast hpay hep ih =>
    rcases Nat.lt_or_ge (p.view : ℕ) q.view with h | h
    · rcases Nat.lt_or_ge (q.parent : ℕ) p.view with h' | h'
      · exact (skip hn he h' h).elim
      · exact ih (hre.trans he) (by rw [hrv]; exact h')
    · exact same hq he (Fin.ext (by omega)) hpay (hpr.facts hL).hx

end safe
end Consensus
