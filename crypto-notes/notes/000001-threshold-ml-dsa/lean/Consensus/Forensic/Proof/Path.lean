import Consensus.Proof.Core
import Consensus.Forensic.Statement
/-! Paths of notarized blocks on checked lists, in a term that stands and shows no two lists on conflicting votes. The
steps are those of `Consensus.Proof.Path`, where each quorum holds one honest voter and no more is known. -/
namespace Consensus.Forensic
open Common Finset Classical

variable (G : Setting) (L : Log) (T : Term)

/-- A list on the subject was checked, and its honest signers had voted by the time t. -/
def Shown (t : Log) (sub : Subject) : Prop := Carried L L T t sub ∧ ∃ c, Checked G L T sub c
/-- The term stands, and no two checked lists are on conflicting votes. -/
structure Calm : Prop where
  standing : Standing L T
  full : Full L T
  apart : ∀ e s c s' c', Checked G L T s c → Checked G L T s' c' → ¬ Conflict e s s'
def Nulls (p : Proposal) : Prop := ∀ w : U64, p.parent < w → w < p.view → Shown G L T L (.nullify p.epoch w)

inductive Path : Header → Proposal → Header → Prop
  | first0 {o p x} : Shown G L T L (.notarize p) → (p.parent : ℕ) = 0 → 0 < (p.view : ℕ) → Nulls G L T p →
      Opens G o p.epoch → (o = T.turn ∨ ¬ o.IsTurn) → Link G o x → p.payload = (digest (S G) x).1 →
      epochOf G.length x.height = p.epoch → Hashed L o → Hashed L x → Path o p x
  | first {o p r x y} : Shown G L T L (.notarize p) → 0 < (p.parent : ℕ) → (p.parent : ℕ) < p.view → Nulls G L T p →
      r.epoch = p.epoch → r.view = p.parent → Path o r y → Link G y x → p.payload = (digest (S G) x).1 →
      epochOf G.length x.height = p.epoch → Hashed L x → Path o p x
  | again {o p r x} : Shown G L T L (.notarize p) → 0 < (p.parent : ℕ) → (p.parent : ℕ) < p.view → Nulls G L T p →
      r.epoch = p.epoch → r.view = p.parent → Path o r x → IsLast G.length x.height → p.payload = (digest (S G) x).1 →
      epochOf G.length x.height = p.epoch → Path o p x

variable {G L T}

theorem Shown.mono {t t' : Log} (h : t <:+ t') {sub : Subject} (hc : Shown G L T t sub) : Shown G L T t' sub :=
  ⟨hc.1.mono h, hc.2⟩

/-- A quorum of a term that stands holds a member whose key is honest and has not leaked. -/
theorem exists_honest (hs : Standing L T) (A : Finset ℕ) (hA : ∀ j ∈ A, j < T.size) (hc : quorum T.size ≤ A.card) :
    ∃ j ∈ A, ∃ i, Holds L T j i ∧ ¬ Did L (.corrupt i) := by
  by_contra hn
  have hsub : A ⊆ {j ∈ range T.size | ¬ ∃ i, Holds L T j i ∧ ¬ Did L (.corrupt i)} := fun j hj =>
    mem_filter.2 ⟨mem_range.2 (hA j hj), fun h => hn ⟨j, hj, h⟩⟩
  have := card_le_card hsub
  unfold Standing at hs
  omega

theorem one_honest (hF : Calm G L T) {t : Log} {sub : Subject} (hc : Shown G L T t sub) :
    ∃ j i g, Did t (.vote i T j sub g) ∧ ¬ Did L (.corrupt i) := by
  obtain ⟨⟨A, hq, hA, hv⟩, -⟩ := hc
  obtain ⟨j, hj, i, h1, h2⟩ := exists_honest hF.standing A hA hq
  obtain ⟨g, hd⟩ := hv j hj i h1 h2
  exact ⟨j, i, g, hd, h2⟩

theorem conflict_free (hF : Calm G L T) {t t' : Log} {sub sub' : Subject} (h : Shown G L T t sub)
    (h' : Shown G L T t' sub') (e : U64) : ¬ Conflict e sub sub' :=
  let ⟨c, hc⟩ := h.2; let ⟨c', hc'⟩ := h'.2; hF.apart e _ c _ c' hc hc'

/-- What a vote that was cast shows: it passed its rule at its time, on lists that were checked then. -/
theorem vote_shows (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) {t : Log} (ht : t <:+ L)
    {i j : ℕ} {sub : Subject} {g : Grounds} (hv0 : Did t (.vote i T j sub g)) (hi : ¬ Did L (.corrupt i)) :
    ∃ t', t' <:+ t ∧ (∀ s ∈ g.lists.map (·.1), Shown G L T t' s) ∧ Rule G t' T g sub ∧ Hashed L g.block ∧
      Hashed L g.parent := by
  obtain ⟨r, t', hv, -, hl, hrule, hb, hp, -⟩ := vote_rule hS hC hA List.suffix_rfl ht hv0
  refine ⟨t', suffix_of_cons hv, fun s hs => ?_, hrule, hb, hp⟩
  obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hs
  have := (hS _ _ _ (hv.trans ht)).2.2.2.1 l hl'
  exact ⟨hl l hl', l.2, this.1, this.2, .inl ⟨i, j, sub, g, hv0.mono ht, hi, hl'⟩⟩

structure PathFacts (G : Setting) (L : Log) (T : Term) (o : Header) (p : Proposal) (x : Header) : Prop where
  ext : TExt G L T o x
  lt : (o.height : ℕ) < x.height
  epoch : epochOf G.length x.height = p.epoch
  opens : Opens G o p.epoch
  payload : p.payload = (digest (S G) x).1
  hx : Hashed L x
  shown : Shown G L T L (.notarize p)
  view : (p.parent : ℕ) < p.view
  turn : x.IsTurn → IsLast G.length x.height

/-- A block under another block of its epoch is no turn. -/
theorem PathFacts.inner (hL : 2 ≤ G.length) {o r y x} (f : PathFacts G L T o r y) (l : Link G y x)
    (e : epochOf G.length x.height = r.epoch) : y = T.turn ∨ ¬ y.IsTurn := by
  right; intro ht
  have h1 := epoch_succ hL (f.turn ht)
  have h2 : x.height.val = y.height + 1 := l.1.1
  have := f.epoch
  rw [← h2] at h1; omega

theorem Path.facts (hL : 2 ≤ G.length) {o p x} (hp : Path G L T o p x) : PathFacts G L T o p x := by
  induction hp with
  | first0 hc h0 hv hn hop hot hch hpay hep hho hhx =>
    exact ⟨.single ⟨hch, hot, hho, hhx⟩, by have := hch.1.1; omega, hep, hop, hpay, hhx, hc, by omega, hch.1.2.2⟩
  | @first p r x y hc h0 hv hn hre hrv hpr hch hpay hep hhx ih =>
    exact ⟨ih.ext.tail ⟨hch, ih.inner hL hch (hre ▸ hep), ih.hx, hhx⟩, by have := hch.1.1; have := ih.lt; omega, hep,
      hre ▸ ih.opens, hpay, hhx, hc, hv, hch.1.2.2⟩
  | again hc h0 hv hn hre hrv hpr hlast hpay hep ih =>
    exact ⟨ih.ext, ih.lt, hep, hre ▸ ih.opens, hpay, ih.hx, hc, hv, fun _ => hlast⟩

/-- The block of a finalized proposal lies under the block of each notarized proposal of a view at least as high. -/
theorem epoch_safe (hA : Apart G L) (hF : Calm G L T) (hL : 2 ≤ G.length) {o p x}
    (hfin : Shown G L T L (.finalize p)) (hp : Path G L T o p x) {o' p' x'} (hp' : Path G L T o' p' x')
    (he : p'.epoch = p.epoch) (hv : (p.view : ℕ) ≤ p'.view) : TExt G L T x x' := by
  have fx := hp.facts hL
  have same : ∀ {q : Proposal} {z : Header}, Shown G L T L (.notarize q) → q.epoch = p.epoch → q.view = p.view →
      q.payload = (digest (S G) z).1 → Hashed L z → TExt G L T x z := by
    intro q z hq hqe hqv hpay hz
    by_cases hpq : p = q
    · subst hpq
      rw [eq_of_digest hA fx.hx hz (fx.payload.symm.trans hpay)]
    · exact absurd ⟨rfl, hqe, hqv.symm, hpq⟩ (conflict_free hF fx.shown hq p.epoch)
  have skip : ∀ {q : Proposal}, Nulls G L T q → q.epoch = p.epoch → (q.parent : ℕ) < p.view → (p.view : ℕ) < q.view →
      False := by
    intro q hq hqe h1 h2
    have hn := hq p.view h1 h2
    rw [hqe] at hn
    exact conflict_free hF hn hfin p.epoch ⟨rfl, rfl, rfl⟩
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
        exact (ih (hre.trans he) (by rw [hrv]; exact h')).tail ⟨hch, fy.inner hL hch (hre ▸ hep), fy.hx, hhz⟩
    · exact same hq he (Fin.ext (by omega)) hpay hhz
  | @again q r z hq h0 hqv hn hre hrv hpr hlast hpay hep ih =>
    rcases Nat.lt_or_ge (p.view : ℕ) q.view with h | h
    · rcases Nat.lt_or_ge (q.parent : ℕ) p.view with h' | h'
      · exact (skip hn he h' h).elim
      · exact ih (hre.trans he) (by rw [hrv]; exact h')
    · exact same hq he (Fin.ext (by omega)) hpay (hpr.facts hL).hx

end Consensus.Forensic
