import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKeyStep
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Frame
open Refine.MoulinMajorityFull.Words _root_.Rust Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

section
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}
  {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
  {h : Party G} {q : SignerQ B W} {p : Proc G}

theorem tied_keyStill (ht : Tied k N fin out last X pq n hist w t) (hh : ∀ z ∈ hist, z ∈ hist')
    (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (box : Box)
    (hbox : box.disk = w.disk h) :
    (w.take h .approveKey (.ok (.word false, wordIn q box))).1 = .word false ∧
    Tied k N fin out last X pq (n + 1) hist' (w.take h .approveKey (.ok (.word false, wordIn q box))).2
      ((t.st.put h { p with calls := p.calls + 1 }, t.held, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, -, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hf : (wordIn q box).party.host.files = w.disk h := hbox
  refine ⟨take_keep_fst _ _ _ _ _ hf (ht.fit h), ?_⟩
  refine tied_word ht hh hq hp hf rfl (ht.ready h q p hq hp)
    (by refine ((ht.approvals h q p hq hp).congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_succ _)).mono hh ?_ <;> rfl)
    (fun _ _ _ _ _ _ hA => hA.mono hh rfl) rfl
    ⟨by show q.keyGens ≤ n + 1; omega, by show q.party.keyGens ≤ n + 1; omega⟩
    { hpt with
      mem := hpt.mem.moved _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hf.trans hfiles.symm) hpt.mem.keygens ⟨rfl, rfl, rfl⟩
      grants := by obtain ⟨m, hm, hg⟩ := hpt.grants; exact ⟨m, hm.trans (Nat.le_succ _), hg⟩
      qcalls := congrArg (· + 1) hpt.qcalls
      rounds := fun e he => Nat.le_succ_of_le (hpt.rounds e he) }
    (fun h' _ q₁ p₁ _ _ h1 => { h1 with
      mem := h1.mem.moved _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl h1.mem.keygens ⟨rfl, rfl, rfl⟩ })
    ⟨rfl, rfl, rfl, rfl⟩ ?_ hgood (by intro y v hv; cases hv) ht.titles (by intro rb hb; cases hb) (ht.hosted h p hp)
    (ht.takes h q hq)
  exact ledgerTied_approveKey k ht.ledger (by intro rb hb; cases hb) hf rfl ⟨rfl, rfl, rfl⟩ rfl rfl (ht.fit h)
    (hsp_put hp (fun _ u => u) (fun _ _ u => u) rfl) (grants_quiet k ht.ledger hq hf (ht.fit h))

abbrev keyGiven (q : SignerQ B W) : SignerQ B W :=
  { q with party := { q.party with keyGens := q.party.keyGens + 1 }, keyGens := q.keyGens + 1 }
abbrev keyGranted (d : Hosts G) (h : Party G) (y : Bytes) : Hosts G :=
  { d with
    grants := ⟨h, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: d.grants.filter fun g => ¬ (g.host = h ∧ g.r.name = [] ∧ g.new ≠ y) }

theorem keyed_keyGranted {X : Tables} {h : Party G} {ro : Bytes} {kg : ℕ} {d : Hosts G} (l : List Bytes)
    (hk : (d.grants.filter fun g => g.host = h ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ d.grants, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart) :
    ((keyGranted (d.saw l) h (hashOf X ro)).grants.filter fun g => g.host = h ∧ g.r.name = []).length = kg + 1 ∧
      ∀ g ∈ (keyGranted (d.saw l) h (hashOf X ro)).grants, g.host = h → g.r.name = [] →
        g.joins = true ∧ g.new = hashOf X ro ∧ g.apart := by
  obtain ⟨h1, h2⟩ := hk
  have hf : ((d.grants.filter fun g => ¬ (g.host = h ∧ g.r.name = [] ∧ g.new ≠ hashOf X ro)).filter
      fun g => g.host = h ∧ g.r.name = []) = d.grants.filter fun g => g.host = h ∧ g.r.name = [] := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro g hg
    by_cases hp : g.host = h ∧ g.r.name = []
    · have := (h2 g hg hp.1 hp.2).2.1
      simp [hp, this]
    · simp only [hp, decide_false, Bool.false_and]
  refine ⟨?_, ?_⟩
  · simp only [keyGranted, Hosts.saw]
    rw [List.filter_cons_of_pos (by simp), List.length_cons, hf, h1]
  · intro g hg hh hn
    simp only [keyGranted, Hosts.saw, List.mem_cons, List.mem_filter] at hg
    rcases hg with rfl | ⟨hg, _⟩
    · exact ⟨rfl, rfl, trivial⟩
    · exact h2 g hg hh hn
theorem keyed_keyGranted_other {X : Tables} {h h' : Party G} {ro y : Bytes} {kg : ℕ} {d : Hosts G} (l : List Bytes)
    (hne : h' ≠ h) (hk : (d.grants.filter fun g => g.host = h' ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ d.grants, g.host = h' → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart) :
    ((keyGranted (d.saw l) h y).grants.filter fun g => g.host = h' ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ (keyGranted (d.saw l) h y).grants, g.host = h' → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, ?_⟩
  · simp only [keyGranted, Hosts.saw]
    rw [List.filter_cons_of_neg (by simp [Ne.symm hne]), List.filter_filter, ← h1]
    congr 1
    apply List.filter_congr
    intro g hg
    by_cases hp : g.host = h'
    · simp [hp, hne]
    · simp [hp]
  · intro g hg hh hn
    simp only [keyGranted, Hosts.saw, List.mem_cons, List.mem_filter] at hg
    rcases hg with rfl | ⟨hg, _⟩
    · exact absurd hh (Ne.symm hne)
    · exact h2 g hg hh hn

theorem tied_keyGiven (ht : Tied k N fin out last X pq n hist w t) (hh : ∀ z ∈ hist, z ∈ hist')
    (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (box : Box)
    (hbox : box.disk = w.disk h) (l : List Bytes) :
    (w.take h .approveKey (.ok (.word true, keyGiven (wordIn q box)))).1 = .word true ∧
    Tied k N fin out last X pq (n + 1) hist' (w.take h .approveKey (.ok (.word true, keyGiven (wordIn q box)))).2
      ((t.st.put h { p with calls := p.calls + 1, keygens := p.keygens + 1 },
        keyGranted (t.held.saw l) h (hashOf X p.committee), t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, -, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hf : (keyGiven (wordIn q box)).party.host.files = w.disk h := hbox
  have hold : ∀ g ∈ (keyGranted (t.held.saw l) h (hashOf X p.committee)).grants, g.r.name ≠ [] → g ∈ t.held.grants := by
    intro g hg hn
    rcases List.mem_cons.1 hg with rfl | hg
    · exact absurd rfl hn
    · exact (List.mem_filter.1 hg).1
  refine ⟨take_keep_fst _ _ _ _ _ hf (ht.fit h), ?_⟩
  refine tied_word ht hh hq hp hf rfl (readyTied_traces (ht.ready h q p hq hp) rfl)
    (by refine ((ht.approvals h q p hq hp).congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_succ _)).mono hh ?_ <;> rfl)
    (fun _ _ _ _ _ _ hA => hA.mono hh rfl) rfl
    ⟨by show q.keyGens + 1 ≤ n + 1; omega, by show q.party.keyGens + 1 ≤ n + 1; omega⟩
    { hpt with
      mem := hpt.mem.moved _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hf.trans hfiles.symm)
        (congrArg (· + 1) hpt.mem.keygens) ⟨rfl, rfl, rfl⟩
      grants := by obtain ⟨m, hm, hg⟩ := hpt.grants; exact ⟨m, hm.trans (Nat.le_succ _), grants_key _ hg⟩
      qcalls := congrArg (· + 1) hpt.qcalls
      rounds := fun e he => Nat.le_succ_of_le (hpt.rounds e he)
      keyed := keyed_strong (keyed_keyGranted l (keyed_weak hpt.keyed))
        (fun g hg hh hn => by
          rcases List.mem_cons.1 hg with rfl | hg
          · rfl
          · exact (hpt.keyed.2 g (List.mem_filter.1 hg).1 hh hn).2.2.2)
      joinRep := fun nm y e hl he g hg hh hj hn hnw => by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hl (by rw [← hn]; simp)
        · exact hpt.joinRep nm y e hl he g (List.mem_filter.1 hg).1 hh hj hn hnw
    }
    (fun h' hne q₁ p₁ _ _ h1 => { h1 with
      mem := h1.mem.moved _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl h1.mem.keygens ⟨rfl, rfl, rfl⟩
      grants := by obtain ⟨m, hm, hg⟩ := h1.grants; exact ⟨m, hm, grants_key _ hg⟩
      keyed := keyed_strong (keyed_keyGranted_other l hne (keyed_weak h1.keyed))
        (fun g hg hh hn => by
          rcases List.mem_cons.1 hg with rfl | hg
          · exact absurd hh.symm hne
          · exact (h1.keyed.2 g (List.mem_filter.1 hg).1 hh hn).2.2.2)
      joinRep := fun nm y e hl he g hg hh hj hn hnw => by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hh.symm hne
        · exact h1.joinRep nm y e hl he g (List.mem_filter.1 hg).1 hh hj hn hnw
      })
    ⟨rfl, rfl, rfl, rfl⟩ ?_ hgood (by intro y v hv; cases hv) (fun g hg hn => ht.titles g (hold g hg hn) hn)
    (by intro rb hb; cases hb) (ht.hosted h p hp) (ht.takes h q hq) (ht.grantFacts.mono hold)
    fun g hg hn => Or.inl (hold g hg hn)
  refine ledgerTied_approveKey k ht.ledger (by intro rb hb; cases hb) hf rfl ⟨rfl, rfl, rfl⟩ rfl rfl (ht.fit h)
    (hsp_put hp (fun _ u => u) (fun _ _ u => u) rfl) ?_
  have hgt := grants_true k ht.ledger hq hf (ht.fit h)
  rw [ht.started h q hq, hpt.mem.committee] at hgt
  exact hgt
end

variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem keeps_approveKey (hR : Reach k M) (d : Drawn) (h : Party G) (f : Fault) (c : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h .approveKey f c) := by
  refine keeps_word_frame k N fin out last pq r M d h .approveKey trivial f c ?_
  intro n w t hist u q p ht hn hq hp hpass z s' d' b' asked hst _ hact
  have hM : sent M < 2 ^ 64 := hR.2.2.2
  have hkeep : ∀ z ∈ hist, z ∈ hist ++ asked := fun z hz => List.mem_append_left _ hz
  have hgood : ∀ z ∈ hist ++ asked, ¬ Bad (Tables.of k r d) z := good_keep ht.good _ _ _ hst
  obtain ⟨hpt, -, hkg1, hkg2, -⟩ := (ht.procs h).2 q p hq hp
  have hPost := (relay_approveKey (k := k) (N := N) (X := Tables.of k r d) t.st t.held h p hp f c _ _ hact).2 hpass
  have hroster : q.party.committee = p.committee := hpt.mem.committee
  generalize hy : List.ofFn ((Tables.of k r d).call (.hash (encode (label "cohort" :: [p.committee])))) = y at hPost
  have hy' : hashOf (Tables.of k r d) p.committee = y := hy
  have hdisk := has_iff_disk k (ht.disks h) y (by rw [← hy]; simp)
  have hread := read_iff_has k (ht.disks h) y
  have hheld : (∃ e ∈ (t.st.put h { p with calls := p.calls + 1 }).committees,
      e.2.1 = ({ p with calls := p.calls + 1 } : Proc G).committee ∧ (t.st.put h { p with calls := p.calls + 1 }).Has h e.2.2) ↔
      t.st.Has h y := by
    constructor
    · rintro ⟨e, he, e1, e2⟩
      rw [ht.committees.hashes e he, e1] at e2; rw [← hy]; exact e2
    · intro hh
      obtain ⟨ρ, hρ⟩ := hpt.mem.home
      simp only [St.committeeBy, Option.map_eq_some_iff] at hρ
      obtain ⟨x, hx, ex⟩ := hρ
      have hk := List.find?_some hx
      simp only [decide_eq_true_eq] at hk
      refine ⟨x, List.mem_of_find?_eq_some hx, ?_, ?_⟩
      · have := (Prod.mk.inj ex).2; rw [this, hroster]
      · show t.st.Has h x.2.2; rw [hk, hroster]; rw [← hy] at hh; exact hh
  have hl : (wordIn q ⟨u, f, w.disk h, c⟩).party.host.lacks
      (fix 64 (committeeHash (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c⟩).party.committee)) =
      ((w.disk h (fix 64 y)).isNone && !f.taken) := by
    show (q.party.host.enter ⟨u, f, w.disk h, c⟩).lacks (fix 64 (committeeHash (Tables.of k r d) q.party.committee)) = _
    rw [lacks_enter, ← hy]; simp only [hroster]; rfl
  have htop : (wordIn q ⟨u, f, w.disk h, c⟩).party.keyGens < Words.top ∧ (wordIn q ⟨u, f, w.disk h, c⟩).keyGens < Words.top := by
    show q.party.keyGens < Words.top ∧ q.keyGens < Words.top
    unfold sent at hM; unfold Words.top; constructor <;> omega
  have still := tied_keyStill ht hkeep hgood hq hp ⟨u, f, w.disk h, c⟩ rfl
  show (w.take h .approveKey (Words.approveKey (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c⟩))).1 = z ∧
    Tied k N fin out last (Tables.of k r d) pq (n + 1) (hist ++ asked)
      (w.take h .approveKey (Words.approveKey (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c⟩))).2
      ((s', d', t.2.2) : Beside k N fin out last)
  unfold Words.approveKey
  rw [hl]
  by_cases hh : t.st.Has h y
  · obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.1 (hdisk.1 hh)
    obtain ⟨e1, e2⟩ := hPost.1 (hheld.2 hh)
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    rw [if_neg (by rw [hb0]; simp), e3, e4, e2]
    exact still
  · have hnh := mt hheld.1 hh
    cases htk : f.taken
    · have hnone : (w.disk h (fix 64 y)).isNone = true := by
        have := mt hdisk.2 hh; simpa [Option.not_isSome] using this
      have hrn : Hosts.read k (t.held.saw [encode (label "cohort" :: [p.committee])]) h y = none := by
        by_contra hne; exact hh (hread.1 hne)
      obtain ⟨e1, e2⟩ := (hPost.2.2 hnh htk).1 hrn
      obtain ⟨e3, e4⟩ := Prod.mk.inj e1
      rw [if_pos (by rw [hnone]; rfl), if_pos htop, e3, e4, e2, put_put, ← hy']
      exact tied_keyGiven ht hkeep hgood hq hp ⟨u, f, w.disk h, c⟩ rfl _
    · obtain ⟨e1, e2⟩ := hPost.2.1 hnh htk
      obtain ⟨e3, e4⟩ := Prod.mk.inj e1
      rw [if_neg (by simp), e3, e4, e2, put_put]
      exact still
end Refine.MoulinMajorityFull
