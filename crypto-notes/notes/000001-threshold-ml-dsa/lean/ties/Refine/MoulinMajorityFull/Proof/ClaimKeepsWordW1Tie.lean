import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Base
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Frame
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Ledger
import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem partyTie_word {X : Tables} {D B' : Type} {s : St G} {h h₂ : Party G} {p p₂ : Proc G} {q : PartyQ D B' ApprovalsQ}
    (hm : PartyTie X s h p q) (box : Box) (hbox : box.disk = q.host.files) (c' : ℕ) (ap) (rs) (ms)
    (wt : ℕ → Option (ℕ × ℕ × Chain D)) :
    PartyTie X (s.put h₂ p₂) h { p with calls := c', approved := ap, runs := rs }
      { q with host := q.host.enter box, messages := ms, waiting := wt } := by
  have hrec : ∀ y nm, PartyQ.keyShareOf X ({ q with host := q.host.enter box, messages := ms, waiting := wt } : PartyQ D B' ApprovalsQ) y nm =
      q.keyShareOf X y nm := fun y nm => by
    rw [keyShareOf_disk, keyShareOf_disk, ← hbox]; rfl
  exact { hm with
    keyShares := fun y nm l1 l2 => by rw [hrec]; exact hm.keyShares y nm l1 l2
    committees := fun y nm r b hl e => by rw [hrec] at e; exact hm.committees y nm r b hl e }
theorem partyTie_put {X : Tables} {D B' : Type} {s : St G} {h h₂ : Party G} {p p₂ : Proc G} {q : PartyQ D B' ApprovalsQ}
    (hm : PartyTie X s h p q) : PartyTie X (s.put h₂ p₂) h p q := { hm with committee := hm.committee }

variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem procTied_takeBack {pq : QParts B W} {K : Kem} {s : St G} {d : Hosts G} {os : OnState G} {h : Party G}
    {p p₂ : Proc G} {q : SignerQ B W} {hist : List Point} (hpt : ProcTied pq K X s d os h p q)
    (hA : ApprovedTied X hist d h p q) {A : Dig → Prop} {marks : Bytes → Prop} (hk : Keyed X p A marks)
    (box : Box) (hbox : box.disk = q.party.host.files) (m : Bytes) :
    ProcTied pq K X (s.put h p₂) (withdrawn d h m) os h (({ p with calls := p.calls + 1 } : Proc G).takeBack marks)
      (Words.takeBack (wordIn q box) A) :=
  { hpt with
    mem := partyTie_word hpt.mem box hbox _ _ _ _ _
    grants := by obtain ⟨n₀, h1, h2⟩ := hpt.grants; exact ⟨n₀, Nat.le_succ_of_le h1, h2⟩
    owners := fun e he => hpt.owners e (mem_takeBack_runs.1 he).1
    rounds := fun e he => Nat.le_succ_of_le (hpt.rounds e (mem_takeBack_runs.1 he).1)
    runs := fun c o f ch hc => runsTied_takeBack (p := p) (q := q) (A := A) (marks := marks) hpt.runs hA hk hA.runsOnline hpt.nodup c o f ch hc
    closed := fun e he hc => by
      have h0 := kept_unwaiting (q := q) (A := A) (marks := marks) hA hk hA.runsOnline hpt.nodup he hc
      obtain ⟨a, b, rd⟩ := hpt.closed e (mem_takeBack_runs.1 he).1 h0
      exact ⟨a, fun c o f ch hc' => b c o f ch (takeBack_waiting (q := q) (A := A) hc').1, by simpa [Words.takeBack, wordIn] using rd⟩
    cleared := fun hs => by
      obtain ⟨a, b⟩ := hpt.cleared hs
      refine ⟨fun c => ?_, b⟩
      cases hc : (Words.takeBack (wordIn q box) A).party.waiting c with
      | none => rfl
      | some y => have := (takeBack_waiting (q := q) (A := A) hc).1; rw [a c] at this; cases this
    nodup := hpt.nodup.sublist (List.Sublist.map _ List.filter_sublist)
    fresh := fun e he => hpt.fresh e (mem_takeBack_runs.1 he).1
    qcalls := congrArg (· + 1) hpt.qcalls
    traced := fun e he hs => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
      exact hpt.traced e (mem_takeBack_runs.1 he).1 (by rw [(takeBack_waiting (q := q) (A := A) hy).1]; rfl) }

theorem tied_takeBack {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} {x : Public} (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (box : Box) (hbox : box.disk = w.disk h) {A : Dig → Prop} {marks : Bytes → Prop} (hk : Keyed X p A marks) (m : Bytes)
    (hm : ∀ m', (m' = m ∨ m = [255] ∧ m'.take 1 = m) ↔ marks m')
    (hstep : ∀ (L : Ledger G) (e : Logged G), e.call = x → Ledger.step X L e = (L.files e).drop e.host e.proc marks)
    (hx : ∀ d, x ≠ .start d ∧ x ≠ .join d := by exact fun _ => ⟨nofun, nofun⟩) :
    (w.take h x (.ok (.word true, Words.takeBack (wordIn q box) A))).1 = .word true ∧
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (.word true, Words.takeBack (wordIn q box) A))).2
      ((t.st.put h (({ p with calls := p.calls + 1 } : Proc G).takeBack marks), withdrawn t.held h m, t.2.2) :
        Beside k N fin out last) := by
  obtain ⟨hpt, -, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hf : (Words.takeBack (wordIn q box) A).party.host.files = w.disk h := hbox
  have hA : ApprovedTied X hist t.held h { p with calls := p.calls + 1 } (wordIn q box) := by
    refine (ht.approvals h q p hq hp).congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_succ _) <;> rfl
  have happ := approvedTied_takeBack hA hh hk m hm
  refine ⟨by rw [take_keep w h x _ _ hf (ht.fit h)], ?_⟩
  refine tied_word ht hh hq hp hf rfl (ht.ready h q p hq hp) happ (fun h' e _ _ _ _ hA => approvedTied_other hA hh e m) rfl
    ⟨by show q.keyGens ≤ n + 1; omega, by show q.party.keyGens ≤ n + 1; omega⟩
    (procTied_takeBack hpt (ht.approvals h q p hq hp) hk box (hbox.trans hfiles.symm) m)
    (hbd := Or.inr (bounded_takeBack (wordIn q box) (ht.bounded h q hq) A))
    (hwait := fun c hc => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hc
      exact Option.isSome_iff_exists.2 ⟨y, (takeBack_waiting hy).1⟩)
    (fun h' _ q₁ p₁ _ _ h1 => { h1 with mem := partyTie_put h1.mem }) ⟨rfl, rfl, rfl, rfl⟩ ?_ hgood
    (by intro y v hv; cases hv) ht.titles (by intro rb hb; cases hb)
    ⟨fun e he => (ht.hosted h p hp).1 e (mem_takeBack_runs.1 he).1, (ht.hosted h p hp).2⟩ (ht.takes h q hq)
    (hlinks := ⟨fun e he => (mem_takeBack_runs.1 he).1, fun _ _ h => h⟩) (hcap := Or.inl hx)
  refine ledgerTied_drop ht.ledger hq hp hf (ht.fit h) hstep rfl (fun y hy => ?_) rfl rfl
  simpa only [Proc.takeBack, List.mem_filter, decide_eq_true_eq] using hy

theorem tied_still {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} {x : Public} (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (box : Box) (hbox : box.disk = w.disk h)
    (hstep : ∀ (L : Ledger G) (e : Logged G), e.call = x → Ledger.step X L e = L.files e)
    (hx : ∀ d, x ≠ .start d ∧ x ≠ .join d := by exact fun _ => ⟨nofun, nofun⟩) :
    (w.take h x (.ok (.word false, wordIn q box))).1 = .word false ∧
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (.word false, wordIn q box))).2
      ((t.st.put h { p with calls := p.calls + 1 }, t.held, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, -, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hf : (wordIn q box).party.host.files = w.disk h := hbox
  refine ⟨by rw [take_keep w h x _ _ hf (ht.fit h)], ?_⟩
  refine tied_word ht hh hq hp hf rfl (ht.ready h q p hq hp)
    (by refine ((ht.approvals h q p hq hp).congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_succ _)).mono hh ?_ <;> rfl)
    (fun _ _ _ _ _ _ hA => hA.mono hh rfl) rfl
    ⟨by show q.keyGens ≤ n + 1; omega, by show q.party.keyGens ≤ n + 1; omega⟩
    { hpt with
      mem := partyTie_word hpt.mem box (hbox.trans hfiles.symm) _ _ _ _ _
      grants := by obtain ⟨n₀, h1, h2⟩ := hpt.grants; exact ⟨n₀, Nat.le_succ_of_le h1, h2⟩
      qcalls := congrArg (· + 1) hpt.qcalls
      rounds := fun e he => Nat.le_succ_of_le (hpt.rounds e he) }
    (fun h' _ q₁ p₁ _ _ h1 => { h1 with mem := partyTie_put h1.mem }) ⟨rfl, rfl, rfl, rfl⟩ ?_ hgood
    (by intro y v hv; cases hv) ht.titles (by intro rb hb; cases hb) (ht.hosted h p hp) (ht.takes h q hq) (hcap := Or.inl hx)
  refine ledgerTied_drop (marks := fun _ => False) ht.ledger hq hp hf (ht.fit h) (fun L e he => ?_) rfl
    (fun y hy => ⟨hy, id⟩) rfl rfl
  rw [hstep L e he]; simp [Ledger.drop]
end Refine.MoulinMajorityFull
