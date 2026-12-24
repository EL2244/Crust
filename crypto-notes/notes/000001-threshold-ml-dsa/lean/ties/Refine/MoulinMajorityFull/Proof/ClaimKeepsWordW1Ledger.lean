import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPoints
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem files_still (L : Ledger G) (e : Logged G) (hd : L.disks e.host = e.disk) : L.files e = L := by
  obtain ⟨ap, gr, ru, sp, op, wa, vo, di, wr⟩ := L
  simp only [Ledger.files] at hd ⊢
  simp only [Ledger.mk.injEq, true_and]
  refine ⟨by rw [← hd]; exact Function.update_eq_self _ _, ?_⟩
  funext h' a
  by_cases e1 : h' = e.host
  · rw [e1, Function.update_self, hd]; cases e.disk a <;> simp
  · simp only [Function.update_of_ne e1]

theorem ledgerTied_drop {k : Kit G} {X : Tables} {pq : QParts B W} {s : St G} {d d' : Hosts G} {st : State G}
    {w : World (partyQ (G := G) pq) X} {h : Party G} {q q' : SignerQ B W} {p p' : Proc G} {x : Public} {z : Shown}
    {marks : Bytes → Prop} (hL : LedgerTied k X s d st w) (hq : w.proc h = some q) (hp : s.procs h = some p)
    (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h))
    (hstep : ∀ (L : Ledger G) (e : Logged G), e.call = x → Ledger.step X L e = (L.files e).drop e.host e.proc marks)
    (hd : d' = { d with approved := d'.approved })
    (hap : ∀ y ∈ p'.approved, y ∈ p.approved ∧ ¬ marks y.2) (hrd : p'.ready = p.ready) (hnum : p'.number = p.number) :
    LedgerTied k X (s.put h p') d' st (w.take h x (.ok (z, q'))).2 := by
  rw [take_keep w h x z q' hf hfit]
  have hl := ledger_cons w { w with
    proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
    log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log } _ rfl
  rw [hstep _ _ rfl, files_still _ _ (congrFun hL.disks h)] at hl
  refine hL.congr rfl rfl (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)
    (by rw [hl]; rfl) (by rw [hl]; rfl) rfl (by rw [hd]) (by rw [hd]) (by rw [hd]) (by rw [hd]) (by rw [hd]) ?_ ?_ ?_
  · refine grants_congr hL (by rw [hl]; rfl) (by rw [hd]) rfl fun h' hh' => ?_
    by_cases e : h' = h
    · rw [e, hq]; exact Option.some_ne_none _
    · simpa [update_of_ne e] using hh'
  · intro h' p₁ hp₁ nm m hm
    rw [hl]
    simp only [Ledger.drop, List.mem_filter, decide_eq_true_eq]
    by_cases e : h' = h
    · subst e
      simp only [St.put, update_self, Option.some_inj] at hp₁; subst hp₁
      exact ⟨hL.approved h' p hp nm m (hap _ hm).1, fun u => (hap _ hm).2 u.2.2⟩
    · simp only [St.put, update_of_ne e] at hp₁
      exact ⟨hL.approved h' p₁ hp₁ nm m hm, fun u => e u.1⟩
  · intro h' p₁ hp₁ b rd hb
    rw [hl]
    by_cases e : h' = h
    · subst e
      simp only [St.put, update_self, Option.some_inj] at hp₁; subst hp₁
      rw [hnum]; rw [hrd] at hb; exact hL.readyRuns h' p hp b rd hb
    · simp only [St.put, update_of_ne e] at hp₁
      exact hL.readyRuns h' p₁ hp₁ b rd hb

section
variable {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}
theorem unvouch_reads (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (rb : Bytes)
    (c₀ : ℕ) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X (St.ask k N s h (.withdrawVouch rb) f c₀) z fun _ z' =>
      s.Passes k N h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64 →
        ∀ n ∈ ({ p with calls := p.calls + 1 } : Proc G).names, approvalPt n (X.holding rb) ∈ z'.2.2 := by
  by_cases hpass : s.Passes k N h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64
  · have h3 : St.Passes k N s h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdrawVouch rb ≠ .start d' ∧ Public.withdrawVouch rb ≠ .join d') :=
      ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
    simp only [St.ask, hp, if_pos h3]
    rw [if_neg (fun e => e), wpRun_map]
    simp only [Proc.word]
    rw [wpRun_bind]
    unfold hashing
    rw [wpRun_map, wpRun_real]
    rintro y ⟨d₀, b₀, l₀⟩ hg
    obtain ⟨d0, b0, l0⟩ := z
    obtain ⟨rfl, -, -, -⟩ := gateRun_hash hg
    rw [wpRun_bind]
    unfold Proc.withdrawReads; rw [wpRun_map]
    refine (wpRun_reads _ _ _).mono fun _ z₁ hz₁ => ?_
    obtain ⟨h1, -⟩ := hz₁
    refine (wpRun_grow _ z₁).mono fun _ z₂ ⟨q, e⟩ => fun _ n hn => ?_
    rw [e]; exact List.mem_append_left _ (h1 n hn)
  · have h3 : ¬ (St.Passes k N s h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdrawVouch rb ≠ .start d' ∧ Public.withdrawVouch rb ≠ .join d')) :=
      fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpRun_pure]
    exact fun u => absurd u hpass
end

theorem sep_of_step {X : Tables} {hist asked : List Point} {d : Hosts G} {h : Party G} {p : Proc G} {q : SignerQ B W}
    (hA : ApprovedTied X hist d h p q) (hc : ¬ Collides X hist asked) (hcalls : p.calls < 2 ^ 39) {m : Bytes}
    (hm : m.length < 2 ^ 100) (hread : ∀ n ∈ p.names, approvalPt n m ∈ asked) :
    ∀ x ∈ p.approved, ∀ nm ∈ p.approved.map Prod.fst,
      X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [nm, m] → x.2 = m := by
  refine sep_of_apart hc hA.seen (fun nm hnm => hread nm (names_all p ?_ nm hnm))
    (fun x hx => ⟨by rw [hA.names x hx]; norm_num, hA.lens x hx⟩) hm ?_
  · have h1 := (List.dedup_sublist (p.approved.map Prod.fst)).length_le
    have h2 := hA.size
    rw [List.length_map] at h1
    omega
  · have : (label "approval").length = 19 := by decide
    rw [this]; norm_num
end Refine.MoulinMajorityFull
