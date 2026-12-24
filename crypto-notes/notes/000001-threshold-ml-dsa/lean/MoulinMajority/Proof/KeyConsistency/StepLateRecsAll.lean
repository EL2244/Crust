import MoulinMajority.Proof.KeyConsistency.AboveInvLast
import MoulinMajority.Proof.KeyConsistency.StepLateRecsBase
noncomputable section
namespace MoulinMajority.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}
theorem make_rec (passed : AllCommitted) (planned : Planned) (enters : Enters) {z : Upst G} (ok : G.Ok) (h : z.Clauses g) {ds : List (Due G)}
    (hw : Well z.1 g z.2.1 ds) {x : Party G × KeyInfo × Vals} {no : ℕ} {C : Crowd G} (hC : (z.1.crowds ds)[no]? = some C)
    {d : Transcript G} {share : OutputShares → Vals} (hR : z.2.1.Reached C x.1 d) (hst : .store x.2.1 share ∈ (C.flow g x.1 d).asks g)
    (hsh : x.2.2 = share (C.E x.1)) {ρ : ℕ} (ht : C.t = .keygen ρ)
    (hp : ∃ b ∈ z.1.runs, b.transcript.sid = C.base.sid ∧ b.result.isSome) : z.MakeRec g x.1 x.2.1 x.2.2 := by
  obtain ⟨hn, ⟨hb0, hb1, htz⟩, hB, hk, hsr⟩ := make_store ht hst
  obtain ⟨hno, hof, hbl, I, v, hpI, hbI⟩ := crowd_at hw hC
  replace hbI := hbI (.inl ⟨ρ, ht⟩)
  have hCm : C ∈ z.1.crowds ds := List.mem_of_getElem? hC
  have hft := first_tag_eq enters ok h hw hCm ht hR (by omega) hbI
  have hlen : C.len + 1 ≤ d.past.length := by simp only [Crowd.at] at hn; omega
  have hd' : (d.upto (C.len + 1)).sid = C.base.sid := by
    rw [rid_upto' (by omega) hlen, ← hR.under.2, rid_upto' (by simp only [Crowd.len]; omega) (by simp only [Crowd.len] at hlen ⊢; omega)]
  have htot := tots_eq passed planned ok hw hC ht hd' hp
  have hseat := hR.seat
  rw [ht] at hseat
  have hx1 : x.1 ∈ C.t.parties \ G.corrupt := by rw [ht]; simpa [Task.parties, Task.receivers] using hseat
  have hkeep := keepAt_eq passed planned ok hw hC ht hd' hp x.1 hx1
  have hrep : ((d.upto (C.len + 1)).past.headD {}).sum = (C.rep d 1).sum := by
    rw [headD_upto (by omega) hlen]; rfl
  have hI1 : I.1 = C.t := rid_fst hbI
  have hI2 : I.2.2 = C.rid := rid_snd hbI
  have hom : (fun c : Fin 12 => (z.1.tots (d.upto (C.len + 1)) .seedCoin c).1) = C.ω := by
    funext c; rw [htot .seedCoin (by simp)]; rfl
  have hkey : z.1.tots (d.upto (C.len + 1)) .key = C.tot .key := htot .key (by simp)
  have hmb : z.1.tots (d.upto (C.len + 1)) .tieMask = C.tot .tieMask := htot .tieMask (by simp)
  have hbits : z.1.tots (d.upto (C.len + 1)) .testBits = C.tot .testBits := htot .testBits (by simp)
  have hqm : z.1.tots (d.upto (C.len + 1)) .quotient = C.tot .quotient := htot .quotient (by simp)
  have htz' : publicVectorShares (g (.a (rhoOf C.ω))) (z.1.tots (d.upto (C.len + 1))) = publicVectorShares (C.A g) C.tot :=
    tzPoints_congr _ hkey hqm
  have p1 : x.2.1.rho = rhoOf C.ω := by rw [hk]
  have p2 : (C.tot .testBits 0).1 = 1 := by rw [← keyMore_bits (C.W g) _ 0 (by omega)]; exact hb0
  have p3 : (C.tot .testBits 1).1 = 1 := by rw [← keyMore_bits (C.W g) _ 1 (by omega)]; exact hb1
  have p4 : ∀ c < 1536, ((publicVectorShares (C.A g) C.tot c).1).val < 2 ^ 20 * q := fun c hc => by
    have := htz c hc; simpa [Crowd.Tz, cut, hc] using this
  have p5 : x.2.1.t = reduced fun c => (publicVectorShares (C.A g) C.tot c).1 := by
    rw [hk]; funext c; simp [Crowd.Tz, cut]
  have p6 : Test26 (C.W g) (C.rep d 1).sum (movedOf (fun k => (C.tot .key k).1.valMinAbs) (fun l => (C.tot .tieMask l).1)
      (fun k => (C.tot .tieMask k).2) fun l => (C.tot .tieMask (1280 + l)).2) := fun l => by
    have := hB l
    rw [keyMore_rows, keyMore_q, rows_moved] at this
    exact this
  have p7 : x.2.2 = keyShare (z.1.keepAt (d.upto (C.len + 1)) x.1) (C.rep d 1).sum := by
    rw [hsh, hsr]
    simp only [keyStored, keyShare, hkeep .key (by simp), hkeep .tieMask (by simp)]
  refine ⟨no, I, v, d.upto (C.len + 1), hpI, by rw [hI1, ht, hk, ht]; rfl, by rw [hk]; exact hno, by rw [hk, hof]; rfl, hft,
    hd'.trans hbI, ?_⟩
  simp only []
  rw [hom, htz', hbits, hkey, hmb, hrep, hI2]
  exact ⟨p1, p2, p3, p4, p5, p6, p7⟩

theorem well_reports {z : Upst G} {ds : List (Due G)} (_ok : G.Ok) (hw : Well z.1 g z.2.1 ds) :
    ∀ x ∈ z.2.1.reports, x.1 ∈ G.members x.2.committee \ G.corrupt ∧ ∀ j ∈ G.members x.2.committee \ G.corrupt, ∃ y, (j, x.2, y) ∈ z.2.1.stored := by
  intro x hx
  obtain ⟨C, hC, d, hR, hrep⟩ := hw.tidy.reports x hx
  have under (n : ℕ) (hn : C.len + n ≤ d.past.length) : C.Under (d.upto (C.len + n)) ∧ C.at (d.upto (C.len + n)) = n := by
    have e := hR.under
    refine ⟨⟨by rw [Transcript.upto_size]; omega, ?_⟩, ?_⟩
    · rw [Transcript.upto_upto _ (by omega)]; exact e.2
    · simp only [Crowd.at, Transcript.upto_size]; omega
  have stored (n : ℕ) (hn : n < C.at d) (j : Party G) (hj : j ∈ C.echo n \ G.corrupt) (key : KeyInfo) (share : OutputShares → Vals)
      (hs : ∀ f k, (C.flow g j (d.upto (C.len + n))).head g = .send f k →
        .store key share ∈ (C.flow g j (d.upto (C.len + n))).asks g) : ∃ y, (j, key, y) ∈ z.2.1.stored := by
    obtain ⟨τ, hτ, h1, h2⟩ := hR.vouched n hn j hj
    obtain ⟨a, -, C', hC', -, -, hR', ⟨f, k, hhead, -, -⟩, hst⟩ := hw.tidy.tags τ hτ
    have hu := under n (by simp only [Crowd.at] at hn; omega)
    have e : C' = C := crowd_unique hw (List.mem_of_getElem? hC') hC hR'.under (h2 ▸ hu.1)
    subst e
    rw [h1, h2] at hhead hst
    exact ⟨_, hst key share (hs f k hhead)⟩
  rcases ht : C.t with ρ | ⟨S, k0, K⟩ | ⟨S, k0, ρ⟩
  · obtain ⟨hn, hk⟩ := make_report ht hrep
    have hseat := hR.seat
    rw [ht] at hseat
    have ho : C.t.committee = ρ := by rw [ht]; rfl
    refine ⟨by rw [hk, ho]; simpa [Task.parties, Task.receivers] using hseat, fun j hj => ?_⟩
    rw [hk, ho] at hj ⊢
    refine stored 4 (by omega) j (by simpa [Crowd.echo, ht, Task.parties] using hj) _ (keyStored (C.rep (d.upto (C.len + 4)) 1).sum) fun f k hh => ?_
    have := make_head4 ht (under 4 (by simp only [Crowd.at] at hn; omega)).2 hh
    rwa [ho] at this
  · exact absurd hrep (batch_report ht)
  · obtain ⟨hn, hk⟩ := hand_report ht hrep
    obtain ⟨hnew, -⟩ := hR.rows S k0 ρ ht (by omega)
    have hseat := hR.seat
    rw [ht] at hnew hseat
    refine ⟨by rw [hk]; simpa [Task.receivers] using And.intro hnew (Finset.mem_sdiff.1 hseat).2, fun j hj => ?_⟩
    rw [hk] at hj ⊢
    exact stored 3 (by omega) j (by simpa [Crowd.echo, ht, Task.receivers] using hj) _ (handShare (C.rep (d.upto (C.len + 3)) 1).sum) fun _ _ _ =>
      hand_head3 ht (under 3 (by simp only [Crowd.at] at hn; omega)).2
theorem well_recs (passed : AllCommitted) (planned : Planned) (enters : Enters) {z : Upst G} (ok : G.Ok) (h : z.Clauses g) :
    ∀ x ∈ z.2.1.stored, x.1 ∉ G.corrupt ∧ (z.MakeRec g x.1 x.2.1 x.2.2 ∨ z.HandRec g x.2.1) := by
  obtain ⟨ds, hw⟩ := h.well
  suffices H : ∀ n, ∀ x ∈ z.2.1.stored, x.2.1.runNo = n → x.1 ∉ G.corrupt ∧ (z.MakeRec g x.1 x.2.1 x.2.2 ∨ z.HandRec g x.2.1) from
    fun x hx => H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  obtain ⟨a, ha, C, hC, d, share, -, -, hR, hst, hsh⟩ := hw.tidy.recs x hx
  have hseat := hR.seat
  refine ⟨(Finset.mem_sdiff.1 hseat).2, ?_⟩
  obtain ⟨hno, -, hbl, I, v, hpI, hbI⟩ := crowd_at hw hC
  obtain ⟨-, htok, -, -, -⟩ := hw.tidy.crowds.2 _ C hC
  have hD : ∃ D, ds[a.own.1]? = some D ∧ C.base = D.base.afterCommit := by
    have := hC; simp only [World.crowds, List.getElem?_mapIdx] at this
    obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 this
    exact ⟨D, hD, rfl⟩
  obtain ⟨D, hDs, hCD⟩ := hD
  rcases ht : C.t with ρ | ⟨S, k0, K⟩ | ⟨S, k0, ρ⟩
  · left
    refine make_rec passed planned enters ok h hw hC hR hst hsh ht ?_
    obtain ⟨b, hb, hk⟩ := hw.entered a ha D hDs
    refine ⟨b, List.mem_of_find?_eq_some hb, ?_, hk⟩
    have := List.find?_some hb
    simp only [decide_eq_true_eq] at this
    rw [hCD, Transcript.after_of_make ((congrArg Transcript.task hCD).symm.trans ht)]; exact this.2.2
  · exact absurd hst (batch_store ht)
  · right
    obtain ⟨hn3, hk, -⟩ := hand_store ht hst
    have hI1 : I.1 = C.t := rid_fst (hbI (.inr (.inl ⟨S, k0, ρ, ht⟩)))
    refine ⟨⟨I, v, by rw [hk]; simpa [hno] using hpI, by rw [hI1, ht]⟩, ?_⟩
    obtain ⟨hkeys, hlt⟩ := hw.keys _ D hDs
    have htk : D.base.afterCommit.task = .reshare S k0 ρ := by rw [← hCD, ← ht]
    have hlt' : k0.runNo < n := by
      have h1 := hlt S k0 (.inr ⟨ρ, htk⟩)
      rw [← hno] at h1
      rw [← hn, hk]
      exact h1
    rw [htk] at hkeys
    obtain ⟨j0, hj0⟩ := honest_old_nonempty ok (t := .reshare S k0 ρ) (by rw [← ht]; exact htok)
    have hold := fun j (hj : j ∈ (Task.reshare S k0 ρ).parties \ G.corrupt) => held_of_share (Finset.mem_sdiff.1 hj).1 (hkeys j hj)
    obtain ⟨y0, hy0⟩ := hold j0 hj0
    have hcls : G.params ρ = G.params k0.committee := by
      have := htok; rw [ht] at this; exact this.2.2.2.2.1
    have hcount : G.f k0.committee + 1 ≤ #(z.2.1.holders k0) := by
      refine (honest_old ok (t := .reshare S k0 ρ) (by rw [← ht]; exact htok)).trans (Finset.card_le_card fun j hj => ?_)
      have hj' := hj
      simp only [Task.parties] at hj'
      obtain ⟨y, hy⟩ := hold j hj
      have hsub : S ⊆ G.members k0.committee := by have := htok; rw [ht] at this; exact this.1
      simp only [State.holders, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨⟨hsub (Finset.mem_sdiff.1 hj').1, (Finset.mem_sdiff.1 hj').2⟩, y, hy⟩
    rcases (ih k0.runNo hlt' (j0, k0, y0) hy0 rfl).2 with hm | ⟨-, j1, k1, y1, h1, hm1, hof, hrho, hT, hc, hf⟩
    · exact ⟨j0, k0, y0, hy0, hm, by rw [hk], by rw [hk], by rw [hk], by rw [hk]; exact hcls.symm, hcount⟩
    · exact ⟨j1, k1, y1, h1, hm1, by rw [hk, hof], by rw [hk, hrho], by rw [hk, hT], by rw [hk, hc]; exact hcls.symm, hf⟩
theorem wellRecs_of (passed : AllCommitted) (planned : Planned) (enters : Enters) : WellRecs := fun _ _ _ ok h =>
  ⟨well_recs passed planned enters ok h, let ⟨_, hw⟩ := h.well; well_reports ok hw⟩
end MoulinMajority.Key
