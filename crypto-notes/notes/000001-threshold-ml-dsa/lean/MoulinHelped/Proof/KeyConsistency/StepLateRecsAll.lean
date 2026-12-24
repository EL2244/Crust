import MoulinHelped.Proof.KeyConsistency.AboveInvLast
import MoulinHelped.Proof.KeyConsistency.StepLateRecs
import MoulinHelped.Proof.KeyConsistency.StepLateRecsBase
open MoulinMajority MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.Fast.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem tag_crowd {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) {C : Crowd G} (hC : C ∈ z.1.crowds ds)
    {τ : Tag G} (hτ : τ ∈ z.2.1.tags) (hrid : τ.2.1.sid = C.base.sid) :
    ∃ b ∈ z.2.1.runs, (z.1.crowds ds)[b.own.1]? = some C ∧ b.party = τ.1 ∧ C.Had b τ.2.1 ∧ z.2.1.Reached C τ.1 τ.2.1 ∧
      (∃ f k, (C.flow g τ.1 τ.2.1).head g = .send f k) ∧
      ∀ key share, .store key share ∈ (C.flow g τ.1 τ.2.1).asks g → (τ.1, key, share (C.E τ.1)) ∈ z.2.1.stored := by
  obtain ⟨b, hb, C', hC', hs, hHad, hR, ⟨f, k, hf, -, -⟩, hst⟩ := hw.tidy.tags τ hτ
  obtain ⟨-, -, hbl, -⟩ := Key.crowd_at hw hC'
  have e : C' = C := Key.crowd_of_rid hw (List.mem_of_getElem? hC') hC (by rw [← Key.under_rid hbl hR.under, hrid])
  subst e
  exact ⟨b, hb, hC', hs, hHad, hR, ⟨f, k, hf⟩, hst⟩

theorem keyHeld_congr {o o' : OutputShares} (h : ∀ y : Output, y = .key ∨ y = .tieMask ∨ y = .macKeys → o y = o' y) : keyWithMasks o = keyWithMasks o' := by
  unfold keyWithMasks; rw [h .key (by simp), h .tieMask (by simp), h .macKeys (by simp)]

theorem keyHeld_run {s : State G} {C : Crowd G} {b : OnlineRun G} (hF : s.Fine g C b) : keyWithMasks b.own.2 = keyWithMasks (C.E b.party) := by
  obtain ⟨u, hu⟩ := hF.own
  refine keyHeld_congr fun y hy => ?_
  have hw : y ≠ .wideMask := by rcases hy with rfl | rfl | rfl <;> simp
  have hp : y ≠ .part := by rcases hy with rfl | rfl | rfl <;> simp
  rw [hu]; simp only [Pi.add_apply, Pi.single_apply, hw, if_false, add_zero, Crowd.owns]
  split_ifs <;> simp [hp]

theorem firstTag_rid {s : State G} {I : SessionId G} {d : Transcript G} (h : s.firstTag I = some d) : d.sid = some I := by
  simp only [State.firstTag, Option.map_eq_some_iff] at h
  obtain ⟨τ, hτ, rfl⟩ := h
  simpa using List.find?_some hτ

theorem make_stored {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} (hn : C.at d = 8)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (h : (C.flow g i d).head g = .send f k) :
    .store (C.made g) (keyTagged (C.rep d 1).sum) ∈ (C.flow g i d).asks g := by
  simp only [Crowd.flow, ht, hn] at h ⊢
  simp only [map_eq_bind, PartySteps.bind_eq, Crowd.testing, storing, ask, require] at h ⊢
  split_ifs at h ⊢ <;> first | (exfalso; omega) | (simp [PartySteps.bind, PartySteps.asks]; done) | simp [PartySteps.bind, PartySteps.head] at h

theorem hand_stored {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {ρ : ℕ} (ht : C.t = .reshare S k0 ρ) {i : Party G}
    {d : Transcript G} (hn : C.at d = 5) {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : (C.flow g i d).head g = .send f k) :
    .store (C.moved k0 ρ) (handShare (C.rep d 1).sum) ∈ (C.flow g i d).asks g := by
  simp only [Crowd.flow, ht, hn] at h ⊢
  simp only [map_eq_bind, PartySteps.bind_eq, Crowd.testing, storing, ask, require] at h ⊢
  split_ifs at h ⊢ <;> first | (exfalso; omega) | (simp [PartySteps.bind, PartySteps.asks]; done) | simp [PartySteps.bind, PartySteps.head] at h
end MoulinHelped.Fast.Key

namespace MoulinHelped.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}
theorem make_rec (passed : AllCommitted) (planned : Planned) (enters : Enters) {z : Upst G} (ok : G.Ok) (h : z.Clauses g) {ds : List (Due G)}
    (hw : Well z.1 g z.2.1 ds) {x : Party G × KeyInfo × Vals} {no : ℕ} {C : Crowd G} (hC : (z.1.crowds ds)[no]? = some C)
    {d : Transcript G} {share : OutputShares → Vals} (hR : z.2.1.Reached C x.1 d) (hst : .store x.2.1 share ∈ (C.flow g x.1 d).asks g)
    (hsh : x.2.2 = share (C.E x.1)) {ρ : ℕ} (ht : C.t = .keygen ρ)
    (hp : ∃ b ∈ z.1.runs, b.transcript.sid = C.base.sid ∧ b.result.isSome) : z.MakeRec g x.1 x.2.1 x.2.2 := by
  obtain ⟨hn, hk, hsr⟩ := make_store ht hst
  obtain ⟨hno, hof, hbl, I, v, hpI, hbI⟩ := crowd_at hw hC
  replace hbI := hbI (.inl ⟨ρ, ht⟩)
  have hCm : C ∈ z.1.crowds ds := List.mem_of_getElem? hC
  have hft := first_tag_eq enters ok h hw hCm ht hR (by omega) hbI
  have hlen : C.len + 4 ≤ d.past.length := by simp only [Crowd.at] at hn; omega
  have hrd : d.sid = C.base.sid := under_rid hbl hR.under
  have hd' : (d.upto (C.len + 1)).sid = C.base.sid := by rw [rid_upto' (by omega) (by omega), hrd]
  have hx4 : x.1 ∈ C.echo 4 \ G.corrupt := by
    have := hR.seat; rw [ht] at this; simpa [Crowd.echo, ht, Task.parties, Task.receivers] using this
  obtain ⟨τ4, hτ4, -, hτ4b⟩ := hR.vouched 4 (by omega) x.1 hx4
  have hd4 : τ4.2.1.sid = C.base.sid := by rw [hτ4b, rid_upto' (by omega) hlen, hrd]
  obtain ⟨-, -, -, -, -, -, ⟨f4, k4, hf4⟩, -⟩ := Key.tag_crowd hw hCm hτ4 hd4
  have hn4 : C.at τ4.2.1 = 4 := by rw [hτ4b]; simp only [Crowd.at, Transcript.upto_size]; omega
  have hr4 : C.rep τ4.2.1 1 = C.rep d 1 := by rw [hτ4b]; simp only [Crowd.rep]; exact Transcript.reply_upto d (by omega)
  obtain ⟨⟨hb0, hb1, htz⟩, hB⟩ := make_tested ht hn4 hf4
  rw [hr4] at hB
  have htot := tots_eq passed planned ok hw hC ht hd' hp
  have hx1 : x.1 ∈ C.t.parties \ G.corrupt := by
    have := hR.seat; rw [ht] at this ⊢; simpa [Task.parties, Task.receivers] using this
  have hkeep := keepAt_eq passed planned ok hw hC ht hd' hp x.1 hx1
  have hlen1 : C.len + 1 ≤ d.past.length := by omega
  have hrep : ((d.upto (C.len + 1)).past.headD {}).sum = (C.rep d 1).sum := by
    rw [headD_upto (by omega) hlen1]; rfl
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
  have p1 : x.2.1.rho = rhoOf C.ω := by rw [hk]; rfl
  have p2 : (C.tot .testBits 0).1 = 1 := by rw [← keyMore_bits (C.W g) _ 0 (by omega)]; exact hb0
  have p3 : (C.tot .testBits 1).1 = 1 := by rw [← keyMore_bits (C.W g) _ 1 (by omega)]; exact hb1
  have p4 : ∀ c < 1536, ((publicVectorShares (C.A g) C.tot c).1).val < 2 ^ 20 * q := fun c hc => by
    have := htz c hc; simpa [Crowd.Tz, cut, hc] using this
  have p5 : x.2.1.t = reduced fun c => (publicVectorShares (C.A g) C.tot c).1 := by
    rw [hk]; funext c; simp [Crowd.made, Crowd.Tz, cut]
  have p6 : Test26 (C.W g) (C.rep d 1).sum (movedOf (fun k => (C.tot .key k).1.valMinAbs) (fun l => (C.tot .tieMask l).1)
      (fun k => (C.tot .tieMask k).2) fun l => (C.tot .tieMask (1280 + l)).2) := fun l => by
    have := hB l
    rw [keyMore_rows, keyMore_q, rows_moved] at this
    exact this
  have hkh : keyWithMasks (C.E x.1) = keyWithMasks (z.1.keepAt (d.upto (C.len + 1)) x.1) :=
    Key.keyHeld_congr fun y hy => (hkeep y (by rcases hy with rfl | rfl | rfl <;> simp)).symm
  have p7 : x.2.2 = keyTagged (C.rep d 1).sum (z.1.keepAt (d.upto (C.len + 1)) x.1) := by
    rw [hsh, hsr]; unfold keyTagged; rw [hkh]
  refine ⟨no, I, v, d.upto (C.len + 1), hpI, by rw [hk, hI1]; show C.t = .keygen C.t.committee; rw [ht]; rfl, by rw [hk]; exact hno,
    by rw [hk]; show C.of = _; rw [hof]; rfl, hft, hd'.trans hbI, ?_⟩
  simp only []
  rw [hom, htz', hbits, hkey, hmb, hrep, hI2]
  exact ⟨p1, p2, p3, p4, p5, p6, p7⟩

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
    rcases (ih k0.runNo hlt' (j0, k0, y0) hy0 rfl).2 with hm | ⟨-, j1, k1, y1, h1, hm1, hof, hrho, hT, hc⟩
    · exact ⟨j0, k0, y0, hy0, hm, by rw [hk], by rw [hk], by rw [hk], by rw [hk]; exact hcls.symm⟩
    · exact ⟨j1, k1, y1, h1, hm1, by rw [hk, hof], by rw [hk, hrho], by rw [hk, hT], by rw [hk, hc]; exact hcls.symm⟩
theorem well_reports {z : Upst G} {ds : List (Due G)} (_ok : G.Ok) (hw : Well z.1 g z.2.1 ds) :
    ∀ x ∈ z.2.1.reports, x.1 ∈ G.members x.2.committee \ G.corrupt ∧ ∀ j ∈ G.members x.2.committee \ G.corrupt, ∃ y, (j, x.2, y) ∈ z.2.1.stored := by
  intro x hx
  obtain ⟨C, hCm, d, hR, hrep⟩ := hw.tidy.reports x hx
  obtain ⟨n0, hC⟩ := List.getElem?_of_mem hCm
  obtain ⟨-, -, hbl, -⟩ := crowd_at hw hC
  obtain ⟨-, htok, -, -, -⟩ := hw.tidy.crowds.2 _ C hC
  have hrd : d.sid = C.base.sid := under_rid hbl hR.under
  rcases ht : C.t with ρ | ⟨S, k0, K⟩ | ⟨S, k0, ρ⟩
  · obtain ⟨hn, hk⟩ := make_report ht hrep
    have hlen : C.len + 8 ≤ d.past.length := by simp only [Crowd.at] at hn; omega
    have hd8 : (d.upto (C.len + 8)).sid = C.base.sid := by rw [rid_upto' (by omega) hlen, hrd]
    have hn8 : C.at (d.upto (C.len + 8)) = 8 := by simp only [Crowd.at, Transcript.upto_size]; omega
    have hhome : x.2.committee = ρ := by rw [hk]; show C.t.committee = ρ; rw [ht]; rfl
    have hseat : x.1 ∈ G.members ρ \ G.corrupt := by have := hR.seat; rw [ht] at this; simpa [Task.parties, Task.receivers] using this
    refine ⟨by rw [hhome]; exact hseat, fun j hj => ?_⟩
    rw [hhome] at hj
    have hj8 : j ∈ C.echo 8 \ G.corrupt := by simpa [Crowd.echo, ht, Task.parties] using hj
    obtain ⟨τ, hτ, hτa, hτb⟩ := hR.vouched 8 (by omega) j hj8
    obtain ⟨-, -, -, -, -, -, ⟨f, k, hf⟩, hst⟩ := Key.tag_crowd hw hCm hτ (by rw [hτb, hd8])
    rw [hτb] at hf hst
    exact ⟨_, by rw [hk, ← hτa]; exact hst _ _ (Key.make_stored ht hn8 hf)⟩
  · exact absurd hrep (batch_report ht)
  · obtain ⟨hn, hk⟩ := hand_report ht hrep
    have hlen : C.len + 5 ≤ d.past.length := by simp only [Crowd.at] at hn; omega
    have hd5 : (d.upto (C.len + 5)).sid = C.base.sid := by rw [rid_upto' (by omega) hlen, hrd]
    have hn5 : C.at (d.upto (C.len + 5)) = 5 := by simp only [Crowd.at, Transcript.upto_size]; omega
    have hhome : x.2.committee = ρ := by rw [hk]
    have hne : C.t.receivers ≠ ∅ := (new_eq_empty htok).not.2 fun h => h S k0 ρ ht
    have hne' : G.members ρ ≠ ∅ := by simpa [ht, Task.receivers] using hne
    have htest : C.t.testers = G.members ρ := by simp only [Task.testers, ht, Task.receivers, if_neg hne']
    obtain ⟨hi, -⟩ := hR.rows 2 (by simp) (by simp [ht]) (by simp only [Crowd.lag, ht]; omega)
    have hseat : x.1 ∈ G.members ρ \ G.corrupt := Finset.mem_sdiff.2 ⟨htest ▸ hi, (Finset.mem_sdiff.1 hR.seat).2⟩
    refine ⟨by rw [hhome]; exact hseat, fun j hj => ?_⟩
    rw [hhome] at hj
    have hj5 : j ∈ C.echo 5 \ G.corrupt := by simpa [Crowd.echo, ht, Task.receivers] using hj
    obtain ⟨τ, hτ, hτa, hτb⟩ := hR.vouched 5 (by omega) j hj5
    obtain ⟨-, -, -, -, -, -, ⟨f, k, hf⟩, hst⟩ := Key.tag_crowd hw hCm hτ (by rw [hτb, hd5])
    rw [hτb] at hf hst
    exact ⟨_, by rw [hk, ← hτa]; exact hst _ _ (Key.hand_stored ht hn5 hf)⟩

theorem make_runs (passed : AllCommitted) (planned : Planned) {z : Upst G} (ok : G.Ok) {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) :
    ∀ x ∈ z.2.1.stored, ∀ no I v d, z.1.committed[no]? = some (I, v) → I.1 = .keygen x.2.1.committee → x.2.1.runNo = no →
      z.2.1.firstTag I = some d → x.1 ∈ G.members x.2.1.committee ∧ ∀ j ∈ G.members x.2.1.committee \ G.corrupt, ∃ b ∈ z.2.1.runs, b.party = j ∧
        b.own.1 = no ∧ b.transcript.task = .keygen x.2.1.committee ∧ keyWithMasks b.own.2 = keyWithMasks (z.1.keepAt d j) := by
  intro x hx no I v d hpI hI hxno hd
  obtain ⟨a, ha, C, hC, d', share, -, -, hR, hst, -⟩ := hw.tidy.recs x hx
  obtain ⟨hCno, -, hbl, I', v', hpI', hbI'⟩ := crowd_at hw hC
  have hCm : C ∈ z.1.crowds ds := List.mem_of_getElem? hC
  have hpass : ∀ {n : ℕ}, C.no = n → n = no → I' = I := fun {n} h1 h2 => by
    rw [← hCno, h1, h2, hpI] at hpI'
    exact (Prod.mk.inj (Option.some.inj hpI')).1.symm
  rcases ht : C.t with ρ | ⟨S, k0, K⟩ | ⟨S, k0, ρ⟩
  · obtain ⟨hn, hk, -⟩ := make_store ht hst
    have hno : C.no = no := by rw [← hxno, hk]; rfl
    have hrid : C.base.sid = some I := hpass hno rfl ▸ hbI' (.inl ⟨ρ, ht⟩)
    have hhome : x.2.1.committee = ρ := by rw [hk]; show C.t.committee = ρ; rw [ht]; rfl
    have hdrid : d.sid = C.base.sid := (Key.firstTag_rid hd).trans hrid.symm
    have hp : ∃ b ∈ z.1.runs, b.transcript.sid = C.base.sid ∧ b.result.isSome := by
      obtain ⟨D, hDs, hCD⟩ : ∃ D, ds[a.own.1]? = some D ∧ C.base = D.base.afterCommit := by
        have := hC; simp only [World.crowds, List.getElem?_mapIdx] at this
        obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 this
        exact ⟨D, hD, rfl⟩
      obtain ⟨b, hb, hk⟩ := hw.entered a ha D hDs
      refine ⟨b, List.mem_of_find?_eq_some hb, ?_, hk⟩
      have := List.find?_some hb
      simp only [decide_eq_true_eq] at this
      rw [hCD, Transcript.after_of_make ((congrArg Transcript.task hCD).symm.trans ht)]; exact this.2.2
    rw [hhome]
    refine ⟨by have := hR.seat; rw [ht] at this; simpa [Task.parties, Task.receivers] using (Finset.mem_sdiff.1 this).1, fun j hj => ?_⟩
    have hlen : C.len + 7 ≤ d'.past.length := by simp only [Crowd.at] at hn; omega
    have hrd : d'.sid = C.base.sid := under_rid hbl hR.under
    have hj7 : j ∈ C.echo 7 \ G.corrupt := by simpa [Crowd.echo, ht, Task.parties] using hj
    obtain ⟨τ, hτ, hτa, hτb⟩ := hR.vouched 7 (by omega) j hj7
    obtain ⟨b, hb, hbC, hbs, -, -, -, -⟩ := Key.tag_crowd hw hCm hτ (by rw [hτb, rid_upto' (by omega) hlen, hrd])
    obtain ⟨C'', hC'', hF⟩ := hw.tidy.runs b hb
    have e : C'' = C := Option.some.inj ((Option.mem_def.1 hC'').symm.trans hbC)
    subst e
    obtain ⟨hbno, -⟩ := crowd_at hw hbC
    have hj' : j ∈ C''.t.parties \ G.corrupt := by rw [ht]; simpa [Task.parties] using hj
    have hkeep := keepAt_eq passed planned ok hw hbC ht hdrid hp j hj'
    refine ⟨b, hb, hbs.trans hτa, by rw [← hbno, hno], ?_, ?_⟩
    · rw [← ht]
      have := congrArg Transcript.task hF.under.1.2
      exact this
    · rw [Key.keyHeld_run hF, hbs, hτa]
      exact Key.keyHeld_congr fun y hy => (hkeep y (by rcases hy with rfl | rfl | rfl <;> simp)).symm
  · exact absurd hst (batch_store ht)
  · exfalso
    obtain ⟨-, hk, -⟩ := hand_store ht hst
    have hno : C.no = no := by rw [← hxno, hk]
    have h1 := rid_fst (hbI' (.inr (.inl ⟨S, k0, ρ, ht⟩)))
    rw [hpass hno rfl, hI] at h1
    have h2 : C.base.task = .reshare S k0 ρ := ht
    rw [h2] at h1
    cases h1
theorem wellRecs_of (passed : AllCommitted) (planned : Planned) (enters : Enters) : WellRecs := fun _ _ _ ok h =>
  ⟨well_recs passed planned enters ok h, let ⟨_, hw⟩ := h.well; well_reports ok hw,
    let ⟨_, hw⟩ := h.well; make_runs passed planned ok hw⟩
end MoulinHelped.Key
