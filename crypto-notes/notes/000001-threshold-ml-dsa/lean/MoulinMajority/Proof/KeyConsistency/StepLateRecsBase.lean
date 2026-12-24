import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Invariants.Run
import MoulinMajority.Proof.KeyConsistency.StepLateFacts
import MoulinMajority.Proof.KeyConsistency.StepLateRecs
import MoulinMajority.Proof.Simulation.ShapeDigest
noncomputable section
namespace MoulinMajority.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem crowd_unique {w : World G} {s : State G} {ds : List (Due G)} (hw : Well w g s ds) {C C' : Crowd G}
    (hC : C ∈ w.crowds ds) (hC' : C' ∈ w.crowds ds) {d : Transcript G} (h : C.Under d) (h' : C'.Under d) : C = C' := by
  have base : ∀ {D : Crowd G}, D ∈ w.crowds ds → D.Under d → D.base.sid = d.sid ∧ D.base.sid ≠ none := by
    intro D hD hu
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hD
    obtain ⟨-, -, hl, -, -⟩ := (hw.tidy.crowds.2 n D hn)
    have hl' : D.len - 1 = D.base.past.length := by simp [Crowd.len]
    have e : D.base = d.upto (D.len - 1) := hu.2.symm
    refine ⟨?_, ?_⟩
    · rw [e]; exact rid_upto' (by omega) (by have := hu.1; omega)
    · cases hb : D.base.past with
      | nil => simp [hb] at hl
      | cons y l => simp [Transcript.sid, hb]
  obtain ⟨e1, n1⟩ := base hC h
  obtain ⟨e2, -⟩ := base hC' h'
  exact List.inj_on_of_nodup_map hw.tidy.crowds.1 hC hC' (e1.trans e2.symm)
theorem make_head4 {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} (hn : C.at d = 4)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (h : (C.flow g i d).head g = .send f k) :
    .store ⟨C.no, C.of, C.t.committee, rhoOf C.ω, reduced fun c => (C.Tz g c).1⟩ (keyStored (C.rep d 1).sum) ∈ (C.flow g i d).asks g := by
  simp only [Crowd.flow, ht, hn, map_eq_bind, PartySteps.bind_eq, keyEnd, storing, ask, require, exchange] at h ⊢
  split_ifs at h ⊢ with hA hB
  · simp [PartySteps.bind, PartySteps.asks, ht]
  all_goals simp [PartySteps.bind, PartySteps.head] at h
theorem hand_head3 {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {ρ : ℕ} (ht : C.t = .reshare S k0 ρ) {i : Party G} {d : Transcript G}
    (hn : C.at d = 3) : .store { k0 with runNo := C.no, committee := ρ } (handShare (C.rep d 1).sum) ∈ (C.flow g i d).asks g := by
  simp only [Crowd.flow, ht, hn, map_eq_bind, PartySteps.bind_eq, storing, ask, exchange]
  simp [PartySteps.bind, PartySteps.asks]

theorem crowd_of_rid {w : World G} {s : State G} {ds : List (Due G)} (hw : Well w g s ds) {C C' : Crowd G}
    (hC : C ∈ w.crowds ds) (hC' : C' ∈ w.crowds ds) (h : C.base.sid = C'.base.sid) : C = C' :=
  List.inj_on_of_nodup_map hw.tidy.crowds.1 hC hC' h
theorem keyMore_bits (W : Weights) (o : OutputShares) (k : ℕ) (hk : k < 2) : (keyMore W o k).1 = (o .testBits k).1 := by
  simp [keyMore, cat, hk]
theorem keyMore_rows (W : Weights) (o : OutputShares) (l : ℕ) : (keyMore W o (2 + l)).1 = (rowsOn W (movedValues o) l).1 := by
  simp [keyMore, cat]; intro h; omega
theorem keyMore_q (W : Weights) (o : OutputShares) (l : ℕ) : (keyMore W o l).2 = (rowsOn W (movedValues o) l).2 := by
  simp [keyMore, cat]
theorem rid_fst {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at h
  obtain ⟨r, -, rfl⟩ := h; rfl
theorem rid_snd {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.2.2 = (d.reply 1).sid := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  simp only [Transcript.reply, Nat.sub_self, List.getD_eq_getElem?_getD]
  rw [← List.head?_eq_getElem?, List.head?_reverse, hr]; rfl
theorem headD_upto {d : Transcript G} {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ d.past.length) : (d.upto n).past.headD {} = d.reply n := by
  simp only [Transcript.upto, Transcript.reply, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (show n - 1 < d.past.length by omega)]
  congr 2; omega
theorem pairwise_eq {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (h1 : ¬ R x y) (h2 : ¬ R y x) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd (List.pairwise_iff_getElem.1 h i j hi hj hij) h1
  · rfl
  · exact absurd (List.pairwise_iff_getElem.1 h j i hj hi hij) h2
theorem first_tag_eq (enters : Enters) {z : Upst G} (ok : G.Ok) (h : z.Clauses g) {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds)
    {C : Crowd G} (hC : C ∈ z.1.crowds ds) {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} (hR : z.2.1.Reached C i d)
    (h2 : 2 ≤ C.at d) {I : SessionId G} (hI : C.base.sid = some I) : z.2.1.firstTag I = some (d.upto (C.len + 1)) := by
  obtain ⟨no, hno⟩ := List.getElem?_of_mem hC
  obtain ⟨-, -, hbl, I0, v0, hp0, hb0⟩ := crowd_at hw hno
  replace hb0 := hb0 (.inl ⟨ρ, ht⟩)
  have hI0 : I0 = I := Option.some.inj (hb0.symm.trans hI)
  subst hI0
  have hlen : C.len + 1 ≤ d.past.length := by simp only [Crowd.at] at h2; omega
  have hrd : d.sid = C.base.sid := under_rid hbl hR.under
  have hD1 : (d.upto (C.len + 1)).sid = some I0 := by rw [rid_upto' (by omega) hlen, hrd, hb0]
  have hecho : ∀ j, j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt → j ∈ C.echo 1 \ G.corrupt := fun j hj => by
    rw [ht] at hj; simpa [Crowd.echo, ht, Task.parties, Task.receivers] using hj
  obtain ⟨τ1, hτ1, -, hτ1b⟩ := hR.vouched 1 (by omega) i (hecho i hR.seat)
  obtain ⟨τ', hτ'⟩ : ∃ τ', z.2.1.tags.reverse.find? (·.2.1.sid = some I0) = some τ' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨τ1, List.mem_reverse.2 hτ1, by simp [hτ1b, hD1]⟩)
  have hτ'r : τ'.2.1.sid = some I0 := by simpa using List.find?_some hτ'
  have hτ'm : τ' ∈ z.2.1.tags := List.mem_reverse.1 (List.mem_of_find?_eq_some hτ')
  have hft : z.2.1.firstTag I0 = some τ'.2.1 := by simp [State.firstTag, hτ']
  have crowdC : ∀ {a : OnlineRun G} {C' : Crowd G}, (z.1.crowds ds)[a.own.1]? = some C' → ∀ {e : Transcript G},
      z.2.1.Reached C' a.party e → e.sid = some I0 → C' = C := fun {a C'} hC' {e} hR' he => by
    obtain ⟨-, -, hbl', -⟩ := crowd_at hw hC'
    exact crowd_of_rid hw (List.mem_of_getElem? hC') hC (by rw [← under_rid hbl' hR'.under, he, hb0])
  obtain ⟨a', ha', C', hC', hs', hHad', hR', -⟩ := hw.tidy.tags τ' hτ'm
  rw [← hs'] at hR'
  have e' := crowdC hC' hR' hτ'r
  subst e'
  have ht' : C'.base.task = .keygen ρ := ht
  obtain ⟨b, hb, hbr, hbk, hbl2⟩ := h.first no I0 v0 hp0 (by rw [rid_fst hb0, ht']) τ'.2.1 hft
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hbk
  obtain ⟨no', D', v', hD', hp', -, hbD, -⟩ := enters G z.1 ds b κ I0 ok hw.sane hw.owes hb hκ hbr
  have hCD : C'.base = D'.base := by
    have hc : ∃ C'', (z.1.crowds ds)[no']? = some C'' ∧ C''.base = D'.base.afterCommit := by
      simp only [World.crowds, List.getElem?_mapIdx, hD', Option.map_some, Option.some.injEq, exists_eq_left']
    obtain ⟨C'', hC'', hbase⟩ := hc
    obtain ⟨y, hy, hyr, -⟩ := forall₂_getElem? hw.owes hD'
    rw [hp', Option.some.injEq] at hy
    subst hy
    rw [Transcript.after_of_rid hyr ((rid_fst hb0).trans ht')] at hbase
    have := crowd_of_rid hw (List.mem_of_getElem? hC'') (List.mem_of_getElem? hC') (by rw [hbase, hyr, hb0])
    rw [← this, hbase]
  have hL : τ'.2.1.past.length = C'.len + 1 := by simp only [Crowd.len]; rw [hCD]; omega
  obtain ⟨τ2, hτ2, hτ2a, hτ2b⟩ := hR.vouched 1 (by omega) a'.party (hecho _ hR'.seat)
  obtain ⟨a'', ha'', C'', hC'', hs'', hHad'', hR'', -⟩ := hw.tidy.tags τ2 hτ2
  rw [← hs''] at hR''
  have e'' := crowdC hC'' hR'' (by rw [hτ2b]; exact hD1)
  subst e''
  have hown : a'.own.1 = a''.own.1 := by
    rw [← (crowd_at hw hC').1, (crowd_at hw hC'').1]
  have hseat : a'.party = a''.party := by rw [hs'', hτ2a]
  have nR : ∀ {u v : OnlineRun G}, u.party = v.party → u.own.1 = v.own.1 → (z.1.crowds ds)[u.own.1]? = some C'' →
      ¬ (u.party = v.party → u.own.1 = v.own.1 → ∀ C ∈ (z.1.crowds ds)[u.own.1]?,
        (C.Wave u.transcript ∨ C.Wave v.transcript) ∧ (C.Wave u.transcript → C.Wave v.transcript → (C.ts u.transcript).Disjoint (C.ts v.transcript))) :=
    fun hs ho hc hR => by
      have := (hR hs ho C'' hc).1
      simp [Crowd.Wave, ht] at this
  have e3 : a' = a'' := pairwise_eq hw.tidy.apart ha' ha'' (nR hseat hown hC') (nR hseat.symm hown.symm hC'')
  subst e3
  have l1 : (d.upto (C''.len + 1)).past.length = C''.len + 1 := by rw [Transcript.upto_size]; omega
  rw [hft]
  congr 1
  calc τ'.2.1 = a'.transcript.upto τ'.2.1.past.length := hHad'.2.1
    _ = a'.transcript.upto (C''.len + 1) := by rw [hL]
    _ = a'.transcript.upto τ2.2.1.past.length := by rw [hτ2b, l1]
    _ = τ2.2.1 := hHad''.2.1.symm
    _ = d.upto (C''.len + 1) := hτ2b
theorem lookup_of_mem_nodup {l : List (SessionId G × (Party G → OutputShares))} (hn : (l.map (·.1)).Nodup) {p : SessionId G × (Party G → OutputShares)}
    (hp : p ∈ l) : l.lookup p.1 = some p.2 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [List.lookup]
    · have hne : p.1 ≠ q.1 := fun e => hn.1 (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
      have hb : (p.1 == q.1) = false := beq_false_of_ne hne
      simp [List.lookup, hb, ih hn.2 hp]
theorem keepAt_eq (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) {no : ℕ} {C : Crowd G}
    (hC : (z.1.crowds ds)[no]? = some C) {ρ : ℕ} (ht : C.t = .keygen ρ) {d' : Transcript G} (hd : d'.sid = C.base.sid)
    (hp : ∃ b ∈ z.1.runs, b.transcript.sid = C.base.sid ∧ b.result.isSome) :
    ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → z.1.keepAt d' j x = C.E j x := by
  intro j hj x hx
  have hC' := hC
  simp only [World.crowds, List.getElem?_mapIdx] at hC'
  obtain ⟨D, hD, hCD⟩ := Option.map_eq_some_iff.1 hC'
  obtain ⟨y, hy, hrid, hpays⟩ := forall₂_getElem? hw.owes hD
  rw [Transcript.after_of_make (show D.base.afterCommit.task = .keygen ρ by rw [← ht, ← hCD])] at hCD
  subst hCD
  have hnd : (z.1.committed.map (·.1)).Nodup := hw.sane.passed.1
  have hlk : z.1.committed.lookup y.1 = some y.2 := lookup_of_mem_nodup hnd (List.mem_of_getElem? hy)
  have hd1 : d'.sid = some y.1 := hd.trans hrid
  obtain ⟨b0, hb0, hb0r, hb0k⟩ := hp
  obtain ⟨b1, hb1⟩ : ∃ b1, z.1.runs.find? (fun b => b.transcript.sid = d'.sid ∧ b.result.isSome) = some b1 :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨b0, hb0, by simp [hb0r, hd, hb0k]⟩)
  have hb1p := List.find?_some hb1
  simp only [decide_eq_true_eq] at hb1p
  obtain ⟨κ₁, hκ₁⟩ := Option.isSome_iff_exists.1 hb1p.2
  have hj' : j ∈ (D.base.task.parties ∪ D.base.task.receivers) \ G.corrupt := by
    have := Finset.mem_sdiff.1 hj; exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ this.1, this.2⟩
  obtain ⟨b, hb, hlock, hblen, hbup, κ, -, hraw, hdone⟩ := hpays.seats j hj'
  have hmate : ∀ e : Transcript G, e.sid = some y.1 → z.1.peerRun e j = some b := fun e he => by
    rw [← hb]; simp only [World.peerRun, he, hrid]
  have hb1t : b1.transcript.task = D.base.task := by rw [← rid_fst (hb1p.1.trans hd1), rid_fst hrid]
  have hj1 : j ∈ (b1.transcript.task.parties ∪ b1.transcript.task.receivers) \ G.corrupt := by rw [hb1t]; exact hj'
  obtain ⟨b', hb', -, hlen', hup', hdone'⟩ :=
    passed G Task.plan z.1 ok (planned G ok) hw.sane b1 (List.mem_of_find?_eq_some hb1) κ₁ hκ₁ j hj1
  rw [hmate b1.transcript (hb1p.1.trans hd1), Option.mem_def, Option.some.injEq] at hb'
  subst hb'
  have hl1 : b1.transcript.past.length - 1 = D.base.past.length := by omega
  rw [hl1, hbup] at hdone'
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hb)
  have hsent := (hw.sane.runs c b hc).sent
  have hlt : D.base.past.length < ((steps Task.plan b).sent b.transcript.gots).length := by
    rw [← hsent]; simp; omega
  obtain ⟨-, k, hk⟩ := PartySteps.sent_get.1 (List.getElem?_eq_getElem hlt)
  rw [← Transcript.gots_upto, hbup] at hk
  have e1 := hdone' {} 0 _ _ hk
  have e2 := hdone {} 0 _ _ hk
  have ht' : D.base.task = .keygen ρ := ht
  have keeper : j ∈ D.base.task.signers ∪ D.base.task.receivers := by
    rw [Task.keepers_plain (Task.plain_of_make ht')]; exact (Finset.mem_sdiff.1 hj').1
  rw [e1, hb1t, if_pos keeper, if_pos keeper] at e2
  cases e2
  unfold World.keepAt
  rw [hb1]
  simp only [Option.bind_some, hκ₁, Option.elim, hd1, hlk, Option.getD_some, World.holds, hmate d' hd1]
  simp only [ht', fill, hy, ← hraw]
  simp [hx]
theorem tots_eq (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) {no : ℕ} {C : Crowd G}
    (hC : (z.1.crowds ds)[no]? = some C) {ρ : ℕ} (ht : C.t = .keygen ρ) {d' : Transcript G} (hd : d'.sid = C.base.sid)
    (hp : ∃ b ∈ z.1.runs, b.transcript.sid = C.base.sid ∧ b.result.isSome) : ∀ x, x ≠ .pad → z.1.tots d' x = C.tot x := by
  obtain ⟨I, hI⟩ : ∃ I, C.base.sid = some I := by
    obtain ⟨-, -, -, I, -, -, hb⟩ := crowd_at hw hC; exact ⟨I, hb (.inl ⟨ρ, ht⟩)⟩
  have ht' : d'.task = C.t := by rw [← rid_fst (hd.trans hI), rid_fst hI]
  intro x hx
  simp only [World.tots, Crowd.tot, secretOf, through, ht', Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ∈ C.t.parties \ G.corrupt := by
    simpa using List.mem_of_mem_take (List.mem_toFinset.1 hj)
  rw [keepAt_eq passed planned ok hw hC ht hd hp j hj' x hx]
theorem rows_moved (W : Weights) (o : OutputShares) (l : ℕ) : rowsOn W (movedValues o) l = rowsOn W
    (movedOf (fun k => (o .key k).1.valMinAbs) (fun l => (o .tieMask l).1) (fun k => (o .tieMask k).2) fun l => (o .tieMask (1280 + l)).2) l := by
  have e : ∀ k < 1301, movedValues o k = movedOf (fun k => (o .key k).1.valMinAbs) (fun l => (o .tieMask l).1)
      (fun k => (o .tieMask k).2) (fun l => (o .tieMask (1280 + l)).2) k := by
    intro k hk
    simp only [movedValues, movedOf, cat, Moulin.Engine.nth]
    by_cases h : k < 1280
    · simp [h, ZMod.coe_valMinAbs]
    · have h2 : k - 1280 < 21 := by omega
      simp [h, h2, show 1280 + (k - 1280) = k by omega]
  simp only [rowsOn, cut]
  by_cases hl : l < 21
  · simp only [hl, if_true]
    rw [Finset.sum_congr rfl fun k _ => by rw [e k (by omega)], e (1280 + l) (by omega)]
  · simp [hl]

theorem honest_old (ok : G.Ok) {t : Task G} (ht : t.Ok) : G.f t.committee + 1 ≤ #(t.parties \ G.corrupt) := by
  obtain ⟨hsub, hne, hle, -⟩ := ht
  obtain ⟨-, hρ⟩ := ok
  obtain ⟨-, hc, hcase⟩ := hρ t.committee
  have h1 : #(t.parties ∩ G.corrupt) ≤ #(G.members t.committee ∩ G.corrupt) := Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have h2 := Finset.card_sdiff_add_card_inter t.parties G.corrupt
  rcases hcase with he | ⟨h3, -, -⟩
  · exact absurd (he ▸ hsub hne.choose_spec) (Finset.notMem_empty _)
  · simp only [Setup.f] at hc ⊢; omega
theorem honest_old_nonempty (ok : G.Ok) {t : Task G} (ht : t.Ok) : ∃ j, j ∈ t.parties \ G.corrupt := by
  have := honest_old ok ht
  exact Finset.card_pos.1 (by omega)
theorem held_of_share {s : State G} {S : Finset (Party G)} {k0 : KeyInfo} {ρ : ℕ} {j : Party G} {y : Vals} (hjS : j ∈ S)
    (e : s.share (.reshare S k0 ρ) j = some y) : ∃ y, (j, k0, y) ∈ s.stored := by
  simp only [State.share, Task.parties, hjS, if_true, Option.map_eq_some_iff] at e
  obtain ⟨r, hr, -⟩ := e
  have := List.find?_some hr
  simp only [decide_eq_true_eq] at this
  exact ⟨r.2.2, by rw [← this.1, ← this.2]; exact List.mem_of_find?_eq_some hr⟩

end MoulinMajority.Key
