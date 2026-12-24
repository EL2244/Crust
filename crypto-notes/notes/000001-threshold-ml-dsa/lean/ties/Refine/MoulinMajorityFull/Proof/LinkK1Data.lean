import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkK1Ends
import Refine.MoulinMajorityFull.Proof.LinkK1RoundBase
import Refine.MoulinMajorityFull.Proof.LinkK1Setup
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.LocalCode
open Common Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : MoulinMajority.Setup}

omit X in
theorem fresh_out {pu : ℕ} (l : Line) : (Line.fresh l pu).2.out = l.out := onHost_out _ _ _
omit X in
theorem fresh_past {pu : ℕ} (l : Line) : ∀ a ∈ (Line.fresh l pu).2.past, a ∈ l.past := by
  unfold Line.fresh Line.onHost
  split_ifs
  · exact fun a h => h
  · rcases hp : l.past with _ | ⟨b, rest⟩
    · rcases l.host with _ | h <;> simp [hp]
    · simp only
      split_ifs
      · intro a ha; simp [ha]
      · simp [hp]
omit X in
theorem shortLine_fresh {pu : ℕ} (l : Line) (h : ShortLine l) : ShortLine (Line.fresh l pu).2 :=
  fun c p n hm => h c p n (fresh_past l _ hm)

def K1DataOut (x : link.Link) (d : Duty G) (H : Here G) (count : ℕ)
    (t : core.result.Result (secret.Secret (alloc.vec.Vec U8) × secret.Secret (alloc.vec.Vec U8) ×
      alloc.vec.Vec (alloc.vec.Vec U8)) End) (x1 : link.Link) (v : Unit × Here G) : Prop :=
  ∃ y1 y2 caps secs data, t = .Ok (caps, secs, data) ∧ x1 = { x with line := x1.line } ∧
    v.2 = setupH X.K d H (X.toTables.source y1) (X.toTables.source y2) ∧
    x1.line.host.isSome ∧ x1.line.out = none ∧ ShortLine x1.line ∧
    bytes caps.val = (capsOf (fun q => d.hostKey ((allParties H.l.task).getD q H.l.party)) (X.toTables.source y1) 0
         (madePlaces H.l.task x.place.val)).flatMap (·.1) ∧
    bytes secs.val = (capsOf (fun q => d.hostKey ((allParties H.l.task).getD q H.l.party)) (X.toTables.source y1) 0
         (madePlaces H.l.task x.place.val)).flatMap (fun y => List.ofFn y.2) ∧
    data.val.map (fun v => bytes v.val) = (X.toTables.source y2).read 0 64 :: List.replicate (count - 1)
      ((capsOf (fun q => d.hostKey ((allParties H.l.task).getD q H.l.party)) (X.toTables.source y1) 0
        (madePlaces H.l.task x.place.val)).flatMap (·.1))

theorem k1_data_meets (ok : G.Ok) {x : link.Link} {H : Here G} (ht : H.l.task.Ok)
    (hk : (∃ ρ, H.l.task = .keygen ρ) ∨ (∃ S key ρ, H.l.task = .reshare S key ρ)) (hn0 : H.l.n = 0) (hltr : H.l.attempts = 0)
    (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hc : QuorumIs x.quorum.val H.l.task)
    (hp : x.place.val < (allParties H.l.task).length) (hseat : (allParties H.l.task)[x.place.val] = H.l.party)
    (hkem : ∀ y, X.valid y = decide (X.K.key y)) (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome) (hshort : ShortLine x.line)
    (rosters : Std.Array key_share.Committee 2#usize) (count : Usize) (hcount : 1 ≤ count.val)
    (hcount' : count.val < Usize.max) (d : Duty G)
    (hhost : ∀ q, q < (allParties H.l.task).length → q ≠ x.place.val → ∀ s : U8,
      s.val = G.point ((allParties H.l.task).getD q H.l.party) →
      key_share.Committee.key (if H.l.task.partyList.length ≤ q then rosters.val[1]! else rosters.val[0]!) s
        ⦃ k => bytes k.val = d.hostKey ((allParties H.l.task).getD q H.l.party) ⦄)
    (hbig : 1568 * (allParties H.l.task).length ≤ 2 ^ 25) :
    Meets X.toTables (·.line) endKind (moulin_majority_full.key.kem_exchange.k1_data x rosters count) (StateT.run (setup X.K d) H) x.line
      (K1DataOut x d H count.val) := by
  obtain ⟨htg, hnd⟩ := targetsOf_made H ht hltr hn0 hk hp hseat
  have htr : H.l.task.attempts = 0 := by rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] <;> rfl
  have hmadeLt : ∀ q ∈ madePlaces H.l.task x.place.val, q < (allParties H.l.task).length := fun q hq => by
    unfold madePlaces at hq; exact List.mem_range.1 (List.mem_of_mem_filter hq)
  have hmadeNe : ∀ q ∈ madePlaces H.l.task x.place.val, q ≠ x.place.val := fun q hq => by
    unfold madePlaces at hq; exact (by simpa using List.of_mem_filter hq : ¬q = x.place.val ∧ _).1
  have hmlen : (madePlaces H.l.task x.place.val).length ≤ (allParties H.l.task).length := by
    unfold madePlaces; exact (List.length_filter_le _ _).trans (by simp)
  set keyAt : ℕ → Bytes := fun q => d.hostKey ((allParties H.l.task).getD q H.l.party) with hkeyAt
  have hkc : ∀ q ∈ madePlaces H.l.task x.place.val, ∀ s : U8,
      s.val = G.point ((allParties H.l.task).getD q ((allParties H.l.task)[x.place.val])) →
      key_share.Committee.key (if H.l.task.partyList.length ≤ q then rosters.val[1]! else rosters.val[0]!) s
        ⦃ k => bytes k.val = keyAt q ⦄ := fun q hq s hs' => by
    rw [hseat] at hs'; exact hhost q (hmadeLt q hq) (hmadeNe q hq) s hs'
  have hn : 32 * (madePlaces H.l.task x.place.val).length ≤ 2 ^ 25 := by omega
  have hbigU : (2 : ℕ) ^ 25 ≤ Usize.max := by have := Code.usize_big; omega
  have hlen : ∀ y1 : Bytes, ((capsOf keyAt (X.toTables.source y1) 0 (madePlaces H.l.task x.place.val)).map (·.1.length)).sum
      ≤ Usize.max ∧ 32 * (madePlaces H.l.task x.place.val).length ≤ Usize.max := fun y1 => by
    have e : ((capsOf keyAt (X.toTables.source y1) 0 (madePlaces H.l.task x.place.val)).map (·.1.length)) =
        List.replicate (madePlaces H.l.task x.place.val).length 1568 := by
      apply List.ext_getElem (by simp [capsOf])
      intro i h1 h2; simp [capsOf, henc]
    rw [e, List.sum_replicate, smul_eq_mul]; exact ⟨by omega, by omega⟩
  have hkK : (∀ q ∈ madePlaces H.l.task x.place.val, X.valid (keyAt q)) ↔
      ∀ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), X.K.key (d.hostKey i) := by
    rw [show (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party) = targetsOf H from rfl, htg]
    simp [hkeyAt, hkem]
  unfold Meets
  intro _
  rcases h0 : Line.fresh x.line 0 with ⟨a0, L1⟩
  have h0' : Line.fresh x.line (if H.l.task.attempts = 0 then 0 else 2) = (a0, L1) := by rw [if_pos htr]; exact h0
  have hL1h : L1.host.isSome := by have := fresh_host (pu := 0) x.line hhostl; rwa [h0] at this
  have hL1o : L1.out = none := by have := fresh_out (pu := 0) x.line; rw [h0] at this; rw [this, hout]
  have hL1s : ShortLine L1 := by have := shortLine_fresh (pu := 0) x.line hshort; rwa [h0] at this
  by_cases hf0 : ∃ y1, a0 = some (.fresh (some y1))
  · obtain ⟨y1, rfl⟩ := hf0
    by_cases hgood : ∀ q ∈ madePlaces H.l.task x.place.val, X.valid (keyAt q)
    · rcases h1 : Line.fresh L1 1 with ⟨a1, L2⟩
      have hL2h : L2.host.isSome := by have := fresh_host (pu := 1) L1 hL1h; rwa [h1] at this
      have hL2o : L2.out = none := by have := fresh_out (pu := 1) L1; rw [h1] at this; rw [this, hL1o]
      have hL2s : ShortLine L2 := by have := shortLine_fresh (pu := 1) L1 hL1s; rwa [h1] at this
      by_cases hf1 : ∃ y2, a1 = some (.fresh (some y2))
      ·
        obtain ⟨y2, rfl⟩ := hf1
        have he := setup_ends X.toTables X.K d H x.line L1 L2 y1 y2 h0' (fun _ => h1) (hkK.1 hgood)
        rw [if_pos htr] at he
        have he1 : exec X.toTables (StateT.run (setup X.K d) H).run x.line =
            (.ok (.ok ((), setupH X.K d H (X.toTables.source y1) (X.toTables.source y2))), L2) := he.1
        rw [he1]
        obtain ⟨r, hr, caps, secs, data, e1, e2, e3, e4, e5⟩ := spec_imp_exists (k1_data_ok ok hnp x hc hs hp rosters
          count hcount hcount' L1 L2 y1 y2 hhostl h0 h1 keyAt hkc hn (hlen y1) hgood)
        refine ⟨r.1, r.2, hr, by rw [e2], y1, y2, caps, secs, data, e1, by rw [e2], rfl, ?_, ?_, ?_, e3, e4, e5⟩ <;>
          rw [e2]
        · exact hL2h
        · exact hL2o
        · exact hL2s
      · by_cases hn1 : a1 = some (.fresh none)
        ·
          subst hn1
          have he := setup_source2 X.toTables X.K d H x.line L1 L2 y1 h0' htr h1 (hkK.1 hgood)
          have he1 : exec X.toTables (StateT.run (setup X.K d) H).run x.line = (.ok (.error .source), L2) := he.1
          rw [he1]
          obtain ⟨r, hr, e⟩ := spec_imp_exists (k1_data_second_source ok hnp x hc hs hp rosters count L1 L2 y1 _
            hhostl h0 h1 (fun y h => by cases h) keyAt hkc hn (hlen y1) hgood)
          exact ⟨r.1, r.2, hr, by rw [e], by rw [e]; rfl⟩
        ·
          have ha1 : ∀ y, a1 ≠ some (.fresh y) := fun y h => by
            rcases y with _ | y
            · exact hn1 h
            · exact hf1 ⟨y, h⟩
          have he1 : exec X.toTables (StateT.run (setup X.K d) H).run x.line = (.stop, L2) :=
            setup_stop2 X.toTables X.K d H x.line L1 L2 y1 a1 h0' htr h1 ha1 (hkK.1 hgood)
          rw [he1]
          intro hstop
          exact absurd hL2o hstop
    ·
      have hbad : ∃ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party),
          ¬ X.K.key (d.hostKey i) := by
        by_contra hc'
        push_neg at hc'
        exact hgood (hkK.2 hc')
      have he1 : exec X.toTables (StateT.run (setup X.K d) H).run x.line = (.ok (.error .fail), L1) :=
        (setup_fail X.toTables X.K d H x.line L1 y1 h0' hbad).1
      rw [he1]
      obtain ⟨r, hr, e⟩ := spec_imp_exists (k1_first_t9 ok hnp x hc hs hp rosters count L1 y1 hhostl h0 keyAt hkc hn
        (hlen y1) hgood)
      exact ⟨r.1, r.2, hr, by rw [e], by rw [e]; rfl⟩
  · by_cases hn0 : a0 = some (.fresh none)
    ·
      subst hn0
      have he1 : exec X.toTables (StateT.run (setup X.K d) H).run x.line = (.ok (.error .source), L1) :=
        (setup_source X.toTables X.K d H x.line L1 h0').1
      rw [he1]
      obtain ⟨r, hr, e⟩ := spec_imp_exists (k1_first_source x rosters count L1 _ hhostl h0 (fun y h => by cases h))
      exact ⟨r.1, r.2, hr, by rw [e], by rw [e]; rfl⟩
    ·
      have ha0 : ∀ y, a0 ≠ some (.fresh y) := fun y h => by
        rcases y with _ | y
        · exact hn0 h
        · exact hf0 ⟨y, h⟩
      have he1 : exec X.toTables (StateT.run (setup X.K d) H).run x.line = (.stop, L1) :=
        setup_stop1 X.toTables X.K d H x.line L1 a0 h0' ha0
      rw [he1]
      intro hstop
      exact absurd hL1o hstop
end Refine.MoulinMajorityFull
