import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartPremises
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepAdm
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem start_runf (hG : G.Ok) (hk : k.Ok) (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ)
    (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q)
    (hp : t.st.procs h = some p) (hpass : w.Passes k N h (if new then .join dd else .start dd)) {tk : Asked} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hjkey : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → new = true →
      ∀ S key ρ', task = .reshare S key ρ' →
        (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = key.rho ∧ (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = key.t) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      RunFacts (Tables.of k r d) (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links) (needDuty task tk j need)
        task j parts := by
  intro parts task keys hT
  obtain ⟨ρ, -, hparts, hcase⟩ := testsOf_task hT htk
  obtain ⟨hs1, hs2⟩ := admit_side k N fin out last pq r hG d n hist w t ht h q p hq hp new dd _ rfl hpass hk.2.2.1 htk hadm hx hj
    parts task keys hT
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  subst hxe
  refine ⟨rfl, hparts.symm, rfl, ?_⟩
  rcases need_kind htk hadm with ⟨hk1, rfl, rfl, hro⟩ | ⟨hk2, rfl, rr, b, rfl, -⟩ | ⟨hk3, rfl, rr, b, nr, rfl, -⟩ |
      ⟨hk3, rfl, jq, rfl, -⟩
  · rcases hcase with ⟨-, rfl⟩ | ⟨h2, -⟩ | ⟨h3, -⟩
    · refine ⟨by simp [startedRun, hk1], hs1 rfl, ?_, rfl⟩
      simp only [RunOf.storedUnder, startedRun, hk1, Bool.false_eq_true, if_false, if_true]
      rw [hro]; rfl
    · omega
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨-, S, key, K, rfl, -⟩ | ⟨h3, -⟩
    · omega
    · exact ⟨by rcases hk2 with e | e <;> simp [startedRun, e], hs1 rfl⟩
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, S, key, ρ', rfl, -, -, -⟩
    · omega
    · omega
    · have hjS : j ∈ S := hs1 rfl
      refine ⟨Finset.mem_union_left _ hjS, by simp [startedRun, hk3, hjS], fun hn => absurd hjS hn⟩
  · rcases hcase with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, S, key, ρ', rfl, -, -, -⟩
    · omega
    · omega
    · obtain ⟨hjn, hjS⟩ := hs2 rfl
      have hjS' : j ∉ S := hjS
      refine ⟨Finset.mem_union_right _ hjn, by simp [startedRun, hjS'], fun _ => ?_⟩
      obtain ⟨⟨x1, hx1, hx12, hx13⟩, -⟩ := start_joining ht hq hp htk hadm
        (admit_committees k N fin out last pq r d n hist w t ht h p true dd hpass htk).1
        (admit_committees k N fin out last pq r d n hist w t ht h p true dd hpass htk).2 jq rfl
      obtain ⟨hwr, -⟩ := wire_committees ht
      obtain ⟨hk1', hk2'⟩ := hjkey parts _ keys hT rfl S key ρ' rfl
      refine ⟨?_, ?_, hk1', hk2'⟩
      · simp only [RunOf.storedUnder, startedRun, if_true, hk3]
        rw [if_neg (by decide), hx13, Option.getD_some, (hwr x1 hx1).1, hx12]; rfl
      · simp only [startedRun, if_true]; rfl

theorem start_listedAll {X : Tables} {ws : Wires G} {s : St G} (hws : ws.committees = s.committees) {p : Proc G} {new : Bool}
    {x : TaskOf} {j : Party G} {dd : Bytes} {c : ℕ} (hx : readTask dd = some x) :
    ∀ parts task keys, testsOf X ws j dd = some (parts, task, keys) → (startedRun p new x j dd c).ListedAll s.committees task := by
  intro parts task keys hT hk
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  have hxk : x.kind = kd.val := (readTask_parts hdec hx).1
  have hno (e : kd.val = 1 ∨ kd.val = 3) : False := by
    cases new <;> rcases e with e | e <;> simp [startedRun, hxk, e] at hk
  obtain ⟨e0, he0, ex0⟩ := Option.map_eq_some_iff.1 hρ
  rcases hcase with ⟨h1, -⟩ | ⟨y, xh, h2, rfl, hheld, -, -, htask, -⟩ | ⟨sl, wk, y, xh, h2, rfl, hsl, hheld, -, -, htask, -⟩ |
    ⟨nw, y, xh, ρ', h3, -⟩
  · exact (hno (.inl h1)).elim
  rotate_left 2
  · exact (hno (.inr h3)).elim
  all_goals
    have hxh := List.find?_some hheld
    simp only [decide_eq_true_eq] at hxh
    refine ⟨_, _, _, htask, ⟨e0, hws ▸ List.mem_of_find?_eq_some he0, by rw [ex0, hxh.2.1], ?_⟩, ?_, ?_⟩
    · simp only [startedRun, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
      simpa using List.find?_some he0
    · simp only [startedRun, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero, hxh.2.1]
    · first
      | (have : sl.val ≠ 0 := fun z => hsl (Fin.ext z)
         simp [startedRun, hdec, hxk, h2, sizeOf, this])
      | (simp [startedRun, hdec, hxk, h2]; done)

theorem start_writes (hG : G.Ok) (hk : k.Ok) (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ)
    (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q)
    (hp : t.st.procs h = some p) (hpass : w.Passes k N h (if new then .join dd else .start dd)) {tk : Asked} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hjkey : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → new = true →
      ∀ S key ρ', task = .reshare S key ρ' →
        (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = key.rho ∧ (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = key.t) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links).Writes t.st.committees (needDuty task tk j need) task := by
  intro parts task keys hT hk14
  obtain ⟨ρ, hρ, -, hcase⟩ := testsOf_task hT htk
  obtain ⟨hs1, hs2⟩ := admit_side k N fin out last pq r hG d n hist w t ht h q p hq hp new dd _ rfl hpass hk.2.2.1 htk hadm hx hj
    parts task keys hT
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  subst hxe
  obtain ⟨hwr, hinj⟩ := wire_committees ht
  rcases need_kind htk hadm with ⟨hk1, rfl, rfl, hro⟩ | ⟨hk2, rfl, -⟩ | ⟨hk3, rfl, -⟩ | ⟨hk3, rfl, jq, rfl, -⟩
  ·
    rcases hcase with ⟨-, rfl⟩ | ⟨h2, -⟩ | ⟨h3, -⟩
    · have home : G.committee j = ρ := by simpa [Task.parties, Setup.members] using hs1 rfl
      obtain ⟨x1, hx1, e1⟩ := wire_home ht hq hp
      have e2 : x1.2.2 = tk.committee := by rw [(hwr x1 hx1).1, e1, hro]
      refine ⟨rfl, rfl, congrArg some home.symm, ⟨x1, ht.wire.committees ▸ hx1, (find_index hinj hρ hx1 e2).trans home.symm, e1, ?_⟩,
        fun _ => rfl, fun k4 => ?_⟩
      · simp only [RunOf.storedUnder, startedRun, hk1, Bool.false_eq_true, if_false, if_true]; exact e2
      · simp [startedRun, hk1] at k4
    · omega
    · omega
  · rcases hk2 with e | e <;> simp [startedRun, e] at hk14
  · simp [startedRun, hk3] at hk14
  ·
    rcases hcase with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, S, key, ρ', rfl, -, hkh, hρ'⟩
    · omega
    · omega
    · have home : G.committee j = ρ' := by simpa [Task.receivers, Setup.members] using (hs2 rfl).1
      obtain ⟨⟨x1, hx1, hx12, hx13⟩, -⟩ := start_joining ht hq hp htk hadm
        (admit_committees k N fin out last pq r d n hist w t ht h p true dd hpass htk).1
        (admit_committees k N fin out last pq r d n hist w t ht h p true dd hpass htk).2 jq rfl
      obtain ⟨hk1', hk2'⟩ := hjkey parts _ keys hT rfl S key ρ' rfl
      have fits := (taskIn_eq_some.1 htk).1
      obtain ⟨sz, kd, kb, ros, sts, nm, more, ρ₀, hdec, -, hρ₀, hc⟩ := testsOf_three hT
      refine ⟨rfl, rfl, congrArg some home.symm, ⟨x1, ht.wire.committees ▸ hx1,
        (find_index hinj hρ' hx1 (by rw [hx13]; rfl)).trans home.symm, hx12, ?_⟩, fun k1 => ?_, fun _ => ⟨?_, S, key, ρ', rfl,
        hk1'.symm, hk2'.symm, ?_⟩⟩
      · simp only [RunOf.storedUnder, startedRun, if_true, hk3]
        rw [if_neg (by decide), hx13, Option.getD_some]
      · simp [startedRun] at k1
      · show (tk.keyShare.getD []).length = 64
        rcases fits.kind with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨a, -⟩
        rotate_left 3; · rw [a] at hk3; exact absurd hk3 (by decide)
        · rw [a] at hk3; exact absurd hk3 (by decide)
        · rw [a] at hk3; exact absurd hk3 (by decide)
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 a
          rw [hv]; exact fits.long v (by simp [hv])
      · rcases hc with ⟨-, -, -, -, -, -, e, -⟩ | ⟨y, xh, -, -, -, -, -, e, -⟩ | ⟨nw, y, xh, ρ'', -, -, hheld, -, -, -, -, e, -⟩
        · cases e
        · cases e
        · obtain ⟨rfl, rfl, -⟩ := Task.reshare.inj e
          obtain ⟨e0, he0, ex0⟩ := Option.map_eq_some_iff.1 hρ₀
          have hxh := List.find?_some hheld
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hxh
          refine ⟨⟨e0, ht.wire.committees ▸ List.mem_of_find?_eq_some he0, by rw [ex0, hxh.2.1], ?_⟩, ?_⟩
          · simp only [startedRun, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
            simpa using List.find?_some he0
          · simp only [startedRun, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero, hxh.2.1]
end Refine.MoulinMajorityFull
