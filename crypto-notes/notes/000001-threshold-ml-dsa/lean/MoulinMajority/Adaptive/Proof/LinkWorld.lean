import MoulinMajority.Adaptive.Proof.LinkDefs
/-! # The relation under the moves before the commit point -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {n : Notes G}
  {l l' : List KeyState} {C : Crowd G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {v v' x : Party G → OutputShares}
  {tk : Task G → Party G → Bool} {e e' : Entry G}

theorem joined_first' {w₀ : World G} (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (go : w₀.Goes tk w)
    (hI : a.transcript.sid = some I) (wd : Widens a.transcript.task w.committed.length l l') {γ₀ : Party G → OutputShares}
    (hc : C = (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v) (hid : Hides g w s C γ₀ l')
    (due : ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt,
      fill C.t j ((w.due a κ s).key j - vanishing C.t.committee j • C.t.boxKey l') ((w.due a κ s).raw j + v' j) = C.E j - γ₀ j) :
    Joined g (w.with I v) s (ds ++ [w.due a κ s]) (p ++ [(I, v')]) (update γ w.committed.length γ₀) l' ∧
      s.less (update γ w.committed.length γ₀) l' = s.less γ l := by
  subst hc
  have m := wd.grown
  have len : ds.length = w.committed.length := go.passed ▸ W.owes.length
  have plen : p.length = w.committed.length := by simpa [go.passed] using congrArg List.length J.rids
  have has (C) (hC : C ∈ w.crowds ds) (S key) (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) : key.keyNo < l.length :=
    (J.has_key hG W (crowd_at (crowds_congr go.passed ▸ hC)) ht).lt
  have lt (C) (hC : C ∈ w.crowds ds) : C.no ≠ w.committed.length := by
    have := (List.getElem?_eq_some_iff.1 (crowd_at hC)).1
    rw [crowds_length] at this; omega
  have recs (x) (hx : x ∈ s.stored) := (J.has hG W hx).lt
  replace J := J.goes go
  have tI : I.1 = a.transcript.task := rid_task hI
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [World.with, List.map_append, J.rids, List.map_cons, List.map_nil]
  · intro no D C y hD hC hy j hj hb
    rw [crowds_with len] at hC
    rcases lt_trichotomy no ds.length with hn | rfl | hn
    · rw [List.getElem?_append_left hn] at hD
      rw [List.getElem?_append_left (crowds_length ▸ hn)] at hC
      rw [List.getElem?_append_left (by omega)] at hy
      obtain ⟨D', hD', e, -⟩ := due_of_crowd hC
      obtain rfl := Option.some.inj (hD.symm.trans hD')
      rw [update_of_ne (by omega), task_boxKey m fun S key ht => has C (List.mem_of_getElem? hC) S key ht]
      exact J.due no D C y hD hC hy j hj hb
    · rw [List.getElem?_concat_length] at hD
      rw [← crowds_length (w := w), List.getElem?_concat_length] at hC
      rw [len, ← plen, List.getElem?_concat_length] at hy
      obtain rfl := Option.some.inj hD; obtain rfl := Option.some.inj hC; obtain rfl := Option.some.inj hy
      rw [len, update_self]; exact due j hj
    · rw [List.getElem?_eq_none (by simp; omega)] at hD; cases hD
  · intro C hC
    rw [crowds_with len] at hC
    rcases List.mem_append.1 hC with hC | hC
    · rw [update_of_ne (lt C hC)]; exact ((J.hides C hC).grown m (has C hC)).barred fun _ _ => id
    · obtain rfl := List.mem_singleton.1 hC
      show Hides _ _ _ _ (update γ w.committed.length γ₀ w.committed.length) _
      rw [update_self]; exact hid.barred fun _ _ => id
  · have := J.keys
    rw [World.of, List.take_length] at this ⊢
    rw [World.with, List.countP_append, List.countP_singleton, ← this, tI]
    unfold Widens at wd
    rcases ht : a.transcript.task with _ | _ | _ <;> rw [ht] at wd
    · obtain ⟨k, -, rfl⟩ := wd; simp
    · obtain ⟨k, -, bl, -, -, rfl⟩ := wd; simp
    · simp [wd]
  · intro of k' hk'
    have old (k : KeyState) (hk : l[of]? = some k) (bl) (e : k'.tries = { k.tries with blocks := k.tries.blocks ++ bl })
        (h1 : ∀ b ∈ bl, b.1 < 8 * (w.committed.length + 1)) (h2 : bl.length ≤ if a.transcript.task.cap.1 = 1 then 8 else 0) :
        Counted (w.with I v) s ((w.with I v).crowds (ds ++ [w.due a κ s])) of k' := by
      obtain ⟨⟨b1, b2⟩, sg, O, o1, o2⟩ := J.counted of k hk
      refine ⟨⟨fun b hb => ?_, ?_⟩, by rw [e]; exact sg, O, by rw [e]; exact o1, fun x hx => ?_⟩
      · rw [e] at hb
        rw [World.with, List.length_append, List.length_singleton]
        exact (List.mem_append.1 hb).elim (fun h => by have := b1 b h; omega) (h1 b)
      · rw [e, World.with, List.countP_append, List.countP_singleton, List.length_append, tI]
        by_cases c : a.transcript.task.cap.1 = 1
        · rw [if_pos c] at h2; rw [if_pos (decide_eq_true c)]; omega
        · rw [if_neg c] at h2; omega
      · obtain ⟨⟨T, hT, h1⟩, C, hC, h2⟩ := o2 x hx
        refine ⟨⟨T, e ▸ get_append k bl hT, h1⟩, C, ?_, h2⟩
        rw [crowds_with len]
        exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1).trans hC
    have same (hk : l[of]? = some k') := old k' hk [] (by rw [List.append_nil]) nofun (Nat.zero_le _)
    unfold Widens at wd
    rcases ht : a.transcript.task with _ | ⟨S, key, K⟩ | _ <;> rw [ht] at wd
    · obtain ⟨k, e, rfl⟩ := wd
      by_cases c : of < l.length
      · exact same ((List.getElem?_append_left c).symm.trans hk')
      · have : k' = k := List.mem_singleton.1 (List.mem_of_getElem? ((List.getElem?_append_right (not_lt.1 c)).symm.trans hk'))
        subst this
        exact ⟨⟨by rw [e]; nofun, by rw [e]; exact Nat.zero_le _⟩, by rw [e]; nofun, ∅, by rw [e]; exact le_rfl, nofun⟩
    · obtain ⟨k, hk, bl, b1, b2, rfl⟩ := wd
      by_cases c : key.keyNo = of
      · subst c
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1] at hk'
        exact old k hk bl (Option.some.inj hk' ▸ rfl) (fun b hb => (b2 b hb).2) (by rw [ht]; exact b1)
      · exact same ((List.getElem?_set_ne c).symm.trans hk')
    · exact same (wd ▸ hk')
  · unfold State.less
    congr 1
    · refine List.map_congr_left fun b hb => ?_
      obtain ⟨C, hC, -⟩ := W.tidy.runs b hb
      have := (List.getElem?_eq_some_iff.1 hC).1
      rw [crowds_length] at this
      rw [update_of_ne (by omega)]
    · exact List.map_congr_left fun x hx => by rw [m.boxKey (recs x hx)]

theorem Noted.goes (N : Noted w s ds p q γ n) (h : w.Goes tk w') : Noted w' s ds p q γ n :=
  ⟨h.passed ▸ N.rids, h.passed ▸ N.len, crowds_congr h.passed ▸ N.recs⟩
theorem Waits.goes (H : Waits w ds q e e') (h : w.Goes tk w') : Waits w' ds q e e' := by
  obtain ⟨no, j, d, D, y, y', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have : w'.of no = w.of no := by unfold World.of; rw [h.passed]
  exact ⟨no, j, d, D, y, y', h1, h.passed ▸ h2, h3, this ▸ h4, this ▸ h5, h6, h7, h8, h.entered _ _ h9⟩
theorem Waits.first (H : Waits w ds q e e') (D' : Due G) : Waits (w.with I v) (ds ++ [D']) (q ++ [(I, x)]) e e' := by
  obtain ⟨no, j, d, D, y, y', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have : (w.with I v).of no = w.of no := of_with (List.getElem?_eq_some_iff.1 h2).1.le
  exact ⟨no, j, d, D, y, y', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1).trans h1,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h3).1).trans h3, this ▸ h4, this ▸ h5, h6, h7, h8, h9⟩
theorem Ghost.wider {cs cs' : List (Crowd G)} {b : OnlineRun G} (h : Ghost g s cs b) (m : s.tags ⊆ s'.tags) : Ghost g s' (cs ++ cs') b := by
  obtain ⟨C, hC, u, H⟩ := h
  refine ⟨C, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1).trans hC, u, fun hb => ⟨(H hb).seat, fun k hk => ?_, fun o ho => ?_⟩⟩
  · obtain ⟨⟨i, re⟩, r⟩ := (H hb).wait k hk; exact ⟨⟨i, re.more m⟩, r⟩
  · obtain ⟨⟨i, re⟩, r⟩ := (H hb).kept o ho; exact ⟨⟨i, re.more m⟩, r⟩

/-- A first commit extends the relation by the new session. -/
theorem tied_first {w₀ : World G} (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (N : Noted w₀ s ds p q γ n) (go : w₀.Goes tk w)
    (hI : a.transcript.sid = some I) {y ω} (hk : y.k = n.coins.length) (h : Drawn g w s l a κ l' v x y ω) : ∃ p' γ',
    Joined g (w.with I v) s (ds ++ [w.due a κ s]) p' γ' l' ∧
    Noted (w.with I v) s (ds ++ [w.due a κ s]) p' (q ++ [(I, x)]) γ' ⟨n.coins ++ [ω], n.moved ++ [y]⟩ ∧ s.less γ' l' = s.less γ l := by
  obtain ⟨⟨-, wd, γ₀, hid, due⟩, sec⟩ := h
  obtain ⟨J', e⟩ := joined_first' hG W J go hI wd rfl hid due
  refine ⟨_, _, J', ?_, e⟩
  have len : ds.length = w.committed.length := go.passed ▸ W.owes.length
  have plen : p.length = w.committed.length := by simpa [go.passed] using congrArg List.length J.rids
  replace N := N.goes go
  have qlen : q.length = w.committed.length := by simpa using congrArg List.length N.rids
  refine ⟨by simp only [World.with, List.map_append, N.rids, List.map_cons, List.map_nil], by simp [World.with, N.len], fun C hC => ?_⟩
  rw [crowds_with len] at hC
  rcases List.mem_append.1 hC with hC | hC
  · obtain ⟨y₀, h1, ω₀, h2, z, h3, z', h4, R⟩ := N.recs C hC
    have lt := (List.getElem?_eq_some_iff.1 h3).1
    refine ⟨y₀, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1).trans h1, ω₀,
      (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2, z, (List.getElem?_append_left lt).trans h3, z',
      (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h4).1).trans h4, ?_⟩
    rwa [update_of_ne (by omega)]
  · obtain rfl := List.mem_singleton.1 hC
    generalize hc : (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v = C at due hid ⊢
    have cn : C.no = w.committed.length := hc ▸ rfl
    have ct : C.t = a.transcript.task.afterCommit := hc ▸ Transcript.after_t _
    refine ⟨y, by rw [cn, ← N.len]; exact List.getElem?_concat_length, ω, by rw [hk]; exact List.getElem?_concat_length, _,
      by rw [cn, ← plen]; exact List.getElem?_concat_length, _, by rw [cn, ← qlen]; exact List.getElem?_concat_length,
      fun j _ _ => by rw [ct], fun hb τ => ?_⟩
    rw [cn, update_self, sec (ct ▸ hb) τ, ← ct, ← Pi.add_apply, ← total_add]
    refine total_congr fun j hj => ?_
    have := congrFun (due j (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)) (.nonce τ)
    rw [Pi.sub_apply, eq_sub_iff_add_eq] at this
    rw [← this, Pi.add_apply, Pi.add_apply, ← ct]
    congr 1
    revert hb
    cases C.t <;> intro hb
    · cases hb
    · exact (update_of_ne (show Output.nonce τ ≠ .key from nofun) ..).symm
    · cases hb

/-- The entry of a run that passes waits on both sides. -/
theorem waits_entry (hG : G.Ok) (W : Well w g s ds) (rids : q.map (·.1) = w.committed.map (·.1))
    (run : a ∈ w.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) :
    Waits w ds q (w.entryAt I a κ).trim (World.entryAt { w with committed := q } I a κ).trim := by
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes run.1 run.2.1 run.2.2
  have nd := W.sane.passed.1
  obtain ⟨⟨I', v'⟩, hv', rfl⟩ : ∃ y, q[no]? = some y ∧ y.1 = I := by
    have := congrArg (·[no]?) rids
    simpa [List.getElem?_map, hv] using this
  have raw : κ.out a.party (w.own a) + Pi.single .pad (padOver a.party a.transcript.task.parties (w.own a).streams .online) = D.raw a.party := by
    have := congrArg Entry.out he
    simp only [World.entryAt, lookup_of_get nd hv, Option.getD_some] at this
    exact add_right_cancel this
  have he' : World.entryAt { w with committed := q } I' a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩ := by
    have h1 := congrArg Entry.runNo he; have h2 := congrArg Entry.revealed he
    simp only [World.entryAt] at h1 h2 ⊢
    rw [rids, h1, h2, lookup_of_get (rids ▸ nd) hv', ← raw]
    exact congrArg (Entry.mk _ _ _ · _ _) (countP_fst _ (fun x y e => by rw [e]) (by rw [List.map_take, List.map_take, rids]))
  obtain ⟨-, -, -, pays⟩ := W.owes.get hD
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := pays.packed h; omega
  refine ⟨no, a.party, _, D, _, _, hD, hv, hv', congrArg _ he, congrArg _ he', by rw [← up']; rfl, ?_,
    by rwa [Transcript.after_t, Task.after_old, Task.after_new], ?_⟩
  · rw [← up', Transcript.upto, len', Nat.add_sub_cancel_left, List.drop_one]
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem run.1
    have := ((W.sane.runs c a hc).mate (List.ne_nil_of_length_pos (by omega))).1
    exact ⟨a, by rw [mate_congr (d' := a.transcript) (by rw [← up, Transcript.rid_upto _ pays.long.1])]; exact this, by rw [run.2.1]; rfl⟩
/-- It differs from each entry that waited before. -/
theorem waits_new (hG : G.Ok) {ds' : List (Due G)} (W' : Well w' g s (ds ++ ds')) (H : Waits w ds q e e')
    (run : a ∈ w'.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) (h : ¬ w.Entered a.transcript a.party) :
    e.party = (w'.entryAt I a κ).trim.party → e.runNo ≠ (w'.entryAt I a κ).trim.runNo := fun e1 e2 => by
  obtain ⟨no, D, v, hD, -, en, -, up, -⟩ := enters_holds G w' _ a κ I hG W'.sane W'.owes run.1 run.2.1 run.2.2
  obtain ⟨no', j, d, D', y, y', h1, -, -, rfl, -, -, -, -, h9⟩ := H
  rw [en] at e1 e2
  obtain rfl : no' = no := e2
  obtain rfl : j = a.party := e1
  have long := (Up.owes_get W'.owes hD).long.1
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1] at hD
  obtain rfl := Option.some.inj hD
  unfold World.Entered at h9 h
  rw [mate_congr (d' := a.transcript) (by rw [← up, Transcript.rid_upto _ long])] at h9
  exact h h9
end MoulinMajority.Adaptive.Link
