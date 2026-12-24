import MoulinHelped.Adaptive.Proof.LinkDefs
import MoulinHelped.Adaptive.Proof.LinkOldDrew
/-! # The relation under the moves before the commit point -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {n : Notes G}
  {l l' : List KeyState} {C : Crowd G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {v v' x : Party G → OutputShares}
  {tk : Task G → Party G → Bool} {e e' : Entry G}

/-- The relation reads the tag keys of the keys that exist alone. -/
theorem Joined.side {Ξ : Side} (J : @Joined _ Ξ G g w s ds p γ l) (hG : G.Ok) (W : Well w g s ds) (τ : Tags.Elt) :
    @Joined _ (Ξ.set l.length τ) G g w s ds p γ l ∧ @State.down _ (Ξ.set l.length τ) G s γ l = @State.down _ Ξ G s γ l := by
  have tk {of} (h : of < l.length) : (Ξ.set l.length τ).tk of = Ξ.tk of := update_of_ne h.ne ..
  have full {of} (h : of < l.length) : @fullKey (Ξ.set l.length τ) l of = @fullKey Ξ l of := congrArg (tagsOn _) (tk h)
  have has (C) (hC : C ∈ w.crowds ds) (S key) (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) : key.keyNo < l.length :=
    (J.has_key hG W (crowd_at hC) ht).lt
  refine ⟨@Joined.mk _ (Ξ.set l.length τ) G g w s ds p γ l J.rids (fun no D C y hD hC hy j hj hb => ?_) (fun C hC => ?_) J.keys J.counted, ?_⟩
  · rw [← J.due no D C y hD hC hy j hj hb]
    have m := List.mem_of_getElem? hC
    have e : @Task.fullKey (Ξ.set l.length τ) G C.t l = @Task.fullKey Ξ G C.t l := by
      rcases ht : C.t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
      exacts [rfl, full (has C m S key (.inl ⟨K, ht⟩)), full (has C m S key (.inr ⟨ρ, ht⟩))]
    rw [e]
  · have h := J.hides C hC
    unfold Hides at h ⊢
    rcases ht : C.t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [ht] at h
    · exact @HidesMake.mk _ (Ξ.set l.length τ) G g C _ l h.sums h.om h.tz h.more (by rw [full h.lt]; exact h.store) h.lt h.tot h.has
        (by rw [tk h.lt]; exact h.lift) h.test
    · exact h
    · have lt := has C hC S key (.inr ⟨ρ, ht⟩)
      exact @HidesHand.mk _ (Ξ.set l.length τ) G w s C _ key ρ l h.olds h.news (by rw [full lt, tk lt]; exact h.test)
  · unfold State.down
    rw [List.map_congr_left (l := s.stored) fun x hx => by rw [full (J.has hG W hx).lt]]

theorem joined_first' [Side] {w₀ : World G} (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (go : w₀.Goes tk w)
    (hI : a.transcript.sid = some I) (wd : Widens a.transcript.task w.committed.length l l') {γ₀ : Party G → OutputShares}
    (hc : C = (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v) (hid : Hides g w s C γ₀ 0 l') (x0 : γ.extra w.committed.length = 0)
    (due : ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt,
      fill C.t j ((w.due a κ s).key j - vanishing C.t.committee j • C.t.fullKey l') ((w.due a κ s).raw j + v' j) = C.E j - γ₀ j) :
    Joined g (w.with I v) s (ds ++ [w.due a κ s]) (p ++ [(I, v')]) (γ.set w.committed.length γ₀) l' ∧
      s.down (γ.set w.committed.length γ₀) l' = s.down γ l := by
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
      rw [set_ne (by omega), task_boxKey m fun S key ht => has C (List.mem_of_getElem? hC) S key ht]
      exact J.due no D C y hD hC hy j hj hb
    · rw [List.getElem?_concat_length] at hD
      rw [← crowds_length (w := w), List.getElem?_concat_length] at hC
      rw [len, ← plen, List.getElem?_concat_length] at hy
      obtain rfl := Option.some.inj hD; obtain rfl := Option.some.inj hC; obtain rfl := Option.some.inj hy
      rw [len, set_self]; exact due j hj
    · rw [List.getElem?_eq_none (by simp; omega)] at hD; cases hD
  · intro C hC
    rw [crowds_with len] at hC
    rcases List.mem_append.1 hC with hC | hC
    · rw [set_ne (lt C hC)]; exact ((J.hides C hC).grown m (has C hC)).parted fun _ _ _ => id
    · obtain rfl := List.mem_singleton.1 hC
      show Hides _ _ _ _ ((γ.set w.committed.length γ₀) w.committed.length) (γ.extra w.committed.length) _
      rw [set_self, x0]; exact hid.parted fun _ _ _ => id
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
  · unfold State.down
    congr 1
    · refine List.map_congr_left fun b hb => ?_
      obtain ⟨C, hC, -⟩ := W.tidy.runs b hb
      have := (List.getElem?_eq_some_iff.1 hC).1
      rw [crowds_length] at this
      rw [OnlineRun.less, set_ne (by omega)]; rfl
    · exact List.map_congr_left fun x hx => by rw [fullKey_congr (m.boxKey (recs x hx))]

theorem Noted.goes (N : Noted g w s ds p q γ n l) (h : w.Goes tk w') : Noted g w' s ds p q γ n l :=
  ⟨h.passed ▸ N.rids, h.passed ▸ N.len, crowds_congr h.passed ▸ N.recs, crowds_congr h.passed ▸ N.sided, N.sent, N.sums, N.extra⟩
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
theorem tied_same [Side] {w₀ : World G} (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (N : Noted g w₀ s ds p q γ n l) (go : w₀.Goes tk w)
    (hI : a.transcript.sid = some I) (hs : ¬ s.Torn) (R : Well (w.with I v) g s (ds ++ [w.due a κ s])) {y ω} (hk : y.k = n.coins.length)
    (h : Drawn g w s l a κ l' v x y ω) : ∃ p' γ', Joined g (w.with I v) s (ds ++ [w.due a κ s]) p' γ' l' ∧
    Noted g (w.with I v) s (ds ++ [w.due a κ s]) p' (q ++ [(I, x)]) γ' { n with coins := n.coins ++ [ω], moved := n.moved ++ [y] } l' ∧
    strip (s.down γ' l') = strip (s.down γ l) := by
  obtain ⟨⟨-, wd, γ₀, hid, due⟩, sec⟩ := h
  have len : ds.length = w.committed.length := go.passed ▸ W.owes.length
  obtain ⟨J', e⟩ := joined_first' hG W J go hI wd rfl hid (N.sided.extra.2 _ (crowds_length.trans len).le) due
  refine ⟨_, _, J', ?_, congrArg strip e⟩
  have plen : p.length = w.committed.length := by simpa [go.passed] using congrArg List.length J.rids
  replace N := N.goes go
  have qlen : q.length = w.committed.length := by simpa using congrArg List.length N.rids
  have T := R.tidy
  have cs := crowds_with (I := I) (v := v) (D := w.due a κ s) len
  have last := List.getElem?_concat_length (l := w.crowds ds) (a := (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v)
  rw [← cs] at last
  refine ⟨by simp only [World.with, List.map_append, N.rids, List.map_cons, List.map_nil], by simp [World.with, N.len], fun C hC => ?_,
    cs ▸ Sided.first N.sided wd.grown hG (T.ok last)
      (fun C' hC' d u1 u2 => ?_) _ γ₀, N.sent, N.sums, N.extra⟩
  swap
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC'
    have lt := (List.getElem?_eq_some_iff.1 hn).1
    exact lt.ne (T.crowd_eq (cs ▸ (List.getElem?_append_left lt).trans hn) last u1 u2).1
  rw [cs] at hC
  rcases List.mem_append.1 hC with hC | hC
  · obtain ⟨y₀, h1, ω₀, h2, z, h3, z', h4, R⟩ := N.recs C hC
    have lt := (List.getElem?_eq_some_iff.1 h3).1
    refine ⟨y₀, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1).trans h1, ω₀,
      (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2, z, (List.getElem?_append_left lt).trans h3, z',
      (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h4).1).trans h4, ?_⟩
    rwa [set_ne (by omega)]
  · obtain rfl := List.mem_singleton.1 hC
    generalize hc : (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v = C at due hid cs last ⊢
    have cn : C.no = w.committed.length := hc ▸ rfl
    have ct : C.t = a.transcript.task.afterCommit := hc ▸ Transcript.after_t _
    refine ⟨y, by rw [cn, ← N.len]; exact List.getElem?_concat_length, ω, by rw [hk]; exact List.getElem?_concat_length, _,
      by rw [cn, ← plen]; exact List.getElem?_concat_length, _, by rw [cn, ← qlen]; exact List.getElem?_concat_length,
      fun j _ _ => by rw [ct], fun hb => ⟨fun o ho => ?_, fun i hi => ?_⟩⟩
    · have ne : o ≠ .key := by rintro rfl; rcases ho with ⟨_, h | h | h⟩ | h <;> cases h
      rw [cn, set_self, Pi.add_apply, (sec (ct ▸ hb)).1 o ho, ← ct, ← Pi.add_apply, ← total_add]
      refine total_congr fun j hj => ?_
      have := congrFun (due j (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)) o
      rw [Pi.sub_apply, eq_sub_iff_add_eq] at this
      rw [← this, Pi.add_apply, Pi.add_apply, ← ct]
      congr 1
      revert hb
      cases C.t <;> intro hb
      · cases hb
      · exact (update_of_ne ne ..).symm
      · cases hb
    · obtain ⟨S, key, K, ht⟩ : ∃ S key K, C.t = .batch S key K := by
        rcases ht : C.t with _ | _ | _ <;> rw [ht] at hb
        exacts [absurd hb Bool.false_ne_true, ⟨_, _, _, rfl⟩, absurd hb Bool.false_ne_true]
      have ok := T.ok last
      unfold Hides at hid
      rw [ht] at hid
      obtain ⟨σ, π, rfl, H⟩ := hid
      have Z : secretOf C.t.parties C.t.f (fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) .key = σ .key := by
        rw [total_congr (v' := fun j => vanishing key.committee j • σ) (x' := .key) fun j _ => by
          rw [Pi.add_apply, Pi.single_eq_of_ne (show Output.key ≠ .pad from nofun), add_zero],
          show key.committee = C.t.committee by rw [ht]; rfl]
        exact congrFun (total_Z hG ok.1 (honest_count hG ok.1 (f_bounds hG ok (by rw [ht]; rfl)).2) σ) _
      obtain ⟨k, hk₀⟩ : ∃ k, l[key.keyNo]? = some k := by
        unfold Widens at wd
        rcases ha : a.transcript.task with _ | ⟨S', key', K'⟩ | _
        · rw [ct, ha] at ht; cases ht
        · obtain ⟨K'', ta, -⟩ := Task.after_batch ha
          obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans (ct.trans ta))
          rw [ha] at wd
          exact ⟨_, wd.choose_spec.1⟩
        · rw [ct, ha] at ht; cases ht
      rw [cn, set_self, Pi.add_apply, Z, (sec (ct ▸ hb)).2, zero_add, H.whole, wd.grown.boxKey (List.getElem?_eq_some_iff.1 hk₀).1, boxKey, hk₀,
        whole_of hG J hs R (cs.trans (congrArg (· ++ _) (crowds_congr go.passed))) ht hk₀ hi]
      rfl

/-- The same, where a key generation names the tag key τ of its key. -/
theorem tied_first {Ξ : Side} {w₀ : World G} (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (N : Noted g w₀ s ds p q γ n l) (go : w₀.Goes tk w)
    (hI : a.transcript.sid = some I) (hs : ¬ s.Torn) (R : Well (w.with I v) g s (ds ++ [w.due a κ s])) {y ω τ} (hk : y.k = n.coins.length)
    (h : letI := Ξ.set l.length τ; Drawn g w s l a κ l' v x y ω) : ∃ p' γ', (letI := Ξ.set l.length τ; Joined g (w.with I v) s (ds ++ [w.due a κ s]) p' γ' l') ∧
    Noted g (w.with I v) s (ds ++ [w.due a κ s]) p' (q ++ [(I, x)]) γ' { n with coins := n.coins ++ [ω], moved := n.moved ++ [y] } l' ∧
    strip (@State.down _ (Ξ.set l.length τ) G s γ' l') = strip (@State.down _ Ξ G s γ l) := by
  obtain ⟨J', e⟩ := J.side hG W τ
  rw [← e]
  exact @tied_same _ G g w s ds p q γ n l l' a κ I v x tk (Ξ.set l.length τ) w₀ hG W J' N go hI hs R y ω hk h

/-- The entry of a run that passes waits on both sides. -/
theorem waits_entry (hG : G.Ok) (W : Well w g s ds) (rids : q.map (·.1) = w.committed.map (·.1))
    (run : a ∈ w.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) :
    Waits w ds q (w.entryAt I a κ).trim (World.entryAt { w with committed := q } I a κ).trim := by
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes run.1 run.2.1 run.2.2
  have nd := W.sane.passed.1
  obtain ⟨⟨I', v'⟩, hv', rfl⟩ : ∃ y, q[no]? = some y ∧ y.1 = I := by
    have := congrArg (·[no]?) rids
    simpa [List.getElem?_map, hv] using this
  have raw : κ.out a.party (w.own a) + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online) = D.raw a.party := by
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
variable {h h' : Held G}
theorem Buffered.goes (B : Buffered g w ds q h h') (go : w.Goes tk w') : Buffered g w' ds q h h' :=
  ⟨B.waits.imp fun _ _ H => H.goes go, B.used, B.apart, B.came, ⟨B.ghosts.1, crowds_congr go.passed ▸ B.ghosts.2⟩, B.lost⟩
theorem Buffered.first {D} (B : Buffered g w ds q h h') (len : ds.length = w.committed.length) :
    Buffered g (w.with I v) (ds ++ [D]) (q ++ [(I, x)]) h h' :=
  ⟨B.waits.imp fun _ _ H => H.first D, B.used, B.apart, B.came,
    ⟨B.ghosts.1, fun a ha => crowds_with len ▸ (B.ghosts.2 a ha).wider fun _ m => m⟩, B.lost⟩
theorem Buffered.add (B : Buffered g w ds q h h') (wt : Waits w ds q e e')
    (new : ∀ x ∈ h.buf, x.party = e.party → x.runNo ≠ e.runNo) :
    Buffered g w ds q { h with buf := h.buf ++ [e] } { h' with buf := h'.buf ++ [e'] } :=
  ⟨List.rel_append B.waits (.cons wt .nil), B.used, List.pairwise_append.2 ⟨B.apart, List.pairwise_singleton .., fun x hx _ hy =>
      List.mem_singleton.1 hy ▸ new x hx⟩, fun b hb => let ⟨i, hi, x, hx, r⟩ := B.came b hb
    ⟨i, hi, x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, r⟩, B.ghosts, B.lost⟩
omit [Bad] in
theorem forall₂_get {α β : Type} {R : α → β → Prop} {x : List α} {y : List β} (h : List.Forall₂ R x y) (i : ℕ) :
    x[i]? = none ∧ y[i]? = none ∨ ∃ a b, x[i]? = some a ∧ y[i]? = some b ∧ R a b := by
  by_cases c : i < x.length
  · exact .inr ⟨_, _, List.getElem?_eq_getElem c, List.getElem?_eq_getElem (h.length_eq ▸ c), h.get c _⟩
  · exact .inl ⟨List.getElem?_eq_none (not_lt.1 c), List.getElem?_eq_none (h.length_eq ▸ not_lt.1 c)⟩
end MoulinHelped.Adaptive.Link
