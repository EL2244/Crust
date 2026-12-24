import Refine.SeedEngineFirm.Proof.Desk.Show
import Refine.SeedEngineFirm.Proof.Desk.Tally
/-! # The desk: the steps of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {c : relay.Relay} {x : Desk} {r : ℕ}

theorem appended_lt (h : FirmOk P) (r : ℕ) : appended P r < cap := by
  cases e : P.run
  · have := (h.batch e).alone
    rw [(by tauto : ∀ r, appended P r = 0), cap_eq]; omega
  · exact (h.online e).sizes.2 r
theorem tail_le (h : FirmOk P) (r : ℕ) : (tails P r).1 ≤ 2 ^ 40 := by
  unfold tails
  split
  · rename_i k e
    obtain ⟨a, b, -⟩ := rings_facts h (revealIn_some h e).1
    have := eachBytes_le fun x hx => (a x hx).ok
    dsimp only; omega
  · split <;> simp
theorem clone_log (m : Messages) : alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneU8) m ⦃ v => v.val = m.val ⦄ :=
  toVec_spec _ vec_clone m

variable (W : Words64) (B : Below) (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (H : Holds P c x)
include W h h1 h2 H
theorem pass_spec {M : List Bytes} (p : Usize) (hp : p.val ∈ places P r) (b : Slice U8) (hb : bytes b.val = shownAt P M r p.val)
    (chain : mldsa.keccak.Xof) {g e : Bytes} (hc : Chains chain r g e) (replies : Messages) {R : ℕ → Bytes}
    (hR : Rust.owned replies.val = (ranks P).map R) (small : ∀ v, (R v).length < 2 ^ 62) : relay.firm.Relay.pass c p b chain replies ⦃ c' chain' replies' =>
      Holds P c' { x with publics := keptOf P r M [p.val] x.publics } ∧ Chains chain' r g (e ++ shownAt P M r p.val) ∧
      Rust.owned replies'.val = (ranks P).map fun v => R v ++ bodyOf P r M [p.val] v ⦄ := by
  have lt := ((h.toFramed.mem_places h1 h2).1 hp).1
  have sz := h.toFramed.sized lt
  have cnt := sz.count
  have lb : b.val.length < 2 ^ 62 := by
    have := sz.size_le
    rw [← shown_length (m := M) h.carried h1 h2 hp, ← hb, bytes_length] at this
    rw [cap_eq] at cnt; omega
  unfold relay.firm.Relay.pass
  rw [H.engine.plan]
  refine spec_bind (step_at p lt) ?_
  rintro _ rfl
  refine spec_bind (Chains.absorb hc b) fun chain' hc' => spec_bind (Pₘ := fun y => Rust.owned y.val = (ranks P).map fun v => R v ++ bodyOf P r M [p.val] v) ?_
    fun y hy => spec_bind (decode_spec W (deg P) _ _ b sz.ring (by rw [cap_eq] at cnt; omega)) fun o ho => ?_
  · unfold relay.firm.Relay.pass_loop
    refine extend_loop (fun y : Messages => Rust.owned y.val) _ _ _ _ (by simpa [ranks] using congrArg List.length hR) hR ?_ ?_
    · intro v it it' y R' hv e I q
      have hv' : v.val < c.targets.val.length := H.targets ▸ hv
      obtain ⟨t1, t2⟩ := target_at H.engine.targets hv'
      simp only [relay.firm.Relay.pass_loop.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      refine spec_bind (stepReplied_spec W _ i sz (hi ▸ t2) (place_rules h lt).1) fun n hn => ?_
      have pos := replied_pos h.toFramed lt (holder P v.val)
      rw [← t1, ← hi, ← hn, hi, t1] at pos
      rw [bodyOf, List.flatMap_singleton]
      refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, by rw [if_neg (mt pos.2 (by simpa [nums] using d)), List.append_nil, update_eq_self, I]⟩
      rw [if_pos (pos.1 (by simpa [nums] using d)), ← hb]
      exact append_spec W y v b I hv (q ▸ small _) lb (f := fun y => ok (ControlFlow.cont (it', y))) fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩
    · intro it it' y e
      simp only [relay.firm.Relay.pass_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  rw [hb] at ho hc'
  simp only [keptOf, List.foldl]
  rcases Take.cases ho with ⟨rfl, q⟩ | ⟨d, v, rfl, q, hd⟩ <;> rw [q]
  · exact (spec_ok _).2 ⟨H, hc', hy⟩
  · simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (keep_spec c.publics.slice _ d H.engine.publics (v := v) fun a ha => ?_) fun s hs => (spec_ok _).2
      ⟨⟨⟨rfl, H.engine.targets, H.engine.g, H.engine.next, hs, H.engine.tags⟩, H.desk⟩, hc', hy⟩
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := (h.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha
    exact ⟨⟨a1, a4⟩, by rw [a2, a3]; exact hd⟩
theorem passes_spec {M : List Bytes} (n q : Usize) (hn : n.val = (places P r).length) (hq : q.val = r) (s : alloc.vec.Vec (alloc.vec.Vec U8))
    (hs : Notes P.steps.val.length s.val (shownAt P M r)) (chain : mldsa.keccak.Xof) {g : Bytes} (hc : Chains chain r g [])
    (replies : alloc.vec.Vec (alloc.vec.Vec U8)) (hR : Rust.owned replies.val = (ranks P).map fun _ => []) :
    relay.firm.Relay.places_firm_loop1 ⟨0#usize, n⟩ c q s replies chain ⦃ c' replies' chain' =>
      Holds P c' { x with publics := keptOf P r M (places P r) x.publics } ∧ Chains chain' r g ((places P r).flatMap (shownAt P M r)) ∧
      Rust.owned replies'.val = (ranks P).map (bodyOf P r M (places P r)) ⦄ := by
  unfold relay.firm.Relay.places_firm_loop1
  subst hq
  refine Batch.Proof.list_loop (places P q.val) _ (fun L (y : relay.Relay × alloc.vec.Vec (alloc.vec.Vec U8) × mldsa.keccak.Xof) =>
    Holds P y.1 { x with publics := keptOf P q.val M L x.publics } ∧ Chains y.2.2 q.val g (L.flatMap (shownAt P M q.val)) ∧
      Rust.owned y.2.1.val = (ranks P).map (bodyOf P q.val M L)) _ _ _ hn ⟨H, hc, hR⟩ ?_ ?_
  · rintro i it it' ⟨c', y, z⟩ hi e ⟨g1, g2, g3⟩ sub
    have pl : c'.plan = P := g1.engine.plan
    simp only [relay.firm.Relay.places_firm_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, pl]
    refine place_at h.toFramed q i h1 h2 hi fun p ep lp _ => ?_
    have ls : p.val < s.val.length := hs.1 ▸ lp
    step as ⟨b, hb⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (pass_spec W h h1 h2 g1 p (ep ▸ List.getElem_mem hi) b.deref (M := M) (by rw [deref_val, hb, ← owned_at ls, hs.2 _ lp]) z g2 y.slice g3
      fun v => ?_) ?_
    · have sub := (List.sublist_append_left ..).trans sub
      have := h.toFramed.replies_lt h1 h2 (holder P v) sub
      rw [body_length h h1 h2 sub.subset]; omega
    · rintro ⟨c'', z', y'⟩ ⟨q1, q2, q3⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
      · simpa only [keptOf, List.foldl_append, ep] using q1
      · simpa only [List.flatMap_append, List.flatMap_singleton, ep] using q2
      · exact q3.trans (List.map_congr_left fun v _ => by simp only [bodyOf, List.flatMap_append, ep])
  · rintro it it' ⟨c', y, z⟩ e g
    simp only [relay.firm.Relay.places_firm_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
include B
theorem tails_spec (m : Messages) (hm : m.val.length = (allTargets P).length) (g : Good P r (Rust.owned m.val)) (q : Usize) (hq : q.val = r)
    (a : alloc.vec.Vec Usize) (ha : AtTo P r (loads P r).length 0 a.val) :
    relay.firm.Relay.places_firm_loop0 ⟨0#usize, c.targets.len⟩ c.plan c.targets q m a (alloc.vec.Vec.with_capacity _ c.targets.len)
      (alloc.vec.Vec.new _) ⦃ u v => Rust.owned u.val = (ranks P).map (fun _ => []) ∧ Rust.owned v.val = tailsOf P r (Rust.owned m.val) ⦄ := by
  have M := umax W
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  unfold relay.firm.Relay.places_firm_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) => Rust.owned s.1.val = (List.range k).map (fun _ => []) ∧
    Rust.owned s.2.val = (List.range k).map fun j => (Rust.owned m.val)[j]!.drop (loadAt (loads P r) (loads P r).length (holder P j))) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨u, v⟩ hj e ⟨g1, g2⟩
    dsimp only at g1 g2
    have hj' : j.val < c.targets.val.length := by simpa using hj
    have hj : j.val < (allTargets P).length := H.targets ▸ hj'
    obtain ⟨t1, t2⟩ := target_at H.engine.targets hj'
    have lu : u.val.length = j.val := by simpa using congrArg List.length g1
    have lv : v.val.length = j.val := by simpa using congrArg List.length g2
    have fit := not_not.1 (g _ (in_ranks.2 hj)).1
    have a1 := ha.2 _ (ha.1 ▸ hj)
    rw [if_neg (Nat.not_lt_zero _)] at a1
    rw [owned_at (hm ▸ hj), bytes_length, sentFirm, ← a1] at fit
    simp only [relay.firm.Relay.places_firm_loop0.body, e, bind_tc_ok, H.engine.plan]
    step as ⟨t, et⟩
    refine spec_bind ((B.onFirm W P h).1 q t (hq ▸ h1) (hq ▸ h2) (et ▸ t2)).2 fun n _ => ?_
    step as ⟨u', hu'⟩
    step as ⟨b, hb⟩
    step with cell_spec a j (ha.1 ▸ hj) as ⟨i, hi⟩
    subst hb hi
    step as ⟨s, s1, s2⟩
    step as ⟨d, hd⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [hu', Rust.owned, List.map_append, List.range_succ, List.map_singleton] at g1 ⊢
      rw [g1]; rfl
    · simp only [hv', Rust.owned, List.map_append, List.range_succ, List.map_singleton] at g2 ⊢
      rw [g2, ← Rust.owned, owned_at (hm ▸ hj), ← a1, ← bytes_drop, ← s1, hd]
  · rintro it it' ⟨u, v⟩ e g
    simp only [relay.firm.Relay.places_firm_loop0.body, e, bind_tc_ok]
    rw [vec_len_val, H.targets] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
omit h1 h2 in
theorem lists_spec (q k : Usize) (hk : k.val < (tallies P).length) (h2 : 2 ≤ q.val) (hv : q.val ≤ x.views.length)
    (hc : x.commits.length = (allTargets P).length) (t : Messages) (ht : t.val.length = (allTargets P).length)
    (small : ∀ b ∈ Rust.owned t.val, b.length ≤ 2 ^ 40) (replies : Messages) {R : ℕ → Bytes} (hR : Rust.owned replies.val = (ranks P).map R)
    (hb : ∀ v, (R v).length < 2 ^ 62) : relay.firm.Relay.lists c (q, k) t replies ⦃ o c' replies' =>
      let a := Desk.listed P x (Rust.owned t.val) (labelOf P x k.val) x.views[q.val - 2]! (ringsOf P k.val) fun lists =>
        if IsAudit P then (ranks P).map R else List.zipWith (· ++ ·) ((ranks P).map R) lists
      Holds P c' a.2 ∧ ((∃ U, o = .Err (.Named U) ∧ a.1 = .error (.named U.val)) ∨ o = .Ok () ∧ a.1 = .ok (Rust.owned replies'.val)) ⦄ := by
  obtain ⟨r1, r2, r3⟩ := rings_facts h hk
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  unfold relay.firm.Relay.lists
  dsimp only
  rw [H.engine.plan]
  refine spec_bind (digest_at H.desk.1 0#usize (by simp; omega)) fun a ha => spec_bind (B.reads P).2.2.1 fun s hs => ?_
  have : k.val < s.val.length := hs ▸ hk
  step as ⟨y, hy⟩
  refine spec_bind ((B.commits W).2 a a y.name k (Slice.from [] (by simp))).1 fun nm hn => ?_
  have hn : bytes nm.val = labelOf P x k.val := by rw [hn, ha, hy, labelOf, getElem!_pos (tallies P) _ hk]; simp only [hs]; rfl
  step as ⟨i, hi⟩
  refine spec_bind (digest_at H.desk.1 i (by omega)) fun view hw => spec_bind ((B.loads W P h.laid).1 k hk) fun l hl => ?_
  have el : l.deref.val = ringsOf P k.val := by rw [deref_val, hl]
  refine spec_bind (listed_spec W B H t ht nm view l.deref (el ▸ r1) (el ▸ r2) (el ▸ r3) hc) ?_
  rw [hn, hw, hi, el]
  rintro ⟨o, c'⟩ (⟨U, rfl, rfl, e⟩ | ⟨b, rfl, H', e⟩) <;> simp only [Std.uncurry_apply_pair, fault_err, fault_ok, bind_tc_ok, fault_on, e]
  · exact (spec_ok _).2 ⟨H, .inl ⟨U, rfl, rfl⟩⟩
  refine spec_bind (others_spec W t (by omega) small) fun lists hL => ?_
  rw [H'.engine.plan]
  refine spec_bind (B.reads P).2.1 fun au hau => ?_
  unfold relay.firm.Relay.lists_loop
  have done : ∀ it it' y, nextOf it = ok (none, it') → relay.firm.Relay.lists_loop.body lists it y ⦃ r => r = .done y ⦄ := fun it it' y e => by
    simp only [relay.firm.Relay.lists_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  by_cases d : IsAudit P
  · simp only [hau.2 d, if_true, bind_tc_ok, d]
    refine spec_bind (index_loop _ (fun _ y => y = replies) (· = replies) _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi)
      fun it it' y e g => spec_mono (done it it' y e) fun _ z => ⟨y, z, g⟩) fun y hy => (spec_ok _).2 ⟨H', .inr ⟨rfl, by rw [hy, hR]⟩⟩
  · simp only [show au = false by simpa [d] using hau, Bool.false_eq_true, if_false, bind_tc_ok, d]
    have eL : Rust.owned lists.val = (List.range (allTargets P).length).map fun v => ((Rust.owned t.val).eraseIdx v).flatten := by
      rw [hL, Desk.others, owned_length, ht]
    refine spec_bind (extend_loop (fun y : Messages => Rust.owned y.val) _ _ _ (fun v => ((Rust.owned t.val).eraseIdx v).flatten)
      (by simpa [ranks] using congrArg List.length hR) hR ?_ done) fun y hy => (spec_ok _).2 ⟨H', .inr ⟨rfl, ?_⟩⟩
    · intro v it it' y R' hv e I z
      have lv : v.val < lists.val.length := by have := congrArg List.length eL; simp at this; omega
      have ly : v.val < y.val.length := by have := congrArg List.length I; simp at this; omega
      have eu := map_at _ eL v.val lv
      have lu := part_le small v.val (Rust.owned t.val).length
      rw [← erase_flat, ← eu, bytes_length, owned_length, ht] at lu
      have := append_spec W y v lists.val[v.val].deref I hv (z ▸ hb _) (by rw [deref_val]; omega) (f := fun y => ok (ControlFlow.cont (it', y)))
        (post := fun r : ControlFlow (Span × Messages) Messages => ∃ y, r = .cont (it', y) ∧ Rust.owned y.val = _) fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩
      rw [deref_val, eu] at this
      obtain ⟨_, e', -⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec lists v lv) |>.imp fun _ (q : _ ∧ _) => And.intro (q.2 ▸ q.1) trivial
      simp only [relay.firm.Relay.lists_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, e']
      exact this
    · rw [hy, ← hL, eL, ranks, List.zipWith_map, List.zipWith_self]

end Refine.SeedEngineFirm.Proof.Desk
