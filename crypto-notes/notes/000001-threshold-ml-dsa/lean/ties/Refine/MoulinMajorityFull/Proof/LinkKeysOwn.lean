import Refine.MoulinMajorityFull.Proof.LinkKeysLoop
open MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem partnersOf_placeParty {t : MoulinMajority.Task G} (ht : t.Ok) {p : ℕ} (hp : p < (allParties t).length) (d : Party G) :
    (partnersOf t p).map (fun q => placeParty t q d) = t.partners (allParties t)[p] := by
  have e := congrArg (List.map (fun o => Option.getD o d)) (partnersOf_parties ht hp)
  simp only [List.map_map] at e
  rw [show (fun o => Option.getD o d) ∘ some = id from rfl, List.map_id] at e
  rw [← e]
  apply List.map_congr_left
  intro q _
  simp [placeParty, List.getD_eq_getElem?_getD]
omit X in
theorem partnersOf_length_le (t : MoulinMajority.Task G) (p : ℕ) : (partnersOf t p).length ≤ (allParties t).length := by
  unfold partnersOf
  have := placesOf_le_length t (if p < dealersEnd t ∨ t.slots ≠ 0 then quorum.Side.All else .Dealers)
  exact List.length_erase_le.trans (by simp only [List.length_range']; omega)

omit X in
theorem own_loop_spec {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (hr : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (partners : alloc.vec.Vec Usize) (hp : nats partners.val = partnersOf H.l.task x.place.val)
    (keys : secret.Secret (alloc.vec.Vec U8)) (k : Usize) (hk : k.val ≤ (partnersOf H.l.task x.place.val).length)
    (hinv : bytes keys.val = (((partnersOf H.l.task x.place.val).take k.val).map fun q => H.runs (placeParty H.l.task q H.l.party)).flatten) :
    link.Link.own_run_keys_loop x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed x.deals
      keys partners k ⦃ r => bytes r.val = ((partnersOf H.l.task x.place.val).map fun q => H.runs (placeParty H.l.task q H.l.party)).flatten ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hplen : partners.val.length = (partnersOf H.l.task x.place.val).length := by
    have := congrArg List.length hp; simp only [nats, List.length_map] at this; exact this
  have hN := allParties_length_le f.ok f.task
  have hbig := Code.usize_big
  have hPN := partnersOf_length_le H.l.task x.place.val
  have h64 : ∀ q ∈ partnersOf H.l.task x.place.val, (H.runs (placeParty H.l.task q H.l.party)).length = 64 := by
    intro q hq
    have e := partnersOf_placeParty f.task hpl H.l.party
    rw [hseat] at e
    apply hr
    rw [← e]
    exact List.mem_map_of_mem hq
  unfold link.Link.own_run_keys_loop
  refine loop.spec_decr_nat (fun y => (partnersOf H.l.task x.place.val).length - y.2.val)
    (fun y => y.2.val ≤ (partnersOf H.l.task x.place.val).length ∧
      bytes y.1.val = (((partnersOf H.l.task x.place.val).take y.2.val).map fun q => H.runs (placeParty H.l.task q H.l.party)).flatten)
    _ _ _ ?_ ⟨hk, hinv⟩
  rintro ⟨ks, kk⟩ ⟨a1, a2⟩
  unfold link.Link.own_run_keys_loop.body
  dsimp only at *
  split
  · rename_i lt
    have lt' : kk.val < (partnersOf H.l.task x.place.val).length := by scalar_tac
    obtain ⟨hoN, hoP, hoS⟩ := keys_partnersOf_at f.task hpl lt'
    step as ⟨other, ho1⟩
    have hov : other.val = (partnersOf H.l.task x.place.val)[kk.val] := by
      have := congrArg (·[kk.val]?) hp
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (by omega : kk.val < partners.val.length),
        List.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq] at this
      rw [ho1]; exact this
    have erec : link.Link.mk x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed x.deals = x := rfl
    rw [erec]
    have hoN' : other.val < (allParties H.l.task).length := by rw [hov]; exact hoN
    have hj : (allParties H.l.task)[other.val] ∈ H.l.task.partners H.l.party := by
      rw [← hseat]; simp only [hov]; exact hoS
    step with link.Link.run_key_spec f hx hl hn other (partyOfPlace_get hoN') hj (hr _ hj) as ⟨s2, hs2⟩
    have hl2 : s2.val.length = 64 := by
      have := congrArg List.length hs2; simp only [bytes, List.length_map] at this; rw [this, hr _ hj]
    have hkl : ks.val.length = 64 * kk.val := by
      have := congrArg List.length a2
      simp only [bytes, List.length_map] at this
      rw [this, seeds_flatten_length _ (by
        intro y hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact h64 q (List.mem_of_mem_take hq)), List.length_map, List.length_take]
      omega
    step with Code.secret_extend_spec ks s2 (by rw [hkl, hl2]; omega) as ⟨ks', hks'⟩
    step as ⟨k1, hk1⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [hks', hk1, List.take_succ_eq_append_getElem lt']
    simp only [bytes, List.map_append] at a2 hs2 ⊢
    rw [a2, hs2]
    simp [← hov, placeParty_eq _ hoN']
  · rename_i ge
    have e : kk.val = (partnersOf H.l.task x.place.val).length := by scalar_tac
    simp only [spec_ok]
    rw [a2, e, List.take_length]

omit X in
theorem own_main {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (hr : s ≠ .committed → x.run_keys.val ≠ [] → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) :
    x.own_run_keys ⦃ r => bytes r.val = if s = .committed then [] else (H.l.task.partners H.l.party).flatMap H.runs ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hc := hx.group
  unfold link.Link.own_run_keys
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i e
    have hnil : x.run_keys.val = [] := by simpa using e
    simp only [spec_ok]
    split_ifs with hs
    · rfl
    · rw [show bytes (alloc.vec.Vec.new U8).val = [] from rfl]
      symm
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      have e2 := partnersOf_placeParty f.task hpl H.l.party
      rw [hseat] at e2
      rw [← e2] at hj
      obtain ⟨q, hqP, rfl⟩ := List.mem_map.1 hj
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hqP
      obtain ⟨hoN, -, hoS⟩ := keys_partnersOf_at f.task hpl hk
      rw [placeParty_eq _ hoN]
      have := hx.runs hs hn _ _ (partyOfPlace_get hoN) (by rw [← hseat]; exact hoS)
      rw [← this, hnil]; simp [blockAt, bytes]
  · rename_i e
    have hne : x.run_keys.val ≠ [] := by simpa using e
    have hs : s ≠ .committed := fun c => hne (hx.erased c).1
    step with quorum_partners_spec hc f.small x.place as ⟨ps, hps⟩
    step with own_loop_spec f hx hs hn (hr hs hne) ps hps (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp [bytes]) as ⟨r, hr'⟩
    have e2 := partnersOf_placeParty f.task hpl H.l.party
    rw [hseat] at e2
    rw [hr', if_neg hs, List.flatMap_def, ← e2, List.map_map]
    rfl
end Refine.MoulinMajorityFull
