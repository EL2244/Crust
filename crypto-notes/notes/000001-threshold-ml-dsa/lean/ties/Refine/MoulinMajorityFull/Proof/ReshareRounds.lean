import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyOpenRunLands
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem echoRound_gen (hok : G.Ok) {H : Here G} (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsm : Small H.l.task)
    (htr : H.l.attempts = 0) (htt : H.l.task.attempts = 0) (hn0 : H.l.n ≠ 0) (w : String) (S' T' : List (Party G)) (x : Form)
    (hx : x.size ≤ 2 ^ 20) (hfl : H.l.task.rounds.getD H.l.n [] = [.echo w S' T' x])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ kept, FieldIs H.l.task H.l.n kept c (.echo w S' T' x)) (hxl : x.length ≤ 4)
    (hT : H.l.party ∈ T') (hT'nd : T'.Nodup) (hT'len : T'.length ≤ 256)
    {echo : Finset (Party G)} (hecho : ∀ j ∈ S', j ≠ H.l.party → j ∈ echo)
    (hkeys : H.l.party ∈ S' → ∀ j ∈ T', j ≠ H.l.party → (H.keys j).length = 64)
    {b : Message G} {lists : Bool} (hlists : lists = true → H.l.party ∈ S')
    (hcut : H.l.party ∈ S' → cut (Form.span x) (b.entry H.l.party) = b.entry H.l.party) {e : alloc.vec.Vec U8}
    (he : H.l.party ∈ S' → bytes e.val = MoulinMajority.pack x (b.entry H.l.party)) (htf : TradeFits fs H .committed .other)
    (hw : w ≠ "gv" := by decide) :
    LinkRoundK .committed fs (vecOne e) H b echo lists false .other := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.echo w S' T' x] := by rw [Coordinator.Again.fields_of htr, hfl]
  have hent : (Field.echo w S' T' x : MoulinMajority.Field G).entry H.l.task H.l.party = x := by simp [Field.entry]
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.echo w S' T' x][i]? = some f → i = 0 ∧ f = .echo w S' T' x := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hy : Yields X.toTables (H.entry b (.echo w S' T' x)) (MoulinMajority.pack x (b.entry H.l.party)) := by
    simp only [Here.entry, hent]
    exact gives_pure (X := X.toTables) _
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged .other).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged .other).entry b f)
        (bytes ((vecOne e).val[i]'(by simp [vecOne_val, hfs] at hi ⊢; omega)).val) := by
    intro i hi f hf hs
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    have hS : H.l.party ∈ S' := by simpa [Field.senders] using hs
    rw [staged_entry]
    simpa [vecOne_val, he hS] using hy
  have hfacts : EntryFacts H .other := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨⟨?_, ?_, ?_, ht, hnp, hsm⟩, htf⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hc false) .nil⟩
      (by simp [vecOne_val, hfs]) hsent hfacts ?_ ?_
      (named_plain (kept := false) (by rw [hf0, hF, hfs]; exact .cons (hc false) .nil) rfl (by rw [hf0, hF]; simp [hw.symm]))
    · intro i f hf hs _ _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      have hS : H.l.party ∈ S' := by simpa [Field.senders] using hs
      refine ⟨hn0, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      obtain ⟨hne, hj⟩ := (hT'nd.mem_erase_iff).1 hj
      exact hkeys hS j hj hne
    · intro cr i hi w' xf hf
      rw [hf0, hF] at hf
      obtain ⟨-, h⟩ := hone hf
      cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply
      rw [hf0, hF]
      simp [hT]
    · rw [hf0, hF]; simp [List.filter_cons, Tagged]
    · rw [hf0, hF]; simp only [List.filter_cons, List.filter_nil, Listed]; split <;> simp
    · intro f hf _ j hj hne
      rw [hf0, hF] at hf
      simp only [List.mem_singleton] at hf
      subst hf
      exact hecho j (by simpa [Field.senders] using hj) hne
    · refine listsPass_of X.toTables H _ _ _ _ _ fun hl _ => ⟨.echo w S' T' x, ?_, trivial, ?_⟩
      · have hS : H.l.party ∈ S' := hlists hl
        rw [hf0, hF]
        unfold firstListed
        refine find_map_fst (a := (Field.echo w S' T' x : MoulinMajority.Field G)) ?_ ?_
        · intro y hy
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hy
          obtain ⟨z, -, rfl⟩ := hy
          rfl
        · obtain ⟨k, hk, hkS⟩ := List.getElem_of_mem hS
          refine ⟨((Field.echo w S' T' x : MoulinMajority.Field G), some H.l.party), ?_, by simp⟩
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map]
          refine ⟨(some H.l.party, (x ++ [], 0)), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          refine ⟨k, by simp [Field.common, Field.senders]; omega, ?_⟩
          simp only [Field.common, Field.senders, List.getElem_zip]
          rw [List.getElem_append_left (by simpa using hk)]
          simp [hkS, Field.entry]
      · simp only [hent]
        exact hcut (hlists hl)
    · simp [htt]
  · have hall := allParties_length_le hok ht
    have hlen : ∀ c' ∈ fs.val, c'.entry.val.length = x.length ∧ c'.other_entry.val.length = x.length := by
      intro c' hc'
      rw [hfs, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hc false
      exact ⟨by simpa using h1.length_eq, h2.length_eq⟩
    have htag : tagCount H.l.task H.l.party (.echo w S' T' x) ≤ 256 := by
      simp only [tagCount, Field.targets]
      have := List.length_erase_le (l := T') (a := H.l.party)
      omega
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hF], ?_⟩
    · obtain ⟨h1, h2⟩ := hlen c' hc'
      rw [h1, h2]
      have : (allParties H.l.task).length * (x.length + x.length + 33) ≤ 256 * 41 := Nat.mul_le_mul hall (by omega)
      scalar_tac
    · rw [hf0, hF]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, staged_size]
      by_cases hS : H.l.party ∈ S'
      · have hsize : entrySize H.l H.l.party (.echo w S' T' x : MoulinMajority.Field G) = x.size := by
          have := entry_length X.toTables H b (.echo w S' T' x) (by simpa [Field.senders] using hS) (by simp) (by simp)
            (by simp) (by simp) hy
          rw [← this, Byte.pack_length]
        rw [if_pos (by simpa [Field.senders] using hS), hsize]
        scalar_tac
      · rw [if_neg (by simpa [Field.senders] using hS)]
        scalar_tac

structure ReshareAt (H : Here G) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i : Party G) (n : ℕ) : Prop where
  (task : H.l.task = .reshare S key ρ) (count : H.l.n = n) (attempts : H.l.attempts = 0) (bare : H.bare = false)
  (me : H.l.party = i) (party : H.l.party ∈ H.l.task.parties ∪ H.l.task.receivers)
  (keys : ∀ j ∈ allParties H.l.task, j ≠ H.l.party → (H.keys j).length = 64)
  (ok : H.l.task.Ok) (np : NewPoints H.l.task) (small : Small H.l.task)
  (seeds : H.seeds = []) (runs : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
  (part : (H.l.task.partners H.l.party).length ≤ 256)

omit X in
theorem ReshareAt.next {S : Finset (Party G)} {key : KeyInfo} {ρ n : ℕ} {i : Party G} {H H' : Here G} {sp : Bool}
    {y : Landing G} (hA : ReshareAt H S key ρ i n) (hf : HeadFrame H H' sp y) (tk : ℕ) (p : List (Broadcast G)) :
    ReshareAt { H' with l := { H'.l with taken := tk }, past := p } S key ρ i (n + 1) := by
  obtain ⟨a, b, c, d, m, e, f, g, h, i, sd, rn, pt⟩ := hA
  refine ⟨hf.t.trans a, by simp only; rw [hf.next, hf.n, b], hf.attempts.trans c, hf.bare.trans d, hf.party.trans m, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · show H'.l.party ∈ H'.l.task.parties ∪ H'.l.task.receivers; rw [hf.party, hf.t]; exact e
  · show ∀ j ∈ allParties H'.l.task, j ≠ H'.l.party → (H'.keys j).length = 64
    rw [hf.party, hf.t, hf.keys]; exact f
  · show H'.l.task.Ok; rw [hf.t]; exact g
  · show NewPoints H'.l.task; rw [hf.t]; exact h
  · show Small H'.l.task; rw [hf.t]; exact i
  · show H'.seeds = []; rw [hf.seeds]; exact sd
  · show ∀ j ∈ H'.l.task.partners H'.l.party, (H'.runs j).length = 64; rw [hf.t, hf.party, hf.runs]; exact rn
  · show (H'.l.task.partners H'.l.party).length ≤ 256; rw [hf.t, hf.party]; exact pt

theorem landsLate_reshare (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ n : ℕ} {i : Party G} {keep : OutputShares}
    {x : link.Link} {H : Here G} (hx : LinkRel .committed x H) (hA : ReshareAt H S key ρ i n) (h2 : 2 ≤ n)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (s : Outgoing G OutputShares)
    (hF : LinkRoundK .committed fs dt H (s.body keep) s.echo s.lists s.spread s.step) :
    LandsLate (partyRole X.K) keep (·.line) X.toTables (link.Link.Insts.Moulin_majority_fullPrepRunning.carry x fs dt) s H x.line
      (fun ld x' r l H' => LinkRel .committed x' H' ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ H'.report = H.report ∧
        ReshareAt H' S key ρ i (n + 1) ∧
        ∃ y H'', SendOut fs ld H'' y ∧ HeadFrame H H'' s.spread y ∧ r = y.r ∧ l = y.lst) := by
  obtain ⟨hl, hn, hb, hsl⟩ := hx
  obtain ⟨⟨hFl, hFo, hfit, ht, hnp, hs⟩, htf⟩ := hF
  have hh := Link.send_kept_spec hok hl hn ht hnp hs hFl hFo hfit htf hsl
  have hh' := meets_weaken hh (fun _ _ h => h) (R' := fun t x' v => ∃ ld y, t = .Ok ld ∧ v.1 = .done y ∧
      (LinkIs x' v.2 .committed ∧ ShortLine x'.line ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ SendOut fs ld v.2 y ∧
        HeadFrame H v.2 s.spread y) ∧
        2 ≤ y.n ∧ ¬ (y.n = 22 ∧ v.2.l.task matches .keygen _)) (by
    rintro t x' v ⟨hL, hS, ld, y, rfl, hv, hO, hf, -, hk⟩
    refine ⟨ld, y, rfl, hv, ⟨hL, hS, hk.passed, hk.keys, hO, hf⟩, by rw [hf.n, hA.count]; exact h2, ?_⟩
    rintro ⟨-, e⟩
    rw [hf.t, hA.task] at e
    simp at e)
  rw [show link.Link.Insts.Moulin_majority_fullPrepRunning.carry x fs dt = x.exchange fs dt from rfl]
  refine meets_weaken (landsLate_of_head (K := X.K) (Q' := fun ld x' H'' y => LinkIs x' H'' .committed ∧ ShortLine x'.line ∧
    x'.passed = x.passed ∧ x'.keys = x.keys ∧ SendOut fs ld H'' y ∧ HeadFrame H H'' s.spread y) keep s hh'
    fun _ _ _ _ q => by rw [q.2.2.2.2.2.t, hA.task]; rfl) (fun _ _ h => h) ?_
  rintro t x' v ⟨d, w, rfl, hv, y, H'', tk, ⟨hL, hS, hp, hkk, hO, hf⟩, hr, hl', e⟩
  refine ⟨d, w, rfl, hv, ⟨?_, ?_, hb.symm ▸ ?_, hS⟩, hp, hkk, ?_, ?_, y, H'', hO, hf, hr, hl'⟩
  · rw [e]; exact hL.taken_past tk _
  · rw [e]; show H''.l.n ≠ 0; rw [hf.next]; omega
  · rw [e]; exact hf.bare
  · rw [e]; exact hf.report
  · rw [e]; exact hA.next hf tk _

end Refine.MoulinMajorityFull
