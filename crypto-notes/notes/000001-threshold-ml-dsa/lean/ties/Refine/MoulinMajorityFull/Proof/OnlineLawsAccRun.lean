import Refine.MoulinMajorityFull.Proof.BatchSpreadFrame
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateList
import Refine.MoulinMajorityFull.Proof.LinkRunning
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def ARel (H₀ : Here G) (x : link.Link) (H : Here G) : Prop := LinkRel .committed x H ∧ Kept H₀ H ∧ H₀.l.n ≤ H.l.n

def ARound (F : List (MoulinMajority.Field G)) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) (H : Here G)
    (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop :=
  LinkRoundK .committed fs dt H b echo lists spread step ∧ spread = false ∧ (H.staged step).l.fields = F

def AOut (H₀ : Here G) (F : List (MoulinMajority.Field G)) (fs : alloc.vec.Vec wire.Field) (ld : link.received.Received) (H' : Here G)
    (y : Landing G) : Prop :=
  SendOut fs ld H' y ∧ ∃ H, HeadFrame H H' false y ∧ Kept H₀ H ∧ ({ H'.l with n := y.n } : Link G).fields = F

theorem acc_running (gok : G.Ok) (H₀ : Here G) (F : List (MoulinMajority.Field G)) :
    RunningCore X.toTables link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (ARel H₀) (fun H => H.l.sid)
      (fun H => H.l.task) true (ARound F) (AOut H₀ F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    intro x H fs dt b echo lists spread step ⟨⟨hx, hn, hb, hsl⟩, hk, hle⟩ ⟨⟨⟨hF, hok, hfit, ht, hnp, hs⟩, htf⟩, hsp, hfl⟩
    subst hsp
    refine meets_weaken (Link.send_kept_spec gok hx hn ht hnp hs hF hok hfit htf hsl) (fun _ _ h => h) ?_
    rintro t x' ⟨v, H'⟩ ⟨hx', hsl', ld, y, rfl, hv, hout, hfr, -, hkk⟩
    refine ⟨⟨⟨hx', by rw [hfr.next]; omega, hfr.bare.trans hb, hsl'⟩,
      Kept.trans hk ⟨hfr.t, hfr.party, hfr.attempts, hfr.start, hfr.sid hn, hfr.bare, hfr.keys, hfr.runs, hfr.seeds, hkk.at'⟩,
      by rw [hfr.next, hfr.n]; omega⟩, ld, y, rfl, hv, hout, H, hfr, hk, hkk.fields.trans hfl⟩
  ·
    intro x H c o ⟨⟨hx, hn, hb, hsl⟩, hk, hle⟩ hc
    obtain ⟨r, hr, h1, h2⟩ := spec_imp_exists (link.Link.note_spec x c hc o)
    refine ⟨r.2, ?_, ?_, ?_⟩
    · show link.Link.note x c o = _
      rw [hr, ← h1]
    · rw [h2]
      exact ⟨⟨⟨hx.group, hx.place, hx.keys, hx.sid, hx.digest, hx.round, hx.runs, hx.erased, hx.early, hx.seeds, hx.mode,
        hx.showing⟩, hn, hb, hsl⟩, hk, hle⟩
    · rw [h2]
  · rintro x H ⟨⟨hx, hn, -, -⟩, -, -⟩
    exact ⟨x.rid, rfl, hx.sid hn⟩
  · rintro x H ⟨⟨hx, -, -, -⟩, -, -⟩
    exact ⟨x.quorum, rfl, hx.group⟩
  · intro x H _
    exact ⟨some x, rfl, rfl⟩

omit X in
theorem acc_quiet (K : Kem) (H₀ : Here G) (y : Landing G) (H : Here G) (h2 : 2 ≤ y.n)
    (hw : ¬ (y.n = 22 ∧ H.l.task matches .keygen _)) : (partyRole K).Quiet (ARel H₀) y H := by
  refine ⟨_, party_quiet K y H h2 hw, fun x ⟨⟨hL, hn, hb, hs⟩, hk, hle⟩ => ⟨⟨?_, hn, hb, hs⟩, ?_, hle⟩⟩
  · exact ⟨hL.group, hL.place, hL.keys, hL.sid, hL.digest, hL.round, hL.runs, hL.erased, hL.early, hL.seeds, hL.mode,
      hL.showing⟩
  · exact ⟨hk.t, hk.party, hk.attempts, hk.start, hk.sid, hk.bare, hk.keys, hk.runs, hk.seeds, hk.at'⟩

omit X in
theorem spec_at {α : Type} {c : Result α} {a : α} {P : α → Prop} (e : c = ok a) (h : c ⦃ x => P x ⦄) : P a := by
  rw [e] at h; exact (spec_ok _).1 h

theorem formed_echo {F : Type} {m : ℕ} [Fact m.Prime] {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m}
    {q' : Bool} (hS : Coordinator.Sided OpI L h q') {nm : wire.Name} {more : alloc.vec.Vec U8} (hmore : nameOf nm ≠ "gv" → more.val = []) {count : Usize} {points : secret.Secret (alloc.vec.Vec F)}
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (hf : FormedAfter OpI nm more count points fs dt)
    (v : Vals) (hpts : Goods L points.val) (hval : points.val.map L.val = halfRow h v count.val)
    (hfp : points.val.length * 64 ≤ Usize.max) :
    ∃ c e, fs.val = [c] ∧ dt.val = [e] ∧ c.named = more ∧
      (∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 → FieldIs t n kept c (.echo (nameOf nm) t.partyList t.partyList [(q', count.val)])) ∧
      Rust.bytes e.val = MoulinMajority.pack [(q', count.val)] v := by
  obtain ⟨u, c, e, hu, hc, he, hfs, hdt⟩ := hf
  obtain ⟨b, hB, hbw⟩ := hS.bits
  have hb64 : b.val ≤ 64 := by rw [hbw]; unfold width; split <;> omega
  have hd : (alloc.vec.Vec.deref points).val = points.val := by simp [alloc.vec.Vec.deref]
  have hvu : VecIs u (q', count.val) := spec_at (P := fun u => VecIs u (q', count.val)) hu (Coordinator.AtRunState'.vector_of hS count)
  obtain ⟨k, nm', _, e1, e2, fr, hto, -⟩ := spec_at hc (field_of_spec (wire.Route.Echo nm) _)
  have hw := spec_at he (Bits.write_values_spec L hB hb64 (alloc.vec.Vec.deref points) (by rw [hd]; exact hpts)
    (by rw [hd]; exact le_trans (Nat.mul_le_mul_left _ hb64) hfp))
  refine ⟨_, e, hfs, hdt, rfl, fun t n kept hk => ⟨by simp only [fr]; rfl, fun _ => by simp [fr, hto, routeFrom, routeTo], ?_⟩, ?_⟩
  · refine ⟨by simp only [k]; rfl, by simp only [nm']; rfl, ?_, ?_, by simp only [hto, targetParties_zero hk]; rfl, hmore⟩
    · show List.Forall₂ VecIs c.entry.val [(q', count.val)]
      rw [e1]; exact .cons hvu .nil
    · show List.Forall₂ VecIs c.other_entry.val [(q', count.val)]
      rw [e2]; exact .cons hvu .nil
  · rw [hw, Bits.pack_one, ← hbw, hd]
    congr 1
    have hl : points.val.length = count.val := by simpa [halfRow] using congrArg List.length hval
    refine List.ext_getElem (by simp [Bits.residues, hl]) fun i h1 h2 => ?_
    have hi : i < points.val.length := by simpa [Bits.residues] using h1
    have := congrArg (fun l => l[i]?) hval
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, halfRow, List.getElem?_range (hl ▸ hi),
      Option.map_some, Option.some.injEq] at this
    simp only [Bits.residues, List.getElem_map, Bits.wordsOf, List.getElem_range, this, hS.val]

end Refine.MoulinMajorityFull.Online
