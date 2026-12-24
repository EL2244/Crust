import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.BatchSpreadEcho
import Refine.MoulinMajorityFull.Proof.BatchSpreadRun
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateFit
import Refine.MoulinMajorityFull.Proof.PackedSumsList
open Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Spread
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {F : Type} {m : ℕ} [Fact m.Prime]

theorem symbolsRound_ok (hok : G.Ok) (hw : System.Platform.numBits = 64) {OpI : open.Opens F}
    {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} (hS : Sided OpI L h q') {s : Stage} {H₀ H : Here G}
    (hk : Kept H₀ H) (hn : H.l.n = H₀.l.n + 1) (hlive : H.l.live = H₀.l.live) (hs : s ≠ .shows)
    (hat : ¬ (H₀.l.task.attempts ≠ 0 ∧ H₀.l.runBelow.isLeft)) (ht : H₀.l.task.Ok) (hnp : NewPoints H₀.l.task) (hsm : Small H₀.l.task)
    (hnew : H₀.l.task.receiverList = []) (hk0 : H₀.l.task.slots = 0) (hseat : H₀.l.party ∈ H₀.l.task.parties)
    (hkeys : ∀ j ∈ H₀.l.task.partyList, j ≠ H₀.l.party → (H₀.keys j).length = 64)
    (hshow : (H₀.seeds.flatten ++ (H₀.l.task.partners H₀.l.party).flatMap H₀.runs).length ≤ Usize.max)
    {step : MoulinMajority.Step} (hgv : ∀ c, step ≠ .testValue c) {li : wire.Name} {cr : quorum.Quorum} (hcr : QuorumIs cr H₀.l.task) {count : Usize}
    (hcount : 0 < count.val) (hfew : count.val < 2 ^ 17)
    (hf2 : ∀ l₁ : Link G, l₁.task = H₀.l.task → l₁.attempts = H₀.l.attempts → l₁.start = H₀.l.start → l₁.live = (H₀.staged step).l.live →
      l₁.n = H₀.l.n + 1 → l₁.fields = [.echo (nameOf li) H₀.l.task.partyList H₀.l.task.partyList [(q', H₀.l.task.groups count.val)]])
    {own : ℕ → Vals} {sy : open.Symbols F} (hsy : sy.values.val.map L.val = halfRow h (own 0) (groupsN count.val H₀.l.task.f))
    (hgs : Goods L sy.values.val) {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hf : FormedSymbols OpI li cr count sy fs dt) :
    LinkRoundK s fs dt H (symbolsBody H₀.l.task H₀.l.party (nOf q' count.val) own) H₀.l.task.parties
      (decide (H₀.l.party ∈ H₀.l.task.parties)) false .other := by
  obtain ⟨u, fl, e, hv, hfo, he, hfs, hdt⟩ := hf
  set g := H₀.l.task.groups count.val with hgdef
  obtain ⟨bw, hB, hbw⟩ := hS.bits
  have hb64 : bw.val ≤ 64 := by rw [hbw]; unfold width; split <;> omega
  have hw44 : width q' ≤ 44 := by unfold width; split <;> omega
  have hcf : cr.f.val = H₀.l.task.f := hcr.f
  have hall := allParties_length_le hok ht
  have hl : H₀.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
  have hfo1 := f_lt_olds ht
  have big := Out.wide hw
  have hg : g ≤ count.val := by
    rw [hgdef]; unfold Task.groups ceilDiv
    exact Nat.div_le_of_le_mul (by rw [Nat.add_mul, one_mul]; have := Nat.le_mul_of_pos_right H₀.l.task.f hcount; omega)
  have hgN : groupsN count.val H₀.l.task.f = g := by rw [groupsN_eq_per]; rfl
  obtain ⟨u', hu', hu1, hu2, hu3⟩ := spec_imp_exists (open_symbol_form_spec OpI.fieldScalarInst L hB cr count
    (by rw [hcf, big]; omega))
  have : u' = u := by rw [← Option.some_inj]; simpa [hu'] using hv
  subst this
  have hvis : VecIs u' (q', g) := ⟨by rw [hu1, hcf, hgN], by rw [hu2, hbw], by rw [hu3, hS.modulus]⟩
  have hfield : fl.named.val = [] ∧ ∀ kept, FieldIs H.l.task H.l.n kept fl (.echo (nameOf li) H.l.task.partyList H.l.task.partyList [(q', g)]) := by
    obtain ⟨f', hf', h1, h2, -, h4, h5, h6, h7, h8⟩ := spec_imp_exists (field_of_spec (wire.Route.Echo li)
      (alloc.vec.Vec.from [u'] (by scalar_tac)))
    have : f' = fl := by rw [← Option.some_inj]; simpa [hf'] using hfo
    subst this
    refine ⟨h8, fun kept => ?_⟩
    have hvv : f'.entry.val = [u'] := by rw [h4]; rfl
    have hz := targetParties_zero (hk.t ▸ hk0 : H.l.task.slots = 0) .Old
    simp_all [FieldIs, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName]
  set v' : Vals := cat (ceilDiv (nOf q' count.val).1 (H₀.l.task.f + 1), ceilDiv (nOf q' count.val).2 (H₀.l.task.f + 1)) (own 0) 0
    with hv'
  have hp0 : ceilDiv 0 (H₀.l.task.f + 1) = 0 := by simp [ceilDiv]
  have hvk : ∀ k < g, (if q' then (v' k).2.val else (v' k).1.val) = (h.get (own 0 k)).val := by
    intro k hk
    rw [hS.val]
    cases q' <;> simp [hv', cat, nOf] at hk ⊢ <;> simp [hgdef, Task.groups] at hk <;> simp [hk]
  have hres : Bits.residues L sy.values.val = Bits.wordsOf q' g v' := by
    have e1 := congrArg (List.map ZMod.val) hsy
    simp only [List.map_map, halfRow, hgN] at e1
    unfold Bits.residues Bits.wordsOf
    rw [show (fun a => (L.val a).val) = ZMod.val ∘ L.val from rfl, e1]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp]
    exact (hvk k (List.mem_range.1 hk)).symm
  have hlsy : sy.values.val.length = g := by
    have := congrArg List.length hsy; simpa [halfRow, hgN] using this
  have hbytes : Rust.bytes e.val = MoulinMajority.pack [(q', g)] v' := by
    obtain ⟨r, hr, hr'⟩ := spec_imp_exists (open_entry_spec OpI L hB hb64 sy hgs (by
      rw [hlsy, big]; have := Nat.mul_le_mul (le_trans hg hfew.le) hb64; omega))
    have : r = e := by rw [← Option.some_inj]; simpa [hr] using he
    rw [← this, hr', hres, hbw, Bits.pack_one]
  have hcut : cut (Form.span [(q', g)]) v' = v' := by
    funext k
    cases q' <;> simp [hv', cat, cut, nOf, Form.span, span, hp0] <;> intro h1 h2 <;>
      simp [hgdef, Task.groups] at h1 <;> omega
  have eb : symbolsBody H₀.l.task H₀.l.party (nOf q' count.val) own =
      { entry := fun _ => if H₀.l.party ∈ H₀.l.task.parties then v' else 0 } := rfl
  rw [eb, ← hk.party, ← hk.t]
  have hx : Form.size [(q', g)] ≤ 2 ^ 20 := by
    have := Nat.mul_le_mul (le_trans hg hfew.le) hw44
    simp [Form.size]; omega
  have hfl : (H.staged .other).l.fields = [.echo (nameOf li) H.l.task.partyList H.l.task.partyList [(q', g)]] := by
    have hs0 : (H₀.staged step).l.live = H₀.l.live := by cases step <;> first | rfl | exact absurd rfl (hgv _)
    rw [hk.t]
    exact hf2 (H.staged .other).l hk.t hk.attempts hk.start (by rw [hs0, ← hlive]; rfl) hn
  refine echoRound_ok hok hw (by omega) hs (by rw [hk.t, hk.at']; exact hat) (hk.t ▸ ht)
    (hk.t ▸ hnp) (hk.t ▸ hsm) (hk.t ▸ hnew) (by rw [hk.party, hk.t]; exact hseat)
    (by rw [hk.t, hk.party, hk.keys]; exact hkeys) (by rw [hk.t, hk.party, hk.seeds, hk.runs]; exact hshow)
    (nameOf li) [(q', g)] hx hfl hfs hfield.2 (by simp) hcut hdt hbytes (by rw [hfield.1]; rfl)
end Spread
end Refine.MoulinMajorityFull
