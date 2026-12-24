import Refine.SeedEngineFirm.Proof.SearchOwner.Named
import Refine.SeedEngineFirm.Proof.SearchOwner.Link
import Refine.SeedEngineFirm.Proof.SearchOwner.Yields
import Refine.SeedEngineFirm.Proof.HonestSearch.Faithful
import Refine.SeedEngineFirm.Proof.Honest.Gap.Dealer
/-! # From the machines to the claims on owners -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok mem_moves)
open Refine.SeedEngineFirm.Proof.Bridge (unmasked op_unmasked opened)
variable {R S : Type} [CommRing R] {C : Dead R S} {I : field.Whole S} {P : Plan} {aes : Cipher} {b : Seen} {A : ℕ} {d : ℕ → Dying} {E : Desk} {T : Batch.Table}
  {H : ℕ → ℕ → Vec}

theorem getD_hom {U V : Type} [CommRing U] [CommRing V] (φ : U →+* V) (l : List U) (i : ℕ) : (l.map φ).getD i 0 = φ (l.getD i 0) := by
  rw [← map_zero φ, List.getD_map]
/-- Shared vectors of the link, seen in the ring of the search. -/
theorem shared_on (K : Known P C) {ring c s U f y V i} (hr : ring = .Bit ∨ ring = .K ∨ ring = .Residue ∨ ring = .Short) (hc : classOf ring = C.cls)
    (h : Honest.Shared P ring c s U f y V) (hi : i < c) :
    Batch.OnCurve C.point (C.slot P.terms s) U f (fun j => C.lane ring (y j) i) (C.lane ring V i) := by
  cases K <;> rcases hr with rfl | rfl | rfl | rfl <;> try cases hc
  · simp only [lane_ks]; exact h.2.2.2 i hi
  · simp only [lane_ks]; exact h.2.2.2 i hi
  · have := (h.2.2.2 i hi).map toF
    simp only [← getD_hom, readQ, slotQ, map_neg, map_natCast] at this
    simp only [Dead.lane, if_neg (show ¬ IsWhole .Residue from id)]
    exact this
  · have := (h.2.2.2 i hi).map (AdjoinRoot.of _ : Fs →+* P26)
    simp only [← getD_hom, readS, slotS, map_neg, map_natCast] at this
    simp only [Dead.lane, if_neg (show ¬ IsWhole .Short from id)]
    exact this
/-- The wires that a dealer knows. -/
theorem link_wire (G : FirmOk P) (sl : Honest.Slotted P) {c} (hc : c ∈ dealers P) {w} (hw : w ∈ nuWires c ++ listWire P c :: leafWires P c) :
    w < P.nodes.val.length ∧ ((node P w).ring = .Bit ∨ (node P w).ring = .K ∨ (node P w).ring = .Residue ∨ (node P w).ring = .Short) ∧
      maskOf P w = none ∧ (node P w).op ≠ .Given ∧ Knows P w c.owner.val := by
  have L := dealt_link G hc
  have D := L.dealers c hc
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 L.link.1
  have B := batch_of G (SeedEngineFirm.Proof.Safe.in_batch G hl)
  obtain ⟨n1, -, n2, n3, -⟩ := (B.flow.link l hl).2.2.2.2 c hc
  have kn : Knows P w c.owner.val := n3 w (by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto)
  have free {r} (s : StandsBy P w r) : maskOf P w = none := unmasked fun p hp a ha e => by
    obtain ⟨s1, s2⟩ := s.2.2.1 _ (Batch.Proof.Safe.step_mem hp)
    rcases mem_moves.1 ha with k | k
    exacts [s1 (by simp [k.2]) (by simp [k.1, e]), s2 a k.2.2 e]
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, G', a, e, -⟩ := n1 w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    refine ⟨s.1, ?_, free s, by rcases e with e | e <;> simp [e], kn⟩
    rw [(D.sums u hu).1.2.1, tieRing]; split <;> simp
  rcases List.mem_cons.1 hw with rfl | hw
  · obtain ⟨-, k, e, -⟩ := Honest.Gap.list_facts G.toFramed D
    exact ⟨k.1, .inr (.inl k.2.1), op_unmasked G (.inl e), by simp [e], kn⟩
  obtain ⟨_, k⟩ := Link.leaf_is L D hw
  refine ⟨k.1, .inl k.2.1, free (n2 w hw), fun e => ?_, kn⟩
  rcases sl.given w (List.mem_filter.2 ⟨List.mem_range.2 k.1, decide_eq_true e⟩) with o | ⟨u, hu, o⟩
  · simp [Knows, ((B.search.plain.2.2 w o).1 e).2] at kn
  · obtain ⟨r1, r2, r3, r4⟩ := (L.dealers u hu).rows
    simp only [List.mem_cons, List.not_mem_nil, or_false] at o
    have : (node P w).ring = .K := by
      rcases o with rfl | rfl | rfl | rfl
      exacts [r1.1.2.1, r2.1.2.1, r3.1.2.1, r4.1.2.1]
    cases k.2.1.symm.trans this
theorem rules_back {m len} (r : Rules { b with x := m } len) (e : m.publics = b.x.publics) : Rules b len :=
  ⟨r.plan, e ▸ r.values, by
    have := r.link
    simp only [Trace.drawn, linkWeigh, weightTape, coinTape, replyAt, e] at this ⊢
    exact this, r.reads⟩
theorem link_rows (M : Words64) {v : View R} (L : Laws C v.P I) {len x o log setup V c k} (r : Rules v.toSeen len) (s : Shown v.toSeen) (t : Tested C v)
    (sl : Honest.Slotted v.P) (G : Group C v A x o log setup) (hc : c ∈ dealers v.P) (D : Deals C v A x V c) (hk : k ∈ Slots.order v.t)
    (e : line v.P k ∈ Builder.dealerRows c) : ∀ i < (line v.P k).count.val, RowTrue C v A x k i := by
  have ring : (line v.P k).ring = .K := by
    simp only [Builder.dealerRows, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e <;> rw [e]
  have ht := (t.facts L r).test.2.1
  have cls : classOf .K = C.cls := by
    rcases List.mem_append.1 (show k ∈ nats v.t.small.val ++ nats v.t.whole.val by simpa [Slots.order, nats] using hk) with m | m
    · exact ring ▸ (L.narrow _ (ht.small k m).2.1).2
    · exact ring ▸ congrArg classOf (ht.whole k m).2.1
  have K := L.known
  clear L ht
  cases K
  · exact dealerTrue M v len A x o log setup V c r s sl G hc D k e
  all_goals cases cls

theorem sums_sent (Y : Yields aes b A d E T H) (K : Known b.P C) (hF : C.whole = .F) {j} (hj : j ∈ members A) (i carried) {a} (ha : a ∈ summed b.P)
    (sd : Sends (step b.P a.place.val) j) {n} (hn : n < (step b.P a.place.val).count.val) : Sent C (viewIn C (d j).b i) (ownIn C aes (d j) carried i)
      (fun r j => (E.log.getD r []).getD j []) a.place.val n (C.lane .Residue (H j a.place.val) n) := by
  cases K
  case f => exact Y.sums j hj i carried a ha sd n hn
  all_goals cases hF
theorem unnamed_on (M : Words64) {D : ℕ → Dead R S} (h : Stand aes b A d E T H) (Y : Yields aes b A d E T H)
    (fit : ∀ w < b.P.nodes.val.length, ∃ V, Fitted T b.P A w V ∧ ((node b.P w).op ≠ .Given → ∀ j ∈ members A, Knows b.P w j → T.values w = V))
    (own : OwnersOn D) (each : ∀ j ∈ members A, (d j).Ok ∧ Passes (D (deg (d j).b.P)) (d j) ∧ FaithfulOn D aes (d j) E)
    (L : ∀ (v : View R) len, Rules v.toSeen len → Tested (D (deg v.P)) v → Laws (D (deg v.P)) v.P I) : UnnamedOn D aes b A d E T H := by
  intro i hi ei carried v x o log duty board setup hs W w ok U answers V tr e
  let C := D (deg b.P)
  refine disjoint_left.2 fun j hV hj => ?_
  have eb {l} (hl : l ∈ members A) : (d l).b = { b with x := x l } := (h.each l hl).1
  have ev {l} (hl : l ∈ members A) : viewIn C (d l).b i = v.of x l := by rw [eb hl]; rfl
  obtain ⟨okj, pj, -⟩ := each j hj
  have r : Rules v.toSeen (d j).views.val.length := rules_back (eb hj ▸ okj.rules.1) (h.each j hj).2.1
  have sh : Shown v.toSeen := fun u hu => by
    have := (h.each j hj).2.2.2.2.1.2.2.2.2 u (by rw [← okj.seen.1, eb hj]; exact hu)
    rwa [(h.each j hj).2.1] at this
  have t : Tested C v := by
    have := pj i
    rw [eb hj] at this
    exact (this hi ei).1
  have La := L v _ r t
  obtain ⟨-, -, -, ll, sl, -⟩ := h.rules
  have fa {l} (hl : l ∈ members A) : Faithful C (v.of x l) (o l) log := by
    have := (each l hl).2.2 i
    simp only [show (d l).b.P = b.P by rw [eb hl]] at this
    exact ev hl ▸ this hi ei _ (ev hl ▸ (duty l hl).1)
  have J : Jointly C I v _ A x o log := ⟨M, La, r.facts sh, most_of (r.facts sh) h.most, fun l hl => ⟨(h.each l hl).2.1, (Y.each l hl).2.2.1, fa hl⟩⟩
  have G : Group C v A x o log setup := ⟨h.most, fun l hl => ⟨(h.each l hl).2.1, (Y.each l hl).2.2.1, hs l hl, fa hl⟩, by
    obtain ⟨β, k⟩ := Y.blinds C La.known i hi ei
    exact ⟨β, fun s a e => J.value ((k s a e).congr (fun l hl => by rw [eb hl]; rfl) rfl)⟩⟩
  have deals {c} (hc : c ∈ dealers b.P) (ow : c.owner.val ∈ members A) : Deals C v A x { T.mem with publics := b.x.publics } c :=
    ⟨⟨rfl, rfl⟩, fun w hw => by
      obtain ⟨lt, ring, un, op, kn⟩ := link_wire r.plan.1 sl hc hw
      obtain ⟨V, f, k⟩ := fit w lt
      obtain rfl := k op _ ow kn
      rw [Fitted, if_neg fun ⟨u, hu, e⟩ => op (e ▸ ((dealt_link r.plan.1 hu).dealers u hu).rows.2.2.2.2)] at f
      refine ⟨f.1, fun cls n hn => J.value ((shared_on La.known ring cls f hn).congr (fun l hl => ?_) rfl)⟩
      have th := (each l hl).1.rules.2 w (by rw [eb hl]; exact lt)
      rw [eb hl] at th
      simp only [show maskOf b.P w = none from un, Option.elim_none] at th
      rw [point_kept (v := v.of x l) th, ← (Y.each l hl).2.2.2 w th]
      rfl, Y.deals c hc ow⟩
  have := own v _ A x o log board setup r sh t ll sl G W w ok U answers V tr e j hj (mem_members.1 hV).2
  obtain ⟨-, ties, claims, hands⟩ := duty j hj
  have wt := ok.wait
  split at this <;> rename_i hw
  · simp only [hw] at wt
    refine this.2 ?_
    obtain c | ⟨c, hc, rfl, m⟩ := owned_line (batch_of r.plan.1 r.plan.2.1) ll this.1
    · exact claims _ this.1 c _ wt.2.2.2
    · exact link_rows M La r sh t sl G hc (deals hc hj) (List.mem_of_getElem? wt.2.2.1) m _ wt.2.2.2
  · refine this { T.mem with publics := b.x.publics } ⟨fun c hc e => deals hc (e ▸ hj), ties, fun hF a ha sd n hn => ?_⟩
    have := sums_sent (C := C) Y La.known hF hj i (carried j) ha sd hn
    rwa [ev hj, hands hF a ha sd n hn] at this
  · exact this
theorem unnamed (fit : WiresFit) (Y : ∀ {X : Ext} {aes b A d E T H}, Words64 → Aes X aes → Aligns X → Stand aes b A d E T H → GivenFit T b.P A →
    Yields aes b A d E T H) : Unnamed := fun M X aes a al b A d E T H h g => by
  have y := Y M a al h g
  obtain ⟨O, J, u, ho⟩ := h.outer
  obtain ⟨r1, r2, r3, -⟩ := h.rules
  have one {j} (hj : j ∈ members A) := by
    obtain ⟨eb, -, k, ow, s, -⟩ := h.each j hj
    obtain ⟨g, f, -⟩ := y.each j hj
    exact And.intro (opened M X aes a al _ g.reached k s ow) (SeedEngineFirm.Proof.faithfully_holds M X aes a al _ E O J u g k f ow
      (by rw [eb]; exact ho) (by rw [eb]; exact r1) (by rw [eb]; exact r2) (by rw [eb]; exact r3))
  obtain ⟨o1, o2, o3, o4⟩ := ownersSpared M
  have f := fit M X aes a al b A d E T H h g
  exact ⟨unnamed_on M h y f o1 (fun _ hj => ⟨(one hj).1.1, (one hj).1.2.1, (one hj).2.1⟩) fun _ _ h _ => lawsK M h.valid,
    unnamed_on M h y f o2 (fun _ hj => ⟨(one hj).1.1, (one hj).1.2.2.1, (one hj).2.2.1⟩) fun _ _ h _ => lawsF M h.valid,
    unnamed_on M h y f o3 (fun _ hj => ⟨(one hj).1.1, (one hj).1.2.2.2.1, (one hj).2.2.2.1⟩) fun _ _ h _ => lawsP M h.valid,
    unnamed_on M h y f o4 (fun _ hj => ⟨(one hj).1.1, (one hj).1.2.2.2.2, (one hj).2.2.2.2⟩) fun _ _ h t => lawsL M h.valid (h.test t)⟩

end Refine.SeedEngineFirm.Dispute.Owner
