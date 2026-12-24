import Refine.FrazilRobust.Proof.Safe.Party.Runs.Batch
import Refine.FrazilRobust.Proof.Safe.Party.Runs.Search
import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeOpened
import Refine.FrazilRobust.Proof.Safe.Served.Basic
/-! # A dead batch opens, and its calls return -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Work
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open frazil.key (Share)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch (deg node shown preparers IsWire IsShown)
open Refine.SeedEngineFirm (Member IsCrew FirmOk deadK deadF deadP deadL)
open Refine.SeedEngineFirm.Proof.Safe (Mems now_eq)
open Refine.SeedEngineFirm.Dispute (Dying IsDead HoldsAll Carries)
open Refine.RobustRuns (On)
open Refine.FrazilRobust.Proof.Parts (source_sizes in_its_slot slot_lt)
open Refine.SeedEngineFirm.Dispute (At Seen IsOuter IsHeld Rules Owed sworn)
open Refine.SeedEngineFirm (Dead classOf ringsOf)
open seed_engine.program (Plan)
variable {b : Bench} {u : ℕ} {r : Run} {x : Member} {L : Layout}

/-- What lane i of wire w reads, where the wire has this lane. -/
def readsIn (G : Plan) (A : dead.Aid) (w i : ℕ) : List (At × ℕ) × ℕ := if i < (node G w).count.val then Served.readsOf A w i else ([], 0)
section
variable {t s G g} (B : BatchPlan t s L G) (sh : Shaped s L) (hp : Robust g.profile) (hs : IsSource g s) {n h} (R : Replied s L n h) {A : dead.Aid}
  (a : IsAid h s L A) {v : Seen} (e : v.P = G) (er : v.reads = readsIn G A) {S T : Type} [CommRing S] {C : Dead S T}
include B sh hp hs R a e er
theorem carried_of {k} (c : Carries C v k) : C.cls = 3 ∧ k < 2 ^ 32 := by
  obtain ⟨w, i, cls, z, m, q⟩ := c
  obtain ⟨a1, a2, a3⟩ := Served.aid_facts B sh hp hs R a
  rw [er, readsIn] at m
  split at m
  swap; · cases m
  rename_i hi
  have lt : w < G.nodes.val.length := by
    by_contra c
    rw [node, List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 c)] at hi
    exact Nat.not_lt_zero _ hi
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
  obtain ⟨o, mo, my⟩ := List.mem_flatMap.1 my
  obtain ⟨mo, f⟩ := List.mem_filter.1 mo
  have mo := List.mem_zipIdx_iff_getElem?.1 mo
  obtain ⟨-, c, c5, z, -⟩ := a3 _ (List.mem_of_getElem? mo)
  rw [(of_decide_eq_true f).1, Batch.word_val (lt.trans B.ok.1.lengths.1)] at z
  refine ⟨by rw [← cls, e, z.2.1]; rfl, ?_⟩
  rcases List.mem_append.1 my with my | my
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 my; cases q
  obtain rfl := List.mem_singleton.1 my
  cases q
  have := (List.getElem?_eq_some_iff.1 mo).1
  rw [z.2.2] at hi
  rw [Batch.word_val (n := i) (by omega), Batch.word_val (by nlinarith)]; nlinarith
theorem carries_kit (c : C.cls = 3) {k} (hk : k < s.order.kits.val) : Carries C v k := by
  obtain ⟨s1, -, s3, -, s5⟩ := source_sizes hp hs
  obtain ⟨-, -, a3⟩ := Served.aid_facts B sh hp hs R a
  have len : A.covered.val.length = L.kits.val.length := by simpa using congrArg List.length a.2
  have lt : k % s.slots.val < L.kits.val.length := sh.slots.2 ▸ slot_lt s1 hk
  have q := List.getElem_of_eq a.2 (i := k % s.slots.val) (by simpa [len] using lt)
  simp only [List.getElem_map, Prod.mk.injEq] at q
  have w := (B.kits (_, _) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))).1.1
  have := Nat.div_le_self k s.slots.val
  refine ⟨_, k / s.slots.val, by rw [e, w.2.1, c]; rfl, (.carried k, 2 ^ 32 - 1), ?_, rfl⟩
  rw [er, readsIn, if_pos (w.2.2 ▸ in_its_slot s1 hk)]
  refine List.mem_map.2 ⟨(.Carried (word (A.slots.val * (word (k / s.slots.val)).val + k % s.slots.val)), 2 ^ 32 - 1), List.mem_flatMap.2
    ⟨(A.covered.val[k % s.slots.val]'(len ▸ lt), _), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _), decide_eq_true
      ⟨by rw [Batch.word_self]; exact q.1, List.ne_nil_of_length_pos (by rw [(a3 _ (List.getElem_mem _)).1]; omega)⟩⟩, by simp⟩, ?_⟩
  rw [a.1, Batch.word_val (n := k / _) (by omega), Nat.div_add_mod, SeedEngineFirm.Dispute.atOf, Batch.word_val (by omega)]
theorem holds_all (W : Words64) (kits) {d : Dying} (ed : d.b = v) : HoldsAll d dead.Own.Insts.Seed_engineFirmDisputeHeld ⟨A, kits⟩
    ⟨fun _ => none, fun _ => none, fun _ => none, fun n => kits.val.val[n]?.map fun k => (deadL (deg G)).ofCoords ((nats k.scaled.val).map (· % 2 ^ 22))⟩ := by
  obtain ⟨a1, a2, a3⟩ := Served.aid_facts B sh hp hs R a
  have no {S T : Type} [CommRing S] {C : Dead S T} (c : C.cls ≠ 3) (y) : IsHeld C v dead.Own.Insts.Seed_engineFirmDisputeHeld ⟨A, kits⟩ y :=
    fun _ k => absurd (carried_of B sh hp hs R a e er k).1 c
  unfold HoldsAll
  rw [ed, e]
  refine ⟨fun w i k hi g z => spec_mono ((Served.outer_of B sh hp hs R a W (b := { v with reads := Served.readsOf A }) e rfl).1 w i k hi g z) ?_,
    no (by show (0 : ℕ) ≠ 3; decide) _, no (by decide) _, no (by decide) _, fun k c => ?_⟩
  · rintro ⟨_, _⟩ q
    rw [er, readsIn, if_pos (e ▸ hi)]; exact q
  have few := B.ok.1.lengths.1
  rw [if_pos (by rfl)]
  refine spec_mono ((cuts_holds W A (word G.nodes.val.length) k (by omega) (carried_of B sh hp hs R a e er c).2 (by omega) fun y m => ?_).2 kits).2.2
    fun o q => by rw [← Function.comp_def, ← Option.map_map, q, Option.map_map]; rfl
  obtain ⟨l, _, -, w, -⟩ := a3 y m
  exact ⟨by omega, fun q => absurd w.1 (by rw [q, Batch.word_val few]; omega)⟩
end

variable [X : Ext] {aes : Cipher} (O : Outside aes) (hu : u < 2 ^ 62) (Li : Live b.holder u)
include O hu Li
theorem killed_goes (F : FitBench b) (B : Busy aes b.holder.share b.holder.keys b.work u) : Goes killed b fun _ t => t = b ∨ ∃ r own,
    t = { b with work := { b.work with stage := .Dead r own, nonces := vec [], kits := ⟨vec []⟩ } } ∧ InDead aes b.holder.keys b.work.source r own u := by
  have W := O.1.words
  refine .get ?_
  split
  swap; · exact .pure (.inl rfl)
  rename_i r L e
  have st := F.stage
  unfold Busy at B
  rw [e] at B st
  obtain ⟨x, h⟩ := B
  have P := h.plan
  refine phase_then O h.on (ite (fun n => ⟨_, rfl, .inr ⟨_, _, rfl, ⟨x, _, [], sliceOf (vec []), x.plan, x.mem, [], fun _ => [], fun _ _ => ([], 0), none⟩, L,
    ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, rfl, h.on.acts, rfl, P, fun a m => ?_, fun s => by simpa [h.crew.2] using s.1⟩⟩)
    fun _ => .inside .test (fun _ ⟨n, _⟩ => ?_) fun _ => .inl rfl)
  · have := h.on.acts.firm.2
    rw [h.crew.2, show r.dead = some a from m] at this
    cases this
  obtain ⟨dn, M⟩ := h.whole (.inr n)
  have all : ∀ u < x.plan.publics.val.length, (x.mem.publics u).There := fun _ => h.on.last (dn ▸ M)
  have R := (Served.replied_of (shows h.on) P all).1
  have hA : IsAid _ _ L (epsilon (IsAid (heardIn r.store.publics) b.work.source L)) := epsilon_spec ((spec_imp_exists (((describes_holds W _ _ r _ _ _ _
    (hearing_holds.1 r) (robust Li) F.source.1 0#usize).1 L st.1).2.2 R)).imp fun _ k => k.2)
  generalize epsilon (IsAid _ b.work.source L) = A at hA ⊢
  have re := Member.Reached.openBatch x h.on.reached
  refine demands R (asks (SeedEngineFirm.Proof.opening W r x h.on.ok h.on.acts) fun ⟨o, r'⟩ ⟨m, R', k⟩ => ?_)
  rw [Member.openBatch, if_pos ⟨P.ok.2.1, .inr n⟩] at m R' re
  dsimp only at m R' k re ⊢
  cases o
  swap; · exact m.elim
  obtain ⟨dd, e1, e2, e3, e4, e5, e6⟩ := k rfl
  obtain ⟨s, -, S⟩ := R'.firm.1
  have ev : s.views.deref.val.map (bytes ·.val) = x.views := by simpa using S.logs.1
  let y : Member := { x with phase := .Dead, tally := none, works := [], key := Member.noKey, mem.values := fun _ => .none, asked := some 0 }
  let d : Dying := ⟨y, b.holder.keys, bytes b.holder.share.group.kid.val, s.views.deref,
    x.plan, y.mem, x.rid, SeedEngineFirm.Slots.view s.views.deref, readsIn x.plan A, none⟩
  have o : Owed d := ⟨⟨rfl, rfl, rfl, ev, fun _ _ => rfl, (if_neg (by simp [d, P.ok.2.2.2.2])).symm⟩, h.crew.1,
    ⟨P.sizes.1, by simp [d, P.ok.2.2.2.2]⟩, P.bits.2, fun l m u k => h.on.values ((h.on.ok.size.2.2.2.lines l m).2.2 u k), fun w a i c g z => by
      show (readsIn ..).1.length < _ ∧ ∀ a ∈ (_, (readsIn ..).2) :: (readsIn ..).1, _
      rw [readsIn, if_pos c]
      exact (Served.outer_of P st.1 (robust Li) F.source.1 R hA W (b := { d.b with reads := Served.readsOf A }) rfl rfl).2 w a i c g z⟩
  have len : s.views.deref.val.length = x.done + 1 := by rw [← h.on.acts.logs.1, ← ev, List.length_map]
  have rules : Rules d.b s.views.deref.val.length := ⟨⟨h.on.ok, P.ok.2.1, by rw [len, dn]; exact Nat.le_succ _, P.sizes.1⟩, o.values,
    by simp [d, P.ok.2.2.2.2], o.reads⟩
  have hold := holds_all P st.1 (robust Li) F.source.1 R hA (v := d.b) rfl rfl W b.work.kits (d := d) rfl
  refine ⟨_, rfl, .inr ⟨_, _, rfl, d, L, _, rfl, R', rfl, P, fun a m => ?_, fun S =>
    let k := SeedEngineFirm.Proof.Bridge.opened W _ aes O.1.cipher O.2.1 d re (either Li) S o
    ⟨⟨k.1, hold, k.2⟩, fun _ => carries_kit P st.1 (robust Li) F.source.1 R hA (v := d.b) rfl rfl rfl⟩⟩⟩
  · obtain rfl : dd = a := Option.some.inj (e1.symm.trans m)
    have := ((SeedEngineFirm.Proof.responds_holds _ aes O.1.cipher W).2.2 ⟨r'.plan, r'.store, r'.rid, s.views.deref, r'.without⟩ d.b
      ⟨R'.fixed.1, R'.fixed.2.2.2.1, fun _ _ => rfl, R'.store.publics⟩ rules all).1
    rw [show d.b.P = r.plan from h.on.plan.symm, e2] at this
    have z := R'.firm.2
    rw [e1] at z
    refine ⟨⟨(spec_ok dd.cache).1 this, ?_, ?_, ?_, ?_⟩, by simp at z; omega⟩ <;> intro _ m <;> simp [*] at m
theorem claim_spec {s own} (h : InDead aes b.holder.keys s r own u) (kid) (v : Slice U8) :
    seed_engine.run.dead.Run.claim dead.Own.Insts.Seed_engineFirmDisputeHeld r b.holder.keys (b.holder.signer, kid) own v ⦃ z =>
      Live { b.holder with signer := z.2.2 } (u + 512) ∧ InDead aes b.holder.keys s z.2.1 own (u + 512) ∧ ∀ a, z.1 = .Ok a → a.val.length < 2 ^ 50 ⦄ := by
  have W := O.1.words
  obtain ⟨d, L, y, ek, R, ep, P, dead, S⟩ := h
  obtain ⟨p, sp, po, pu, pm⟩ := Li.signer
  have same : Live b.holder (u + 512) ∧ InDead aes b.holder.keys s r own (u + 512) :=
    ⟨Li.mono (by omega), d, L, y, ek, R, ep, P, fun a m => ⟨(dead a m).1, (dead a m).2.trans (by omega)⟩, S⟩
  rw [← ek]
  refine spec_mono (SeedEngineFirm.Proof.claiming_holds _ aes O.1.cipher W d r _ _ own y _ p kid v R (fun a m => ⟨(dead a m).1, by have := (dead a m).2; omega⟩)
    sp ep (ep ▸ P.ok.1) (fun s => (S s).1) fun _ _ _ _ => let ⟨n, sig, _, g⟩ := po _ p.uses (by omega); ⟨n, sig, g⟩) fun ⟨o, r', s'⟩ k => ?_
  rw [ek]
  dsimp only [uncurry'] at k ⊢
  split at k
  · obtain ⟨rfl, rfl, rfl⟩ := k; exact ⟨same.1, same.2, nofun⟩
  split at k
  swap; · obtain ⟨rfl, rfl, rfl⟩ := k; exact ⟨same.1, same.2, nofun⟩
  rename_i q _ c
  obtain ⟨R', dead', k⟩ := k
  obtain ⟨⟨ok, -, ps⟩, -⟩ := S c.1
  have next : InDead aes b.holder.keys s r' own (u + 512) := by
    refine ⟨d.ask (d.x.asked.map (· + 1)), L, y, ek, R', ep, P, fun a m => ⟨dead' a m, ?_⟩, fun _ => ⟨⟨ok.ask _, (S c.1).1.2⟩, (S c.1).2⟩⟩
    have z := R'.firm.2
    rw [show r'.dead = some a from m, ← R.firm.2] at z
    obtain ⟨_, z, q⟩ := Option.map_eq_some_iff.1 z.symm
    obtain ⟨w, m, rfl⟩ := Option.map_eq_some_iff.1 z
    have := (dead w m).2
    dsimp only at q
    omega
  split at k
  · obtain ⟨rfl, rfl⟩ := k; exact ⟨same.1, next, nofun⟩
  split at k
  · split at k
    · rename_i a ea
      obtain ⟨out, n, sig, rfl, g, eo, sg⟩ := k
      obtain ⟨m, _, le, g'⟩ := po _ p.uses (by omega)
      refine ⟨resigned Li sg ⟨po, pm⟩ (by have := RobustRuns.gives_le g g'; omega), next, ?_⟩
      rintro _ ⟨⟩
      have := congrArg List.length eo
      have := RobustRuns.sworn_le ok c.1.sent ea
      simp only [bytes_length, List.length_append, SeedEngineFirm.Proof.gives_length g] at *
      omega
    · obtain ⟨rfl, rfl⟩ := k; exact ⟨same.1, next, nofun⟩
  obtain ⟨m, rfl⟩ := k
  refine ⟨same.1, next, ?_⟩
  rintro a rfl
  cases e : SeedEngineFirm.Dispute.respond aes d y q <;> rw [e] at m
  · exact m.elim
  · simpa [← show bytes a.val = _ from m] using RobustRuns.respond_short W O.1.cipher R ok c.1.sent ps c.2 e
/-- The own claim on a row has the form that the row reads. -/
theorem basic_ends {s own} (hs : IsSource b.group s) (h : InDead aes b.holder.keys s r own u) (request : Bytes) : Ends (do
      let row ← rowIn s r.plan request.tail
      test (request.length = 10) .Malformed
      let claim ← call (seed_engine.run.dead.Run.basic dead.Own.Insts.Seed_engineFirmDisputeHeld r b.holder.keys own row)
      let views ← ask (seed_engine.run.firm.Run.views r)
      let last ← beforeCommit r.plan views.val
      (·, ([] : Bytes)) <$> basicShadow b.holder.keys.terms b.me s r.plan (digestOf last) row claim)
    fun c => Served.Cased b.holder.keys.terms b.me c.1 := by
  have W := O.1.words
  obtain ⟨d, L, y, ek, R, ep, P, hd, S⟩ := h
  have C := SeedEngineFirm.Proof.basics_holds _ aes O.1.cipher W d r _ dead.Own.Insts.Seed_engineFirmDisputeHeld own y R (fun a m => (hd a m).1)
    fun s => ⟨(S s).1.1, (S s).1.2.1⟩
  have dg : deg d.b.P = degreeOf b.holder.keys.terms := by rw [ep, ← P.ok.2.2.1]; rfl
  have rowK {a y} (k : (deadK 2).Holds a [y]) : ∃ v, SeedEngineFirm.AreRows (degreeOf b.holder.keys.terms) .K 1 a v := by
    obtain ⟨l, rfl, -, q⟩ := k
    exact ⟨.k _, ⟨rfl, by simpa using congrArg List.length q, rfl⟩, nofun⟩
  have few := (source_sizes (robust Li) hs).2.2.2.2
  rw [R.fixed.1]
  dsimp only [SeedEngineFirm.Dispute.BasicOn] at C
  rw [ek] at C
  refine Ends.bind (P := fun row => seed_engine.run.dead.Run.basic dead.Own.Insts.Seed_engineFirmDisputeHeld r b.holder.keys own row ⦃ o => ∀ a, o = .Ok a →
    Served.RowOk (degreeOf b.holder.keys.terms) row (some a) ⦄) ?_ fun row k => Ends.test.bind fun _ _ => (Ends.call k).bind fun a ka =>
      (Ends.ask (SeedEngineFirm.Proof.tellsFirm W r _ P.ok.1 R).2.2.2.1).bind fun _ _ => Ends.bind (Served.before_sure O P _).ends fun _ _ =>
        Ends.map (Served.basic_ends O P hs (me_lt Li) _ ka)
  have off {row} {Q : _ → Prop} (ne : row ≠ .Join) (k : d.Searched → seed_engine.run.dead.Run.basic dead.Own.Insts.Seed_engineFirmDisputeHeld r b.holder.keys own row ⦃ o =>
      ∀ a, o = .Ok a → Q a ⦄) : seed_engine.run.dead.Run.basic dead.Own.Insts.Seed_engineFirmDisputeHeld r b.holder.keys own row ⦃ o => ∀ a, o = .Ok a → Q a ⦄ :=
    if c : d.Searched then k c else spec_mono (C.2.2 row ne (.inl c)) fun _ e => e ▸ nofun
  refine Ends.test.bind fun _ _ => Ends.bind (Served.last_sure O P).ends fun z hz => ?_
  split
  · refine .pure (spec_mono C.1 fun o k a e => ?_)
    split at k
    swap; · rw [k] at e; cases e
    obtain ⟨_, rfl, k⟩ := k
    cases e; rintro _ ⟨⟩; exact rowK k
  split
  · rename_i c
    have mem : z.2.val[number ((request.tail.drop 1).take 4)]! ∈ ringsOf d.b.P 0 := by
      rw [ep, ← hz.2, getElem!_pos z.2.val _ c.2.1]; exact List.getElem_mem _
    generalize z.2.val[number ((request.tail.drop 1).take 4)]! = ring at mem
    have at' : ∃ i, (ringsOf d.b.P 0).findIdx? (· = ring) = some i :=
      Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; simpa using mem)
    obtain ⟨i, ei⟩ := at'
    have w22 : (deadL (deg d.b.P)).whole = .L 22#usize := congrArg _ (UScalar.eq_of_val_eq SeedEngineFirm.Dispute.Two.word22)
    refine .pure (off nofun fun s => ?_)
    rcases List.mem_pair.1 ((Served.tally_rings P).subset (ep ▸ mem)) with rfl | rfl
    · exact spec_mono ((C.2.1 s).1.1 i ei) fun _ ⟨_, e, k⟩ a q => ⟨.inl rfl, by cases e.symm.trans q; rintro _ ⟨⟩; exact rowK k⟩
    · have := ((C.2.1 s).2.2.2 (ep ▸ P.bits.1)).1 i (w22 ▸ ei)
      rw [w22] at this
      refine spec_mono this fun _ ⟨_, e, l, k, _, q⟩ a q' => ⟨.inr rfl, ?_⟩
      cases e.symm.trans q'
      rintro _ ⟨⟩
      exact ⟨_, l, k, by simpa using congrArg List.length q, rfl⟩
  split
  · refine (Ends.ask (spec_mono ((SeedEngineFirm.Proof.named_holds W).1 _ _ _ P.ok.1.toFramed) fun _ _ => trivial)).bind fun o _ => .plainly fun row e => ?_
    cases q : o.filter (·.2.2 = none) <;> rw [q] at e <;> cases e
    rename_i a
    generalize word _ = i
    refine off nofun fun s => if c : a.1.val < d.b.P.nodes.val.length ∧ i.val < (node d.b.P a.1.val).count.val ∧ SeedEngineFirm.Dispute.Basic d.b.P a.1.val then ?_
      else spec_mono (C.2.2 _ nofun (.inr c)) fun _ _ _ _ => trivial
    have := P.rings _ (List.getElem_mem (ep ▸ c.1))
    rw [Batch.Proof.node_eq (ep ▸ c.1), ← ep] at this
    have cls : classOf (node d.b.P a.1.val).ring = 0 ∨ classOf (node d.b.P a.1.val).ring = 3 := by
      rcases this with k | k | ⟨_, k⟩ | k <;> simp [k, classOf]
    exact cls.elim (fun k => spec_mono ((C.2.1 s).1.2.1 _ i c.1 c.2.1 c.2.2 k) fun _ _ _ _ => trivial) fun k =>
      spec_mono (((C.2.1 s).2.2.2 (ep ▸ P.bits.1)).2.1 _ i c.1 c.2.1 c.2.2 k) fun _ _ _ _ => trivial
  split
  swap; · exact .plainly nofun
  rename_i c
  refine .pure (off nofun fun s => ?_)
  have := ((C.2.1 s).2.2.2 (ep ▸ P.bits.1)).2.2 (word _) ((Batch.word_val (c.2.1.trans_le (few.trans (by norm_num)))).symm ▸ (S s).2 _ c.2.1)
  rw [show (deadL (deg d.b.P)).small = .Z 22#usize from congrArg _ (UScalar.eq_of_val_eq SeedEngineFirm.Dispute.Two.word22)] at this
  exact spec_mono this fun _ _ _ _ => ⟨_, rfl⟩

end Refine.FrazilRobust.Proof.Work
