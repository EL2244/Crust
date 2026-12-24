import Refine.SeedEngineFirm.Proof.Dispute.Answer
import Refine.SeedEngineFirm.Proof.Dispute.Marks
import Refine.SeedEngineFirm.Proof.Plans
/-! # The moves of the coordinator -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- The code between two questions: its state is W but for the wait, which it has taken. -/
def Idle (C : Dead R T) (a : walk.Walk T) (v : View R) (W : Walk R) : Prop :=
  IsWalk C a v { W with wait := .over } ∧ Walk.Ok C v { W with wait := .over }
/-- The code has made the move y. -/
def Moves (C : Dead R T) (v : View R) (y : Out R) (r : firm.dispute.Next) (a : walk.Walk T) (c : sums.Cache) : Prop :=
  IsNext C (deg v.P) r y.1 ∧ IsWalk C a v y.2 ∧ Walk.Ok C v y.2 ∧ IsCache c v.toSeen

variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O}
theorem On.valid (h : On C I u b) : Valid b.P.terms := h.framed.terms
theorem On.staffed (h : On C I u b) : Staffed b.P.terms (preparers b.P) := h.facts.plan.2.2.1
theorem On.plan (h : On C I u b) : u.plan = b.P := h.sees.1
theorem On.base' (h : On C I u b) : field.Base.of u.plan.terms C.whole ⦃ r => IsBase C b.P r ⦄ := h.plan ▸ h.laws.base h.valid _ rfl
theorem On.few (h : On C I u b) : (listed (preparers b.P)).length = (members (preparers b.P)).card := listed_length _
theorem On.member (h : On C I u b) {j} (m : j ∈ listed (preparers b.P)) : j < b.P.terms.n.val := by
  by_contra c
  have := Nat.testBit_lt_two_pow (h.staffed.2.2.2.1.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))
  rw [(mem_listed.1 m).2] at this; cases this
/-- The reply to a place of whole values. -/
theorem reply_spec (h : On C I u v.toSeen) (p : Usize) (hp : p.val < v.P.steps.val.length) {n} (hu : ∃ a ∈ (step v.P p.val).public, IsShown v.P a.val C.whole n) :
    walk.reply I v.P u.store p ⦃ r => C.Are r.val (replyTo C v p.val) ∧ r.val.length = n ⦄ := by
  obtain ⟨a, ea, wa⟩ := hu
  unfold walk.reply
  refine spec_bind (step_at p hp) fun s es => ?_
  simp only [es, Option.mem_def.1 ea]
  have sh := h.sees.2.2.2
  refine spec_bind (public_spec u.store a (sh.1 ▸ wa.1)) fun d ed => ?_
  have hd := sh.at wa.1 wa.2.2.2
  rw [getElem!_pos u.store.publics.val _ (sh.1 ▸ wa.1), ← ed, wa.2.1, wa.2.2.1] at hd
  simp only [replyTo, shownAt, Option.mem_def.1 ea, Option.elim_some]
  exact h.laws.whole.of _ _ _ d _ hd (h.facts.shown _ wa.1)
theorem opened_spec (h : OnTest C I u v) {l} (hl : l ∈ v.t.lasts.val) : walk.opened I v.P u.store l ⦃ r => C.Is r (Slots.opened C.toField v.P v.x l) ⦄ := by
  obtain ⟨-, -, -, pl, hu⟩ := h.test.test.2.1.lasts.2.2.2 l hl
  unfold walk.opened
  exact spec_bind (reply_spec h.toOn l.place pl hu) fun r hr => slice_is hr.1 _ (by simp [hr.2])
theorem everyone_spec (ha : nats a.all.val = listed (preparers v.P)) : walk.Walk.everyone I a ⦃ r => r.val = preparers v.P ⦄ := by
  unfold walk.Walk.everyone
  refine spec_mono (set_of_spec _ (by simpa [ha] using listed_sorted _) fun j m => (mem_listed.1 (by simpa [ha] using m)).1) fun r e => ?_
  rw [e, deref_val, ha, names_all _ (by unfold preparers; scalar_tac)]
theorem Idle.all (ha : Idle C a v W) : nats a.all.val = listed (preparers v.P) := ha.1.2.2.1
theorem Idle.known (ha : Idle C a v W) {p} (hp : IsPublic C p v) : Idle C { a with «public» := p } v W := ⟨⟨hp, ha.1.2⟩, ha.2⟩
theorem Idle.stop (ha : Idle C a v W) (hc : IsCache cache v.toSeen) {r x} (h : IsNext C (deg v.P) r x) : Moves C v (stop W x) r a cache :=
  ⟨h, ha.1, ha.2, hc⟩
theorem Idle.stuck (ha : Idle C a v W) (hc : IsCache cache v.toSeen) : Moves C v (Dispute.stop W .order) walk.STUCK a cache :=
  ha.stop hc (by unfold walk.STUCK; trivial)
theorem Idle.ok (ha : Idle C a v W) {U kind l y} (hl : l.length ≤ 5) (hU : U &&& preparers v.P = U)
    (hw : (fun W : Walk R => let n (i : ℕ) := W.ask.n[i]!; let all := W.asked = preparers v.P
      match W.wait with
      | .start => all
      | .levels left sums => all ∧ v.t.levels.val ≠ [] ∧ left.length = v.t.lasts.val.length ∧ sums.length = v.P.terms.slots.val ∧
          ∀ y ∈ left ++ sums, ByRank v.P y
      | .sum y => W.ask.kind = 2 ∧ all ∧ ByRank v.P y ∧ (∃ S ∈ sumOf C v (n 0) (n 1) (n 2), n 3 < n 4 ∧ n 4 ≤ S.terms.length) ∨
          W.ask.kind = 3 ∧ all ∧ ByRank v.P y ∧ n 0 < n 1 ∧ n 1 ≤ (rows v).length ∨
          W.ask.kind = 7 ∧ C.whole = .F ∧ W.asked = n 0 ∧ (members (n 0)).card = 2 ∧ y.length = 2 ∧ n 1 < n 2 ∧ n 2 ≤ (shared v.P (n 0)).length
      | .term y => all ∧ ByRank v.P y ∧ (Slots.order v.t)[n 2]? = some (n 0) ∧ n 1 < (line v.P (n 0)).count.val
      | .part y => all ∧ ByRank v.P y ∧ n 0 < v.P.lines.val.length ∧ C.narrow (line v.P (n 0)).ring ∧ n 1 < (line v.P (n 0)).count.val
      | .pads y => ByRank v.P y ∧ n 0 < v.P.steps.val.length ∧ W.asked = (step v.P (n 0)).senders.val ∧ n 1 < (step v.P (n 0)).count.val ∧
          classOf (step v.P (n 0)).ring = C.cls
      | .ties y => all ∧ v.t.gap.val ≠ [] ∧ y.length = v.P.terms.slots.val ∧ ∀ z ∈ y, ByRank v.P z
      | .claim s x y => (members W.asked).card = 2 ∧ Bounded s ∧ x.length < 2 ^ 56 ∧ y.length < 2 ^ 56
      | .key s x y => Bounded s ∧ x.by' < v.P.terms.n.val ∧ y.by' < v.P.terms.n.val
      | .over => True) (put W U kind l y).2) : Walk.Ok C v (put W U kind l y).2 :=
  ⟨ha.2.factors, ⟨ha.2.ask.1, by simp [put]; omega, hU⟩, hw⟩
theorem put_spec (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (U : U32) (kind : Usize) (n : Array Usize 5#usize) {w y V k} {l : List ℕ}
    (hU : U.val = V) (hk : kind.val = k) (hn : nats n.val = l ++ .replicate (5 - l.length) 0)
    (hw : IsWait C (IsWhole (step v.P (nats n.val)[0]!).ring) w y) (ok : Walk.Ok C v (put W V k l y).2) :
    walk.Walk.put I a U kind n w ⦃ r a' => Moves C v (put W V k l y) r a' cache ⦄ := by
  subst hU hk
  obtain ⟨⟨h1, h2, h3, h4, h5, -, -⟩, -⟩ := ha
  have e : askOf { a.ask with kind := kind, n := n } = ⟨kind.val, W.ask.test, l ++ .replicate (5 - l.length) 0⟩ := by
    rw [← hn, show W.ask.test = a.ask.test.val from congrArg Ask.test h5.symm]; rfl
  unfold walk.Walk.put
  exact spec_bind (encode_spec _) fun r hr => (spec_ok _).2 ⟨⟨rfl, hr.trans (congrArg _ e)⟩, ⟨h1, h2, h3, h4, e, rfl, by simpa [put, ← hn] using hw⟩, ok, hc⟩
theorem read_spec (h : OnTest C I u v) (ha : Idle C a v W) {base} (hb : IsBase C v.P base) {x y} (hx : Answered x y)
    (hl : y.length = (members W.asked).card) (whole : Slice Bool) {forms : List Prop} (hf : List.Forall₂ (fun (c : Bool) p => c = true ↔ p) whole.val forms) :
    walk.Walk.read I a base x whole ⦃ r => let bad := names W.asked fun j => C.takeAll forms y[j]! = none
      match r with
      | .Ok c => bad = 0 ∧ AreClaims C forms c.val (y.map fun z => (C.takeAll forms z).getD [])
      | .Err e => bad ≠ 0 ∧ ∃ U, e = .End (.Named U) ∧ U.val = bad ⦄ := by
  have ea : a.asked.val = W.asked := ha.1.2.2.2.2.2.1
  have lx := hx.length
  have ll := listed_length W.asked
  have l32 := listed_le W.asked
  unfold walk.Walk.read walk.Walk.read_loop
  refine spec_bind (members_spec _) fun fr hfr => ?_
  rw [ea] at hfr
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec (sums.Value T)) × U32) => s.1.val.length = k ∧
    s.2.val = namesTo W.asked (fun j => C.takeAll forms y[j]! = none) k ∧ ∀ j (hj : j < s.1.val.length), s.1.val[j].val.length = forms.length ∧
      ∀ z ∈ C.takeAll forms y[j]!, z.length = forms.length ∧ ∀ k (h : k < s.1.val[j].val.length), IsValue C (forms.getD k True) s.1.val[j].val[k] (z.getD k 0))
    (fun s : alloc.vec.Vec (alloc.vec.Vec (sums.Value T)) × U32 => s.1.val.length = y.length ∧ s.2.val = names W.asked (fun j => C.takeAll forms y[j]! = none) ∧
      ∀ j (hj : j < s.1.val.length), s.1.val[j].val.length = forms.length ∧ ∀ z ∈ C.takeAll forms y[j]!, z.length = forms.length ∧
        ∀ k (h : k < s.1.val[j].val.length), IsValue C (forms.getD k True) s.1.val[j].val[k] (z.getD k 0)) _ _ _ (by simp)
    ⟨rfl, rfl, fun j hj => by simp at hj⟩ ?_ ?_) ?_
  · rintro k it it' ⟨out, bad⟩ hk e ⟨lo, h1, h2⟩
    have hk : k.val < y.length := by simpa [lx] using hk
    dsimp only at lo h1 h2
    simp only [walk.Walk.read_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (hx.at k hk) fun o ho => spec_bind ho fun s ⟨es, _⟩ => spec_bind (read_one_spec h.words h.laws h.valid hb s whole hf) ?_
    rintro ⟨row, good⟩ ⟨lr, hg, hv⟩
    rw [es] at hg hv
    refine spec_bind (listed_at hfr k (by omega)) fun j ej => spec_bind (mark (by omega) _ (by simpa using not_congr hg) j ej bad h1) fun i hi => ?_
    step as ⟨out', eo⟩
    refine ⟨_, rfl, by simp [eo, lo], hi, fun j hj => ?_⟩
    by_cases c : j < out.val.length
    · simpa only [eo, List.getElem_append_left c] using h2 j c
    · obtain rfl : j = k.val := by simp [eo] at hj; omega
      simpa only [eo, List.getElem_append_right (show out.val.length ≤ k.val by omega), lo, Nat.sub_self, List.getElem_cons_zero] using And.intro lr hv
  · rintro it it' ⟨out, bad⟩ e ⟨lo, h1, h2⟩
    simp only [walk.Walk.read_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lx] using lo, h1.trans (namesTo_all _ (by simp; omega)), h2⟩
  rintro ⟨out, bad⟩ ⟨lo, h1, h2⟩
  dsimp only at lo h1 h2
  refine spec_bind (named_spec bad) ?_
  rintro _ rfl
  by_cases z : bad.val = 0
  · simp only [z, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine (spec_ok _).2 ⟨h1 ▸ z, List.forall₂_iff_get.2 ⟨by simp [lo], fun j p q => ?_⟩⟩
    have jy : j < y.length := lo ▸ p
    obtain ⟨l1, l2⟩ := h2 j p
    cases e : C.takeAll forms y[j]! with
    | none => exact absurd (h1 ▸ z) (names_pos (by omega) e)
    | some t =>
      have k := l2 t e
      rw [getElem!_pos y j jy] at e
      simp only [List.get_eq_getElem, List.getElem_map, e, Option.getD_some]
      exact ⟨l1, k⟩
  · simp only [z, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
    exact (spec_ok _).2 ⟨h1 ▸ z, bad, rfl, h1⟩
theorem fits_spec (h : OnTest C I u v) (ha : Idle C a v W) {x : Slice T} {y} (hx : C.Are x.val y) (hy : ByRank v.P y) :
    field.Curve.fits I a.curve x ⦃ r => (r = true ↔ Fits C v y) ⦄ := curve_fits h.laws h.valid ha.1.2.1 h.staffed hx hy
theorem fit_spec (h : OnTest C I u v) (ha : Idle C a v W) (lane : Option Wire) (k : At) (hk : ∀ w i, k = .lane w i → Named C v.toSeen k)
    (hl : lane.map (·.val) = match k with | .lane w _ => some w | _ => none) {x : Slice T} {y} (hx : C.Are x.val y) (hy : ByRank v.P y) :
    walk.Walk.fit I a v.P lane x ⦃ r => (r = true ↔ FitsAt C v k y) ⦄ := by
  have L := h.laws
  have lx : x.val.length = y.length := Are.length hx
  unfold walk.Walk.fit
  simp only [L.rings.1, bind_tc_ok]
  refine spec_bind (h.plan ▸ h.base') fun base hb => spec_bind (Pₘ := fun i : Usize => i.val ≤ 22 ∧ (i.val ≠ 0 → C.Wide) ∧
    (FitsAt C v k y ↔ Fits C v (y.map (2 ^ i.val * ·)))) ?_ ?_
  · unfold walk.shift
    cases k with
    | carried n => obtain rfl : lane = none := by simpa using hl
                   exact (spec_ok _).2 (by simp [FitsAt])
    | lane w i =>
      obtain ⟨w', rfl, rfl⟩ := Option.map_eq_some_iff.1 hl
      replace hk := hk _ _ rfl
      refine spec_bind (node_at w' hk.1) ?_
      rintro _ rfl
      have fr := h.facts.wires.2.2.2 (node v.P w'.val) (by rw [node, getElem!_pos v.P.nodes.val _ hk.1]; exact List.getElem_mem _)
      have c := hk.2.2
      simp only [FitsAt]
      cases e : (node v.P w'.val).ring <;> simp only [field.width, bind_tc_ok] <;> try exact (spec_ok _).2 (by simp)
      next n =>
      have le : n.val ≤ firmBits v.P := by rw [e] at fr; rcases fr with (r | r | r | r) | (r | r) | ⟨k, -, ⟨r, c⟩ | ⟨r, c⟩⟩ <;> cases r; exact c
      have hh : held v.P n.val ≤ firmBits v.P := by
        have : checkBits v.P = firmBits v.P := by simp [checkBits, h.facts.wires.2.2.1, firmBits]
        unfold held; split <;> omega
      have := h.facts.wires.1
      refine spec_bind (reads_holds v.P).2.2.2.2.1 fun f ef => spec_bind ((onFirm_holds h.words v.P h.facts.plan.2.2.2.2.2).2.1 n) fun g eg => ?_
      refine spec_mono (Usize.sub_spec (by omega)) fun r er => ⟨by omega, fun _ => by rw [Dead.Wide, ← c, e]; rfl, by rw [er.1, ef, eg]⟩
  rintro i ⟨i22, iw, e⟩
  step as ⟨p, ep⟩
  have ep : p.val = 2 ^ i.val := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) i22
    rw [ep, Nat.shiftLeft_eq, U32.size_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp
  have one : small C p.val = 2 ^ i.val := by
    by_cases z : i.val = 0
    · rw [ep, z]; simpa using L.zero.2.2.1
    · rw [L.numbers (iw z), ep]; simp
  refine spec_bind ((L.smalls h.valid _ hb).pt p (by
    by_cases z : i.val = 0
    · exact .inr (by rw [ep, z]; exact one_lt_top L h.valid)
    · exact .inl (iw z))) fun q hq => spec_bind (L.small _ _ _ hb hq.1.1) fun f hf => ?_
  rw [one] at hf
  unfold walk.Walk.fit_loop
  refine spec_bind (SeedEngineFirm.Proof.list_loop _ C.el (fun j => 2 ^ i.val * y.getD j 0) C.good _ _ rfl ?_ ?_) fun s hs => ?_
  · intro j it it' o hj e' lo
    simp only [walk.Walk.fit_loop.body, e', bind_tc_ok]
    refine spec_bind (slice_is hx j (by simpa using hj)) fun z hz => spec_bind (L.whole.times' hf hz) fun z' hz' => ?_
    have := hy ▸ members_le (preparers v.P)
    step as ⟨o', eo⟩
    exact ⟨o', _, rfl, eo, hz'.2, hz'.1⟩
  · intro it it' o e'
    simp [walk.Walk.fit_loop.body, e']
  rw [e]
  refine fits_spec h ha (x := s.deref) ⟨by simpa using hs.2, ?_⟩ (by simpa [ByRank] using hy)
  rw [deref_val, hs.1]
  exact List.ext_getElem (by simp [lx]) fun j h1 h2 => by simp [List.getElem?_eq_getElem (show j < y.length by simpa using h2)]

end Refine.SeedEngineFirm.Dispute
