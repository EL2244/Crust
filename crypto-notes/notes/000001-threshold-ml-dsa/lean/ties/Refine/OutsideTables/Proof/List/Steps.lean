import Refine.OutsideTables.Proof.List.Start
/-! # Mask, Open, Answer and Respond -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open Refine.Frazil (IsDigits IsChosen)

theorem has_one {x : Both} (h : Has (1, 0) x 0) (a : U64) {v : Fp} (e : a.val = v.val) :
    Has (1, 0) { x with p := x.p.set 0#usize a } (fun _ => v, 0) := by
  have := has_p h
  refine ⟨?_, h.2⟩
  match hx : x.p.val, this with
  | [_], _ => simp [hx, nats, residues, e]
theorem ofFn_get {n m : ℕ} {l : List ℕ} (h : l.length = n) (hl : ∀ x ∈ l, x < m) : l = List.ofFn fun i : Fin n => ((l[i.val]! : ℕ) : ZMod m).val :=
  List.ext_getElem (by simp [h]) fun i h1 _ => by
    rw [List.getElem_ofFn, ZMod.val_natCast, getElem!_pos l i h1, Nat.mod_eq_of_lt (hl _ (List.getElem_mem h1))]
theorem digits_of {l : List U16} (h : Sized 1536 (2 ^ 14) l) : IsDigits l fun k => ((nats l)[k.val]! : ℕ) :=
  ofFn_get (n := 6 * 256) ((nats_length l).trans h.1) fun _ hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.2 y hy
theorem kit_at (a : Array Both 2#usize) (i : Usize) (b : Both) (h : i.val < 2) {β} (f : Array Both 2#usize → Result β) {P}
    (k : f (a.set i b) ⦃ P ⦄) : (do
      massert (i < 2#usize)
      let (b1, back) ← Array.index_mut_usize a i
      let a1 ← Array.update (back b1) i b
      f a1) ⦃ P ⦄ := by
  step
  step as ⟨b1, back, e1, e2⟩
  step as ⟨a1, e3⟩
  rwa [e3, e2, show (a.set i b1).set i b = a.set i b from (Array.eq_iff _ _).2 (by simp)]

variable [X : Ext] {aes} (A : Standard X aes) {s : Lasting} (hs : FitLasting s) {l : list.List} {o : Opened} (hl : IsList s l o)
  (fit : FitList s.record.profile o) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) (i : Usize) {x : Place} (ex : o.places[i.val]? = some x)
include hl ex
omit X in
theorem masks_spec : list.List.masks l i ⦃ r => (r = true ↔ x.step = .Listed ∧ (i.val = 0 ∨ ∀ y ∈ o.places[i.val - 1]?, y.step ≠ .Listed)) ⦄ := by
  obtain ⟨hi, hp⟩ := forall₂_at hl.places ex
  simp only [list.List.masks, step_eq, step_ne, bind_tc_ok]
  step as ⟨a, ha⟩
  rw [ha, hp.same.2.1]
  split
  · split
    · exact (spec_ok _).2 (by simp_all)
    · have c : i.val ≠ 0 := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨b, hb⟩
      obtain ⟨y, ey⟩ : ∃ y, o.places[j.val]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [← hl.places.length_eq]; omega)⟩
      obtain ⟨_, hq⟩ := forall₂_at hl.places ey
      rw [hb, hq.same.2.1, ← hj, ey]; simp_all
  · exact (spec_ok _).2 (by simp_all)
omit X in
theorem answers_spec : list.List.answers l s i ⦃ r => (r = true ↔ x.step = .Opened ∧ (i.val = 0 ∨ ∀ y ∈ o.places[i.val - 1]?, y.shown = some 0)) ⦄ := by
  obtain ⟨hi, hp⟩ := forall₂_at hl.places ex
  simp only [list.List.answers, step_eq, order_eq, lasting_holds, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.1 = l ∧ (r.2 = true ↔ i.val = 0 ∨ ∀ y ∈ o.places[i.val - 1]?, y.shown = some 0)) ?_ fun ⟨l', b⟩ ⟨e, hb⟩ => ?_
  · split
    · exact (spec_ok _).2 ⟨rfl, by simp_all⟩
    · have c : i.val ≠ 0 := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨b, hb⟩
      obtain ⟨y, ey⟩ : ∃ y, o.places[j.val]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [← hl.places.length_eq]; omega)⟩
      obtain ⟨_, hq⟩ := forall₂_at hl.places ey
      refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]) _ _) fun q eq => ?_
      have : b.shown = some 0#u8 ↔ y.shown = some 0 := by
        rw [← hq.same.2.2.1, ← hb]; cases b.shown <;> simp [UScalar.eq_equiv]
      rw [← hj, ey, eq]
      by_cases d : b.shown = some 0#u8 <;> simp_all
  · dsimp only at e hb
    subst e
    step as ⟨a, ha⟩
    rw [ha, hp.same.2.1]
    split <;> exact (spec_ok _).2 (by simp_all)

include A hs fit ho
theorem mask_step {y} (e : (o.mask s i.val x).run = some y) : list.List.mask l s i out ⦃ r l' out' => Stepped s l out r l' out' y ⦄ := by
  have W := A.words
  have row := hs.record.row
  have z := sizes row
  obtain ⟨hi, hp⟩ := forall₂_at hl.places ex
  have fp := fit.places.2.2 x (List.mem_of_getElem? ex)
  obtain ⟨n₀, n₁, t₀, t₁, a0, a1, b0, b1, e0, e1, et0, et1⟩ := place_at hp
  have small := fp.small
  have ei : n₀.index.val = x.attempt.index := congrArg Item.index e0
  obtain ⟨v1, v2, v3, v4⟩ := hl.view
  simp only [Opened.mask, run_must, run_need, run_drawn, run_pure, ← v4] at e
  unfold list.List.mask
  step as ⟨a, ha⟩
  subst ha
  cases es : l.seeds with
  | none => rw [es] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some seeds =>
  simp only [es, Option.map_some, Option.elim_some] at e
  refine spec_bind (masks_spec hl i ex) fun b hb => ?_
  split
  swap
  · rw [if_neg fun c => ‹¬ _› (hb.2 c)] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have due := hb.1 ‹_›
  rw [if_pos due] at e
  obtain ⟨c', ec, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨sh, esh, rfl⟩ := Option.map_eq_some_iff.1 ec
  refine spec_bind (full_range _) fun t ht => spec_bind (Frazil.Proof.picked_spec A _ (hs.record.group.1.mono hs.record.group.1.row.served)
    _ _ _ t i _ _ sh hs.table (by rw [deref_val, hp.same.1]; exact digits_of fp.took.1) (by rw [ht, v3]; exact esh)) fun r hr => ?_
  rw [v2] at hr
  generalize ech : Frazil.chosen _ _ _ _ = ch at hr e
  cases hr with
  | none => cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | @some r c hr =>
  have pk : Picked r.pick c := ⟨hr.2, Frazil.Proof.chosen_fit ech⟩
  simp only [Option.elim_some, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨key, ek, u, eu, w, ew, m, em, rfl⟩ := e
  obtain ⟨key', ek', hk⟩ := hl.key
  obtain rfl : key = key' := Option.some.inj (ek.symm.trans ek')
  simp only [a0, a1, b0, b1, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (kit_spec W hs n₁ t₁ _ e1 et1 fp (v := w) (by simpa using ew)) fun wires hw => ?_
  refine spec_bind (senders_spec W row t₀ _ (by omega) (by omega)) fun O hO => ?_
  rw [← deref_val] at hO
  refine spec_bind (round_spec W row _ s.me (by rw [deref_val, hs.layer]) _ n₀ _ (y := u) (hO ▸ arc_nodup W row _ _ (by omega))
    (hO ▸ fun _ h => arc_lt (by omega) h) (.inl rfl) (by rw [hO, keysOf_eq _ (deref_val _), e0, et0, ei]; exact eu)) fun û hu => ?_
  refine spec_bind (zeros_spec W (l := (1, 0)) (by simp) (by simp) _ (lens_make _ _)) fun z0 hz => spec_bind (masked_spec W _ i pk.1) fun d hd => ?_
  refine spec_bind (mask_spec W row pk _ hk (by rw [deref_val]; exact hu) (by simpa using hw)) fun D hD => ?_
  have lz := has_p hz
  step as ⟨_, back, _, hback⟩
  refine spec_bind (lift_spec _) fun ⟨e0, b0⟩ q => ?_
  obtain rfl : e0 = (Array.to_slice_mut (Std.Array.empty U32)).1 := congrArg Prod.fst q
  refine spec_bind (pad_alone W hs l v1 d _ i _ (hback ▸ has_one hz D hD) (y := m) ?_) fun ⟨x1, _⟩ ⟨w1, h1, ew1⟩ => ?_
  · rw [hd, v3, show view.MASK.val = 2 by simp [view.MASK]]; exact em
  step as ⟨at1, back1, hat, hback1⟩
  subst hat hback1
  refine kit_at _ 0#usize wires (by simp) _ (spec_bind (put_spec W (by simp) (by simp) out h1 (by omega)) fun out1 ho1 => (spec_ok _).2 ?_)
  obtain ⟨k0, k1, ek, -, hk1⟩ := hp.kit
  refine ⟨rfl, es ▸ is_put hl i ?_, fit_put fit ⟨fp.small, fp.took, by simp⟩, ew1 ▸ ho1⟩
  refine ⟨hp.names, ⟨hp.same.1, rfl, hp.same.2.2.1, by rw [hd, v3]⟩, .some pk, wires, k1, by simp [ek], ?_, ?_⟩
  · rw [if_pos (.inl rfl)]; exact ⟨w, ew, by simpa using hw⟩
  · rw [if_neg nofun]; rwa [if_neg (by rw [due.1]; nofun)] at hk1

theorem open_step (told : Slice U8) {y} (e : (o.opens s i.val x (bytes told.val)).run = some y) :
    list.List.open l s i told out ⦃ r l' out' => Stepped s l out r l' out' y ⦄ := by
  have W := A.words
  have row := hs.record.row
  have z := sizes row
  obtain ⟨hi, hp⟩ := forall₂_at hl.places ex
  have fp := fit.places.2.2 x (List.mem_of_getElem? ex)
  obtain ⟨n₀, n₁, t₀, t₁, a0, a1, b0, b1, e0, e1, et0, et1⟩ := place_at hp
  simp only [Opened.opens, run_must, run_need, run_drawn, run_pure] at e
  unfold list.List.open
  refine spec_bind (Large.takeP_spec W told 1#usize (by simp)) fun r hr => ?_
  cases eD : Large.unpackP 1 (bytes told.val) with
  | none =>
    rw [show (1#usize).val = 1 from rfl, eD] at hr; rw [eD] at e; cases e
    cases r with
    | Ok _ => exact hr.elim
    | Err _ =>
      cases hr; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some D =>
  rw [show (1#usize).val = 1 from rfl, eD] at hr; rw [eD, Option.elim_some] at e
  obtain ⟨v, rfl⟩ : ∃ v, r = .Ok v := by cases r; exacts [⟨_, rfl⟩, hr.elim]
  obtain ⟨uD, lt⟩ := Option.filter_eq_some_iff.1 eD
  have hv : nats v.val = D := hr
  have lv : v.val.length = 1 := by rw [← nats_length, hv, Large.unpackP_length eD]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨d, hd⟩
  have ed : d.val = D[0]! := by rw [hd, nats_at hv]
  have dP : d.val < P := of_decide_eq_true lt _ (by rw [hd, ← hv]; exact List.mem_map_of_mem (List.getElem_mem _))
  step as ⟨a, back, ha, hback⟩
  subst ha hback
  have same := set_same l.positions i hi
  have pick := hp.pick
  have st := hp.same.2.1
  generalize ep : x.pick = c' at pick e
  generalize er : (l.positions.val[i.val]).pick = r' at pick
  cases pick with
  | none => cases e; exact (spec_ok _).2 ⟨rfl, by rw [same], rfl⟩
  | @some r c pk =>
  rw [Option.elim_some] at e
  dsimp only
  split
  case h_2 c2 =>
    rw [if_pos (st ▸ c2)] at e
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨key, ek, u, eu, w, ew, pr, epr, m, em, rfl⟩ := e
    obtain ⟨key', ek', hk⟩ := hl.key
    obtain rfl : key = key' := Option.some.inj (ek.symm.trans ek')
    obtain ⟨k0, k1, ekit, hk0, -⟩ := hp.kit
    rw [if_pos (.inl (st ▸ c2))] at hk0
    obtain ⟨w', ew', hk0⟩ := hk0
    obtain rfl : w = w' := Option.some.inj (ew.symm.trans ew')
    simp only [a0, a1, b1, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (kit_spec W hs n₁ t₁ _ e1 et1 fp (v := pr) (by simpa using epr)) fun products hw => kit_at _ 1#usize products (by simp) _ ?_
    have hw : Has (productLens s.record.profile) products pr := by simpa using hw
    refine spec_bind (arc_spec W row _ _ (by simp) (by omega)) fun O hO => ?_
    rw [← deref_val, show (0#usize).val = 0 from rfl] at hO
    refine spec_bind (round_spec W row _ s.me (by rw [deref_val, hs.layer]) _ n₀ _ (y := u) (hO ▸ arc_nodup W row _ _ le_rfl)
      (hO ▸ fun _ h => arc_lt (by omega) h) (.inr rfl) (by rw [hO, keysOf_eq _ (deref_val _), e0, arc_all W row]; exact eu)) fun û hu => ?_
    have kit : ((l.positions.val[i.val]).kit.set 1#usize products).val = [k0, products] := by simp [ekit]
    refine spec_bind (open_spec W row pk d _ hk dP (by rw [deref_val]; exact hu) (y := (w, pr)) ⟨_, _, kit, hk0, hw⟩) fun x0 h0 => ?_
    refine spec_bind (told_spec W ..) fun g hg => ?_
    rw [hp.same.2.2.2, show view.OPEN.val = 3 by simp [view.OPEN]] at hg
    step as ⟨q, hq⟩
    refine spec_bind (lift_spec _) fun ⟨e0, b0⟩ q => ?_
    obtain rfl : e0 = (Array.to_slice_mut (Std.Array.empty U32)).1 := congrArg Prod.fst q
    refine spec_bind (pad_alone W hs _ hl.view.1 _ _ i _ h0 (y := m) ?_) fun ⟨x1, _⟩ ⟨w1, h1, ew1⟩ => ?_
    · rw [hq, show view.OPEN.val = 3 by simp [view.OPEN], ed]; simpa [hg] using em
    refine spec_bind (put_spec W (by simp) (by simp) out h1 (by omega)) fun out1 ho1 => (spec_ok _).2 ?_
    refine ⟨rfl, is_put hl i ⟨hp.names, ⟨hp.same.1, rfl, hp.same.2.2.1, hg⟩, .some pk, k0, products, kit, ?_, ?_⟩,
      fit_put fit ⟨fp.small, fp.took, by simp⟩, ew1 ▸ ho1⟩
    · rw [if_pos (.inr rfl)]; exact ⟨w, ew, hk0⟩
    · rw [if_pos rfl]; exact ⟨pr, epr, hw⟩
  all_goals
    rename_i c2
    rw [if_neg (by rw [← st, c2]; nofun)] at e; cases e
    exact (spec_ok _).2 ⟨rfl, by rw [same], rfl⟩

end Refine.OutsideTables.Proof.Sign
