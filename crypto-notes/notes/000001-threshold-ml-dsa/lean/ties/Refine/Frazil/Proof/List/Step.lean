import Refine.Frazil.Proof.List.Picks
import Refine.Frazil.Proof.List.Bodies
import Refine.Frazil.Proof.List.Start
import Refine.Frazil.Proof.Party.Rules.After
/-! # Release, and the entry Step -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext]

theorem waiting_at {aes s m} {o : Opened} {told l} (e : o.waiting aes s m told = some l) {n : ℕ} (h : n < l.length) :
    told[n]? = some l[n].told ∧ ∃ b, Store.kit m (o.kitAt (o.accept.length + n)) = some b ∧ b.1.1 = l[n].kit := by
  obtain ⟨len, get⟩ := mapM_take e
  obtain ⟨w, ew, e'⟩ := get n (len ▸ h)
  obtain ⟨b, eb, rfl⟩ := Option.map_eq_some_iff.1 ew
  have lt : n < told.length := by simpa [len] using h
  rw [List.getElem?_eq_getElem h, Option.some.injEq] at e'
  rw [e']
  exact ⟨by simp [lt], b, by simpa using eb, rfl⟩

theorem release_spec {aes} (hX : Real X aes) (s : Signer) (hs : ServedSigner s) (st : stock.Stock) (l : list.List) (told : Slice U64)
    (out : alloc.vec.Vec U8) {x} (hm : FitStock s.share.group.profile st.val) (h3 : Three s.share.group.profile)
    (h : Mid s.share.group.profile s.share.me.val l) (hc : l.picks.val.length ≥ l.accept.val.length + told.val.length) (h0 : 0 < told.val.length)
    (hP : RedP told.val) (ho : out.val.length < 2 ^ 46) (hR : Rested s.share.group.profile l) (e : (opened l).release aes s st.val (nats told.val) = some x) :
    list.List.release l s st told out ⦃ r l' out' => Turn (fun l' out' => l' = { l with chain := l'.chain, accept := l'.accept, rests := l'.rests } ∧
      l'.accept.val.length = l.accept.val.length + told.val.length ∧ out'.val.length ≤ out.val.length + 65000 ∧ Rested s.share.group.profile l') l out x r l' out' ⦄ := by
  have W := hX.words
  have := h.picks
  have := h.numbers
  have := wide_sizes hs.row
  have := body_le hs.row
  unfold list.List.release
  refine spec_bind (seeds_spec hX s hs l st told.len (nats told.val) h.signers hm (by simp) (by simp; omega) (by omega)) fun r hr => ?_
  rw [Opened.release] at e
  generalize ew : (opened l).waiting aes s st.val (nats told.val) = o at e hr
  cases o with
  | none =>
    obtain rfl := try_inj.1 e
    cases r with
    | Ok => exact hr.elim
    | Err e' =>
      obtain rfl : e' = .Used := hr
      simp [core.result.Result.Insts.CoreOpsTry.branch, Turn, Same,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  | some ws =>
    have lw : ws.length = told.val.length := (waiting_length ew).trans (nats_length _)
    cases r with
    | Err => exact hr.elim
    | Ok seeds =>
      obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
      cases ws with
      | nil => exact absurd lw (by rw [List.length_nil]; omega)
      | cons w ws =>
        have told' : nats told.val = (w :: ws).map (·.told) := List.ext_getElem? fun n => by
          by_cases c : n < (w :: ws).length
          · rw [(waiting_at ew c).1, List.getElem?_map, List.getElem?_eq_getElem c]; rfl
          · rw [List.getElem?_eq_none (by rw [nats_length]; omega), List.getElem?_eq_none (by simpa using c)]
        obtain ⟨k, ek⟩ : ∃ k, (opened l).keepers s w (w :: ws) = some k := by
          obtain ⟨_, e, -⟩ | ⟨_, e, -⟩ := bind_some.1 e <;> exact ⟨_, e⟩
        have red : RedP l.numbers.val := fun v hv => by have := h.numbers.2 v hv; rwa [m₀, if_pos h3] at this
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine spec_bind (keepers_spec W s hs l seeds.deref told out h.signers (by rw [deref_val]; exact hr) told' hP red (by omega) (by omega)
          (by omega) ek) fun ⟨l1, o1⟩ ⟨y, ey, a1, a2, a3, a4⟩ => ?_
        subst ey
        dsimp only at e
        rw [ek] at e
        obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
        obtain ⟨z, ez, hz⟩ : ∃ z, y.1.inTurn (Opened.bodyThree s st.val) (w :: ws) = some z ∧ x = z.map fun b => (b.1, y.2 ++ b.2) := by
          obtain ⟨_, e3, rfl⟩ | ⟨_, e3, e4⟩ := bind_some.1 e
          · exact ⟨_, e3, rfl⟩
          · exact ⟨_, e3, pure_some.1 e4⟩
        have mid : Mid s.share.group.profile s.share.me.val l1 := by rw [a2]; exact ⟨h.signers, h.points, h.picks, h.numbers, h.shown⟩
        have acc : l1.accept = l.accept := by rw [a2]
        have l1' := grown a3
        refine spec_bind (small_served hs.row) fun sm hsm => spec_bind (powers_spec sm hsm) fun pw hpw => ?_
        unfold list.List.release_loop
        refine spec_mono (turn_loop (w :: ws) _ (fun r l out => (r, l, out)) (Sending s.share.group.profile l1 o1) _ _ l1 o1
          (by simpa using lw.symm) ⟨rfl, rfl, by simp, by rw [a2]; exact hR⟩ (a1 ▸ ez) ?_ ?_ ?_) ?_
        · intro k hk i it it' l' out' x hi n j e
          obtain rfl : k = i.val := by simpa using hi.symm
          have ls : i.val < seeds.val.length := hr.1 ▸ hk
          simp only [list.List.release_loop.body, n, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true,
            Shelf.index_eq _ i ls, Shelf.slice_index_eq told i (by omega)]
          have p : l'.picks = l.picks ∧ l'.positions = l.positions ∧ l'.signers = l.signers := by rw [j.1, a2]; exact ⟨rfl, rfl, rfl⟩
          have := j.2.2.1
          obtain ⟨t1, t2⟩ := waiting_at ew hk
          refine spec_bind (body_spec W s hs st l1 l' _ _ pw _ o1 out' i.val hm h3 mid j (by rw [j.2.1, acc, p.1]; omega) (by omega) hpw
            (p.2.2 ▸ hr.2 i.val ls hk) ?_ (hP _ (List.getElem_mem _)) ?_ e) ?_
          · simpa [nats, show i.val < told.val.length by omega] using t1
          · rw [j.2.1, acc]; simpa [Opened.kitAt, opened, p.2.1] using t2
          rintro ⟨r, l'', out''⟩ t
          exact (spec_ok _).2 ⟨_, _, _, rfl, t⟩
        · intro i it it' l out e n
          simp [list.List.release_loop.body, n, core.result.Result.is_ok]
        · intro it it' l out r n
          simp [list.List.release_loop.body, n]
        · rintro _ ⟨r, l', out', rfl, same, t⟩
          refine ⟨⟨same.1.trans (by rw [a2]), same.2.trans (by rw [a2])⟩, ?_⟩
          subst hz
          revert t
          cases r <;> cases z <;> simp only [Except.map, imp_self]
          rintro ⟨b1, b2, b3, b4, b5, b6⟩
          exact ⟨b1, by rw [b2, a3, List.append_assoc], by rw [b3, a2], by rw [b4, acc, lw], by omega, b6⟩

theorem mid_of {p j} {l : list.List} (h : FitList p j (opened l)) {v : alloc.vec.Vec U8} (hv : v.val.length = 64) :
    Mid p j { l with shown := v } := by
  refine ⟨h.signers, by simpa [opened, elsK] using h.points, ⟨by simpa [opened] using h.picks.1, by simpa [opened] using h.picks.2.1,
    fun y hy => ?_⟩, ⟨by simpa [opened] using h.numbers.1, fun v hv => h.numbers.2 _ (List.mem_map_of_mem hv)⟩, hv⟩
  obtain ⟨x, e, fit⟩ := h.picks.2.2 _ (List.mem_map_of_mem hy)
  exact ⟨x, (taken_iff _ _).1 e, fit⟩
theorem fit_of {p j} {l : list.List} (h : Mid p j l)
    (ha : if Three p then l.accept.val.length ≤ l.picks.val.length else l.accept.val.length = l.picks.val.length)
    (hs : 0 < l.steps.val ∧ l.steps.val ≤ l.picks.val.length + l.accept.val.length) (hr : Rested p l) : FitList p j (opened l) := by
  refine ⟨h.signers, by simpa [opened, elsK] using h.points, ⟨by simpa [opened] using h.picks.1, by simpa [opened] using h.picks.2.1,
    fun y hy => ?_⟩, ⟨by simpa [opened] using h.numbers.1, fun v hv => ?_⟩, by simpa [opened] using ha, ⟨by simpa [opened] using hs.2, ?_⟩,
    hr.1, by simpa [opened, owned] using hr.2⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    obtain ⟨x, e, fit⟩ := h.picks.2.2 r hr
    exact ⟨x, (taken_iff _ _).2 e, fit⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    exact h.numbers.2 r hr
  · rw [if_neg (show (opened l).steps ≠ 0 from hs.1.ne')]; simpa [opened] using h.shown

/-- Masking kits changes no mark of an attempt, and keeps the shape of memory. -/
theorem marked_attemptMark (o : Opened) (s : Store) (i c : ℕ) (y : Ident) : (o.marked s i c).attemptMark y = s.attemptMark y := by
  unfold Opened.marked
  generalize (o.positions.drop i).take c = L
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih, Holder.attemptMark_markKit]
theorem marked_fit {p : Profile} (o : Opened) (s : Store) (i c : ℕ) (h : FitStock p s) : FitStock p (o.marked s i c) := by
  unfold Opened.marked
  generalize (o.positions.drop i).take c = L
  induction L generalizing s with
  | nil => exact h
  | cons x L ih =>
    rw [List.foldl_cons]
    exact ih _ (Holder.Fol.fit (A := fun _ _ => False) (K := fun _ _ => True)
      (Holder.fol_markKit s x.2 _ fun _ _ _ _ => .inr trivial) (fun _ _ h => h.elim) h)
theorem committed_of {m : Store} {o o' : Opened} (h : Committed m o) (e : o'.positions = o.positions) : Committed m o' :=
  fun x hx => h x (e ▸ hx)

theorem pos_iff (k : Usize) : k > 0#usize ↔ 0 < k.val := by constructor <;> intro <;> scalar_tac

omit X in
theorem due_spec (l : list.List) (p : Profile) (c : Usize) (acc : l.accept.val.length ≤ l.picks.val.length) :
    list.List.due l p c ⦃ k => k.val = if Three p then l.picks.val.length - l.accept.val.length else c.val ⦄ := by
  unfold list.List.due
  refine spec_bind (three_spec p) fun b hb => ?_
  split <;> rename_i c0
  · rw [if_pos (hb.1 c0)]; step*
  · rw [if_neg (mt hb.2 c0), spec_ok]
theorem step_spec : Steps := by
  intro aes hX s hs l st c reply out p h hm hc c8 ho x e
  have W := hX.words
  have := umax W
  have sizes := wide_sizes hs.row
  have body := body_le hs.row
  have acc : l.accept.val.length ≤ l.picks.val.length := by
    have := h.accept; simp only [opened, List.length_map] at this; split at this <;> omega
  have few : l.picks.val.length ≤ l.positions.val.length ∧ l.positions.val.length ≤ 16 := by simpa [opened] using And.intro h.picks.1 h.picks.2.1
  have steps : l.steps.val ≤ l.picks.val.length + l.accept.val.length := by simpa [opened] using h.steps.1
  have stop (e : Abort) (y : list.List × stock.Stock × alloc.vec.Vec U8) : (do
      let r ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) (.Err e)
      ok (r, y)) = ok (.Err e, y) := by
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  rw [step_eq] at e
  unfold list.List.step
  obtain ⟨t, et⟩ : ∃ t, toldOf (opened l) c.val (bytes reply.val) = some t := by
    obtain ⟨_, e, -⟩ | ⟨_, e, -⟩ := bind_some.1 e <;> exact ⟨_, e⟩
  refine spec_bind (told_spec W l c reply c8 acc (by omega) et) fun r hr => ?_
  rw [et] at e
  cases r with
  | Err e' =>
    cases t with
    | ok => exact hr.elim
    | error =>
      obtain rfl := try_inj.1 e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, stop]
      exact (spec_ok _).2 ⟨hr, rfl, rfl, rfl⟩
  | Ok told =>
  cases t with
  | error => exact hr.elim
  | ok t =>
  obtain rfl : nats told.val = t := hr
  obtain ⟨t1, t2, t3, t4, t5⟩ := toldOf_ok h et
  simp only [opened, List.length_map, nats_length, bytes_length] at t1 t2 t3 t4
  change afterTold _ _ _ _ _ _ _ = _ at e
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (due_spec l p c acc) fun k hk => ?_
  refine spec_bind (Pₘ := fun v => bytes v.val = (if (opened l).steps = 0 then bytes reply.val else (opened l).shown) ∧ v.val.length = 64) ?_
    fun v ⟨ev, lv⟩ => ?_
  · have := h.steps.2
    split <;> rename_i c0
    · have c0 : l.steps.val = 0 := by scalar_tac
      exact spec_mono (to_vec_spec reply) fun v hv => ⟨by rw [hv, if_pos (show (opened l).steps = 0 from c0)], hv ▸ t3 c0⟩
    · have c0 : (opened l).steps ≠ 0 := fun h => c0 (UScalar.eq_of_val_eq h)
      rw [if_neg c0] at this ⊢
      exact (spec_ok _).2 ⟨rfl, by simpa [opened] using this⟩
  have e0 : opened { l with shown := v } = { opened l with shown := if (opened l).steps = 0 then bytes reply.val else (opened l).shown } := by
    rw [← ev]; rfl
  rw [afterTold, ← e0, show (opened l).picks.length = l.picks.val.length by simp [opened]] at e
  obtain ⟨a, ea⟩ : ∃ a, (opened { l with shown := v }).inTurn (Opened.pickAt s st.val) (List.range' l.picks.val.length c.val) = some a := by
    obtain ⟨_, e, -⟩ | ⟨_, e, -⟩ := bind_some.1 e <;> exact ⟨_, e⟩
  refine spec_bind (pick_spec hX s hs st { l with shown := v } c hm hc (mid_of h lv) t1 ea) fun ⟨r, l1⟩ ⟨same, hr⟩ => ?_
  rw [ea] at e
  cases r with
  | Err e' =>
    cases a with
    | ok => exact hr.elim
    | error =>
      obtain rfl := try_inj.1 e
      simp only [uncurry_apply_pair, bind_tc_ok, stop]
      exact (spec_ok _).2 ⟨hr, rfl, same.1, same.2⟩
  | Ok challenges =>
  cases a with
  | error => exact hr.elim
  | ok a =>
  obtain ⟨a1, a2, mid, a3, a4, -⟩ := hr
  obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
  have k1 : l1.steps = l.steps ∧ l1.d = l.d ∧ l1.accept = l.accept := by rw [a3]; exact ⟨rfl, rfl, rfl⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (Proof.step_spec l1.d c challenges.deref reply) fun d hd => ?_
  refine spec_bind (Usize.add_spec (x := l1.steps) (y := 1#usize) (by rw [k1.1]; show l.steps.val + 1 ≤ _; omega)) fun n hn => ?_
  have hn : n.val = l.steps.val + 1 := by rw [hn, k1.1]; rfl
  let l2 : list.List := { l1 with d := d, steps := n }
  have e2 : opened l2 = { a.1 with d := stepDigest (opened l).d c.val a.2 (bytes reply.val), steps := (opened l).steps + 1 } := by
    rw [← a1, ← a2]; simp only [l2, opened, hd, hn, k1.2.1, deref_val]
  have mid2 : Mid p s.share.me.val l2 := ⟨mid.signers, mid.points, mid.picks, mid.numbers, mid.shown⟩
  dsimp only at e a4
  rw [← e2] at e
  have k16 : k.val ≤ 16 := by rw [hk]; split <;> omega
  step as ⟨i1, f1⟩
  refine spec_bind (body_bytes_on p W hs.row) fun i2 f2 => ?_
  have := Nat.mul_le_mul k16 (show i2.val ≤ 4000 from f2 ▸ body)
  step as ⟨i3, f3⟩
  step as ⟨i4, f4⟩
  step as ⟨i5, f5⟩
  step as ⟨i6, f6⟩
  step as ⟨i7, f7⟩
  step as ⟨o1, g1⟩
  subst g1
  have rest : Rested p l2 := by
    have := h.rests
    simp only [opened, owned, List.length_map] at this
    simp only [Rested, l2]
    rw [a3]; exact this
  refine spec_bind (Pₘ := fun (y : list.List × alloc.vec.Vec U8) => bytes y.2.val = bytes o1.val ++ (if (opened l).accept = [] ∧ 0 < k.val then (opened l2).coinKeys s else []) ∧
    y.2.val.length ≤ o1.val.length + 672 ∧ opened y.1 = (if (opened l).accept = [] ∧ 0 < k.val then (opened l2).tagged s else opened l2) ∧
    y.1 = { l2 with chain := y.1.chain, own := y.1.own }) ?_ fun ⟨l2', o2⟩ ⟨g2, l2'', et, same2⟩ => ?_
  · have z : (opened l).accept = [] ↔ l.accept.len = 0#usize := by simp [opened, UScalar.eq_equiv]
    split <;> rename_i c0
    · split <;> rename_i c1
      · simp only [if_pos (And.intro (z.2 c0) ((pos_iff k).1 c1))]
        exact spec_bind (keys_spec W s hs l2 o1 mid.signers mid.points mid.shown (by omega)) fun r hr =>
          spec_bind (start_chain_spec W s hs l2 mid.signers) fun l' hl => (spec_ok _).2 ⟨hr.1, by rw [grown hr.1, hr.2]; omega, hl⟩
      · simp only [if_neg fun h : _ ∧ _ => c1 ((pos_iff k).2 h.2)]; exact (spec_ok _).2 ⟨by simp, by simp, rfl, rfl⟩
    · simp only [if_neg fun h : _ ∧ _ => c0 (z.1 h.1)]; exact (spec_ok _).2 ⟨by simp, by simp, rfl, rfl⟩
  dsimp only at g2 l2'' et same2
  rw [show (opened l).accept.length = l.accept.val.length by simp [opened], ← hk, ← et] at e
  generalize (if (opened l).accept = [] ∧ 0 < k.val then (opened l2).coinKeys s else []) = keys at e g2
  have lk := grown g2
  obtain ⟨ch, own, rfl⟩ : ∃ ch own, l2' = { l2 with chain := ch, own := own } := ⟨_, _, same2⟩
  clear same2 et e2
  replace mid2 : Mid p s.share.me.val { l2 with chain := ch, own := own } := ⟨mid.signers, mid.points, mid.picks, mid.numbers, mid.shown⟩
  replace rest : Rested p { l2 with chain := ch, own := own } := rest
  set l2' : list.List := { l2 with chain := ch, own := own } with hl2
  rw [uncurry_apply_pair]
  rw [ne_of_eq _ (form_eq _ _), bind_tc_ok]
  by_cases h3 : Three p
  · rw [if_pos h3] at e hk
    rw [if_neg (by simpa [Three, p] using h3)]
    have pos : (opened l2').positions = (opened l).positions := by simp only [opened, l2', l2, same.2]
    obtain ⟨y, ey⟩ : ∃ y, (opened l2').release aes s st.val (nats told.val) = some y := by
      obtain ⟨_, e, -⟩ | ⟨_, e, -⟩ := bind_some.1 e <;> exact ⟨_, e⟩
    have last (l3 : list.List) (o3 : alloc.vec.Vec U8) (y : Opened × Bytes) (ey : (opened l2').release aes s st.val (nats told.val) = some (.ok y))
        (b1 : opened l3 = y.1) (b2 : bytes o3.val = bytes o2.val ++ y.2) (b3 : l3 = { l2' with chain := l3.chain, accept := l3.accept, rests := l3.rests })
        (b4 : l3.accept.val.length = l.picks.val.length) (b5 : o3.val.length ≤ o2.val.length + 65000) (b6 : Rested p l3) : (do
          let (stock2, out4) ← list.List.masks l3 s st l.picks.len o3
          ok (core.result.Result.Ok (), l3, stock2, out4)) ⦃ r l' st' out' => match (generalizing := false) r, x with
            | .Ok (), .ok y => bytes out'.val = bytes o1.val ++ y.1 ∧ y.1.length < 2 ^ 17 ∧ opened l' = y.2.1 ∧ st'.val = y.2.2 ∧
              FitList p s.share.me.val y.2.1 ∧ FitStock p y.2.2 ∧ Committed y.2.2 y.2.1
            | .Err e, .error e' => e = e' ∧ st' = st ∧ l'.coin = l.coin ∧ l'.positions = l.positions
            | _, _ => False ⦄ := by
      rw [ey] at e
      obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
      obtain ⟨_, e1, -⟩ | ⟨z, e1, e⟩ := bind_some.1 e
      · obtain ⟨_, -, ⟨⟩⟩ := drawn_some.1 e1
      obtain rfl := pure_some.1 e
      have mid3 : Mid p s.share.me.val l3 := by rw [b3]; exact ⟨mid.signers, mid.points, mid.picks, mid.numbers, mid.shown⟩
      have p3 : l3.picks = l1.picks ∧ l3.steps = n := by rw [b3]; exact ⟨rfl, rfl⟩
      refine spec_bind (masks_spec W s hs st l3 l.picks.len c.val o3 (y := z) mid3 h3 (by rw [p3.1]; simpa using a4) (by omega)
        (by rw [b3]; exact drawn_ok.1 e1)) fun ⟨st', o4⟩ ⟨m1, m2, m3⟩ => (spec_ok _).2 ⟨by rw [m2, b2, g2]; simp, ?_, b1, ?_, ?_,
          marked_fit _ _ _ _ hm, ?_⟩
      · have := grown b2; simp only [List.length_append]; omega
      · rw [m1, Opened.marked, Opened.marked, ← pos, b3]; simp [opened]
      · rw [← b1]; exact fit_of mid3 (by rw [if_pos h3, b4, p3.1]; omega) (by rw [p3.2, p3.1, b4]; omega) b6
      · refine committed_of (fun x hx => ?_) (show (opened l3).positions = (opened l).positions by rw [b3]; simp [opened, l2', l2, same.2])
          |> fun h => b1 ▸ h
        rw [marked_attemptMark]; exact hc x hx
    split <;> rename_i c0 <;> rw [pos_iff] at c0
    · refine spec_bind (release_spec hX s hs st l2' told.deref o2 (x := y) hm h3 mid2 (by simp [l2', l2, k1.2.2]; omega) (by rw [deref_val]; omega)
        (by rw [deref_val]; exact Large.redP_of_nats t5) (by omega) rest (by rwa [deref_val])) fun ⟨r, l3, o3⟩ ⟨same', t⟩ => ?_
      cases r with
      | Err e' =>
        cases y with
        | ok => exact t.elim
        | error =>
          rw [ey] at e
          obtain rfl := try_inj.1 e
          simp only [uncurry_apply_pair, bind_tc_ok, stop]
          exact (spec_ok _).2 ⟨t, rfl, same'.1.trans same.1, same'.2.trans same.2⟩
      | Ok =>
        cases y with
        | error => exact t.elim
        | ok y =>
          simp only [uncurry_apply_pair, bind_tc_ok]
          exact last l3 o3 y ey t.1 t.2.1 t.2.2.1 (by rw [t.2.2.2.1]; simp [l2', l2, k1.2.2]; omega) t.2.2.2.2.1 t.2.2.2.2.2
    · have : told.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact last l2' o2 (opened l2', []) (by rw [this]; rfl) rfl (by simp) rfl (by simp only [l2', l2, k1.2.2]; omega) (by omega) rest
  · rw [if_neg h3] at e hk
    rw [if_pos (by simpa [Three, p] using h3)]
    have two := h.accept
    simp only [if_neg h3, opened, List.length_map] at two
    obtain ⟨y, ey⟩ : ∃ y, (opened l2').inTurn (fun o _ => o.bodyTwo s st.val) (List.range c.val) = some y := by
      obtain ⟨_, e, -⟩ | ⟨_, e, -⟩ := bind_some.1 e <;> exact ⟨_, e⟩
    refine spec_bind (answer_spec W s hs st l2' o2 c.val hm h3 mid2 (by simp only [l2', l2, k1.2.2]; omega) (by omega) rest ey)
      fun ⟨r, l3, o3⟩ ⟨same', t⟩ => (spec_ok _).2 ?_
    rw [ey] at e
    cases r with
    | Err e' =>
      cases y with
      | ok => exact t.elim
      | error => obtain rfl := try_inj.1 e; exact ⟨t, rfl, same'.1.trans same.1, same'.2.trans same.2⟩
    | Ok =>
      cases y with
      | error => exact t.elim
      | ok y =>
        obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
        obtain rfl := pure_some.1 e
        obtain ⟨b1, b2, b⟩ := t
        have p3 : l3.picks = l1.picks ∧ l3.steps = n := by rw [b.1]; exact ⟨rfl, rfl⟩
        have b4 : l3.accept.val.length = l.accept.val.length + c.val := by rw [b.2.1]; simp only [l2', l2, k1.2.2]
        refine ⟨by rw [b2, g2, List.append_assoc], ?_, b1, rfl, ?_, hm,
          b1 ▸ committed_of hc (show (opened l3).positions = (opened l).positions by rw [b.1]; simp [opened, l2', l2, same.2])⟩
        · have := grown b2
          have := b.2.2.1
          simp only [List.length_append]; omega
        · rw [← b1]; exact fit_of (mid2.sending b) (by rw [if_neg h3, b4, p3.1]; omega) (by rw [p3.2, p3.1, b4]; omega) b.2.2.2

theorem digest_eq (a b : Digest) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  rw [array_eq]; exact congrArg ok (decide_eq_decide.2 Shelf.bytes_eq.symm)
theorem waits_spec : Waits := by
  intro W s l o p
  refine ⟨?_, fun d => ⟨?_, fun S μ => ?_⟩, fun c reply h c8 => ?_⟩
  · unfold list.List.waiting
    split <;> rename_i c <;> simp [o, opened, c, waitingNames]
  · unfold list.List.named
    rw [digest_eq]; simp [o, opened]
  · unfold list.List.approve list.List.named
    simp only [digest_eq, holds_eq, bind_tc_ok, rule.APPROVED_LIST, rule.APPROVED_MESSAGE]
    step as ⟨i, _⟩
    step as ⟨i, _⟩
    by_cases a : l.unapproved = true <;> by_cases b : l.first.val = d.val <;> by_cases c : l.mu.val = μ.val <;> by_cases e : l.signers.val = S.val <;>
      simp [o, opened, Opened.Lacks, UScalar.eq_equiv, a, b, c, e]
  · have acc : l.accept.val.length ≤ l.picks.val.length := by
      have := h.accept; simp only [o, opened, List.length_map] at this; split at this <;> omega
    have few : l.picks.val.length ≤ 16 := by have := h.picks.1.trans h.picks.2.1; simpa [o, opened] using this
    refine ⟨?_, ?_, fun n _ _ => untested n⟩
    · unfold list.List.holds_back Opened.HoldsBack Opened.due
      split <;> rename_i c0
      · refine spec_bind (due_spec l _ c acc) fun k hk => ?_
        have e : (if Three p then o.picks.length - o.accept.length else c.val) = k.val := by rw [hk]; simp [o, opened, p]
        rw [e]
        split <;> rename_i c1
        · simp only [holds_eq, rule.APPROVAL]
          step as ⟨i, _⟩
          exact ⟨fun _ => ⟨c0, by scalar_tac⟩, fun _ => trivial⟩
        · simp; intro; scalar_tac
      · simp [o, opened, c0]
    · unfold list.List.fits
      rcases toldOf_tested (o := o) (c := c.val) (reply := bytes reply.val) with ⟨y, t, e⟩ | ⟨y, e⟩ <;>
        refine spec_bind (told_spec W l c reply c8 acc few e) fun r hr => ?_ <;> cases r <;>
        first | exact hr.elim | simp [core.result.Result.is_ok, y]

end Refine.Frazil.Proof.Lists
