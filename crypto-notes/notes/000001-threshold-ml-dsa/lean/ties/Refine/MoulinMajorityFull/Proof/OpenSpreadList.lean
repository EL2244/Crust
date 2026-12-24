import Refine.MoulinMajorityFull.Proof.OpenSpread
import Refine.MoulinMajorityFull.Proof.StartSeam
import MoulinMajority.Proof.FlowStBasic
open Common MoulinMajority MoulinMajority.Check
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {S : Type}
variable {F Self : Type} {m : ℕ} [Fact m.Prime]
variable (OpI : open.Opens F) (L : Laws OpI.fieldScalarInst m) (I : open.Opener Self) (line : Self → Line)
  (p : Role G S) (Rel : Self → S → Prop) (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
  (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool → Step → Prop)
  (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop)

omit X in
theorem spread_eq_head (t : MoulinMajority.Task G) (i : Party G) (n : ℕ × ℕ) (xv : OutputShares → Vals) (step : Step) :
    openBatched t i n xv 0 step = spreadHead t n xv step >>= fun own =>
      (do let c ← fitted t.parties t.f (← listing i t.parties t.parties fun o => cat (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (own 0) ((0 : OutputShares → Vals) o))
          pure (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c 0))) := by
  simp only [openBatched, spreadHead, PartySteps.st_bind_assoc]
  rfl

omit X [Fact m.Prime] in
theorem open_meets_exec {T L β : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {c : Aeneas.Std.Result (T × L)} {p : Prg β} {l : Line} {R : T → L → β → Prop} (h : Meets X line kind c p l R) :
    Meets X line kind c p l (fun t L' b => R t L' b ∧ ∃ l', exec X p.run l = (.ok (.ok b), l')) := by
  intro hb
  have h1 := h hb
  revert h1
  split
  · rename_i b l' he
    rintro ⟨t, L', hc, hl, hR⟩
    exact ⟨t, L', hc, hl, hR, l', he⟩
  all_goals exact id

omit X [Fact m.Prime] in
theorem open_meets_bind_pair {T T₁ L β γ : Type} {X : Tables} {line : L → Line} {kind₁ : T₁ → Halt → Prop}
    {kind : T → Halt → Prop} {R₁ : T₁ → L → γ → Prop} {R : T → L → β → Prop} {c₁ : Aeneas.Std.Result (T₁ × L)}
    {k : T₁ → L → Aeneas.Std.Result (T × L)} {p : Prg γ} {f : γ → Prg β} {l : Line}
    (h₁ : Meets X line kind₁ c₁ p l R₁) (hok : ∀ t L₁ a, R₁ t L₁ a → Meets X line kind (k t L₁) (f a) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', k t L₁ = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (c₁ >>= uncurry k) (p >>= f) l R :=
  meets_bind h₁ hok herr

omit X [Fact m.Prime] in
theorem take_flatMap_range {K : Type} [_root_.Field K] (Fn : ℕ → ℕ → K) (g s count : ℕ) (hs : 0 < s) (hc : count ≤ g * s) :
    ((List.range g).flatMap fun c => (List.range s).map fun r => Fn r c).take count =
      (List.range count).map fun k => Fn (k % s) (k / s) := by
  have hlen : ((List.range g).flatMap fun c => (List.range s).map fun r => Fn r c).length = g * s := by
    rw [List.length_flatMap]; simp [List.sum_replicate]
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro k h1 h2
    have hk : k < count := by simpa using h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    have hks : k / s < g := by
      rw [Nat.div_lt_iff_lt_mul hs]; omega
    have e := flatten_getD (rows := (List.range g).map fun c => (List.range s).map fun r => Fn r c) (c := s)
      (by intro row hr; simp only [List.mem_map, List.mem_range] at hr; obtain ⟨c, _, rfl⟩ := hr; simp)
      (i := k / s) (g := k % s) (by simpa using hks) (Nat.mod_lt _ hs)
    rw [Nat.div_add_mod] at e
    rw [← List.getD_eq_getElem _ (0 : K)]
    unfold List.flatMap
    rw [e]
    simp [hks, Nat.mod_lt _ hs]
theorem open_spread_and_list_meets
    (hI : RunningCore X.toTables I.prepRunningInst line p Rel ridOf taskOf member Flight Out)
    (h : Half m) {t : MoulinMajority.Task G} {i : Party G} {cr : quorum.Quorum} (hO : PartyIs I cr t (fun q => ∃ σ, Rel q σ))
    (hmis : ∀ q (rows : Slice F) (first : Usize) s', Rel q s' → I.misfits OpI q rows first ⦃ q' => Rel q' s' ∧ line q' = line q ⦄)
    (hafter : ∀ e li sp (s' : S), ∃ s'', (p.after e li sp).run s' = pure ((), s'') ∧ ∀ x', Rel x' s' → Rel x' s'')
    (hmeet : ∀ q (a b : Slice F) s', Rel q s' → I.meet OpI.fieldScalarInst q a b ⦃ r => r.1 = .Ok () ∧ Rel r.2 s' ∧ line r.2 = line q ⦄)
    {x : Self} {s : S} (hx : Rel x s) {keep : OutputShares} {serve : (y : Ask) → StateT S Prg y.Ans}
    {n : ℕ × ℕ} {xv : OutputShares → Vals} {step : Step} (sp li : wire.Name)
    (points : secret.Secret (alloc.vec.Vec F)) (count : Usize)
    (hF : ∀ fs dt, Formed OpI (.Spread (sp)) count points fs dt →
      Flight fs dt s (spreadBody t n xv keep) t.parties true true step)
    (hq : ∀ fs dt l' s' y, Formed OpI (.Spread (sp)) count points fs dt →
      exec X.toTables ((p.head (spreadBody t n xv keep) t.parties true true step).run s).run (line x) =
        (.ok (.ok (.done y, s')), l') → p.Quiet Rel y s')
    (hv : ∀ fs dt ld s' y, Formed OpI (.Spread (sp)) count points fs dt → Out fs ld s' y →
      (∀ j k, h.other (y.lst j k)) ∧ (∀ j k, groupsN count.val t.f ≤ k → y.lst j k = 0) ∧
      ∀ x' σ', Rel x' σ' → I.spread_rows OpI.fieldScalarInst x' ld 0#usize (alloc.vec.Vec.deref points) ⦃ rows =>
        Goods L rows.val ∧ rows.val.map L.val = (List.range t.partyList.length).flatMap fun k =>
          rowAt h t y k (groupsN count.val t.f) ⦄)
    (hF2 : ∀ x' s' own sy fs dt l₀, exec X.toTables ((lateP p keep serve (spreadHead t n xv step)).run s).run (line x) = (.ok (.ok (.done own, s')), l₀) →
      Rel x' s' → sy.values.val.map L.val = halfRow h (own 0) (groupsN count.val t.f) → Goods L sy.values.val →
      FormedSymbols OpI (li) cr count sy fs dt →
      Flight fs dt s' (symbolsBody t i n own) t.parties (i ∈ t.parties) false .other)
    (hq2 : ∀ x' s' own sy fs dt l₀ l' s'' y, exec X.toTables ((lateP p keep serve (spreadHead t n xv step)).run s).run (line x) = (.ok (.ok (.done own, s')), l₀) →
      Rel x' s' → sy.values.val.map L.val = halfRow h (own 0) (groupsN count.val t.f) → Goods L sy.values.val →
      FormedSymbols OpI (li) cr count sy fs dt →
      exec X.toTables ((p.head (symbolsBody t i n own) t.parties (i ∈ t.parties) false .other).run s').run (line x') =
        (.ok (.ok (.done y, s'')), l') → p.Quiet Rel y s'')
    (hv2 : ∀ sy fs dt ld s' y, FormedSymbols OpI (li) cr count sy fs dt → Out fs ld s' y →
      (∀ j k, h.other (y.lst j k)) ∧ (∀ j k, groupsN count.val t.f ≤ k → y.lst j k = 0) ∧
      ∀ q : Usize, q.val < t.partyList.length → ∀ out : alloc.vec.Vec F, Goods L out.val →
        out.val.length + groupsN count.val t.f ≤ Usize.max →
        open.append_entry OpI.fieldScalarInst out ld cr 0#usize 0#usize q ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
          l.map L.val = rowAt h t y q.val (groupsN count.val t.f) ⦄)
    {b : U32} (hB : OpI.fieldScalarInst.BITS = ok b) (hb : b.val ≤ 64) (hpts : Goods L points.val)
    (hfp : points.val.length * b.val ≤ Usize.max) (hfg : groupsN count.val t.f * b.val ≤ Usize.max) (hn : h.cnt n = count.val)
    (hc : (count.val + t.f + 1) * t.partyList.length < 2 ^ 32)
    (hm : (count.val + t.f + 1) * t.partyList.length * t.partyList.length ≤ Usize.max) :
    Meets X.toTables line endKind (open.spread_and_list OpI I x (Array.make 2#usize [sp, li] (by simp)) points count)
      ((lateP p keep serve (openBatched t i n xv 0 step)).run s) (line x)
      fun r x' v => Rel x' v.2 ∧ ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ Goods L vals.val ∧
        vals.val.map L.val = halfRow h y.1 count.val  := by
  have hf1 := f_lt_olds hO.task
  unfold open.spread_and_list
  have e0 : (Array.make 2#usize [sp, li] (by simp))[0#usize]? = some sp := by rfl
  have e1 : (Array.make 2#usize [sp, li] (by simp))[1#usize]? = some li := by rfl
  simp only [Array.index_usize, e0, e1, bind_tc_ok]
  have hg : groupsN count.val t.f ≤ count.val + t.f + 1 := by
    rw [groupsN_eq_per]; unfold ceilDiv
    exact le_trans (Nat.div_le_self _ _) (by omega)
  have hc1 : groupsN count.val t.f * t.partyList.length < 2 ^ 32 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hg) hc
  have hm1 : groupsN count.val t.f * t.partyList.length * t.partyList.length ≤ Usize.max :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)) hm
  rw [spread_eq_head, lateP_bind, StateT.run_bind]
  refine open_meets_bind_pair (open_meets_exec (open_spread_meets OpI L I line p Rel ridOf taskOf member Flight Out hI h hO hmis hafter hx sp
    points count hF hq hv hB hb hpts hfp hc1 hm1)) ?_ ?_
  · rintro r L₁ ⟨v1, σ1⟩ ⟨⟨hR1, sy, own, rfl, hv1, hcnt, hgs, hsy⟩, l₁, hex⟩
    simp only at hv1
    subst hv1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨a, ha1, ha⟩ := spec_imp_exists (hO.quorum_eq L₁ ⟨σ1, hR1⟩)
    rw [ha1, bind_tc_ok]
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ha, bind_tc_ok]
    have hsmall := hO.small
    unfold Small at hsmall
    have hcrf : cr.f.val = t.f := hO.is.f
    obtain ⟨v, hv0, hvc, hvb, hvm⟩ := spec_imp_exists (open_symbol_form_spec OpI.fieldScalarInst L hB cr count (by omega))
    rw [hv0, bind_tc_ok]
    simp only [Std.lift, bind_tc_ok]
    obtain ⟨f, hf0, -⟩ := spec_imp_exists (field_of_spec (wire.Route.Echo li) (alloc.slice.Slice.into_vec (Array.make 1#usize [v] (by simp)).to_slice))
    rw [hf0, bind_tc_ok]
    have hsyl : sy.values.val.length = groupsN count.val t.f := by
      have := congrArg List.length hsy; simpa [halfRow] using this
    obtain ⟨e, he0, -⟩ := spec_imp_exists (open_entry_spec OpI L hB hb sy hgs (by rw [hsyl]; exact hfg))
    rw [he0, bind_tc_ok]
    have hformed : FormedSymbols OpI li cr count sy (alloc.slice.Slice.into_vec (Array.make 1#usize [f] (by simp)).to_slice)
        (alloc.slice.Slice.into_vec (Array.make 1#usize [e] (by simp)).to_slice) := by
      refine ⟨v, f, e, hv0, ?_, he0, rfl, rfl⟩
      rw [← hf0]; congr 1
    have hland := landsLate_after (keep := keep) hI
      (Outgoing.mk (fun _ => symbolsBody t i n own) t.parties (decide (i ∈ t.parties)) false .other) hR1
      (hF2 L₁ σ1 own sy _ _ l₁ hex hR1 hsy hgs hformed) (fun l' s' y => hq2 L₁ σ1 own sy _ _ l₁ l' s' y hex hR1 hsy hgs hformed)
      (fun s' => hafter _ _ _ s')
    refine meets_round_late hland ?_ ?_
    · rintro d L₂ r l σ2 ⟨hR2, y, s'', hOut, rfl, rfl⟩
      simp only [bind_tc_ok, PartySteps.bind, Function.comp]
      obtain ⟨hz, hcz, hE⟩ := hv2 sy _ _ d s'' y hformed hOut
      unfold open.Symbols.open_at
      obtain ⟨a2, ha21, ha2⟩ := spec_imp_exists (hO.quorum_eq L₂ ⟨σ2, hR2⟩)
      rw [ha21, bind_tc_ok]
      simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ha2, bind_tc_ok]
      obtain ⟨rg, hrg, hr1, hr2⟩ := spec_imp_exists (quorum_places_spec hO.is hO.small Side.Old)
      rw [hrg, bind_tc_ok]
      simp only [placesOf] at hr1 hr2
      have hroom : ((List.range (rg.end.val - rg.start.val)).map fun k => (rowAt h t y k (groupsN count.val t.f)).length).sum
          ≤ Usize.max := by
        rw [← List.length_flatMap, hr1, hr2, Nat.sub_zero, range_flatMap_rowAt, rowsOf_length]
        exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)) hm)
      obtain ⟨rows, hrw, hgr, hrows⟩ := spec_imp_exists (open_rows_at_spec L d cr 0#usize 0#usize rg
        (fun k => rowAt h t y k (groupsN count.val t.f))
        (fun q hq1 hq2 out hout hroom' => by
          rw [hr1, Nat.sub_zero] at *
          exact hE q (by omega) out hout (by simpa [rowAt, List.getElem?_eq_getElem (show q.val < t.partyList.length by omega), halfRow_length] using hroom'))
        hroom)
      rw [hrw, bind_tc_ok]
      rw [hr1, hr2, Nat.sub_zero, range_flatMap_rowAt] at hrows
      have hrl : rows.val.length = groupsN count.val t.f * t.partyList.length := by
        rw [← List.length_map L.val, hrows, rowsOf_length]
      have hpos : 0 < t.partyList.length := by omega
      obtain ⟨⟨res, L₃⟩, heq, hpost, hinv⟩ := spec_imp_exists (open_opened_spec OpI I L
        (fun q => Rel q σ2 ∧ line q = line L₂) (hO.mono fun q hq => ⟨σ2, hq.1⟩)
        (fun q a b hq' => spec_mono (hmeet q a b σ2 hq'.1) fun r hr => ⟨hr.1, hr.2.1, hr.2.2.trans hq'.2⟩)
        sy L₂ ⟨hR2, rfl⟩ rows hgr (by rw [hrl, Nat.mul_div_cancel _ hpos]) (by rw [hrl]; exact hc1)
        (by rw [hrl]; exact hm1))
      rw [heq]
      rw [hrows] at hpost
      have hnone := land_coef_none (count := groupsN count.val t.f) h hO.ok hO.task hz hcz
      cases hfit : fit G.point t.parties t.f y.lst with
      | none =>
        rw [show (lateP p keep serve (do
            let c ← fitted t.parties t.f y.lst
            pure (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c 0)))).run σ2
            = (halt .fail : Prg _) by simp only [fitted, hfit, Option.elim]; rfl]
        cases res with
        | Ok v => exact absurd (hnone.1 hpost.1) (by simp [hfit])
        | Err e =>
          obtain ⟨-, rfl⟩ := hpost
          exact meets_halt rfl hinv.2 (by simp [endKind])
      | some c =>
        rw [show (lateP p keep serve (do
            let c ← fitted t.parties t.f y.lst
            pure (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c 0)))).run σ2
            = (pure (Last.done (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)),
                skip (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c 0)), σ2) : Prg _) by simp only [fitted, hfit, Option.elim]; rfl]
        cases res with
        | Err e => exact absurd (hnone.2 (by simp [hfit])) hpost.1
        | Ok v =>
          obtain ⟨-, hgv, hval⟩ := hpost
          have hGc : count.val ≤ groupsN count.val t.f * (t.f + 1) := by
            by_contra hlt
            have := (PointsSym.lt_groupsN (n := count.val) (f := t.f) (g := groupsN count.val t.f)).2 (by
              rw [mul_comm]; omega)
            exact lt_irrefl _ this
          refine meets_pure rfl hinv.2 ⟨hinv.1, v, _, rfl, rfl, hgv, ?_⟩
          rw [hval, land_coef_values h hO.ok hO.task hz hfit, hcnt,
            take_flatMap_range (fun r g => h.get (c r g)) _ (t.f + 1) count.val (by omega) hGc]
          unfold halfRow
          refine List.map_congr_left fun k hk => ?_
          rw [h.cut_get, if_pos (by rw [hn]; simpa using hk)]
    · intro e L'
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · intro r L₁ hh he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he

end Refine.MoulinMajorityFull
