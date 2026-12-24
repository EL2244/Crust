import Refine.Frazil.Proof.Keygen.Bytes
import Refine.Frazil.Proof.Keygen.Program
import Refine.SeedEngine.Proof.Ended
import Refine.SeedEngine.Proof.Galois
import Refine.SeedEngine.Proof.Setup.Start
/-! # The first and the last call of a holder, and the coordinator -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.profile (Profile)
open frazil.keygen (Host)
open seed_engine (Abort)
open seed_engine.run (Run)
open Refine.SeedEngine (Words64 Fit FitBy digest q Fq Red GR Under coordsG Degree)
open Refine.SeedEngine.Large (P RedP)
open Refine.SeedEngine.Proof (drawSalt_spec bytesSalt_spec nameRequest_spec encodeRequest_spec)
open Refine.Frazil.Proof

theorem passed_on {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem listed_eq (W : Words64) (k : seed_engine.keys.Keys) {kems} (h : Capped kems) :
    keygen.listed k kems = ok (decide (Among k (owned kems.val))) := by
  refine (spec_imp_exists (m := keygen.listed k kems) (P := fun r => r = true ↔ Among k (owned kems.val)) ?_).elim fun _ h => by
    rw [h.1, Bool.eq_iff_iff.2 (h.2.trans decide_eq_true_iff.symm)]
  have lm : (owned kems.val).length = kems.val.length := by simp [owned]
  unfold keygen.listed
  dsimp only
  split
  · exact (spec_ok _).2 ⟨nofun, fun c => by have := c.1; scalar_tac⟩
  have ln : (owned kems.val).length = k.terms.n.val := by scalar_tac
  step with Refine.SeedEngine.Proof.Setup.holders_spec W kems h.1 h.2 as ⟨o, ho⟩
  split at ho
  · obtain ⟨a, rfl, e⟩ := Option.map_eq_some_iff.1 ho
    simp only [array_eq, spec_ok, decide_eq_true_eq]
    exact ⟨fun c => ⟨ln, ‹_›, c ▸ e⟩, fun c => Std.Array.ext _ _ (bytes_injective (e.trans c.2.2.symm))⟩
  · obtain rfl := Option.map_eq_none_iff.1 ho
    exact (spec_ok _).2 ⟨nofun, fun c => absurd c.2.1 ‹_›⟩
theorem lists_holds [X : Ext] : Lists := fun W p k kems fresh h => by
  rw [keygen.Keygen.new, listed_eq W k h, bind_tc_ok]
  by_cases c : Among k (owned kems.val) <;> simp [c]
/-- A list of n strings, and the digest that names it. -/
theorem list_met (n : ℕ) (h : n ≤ 31) : ∃ (kems : Slice (alloc.vec.Vec U8)) (id : Std.Array U8 64#usize), Capped kems ∧
    ∀ k : seed_engine.keys.Keys, k.terms.n.val = n → k.terms.holders = id → Among k (owned kems.val) := by
  have := @usize_big
  let x : alloc.vec.Vec U8 := .from (List.replicate 1568 0#u8) (by rw [List.length_replicate]; omega)
  let v : alloc.vec.Vec (alloc.vec.Vec U8) := .from (List.replicate n x) (by rw [List.length_replicate]; omega)
  have ex : x.val.length = 1568 := by rw [alloc.vec.Vec.from_val, List.length_replicate]
  have ev : v.deref.val = List.replicate n x := by simp [v]
  refine ⟨v.deref, arr 64#usize (fix 64 (digest "seed-engine/holders" (owned v.deref.val).flatten)), ⟨by rw [ev, List.length_replicate]; omega, fun y hy => ?_⟩,
    fun k a b => ⟨by simp [owned, ev, a], fun y hy => ?_, ?_⟩⟩
  · rw [ev] at hy
    rw [List.eq_of_mem_replicate hy, ex]; norm_num
  · rw [owned, ev, List.map_replicate] at hy
    rw [List.eq_of_mem_replicate hy, bytes_length, ex]
  · rw [b]; exact (bytes_arr ..).trans (ofFn_fix _ _ (by simp [digest, Refine.Mldsa.read]))
/-- What new gives, started has given. -/
theorem started_of_new [X : Ext] {p k kems fresh x} (e : keygen.Keygen.new p k kems fresh = ok (.Ok x)) : keygen.Keygen.started p k fresh = ok (.Ok x) := by
  unfold keygen.Keygen.new at e
  obtain ⟨_ | _, -, e⟩ := bind_inv e
  exacts [(nomatch ok_inj e), e]

/-- What started and firm do once they have the plan. -/
theorem opens_spec [X : Ext] (W : Words64) {p : Profile} {on} {k : seed_engine.keys.Keys} (fresh : Std.Array U8 64#usize) (hk : EitherBy on k)
    (plan : seed_engine.program.Plan) (l : keygen.Layout) (h1 : Tabled p) (h2 : Frazil.Serves k.terms p) (h3 : Sized p l) : (do
      let b ← profile.Profile.fits_keys p k
      if b then
        let o ← seed_engine.keys.Keys.impl.origin k
        let b1 ← core.cmp.PartialEq.ne.trait_default seed_engine.keys.Origin.Insts.CoreCmpPartialEqOrigin o seed_engine.keys.Origin.Run
        if b1 then ok (core.result.Result.Err Abort.Order) else
          let b2 ← seed_engine.sealed.Keys.sealed k
          if b2 then ok (core.result.Result.Err Abort.Order) else
            let a ← keygen.stand_in p k.terms
            let salt ← seed_engine.name.Salt.draw k a fresh
            let a1 ← seed_engine.name.Salt.impl.bytes salt
            let s ← lift (Array.to_slice a1)
            let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            let z ← keygen.stored k
            ok (core.result.Result.Ok (keygen.Keygen.mk p l key.CAPS z (some (salt, plan)) none none, out))
      else ok (core.result.Result.Err Abort.Order) : Result (Outcome (keygen.Keygen × alloc.vec.Vec U8))) ⦃ r => Opens p k (bytes fresh.val) (.Ok (plan, l)) r ⦄ := by
  unfold Opens
  step with fits_keys_on p k as ⟨c, hc⟩
  by_cases fam : OnFamily k p
  swap
  · rw [if_neg (mt hc.1 fam)]; simp [fam]
  rw [if_pos (hc.2 fam), seed_engine.keys.Keys.impl.origin, bind_tc_ok, Refine.SeedEngine.Proof.Store.origin_ne, bind_tc_ok]
  by_cases eo : k.origin ≠ .Run
  · simp [eo]
  rw [if_neg (by simpa using eo), Refine.SeedEngine.Proof.sealed_eq, bind_tc_ok]
  by_cases es : k.«seal».isSome
  · simp [es]
  rw [if_neg es]
  step with stand_in_spec p k.terms h1 (valid_on h1 h2) as ⟨a, ha⟩
  step with drawSalt_spec k a fresh as ⟨s, s1, s2, s3, s4⟩
  step with bytesSalt_spec s as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  step as ⟨out, ho⟩
  step with stored_on W k hk as ⟨z, hz⟩
  rw [if_neg (not_or.2 ⟨not_not.2 fam, not_or.2 ⟨eo, es⟩⟩)]
  exact ⟨_, _, s, rfl, ⟨h3, hz, rfl, caps_val, by rw [ho, hb, to_slice_val]⟩, by rw [s1, ha], setup_iff s2, s4, by rw [s3, ha]⟩
theorem new_on [X : Ext] (W : Words64) (p : Profile) {on} (k : seed_engine.keys.Keys) (fresh : Std.Array U8 64#usize) (x) (hk : EitherBy on k)
    (e : plannedOn p k.terms = .ok x) : keygen.Keygen.started p k fresh ⦃ r => if p.firm ∨ Guarded p then r = .Err .Order
      else Opens p k (bytes fresh.val) x r ∧ ∀ y, x = .Ok y → Tabled p ∧ Frazil.Serves k.terms p ⦄ := by
  unfold keygen.Keygen.started
  by_cases f : p.firm = true
  · simp [f]
  rw [if_neg f, guarded_eq, bind_tc_ok]
  by_cases g : Guarded p
  · simp [g]
  simp only [if_neg (not_or.2 ⟨f, g⟩), if_neg (mt of_decide_eq_true g)]
  refine spec_bind (program_on_spec p k.terms x e) ?_
  rintro (⟨plan, l⟩ | a) ⟨rfl, hs⟩
  · obtain ⟨h1, h2, h3⟩ := hs _ rfl
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact spec_mono (opens_spec W fresh hk plan l h1 h2 h3) fun _ h => ⟨h, fun _ _ => ⟨h1, h2⟩⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on, Opens]

theorem starts_holds [X : Ext] : Starts := by
  intro W p k fresh x old hk e
  refine spec_mono (new_on W p k fresh x hk.eitherBy (plannedOn_old old _ ▸ e)) fun r h => ?_
  by_cases c : Tabled p
  swap
  · rw [planned, if_neg fun x => c x.1.toLoose.toTabled] at e
    cases ok_inj e
    split at h
    exacts [h, h.1]
  have b := (old c).bare
  rw [if_neg (by simp [b.1, b.guarded])] at h
  rcases x with ⟨plan, l⟩ | a
  swap
  · exact h.1
  have fam : OnFamily k p := (onFamily_iff p k hk).2 ⟨(old c).all, (h.2 _ rfl).2⟩
  replace h := h.1
  simp only [Opens, fam, hk.plain, not_true, false_or, Option.isSome_none, Bool.false_eq_true, or_false] at h ⊢
  split
  · rwa [if_pos ‹_›] at h
  rw [if_neg ‹_›] at h
  obtain ⟨K, out, s, rfl, ⟨h1, h2, h3, h4, h5⟩, h6, h7, -, h8⟩ := h
  have e : K.profile = p ∧ K.layout = l ∧ K.waiting = some (s, plan) ∧ K.run = none ∧ K.work = none := by rw [h3]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨K, out, s, rfl, ⟨e.1 ▸ old c, e.1 ▸ e.2.1 ▸ h1, h4⟩, h2, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, h6, h7, h5, h8⟩

/-! ## The share -/
theorem residues_fit {n : ℕ} {v : List U32} {f : ℕ → Fq} (h : nats v = Frazil.residues n f) : v.length = n ∧ Red v := by
  refine ⟨by simpa [Frazil.residues] using congrArg List.length h, fun x hx => ?_⟩
  have : x.val ∈ Frazil.residues n f := h ▸ List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨i, -, e⟩ := List.mem_map.1 this
  exact e ▸ ZMod.val_lt _
theorem planes_fit {m n : ℕ} (hm : Degree m) (hn : 1 ≤ n) {v : List U64} {f : ℕ → GR m n} (h : nats v = planes 2816 f) :
    v.length = m * 2816 ∧ Under n v := by
  refine ⟨by simpa [planes, List.length_flatMap] using congrArg List.length h, fun x hx => ?_⟩
  have : x.val ∈ planes 2816 f := h ▸ List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨c, hc, this⟩ := List.mem_flatMap.1 this
  obtain ⟨i, -, e⟩ := List.mem_map.1 this
  have s := Refine.SeedEngine.Proof.coordsOn_spec (Refine.SeedEngine.Proof.monic_G hm n) (Refine.SeedEngine.Proof.degree_G hm hn) (f i)
  have lt : c < (coordsG m n (f i)).length := (List.mem_range.1 hc).trans_eq s.1.symm
  rw [← e, getElem!_pos _ c lt]
  exact s.2.1 _ (List.getElem_mem lt)
theorem of_map {α β γ : Type} {v : List α} {l : List β} {f : α → γ} {g : β → γ} (h : v.map f = l.map g) :
    v.length = l.length ∧ ∀ x ∈ v, ∃ y ∈ l, f x = g y :=
  ⟨by simpa using congrArg List.length h, fun x hx => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (f := f) hx)
    exact ⟨y, hy, e.symm⟩⟩
theorem remove_first {T : Type} (v : alloc.vec.Vec T) (h : 0 < v.val.length) :
    alloc.vec.Vec.remove Global v 0#usize ⦃ _ u => u.val = v.val.tail ⦄ := by
  unfold alloc.vec.Vec.remove
  rw [show v.val[(0#usize : Usize).val]? = some v.val[0] from List.getElem?_eq_getElem h]
  simp
theorem take_vec {T : Type} (v : alloc.vec.Vec T) : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) v ⦃ a _ => a = v ⦄ := by
  obtain ⟨d, e, -⟩ := spec_imp_exists (alloc.vec.Vec.Insts.CoreDefaultDefault.default_spec T)
  exact spec_mono (core.mem.take_spec _ v d e) fun _ h => by rw [h]; rfl

theorem finishing [X : Ext] (W : Words64) {T : Profile → Prop} (K : keygen.Keygen) {on} (k b fresh) (hT : T K.profile) (hp : Loose K.profile)
    (hk : EitherBy on k) : Finishing T K k b fresh := by
  refine ⟨fun e => by simp [keygen.Keygen.waits_for_verdict, e], fun r e => by simp [keygen.Keygen.waits_for_verdict, e], fun h => ?_,
    fun r₀ w x r e1 e2 same e3 => ?_⟩
  · unfold keygen.Keygen.finish
    cases e1 : K.run with
    | none => simp [core.option.Option.take, uncurry_apply_pair]
    | some r =>
      cases e2 : K.work with
      | none => simp [core.option.Option.take, uncurry_apply_pair]
      | some w =>
        have no : ¬ Same K k := by simpa [e1, e2] using h
        simp only [core.option.Option.take, uncurry_apply_pair]
        refine same_keys W K k hk _ _ fun c hc => ?_
        rw [if_neg fun e => no (hc.1 e)]
        simp
  · have start {Q : Outcome key.Share → Prop} (h : (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch x
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s2 := alloc.vec.Vec.deref K.layout.t
          let t ← keygen.opened_t s2 r
          let s3 ← Run.public_bits r K.layout.rho
          let s4 := alloc.vec.Vec.deref t
          let o2 ← keygen.group K.profile (Array.make 2#usize [k.terms.holders, k.«name»]) val s3 s4
          match o2 with
          | none => ok (core.result.Result.Err Abort.Test)
          | some group =>
            let s5 ← Run.wide r K.layout.gamma.2
            let i ← profile.Profile.factor K.profile
            let gamma ← keygen.scaled s5 i
            let (lanes, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32)) w.masks.long
            let (ring, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U64)) w.masks.ring
            let (v2, lanes1) ← alloc.vec.Vec.remove Global lanes 0#usize
            let s6 ← key.Share.new group k (lanes1, ring, gamma) fresh
            ok (core.result.Result.Ok s6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual key.Share (core.convert.FromSame Abort)
            residual) ⦃ Q ⦄) : keygen.Keygen.finish K k b fresh ⦃ Q ⦄ := by
      unfold keygen.Keygen.finish
      simp only [e1, e2, core.option.Option.take, uncurry_apply_pair]
      refine same_keys W K k hk _ _ fun c hc => ?_
      rw [if_pos (hc.2 same), e3]
      simp only [bind_tc_ok, fixed_loose hp, zeroize.Zeroizing.new, Bool.false_eq_true, if_false]
      exact h
    cases x with
    | Err e => exact start (by simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on])
    | Ok last =>
      intro σ d h hs hd H ⟨E1, E2, E3⟩
      refine start ?_
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with opened_t_spec r K.layout E2 as ⟨t, ht⟩
      step with public_bits_spec r K.layout E1 as ⟨ρ, hρ⟩
      step with group_spec K.profile hT k.terms.holders k.«name» last ρ t.deref _ K.layout hρ E1 (by simpa using ht) E2 as ⟨o, ho⟩
      cases o with
      | none => exact (spec_ok _).2 ⟨none, ho, rfl⟩
      | some g =>
        have M := H.masks
        rw [if_neg (by omega)] at M
        have gp : g.profile = K.profile := ho.2.1
        step with has_spec r K.layout.gamma.2 E3 (by decide) as ⟨γ, γ1, γ2, γ3⟩
        step as ⟨f, hf⟩
        step with scaled_spec γ f γ2 γ1 (by have := (gain_eq K.profile).2; rw [hf, P_eq]; omega) as ⟨y, hy⟩
        step with take_vec w.masks.long as ⟨a, a', ha⟩
        step with take_vec w.masks.ring as ⟨c, c', hc⟩
        subst ha hc
        step with remove_first w.masks.long (by rw [(of_map M.long).1]; simp) as ⟨z, u, hu⟩
        have lanes : u.val.map (nats ·.val) = (List.range (lanes K.profile)).map fun s =>
            Frazil.residues 1280 fun i => (h.opened i - σ.overQ (s + 1) (σ.moving i) : Fq) := by
          rw [hu, List.map_tail, M.long, show movedLanes K.profile = Frazil.lanes K.profile from if_neg hp.loose, Nat.add_comm, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
          refine List.map_congr_left fun s _ => ?_
          simp only [Function.comp, reach, Nat.succ_ne_zero, if_false]
        have dg : σ.deg = deg K.profile := H.keys.2.deg
        have fit : FitVectors g.profile u.val w.masks.ring.val y.val := by
          rw [gp]
          refine ⟨⟨by simpa [hp.stored] using (of_map lanes).1, fun v hv => ?_⟩, ⟨by simpa using (of_map M.ring).1, fun v hv => ?_⟩,
            by rw [hy.length, List.length_map, residues_length, γ1], hy.red⟩
          · obtain ⟨s, -, e⟩ := (of_map lanes).2 v hv
            exact residues_fit e
          · obtain ⟨s, -, e⟩ := (of_map M.ring).2 v hv
            have := heldBits_le K.profile
            have := ringBits_le K.profile
            exact dg ▸ planes_fit (dg ▸ hp.degree.1) (by omega) e
        step with share_new_on W g on k u w.masks.ring y fresh (ho.1.mono (gp ▸ hp.toTabled)) hk (gp ▸ hs) fit as ⟨sh, s1, s2, s3, s4, s5, s6, s7, s8⟩
        refine ⟨some g, ho, sh, rfl, s2, ⟨s1.mono (by rw [s2, gp]; exact hT), s3, s7⟩, s8, ?_, ?_, ?_⟩
        · rw [s4, s2, gp]; exact lanes
        · rw [s5, s2, gp]; exact M.ring
        · rw [s6, s2, gp, ← γ3, ← hf]; exact hy
theorem finishes_holds [X : Ext] : Finishes := fun _ R K k b fresh h hk => finishing R.words K k b fresh h.1 h.1.toLoose hk.eitherBy

/-! ## The coordinator -/
theorem array_inj {N : Usize} {a b : Std.Array U8 N} (h : bytes a.val = bytes b.val) : a = b := Std.Array.ext _ _ (bytes_injective h)
theorem relays [X : Ext] (H : Host) (hp : Tabled H.profile) (hs : Frazil.Serves H.terms H.profile) : Relays H := by
  refine fun m => ⟨fun v x v' e1 e2 => ?_, fun e1 => ?_⟩
  · unfold Host.round
    simp only [e1, core.option.Option.take, uncurry_apply_pair, e2, bind_tc_ok]
    cases x <;> simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  · unfold Host.round Host.request
    simp only [e1, core.option.Option.take, uncurry_apply_pair]
    have ne : (m.len != H.terms.n) = true ↔ m.val.length ≠ H.terms.n.val := by simp [UScalar.eq_equiv]
    refine ⟨fun h => ?_, fun plan e2 hl => ⟨fun h => ?_, fun r id v r1 r2 r3 r4 r5 r6 hid e3 => ?_⟩⟩
    · cases e2 : H.plan with
      | none => simp
      | some plan =>
        simp only [uncurry_apply_pair]
        rw [if_pos (ne.2 (by simpa [e2] using h))]
        simp
    · simp only [e2, uncurry_apply_pair]
      rw [if_neg (by rw [ne]; omega)]
      step with salts_spec m as ⟨y, hy⟩
      rw [if_neg (by simpa using h)] at hy
      simp [hy, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    · have all : ∀ x ∈ m.val, x.val.length = 64 := fun x hx => by
        obtain ⟨y, -, e⟩ := (of_map r6.symm).2 x hx
        rw [e]; exact y.property
      have := hp.sizes
      have := usize_big
      have n25 : H.terms.n.val ≤ 25 := by rw [hs.1]; omega
      simp only [e2, uncurry_apply_pair]
      rw [if_neg (by rw [ne]; omega)]
      step with salts_spec m as ⟨y, hy⟩
      rw [if_pos all] at hy
      obtain ⟨salts, rfl, hy⟩ := hy
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with stand_in_spec H.profile H.terms hp (valid_on hp hs) as ⟨kid, hkid⟩
      step with all_on hp as ⟨u, hu⟩
      have : (⟨kid, H.setup, u, 0#u32, alloc.vec.Vec.new U8, salts⟩ : seed_engine.name.Request) = r := by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
        congr 1
        · exact array_inj (hkid.trans r1.symm)
        · exact r2.symm
        · exact UScalar.eq_of_val_eq (hu.trans r3.symm)
        · exact UScalar.eq_of_val_eq r4.symm
        · exact alloc.vec.Vec.ext _ _ r5.symm
        · exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => Std.Array.ext _ _) (hy.trans r6.symm))
      simp only [this, lift, bind_tc_ok]
      have room : 140 + r.body.val.length + 64 * r.salts.val.length ≤ Usize.max := by
        rw [r5, (of_map r6).1, List.length_nil]; omega
      step with nameRequest_spec r _ room as ⟨a, ha⟩
      have : a = id := array_inj (by rw [ha, hid]; rfl)
      rw [this, e3, bind_tc_ok]
      step with encodeRequest_spec r room as ⟨w, hw⟩
      step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) w H.terms.n (vec_clone w) as ⟨out, ho⟩
      exact ⟨out, rfl, by rw [ho, List.map_replicate, hw]⟩
theorem grouping [X : Ext] {T : Profile → Prop} (H : Host) (hT : T H.profile) : Grouping T H := by
  refine ⟨fun e => ?_, fun v c e1 e2 => ?_⟩
  · simp [Host.group, e]
  · unfold Host.group
    simp only [e1, e2, bind_tc_ok]
    refine ⟨fun e => by simp [e], fun e h1 h2 => ?_⟩
    rw [if_pos e]
    step with relayed_t_spec v H.layout h2 as ⟨t, ht⟩
    simp only [seed_engine.relay.Relay.digest, bind_tc_ok]
    step with relay_bits_spec v H.layout h1 as ⟨ρ, hρ⟩
    exact group_spec H.profile hT _ _ v.g ρ t.deref _ H.layout hρ h1 (by simpa using ht) h2
theorem hosts_holds [X : Ext] : Hosts := by
  refine fun W => ⟨fun p t setup x old e => ?_, fun H hp hs => ⟨relays H hp.toLoose.toTabled hs, grouping H hp⟩⟩
  · unfold Host.new
    step with program_spec p t x old e as ⟨r, hr, hs⟩
    subst hr
    match r, hs with
    | .Err a, _ => simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    | .Ok (plan, l), hs =>
      obtain ⟨h1, h2, -⟩ := hs _ rfl
      simp [core.result.Result.Insts.CoreOpsTry.branch, h1, h2]

theorem startsOn_holds [X : Ext] : StartsOn := by
  refine fun W => ⟨fun p on k fresh x hk e => spec_mono (new_on W p k fresh x hk e) fun r h => ?_, fun on k fresh hk => ?_, fun p t setup x e => ?_, relays⟩
  · split at h
    · rwa [if_pos ‹_›]
    · rw [if_neg ‹_›]; exact h.1
  · obtain ⟨o, eo, ho⟩ := spec_imp_exists (robust_spec k.terms.f)
    unfold keygen.Keygen.firm
    rw [eo, bind_tc_ok]
    refine ⟨fun no => ?_, fun p x h1 h2 h3 e => ?_⟩
    · rcases o with _ | p
      exacts [rfl, absurd ⟨p, (ho p).1 rfl⟩ no]
    · obtain rfl := (ho p).2 ⟨h1, h2, h3⟩
      refine spec_bind (program_on_spec p k.terms x e) ?_
      rintro (⟨plan, l⟩ | a) ⟨rfl, hs⟩
      · rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        exact opens_spec W fresh hk plan l h1 (hs _ rfl).2.1 (hs _ rfl).2.2
      · simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on, Opens]
  · unfold Host.new
    step with program_on_spec p t x e as ⟨r, hr, hs⟩
    subst hr
    match r, hs with
    | .Err a, _ => simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    | .Ok (plan, l), hs =>
      obtain ⟨h1, h2, -⟩ := hs _ rfl
      simp [core.result.Result.Insts.CoreOpsTry.branch, h1, h2]

end Refine.Frazil.Keygen.Proof
