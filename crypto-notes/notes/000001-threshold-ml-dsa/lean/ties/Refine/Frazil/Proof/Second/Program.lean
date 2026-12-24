import Refine.Frazil.Proof.Second.Store
import Refine.Frazil.Proof.Keygen.Calls
import Refine.Frazil.Proof.Profile
/-! # The program of a move, and its coordinator -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys
open seed_engine.program (Wire Public Plan Program)
open Script
open Keygen (size Outcome)
open Keygen.Proof (bind_inv calls_inv ok_inj pure_inv is linear_spec given_is opens_is vec_eq word_of set_of passed_on salts_spec of_map array_inj)
variable [X : Ext]

omit X in
/-- A loop that runs one item of a script at each turn. -/
theorem script_loop' {α : Type} (f : ℕ → Calls α) (n : Usize) {c l c'} (e : (List.range n.val).mapM f c = ok (l, c'))
    (body : Span × Program × alloc.vec.Vec α → Result (ControlFlow (Span × Program × alloc.vec.Vec α) (Program × alloc.vec.Vec α)))
    (out : alloc.vec.Vec α) (ho : out.val = [])
    (hs : ∀ (i : Usize) it it' d (v : alloc.vec.Vec α) x d', i.val < n.val → nextOf it = ok (some i, it') → v.val.length = i.val →
      f i.val d = ok (x, d') → body (it, d, v) ⦃ r => ∃ v' : alloc.vec.Vec α, r = .cont (it', d', v') ∧ v'.val = v.val ++ [x] ⦄)
    (hd : ∀ it it' d v, nextOf it = ok (none, it') → body (it, d, v) ⦃ r => r = .done (d, v) ⦄) :
    loop body (⟨0#usize, n⟩, c, out) ⦃ r => r = (c', Script.vec l) ∧ l.length = n.val ⦄ := by
  refine index_loop body (fun k (s : Program × alloc.vec.Vec α) => s.2.val.length = k ∧
    ∃ rest, (List.range' k (n.val - k)).mapM f s.1 = ok (rest, c') ∧ l = s.2.val ++ rest) _ _ _ _ (by simp)
    ⟨by simp [ho], l, by simpa [List.range_eq_range'] using e, by simp [ho]⟩ ?_ ?_
  · rintro i it it' ⟨d, v⟩ hi en ⟨hl, rest, er, el⟩
    rw [show n.val - i.val = n.val - (i.val + 1) + 1 by omega, List.range'_succ, List.mapM_cons] at er
    obtain ⟨x, d', e1, er⟩ := calls_inv er
    obtain ⟨more, d'', e2, er⟩ := calls_inv er
    cases pure_inv er
    refine spec_mono (hs i it it' d v x d' hi en hl e1) ?_
    rintro _ ⟨v', rfl, hv⟩
    exact ⟨_, rfl, by simpa [hv] using hl, more, e2, by simp [el, hv]⟩
  · rintro it it' ⟨d, v⟩ en ⟨hl, rest, er, el⟩
    rw [Nat.sub_self, List.range'_zero, List.mapM_nil] at er
    cases pure_inv er
    refine spec_mono (hd it it' d v en) ?_
    rintro _ rfl
    rw [List.append_nil] at el
    exact ⟨_, rfl, by rw [← vec_eq el.symm], by rw [el]; exact hl⟩
omit X in
theorem piece0 {p : Profile} (h : Tabled p) (k : Usize) (hk : k.val < p.n.val) :
    Profile.piece p 0#usize k ⦃ x y => x.val = cut p 1280 k.val ∧ y.val = cut p 1280 (k.val + 1) ∧ x.val ≤ y.val ∧ y.val ≤ 1280 ⦄ := by
  have := h.sizes
  have := usize_big
  obtain ⟨-, c, m⟩ := cut_le h 1280
  exact spec_mono (piece_on 0#usize k h (by simp) (by omega)) fun ⟨x, y⟩ ⟨a, b⟩ => by
    have a : x.val = cut p 1280 k.val := a
    have b : y.val = cut p 1280 (k.val + 1) := b
    have := m k.val (k.val + 1) (by omega)
    have := m (k.val + 1) _ hk
    exact ⟨a, b, by omega, by omega⟩
omit X in
theorem senders_le {p : Profile} (h : Tabled p) : secondSenders p ≤ 32 := by have := h.sizes; unfold secondSenders; split <;> omega
theorem key_loop {p : Profile} (h : Tabled p) (s : Usize) (hs : s.val = secondSenders p) {c l c'} (e : (List.range p.n.val).mapM (m := Calls) (fun k => do
      let w ← given .Residue (size p 1280 k) 0
      pure (w, ← opens (linear w) (arc p k (secondSenders p)))) c = ok (l, c')) :
    fixed.program_loop ⟨0#usize, p.n⟩ p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers s c
      (alloc.vec.Vec.new _) ⦃ r => r = (c', Script.vec l) ∧ l.length = p.n.val ⦄ := by
  have := h.sizes
  have := senders_le h
  have := usize_big
  unfold fixed.program_loop
  refine script_loop' _ p.n e _ _ rfl ?_ ?_
  · intro i it it' d v x d' hi en hl ex
    obtain ⟨w, d1, e1, ex⟩ := calls_inv ex
    obtain ⟨u, d2, e2, ex⟩ := calls_inv ex
    cases pure_inv ex
    unfold fixed.program_loop.body
    simp only [en, bind_tc_ok]
    step with piece0 h i hi as ⟨a, b, ha, hb, ab, b1⟩
    step with piece0 h i hi as ⟨a', b', ha', hb', ab', b1'⟩
    step as ⟨n, hn⟩
    step with given_is n 0#usize (by rw [hn, hb, ha']; rfl) rfl e1 as ⟨y, d3, hy⟩
    cases hy
    step with linear_spec w as ⟨f, hf⟩
    step with arc_on i s h (by omega) as ⟨b, hb⟩
    step with opens_is b 0#usize (by rw [hb, hs]) rfl (hf ▸ e2) as ⟨y, d3, hy⟩
    cases hy
    step as ⟨v', hv'⟩
    exact ⟨v', rfl, hv'⟩
  · intro it it' d v en
    unfold fixed.program_loop.body
    simp [en]
theorem program_spec (p : Profile) (t) (S : U32) (w : U64) (x) (e : planned p t S.val = ok x) :
    fixed.program p t S w ⦃ r => r = x ∧ ∀ y, x = .Ok y → Laid p y.2 ⦄ := by
  unfold fixed.program
  unfold planned at e
  have no (c : ¬ (Tabled p ∧ Serving p S.val ∧ Serves t p)) :
      (ok (.Err .Order) : Result (Outcome (Plan × Layout))) ⦃ r => r = x ∧ ∀ y, x = .Ok y → Laid p y.2 ⦄ := by
    rw [if_neg c] at e; cases ok_inj e; simp
  step as ⟨b, hb⟩
  split
  swap
  · exact no fun c => ‹¬ _› (hb.2 c.1)
  have h := hb.1 ‹_›
  have := h.sizes
  have := senders_le h
  have := usize_big
  step with serves_on (p := p) (by omega) S as ⟨b1, hb1⟩
  split
  swap
  · exact no fun c => ‹¬ _› (hb1.2 c.2.1)
  have sv := hb1.1 ‹_›
  step as ⟨b2, hb2⟩
  split
  swap
  · exact no fun c => ‹¬ _› (hb2.2 c.2.2)
  rw [if_pos ⟨h, sv, hb2.1 ‹_›⟩] at e
  obtain ⟨c, e1, e⟩ := bind_inv e
  obtain ⟨c0, e0, e⟩ := bind_inv e
  obtain ⟨⟨l, c3⟩, e2, e⟩ := bind_inv e
  obtain ⟨z, e3, e⟩ := bind_inv e
  obtain ⟨key, c1, k1, e2⟩ := calls_inv e2
  obtain ⟨γ, c2, k2, e2⟩ := calls_inv e2
  cases pure_inv e2
  step as ⟨i⟩
  rw [holds_eq, bind_tc_ok, if_pos rfl]
  obtain ⟨s, es, hs⟩ := spec_imp_exists (second_senders_on h)
  simp only [es, bind_tc_ok]
  step with all_on h as ⟨a, ha⟩
  step as ⟨i1, h1⟩
  step with arc_on 0#usize i1 h (by scalar_tac) as ⟨n, hn⟩
  step with all_on h as ⟨u, hu⟩
  step with folds_on h as ⟨g, hg⟩
  have eg : g = decide (Folds p) := by simp [← hg]
  have en : n.val = arc p 0 (p.f.val + 1) := by rw [hn, h1]
  have prog : Profile.program p t ⟨u, 0#u32, a, n, g⟩ = ok c0 := by
    unfold Profile.program
    rw [set_of hu, set_of ha, set_of en, eg, e1, bind_tc_ok, show p.seeds = .Signers from sv.1]
    simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, seeds_eq] using e0
  rw [prog, bind_tc_ok]
  step with key_loop h s hs k1 as ⟨d, v, hv, hl⟩
  cases hv
  rw [form_eq, bind_tc_ok]
  have last : (if decide (p.form = .Three) = true then do
        let (form, c3) ← Program.given c1 .Large profile.GAMMA 0#usize 0#u32
        let f ← seed_engine.program.Form.impl.linear form
        let i3 ← Profile.arc p 0#usize s
        let (p2, c4) ← Program.open c3 f i3 0#usize
        ok (c4, some (form, p2))
      else ok (c1, none)) ⦃ r => r = (c3, γ) ∧ (γ.isSome ↔ Three p) ⦄ := by
    by_cases three : Three p
    · rw [if_pos three] at k2
      obtain ⟨w, d1, g1, k2⟩ := calls_inv k2
      obtain ⟨u, d2, g2, k2⟩ := calls_inv k2
      cases pure_inv k2
      rw [if_pos (decide_eq_true (show p.form = .Three from three))]
      step with given_is profile.GAMMA 0#usize gamma_val rfl g1 as ⟨y, d3, hy⟩
      cases hy
      step with linear_spec w as ⟨f, hf⟩
      step with arc_on 0#usize s h (by scalar_tac) as ⟨b, hb⟩
      step with opens_is b 0#usize (by rw [hb, hs]) rfl (hf ▸ g2) as ⟨y, d3, hy⟩
      cases hy
      simp [three]
    · rw [if_neg three] at k2
      cases pure_inv k2
      rw [if_neg (by simpa using (show ¬ p.form = .Three from three))]
      simp [three]
  refine spec_bind last ?_
  rintro _ ⟨rfl, lg⟩
  simp only [uncurry_apply_pair]
  rw [show Program.finish c3 = ok z from e3, bind_tc_ok]
  cases ok_inj e
  have len : (Script.vec key).val.length = p.n.val := by rw [Keygen.Proof.vec_val (by omega), hl]
  cases z with
  | Ok plan => simpa [core.result.Result.Insts.CoreOpsTry.branch, Laid] using ⟨len, lg⟩
  | Err a => simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
theorem body_spec (n : fixed.Names) : fixed.body n.signers n.setup ⦃ r => bytes r.val = body n ⦄ := by
  have := usize_big
  unfold fixed.body
  step with alloc.vec.from_elem_spec core.clone.CloneU8 255#u8 8#usize rfl as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with extend_spec a (core.num.U32.to_le_bytes n.signers).to_slice (by simp [ha]; omega) as ⟨b, hb⟩
  refine spec_mono (extend_spec b n.setup.to_slice (by simp [hb, ha]; omega)) fun c hc => ?_
  rw [hc, hb, ha, body, ← le4]
  simp
  rfl

theorem hosts_holds : Hosts := by
  refine fun W => ⟨fun g t S setup x e => ?_, fun H hp => ⟨fun m => ⟨fun v x v' e1 e2 => ?_, fun e1 => ?_⟩, fun e => ?_, fun v c e1 e2 => ?_⟩⟩
  · unfold Host.new Host.started
    dsimp only
    step with program_spec g.profile t S 0#u64 x e as ⟨r, hr, hs⟩
    subst hr
    match r with
    | .Err a => simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    | .Ok (plan, l) =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨g', hg⟩
      exact ⟨_, rfl, hg, rfl, rfl, rfl, rfl⟩
  · unfold Host.round
    simp only [e1, core.option.Option.take, uncurry_apply_pair, e2, bind_tc_ok]
    cases x <;> simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  · unfold Host.round Host.request
    simp only [e1, core.option.Option.take, uncurry_apply_pair]
    have ne : (m.len != H.group.profile.n) = true ↔ m.val.length ≠ H.group.profile.n.val := by simp [UScalar.eq_equiv]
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
      simp only [e2, uncurry_apply_pair]
      rw [if_neg (by rw [ne]; omega)]
      step with salts_spec m as ⟨y, hy⟩
      rw [if_pos all] at hy
      obtain ⟨salts, rfl, hy⟩ := hy
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with body_spec H.names as ⟨bd, hbd⟩
      step with all_on hp as ⟨u, hu⟩
      have : (⟨H.group.kid, H.group.setup, u, 0#u32, bd, salts⟩ : seed_engine.name.Request) = r := by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
        congr 1
        · exact r1.symm
        · exact r2.symm
        · exact UScalar.eq_of_val_eq (hu.trans r3.symm)
        · exact UScalar.eq_of_val_eq r4.symm
        · exact alloc.vec.Vec.ext _ _ (bytes_injective (hbd.trans r5.symm))
        · exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => Std.Array.ext _ _) (hy.trans r6.symm))
      simp only [this, lift, bind_tc_ok]
      have room : 140 + r.body.val.length + 64 * r.salts.val.length ≤ Usize.max := by
        rw [← bytes_length r.body.val, r5, (of_map r6).1]; simp [body, le]; omega
      step with nameRequest_spec r _ room as ⟨a, ha⟩
      have : a = id := array_inj (by rw [ha, hid]; rfl)
      rw [this, e3, bind_tc_ok]
      step with encodeRequest_spec r room as ⟨w, hw⟩
      step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) w H.group.profile.n (vec_clone w) as ⟨out, ho⟩
      exact ⟨out, rfl, by rw [ho, List.map_replicate, hw]⟩
  · simp [Host.impl.names, e]
  · unfold Host.impl.names
    simp only [e1, e2, bind_tc_ok, seed_engine.relay.Relay.digest]
    cases c <;> rfl

end Refine.Frazil.Second.Proof
