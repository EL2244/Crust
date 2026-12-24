import Refine.Aggregate.Proof.Check.ModDecode
import Refine.Aggregate.Proof.Check.Systems
import Refine.Aggregate.Proof.Table.Stmt
import Refine.Aggregate.Statement.Systems
open Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate.Table aggregate_verify.forms.one_message aggregate_verify.pins aggregate_verify.pins.fields

namespace Refine.Aggregate.Check.Mod
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

variable {c : header.Header} {com : Words Nw} {F : Mod.Scheme.Fixed Nw} {ready : Cls → Prop} {S : Type}
  {inst : systems.Source S} {s : S}

def sysRowOf (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (x.1, x.2.1, x.2.2.1, 0x7d + 2 ^ 8 * x.2.1 + 2 ^ 16 * x.2.2.1 + 2 ^ 24 + 2 ^ 48 * x.1, (Mod.maxWords.lookup x.1).getD 0)

theorem sys_rows : table.map sysRowOf = pinRows := by decide +kernel

structure SysPinRow (p : SystemPin) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop where
  cls : p.class.val = r.1
  version : p.pin.version.val = 0x7d
  lc : p.pin.lc.val = r.2.1
  ln : p.pin.ln.val = r.2.2.1
  label : p.pin.label.val = r.2.2.2.1
  words : p.pin.max_words.val = r.2.2.2.2

theorem sys_pins {pins : List SystemPin} (h : List.Forall₂ (PinOk F) table pins) :
    pins.length = 12 ∧ ∀ i (hi : i < pins.length) (hj : i < pinRows.length), SysPinRow pins[i] pinRows[i] ∧
      wds pins[i].pin.key.val = List.ofFn (F.key (byte pins[i].class)) := by
  have hl := h.length_eq
  have h12 : table.length = 12 := rfl
  refine ⟨by omega, fun i hi hj => ?_⟩
  have hx := List.forall₂_iff_get.1 h |>.2 i (by omega) hi
  simp only [List.get_eq_getElem] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have e : pinRows[i] = sysRowOf (table[i]'(by omega)) := by
    simp only [← sys_rows, List.getElem_map]
  rw [e]
  refine ⟨⟨h1, h2, h3, h4, h5, ?_⟩, h6⟩
  simp only [sysRowOf, h7, Option.getD_some]

theorem serves_eq (hc : c.version = .Module) {p : SystemPin} {r} (hp : SysPinRow p r) (hr : r ∈ pinRows) :
    systems.serves c p.pin = ok (decide ((r.2.1, r.2.2.1) = (c.lc.val, c.ln.val))) := by
  have e0 : p.pin.version = 125#u8 := UScalar.eq_of_val_eq hp.version
  unfold systems.serves
  simp only [get_version, hc, get_byte_module, get_lc, get_ln, Pin.version, Pin.lc, Pin.ln,
    bind_tc_ok, e0, if_true, ← hp.lc, ← hp.ln, Prod.mk.injEq]
  by_cases c1 : p.pin.lc = c.lc <;> by_cases c2 : p.pin.ln = c.ln <;> simp [c1, c2, sys_val]

theorem names_eq (hc : c.version = .Module) {p : SystemPin} {r} (hp : SysPinRow p r) (hr : r ∈ pinRows) (cls : U8) :
    forms.one_message.names p c cls = ok (decide ((r.2.1, r.2.2.1) = (c.lc.val, c.ln.val) ∧ p.class = cls)) := by
  unfold forms.one_message.names
  simp only [serves_eq hc hp hr, bind_tc_ok]
  split_ifs <;> simp_all

theorem bytes_under_spec (h : HeaderOk c com) {p : SystemPin} {r} (hp : SysPinRow p r) (hr : r ∈ pinRows)
    (head w : Usize) (hw : w.val = 4 * (czOf (classOf (listSize com)) + 24)) :
    systems.bytes_under p c head (some w) ⦃ o => ∃ z, o = some z ∧ z.val = rowBytes (listSize com) r ⦄ := by
  have hb := rowBytes_lt (listSize com) r hr
  unfold rowBytes at hb ⊢
  unfold systems.bytes_under
  simp only [Pin.max_words, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift]
  have e1 : (UScalar.cast .Usize p.pin.max_words).val = r.2.2.2.2 := by
    have := p.pin.max_words.hBounds
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt, hp.words]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] at this ⊢ <;> omega
  obtain ⟨z1, a1, b1⟩ := sys_add (UScalar.cast .Usize p.pin.max_words) w (by omega)
  obtain ⟨z2, a2, b2⟩ := sys_mul z1 8#usize (by simp; omega)
  simp only [lift, a1, a2, bind_tc_ok, get_version, h.version, header.Version.wide, if_true]
  step with head_spec h as ⟨hd, hhd⟩
  simp at b2
  rw [hp.cls] at hhd
  obtain ⟨z3, a3, b3⟩ := sys_add z2 hd (by omega)
  exact ⟨z3, a3, by rw [b3, b2, b1, e1, hw, hhd]⟩

theorem max_len_in_spec (h : HeaderOk c com) (hs : SystemsOk F ready inst s) :
    systems.max_len_in inst s c ⦃ r => r.val = Mod.maxLen (listSize com) ⦄ := by
  obtain ⟨pins, hp, hf, -⟩ := hs
  obtain ⟨h12, hrow⟩ := sys_pins hf
  have hc : Terms.columns c.ln.val = czOf (classOf (listSize com)) := by
    rw [h.ln]
    rcases class_cases (listSize com) with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> rfl
  have hcz : czOf (classOf (listSize com)) ≤ 21 := by unfold czOf; split <;> omega
  unfold systems.max_len_in
  simp only [get_n, get_version, get_ln, h.version, hp, bind_tc_ok, bind_assoc_eq, uncurry_apply_pair]
  step as ⟨i1, hi1⟩
  step as ⟨bm, hbm⟩
  step with accumulator_columns_spec as ⟨cols, hcols⟩
  step with accumulator_words_spec as ⟨w, hw⟩
  rw [hcols, hc] at hw
  unfold systems.longest systems.longest_loop
  rw [← mostTo_all]
  refine Messages.range_loop _ _ (fun k (m : Usize) => k ≤ 12 ∧ m.val = mostTo (listSize com) k) _ ?_ ?_ _ _
    ⟨by simp, rfl⟩
  · rintro i it it' m hi ⟨-, hm⟩ e
    have hi' : i.val < pins.val.length := by simpa using hi
    obtain ⟨r, hr, hmem, hsucc⟩ : ∃ r, SysPinRow pins.val[i.val] r ∧ r ∈ pinRows ∧ mostTo (listSize com) (i.val + 1) =
        if (r.2.1, r.2.2.1) = ((classOf (listSize com)).lc, (classOf (listSize com)).ln) then
          max (rowBytes (listSize com) r) (mostTo (listSize com) i.val) else mostTo (listSize com) i.val :=
      have hj : i.val < pinRows.length := lt_of_lt_of_eq hi' h12
      ⟨_, (hrow _ hi' hj).1, List.getElem_mem hj, mostTo_succ _ hj⟩
    simp only [systems.longest_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp1⟩
    subst hp1
    rw [serves_eq h.version hr hmem]
    simp only [bind_tc_ok, decide_eq_true_eq, h.lc, h.ln]
    split_ifs with hc1
    · step as ⟨p, hp1⟩
      subst hp1
      step with bytes_under_spec h hr hmem _ w hw as ⟨o, z, ho, hz⟩
      subst ho
      simp only
      step as ⟨m1, hm1⟩
      refine .inl ⟨_, rfl, by omega, ?_⟩
      rw [hsucc, if_pos hc1, ← hz, ← hm, hm1]
      exact sys_max _ _
    · exact (WP.spec_ok _).2 (.inl ⟨_, rfl, by omega, by rw [hsucc, if_neg hc1, hm]⟩)
  · rintro it it' m k hk1 ⟨hk2, hm⟩ e
    simp only [systems.longest_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    obtain rfl : k = 12 := by simp at hk1; omega
    exact ⟨_, rfl, hm⟩

theorem named_spec (h : HeaderOk c com) (hs : SystemsOk F ready inst s) (cls : U8)
    (hb : Serves (byte cls) (listSize com)) : named inst s c cls ⦃ r =>
      Exact r (ready (byte cls)) fun x => wds x.1.pin.key.val = List.ofFn (F.key (byte cls)) ∧
        ∃ kind, x.2.2.val.head? = some (some kind) ∧ SysOk F (byte cls) x.2.1 kind.val ⦄ := by
  obtain ⟨pins, hp, hf, hready⟩ := hs
  obtain ⟨h12, hrow⟩ := sys_pins hf
  have hlen : pinRows.length = 12 := rfl
  have hN := fun i (hi : i < pins.val.length) => names_eq h.version (hrow i hi (by omega)).1 (List.getElem_mem _) cls
  unfold named
  simp only [hp, bind_tc_ok]
  step with first_named_spec pins cls (fun i => ∃ hi : i < pins.val.length,
    ((pinRows[i]'(by omega)).2.1, (pinRows[i]'(by omega)).2.2.1) = (c.lc.val, c.ln.val) ∧ pins.val[i].class = cls)
    (fun i hi => by rw [hN i hi]; simp [hi]) as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    have hl : leavesOf (classOf (listSize com)).lc (byte cls).val ≠ none := fun e => not_serves e hb
    obtain ⟨r, hr, e1, e2⟩ := (rows_named (byte cls) _ (class_mem (listSize com))).1 hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    refine ho i (by omega) ⟨by omega, (congrArg Prod.fst e1).trans h.lc.symm,
      (congrArg Prod.snd e1).trans h.ln.symm, UScalar.eq_of_val_eq ?_⟩
    rw [(hrow i (by omega) hi).1.cls]; exact e2
  | some i =>
    obtain ⟨hi, _, -, -, hc⟩ := ho
    obtain ⟨r, hr, hsome, hgot⟩ := hready i _ (List.getElem?_eq_getElem hi)
    rw [hc] at hsome hgot
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hr]
    cases r with
    | none =>
      simp only [bind_tc_ok]
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      exact fun a => by simpa using hsome.2 a
    | some got =>
      simp only [bind_tc_ok]
      step as ⟨p, hp1⟩
      subst hp1
      exact ⟨hsome.1 rfl, by rw [← hc]; exact (hrow _ hi (by omega)).2, hgot got rfl⟩

end Refine.Aggregate.Check.Mod
