import Sylvanite.Proof.Impl.Tokens.Alike
import Sylvanite.Witness.Tokens.Older
/-! The hypotheses of Proof/Defs/Tokens/Alike.lean can be met. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl.Wit
set_option maxRecDepth 8000
open Sylvanite.Tok Sylvanite.Tok.Client

theorem fitting_met : ∃ c o f g n o₁ b, Runs.Reach c o ∧ o.mem.shown = false ∧ o.move c (.begin 0#u8 f g n) = some o₁ ∧
    Runs.Fitting c o₁ b := by
  obtain ⟨m, hm, q⟩ := ok_of memory_spec
  obtain ⟨n, e, h⟩ := (rel_init cfg_ok hm).move ask
  have g := h.reach.good.2
  have nw := h.now
  simp only [ask, moveOf, Obj.move] at g nw
  erw [asked, if_neg (by decide)] at g
  obtain ⟨r, er, qr⟩ := ok_of (c_read_wallet (text _ purse_len).deref)
  rw [deref_val', text_val] at qr
  let x : Cred Bytes Bytes := credOf (⟨0x5303, List.replicate 32 7, sha256 offer.challenge.enc,
    sha256 (List.replicate num(digestBytes + 1) 3), List.replicate num(digestBytes) 9⟩, [], 20)
  have dec : decWallet purse = some ⟨1, [x]⟩ := by
    have : (decWallet purse).map (fun w => (w.version, w.held.map Cred.row)) = some (1, [x.row]) := by
      unfold x; rw [sha256_eq]; decide +kernel
    obtain ⟨⟨v, l⟩, a, b⟩ := Option.map_eq_some_iff.1 this
    obtain ⟨rfl, b⟩ := Prod.mk.inj b
    obtain ⟨y, rfl, ey⟩ := List.map_eq_singleton_iff.1 b
    rw [a, show y = x from congrArg credOf ey]
  obtain ⟨w, rfl, ew⟩ := Option.map_eq_some_iff.1 (qr.trans dec)
  obtain ⟨y, my, ey⟩ := List.mem_map.1 (show x ∈ w.held.val.map credV by
    rw [show w.held.val.map credV = [x] from congrArg Wallet.held ew]; exact .head _)
  have en : y.ends.val = 20 := congrArg Cred.ends ey
  have t : n.now.val = 15 := nw.symm
  refine ⟨_, _, _, _, _, n, text _ purse_len, .init cfg_ok hm, congrArg Memory.shown q, e, w, _, _, ?_, er, ?_,
    h.chose g.2.1.1.chose, y, my, ⟨UScalar.eq_of_val_eq (congrArg (·.inp.kind) ey), by scalar_tac⟩, ?_,
    congrArg (·.inp.digest) ey, congrArg Cred.ext ey⟩
  · have := purse_len; simp only [text, vec, alloc.vec.Vec.length]; simp; omega
  · rw [show w.version.val = 1 from congrArg Wallet.version ew]; decide
  · rw [en, Runs.till, Runs.begun, t]; decide

set_option maxRecDepth 10000 in
theorem at_due : ∃ o p e old new, Runs.after cfg ((fetch.drop 15).map .got ++ [fill]) = some o ∧ o.pos = .DueSwap p ∧
    p.key = some e ∧ o.now.val = 5 ∧ o.act = .Swap 0#u8 old new := by
  obtain ⟨o, eo, ro⟩ := after_rel cfg_ok ((fetch.drop 15).map .got ++ [fill])
  have c := (at_late 15).resolve_right (by decide)
  have a : (match x3.2.1, x3.2.2 with | .dueSwap p, .swap 0 .. => p.key.isSome | _, _ => false) = true := by decide +kernel
  have p := ro.pos.trans (congrArg (·.2.1) c)
  have q := ro.act.trans (congrArg (·.2.2.bytes) c)
  change _ = x3.2.1 at p; change _ = x3.2.2.bytes at q
  split at a; swap; · cases a
  rename_i g _ _ e₁ e₂
  obtain ⟨u, y, z, e, hu, -⟩ := inv_swap (q.trans (congrArg Action.bytes e₂))
  obtain rfl : u = 0#u8 := byte_eq hu
  rw [e₁] at p
  obtain ⟨r, er⟩ : ∃ r, o.pos = .DueSwap r := by
    cases h : o.pos <;> rw [h] at p <;> first | exact ⟨_, rfl⟩ | cases p
  rw [er] at p; cases p
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans a)
  exact ⟨o, r, k, y, z, eo, er, hk, ro.now.symm, e⟩

theorem settled_met : ∃ w lag k Read S c l i o p e, Keys.Common w lag k Read S ∧ Runs.User c l k Read i ∧
    Runs.Visits c l i o ∧ o.pos = .DueSwap p ∧ p.key = some e ∧ o.now.val + lag < Runs.till (c i) o := by
  obtain ⟨Read, S, H, U⟩ := user
  obtain ⟨o, p, e, -, -, eo, a, b, t, -⟩ := at_due
  refine ⟨_, _, _, _, _, _, _, 0, o, p, e, H, U, ⟨logS _, List.IsSuffix.map _ ?_, (congrArg _ (moves_logS _)).trans eo⟩, a, b,
    by rw [Runs.till, Runs.begun, t]; decide⟩
  exact ((List.suffix_append_self_iff.2 ((List.drop_suffix ..).map _)).trans (List.suffix_cons ..)).trans (List.suffix_append ..)

set_option maxRecDepth 10000 in
/-- One more refill of cell 0 by object 0, if the record does not hold its period. -/
theorem again {s b l t} (h : Runs.Tries cfg s b l) (now : U64) (r : Rec.readTimes b = some t) (hb : b.length ≤ 65535)
    (n : t[0]? ≠ some (tick (cfgV cfg) now.val)) (young : now.val ≤ 100 := by decide) : ∃ s', Runs.Tries cfg s' (Rec.encTimes [tick (cfgV cfg) now.val])
      (([0#u8], now.val - now.val % 10) :: l) := by
  obtain ⟨o', R⟩ := reach_rel ((tries_inv h []).1 0)
  obtain ⟨o₁, e₁, R₁⟩ := R.move (.begin 1#u8 (vec [0#u8]).deref (vec []).deref now)
  obtain ⟨o₂, e₂, R₂⟩ := R₁.move (.got (.Bytes (text b hb)))
  obtain ⟨o₃, e₃, R₃⟩ := R₂.move (.got (.Bytes (text _ json_len)))
  obtain ⟨o₄, e₄, -⟩ := R₃.move (.got yes)
  have c₁ : start (cfgV cfg) o'.mem 1 (bytesV (vec [0#u8]).deref.val) (bytesV (vec []).deref.val) now.val =
      ((o'.mem, .dueRead (plan (cfgV cfg) 1 0 now.val), .read 0) : Next L Bytes Bytes Bytes) := by with_unfolding_all rfl
  have c₂ : step (cfgV cfg) o'.mem (.dueRead (plan (cfgV cfg) 1 0 now.val)) (evOf (.read 0) (.Bytes (text b hb))) =
      ((o'.mem, .list (plan (cfgV cfg) 1 0 now.val) b (Rec.encTimes [tick (cfgV cfg) now.val]), .list) : Next L Bytes Bytes Bytes) := by
    have : b.length ≤ maxRecord := hb.trans (by decide)
    simp only [evOf, eventV, BEvent.plain, vV_eq, text_val, step, Event.toTimes, Event.toBytes, if_pos this, orStop, r, Option.elim]
    erw [if_neg n]; rfl
  have c₃ (p : Plan) (m new) : (parsed (cfgV cfg) m p b new dirM).2.2 = .swap 0 b new := by
    have : (orElse .directory (Dir.shipped dirM (cfgV cfg).window)).toOption.map (·.listed.uri) = some [] := by decide +kernel
    unfold parsed
    rcases q : orElse .directory (Dir.shipped dirM (cfgV cfg).window) with _ | k <;> rw [q] at this
    · cases this
    · dsimp only; rw [show requestUrl (cfgV cfg) k.listed.uri = .ok [117] from if_pos (by decide)]
  have a := R₃.act
  simp only [moveOf, Obj.move] at a
  erw [c₁, c₂, step_list _ _ _ _ _ dirM_wf (text_val ..) json_len young, c₃] at a
  obtain ⟨u, y, z, e, hu, hy, hz⟩ := inv_swap a
  obtain rfl : u = 0#u8 := byte_eq hu
  have f₃ : o₃.field.val = [0#u8] := List.map_injective_iff.2 (fun _ _ x => UScalar.eq_of_val_eq (congrArg BitVec.toNat x)) R₃.field.symm
  have n₃ : o₃.now.val = now.val := R₃.now.symm
  have T₁ := h.move (i := 0) e₁ fun _ _ _ q => by cases q
  have T₂ := T₁.move (i := 0) (o := o₂) (mv := .got (.Bytes (text b hb))) (by rw [Function.update_self]; exact e₂) fun _ _ _ q => by cases q
  have T := T₂.move (i := 0) (o := o₃) (mv := .got (.Bytes (text _ json_len))) (by rw [Function.update_self]; exact e₃)
    fun _ _ _ q => by cases q
  have := T.swap (i := 0) (old := y) (new := z) (ev := yes) (o := o₄) (by rw [Function.update_self]; exact e) hy
    (by rw [Function.update_self]; exact e₄)
  rw [Function.update_self, f₃, Runs.begun, n₃, show Runs.str z = _ from hz] at this
  exact ⟨_, this⟩

theorem thrice : ∃ s s' b b', Runs.Tries cfg s b [([0#u8], 10), ([0#u8], 0)] ∧
    Runs.Tries cfg s' b' [([0#u8], 0), ([0#u8], 10), ([0#u8], 0)] := by
  obtain ⟨m, hm, -⟩ := ok_of memory_spec
  obtain ⟨_, a⟩ := again (t := []) (.init [] cfg_ok hm) 5#u64 (by decide +kernel) (by decide) (by decide)
  obtain ⟨_, b⟩ := again (t := [1]) a 15#u64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, c⟩ := again (t := [11]) b 5#u64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨_, _, _, _, b, c⟩

/-- Two swaps in order meet the hypotheses of `OneTryEach`; without the order a period is noted twice. -/
theorem tried : (∃ c s b l cell, Runs.Tries c s b l ∧ let m := l.filter (·.1 = cell)
      m.length = 2 ∧ m.Pairwise (fun later earlier => earlier.2 ≤ later.2) ∧ ∀ x ∈ m, x.2 + 1 < 2 ^ 64) ∧
    ∃ c s b l cell, Runs.Tries c s b l ∧ ¬ (l.filter (·.1 = cell)).Nodup :=
  have ⟨_, _, _, _, a, b⟩ := thrice
  ⟨⟨_, _, _, _, [0#u8], a, by decide⟩, _, _, _, _, [0#u8], b, by decide⟩

end Sylvanite.Impl.Tok.Cl.Wit
