import Refine.ChainLocked.Witness.Scope.View
import Refine.ChainLocked.Proof.Session
import Refine.ChainLocked.Proof.Judge
import Refine.ChainLocked.Proof.Sound.Parts
import Refine.Chain.Proof.Real
/-! # The premises on the scope are met together, and a row and a share leave -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet hiding Runs
open Refine.Freshet.Run
open Refine.Freshet.Code (slice)
open Meeting

/-- The crates' own hashes, and a relay that cuts nothing. -/
@[reducible] def Meeting.calls : Ext where
  toChain := Refine.Chain.realExt
  toFreshet := total
  ext_frame _ _ := ok none
  ext_shape _ _ := ok none
  prepare_wire_digest := chain_locked_hash.prepare.wire.digest
theorem Meeting.runs (hw : Refine.RangeKeys.Wide) (rnd) :
    Runs Meeting.calls (Refine.Chain.screened rnd) oracles ⟨fun _ _ => none, fun _ _ => none⟩ :=
  ⟨hw, (Refine.Chain.real_primitives _).1, total_runs, fun _ _ _ _ => (spec_ok _).2 rfl,
    fun _ _ _ _ => (spec_ok _).2 ⟨rfl, nofun⟩, fun l x h0 hl => spec_mono (Refine.Chain.hash_labelled_spec l x hl h0) fun r hr =>
      Subtype.ext (hr.trans (List.Vector.toList_ofFn _).symm)⟩
theorem Meeting.gave {r h a y} (e : madeOf r h = (some (some a), y)) : ∃ v, r = .Ok (some v) ∧ holdingOf h = y := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rcases r with (_ | v) | _ <;> cases e1
  exact ⟨v, rfl, e2⟩

theorem scopeMet : ScopeMet := fun hw => by
  obtain ⟨⟨_⟩, -⟩ := fieldExists
  have hO := oracles_real
  obtain ⟨-, ex, -⟩ := shares_eq hO
  obtain ⟨r, -, h⟩ := spec_imp_exists (settings.1 4#usize)
  obtain ⟨s, rfl, hs⟩ := (if_pos four_ok).mp h
  obtain ⟨eT, sT⟩ := slice_is hw (b := sheet) (l_sheet.trans_lt (by norm_num))
  obtain ⟨T, -, hT, gT⟩ := spec_imp_exists (value_of ((tables oracles four).1 (X := total) s _ ⟨hw, total_runs, hs⟩ sT)
    (eT.symm ▸ sheet_reads oracles (by unfold key; exact ex)))
  obtain ⟨y, -, hy, gy⟩ := spec_imp_exists (value_of (((votes oracles).2.2 (X := total) T hw total_runs gT).1 ⟨⟨slice (kept oracles)⟩⟩) (by
    rw [hT, vec_mk_val, (slice_is hw (b := kept oracles) ((l_kept _).trans_lt (by norm_num))).1, loads]))
  have tab : y.tab = T.tab := Std.Array.ext _ _ (bytes_injective
    ((congrArg Refine.Freshet.Spec.Holding.tab hy).trans (congrArg Refine.Freshet.Spec.Table.tab hT).symm))
  have runs := runs hw (pure [])
  let x : session.Session := ⟨T.setting, ⟨T.tab, T.terms, T.keys⟩, some ⟨T⟩, some ⟨y⟩⟩
  have gx : SessionGood x := ⟨gT.setting, ⟨gT.ok.1, gT.keys⟩, by rintro _ ⟨⟩; exact ⟨gT, rfl, rfl⟩, by rintro _ ⟨⟩; exact ⟨⟨T⟩, rfl, tab, gy⟩⟩
  have es : (sessionOf x).s = four := congrArg Refine.Freshet.Spec.Table.s hT
  have eτ : (sessionOf x).card.terms = terms := congrArg Refine.Freshet.Spec.Table.terms hT
  let C : held.Scope := ⟨⟨x⟩, zero, 0#u64, ⟨.repeat _ 0#u8⟩, true⟩
  let K : _root_.Consensus.Committee := .replicate T.setting.n.val ⟨.replicate 48 0, []⟩
  have gC : ScopeGood K C := ⟨gx, List.length_replicate⟩
  let p : chain_core.vote.Proposal := ⟨0#u64, 1#u64, 0#u64, .new U8⟩
  obtain ⟨-, -, new, own⟩ := (casts _ _ _ (X := Meeting.calls) runs).2 x gx
  obtain ⟨covers, message, -⟩ := (judges _ _ _ (X := Meeting.calls) runs K (.new U8) (by simp [Short])).2.2.2 C (.new U8) false gC (by simp [Small])
  obtain ⟨m, em, hm⟩ := spec_imp_exists (message p (by simp [p, Small]))
  replace hm : bytes m.deref.val = M := (congrArg bytes (deref_val m)).trans hm
  have sm : Short m.deref.val := by rw [Short, ← bytes_length, hm]; decide +kernel
  obtain ⟨c, a, y₁, b, z, read, one, two⟩ := votes_leave oracles
  obtain ⟨eh, sh⟩ := slice_is hw (b := head oracles) (by simp [head, T₁, Refine.Freshet.Spec.bytesG, Refine.Nilas.first])
  have N := notarizations oracles four (X := total) s ⟨hw, total_runs, hs⟩
  obtain ⟨k, -, hk, gk⟩ := spec_imp_exists (value_of (N.1 m.deref (slice (head oracles)) sm).1 (by rw [hm, eh, read]))
  obtain ⟨o, -, ho, no⟩ := spec_imp_exists (N.2.1 k).1
  obtain ⟨⟨r₁, h₁⟩, e₁, g₁, o₁⟩ := spec_imp_exists ((own ⟨T⟩ rfl y 0#usize 1#u64 m.deref (fun _ => gy) (by decide) sm).1 true)
  obtain ⟨v₁, rfl, q₁⟩ := gave (g₁.trans (by rw [hy, hT, bytesOf, hm]; exact one))
  have so : OpenedGood (sessionOf x).s.n o := ⟨by rw [es, no]; exact gk.2, by
    rw [Short, ← bytes_length, show bytes o.message.val = _ from congrArg Refine.Freshet.Spec.Opened.message ho, hk,
      show c.accept.message = M from (readClaim_parts read).1]
    decide +kernel⟩
  obtain ⟨⟨r₂, h₂⟩, e₂, -, g₂⟩ := spec_imp_exists ((own ⟨T⟩ rfl h₁ 0#usize 1#u64 m.deref o₁ (by decide) sm).2
    (some (⟨slice (head oracles)⟩, o)) (by rintro _ ⟨⟩; exact so))
  obtain ⟨v₂, rfl, -⟩ := gave (g₂.trans (by
    rw [es, q₁, hT, bytesOf, hm, Option.map_some, pairOf, ownedOf, vec_mk_val, eh, ho, hk]; exact two))
  refine ⟨Meeting.calls, _, oracles, _, K, C, runs, hO.real, gC,
    ⟨gT.setting.ok, List.length_replicate, by simp [Scope.tab, scopeOf, sessionOf, cardedOf], by rintro _ ⟨⟩; exact ⟨gT.ok, rfl, rfl, rfl⟩⟩,
    eq_ok (spec_mono (new zero 0#u64 _ true) fun _ e => e.trans (if_pos (by rw [eτ]; rfl))), ⟨T⟩, rfl, ⟨y⟩, rfl, p, m, _, v₁, h₁, v₂, h₂,
    eq_ok (spec_mono (covers 0#u64 1#u64) fun _ e => e.2 ⟨rfl, ?_⟩), em, e₁, e₂⟩
  rw [show (scopeOf K C).session.card.terms = terms from eτ]
  simp [Refine.Freshet.Spec.Terms.place, terms, Except.toBool]

end Refine.ChainLocked
