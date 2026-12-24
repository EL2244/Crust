import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.KeyOpenSaid
import Refine.MoulinMajorityFull.Proof.LocalRuns
import Refine.MoulinMajorityFull.Proof.WireBitsPack
open Common Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
open Moulin.Proof.Box (Ora)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem tieRow_ora (rid : Dig) (ω : Omega) (l : ℕ) (hl : l < 21) (n : ℕ) (hn : n < 1280) :
    nth (X.gOf "tie" [List.ofFn rid, MoulinMajority.pack [(false, 12)] (ofP (nth ω)), le 2 l]) n =
      X.ora (.tie rid ω) ⟨l, hl⟩ ⟨n, hn⟩ := by
  have hlen : ∀ (r : Dig) (w : Omega) (k : ℕ), [List.ofFn r, MoulinMajority.pack [(false, 12)] (ofP (nth w)), le 2 k].map List.length =
      [64, Form.size [(false, 12)], 2] := by
    intro r w k
    simp only [List.map_cons, List.map_nil, List.length_ofFn, le, List.length_map, List.length_range]
    rw [Byte.pack_length]
  have hex : ∃ x : Dig × Omega × Fin 21, encode [List.ofFn rid, MoulinMajority.pack [(false, 12)] (ofP (nth ω)), le 2 l] =
      encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2] := ⟨(rid, ω, ⟨l, hl⟩), rfl⟩
  unfold Tables.gOf Tables.call
  dsimp only
  rw [dif_pos ⟨rfl, hex⟩]
  obtain ⟨h1, h2, h3⟩ : hex.choose.1 = rid ∧ hex.choose.2.1 = ω ∧ hex.choose.2.2 = ⟨l, hl⟩ := by
    have e := Code.encode_inj_of_lengths (by rw [hlen, hlen]) hex.choose_spec
    simp only [List.cons.injEq] at e
    obtain ⟨e1, e2, e3, -⟩ := e
    refine ⟨(List.ofFn_injective e1).symm, ?_, ?_⟩
    · have e4 := congrArg (MoulinMajority.unpack [(false, 12)]) e2
      rw [Byte.unpack_pack, Byte.unpack_pack] at e4
      funext j
      have hs : Form.span [(false, 12)] = (12, 0) := by decide
      rw [hs] at e4
      have e5 := congrArg Prod.fst (congrFun e4 j.val)
      simp only [MoulinMajority.cut, ofP, if_pos j.isLt, nth, dif_pos j.isLt] at e5
      exact e5.symm
    · exact Fin.ext (Byte.le_inj (by have := hex.choose.2.2.isLt; omega) (by omega) e3).symm
  rw [nth, dif_pos (show n < 2 ^ 25 by omega)]
  dsimp only
  rw [if_pos hn, h1, h2, h3, nth, dif_pos hn]

theorem late_ask_matrix {T L β : Type} {kind : T → Halt → Prop} {c : Aeneas.Std.Result (T × L)} {line : L → Line}
    {R : T → L → Last β × Here G → Prop} (d : Duty G) (keep : OutputShares) (H : Here G) (l0 : Line) (rho : Shared.Gauss.Key)
    (k : Mat → PostCommit G β)
    (h : Meets X.toTables line kind c ((lateP (partyRole X.K) keep (serve d keep) (k (X.toTables.ora (.a rho)))).run H) l0 R) :
    Meets X.toTables line kind c ((lateP (partyRole X.K) keep (serve d keep) (.ask (.matrix rho) k)).run H) l0 R := by
  unfold Meets at h ⊢
  intro hg
  have e : ((lateP (partyRole X.K) keep (serve d keep) (.ask (.matrix rho) k)).run H).run =
      Prog.ask (.ora (.a rho)) fun y => ((lateP (partyRole X.K) keep (serve d keep) (k y)).run H).run := by
    simp only [lateP, serve, lift, query, StateT.run_bind, StateT.run_lift, ExceptT.run_bind, ExceptT.run_lift]
    rfl
  rw [e] at hg ⊢
  exact h fun z hz => hg z (List.mem_cons_of_mem _ hz)

theorem late_ask_weights {T L β : Type} {kind : T → Halt → Prop} {c : Aeneas.Std.Result (T × L)} {line : L → Line}
    {R : T → L → Last β × Here G → Prop} (d : Duty G) (keep : OutputShares) (H : Here G) (l0 : Line) (rid : Dig) (ω : Omega)
    (k : Weights → PostCommit G β)
    (h : Meets X.toTables line kind c ((lateP (partyRole X.K) keep (serve d keep) (k (X.toTables.ora (.tie rid ω)))).run H) l0 R) :
    Meets X.toTables line kind c ((lateP (partyRole X.K) keep (serve d keep) (.ask (.weights rid ω) k)).run H) l0 R := by
  unfold Meets at h ⊢
  intro hg
  have e : ((lateP (partyRole X.K) keep (serve d keep) (.ask (.weights rid ω) k)).run H).run =
      Prog.ask (.ora (.tie rid ω)) fun y => ((lateP (partyRole X.K) keep (serve d keep) (k y)).run H).run := by
    simp only [lateP, serve, lift, query, StateT.run_bind, StateT.run_lift, ExceptT.run_bind, ExceptT.run_lift]
    rfl
  rw [e] at hg ⊢
  exact h fun z hz => hg z (List.mem_cons_of_mem _ hz)

omit X in
theorem omega_write (s : Slice field.Fp) (ω : Omega) (hs : Check.Tab Check.IsP s.val 12 fun k => nth ω k)
    (b : alloc.vec.Vec U8) (hb : wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s = ok b) :
    Rust.bytes b.val = MoulinMajority.pack [(false, 12)] (ofP (nth ω)) := by
  obtain ⟨b', hb', e⟩ := spec_imp_exists (Bits.write_values_spec fpLaws fp_bits (by decide) s
    (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (hs.2 i hi).1)
    (by rw [hs.1]; scalar_tac))
  rw [hb] at hb'
  obtain rfl : b = b' := by simpa using hb'
  rw [e, Bits.pack_one, residues_of fpLaws s.val 12 (fun k => nth ω k) hs.1 (fun k hk => by
    have := (hs.2 k (hs.1 ▸ hk)).2
    simp [valAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hs.1 ▸ hk)]
    exact this)]
  simp [Bits.wordsOf, ofP]
  rfl

end Refine.MoulinMajorityFull
