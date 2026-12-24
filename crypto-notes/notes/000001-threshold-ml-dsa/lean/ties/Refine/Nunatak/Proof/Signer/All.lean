import Refine.Nunatak.Proof.Signer.Methods
import Refine.Nunatak.Proof.Signer.Adding
import Refine.Nunatak.Proof.Signer.Proving
/-! # The methods below read, write and exchange -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}

theorem methods [nunatak.Ext] (W : Words64) (R : Serves S I) (T : Proofs) : Methods S I P where
  take := take_spec W
  flag := read_flag_spec W
  total _ := total_spec
  put := put_spec
  joined := joined_spec
  append a b ha hb := append_spec a b (by rw [room64 W]; omega)
  label s hs first i e := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    exacts [label_of_flag label_names.2.2.2.1 (by decide) e, label_of_flag label_names.2.2.2.2.2.1 (by decide) e,
      label_of_flag label_names.2.2.2.2.1 (by decide) e]
  key _ f := exchange_key_spec R f.common f.sid
  pad k s l n i y hk hl := WP.spec_mono (pad_spec k s l n y (P := (· = S.pad (bytes s.val) i n.val))
    (WP.spec_mono (R.pad k s l n i hk hl) fun _ g => ⟨_, g, rfl⟩)) fun _ ⟨_, e, g⟩ => e ▸ g
  unframe _ _ _ i n T y hk hs e hT hy := WP.spec_mono (unframe_spec W R hk hs e n T y hT hy) fun _ g => by
    revert g
    cases unwrap S I i n.val (bytes T.val) (bytes y.val)
    exacts [id, fun ⟨z, a, b, _⟩ => ⟨z, a, b⟩]
  readEnd _ _ y a b f t s n pe turn ha hy e nb front :=
    read_end_spec W R f t s n pe y a ha hy b e (turn.imp_right fun z => ⟨z, nb, front⟩)
  half _ _ h e l := WP.spec_mono (half_spec R W h e l) fun _ g => g.2
  readHalf _ _ y a mine h := read_half_spec R W h y a mine
  at_ _ _ := Core.at
  first := firstPart_eq S.ans
  halves _ _ _ _ := nextHalves_eq
  values _ _ h := prepared_values R W h
  start _ _ h := start_proofs_spec W T R h
  swap _ _ y a h := read_swap_spec W T R h y a
  readCoin _ _ y a h := read_coin_spec W T R h y a
  readLevel _ _ y a h := read_level_spec W T R h y a
  writeCoin _ _ z h b := write_coin_spec W T R h b z
  writeLevel _ _ z h := write_level_spec W T R h z

end Refine.Nunatak.Engine.Exchange
