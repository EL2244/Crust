import Refine.Pingo.Proof.Plays.Pool
import Refine.Pingo.Proof.Plays.Roots
import Refine.Pingo.Proof.Plays.Commit
import Refine.Pingo.Proof.Plays.Reveal
import Refine.Pingo.Proof.Plays.Score
import Refine.Pingo.Proof.Plays.Prove
import Refine.Pingo.Proof.Plays.Answer
/-! # The steps on bytes are steps of the model's party -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Pl

theorem follows : Follows := fun _ W ok fresh s z v y x => by
  cases y
  exacts [follows_coins W ok fresh s z v _ x ⟨_, rfl⟩, follows_roots W ok fresh s z v _ x rfl, follows_toss W ok fresh s z v _ x ⟨_, rfl⟩,
    follows_ready W ok fresh s z v _ x ⟨_, rfl⟩, follows_commit W ok fresh s z v _ x ⟨_, rfl⟩, follows_reveal W ok fresh s z v _ x ⟨_, _, _, _, rfl⟩,
    follows_score W ok fresh s z v _ x ⟨_, _, rfl⟩, follows_prove W ok fresh s z v _ x ⟨_, _, _, rfl⟩,
    follows_answer W ok fresh s z v _ x ⟨_, _, _, _, _, rfl⟩]
theorem decodes : Decodes := fun _ W ok fresh s z v y x r s' A hs ha h => by
  have : ∃ y', W.step ok fresh y' = W.step ok fresh y ∧ (W.Approved ok y → W.Approved ok y') ∧ W.Encodes z y' x := by
    revert A hs h
    cases y
    exacts [decodes_coins W ok fresh s z v _ x r s' ⟨_, rfl⟩, decodes_roots W ok fresh s z v _ x r s' rfl, decodes_toss W ok fresh s z v _ x r s' ⟨_, rfl⟩,
      decodes_ready W ok fresh s z v _ x r s' ⟨_, rfl⟩, decodes_commit W ok fresh s z v _ x r s' ⟨_, rfl⟩,
      decodes_reveal W ok fresh s z v _ x r s' ⟨_, _, _, _, rfl⟩, decodes_score W ok fresh s z v _ x r s' ⟨_, _, rfl⟩,
      decodes_prove W ok fresh s z v _ x r s' ⟨_, _, _, rfl⟩, decodes_answer W ok fresh s z v _ x r s' ⟨_, _, _, _, _, rfl⟩]
  exact this.imp fun _ e => ⟨e.1, e.2.1 ha, e.2.2⟩
theorem rests : Rests := fun _ W s z v A hs => by
  refine ⟨fun x r s' hr => ?_, fun b => ?_⟩
  · obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hr
    rcases q with _ | ⟨⟨a, s1⟩, t⟩ <;> cases e
    cases s <;> try cases hq
    obtain ⟨_, _, h0, h⟩ := bind_ok hq
    obtain ⟨-, rfl⟩ := need_ok h0
    rw [get_next] at h
    rename_i e _
    cases z <;> try exact hs.elim
    rcases w : W.O.step e x with _ | _ | y | _ <;> rw [w] at h <;> cases h
    exact ⟨hs.1, A.goes e x y hs.2 w⟩
  · cases s <;> try exact hs
    simp only [ahead]
    split
    · cases z <;> exact hs
    · exact hs
theorem ends_pool {Γ : Family} (W : World Γ) (ok z v e) : W.Gives ok none (.error e, .ended) z v .roots := by
  refine ⟨none, .ended, v, ?_, trivial, trivial⟩
  cases z
  case started pid => exact (does_act (b := 0) (x := .result pid) ((can_ask (.result pid W.L)).on _)).seq (Does.ret _ _)
  all_goals exact Does.ret (g' := W.table 0 none) (h := Vault.serve W.key.1.2 W.part W.L W.K.j) _ _
theorem closes {Γ : Family} (W : World Γ) (ok s z v e) (b : ℕ) (hs : W.Same v s z) : ∃ y, W.Gives ok none (.error e, close b s) z v y := by
  have stay (hz : z.step W.key ok W.L W.K.j (.commit (Fin.last _)) = pure (none, z)) : ∃ y, W.Gives ok none (.error e, s) z v y :=
    ⟨.commit (Fin.last _), none, z, v, by rw [hz]; exact Does.ret _ _, hs, trivial⟩
  cases s <;> cases z <;> try exact hs.elim
  case ready.ready x tr n u m tr' =>
    obtain ⟨hp, rfl, rfl, hm, ho⟩ := hs
    by_cases c : b < W.L.blocks.val
    · let k : Serial := ⟨b, c.trans W.L.blocks.2⟩
      have use (y : In Γ) (hy : y.block = some k) (h : _root_.Pingo.blocking W.key W.L W.K.j u m tr' k ok y (u.block k) = pure (none, .used)) :
          W.Gives ok none (.error e, close b (.ready x _ _)) (.ready u m tr') v y :=
        ⟨none, .ready { u with block := Function.update u.block k .used } m tr', v, by
          simp only [_root_.Pingo.Stage.step, hy, if_pos (show k < W.L.blocks from c), h]; exact Does.ret _ _,
          ⟨pool_set (b := k) hp c Apart.rfl trivial, rfl, rfl, hm, ho⟩, trivial⟩
      rcases eb : u.block k with _ | _ | _ | _ | _ | _ | _ | _
      case rooted => exact ⟨_, use (.score k 0) rfl (by rw [eb]; rfl)⟩
      all_goals exact ⟨_, use (.commit k) rfl (by rw [eb]; rfl)⟩
    · rw [close, List.set_eq_of_length_le (by rw [hp.2.2.2.1]; omega)]
      exact stay (by simp only [_root_.Pingo.Stage.step, In.block, if_neg (Fin.le_last W.L.blocks).not_gt])
  all_goals exact stay rfl
theorem stops : Stops := fun _ W ok fresh s z v e s' hs h => by
  have pool {f x} (h : Signer.pooling f x s = some (.error e, s')) : ∃ y, W.Gives ok none (.error e, s') z v y := by
    obtain ⟨q, -, t⟩ := Option.map_eq_some_iff.1 h
    rcases q with _ | _ <;> cases t
    exact ⟨_, ends_pool ..⟩
  have block {f x} (h : blocking f x s = some (.error e, s')) : ∃ y, W.Gives ok none (.error e, s') z v y := by
    have far : close (2 ^ 16) s = s := by
      cases s <;> try rfl
      cases z <;> try exact hs.elim
      rw [close, List.set_eq_of_length_le (by rw [hs.1.2.2.2.1]; exact W.L.blocks.2.le)]
    have same := closes W ok s z v e (2 ^ 16) hs
    rw [far] at same
    cases s <;> try (cases h; exact same)
    simp only [blocking] at h
    split_ifs at h <;> try (cases h; exact same)
    obtain ⟨q, -, t⟩ := Option.map_eq_some_iff.1 h
    rcases q with _ | _ <;> cases t
    exact closes W ok _ z v e _ hs
  rcases h with ⟨y, x, h⟩ | ⟨x, h⟩ | ⟨b, rfl⟩
  · cases y <;> rw [World.step] at h
    exacts [pool h, pool h, pool h, pool h, block h, block h, block h, block h, block h]
  · exact pool h
  · exact closes W ok s z v e b hs
theorem opening : Opens := fun _ K S most fresh x r ℓ s t hS h => by
  rw [opens, get_next] at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨b, _, h1, h⟩ := bind_ok h
  obtain ⟨k, _, h2, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, h3, h⟩ := bind_ok h
  obtain ⟨⟨⟩, -⟩ := pure_ok h
  obtain ⟨⟨rfl, c1, c2, -⟩, -⟩ := need_ok h3
  refine ⟨⟨S, ⟨b, (num_ok h1).1⟩, ⟨k, (num_ok h2).1⟩⟩, fix 32 _, rfl, rfl,
    by rw [show K.party = fun p => (S p).val from funext fun p => by rw [Signer.party, hS]; rfl], c1, c2, (ofFn_read ..).symm, fun W v e1 e2 => ⟨?_, (ofFn_read ..).symm⟩⟩
  rw [e2, show W.K.party = K.party from funext fun p => by rw [Signer.party, Signer.party, e1]]
theorem plays : Plays := ⟨opening, follows, decodes, stops, rests⟩

end Refine.Pingo
