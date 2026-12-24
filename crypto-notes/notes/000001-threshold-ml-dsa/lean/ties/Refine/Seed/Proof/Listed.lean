import Refine.Seed.Statement.Listed
import Refine.Seed.Proof.Log
import Refine.Seed.Proof.Tree
/-! # The test that an identity stands at its place -/
namespace Refine.Seed.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result varve Refine.Seed Rust

theorem pairs_spec (keys : setup.Keyring) (hk : keys.parties.length = keys.keys.length) (j : U16) (key : ext.SigningKey) :
    setup.Keyring.pairs keys j key ⦃ r =>
      r = true ↔ ∃ k ∈ ((nats keys.parties.val).idxOf? j.val).bind (keys.keys.val[·]?), k.tr = key.1.parts.tr ⦄ := by
  obtain ⟨sk, t⟩ := key
  unfold setup.Keyring.pairs
  refine spec_bind (Trees.place_spec _ j) fun o ho => ?_
  rw [deref_val, ← Log.Proof.idxOf_nats] at ho
  rw [← ho]
  rcases o with _ | a
  · exact (spec_ok _).2 (by simp)
  have ha : a.val < keys.keys.val.length := by
    have := (List.idxOf?_eq_some_iff.1 ho.symm).1
    simp only [nats, List.length_map, alloc.vec.Vec.length] at this hk; omega
  dsimp only
  step as ⟨pk, e⟩
  simp only [mldsa.sign.SigningKey.tr, lift, bind_tc_ok]
  refine spec_mono (Log.Proof.same_spec _ _) fun r h => h.trans ?_
  simp only [Option.map_some, Option.bind_some, List.getElem?_eq_getElem ha, Option.mem_def, Option.some.injEq, exists_eq_left', ← e]
  exact ⟨fun x => Aeneas.Std.Array.ext _ _ (by simpa using x), fun x => by rw [x]⟩

/-- The seed of the ML-KEM key meets P, and each such seed gives the key ek. -/
theorem listed_spec [varve.Ext] (id : setup.Identity) (keys : setup.Keyring) (hk : keys.parties.length = keys.keys.length)
    (enc : Slice (alloc.vec.Vec U8)) (j : U16) {P : Array U8 64#usize → Prop} {ek : List ℕ} (h1 : hash.kem_seed id.secret ⦃ P ⦄)
    (h2 : ∀ s, P s → ext.kem_key s ⦃ v => nats v.val = ek ⦄) :
    setup.Identity.listed id keys enc j ⦃ r => r = true ↔ Listed keys enc.val id ek j.val ⦄ := by
  unfold setup.Identity.listed Listed
  split
  · exact (spec_ok _).2 (iff_of_false nofun fun h => by scalar_tac)
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 (iff_of_false nofun fun ⟨_, _, _, h, _⟩ => by
      have := (List.getElem?_eq_some_iff.1 h).1; scalar_tac)
  refine spec_bind (pairs_spec keys hk j id.signing) fun b hb => ?_
  split
  swap
  · exact (spec_ok _).2 (iff_of_false nofun fun h => ‹¬ _› (hb.2 h.2.1))
  simp only [setup.Identity.kem_seed, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_assoc, bind_tc_ok]
  refine spec_bind h1 fun s hs => spec_bind (h2 s hs) fun v hv => ?_
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨x, hx⟩
  refine spec_mono (Log.Proof.same_spec _ _) fun r h => h.trans ?_
  have e : i3.val = j.val - 1 := by scalar_tac
  have l : j.val - 1 < enc.val.length := by scalar_tac
  rw [deref_val, deref_val, and_iff_right (by scalar_tac), and_iff_right (hb.1 ‹_›), List.getElem?_eq_getElem l, ← hv, hx]
  simp only [e, Option.mem_def, Option.some.injEq, exists_eq_left']
  exact ⟨fun a => by rw [a], fun a => (nats_injective a).symm⟩

theorem lists_spec [varve.Ext] (st : setup.Setup) (hk : st.keys.parties.length = st.keys.keys.length) (id : setup.Identity)
    (j : U16) {P : Array U8 64#usize → Prop} {ek : List ℕ} (h1 : hash.kem_seed id.secret ⦃ P ⦄)
    (h2 : ∀ s, P s → ext.kem_key s ⦃ v => nats v.val = ek ⦄) :
    setup.Setup.lists st id j ⦃ r => r = true ↔ Listed st.keys st.encapsulation.val id ek j.val ⦄ := by
  simpa only [setup.Setup.lists, deref_val] using listed_spec id st.keys hk st.encapsulation.deref j h1 h2

end Refine.Seed.Proof
