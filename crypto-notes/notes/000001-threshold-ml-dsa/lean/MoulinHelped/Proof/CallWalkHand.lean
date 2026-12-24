import MoulinHelped.Proof.CallWalkEnd
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.Linking.Pure MoulinHelped.Byte
open Moulin.Engine (nth)
variable {G : Setup} {g : Fix'} {z z' : St G} {m : CoordRuns G} {l : Link G} {t : Task G} {h : RoundLog G} {i j : Party G} {key : KeyInfo}

theorem key_same {σ : Mach G} {key' : KeyInfo} (u : KeyHashed σ key' (hashOf g "key" (keyInput g key))) (n : ¬ Clashes g key σ) :
    key'.rho = key.rho ∧ key'.t = key.t := by
  obtain ⟨x, len, u⟩ := u
  have e := (enc_cons (label_small _ (by decide)) (label_small _ (by decide)) (by_contra fun e => n ⟨_, u, e, rfl⟩)).2
  replace e := enc_inj (fun p m => ?_) (.inr (by simp)) e
  · simp only [keyInput, List.cons.injEq, and_true] at e
    have c (T : Vec 6 Fq) : cut (Form.span [(true, 1536)]) (ofQ (nth T)) = ofQ (nth T) := by
      funext n
      simp only [cut, Form.span, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, span, ofQ]
      by_cases hn : n < 1536 <;> simp [hn, nth]
    refine ⟨List.ofFn_injective e.1, funext fun n => ?_⟩
    simpa [ofQ, nth] using congrArg (fun v => (v n.val).2) (pack_inj _ _ _ (c _) (c _) e.2.1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m <;> rw [m]
    exacts [small_of (n := 32) (by rw [List.length_ofFn]), small_of (pack_len ..) (by norm_num [Form.size, width]), small_of len]
theorem size_small (hG : G.Ok) {S : Finset (Party G)} {K : Size} (ok : (Task.batch S key K).Ok) :
    K.attempts ≤ 32 ∧ K.slots < 256 ∧ K.holderCount < 256 ∧ (K.slots = 0 → K.holderCount = 0) ∧ (∀ p ∈ K.signers, p < 256) := by
  have S128 : #S ≤ 128 := by
    rw [← card_image_of_injOn (s := S) ((hG.2 _).1.injOn.mono (coe_subset.2 ok.1))]
    exact (card_le_card fun x m => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 m; exact mem_Icc.2 (hG.1 j)).trans (by simp : #(Icc 1 128) ≤ 128)
  have := ok.2.2.2.2.2.2
  have kp (p : ℕ) (hp : p ∈ K.signers) : p < 256 := by
    obtain ⟨j, -, rfl⟩ := mem_image.1 (ok.2.2.1.2.2 hp)
    have := (hG.1 j).2; omega
  refine ⟨ok.2.2.2.2.1, ?_, ?_, ?_, kp⟩ <;> omega
def cutAll (l : Link G) (w : Party G → Option Bytes) (j : Party G) : Parts G := ((w j).bind (parts l j)).getD []
variable (g key t h l) in
structure Ready (M : Party G → Parts G) (c : Party G → ℕ) (L : Party G → Link G) (m : CoordRuns G) (z : St G) : Prop where
  fitted : Fitted l M
  written : Written g l M L z
  twins : 1 ≤ h.length → Mated t L z
  held : ∃ j v, (j, key, v) ∈ (lt z.2).stored
  waits : ∀ j ∈ t.parties \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ ((L j).isOpen ∨ Parted t (L j)) ∧ Waits g t h j (L j) z
theorem Ready.open {M c L} (R : Ready g l t h key M c L m z) (e : l.task = t) (n : l.n ≠ lockAt t) (hj : j ∈ t.parties \ G.corrupt) : (L j).isOpen :=
  (R.waits j hj).2.2.1.resolve_right fun u => n ((R.written.wrote j (e ▸ hj)).2.1.n.symm.trans u.2)

end MoulinHelped.ByteBlame.Road
