import Refine.Seed.Statement.Links
import Refine.Seed.Proof.Pack
import Refine.Seed.Proof.Parse
import Refine.Seed.Proof.Lock
import Seed.Main

/-! # Links from the code's values to the model's claims -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Finset Refine.Seed Rust
open _root_.Seed.Keys (InRange app unpack)
open _root_.Seed.Timelock (Kem Ek Sent verdict)
attribute [local irreducible] List.ofFn

namespace Links

/-- The bytes of a key. -/
def keyNats (k : Key) : List ℕ := List.ofFn fun i => (k i).val

theorem keyNats_inj {a b : Key} (h : keyNats a = keyNats b) : a = b :=
  funext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

theorem nats_key (a : Array U8 32#usize) : nats a.val = keyNats (key a) := by
  have hl : a.val.length = 32 := a.property
  refine List.ext_getElem (by rw [keyNats, nats, List.length_map, List.length_ofFn, hl]) fun i h1 h2 => ?_
  have hi : i < a.val.length := by rwa [nats, List.length_map] at h1
  simp only [nats, keyNats, key, List.getElem_map, List.getElem_ofFn, byte_val]
  rw [getElem!_pos a.val i hi]

theorem nats_capsule (b : List U8) (h : 1568 ≤ b.length) :
    nats (b.take 1568) = capsuleBytes fun i => byte (b.getD i.val 0#u8) := by
  refine List.ext_getElem (by rw [capsuleBytes, nats, List.length_map, List.length_ofFn, List.length_take]; omega) fun i h1 h2 => ?_
  have hi : i < 1568 := by rwa [capsuleBytes, List.length_ofFn] at h2
  simp only [nats, capsuleBytes, List.getElem_map, List.getElem_ofFn, byte_val, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by omega)]

end Links
open Links

theorem named_signed : NamedSigned := by
  intro st signed P signers corrupt vote y hd hs hc hy
  classical
  have hl : (signed.val.map fun z => nats z.val) = (signers.map vote).map keyNats := by
    rw [← hs, List.map_map]; exact List.map_congr_left fun z _ => nats_key z
  have cnt : ∀ z : Key, ((signers.map vote).map keyNats).count (keyNats z) = (signers.map vote).count z := fun z =>
    List.count_map_of_injective _ _ (fun _ _ => keyNats_inj) z
  have sole : ∀ z : Key, st.t.val ≤ (signers.map vote).count z → z = y := fun z hz => by
    refine _root_.Seed.signed_seed P Key st.t.val (signers.filter (vote · = z)).toFinset corrupt vote y z ?_ hc hy ?_
    · rw [List.toFinset_card_of_nodup (hd.filter _), ← List.countP_eq_length_filter]
      rw [List.count_eq_countP, List.countP_map] at hz
      exact hz.trans (le_of_eq (List.countP_congr fun x _ => by simp))
    · intro j hj
      simpa using (List.mem_filter.1 (List.mem_toFinset.1 hj)).2
  have zero : ∀ z : Key, keyNats z = List.replicate 32 0 ↔ z = 0 := fun z => by
    rw [show List.replicate 32 0 = keyNats 0 from by simp [keyNats]]
    exact ⟨keyNats_inj, congrArg _⟩
  refine spec_mono (named_spec st signed) fun r hr => ?_
  rw [hl] at hr
  rcases r with _ | z
  · rw [Option.map_none, if_neg fun c => ?_]
    have := List.find?_eq_none.1 hr.symm (keyNats y)
      (List.mem_map_of_mem (List.count_pos_iff.1 (by omega)))
    rw [cnt] at this
    exact this (decide_eq_true ⟨c.1, mt (zero y).1 c.2⟩)
  · have d := List.find?_some hr.symm
    have c : st.t.val ≤ ((signers.map vote).map keyNats).count (nats z.val) ∧ nats z.val ≠ List.replicate 32 0 :=
      of_decide_eq_true d
    rw [nats_key, cnt] at c
    have e := sole _ c.1
    rw [Option.map_some, e, if_pos (e ▸ ⟨c.1, mt (zero _).2 c.2⟩)]

theorem voter_meets [varve.Ext] : VoterMeets := by
  intro H K st me j hd c S ω s X hH hK h1 h2 h3 h4 h5 h6 h7
  refine spec_mono ((voting H K hH hK).1 me j hd c h1 h2) fun r ⟨hr, kept⟩ => ?_
  rw [if_pos ⟨h3, h4⟩] at hr
  obtain ⟨vt, rfl, e⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨rfl, e2, e3⟩ : vt.j = j ∧ key vt.secret.val = key me.own ∧ _ := by simpa only [Prod.mk.injEq] using e
  refine ⟨vt, rfl, rfl, e2.trans h5, fun hm => ?_, h7.symm.trans (kept vt rfl).1.symm, (kept vt rfl).1.symm, (kept vt rfl).2.symm⟩
  rcases ha : hd.missing.val.idxOf? vt.j with _ | a
  · exact absurd hm (List.idxOf?_eq_none_iff.1 ha)
  rw [ha] at e3
  refine ⟨by simpa using congrArg List.length e3, fun i hi => ?_⟩
  have := h6 a ha i hi
  rw [e3, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  unfold opened at this
  split at this <;> rename_i q <;> simp only [q]
  · exact this
  · rw [this]; rfl

theorem verdicts [varve_keys.Ext] : Verdicts := by
  intro L hL kem x k rho cand l b lb h1 h2 h3 h4 h5 h6 T s
  obtain ⟨v, hv, h3⟩ := h3
  refine spec_mono (key_opens L hL k cand x.2 (kem.Ex x.1) rho h1 h2
    (fun v' e => by obtain rfl := Option.some.inj (e.symm.trans hv); exact h3) h4) fun r ⟨hi, ho⟩ => ?_
  have canon : r.isSome → ∀ g : Fin 205, (fv cand.val[g.val]!).val = cand.val[g.val]!.val ∧
      cand.val[g.val]!.val ≤ if g = 204 then 624 else 3124 := fun hr g => by
    obtain ⟨-, c1, c2, -⟩ := hi.1 hr
    have le : cand.val[g.val]!.val ≤ if g = 204 then 624 else 3124 := by
      split
      · rename_i e; subst e; exact Nat.le_of_lt_succ c2
      · rename_i e; exact Nat.le_of_lt_succ (c1 g.val (by have := g.isLt; have : g.val ≠ 204 := fun q => e (Fin.ext q); omega))
    exact ⟨ZMod.val_natCast_of_lt (by split at le <;> omega), le⟩
  refine ⟨fun o hr => ?_, fun y hx hy => ⟨fun hc => hi.2 ?_, fun hr hu => ?_⟩⟩
  · have hs : r.isSome := by rw [hr]; rfl
    obtain ⟨ek, ed⟩ := ho o hr
    have ll : l.length ≤ 2 ^ 20 := by
      have := congrArg List.length h6
      simp only [nats, labelBytes, List.length_map, List.length_ofFn] at this
      have := lb.1.isLt
      show l.val.length ≤ _
      omega
    refine spec_mono ((unseals L hL).2 o l b ll) fun m hm => ?_
    rw [show (m.map fun y => bitsOf (key y)) = (m.map key).map bitsOf by rw [Option.map_map]; rfl, hm]
    split
    swap
    · rfl
    rename_i len
    have cn : nats cand.val = List.ofFn fun g : Fin 205 => (fv cand.val[g.val]!).val := by
      have cl : cand.val.length = 205 := (hi.1 hs).1
      refine List.ext_getElem (by rw [nats, List.length_map, List.length_ofFn, cl]) fun i a1 a2 => ?_
      have hi' : i < 205 := by rwa [List.length_ofFn] at a2
      rw [List.getElem_ofFn, (canon hs ⟨i, hi'⟩).1]
      simp only [nats, List.getElem_map]
      rw [getElem!_pos cand.val i (by omega)]
    have pk : _root_.Seed.Keys.pack s = fun g => fv cand.val[g.val]! :=
      _root_.Seed.Keys.pack_unpack fun g => by rw [(canon hs g).1]; exact (canon hs g).2
    have dk := h5 s (L.reject (keyRun k) k.view.val (pack12 (nats cand.val))) (sentOf b.val).1
    have cb : nats (b.val.take 1568) = capsuleBytes (sentOf b.val).1 := nats_capsule _ (by have : b.val.length = 1632 := len; omega)
    rw [show dkBytes L (nats k.ek.val) s _ = nats o.dk.val by rw [dkBytes, encoded]; exact ed.symm] at dk
    obtain ⟨κ, hκ, eκ⟩ := Option.map_eq_some_iff.1 dk
    rw [cb, hκ, ek, h6, Option.bind_some, verdict, pk]
    have z : T.2.2 (fun g => fv cand.val[g.val]!) = bitsOf (L.reject (keyRun k) k.view.val (pack12 (nats cand.val))) := by
      rw [cn]; rfl
    rw [z, ← eκ]
    refine Eq.trans ?_ ((unseals L hL).1 k lb κ _ _ (sentOf b.val).1).symm
    dsimp only
    split <;> rfl
  · have pl := fun g => _root_.Seed.Keys.pack_le (hy 0) g
    have cl : cand.val.length = 205 := by
      have := congrArg List.length hc
      rwa [nats, List.length_map, List.length_ofFn] at this
    have at_ : ∀ g : Fin 205, cand.val[g.val]!.val = (_root_.Seed.Keys.pack (y 0) g).val := fun g => by
      have := List.getElem_of_eq hc (i := g.val) (by rw [nats, List.length_map, cl]; exact g.isLt)
      simp only [nats, List.getElem_map, List.getElem_ofFn] at this
      rw [getElem!_pos cand.val g.val (by omega), this]
    have es : (fun g : Fin 205 => fv cand.val[g.val]!) = _root_.Seed.Keys.pack (y 0) := funext fun g => by
      rw [fv, at_ g, ZMod.natCast_zmod_val]
    refine ⟨cl, fun g hg => ?_, ?_, by rw [hv]; rfl, ?_⟩
    · rw [at_ ⟨g, by omega⟩]; exact Nat.lt_succ_of_le (pl _)
    · exact (at_ 204).trans_lt (_root_.Seed.Keys.pack_last (hy 0))
    · rw [es, _root_.Seed.Timelock.unpack_pack (hy 0), show x.2 = app (kem.Ex x.1) (y 0) + y 1 from congrArg (·.2) hx,
        add_sub_cancel_left]
      exact hy 1
  · have ag := (_root_.Seed.timelock_claim Label Capsule kem).2.1 T x.1 y (fun g => fv cand.val[g.val]!) lb (sentOf b.val)
      (fun g => by rw [(canon hr g).1]; exact (canon hr g).2) hy (by rw [← hx]; exact (hi.1 hr).2.2.2.2) hu
    rwa [← hx] at ag

end Refine.Seed.Proof
