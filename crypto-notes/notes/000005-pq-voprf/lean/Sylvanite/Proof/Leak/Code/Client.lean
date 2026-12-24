import Sylvanite.Proof.Leak.Code.Attempt
/-! client.rs: what Blind shows. -/
open Aeneas Aeneas.Std sylvanite_core Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Impl.Blind Params Hash Words Classical _root_.Sylvanite.Comp
open Leak (firstL tagShown points)

theorem val_tapes {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q) (rnd kid t xs) :
    (Z.blindTapes rnd kid t xs).val H = some (Seeding.blindTapeOf H rnd kid t xs) := by
  rw [Seeding.blindTapes, val_bind, Seeding.val_extra, Option.bind_some, val_bind,
    Suite.val_forFin fun a => Seeding.val_extra H (.bseed a _), Option.bind_some]
  exact Suite.val_forFin fun _ => rfl

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (W : (C.suite N).Codec)
  (H : ∀ q, (C.seeding N).R q) {ck info inputs rnd}

theorem val_blind_bad (h : partialInv W.tag info = none ∨ partialInv W.inputs inputs = none) :
    (Leak.blind L W ck info inputs rnd).val H = some ((0, []), none) := by
  unfold Leak.blind
  rcases h with h | h <;> rw [h]
  · rfl
  · cases partialInv W.tag info <;> rfl

theorem val_blind {t xs} (ht : partialInv W.tag info = some t) (hx : partialInv W.inputs inputs = some xs) :
    (Leak.blind L W ck info inputs rnd).val H = ((Leak.blindOn L ck t xs
      (List.ofFn (Seeding.blindTapeOf H rnd ck.kid t xs))).val (Seeding.induced H)).map
        (Prod.map id (Option.map (Prod.map W.req id))) := by
  have := val_tapes H rnd ck.kid t xs
  unfold Leak.blind
  rw [ht, hx]
  dsimp only
  erw [val_bind, this, Option.bind_some, val_map, Seeding.val_lift]

variable (G : ∀ q, (C.suite N).R q) {tag xs ts}

theorem val_blindOn_none (hh : C.hashes.toH (G (.inl (.ht ck.kid tag))) = none) :
    (Leak.blindOn L ck tag xs ts).val G = some ((0, tagShown (C := C) (G (.inl (.ht ck.kid tag)))), none) := by
  unfold Leak.blindOn
  erw [val_bind, Suite.val_hash, Option.bind_some, hh]; rfl

theorem val_blindOn_some {h x} (hh : C.hashes.toH (G (.inl (.ht ck.kid tag))) = some h)
    (hx : ∀ i, C.hashes.toX (G (.inl (.h1 ck.kid tag (xs i)))) = x i) :
    (Leak.blindOn L ck tag xs ts).val G =
      if ∃ i, x i = 0 then some ((0, tagShown (C := C) (G (.inl (.ht ck.kid tag))) ++ points x), none) else
      ((firstL (fun t => Prod.map id (Option.map fun o => (o.1, (⟨ck.kid, tag, xs, o.1.ct, C.sel (t (.inl ())),
        (C.suite N).blindOf ((C.suite N).slotX x (C.sel (t (.inl ())))) (P.slots o.2.w)⟩ :
          (C.suite N).ClientState))) <$>
        Leak.attempt L ck tag h ((C.suite N).slotX x (C.sel (t (.inl ())))) t) ts).val
          fun q => G (.inr (.inl q))).map fun r =>
        ((r.1.1, tagShown (C := C) (G (.inl (.ht ck.kid tag))) ++ points x ++ r.1.2), r.2) := by
  unfold Leak.blindOn
  erw [val_bind, Suite.val_hash, Option.bind_some, hh]
  dsimp only
  erw [val_bind, Suite.val_forFin (v := x), Option.bind_some]
  · by_cases c : ∃ i, x i = 0
    · erw [if_pos c, if_pos c]; rfl
    · erw [if_neg c, if_neg c, val_bind, Suite.val_liftCl]
      exact Option.map_eq_bind.symm
  · intro i
    erw [val_map, Suite.val_hash, Option.map_some]
    exact congrArg some (hx i)
end

theorem blindShows (E : Env) {L : E.N.Shows} (hL : L.Ok) (hN : NizkShows E.nz L) : BlindShows E L := by
  rintro key ⟨kid, K⟩ info inputs rnd hk
  have W := E.wf
  have A := W.num
  have hkid : digestV key.kid = kid := hk.kid
  have bad : ∀ {d : Leak.Pubs}, d = [] → partialInv E.codec.tag (bytesV info.val) = none ∨
      partialInv E.codec.inputs (inputs.val.map (bytesV ·.val)) = none → ∃ o, (Leak.blind L E.codec ⟨kid, K⟩
        (bytesV info.val) (inputs.val.map (bytesV ·.val)) (digestV rnd)).val E.H = some o ∧ d = o.1.2 :=
    fun e h => ⟨_, val_blind_bad L _ _ h, e⟩
  have rep : ∀ {xs}, E.codec.inputs xs = inputs.val.map (bytesV ·.val) → E.InputsRep inputs.val xs := Eq.symm
  unfold ShowsAs Leak.Of.sylvanite_core.client.blind.dec
  dsimp only
  split
  · refine (WP.spec_ok _).2 (bad rfl (.inr (partialInv_none.2 fun ⟨xs, e⟩ => ?_)))
    have := congrArg List.length (rep e)
    replace : inputs.val.length = E.P.nMain := by rwa [List.length_map, List.length_ofFn] at this
    have := A.nMain
    scalar_tac
  have hn : inputs.val.length = E.P.nMain := by have := A.nMain; scalar_tac
  have lt : ∀ i : Fin E.P.nMain, i.val < inputs.val.length := fun i => i.2.trans_eq hn.symm
  step with all_short_spec as ⟨b, hb⟩
  split
  swap
  · rename_i long
    refine (WP.spec_ok _).2 (bad rfl (.inr (partialInv_none.2 fun ⟨xs, e⟩ => long (hb.2 fun v hv => ?_))))
    have m := List.mem_map_of_mem (f := fun v : alloc.vec.Vec U8 => bytesV v.val) (deref_val inputs ▸ hv)
    rw [rep e, List.mem_ofFn] at m
    obtain ⟨j, hj⟩ := m
    have := (xs j).2
    erw [hj] at this; simpa [bytesV] using this
  have hs : ∀ v ∈ inputs.val, v.val.length < 65535 := deref_val inputs ▸ hb.1 ‹_›
  let xs : E.S.Inputs := fun i => ⟨bytesV (inputs.val[i.val]'(lt i)).val, by
    simpa [bytesV] using hs _ (List.getElem_mem _)⟩
  have hxs : E.InputsRep inputs.val xs := by
    apply List.ext_getElem (by rw [List.length_map, List.length_ofFn]; exact hn)
    intro i h1 h2; simp [xs]
  have ix : partialInv E.codec.inputs (inputs.val.map (bytesV ·.val)) = some xs :=
    (show inputs.val.map (bytesV ·.val) = E.codec.inputs xs from hxs) ▸ partialInv_left (f := E.codec.inputs)
      (fun _ _ e => funext fun i => Subtype.ext (congrFun (List.ofFn_injective e) i)) xs
  step with tweak_dec E as ⟨d, d1, d2⟩
  step with tweak_spec E as ⟨r, r1, r2⟩
  rw [hkid] at r2 d2
  by_cases tg : ∃ tag : E.S.H.Tag, bytesV info.val = tag.1.1
  swap
  · cases r with
    | Ok tw => exact (tg (r1 tw rfl)).elim
    | Err e => exact (WP.spec_ok _).2 (bad (d1 tg) (.inl (partialInv_none.2 fun ⟨t, e⟩ => tg ⟨t, e.symm⟩)))
  obtain ⟨tag, ht⟩ := tg
  have it : partialInv E.codec.tag (bytesV info.val) = some tag :=
    ht ▸ partialInv_left (f := E.codec.tag) (fun _ _ h => Subtype.ext (Subtype.ext h)) tag
  obtain rfl := d2 tag ht
  have v0 := val_blind L E.codec E.H (ck := ⟨kid, K⟩) (rnd := digestV rnd) it ix
  have := r2 tag ht
  split at this
  swap
  · obtain ⟨e, rfl⟩ := this
    exact (WP.spec_ok _).2 ⟨_, v0.trans (congrArg _ (val_blindOn_none L _ (ck := ⟨kid, K⟩) ‹_›)), rfl⟩
  rename_i h hh
  obtain ⟨tw, rfl, htw⟩ := this
  dsimp only
  replace v0 := v0.trans (congrArg _ (val_blindOn_some L _ (ck := ⟨kid, K⟩) hh (toX_eq E kid tag xs)))
  step with inverse_points_dec W key.kid info _ (deref_val inputs ▸ hs) (x := fun i => pointOf E.C kid tag.1.1 (xs i).1)
    (deref_val inputs ▸ hn) (fun i hi => by simp only [deref_val, hkid, ht, xs]) as ⟨d, hd⟩
  subst hd
  step with inverse_points_spec W as ⟨o, ho⟩
  simp only [deref_val, hkid, ht] at ho
  split_ifs at ho with good
  swap
  · subst ho
    have z : ∃ i, pointOf E.C kid tag.1.1 (xs i).1 = 0 := by
      by_contra nz
      refine good fun v hv => ⟨hs v hv, fun z => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact nz ⟨⟨j, hj.trans_eq hn⟩, z⟩
    exact (WP.spec_ok _).2 ⟨_, v0.trans (congrArg _ (if_pos z)), rfl⟩
  obtain ⟨xinv, rfl, hxinv⟩ := ho
  have hx : Fps E.P.p xinv.deref.val fun i => (pointOf E.C kid tag.1.1 (xs i).1)⁻¹ := by
    rw [deref_val]
    refine ⟨hxinv.len.trans (deref_val inputs ▸ hn), fun i hi => ?_⟩
    have := hxinv.rep ⟨i.val, deref_val inputs ▸ lt i⟩ hi
    simpa only [deref_val, Fin.getElem_fin] using this
  replace v0 := v0.trans (congrArg _ (if_neg fun ⟨i, hi⟩ => (good _ (List.getElem_mem _)).2 hi))
  dsimp only
  step with hedge_spec W as ⟨seed, hseed⟩
  rw [deref_val, hkid, ht, hxs] at hseed
  have tries : E.P.blindTries = 32 := A.tries.1
  have := attempts_dec E hL hN hk info ht xs htw _ hx seed
    (List.ofFn (Seeding.blindTapeOf E.H (digestV rnd) kid tag xs)) (List.length_ofFn.trans tries)
    (fun a ha => by
      rw [List.getElem_ofFn, hseed]
      unfold Seeding.blindTapeOf
      erw [E.eqs.btape, E.eqs.bseed]
      exact congrArg (fun d : Digest => E.C.blindTape hashFn
        (hash hashFn (tg E.C.id 8 a) (List.ofFn d))) (E.eqs.hedge _ _ _ _))
    fun t o => (o.1, (⟨kid, tag, xs, o.1.ct, E.C.sel (t (.inl ())), E.S.blindOf (E.S.slotX
      (fun i => pointOf E.C kid tag.1.1 (xs i).1) (E.C.sel (t (.inl ())))) (E.P.slots o.2.w)⟩ : E.S.ClientState))
  step with this as ⟨d, o, ho, hd⟩
  subst hd
  exact ⟨_, v0.trans (congrArg _ (congrArg _ ho)), rfl⟩

end Sylvanite.LeakCode
