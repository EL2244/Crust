import Sylvanite.Proof.Impl.ProtoBlind
import Sylvanite.Proof.Impl.ProtoGames
import Sylvanite.Proof.Impl.ProtoErr
/-! An error of Blind is InvalidInput exactly when it made no attempt. -/
open Aeneas Aeneas.Std sylvanite_core Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Blind
open Params Hash

theorem firstSomeN_pos {Q T α : Type} {R : Q → Type} {H : ∀ q : Q, R q}
    {c : T → Comp Q R (Option α)} {ts n} (hts : ts ≠ [])
    (h : (Seeding.firstSomeN c ts).val H = some n) : n.1 ≠ 0 := by
  cases ts with
  | nil => exact (hts rfl).elim
  | cons t ts =>
    rw [Seeding.firstSomeN, Comp.val_bind] at h
    obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases o with
    | some a => cases h; simp
    | none =>
      dsimp only at h
      rw [Comp.val_map] at h
      obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simp

open Classical in
theorem attempts_zero {S : Suite} {Z : Seeding S} {H : ∀ q, Z.R q} {ck : S.ClientKey} {tag xs rnd n}
    (ht : S.P.blindTries ≠ 0) (e : (Z.blindN ck tag xs rnd).val H = some n) :
    n.1 = 0 ↔ S.H.toH (H (.inl (.inl (.ht ck.kid tag)))) = none ∨
      ∃ i, S.H.toX (H (.inl (.inl (.h1 ck.kid tag (xs i))))) = 0 := by
  rw [Seeding.val_blindN, Seeding.blindOn, Comp.val_bind, Suite.val_hash, Option.bind_some] at e
  have hh : Seeding.induced H (.inl (.ht ck.kid tag)) = H (.inl (.inl (.ht ck.kid tag))) := rfl
  rw [hh] at e
  cases c : S.H.toH (H (.inl (.inl (.ht ck.kid tag)))) with
  | none => rw [c] at e; cases e; simp
  | some h =>
    rw [c] at e
    dsimp only at e
    rw [Comp.val_bind, Suite.val_forFin (v := fun i => S.H.toX (H (.inl (.inl (.h1 ck.kid tag (xs i))))))
      fun i => by rw [Comp.val_map, Suite.val_hash]; rfl, Option.bind_some] at e
    split_ifs at e with z
    · cases e; simpa using z
    · rw [Suite.val_liftCl] at e
      have := firstSomeN_pos (by simpa using ht) e
      simpa [this] using z

theorem blind_kind (E : Env) {key ck info inputs rnd n} (hk : E.KeyRep key ck)
    (hn : (E.Z.wBlind E.codec ck (bytesV info.val) (inputs.val.map fun v => bytesV v.val)
      (digestV rnd)).val E.H = some n) {e}
    (he : client.blind E.cx key info inputs rnd = .ok (.Err e)) : n.1 = 0 ↔ e = .InvalidInput := by
  obtain ⟨kid, K⟩ := ck
  have W := E.wf
  have A := W.num
  have hkid : digestV key.kid = kid := hk.kid
  have tries : E.S.P.blindTries ≠ 0 := by
    have : E.P.blindTries = 32 := A.tries.1
    show E.P.blindTries ≠ 0; omega
  -- The count is zero iff a string does not parse, the tag has no value, or some point is zero.
  have key0 : n.1 = 0 ↔ ∀ (tag : E.S.H.Tag) xs, bytesV info.val = tag.1.1 →
      E.InputsRep inputs.val xs → E.S.H.toH (E.H (.inl (.inl (.ht kid tag)))) = none ∨
        ∃ i, pointOf E.C kid tag.1.1 (xs i).1 = 0 := by
    unfold Seeding.wBlind at hn
    have ok : Injective E.codec.tag ∧ Injective E.codec.inputs :=
      ⟨fun _ _ h => Subtype.ext (Subtype.ext h), fun a b e => funext fun i =>
        Subtype.ext (congrFun (List.ofFn_injective e) i)⟩
    split at hn
    · rename_i t xs e1 e2
      rw [Comp.val_map] at hn
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hn
      rw [attempts_zero tries hm]
      simp only [toX_eq E kid]
      refine ⟨fun h t' xs' a b => ?_, fun h => h t xs (partialInv_some e1).symm (partialInv_some e2).symm⟩
      obtain rfl : t' = t := ok.1 (a.symm.trans (partialInv_some e1).symm)
      obtain rfl : xs' = xs := ok.2 (Eq.trans (Eq.symm b) (partialInv_some e2).symm)
      exact h
    · rename_i no
      cases hn
      refine iff_of_true rfl fun t xs a b => (no t xs ?_ ?_).elim
      · rw [a]; exact partialInv_left ok.1 t
      · rw [show inputs.val.map _ = E.codec.inputs xs from b]; exact partialInv_left ok.2 xs
  rw [key0]
  have inLen : ∀ {xs}, E.InputsRep inputs.val xs → inputs.val.length = E.P.nMain := fun h => by
    have := congrArg List.length h
    rwa [List.length_map, List.length_ofFn] at this
  have inGet : ∀ {xs}, E.InputsRep inputs.val xs → ∀ (i : Fin E.P.nMain) (hi : i.val < inputs.val.length),
      bytesV inputs.val[i.val].val = (xs i).1 := fun {xs} h i hi => by
    have := congrArg (·[i.val]?) h
    simp [hi, List.getElem?_ofFn] at this
    exact this.2
  unfold client.blind at he
  simp only [refuse_eq] at he
  split at he
  · rename_i c
    obtain rfl : e = .InvalidInput := by simpa using he.symm
    refine iff_of_true (fun tag xs _ hx => ?_) rfl
    have := inLen hx; have := A.nMain
    exfalso; scalar_tac
  rename_i c
  have hl : inputs.val.length = E.P.nMain := by have := A.nMain; scalar_tac
  have lt : ∀ i : Fin E.P.nMain, i.val < inputs.val.length := fun i => i.2.trans_eq hl.symm
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (all_short_spec inputs.deref)
  rw [eb, bind_tc_ok] at he
  split at he
  swap
  · rename_i long
    obtain rfl : e = .InvalidInput := by simpa using he.symm
    refine iff_of_true (fun tag xs _ hx => (long (hb.2 fun v hv => ?_)).elim) rfl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (deref_val inputs ▸ hv)
    have := (xs ⟨j, hj.trans_eq hl⟩).2
    erw [← inGet hx ⟨j, hj.trans_eq hl⟩ hj] at this; simpa [bytesV] using this
  obtain ⟨r, er, r1, r2⟩ := WP.spec_imp_exists (tweak_spec E key.kid info)
  rw [er] at he
  rw [hkid] at r2
  cases r with
  | Err e' =>
    obtain rfl : e = .InvalidInput := by simpa using he.symm
    refine iff_of_true (fun tag xs ht _ => .inl ?_) rfl
    have := r2 tag ht
    split at this
    · obtain ⟨_, h, _⟩ := this; cases h
    · assumption
  | Ok tw =>
    obtain ⟨tag, ht⟩ := r1 tw rfl
    have hh : E.S.H.toH (E.H (.inl (.inl (.ht kid tag)))) ≠ none := by
      have := r2 tag ht
      split at this
      · simp [*]
      · obtain ⟨_, e⟩ := this; cases e
    obtain ⟨o, eo, ho⟩ := WP.spec_imp_exists (inverse_points_spec W key.kid info inputs.deref)
    simp only [bind_tc_ok, eo] at he
    simp only [deref_val, hkid, ht] at ho
    split_ifs at ho with good
    swap
    · subst ho
      obtain rfl : e = .InvalidInput := by simpa using he.symm
      refine iff_of_true (fun tag' xs ht' hx => .inr ?_) rfl
      obtain rfl : tag' = tag := Subtype.ext (Subtype.ext (ht'.symm.trans ht))
      by_contra nz
      refine good fun v hv => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have e := inGet hx ⟨j, hj.trans_eq hl⟩ hj
      refine ⟨?_, fun z => nz ⟨⟨j, hj.trans_eq hl⟩, e ▸ z⟩⟩
      have := (xs ⟨j, hj.trans_eq hl⟩).2
      erw [← e] at this; simpa [bytesV] using this
    obtain ⟨xinv, rfl, -⟩ := ho
    let xs : E.S.Inputs := fun i => ⟨bytesV (inputs.val[i.val]'(lt i)).val, by
      simpa [bytesV] using (good _ (List.getElem_mem _)).1⟩
    have hxs : E.InputsRep inputs.val xs := by
      apply List.ext_getElem (by rw [List.length_map, List.length_ofFn]; exact hl)
      intro i h1 h2; simp [xs]
    refine iff_of_false (fun h => ?_) ?_
    · rcases h tag xs ht hxs with h | ⟨i, hi⟩
      · exact hh h
      · exact (good _ (List.getElem_mem _)).2 hi
    · rintro rfl
      dsimp only at he
      repeat' first
        | (replace he := of_bind_ok he; obtain ⟨_, he⟩ := he)
        | (dsimp only at he)
        | (split at he)
      all_goals cases Result.ok_injective he

end Sylvanite.Impl.Blind
