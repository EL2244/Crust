import Faest.Proof.SufInv
import Faest.Proof.SufWalk
/-! What holds at the end of the SUF simulation. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem verify_split {P c : Cache C.P.M} (hP : ∀ e ∈ P, hasTag .H23 e.1 = true) {pk msg σ}
    (hv : evalIn (P ++ c) (C.verify pk msg σ) = some true) :
    C.grindOk σ.ch3 = true ∧ C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true ∧
    (evalIn c (C.verify pk msg σ) = some true ∨
      ∃ e ∈ P, evalIn c (C.z3Of pk msg σ) = some e.1.inp ∧ σ.ch3 = e.2.setWidth _) := by
  unfold verify at hv ⊢
  unfold z3Of
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at hv ⊢
  obtain ⟨mu, h1, iv, h2, hv⟩ := hv
  rw [evalIn_append_avoid hP (hash_no23 (by decide) _ _)] at h1 h2
  split at hv
  · simp at hv
  rename_i hg
  obtain ⟨uh, h3, hv⟩ := evalIn_bind_eq_some.1 hv
  rw [evalIn_append_avoid hP (uhash_no23 _)] at h3
  split at hv
  · simp at hv
  rename_i ho
  simp only [evalIn_bind_eq_some] at hv
  obtain ⟨rc, h4, ch1, h5, ch2, h6, ch3, h7, hv⟩ := hv
  rw [evalIn_append_avoid hP (reconstruct_no23 _ _ _ _ _ _ _)] at h4
  rw [evalIn_append_avoid hP (hash_no23 (by decide) _ _)] at h5 h6
  refine ⟨by simpa using hg, by simpa using ho, ?_⟩
  obtain ⟨a3, ha3, e3⟩ := evalIn_hash_eq_some.1 h7
  rw [List.lookup_append] at ha3
  cases hl : P.lookup _ with
  | none =>
    rw [hl, Option.none_or] at ha3
    refine .inl ⟨mu, h1, iv, h2, ?_⟩
    rw [ite_eq_right hg]
    refine evalIn_bind_eq_some.2 ⟨uh, h3, ?_⟩
    rw [ite_eq_right ho]
    simp only [evalIn_bind_eq_some]
    exact ⟨rc, h4, ch1, h5, ch2, h6, ch3, evalIn_hash_eq_some.2 ⟨a3, ha3, e3⟩, hv⟩
  | some b =>
    rw [hl, Option.some_or] at ha3
    obtain rfl := Option.some.inj ha3
    refine .inr ⟨_, mem_of_lookup hl, ⟨mu, h1, iv, h2, uh, h3, rc, h4, ch1, h5, ch2, h6, rfl⟩, ?_⟩
    simp only [evalIn_pure, Option.some.injEq, beq_iff_eq] at hv
    rw [← hv, e3]

theorem not_grindOk_allOnes (hP : ParamsOK C.P) : C.grindOk (BitVec.allOnes _) = false := by
  cases h : C.grindOk (BitVec.allOnes _) with
  | false => rfl
  | true =>
    have := (grindOk_iff hP _).1 h C.P.nD (Nat.le_refl _)
    simp [Params.nD_lt hP] at this

/-- If some issued signature yields a second preimage, `sprAdv` wins. -/
theorem sprOut_wins {pk sl calls c} {r : C.SufOut} (h : SufInv pk sl r.2.1 calls c)
    (hiv : evalIn c (C.hash .H4 (C.zH4 r.1.2.1.ivpre r.2.2.1) 128) = some r.2.2.2.1)
    {x σ'} (hx : x ∈ r.2.1.recs) (hσ : x.sig = some σ') (hmu : x.mu = r.2.2.1)
    (he : { σ' with nodes := r.1.2.1.nodes } = r.1.2.1)
    (hw : ∃ t ∈ C.tweaked, C.secondPreimage r.2.2.2.1 (r.1.2.1.ch3.setWidth _)
      (C.openedKeys r.2.2.2.1 (r.1.2.1.ch3.setWidth _) σ'.nodes.toList) t
      ((C.openedKeys r.2.2.2.1 (r.1.2.1.ch3.setWidth _) r.1.2.1.nodes.toList).getD t.1 0) = true) :
    C.SprWin calls c (C.sprOut r) := by
  obtain ⟨⟨msg, σ, ok⟩, st, mu, iv, lv⟩ := r
  dsimp only at *
  unfold sprOut
  dsimp only
  cases hf : List.findSome? _ st.recs with
  | none =>
    have := List.findSome?_eq_none_iff.1 hf x hx
    rw [hσ, Option.bind_some, ite_eq_left ⟨hmu, he⟩, Option.map_eq_none_iff, List.find?_eq_none,
      openedKeys_take] at this
    obtain ⟨t, ht, hw⟩ := hw
    exact absurd hw (this t ht)
  | some o =>
    obtain ⟨y, hy, ho⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨σ2, hs2, ho⟩ := Option.bind_eq_some_iff.1 ho
    split at ho
    · rename_i hc
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 ho
      have e1 : σ2.ch3 = σ.ch3 := by rw [← hc.2]
      have e2 : σ2.ivpre = σ.ivpre := by rw [← hc.2]
      have := (h.recs y hy σ2 hs2).2
      rw [e1, e2, hc.1] at this
      have hw := List.find?_some hn
      exact ⟨iv, hiv, this, List.mem_of_find?_eq_some hn, hw⟩
    · cases ho

theorem suf_cases (hP : ParamsOK C.P) {pk sl calls c} {r : C.SufOut} (h : SufInv pk sl r.2.1 calls c)
    (hr : evalIn c (C.reopen pk r.1.1 r.1.2.1) = some r.2.2)
    (hnew : C.grindOk r.1.2.1.ch3 = true → (r.1.1, some r.1.2.1) ∉ sl)
    (hv : evalIn (r.2.1.prog ++ c) (C.verify pk r.1.1 r.1.2.1) = some true) (hc : ¬ C.ColS c) :
    evalIn c (C.verify pk r.1.1 r.1.2.1) = some true ∨ (C.P.em = false ∧ C.AmbH0 c) ∨
      C.SprWin calls c (C.sprOut r) := by
  obtain ⟨hg, ho, hv | ⟨e, he, hz, h3⟩⟩ := verify_split h.tag hv
  · exact .inl hv
  right
  have hadm : C.admissible (e.2.setWidth _) = true := by
    rw [← h3, admissible_iff hP]
    refine ⟨hg, ?_⟩
    simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq, Vector.length_toList] at ho
    exact ho.1
  obtain ⟨x, hx, σ', msg', hσ, h3', hsl, hz', hmu⟩ := h.prog e he hadm
  obtain ⟨rfl, hs, hleaf⟩ := z3Of_inj hP hc hz hz' (h3'.trans h3.symm)
  obtain ⟨uh, e1, e2, e3, -⟩ := evalIn_reopen hr
  have hne : r.1.2.1.nodes.toList ≠ σ'.nodes.toList := fun e => by
    rw [Vector.toList_inj.1 e] at hs
    exact hnew hg (hs ▸ hsl)
  have ho' := (h.recs x hx σ' hσ).1
  rw [h3'.trans h3.symm] at ho'
  rcases walk hP ho ho' (by simp) hne (hleaf _ _ _ e1 e2 e3) with hw | ⟨hem, i, hi, hw⟩
  · rw [e1] at hmu
    exact .inr (sprOut_wins h e2 hx hσ (Option.some.inj hmu).symm hs hw)
  · simp only [uhash, hem, Bool.false_eq_true, ite_false] at e3
    obtain ⟨a, ha, rfl⟩ := evalIn_hash_eq_some.1 e3
    exact .inl ⟨hem, _, a, mem_of_lookup ha, i, hi, hw⟩

theorem sufRun_spr (A : C.Forger) (pk : PK C.P) :
    (C.sufRun A pk).simulate C.sprOracles [] =
      ((((A pk).simulate C.recordSigs []).simulate (C.sufOracles pk) {}).simulate C.sprOracles []).bind
        fun r =>
          let σ := if r.1.1.2.contains (r.1.1.1.1, some r.1.1.1.2) then
            { r.1.1.1.2 with ch3 := BitVec.allOnes _ } else r.1.1.1.2
          (C.run (ask (S := C.O)) (C.verify pk r.1.1.1.1 σ) r.1.2).bind fun v =>
            (C.reopen pk r.1.1.1.1 σ).bind fun o => .pure (((r.1.1.1.1, σ, v.1), v.2, o), r.2) := by
  unfold sufRun guard
  simp only [bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind', run_spr, lift_spr]

theorem suf_final (hP : ParamsOK C.P) (A : C.Forger) (pk : PK C.P) :
    All (fun r : (C.SufOut × List (SprCall C)) × Cache C.P.M =>
        evalIn r.2 (C.reopen pk r.1.1.1.1 r.1.1.1.2.1) = some r.1.1.2.2 ∧
        (∀ e ∈ r.2, e.1.tag = .H5 → e.1 ∈ r.1.1.2.1.log) ∧
        (r.1.1.1.2.2 = true → ¬ C.ColS r.2 →
          evalIn r.2 (C.verify pk r.1.1.1.1 r.1.1.1.2.1) = some true ∨
          (C.P.em = false ∧ C.AmbH0 r.2) ∨ C.SprWin r.1.2 r.2 (C.sprOut r.1.1)))
      (Faest.run ((C.sufRun A pk).simulate C.sprOracles []) []) := by
  rw [sufRun_spr, all_run_bind]
  refine (SufInv.simulate hP (A pk) (sl := []) (st := {}) (calls := []) (c := [])
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp⟩).mono
    fun ⟨⟨⟨⟨⟨msg, σ0⟩, sl⟩, st⟩, calls⟩, c⟩ h => ?_
  dsimp only at h ⊢
  generalize hσ : (if sl.contains (msg, some σ0) then { σ0 with ch3 := BitVec.allOnes _ } else σ0) = σ
  have hnew : C.grindOk σ.ch3 = true → (msg, some σ) ∉ sl := by
    intro hg
    split at hσ
    · subst hσ; rw [not_grindOk_allOnes hP] at hg; cases hg
    · rename_i hn; subst hσ; simpa using hn
  rw [all_run_bind]
  refine (h.run _).mono fun ⟨⟨ok, st2⟩, c2⟩ ⟨h2, hp, _, _, he⟩ => ?_
  have he := he (noCoin_verify' _ _ _)
  dsimp only at h2 hp he ⊢
  rw [all_run_bind]
  refine ((((run_evalIn (noCoin_reopen pk msg σ) c2).and (run_suffix _ c2)).and
    (run_keysNodup _ h2.nodup)).and (run_lookup_of_atMost_zero (reopen_no_h5 pk msg σ) c2)).mono
    fun ⟨o, c3⟩ ⟨⟨⟨e1, _, hx⟩, hn⟩, h5⟩ => ?_
  dsimp only at e1 hx hn h5
  refine ⟨e1, fun e he ht => ?_, fun hok hc => ?_⟩
  · have := h5 e.1 (by simpa using ht)
    rw [hn.lookup_of_mem he] at this
    exact h2.log _ (mem_of_lookup this.symm)
  · dsimp only at hok
    subst hok
    have h3 : SufInv pk sl { st2 with log := c3.map (·.1) } calls c3 :=
      h2.ext rfl rfl hx hn fun e he => List.mem_map_of_mem he
    exact suf_cases hP (r := ((msg, σ, true), { st2 with log := c3.map (·.1) }, o)) h3 e1 hnew
      (by rw [← hp] at he; exact (evalIn_ext (ext_append_left _ hx) he).1) hc

end Ctx
end Faest
