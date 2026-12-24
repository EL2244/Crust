import Potluck.Single.ForgeInv
/-! A forgery in the simulated game gives a key, breaks a binding assumption, or is a rare event. -/
namespace Faest.Single.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

abbrev RunOut (C : Ctx) := (Outcome C × SimSt C) × C.Mu × BitVec 128 × List (List (C.Key × C.Com))

/-! ## The outputs of the reductions -/

def ownMasks (r : RunOut C) : C.Masks :=
  ⟨r.2.2.1, (C.labels (C.verifierCols (r.1.1.σ.ch3.setWidth _) r.1.1.σ.c (C.streams r.2.2.1 r.2.2.2))).map
    (· ^^^ r.1.1.σ.d.setWidth _)⟩

def keyOf (pk : PK C.P) (r : RunOut C) : C.Key :=
  ((r.1.1.σ.d.setWidth _ :: r.1.1.guesses ++ C.candidatesCapped (gateQueries C r.1.2) (ownMasks r :: r.1.2.2)).find?
    (C.validKey pk)).getD (.allOnes _)

def preimageOf (signed : List (Bits × Option (Signature C.P))) (σ : Signature C.P) (lbl : C.Mu) (iv : BitVec 128) :
    C.SprCall × (Nat × Nat) × C.Key :=
  let δ : C.Chal := σ.ch3.setWidth _
  let forged := C.openedKeys iv δ σ.nodes.toList
  let hits := signed.findSome? fun e => e.2.bind fun σ' =>
    if { σ' with nodes := σ.nodes } = σ then
      let nodes := σ'.nodes.toList.take (C.revealed δ).length
      let keys := C.openedKeys iv δ nodes
      (C.tweaked.find? fun n => C.secondPreimage iv δ keys n (forged.getD n.1 0)).map fun n =>
        ((⟨lbl, δ, σ.ivpre, nodes⟩ : C.SprCall), n, forged.getD n.1 0)
    else none
  hits.getD (⟨lbl, δ, 0, []⟩, (0, 0), 0)

def BreaksInj (r : RunOut C) (c : Cache C.P.M) : Prop :=
  evalIn c (C.hash .H4 (C.zH4 r.1.1.σ.ivpre r.2.1) 128) = some r.2.2.1 ∧ r.1.1.won = true ∧
    C.InjWin r.2.2.1 (C.injList r.1.1.σ r.2.2.2)

def Collides (C : Ctx) (strong : Bool) (c : Cache C.P.M) : Prop :=
  if strong then C.ColS c else C.CollT .H20 (2 * C.P.lam) c

/-! ## The inverter -/

theorem capped_eq {s : SimSt C} (h : ¬ Crowded C s) (m : C.Masks) (log : List Query) :
    C.candidatesCapped log (m :: s.2) = C.candidates log (m :: s.2) := by
  have h7 (v) : ((m :: s.2).filter (·.iv == v)).length ≤ 7 := by
    have h1 : (s.2.map (·.iv)).count v < 7 := Nat.lt_of_not_le fun h' => h ⟨v, h'⟩
    have h2 : s.2.countP (·.iv == v) = (s.2.map (·.iv)).count v := by
      simp [List.count, List.countP_map, Function.comp_def]
    rw [← List.countP_eq_length_filter, List.countP_cons, h2]; split <;> omega
  generalize m :: s.2 = ms at h7
  simp only [candidatesCapped, List.take_of_length_le (h7 _)]
  simp [candidates, List.filter_filter]

theorem keyOf_of_mem {pk k} {r : RunOut C} (hc : ¬ Crowded C r.1.2) (hv : C.validKey pk k = true)
    (hk : k ∈ r.1.1.guesses ++ C.candidates (gateQueries C r.1.2) r.1.2.2) : C.validKey pk (keyOf pk r) = true := by
  refine find_valid ?_ hv
  rw [capped_eq hc]
  exact List.mem_append.2 ((List.mem_append.1 hk).imp (List.mem_cons_of_mem _)
    fun h => candidates_mono (List.Subset.refl _) (List.subset_cons_self _ _) h)

theorem keyOf_of_extractable (hP : ParamsOK C.P) {pk} {o : Outcome C} {s : SimSt C} {v : View C} {c : Cache C.P.M}
    (hc : ¬ Crowded C s) (hlog : ∀ e ∈ c, e.1 ∈ s.1.log) (h : Extractable c pk o.σ v) :
    C.validKey pk (keyOf pk ((o, s), v.lbl, v.iv, leavesOf o.σ v)) = true := by
  rcases h with h | ⟨e, X, a, he, hm, hv⟩
  · exact find_valid (List.mem_append_left _ List.mem_cons_self) h
  · refine find_valid (List.mem_append_right _ ?_) hv
    dsimp only [ownMasks]
    rw [capped_eq hc]
    generalize C.verifierCols _ _ _ = Y
    have := mem_candidates_H5 (C := C) (log := gateQueries C s) (lab := X) (e := e)
      (m := ⟨v.iv, (C.labels Y).map (· ^^^ o.σ.d.setWidth _)⟩) (ms := _ :: s.2) (Nat.lt_trans he hP.nmult_lt)
      List.mem_cons_self (List.mem_filter.2 ⟨hlog _ hm, by simp⟩)
    have hlen : e < (C.labels Y).length := by simpa [labels] using he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      Option.map_some, Option.getD_some] at this ⊢
    exact this

/-! ## Ambiguous leaves -/

theorem ambH0_of_leaf (hem : C.P.em = false) {c : Cache C.P.M} {iv uh i} (h3 : evalIn c (C.uhash iv) = some uh)
    (hi : i < C.P.tau) (h : ∃ r r' : C.Key, (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 ∧
      (C.leafCommit uh iv i r').1 ≠ (C.leafCommit uh iv i r).1) : C.AmbH0 c := by
  simp only [uhash, hem, Bool.false_eq_true, ite_false] at h3
  obtain ⟨a, ha, rfl⟩ := evalIn_hash.1 h3
  exact ⟨iv, a, mem_of_lookup ha, i, hi, h⟩

theorem injWin_of_ambiguous (hP : ParamsOK C.P) (hem : C.P.em = true) {σ} {v : View C} (h : Ambiguous σ v) :
    C.InjWin v.iv (C.injList σ (leavesOf σ v)) := by
  obtain ⟨i, j, hi, hj, hne, r', hc, hs⟩ := h
  unfold leavesOf
  generalize C.openedKeys v.iv (σ.ch3.setWidth _) σ.nodes.toList = keys at *
  refine ⟨injList_length hP _ _ _ _, (i, (C.leafCommit v.uh v.iv i (keys.getD (C.P.pos i j) 0)).2), ?_, hi, r',
    keys.getD (C.P.pos i j) 0, ?_, ?_, ?_⟩
  · refine List.mem_flatMap.2 ⟨((List.range (C.P.N i)).map fun j =>
      C.leafCommit v.uh v.iv i (keys.getD (C.P.pos i j) 0), i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [leaves, hi]
    · refine List.mem_map.2 ⟨_, List.mem_eraseIdx_iff_getElem.2 ⟨j, by simpa using hj, hne, rfl⟩, ?_⟩
      simp
  · simpa [leafCommit, hem] using hs
  · simpa [leafCommit, hem] using hc
  · simp [leafCommit, hem]

/-! ## A forgery at a programmed point -/

variable {pk : PK C.P} {calls : List C.SprCall} {c : Cache C.P.M} {b : Book C (Token C)} {st : C.St}

theorem preimageOf_wins (h : Holds pk b st calls c) {σ σ' msg} {v : View C} (hr : Reads c pk σ v)
    (hx : (msg, some σ') ∈ b.signed) (he : { σ' with nodes := σ.nodes } = σ)
    (hw : ∃ t ∈ C.tweaked, C.secondPreimage v.iv (σ.ch3.setWidth _)
      (C.openedKeys v.iv (σ.ch3.setWidth _) σ'.nodes.toList) t
      ((C.openedKeys v.iv (σ.ch3.setWidth _) σ.nodes.toList).getD t.1 0) = true) :
    C.SprWin calls c (preimageOf b.signed σ v.lbl v.iv) := by
  unfold preimageOf
  dsimp only
  cases hf : List.findSome? _ b.signed with
  | none =>
    have := List.findSome?_eq_none_iff.1 hf _ hx
    rw [Option.bind_some, ite_eq_left he, Option.map_eq_none_iff, List.find?_eq_none, openedKeys_take] at this
    obtain ⟨t, ht, hw⟩ := hw
    exact absurd hw (this t ht)
  | some o =>
    obtain ⟨⟨m, y⟩, hy, hb⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨σ2, hs2, ho⟩ := Option.bind_eq_some_iff.1 hb
    obtain rfl : y = some σ2 := hs2
    split at ho
    · rename_i hc
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 ho
      have e1 : σ2.ch3 = σ.ch3 := by rw [← hc]
      have e2 : σ2.ivpre = σ.ivpre := by rw [← hc]
      obtain ⟨-, l, hl, hcall⟩ := h.sigs m σ2 hy
      rw [e1, e2, Option.some.inj (hl.symm.trans hr.lbl)] at hcall
      have hw := List.find?_some hn
      exact ⟨v.iv, hr.iv, hcall, List.mem_of_find?_eq_some hn, hw⟩
    · cases ho

theorem fresh_of_mem {strong msg} {signed : List (Bits × Option (Signature C.P))} {σ σ' : Signature C.P}
    (hf : C.isFresh strong signed msg σ.toBits = true) (hm : (msg, some σ') ∈ signed) : strong = true ∧ σ' ≠ σ := by
  simp only [isFresh, Bool.not_eq_true', List.any_eq_false] at hf
  have := hf _ hm
  refine ⟨?_, ?_⟩
  · cases strong
    · simp at this
    · rfl
  · rintro rfl; simp at this

theorem programmed_cases (hP : ParamsOK C.P) (h : Holds pk b st calls c) {strong msg σ mu e} {v : View C}
    (hr : Reads c pk σ v) (hm : evalIn c (C.digest pk msg) = some mu) (hg : C.grindOk σ.ch3 = true)
    (ho : C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true) (hf : C.isFresh strong b.signed msg σ.toBits = true)
    (he : e ∈ st.prog) (hz : lastInput pk σ v mu = e.1.inp) (h3 : σ.ch3 = e.2.setWidth _)
    (hc : ¬ Collides C strong c) :
    (strong = true ∧ C.SprWin calls c (preimageOf b.signed σ v.lbl v.iv)) ∨ (C.P.em = false ∧ C.AmbH0 c) := by
  have hadm : C.admissible (e.2.setWidth _) = true := by
    rw [← h3, admissible_iff hP]
    simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq, Vector.length_toList] at ho
    exact ⟨hg, ho.1⟩
  obtain ⟨msg', σ', mu', v', hsl, h3', hm', hr', hz'⟩ := h.prog e he hadm
  have hzz := hz'.trans hz.symm
  have h33 := h3'.trans h3.symm
  have c20 : ¬ C.CollT .H20 (2 * C.P.lam) c := fun x => hc (by
    unfold Collides; split
    · exact .inl x
    · exact x)
  rw [(lastInput_inj hzz).2.2.1] at hm'
  rw [(z0_inj (suf_hash_inj c20 hm' hm)).2] at hsl
  obtain ⟨rfl, hnew⟩ := fresh_of_mem hf hsl
  obtain ⟨hs, hleaf⟩ := reads_inj (c := c) hc hr hr' hzz h33
  have hne : σ.nodes.toList ≠ σ'.nodes.toList := fun e => by
    rw [Vector.toList_inj.1 e] at hs
    exact hnew hs
  have ho' := (h.sigs _ σ' hsl).1
  rw [h33] at ho'
  rcases walk hP ho ho' (by simp) hne hleaf with hw | ⟨hem, i, hi, hw⟩
  · exact .inl ⟨rfl, preimageOf_wins h hr hsl hs hw⟩
  · exact .inr ⟨hem, ambH0_of_leaf hem hr.uh hi hw⟩

/-! ## The whole run -/

/-- The simulated run, with the list of calls to `new`. -/
abbrev fullRun (strong : Bool) (A : C.PreForger) (pk : PK C.P) : Prog C.O (RunOut C × List C.SprCall) :=
  (Single.simRun C strong A pk).simulate C.sprOracles []

theorem fullRun_cases (hP : ParamsOK C.P) (strong : Bool) (A : C.PreForger) (pk : PK C.P) :
    All (fun r : (RunOut C × List C.SprCall) × Cache C.P.M => r.1.1.1.1.won = true → ¬ Crowded C r.1.1.1.2 →
        C.validKey pk (keyOf pk r.1.1) = true ∨ (C.P.em = true ∧ BreaksInj r.1.1 r.2) ∨ Unsound' C pk r.2 ∨
        Collides C strong r.2 ∨
        (strong = true ∧ C.SprWin r.1.2 r.2 (preimageOf r.1.1.1.1.signed r.1.1.1.1.σ r.1.1.2.1 r.1.1.2.2.1)) ∨
        (C.P.em = false ∧ C.AmbH0 r.2))
      (Faest.run (fullRun strong A pk) []) := by
  simp only [fullRun, Single.simRun, bind_eq, pure_eq, simulate_bind (S := C.SprSig) C.sprOracles, simulate_pure, lift_spr,
    bind_assoc', pure_bind']
  rw [all_run_bind]
  refine All.mono (play_post hP strong A pk) fun ⟨⟨⟨o, s⟩, calls⟩, c⟩ h => ?_
  dsimp only at h ⊢
  rw [all_run_bind]
  by_cases hw : o.won = true
  case neg => exact all_of_forall (fun _ h => absurd h hw) _
  obtain ⟨b, h, hs, hf, hv⟩ := h hw
  obtain ⟨v, mu, hr, hm, hg, ho, hv⟩ := verify_reads h.tag hv
  rw [run_of_evalIn hr.reopen_eq]
  intro _ hcr
  rcases hv with hv | ⟨e, he, hz, h3⟩
  · by_cases ha : Ambiguous o.σ v
    · rcases Bool.eq_false_or_eq_true C.P.em with hem | hem
      · exact .inr (.inl ⟨hem, hr.iv, hw, injWin_of_ambiguous hP hem ha⟩)
      · obtain ⟨i, j, hi, -, -, r', ha⟩ := ha
        exact .inr (.inr (.inr (.inr (.inr ⟨hem, ambH0_of_leaf hem hr.uh hi ⟨_, r', ha⟩⟩))))
    by_cases hx : Extractable c pk o.σ v
    · exact .inl (keyOf_of_extractable hP hcr h.log hx)
    · exact .inr (.inr (.inl ⟨o.σ, v, mu, hr, hg, hv, ha, hx⟩))
  · by_cases hc : Collides C strong c
    · exact .inr (.inr (.inr (.inl hc)))
    · have := programmed_cases hP h hr hm hg ho hf he hz h3 hc
      rw [← hs] at this
      exact .inr (.inr (.inr (.inr this)))

end Faest.Single.Forge
