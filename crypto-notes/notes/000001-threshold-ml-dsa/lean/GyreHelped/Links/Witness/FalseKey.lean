import GyreHelped.Links.Witness.FalseRho
/-! # A helper can open a false `t`

The path of `GyreHelped.Links.Witness.FalseRho`, stopped one list later: the helper opens the true `ρ`, and then, under MACs that are
guessed, a false `t`. So it holds a pair that does not count, in both settings. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine Polynomial
open Finset hiding image
open GyreHelped.Engine.Witness (zeroFix Leads Fix)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}

/-- Lists through the points `v` of the first helper, on lines with the values `u` at 0. -/
def linesTo {n : ℕ} (M : ℕ) (v u : Fin n → Fq) (b : Fin M) : List Fq := List.ofFn fun i => u i + (v i - u i) * helperPt b
theorem linesTo_at {n} (M) (v u : Fin n → Fq) (b : Fin M) (i : Fin n) :
    (linesTo M v u b).getD i 0 = (C (u i) + C (v i - u i) * X).eval (helperPt b) := by
  rw [linesTo, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
  simp only [eval_add, eval_C, eval_mul, eval_X, Fin.eta]
theorem linesTo_open (hp : p.Ok) (hh : 1 ≤ p.h) {a : Fin p.M} (ha : a.val = 0) {n} (v u : Fin n → Fq) :
    Opens a ((List.ofFn v).map (·, p.h)) (linesTo p.M v u) ∧
      Key.atZero n (polysOf p.M ((List.ofFn v).map (·, p.h)).length (linesTo p.M v u)) = u := by
  have hl : ((List.ofFn v).map (·, p.h)).length = n := by simp
  have hM := OneKey.h_lt_M hp
  refine ⟨⟨fun b => by simp [linesTo], by simp [linesTo, helperPt, ha, comp_def], fun i hi => ?_⟩, funext fun i => ?_⟩
  · rw [hl] at hi
    refine ⟨_, (line_degree ..).trans ?_, fun b _ => (linesTo_at p.M v u b ⟨i, hi⟩).symm⟩
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi), List.getElem_map]; exact hh
  · have e : (polysOf p.M n (linesTo p.M v u)).getD i 0 = C (u i) + C (v i - u i) * X := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ hp.helperPt_injective (fun c => by rw [polysOf_eval hp.helperPt_injective _ i.2, linesTo_at]) ?_
      rw [Fintype.card_fin]
      refine max_lt ?_ ((line_degree ..).trans_lt (by omega))
      rw [polysOf, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      exact throughPts_natDegree_lt (by omega) _
    simp only [Key.atZero, hl, e, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero]

variable (H E sl) (cap : Cap p)
theorem false_t_to (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hh : 1 ≤ p.h) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n) (hS : 0 < cap.runs)
    (hd : sl.d ≤ 32) (r : Run p) (φ : State p L → Prop)
    (hφ : ∀ s, r ∈ s.born → (∃ pk, s.Holds E sl r pk ∧ pk.2 ≠ (s.keyOf E r).2) → φ s) :
    ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun _ s => φ s) 𝒜)) := by
  let k : Gyre.Circuit.KeyDraw := (0, 0, fun _ => 0)
  have hM' : p.M + p.N ≤ p.procs := hM.trans ((Nat.le_add_right ..).trans cap.room)
  obtain ⟨τ, hτ⟩ := Engine.Witness.keys_made (O := zeroFix p L) (H := H) (E := E) hp hC hM' hd (fun _ => rfl) k
  obtain ⟨st, hst⟩ := Engine.Witness.exists_keyTable (L := L) hp τ
  obtain ⟨I, ⟨tr, pl⟩, hs, hk, -⟩ := hτ _ r (hst (fun _ _ k => if k = 1 then st else 0) r fun _ => rfl)
  obtain ⟨z, hz⟩ := (Kem.seeds κ ((net p L).host (S := cap.runs))).support_nonempty
  let X : Stage p L κ cap.runs := ⟨z, Engine.Witness.tableOf fun _ _ k => if k = 1 then st else 0, r, .inr (), cap.n, H, E, sl, hp, hC, hS⟩
  have hI : Reached X.H X.E X.sl X.ω I := pl.later
  have b : I.batches = [] := by rw [hs]; rfl
  have sm : Small X I := ⟨by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, ⟨(keys_le h1 hI).1.trans hM, by simp [b]⟩,
    (keys_le h1 hI).2, by simp [b]⟩
  let a : Fin p.M := ⟨0, by have := hp.1.2.2.1; omega⟩
  obtain ⟨w', hw', ho⟩ := Option.bind_eq_some_iff.1 (hk a)
  obtain ⟨W, hW, hf⟩ := OneKey.firstPass_spec ho
  obtain ⟨W₁, U, o₁, hVe, -, hr⟩ := OneKey.keyAt_split (keyProc_mem hw').2.1 (X := w'.keyAt E sl X.ω W) rfl (.inr ⟨_, .inr hf⟩)
  have fin : OneKey.Final _ (w'.keyAt E sl X.ω W) := .inr hf
  rw [← hr] at fin
  obtain ⟨c, δ, f, pr, pt, U', hU, -⟩ := OneKey.rest_final fin
  have hV : (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed]) ++ [.listed f] ++ [.sealed pr] ++ [.sealed pt] <+: w'.view :=
    List.IsPrefix.trans ⟨U', by rw [hVe, hU]; simp⟩ hW
  generalize (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed] : List (Input 1)) = V at hV
  obtain ⟨v, g, hv, -⟩ := OneKey.sealed_true hp (Reached.basic hI) hw' hV
  obtain ⟨o, -, rfl⟩ := OneKey.keyAt_t hw' ((List.prefix_append _ _).trans hV) hv
  obtain ⟨m, lm, later, w, hw, w1, w2, w3⟩ := stop_at pl .refl (by simp [Engine.State.empty])
    ⟨w', (keyProc_mem hw').1, (keyProc_mem hw').2.1, (keyProc_mem hw').2.2, hV⟩
  have hm : Reached X.H X.E X.sl X.ω m := lm.reached
  have ex := Later.extends X.H X.E X.sl X.ω later
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hw
  obtain ⟨w'', e'', grows⟩ := ex.keys n w hn
  obtain rfl : w'' = w' := by
    have := ((Reached.basic hI).keys n w'' e'').2.1
    rw [grows.same.1, grows.same.2.1, w1, w2] at this
    exact Option.some.inj (this.symm.trans hw')
  have cnt := ((Reached.core hm).key w hw).counted
  obtain ⟨⟨s, B⟩, go, h⟩ := lift_leads (X := X) (fun _ => rfl) lm (sm.back ex)
  obtain ⟨x, hx, like⟩ := h.keys.2 n w hn
  obtain ⟨x1, x2, x3, x4, -⟩ := like.core
  have plan : x.keyAt X.E X.sl x.core.view = .sealed (OneKey.tList E p.h o pr) g := by
    rw [x3, (key_plan X.good X.E X.sl X.ok like.alike like.rid like.own cnt le_rfl).1, ← keyAt_stable X.E X.sl X.ω grows cnt le_rfl, w3]
    exact hv
  have xa : x.core.party = .inl a := x1.trans w1
  have rd : Ready B X.r X.d (.inr ()) x := ⟨x1 ▸ x2 ▸ like.up, .inl (by simp [xa]), .inl ⟨like.rid, rfl⟩⟩
  have lt : n < s.keys.length := (List.getElem?_eq_some_iff.1 hx).1
  have : Nonempty (Fin (6 * 256)) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨t, ne⟩ := exists_ne (s.keyOf E r).2
  obtain ⟨Ls, opens, value⟩ : ∃ Ls, Opens a (OneKey.tList E p.h o pr) Ls ∧
      Key.atZero (6 * 256) (polysOf p.M (OneKey.tList E p.h o pr).length Ls) = t :=
    ⟨_, linesTo_open hp hh (a := a) rfl (Gyre.Circuit.matAct (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 + o.s2) t⟩
  generalize OneKey.tList E p.h o pr = v at plan opens value
  have g₁ := send_goes (X := X) rd like.rid hx xa x4 plan
  have g₂ := key_goes (X := X) (B := B) (s := { s with
      keys := s.keys.set n { x with made := x.core.view.length :: x.made }
      born := if x.core.run ∈ s.born then s.born else s.born ++ [x.core.run] })
    (.sealed Ls 0)
    (List.getElem?_set_self lt) xa (x := { x with made := x.core.view.length :: x.made }) plan (by simp) (by simp)
    fun _ _ => gives_sealed (d := .inr ()) (x := { x with made := x.core.view.length :: x.made }) ⟨rd.up, rd.role, rd.deal⟩ xa x4 like.rid List.mem_cons_self opens
  rw [List.set_set] at g₂
  obtain ⟨l, e⟩ := go.trans (g₁.trans g₂)
  obtain ⟨σ, -⟩ := GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (Engine.Witness.draw_short k)
  refine ⟨_, _, _, _, _, _, _, script_counted H E sl cap (r, [], σ) l, ends_pos H E sl (flat X.z X.ω X.r X.d) cap.n hz (r, [], σ) l e ?_⟩
  have xr : x.core.run = r := x2.trans w2
  refine hφ _ (by show r ∈ ite _ _ _; rw [xr]; split <;> simp [*]) ⟨(Key.rhoOf (Key.atZero 32 pr), t), .inl ⟨a, _, V, f, pr, _, find_set_only lt (by simp [Proc.more, xa, xr])
    fun j y hy q => ?_, ?_, Prod.ext rfl value.symm⟩, ?_⟩
  · have lj : j < m.keys.length := h.keys.1 ▸ (List.getElem?_eq_some_iff.1 hy).1
    obtain ⟨y', e', k'⟩ := h.keys.2 j _ (List.getElem?_eq_getElem lj)
    obtain rfl : y' = y := Option.some.inj (e'.symm.trans hy)
    simp only [decide_eq_true_eq] at q
    exact (Reached.core hm).uniq _ _ _ _ (List.getElem?_eq_getElem lj) hn (k'.core.1.symm.trans (q.1.trans w1.symm))
      (k'.core.2.1.symm.trans (q.2.trans w2.symm))
  · simp only [Proc.more, x3, w3, List.append_assoc, List.cons_append, List.nil_append]
    exact List.prefix_refl _
  · rw [keyOf_congr (s := s) fun j hj => ?_]
    · exact ne
    have ja : a ≠ j := by
      rintro rfl
      simp only [Setup.J, Setup.C', firstOut, hC.1, mem_filter, mem_univ, true_and, empty_union, notMem_empty, not_false_eq_true,
        card_empty] at hj
      refine hj.1 ?_
      rw [filter_eq_empty_iff.2 fun i _ => by simp [a, Fin.lt_def]]
      simpa using Nat.lt_of_succ_le hh
    exact find_set_other hx (by simp [xa, ja]) (by simp [Proc.more, xa, ja])
/-- **Control: a helper can hold a false pair.** In both settings, with no corrupt party, `h ≥ 1` and one name of a run, an adversary
within some counts ends with a positive chance in a state where the run counts and an honest party holds another `t` than the key's. -/
theorem false_t (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hh : 1 ≤ p.h) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n) (hS : 0 < cap.runs)
    (hd : sl.d ≤ 32) (r : Run p) : ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun _ s =>
      r ∈ s.born ∧ ∃ pk, s.Holds E sl r pk ∧ pk.2 ≠ (s.keyOf E r).2) 𝒜)) :=
  false_t_to H E sl cap hp hC hh h1 hM hS hd r _ fun _ a b => ⟨a, b⟩
variable (κ) in
/-- **The same at 3 of 5**, where the holders are their own helpers: an honest party holds a pair that is not the key of a run that counts. -/
theorem pair_strays_A : ∃ (𝒜 : Adversary setupA GyreHelped.Witness.designLock κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted capA H E Key.designSlots 𝒜 Q Nn Qc QG Qb Rk ∧ 0 < Kem.chance (net setupA _).host false
      (Net.onKem capA.runs (ends H E Key.designSlots capA.n (fun _ s =>
        ∃ r pk, r ∈ s.born ∧ s.Holds E Key.designSlots r pk ∧ ¬ s.Counts E r pk) 𝒜)) :=
  false_t_to H E _ capA setups_ok.1 ⟨rfl, rfl⟩ (by decide) rfl (by decide) Nat.one_pos (by decide) (0 : Fin 1) _
    fun _ c ⟨pk, a, b⟩ => ⟨_, pk, c, a, fun d => b (congrArg (·.2) d.2)⟩
end GyreHelped.Links.Witness
