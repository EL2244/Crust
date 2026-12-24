import GyreHelped.Links.Witness.Stored
/-! # A helper can open a false seed

In both settings a play can stray at a helper. With MACs that are guessed, the coordinator hands one helper lists that hold its own
points and fit the degree, and that give another value at 0. The path follows an honest key generation until that helper stands at
the sealed list of `ρ`. It needs `h ≥ 1`, since at `h = 0` the helper's own point fixes each value. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine Polynomial
open Finset hiding image
open GyreHelped.Engine.Witness (zeroFix Leads Fix)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}

/-- A process of key generation after one move: an old one, a new one, or an old one with at most one more input. -/
def OneMore (s : Engine.State p L) (z : Engine.Proc p 1) : Prop :=
  z.view = [] ∨ ∃ x ∈ s.keys, z.party = x.party ∧ z.run = x.run ∧ (z.view = x.view ∨ ∃ i, z.view = x.view ++ [i])
theorem one_more {s s' : Engine.State p L} (hc : Engine.Core E sl ω s) (h : Next H E sl ω s s') : ∀ z ∈ s'.keys, OneMore s z := by
  have old : ∀ z ∈ s.keys, OneMore s z := fun z hz => .inr ⟨z, hz, rfl, rfl, .inl rfl⟩
  obtain ⟨mv, r, hp⟩ := h
  refine Leaves.of_possible (P := fun y : mv.Reply × Engine.State p L => ∀ z ∈ y.2.keys, OneMore s z) ?_ hp
  cases e : procOf mv with
  | none => exact leaves_mono (answer_aside hc e) fun y a z hz => (a.keys z hz).elim (old z) .inl
  | some n =>
    refine answer_proc (P := fun t => ∀ z ∈ t.keys, OneMore s z) e _ ?_
    unfold Engine.procStep
    split
    · split
      · split
        · exact leaves_map _ (leaves_all _ fun _ => old)
        · exact old
      · exact old
    · split
      swap; · exact old
      rename_i x hx
      have hm := List.mem_of_getElem? hx
      split
      · refine leaves_map _ (leaves_mono (stepPlan_stepped _ _ _ _ _ _ _ _) fun y st z hz => ?_)
        rcases List.mem_or_eq_of_mem_set hz with hz' | rfl
        · refine old z ?_
          revert hz'; split <;> (try split_ifs) <;> exact id
        · exact .inr ⟨x, hm, st.grows.1.same.1, st.grows.1.same.2.1, st.view.imp id fun e => e.1⟩
      · split
        · refine leaves_pure _ ?_
          split_ifs
          · exact fun z hz => (List.mem_or_eq_of_mem_set hz).elim (old z) fun e => .inr ⟨x, hm, by rw [e], by rw [e], .inl (by rw [e])⟩
          · exact old
        · exact old
/-- A path on which a process takes the input `i` after the view `W` passes a state where its view is `W`. -/
theorem stop_at {O : Fix p L} {s s' : Engine.State p L} {l} (h : Engine.Witness.Plays O H E sl ω s l s') (hs : Reached H E sl ω s) {a r W i}
    (no : ¬ ∃ x ∈ s.keys, x.party = a ∧ x.run = r ∧ W ++ [i] <+: x.view) (yes : ∃ x ∈ s'.keys, x.party = a ∧ x.run = r ∧ W ++ [i] <+: x.view) :
    ∃ m, Leads O H E sl ω s m ∧ Later H E sl ω m s' ∧ ∃ x ∈ m.keys, x.party = a ∧ x.run = r ∧ x.view = W := by
  induction h with
  | nil => exact (no yes).elim
  | @cons s s₁ s₂ mv rp l c rest ih =>
    have nx : Next H E sl ω s s₁ := ⟨_, _, c.not_leaves⟩
    by_cases k : ∃ x ∈ s₁.keys, x.party = a ∧ x.run = r ∧ W ++ [i] <+: x.view
    · obtain ⟨z, hz, z1, z2, z3⟩ := k
      rcases one_more (Reached.core hs) nx z hz with e | ⟨x, hx, x1, x2, e | ⟨j, e⟩⟩ <;> rw [e] at z3
      · simp at z3
      · exact (no ⟨x, hx, x1 ▸ z1, x2 ▸ z2, z3⟩).elim
      · rcases prefix_snoc z3 with q | ⟨q, -⟩
        · exact (no ⟨x, hx, x1 ▸ z1, x2 ▸ z2, q⟩).elim
        · exact ⟨s, .refl _, .head nx rest.later, x, hx, x1 ▸ z1, x2 ▸ z2, q.symm⟩
    · obtain ⟨m, a1, a2⟩ := ih (hs.tail nx) k yes
      exact ⟨m, Leads.trans ⟨_, .cons c (.nil _)⟩ a1, a2⟩

theorem find_set_other {α : Type} {P : α → Bool} {l : List α} {n : ℕ} {x y : α} (hx : l[n]? = some x) (a : P x = false) (b : P y = false) :
    (l.set n y).find? P = l.find? P := by
  induction l generalizing n with
  | nil => rfl
  | cons c l ih =>
    cases n with
    | zero => obtain rfl : c = x := Option.some.inj hx; simp [a, b]
    | succ n => simp only [List.set_cons_succ, List.find?_cons, ih (n := n) hx]
theorem find_set_only {α : Type} {P : α → Bool} {l : List α} {n : ℕ} {y : α} (hn : n < l.length) (b : P y = true)
    (only : ∀ m z, l[m]? = some z → P z = true → m = n) : (l.set n y).find? P = some y := by
  induction l generalizing n with
  | nil => cases hn
  | cons c l ih =>
    cases n with
    | zero => simp [b]
    | succ n =>
      have : P c = false := by by_contra q; cases only 0 c rfl (by simpa using q)
      simp only [List.set_cons_succ, List.find?_cons, this]
      exact ih (by simpa using hn) fun m z e q => Nat.succ.inj (only (m + 1) z e q)
theorem keyOf_congr {s s' : State p L} {r} (h : ∀ j ∈ p.J (p.h + 1), s'.keyProc (.inl j) r = s.keyProc (.inl j) r) :
    s'.keyOf E r = s.keyOf E r := by
  have e (g : Fin p.M → Proc p L 1 → Option (Key.Out1 Fq)) (f : Key.Out1 Fq → Fq) :
      ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * (((s'.keyProc (.inl j) r).bind (g j)).elim 0 f) =
      ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * (((s.keyProc (.inl j) r).bind (g j)).elim 0 f) :=
    sum_congr rfl fun j hj => by rw [h j hj]
  simp only [State.keyOf, e fun j x => (lastOut (fun W => (keyBatch1 x.table x.core j W).run (W.drop 2)) x.core.view).join]
/-- Lists through the points `v` of the first helper, on lines with the values of `rho` at 0. -/
def lines (M : ℕ) (v : Fin 32 → Fq) (rho : Rho) (b : Fin M) : List Fq :=
  List.ofFn fun i : Fin 32 => ((rho i).val : Fq) + (v i - (rho i).val) * helperPt b
theorem lines_at (M v rho) (b : Fin M) (i : Fin 32) :
    (lines M v rho b).getD i 0 = (C ((rho i).val : Fq) + C (v i - (rho i).val) * X).eval (helperPt b) := by
  rw [lines, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
  simp only [eval_add, eval_C, eval_mul, eval_X, Fin.eta]
theorem line_degree (a b : Fq) : (C a + C b * X).natDegree ≤ 1 := by
  rw [add_comm]; exact natDegree_linear_le
theorem lines_open (hp : p.Ok) (hh : 1 ≤ p.h) {a : Fin p.M} (ha : a.val = 0) (o : Key.Out1 Fq) (rho : Rho) :
    Opens a (OneKey.rhoList p.h o) (lines p.M o.rho rho) ∧
      Key.rhoOf (Key.atZero 32 (polysOf p.M (OneKey.rhoList p.h o).length (lines p.M o.rho rho))) = rho := by
  have hl : (OneKey.rhoList p.h o).length = 32 := by simp
  have hM := OneKey.h_lt_M hp
  refine ⟨⟨fun b => by simp [lines], by simp [lines, helperPt, ha, List.map_map, comp_def], fun i hi => ?_⟩, funext fun i => ?_⟩
  · rw [hl] at hi
    refine ⟨_, (line_degree ..).trans ?_, fun b _ => (lines_at p.M o.rho rho b ⟨i, hi⟩).symm⟩
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi), List.getElem_map]; exact hh
  · have e : (polysOf p.M 32 (lines p.M o.rho rho)).getD i 0 = C ((rho i).val : Fq) + C (o.rho i - (rho i).val) * X := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ hp.helperPt_injective (fun c => by rw [polysOf_eval hp.helperPt_injective _ i.2, lines_at]) ?_
      rw [Fintype.card_fin]
      refine max_lt ?_ ((line_degree ..).trans_lt (by omega))
      rw [polysOf, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      exact throughPts_natDegree_lt (by omega) _
    have v : (((rho i).val : ℕ) : Fq).val = (rho i).val := ZMod.val_natCast_of_lt ((rho i).2.trans (by norm_num [q]))
    simp only [Key.rhoOf, Key.atZero, hl, e, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero, v]
    exact Fin.ext (Nat.mod_eq_of_lt (rho i).2)

variable (H E sl) (cap : Cap p)
theorem false_rho_to (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hh : 1 ≤ p.h) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n) (hS : 0 < cap.runs)
    (hd : sl.d ≤ 32) (r : Run p) (φ : State p L → Prop)
    (hφ : ∀ s, r ∈ s.born → (∃ rho, s.Opened r rho ∧ rho ≠ (s.keyOf E r).1.1) → φ s) :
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
  -- the view of helper `a` at the end, and the state where it stands at the list of `ρ`
  obtain ⟨w', hw', ho⟩ := Option.bind_eq_some_iff.1 (hk a)
  obtain ⟨W, hW, hf⟩ := OneKey.firstPass_spec ho
  obtain ⟨W₁, U, o₁, hVe, -, hr⟩ := OneKey.keyAt_split (keyProc_mem hw').2.1 (X := w'.keyAt E sl X.ω W) rfl (.inr ⟨_, .inr hf⟩)
  have fin : OneKey.Final _ (w'.keyAt E sl X.ω W) := .inr hf
  rw [← hr] at fin
  obtain ⟨c, δ, f, pr, pt, U', hU, -⟩ := OneKey.rest_final fin
  have hV : (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed]) ++ [.listed f] ++ [.sealed pr] <+: w'.view :=
    List.IsPrefix.trans ⟨.sealed pt :: U', by rw [hVe, hU]; simp⟩ hW
  generalize (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed] : List (Input 1)) = V at hV
  obtain ⟨v, g, hv, -⟩ := OneKey.sealed_true hp (Reached.basic hI) hw' hV
  obtain ⟨o, -, rfl⟩ := OneKey.keyAt_rho hw' ((List.prefix_append _ _).trans hV) hv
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
  have plan : x.keyAt X.E X.sl x.core.view = .sealed (OneKey.rhoList p.h o) g := by
    rw [x3, (key_plan X.good X.E X.sl X.ok like.alike like.rid like.own cnt le_rfl).1, ← keyAt_stable X.E X.sl X.ω grows cnt le_rfl, w3]
    exact hv
  have xa : x.core.party = .inl a := x1.trans w1
  have rd : Ready B X.r X.d (.inr ()) x := ⟨x1 ▸ x2 ▸ like.up, .inl (by simp [xa]), .inl ⟨like.rid, rfl⟩⟩
  have lt : n < s.keys.length := (List.getElem?_eq_some_iff.1 hx).1
  -- a seed other than the key's
  obtain ⟨rho, ne⟩ := exists_ne (s.keyOf E r).1.1
  obtain ⟨opens, value⟩ := lines_open hp hh (a := a) rfl o rho
  have g₁ := send_goes (X := X) rd like.rid hx xa x4 plan
  have g₂ := key_goes (X := X) (B := B) (s := { s with
      keys := s.keys.set n { x with made := x.core.view.length :: x.made }
      born := if x.core.run ∈ s.born then s.born else s.born ++ [x.core.run] }) (.sealed (lines p.M o.rho rho) 0)
    (List.getElem?_set_self lt) xa (x := { x with made := x.core.view.length :: x.made }) plan (by simp) (by simp)
    fun _ _ => gives_sealed (d := .inr ()) (x := { x with made := x.core.view.length :: x.made }) ⟨rd.up, rd.role, rd.deal⟩ xa x4 like.rid List.mem_cons_self opens
  rw [List.set_set] at g₂
  obtain ⟨l, e⟩ := go.trans (g₁.trans g₂)
  obtain ⟨σ, -⟩ := GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (Engine.Witness.draw_short k)
  refine ⟨_, _, _, _, _, _, _, script_counted H E sl cap (r, [], σ) l, ends_pos H E sl (flat X.z X.ω X.r X.d) cap.n hz (r, [], σ) l e ?_⟩
  have xr : x.core.run = r := x2.trans w2
  refine hφ _ (by show r ∈ ite _ _ _; rw [xr]; split <;> simp [*]) ⟨rho, ⟨a, _, V, f, _, find_set_only lt (by simp [Proc.more, xa, xr])
    fun j y hy q => ?_, by simp [Proc.more, x3, w3], value.symm⟩, ?_⟩
  · have lj : j < m.keys.length := h.keys.1 ▸ (List.getElem?_eq_some_iff.1 hy).1
    obtain ⟨y', e', k'⟩ := h.keys.2 j _ (List.getElem?_eq_getElem lj)
    obtain rfl : y' = y := Option.some.inj (e'.symm.trans hy)
    simp only [decide_eq_true_eq] at q
    exact (Reached.core hm).uniq _ _ _ _ (List.getElem?_eq_getElem lj) hn (k'.core.1.symm.trans (q.1.trans w1.symm))
      (k'.core.2.1.symm.trans (q.2.trans w2.symm))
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
/-- **Control: a helper can open a false seed.** In both settings, with no corrupt party, `h ≥ 1` and one name of a run, an adversary within
some counts ends with a positive chance in a state where the run counts and a helper has opened another `ρ` than the key's. -/
theorem false_rho (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hh : 1 ≤ p.h) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n) (hS : 0 < cap.runs)
    (hd : sl.d ≤ 32) (r : Run p) : ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun _ s =>
      r ∈ s.born ∧ ∃ rho, s.Opened r rho ∧ rho ≠ (s.keyOf E r).1.1) 𝒜)) :=
  false_rho_to H E sl cap hp hC hh h1 hM hS hd r _ fun _ a b => ⟨a, b⟩
variable (κ) in
/-- **Control: `OneKey` needs its terms in setting A too.** At 3 of 5 holders that are their own helpers, some adversary within some
counts strays with a positive chance. -/
theorem needs_terms_A : ∃ (𝒜 : Adversary setupA GyreHelped.Witness.designLock κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted capA H E Key.designSlots 𝒜 Q Nn Qc QG Qb Rk ∧ 0 < Kem.chance (net setupA _).host false
      (Net.onKem capA.runs (ends H E Key.designSlots capA.n (fun _ s => s.Strays E Key.designSlots) 𝒜)) :=
  false_rho_to H E _ capA setups_ok.1 ⟨rfl, rfl⟩ (by decide) rfl (by decide) Nat.one_pos (by decide) (0 : Fin 1) _
    fun _ _ ⟨rho, a, b⟩ => .inr ⟨_, rho, a, fun c => b c.2⟩
end GyreHelped.Links.Witness
