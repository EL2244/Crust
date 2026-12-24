import Model.AS.PLaw
import Model.AB.Eng
import Model.AB.HistR
/-! Calls commute with a shift of the shares of the seed. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL E2E.AB
open E2E.PC (OnSd Pd pd_of pd_pass)
open E2E.PB (Tb lz ex ex_map ex_ret ex_ofD IsPass upd2_ne supp_pmap supp_ofD supp_ret)
attribute [local irreducible] unifT tab LR.go LR.corruption

def addO (Δ : Id → Sec) (r : VS) : VS := (r.1, { r.2 with O := fun j => (r.2.O j).add (Δ j) })
noncomputable def φ (m : Nat) (Δ : Id → Sec) (P : Id → Prop) (g : S1) : S1 := { g with
  runs := g.runs.modify m (addO Δ)
  v := { g.v with out := fun n i => if n = m ∧ P i then (g.v.out n i).add (Δ i) else g.v.out n i } }
def Key' (r : VS) : Prop := r.1.R.kind = .keygen ∧ r.1.cs.isSome
def upO (δ : Sec) : RunOut → RunOut | .pass o cs f => .pass (o.add δ) cs f | o => o

variable {m n : Nat} {Δ Δ' : Id → Sec} {P : Id → Prop} {g : S1} {h : VH} {q : VQ} {r : VS} {x : RunIn} {law : LR → List Common → Dist New}
theorem set_mod {β : Type} (l : List β) (f : β → β) (b : β) (e : n ≠ m) : (l.modify m f).set n b = (l.set n b).modify m f := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_set, List.getElem?_modify, List.length_modify]
  by_cases a : n = i <;> by_cases c : m = i <;> simp [a, c] <;> first | omega | (split <;> simp)
theorem set_mod_self {β : Type} (l : List β) (f : β → β) (b : β) : (l.modify m f).set m (f b) = (l.set m b).modify m f := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_set, List.getElem?_modify, List.length_modify]
  by_cases c : m = i <;> simp [c]
theorem runs_eq (e : g.runs[m]? = some r) : (φ m Δ P g).runs[m]? = some (addO Δ r) := by
  show (List.modify _ _ _)[m]? = _
  rw [List.getElem?_modify_eq, e]; rfl
theorem φ_add : φ m (fun j => (Δ j).add (Δ' j)) P g = φ m Δ' P (φ m Δ P g) := by
  unfold φ; dsimp only
  rw [List.modify_modify_eq]
  congr 2
  · funext n i; split
    · exact PC.add_assoc' ..
    · rfl
  · funext r; simp only [addO, Function.comp, PC.add_assoc']
theorem sec_key (e : g.runs[m]? = some r) (k : Key' r) : secAt g m = some (secOf olds r.2.O) := by
  unfold secAt; rw [e]; exact if_pos k

theorem act_kg (k : r.1.R.kind = .keygen) : actV law r x = match (r.1.go (keys (load r x)) x).1 with
    | .pass o cs f => passV law ((r.1.go (keys (load r x)) x).2, (load r x).2) (Par.actor x) o cs f
    | o => .pure (o, (r.1.go (keys (load r x)) x).2, (load r x).2) := by
  have nt : ¬ r.1.Turn x := fun c => by have := c.1; rw [k] at this; cases this
  have e : mode (load r x) x = load r x := if_pos (by rw [load_fst]; exact nt)
  unfold actV; rw [if_neg fun c => nt c.1]; dsimp only; rw [e, load_fst]; rfl
theorem load_O : (load r x).2.O = r.2.O := by cases x <;> simp only [load] <;> split <;> rfl
theorem pass_key (k : Key' r) (i o cs f) : passV law r i o cs f = if ¬ (r.1.All ∧ i ∈ r.1.side) then .zero else
    Dist.map (fun s : VS => (.pass ((s.2.O i).add (s.2.W i)) cs (s.1.F i), s)) (if some (cs.take (r.1.R.k + 6)) = r.1.cs then .pure r else .zero) := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 k.2
  unfold passV; simp only [k.1, e, reduceCtorEq, if_false, Option.some.injEq]
theorem go_key (k : Key' r) (z y) : Key' ((r.1.go z x).2, y) := by rw [go_eq]; exact k
theorem act_add (k : Key' r) (G : RunOut × VS → Rat) :
    (actV law (addO Δ r) x).E G = (actV law r x).E fun y => G (upO (Δ (Par.actor x)) y.1, addO Δ y.2) := by
  have e : load (addO Δ r) x = addO Δ (load r x) := by
    cases x <;> first | rfl | (simp only [load]; rw [apply_ite (addO Δ)]; rfl)
  rw [act_kg (r := addO Δ r) k.1, act_kg k.1, e, show keys (addO Δ (load r x)) = keys (load r x) from rfl, show (addO Δ r).1 = r.1 from rfl]
  cases (r.1.go (keys (load r x)) x).1 with
  | pass o cs f =>
    dsimp only
    rw [pass_key (go_key k _ _), pass_key (go_key k _ _)]; dsimp only
    split
    · rw [E_zero_dist, E_zero_dist]
    rw [E_map, E_map]; split
    · rw [E_pure, E_pure]
      refine congrArg (fun o => G (.pass o _ _, _)) (PB.Tr.Sec.ext' (fun _ => ?_) fun _ => ?_) <;> simp only [addO, Sec.add] <;> grind
    · rw [E_zero_dist, E_zero_dist]
  | _ => dsimp only; rw [E_pure, E_pure]; rfl
theorem act_keep (k : Key' r) {y} (s : (actV law r x).Supp y) : Key' y.2 ∧ y.2.2.O = r.2.O ∧ (IsPass y.1 → ∃ i z, x = .reply i z) := by
  rw [act_kg k.1] at s
  cases e : (r.1.go (keys (load r x)) x).1 <;> rw [e] at s <;> dsimp only at s
  case pass o cs f =>
    rw [pass_key (go_key k _ _)] at s
    split at s
    · exact (PB.supp_zero s).elim
    obtain ⟨u, a, rfl⟩ := supp_map s
    split at a
    · rw [supp_pure a]; exact ⟨go_key k _ _, load_O, fun _ => let ⟨i, z, c, _⟩ := go_pass e; ⟨i, z, c⟩⟩
    · exact (PB.supp_zero a).elim
  all_goals rw [supp_pure s]; exact ⟨go_key k _ _, load_O, fun ⟨_, _, _, c⟩ => nomatch c⟩

theorem act1_E (e : g.runs[n]? = some r) (G) : (act1 none 0 g n x).E G = (actV lawV r x).E fun y =>
    G ((PB.kept g.v n (Par.actor x) y.1).1, ⟨(PB.kept g.v n (Par.actor x) y.1).2, g.runs.set n y.2, if First r.1 x then g.nk + 1 else g.nk⟩) := by
  unfold act1; rw [e]; exact E_map ..
theorem out_pass (v : Nat → Id → Sec) (i : Id) (o : Sec) :
    upd2 (fun n j => if n = m ∧ P j then (v n j).add (Δ j) else v n j) m i (o.add (Δ i)) =
      fun n j => if n = m ∧ (j = i ∨ P j) then (upd2 v m i o n j).add (Δ j) else upd2 v m i o n j := by
  funext n j
  by_cases c : n = m ∧ j = i
  · obtain ⟨rfl, rfl⟩ := c; simp
  · rw [upd2_ne _ _ c, upd2_ne _ _ c]
    by_cases d : n = m
    · have : ¬ j = i := fun e => c ⟨d, e⟩
      simp [d, this]
    · simp [d]
theorem act_comm (hr : g.runs[m]? = some r) (k : Key' r) (h1 : ∀ n' i y, q = .reply n' i y → n' = n) (h2 : ∀ i y, x = .reply i y → q = .reply n i y)
    (G : VA × S1 → Rat) : (act1 none 0 (φ m Δ (Pd h m) g) n x).E G =
      (act1 none 0 g n x).E fun y => G (y.1, φ m Δ (Pd ((q, y.1) :: h) m) y.2) := by
  by_cases e : n = m
  · subst e
    rw [act1_E (runs_eq hr), act1_E hr, act_add k]
    refine E_congr_supp fun y hy => ?_
    obtain ⟨o, y⟩ := y
    cases o with
    | pass o cs f =>
      obtain ⟨i, z, rfl⟩ := (act_keep k hy).2.2 ⟨_, _, _, rfl⟩
      simp only [h2 i z rfl, upO, PB.kept, Par.actor, pd_pass, φ]
      rw [out_pass, set_mod_self]; rfl
    | _ =>
      simp only [upO, PB.kept]
      rw [pd_of fun _ _ _ _ _ _ e => by cases e]
      simp only [φ]; rw [set_mod_self]; rfl
  · have ne : (φ m Δ (Pd h m) g).runs[n]? = g.runs[n]? := List.getElem?_modify_ne _ _ (Ne.symm e)
    cases hn : g.runs[n]? with
    | none => unfold act1; rw [ne, hn, E_zero_dist, E_zero_dist]
    | some r' =>
      rw [act1_E (ne.trans hn), act1_E hn]
      refine E_congr _ fun y => ?_
      rw [pd_of fun i y _ _ _ c _ => e (h1 _ _ _ c).symm]
      obtain ⟨o, y⟩ := y
      cases o with
      | pass o cs f =>
        simp only [PB.kept, φ]
        rw [set_mod _ _ _ e]
        congr 4
        funext n' j
        by_cases c : n' = n ∧ j = Par.actor x
        · obtain ⟨rfl, rfl⟩ := c; simp [e]
        · rw [upd2_ne _ _ c, upd2_ne _ _ c]
      | _ => simp only [PB.kept, φ]; rw [set_mod _ _ _ e]

theorem at_nil (δ : Sec) (i : Id) : δ.at [] i = δ :=
  PB.Tr.Sec.ext' (fun _ => by simp only [Sec.at, ell, lprod_nil]; grind) fun _ => by simp only [Sec.at, ell, lprod_nil]; grind
theorem core_comm {E : Env} {cap : Caps} {R : Par} (H : Hs E cap h) (hΔ : ∀ j, OnSd (Δ j)) (hr : g.runs[m]? = some r) (k : Key' r)
    (hp : h.pars[m]? = some R) (hk : R.kind = .keygen) (lg : LegalN .one E h cap q) (ns : ∀ i, q ≠ .form m i .seed) (τ : Tb)
    (G : VA × S1 → Tb → Rat) : ex (coreQ .one E none 0 (φ m Δ (Pd h m) g) q) τ G =
      ex (coreQ .one E none 0 g q) τ fun y τ' => G (y.1, φ m Δ (Pd ((q, y.1) :: h) m) y.2) τ' := by
  have same : (∀ n i y, q ≠ .reply n i y) → ∀ a, Pd ((q, a) :: h) m = Pd h m := fun c a => pd_of fun _ _ _ _ _ e => absurd e (c _ _ _)
  have nb : ¬ R.kind = .batch := by rw [hk]; exact nofun
  cases q with
  | hash b => simp only [coreQ, ex_map, same nofun]
  | forge n k' M σ => simp only [coreQ, ex_map, same nofun]
  | guess n p b => simp only [coreQ, ex_ret, same nofun]; rfl
  | new R' =>
    simp only [coreQ, ex_ofD, new1, E_map, same nofun]
    refine E_congr _ fun r' => ?_
    have lt := (List.getElem?_eq_some_iff.1 hr).1
    simp only [φ]
    rw [show g.runs.modify m (addO Δ) ++ [r'] = (g.runs ++ [r']).modify m (addO Δ) from List.ext_getElem? fun i => by
      simp only [List.getElem?_append, List.getElem?_modify, List.length_modify]
      by_cases a : i < g.runs.length
      · simp [a]
      · have : ¬ m = i := by omega
        simp [a, this]]
  | join n i l kn src => simp only [coreQ, ex_ofD]; exact act_comm (g := g.join n i src) hr k (fun _ _ _ e => by cases e) (fun _ _ e => by cases e) _
  | reply n i y => simp only [coreQ, ex_ofD]; exact act_comm hr k (fun _ _ _ e => by cases e; rfl) (fun _ _ e => by cases e; rfl) _
  | fin n i => simp only [coreQ, ex_ofD]; exact act_comm hr k (fun _ _ _ e => by cases e) (fun _ _ e => by cases e) _
  | peek n i l kn => simp only [coreQ, ex_ofD]; exact act_comm hr k (fun _ _ _ e => by cases e) (fun _ _ e => by cases e) _
  | store n i p k' d =>
    simp only [coreQ, ex_ret, same nofun]
    have o : stored (g.v.kinds.getD n .batch) ((φ m Δ (Pd h m) g).v.out n i) d = stored (g.v.kinds.getD n .batch) (g.v.out n i) d := by
      show stored _ (ite _ _ _) d = _
      split
      · rw [← at_nil (Δ i) i]; exact PC.stored_shift (hΔ i) _ _ _ _
      · rfl
    unfold S1.store
    rw [show (φ m Δ (Pd h m) g).v.kinds = g.v.kinds from rfl, o]; rfl
  | encResp n i I y =>
    simp only [coreQ, ex_map, same nofun]
    have ne : n ≠ m := fun e => by
      subst e
      have no : ∀ {w v}, h.Formed n i w v → (∀ h' R' cs, LegalForm E h' R' n i cs w → R'.kind = .batch) → False := fun f b => by
        obtain ⟨h', R', R1, cs, -, e', w, -, -, lf⟩ := H.formed _ _ _ _ f
        rw [hp] at e'; cases e'
        exact nb ((congrArg Par.kind w.1).trans (b _ R' _ lf))
      cases y with
      | encResp => obtain ⟨_, _, _, _, _, f, -⟩ := lg.2.2.2; exact no f fun _ _ _ l => l.1
      | part => obtain ⟨-, -, -, _, f⟩ := lg.2.2.2; exact no f fun _ _ _ l => l.1
    rw [show (φ m Δ (Pd h m) g).v.out n i = g.v.out n i from if_neg fun c => ne c.1]; rfl
  | form n i w =>
    simp only [coreQ, ex_ret, same nofun]
    congr 3
    show form E (ite _ _ _) _ w = _
    split
    · rename_i c
      obtain ⟨R', cs, e, _, lf⟩ := lg.2.2.2
      rw [c.1, hp] at e; cases e
      rw [← at_nil (Δ i) i]
      cases w with
      | seed => exact absurd (by rw [c.1]) (ns i)
      | tz ρ d => exact (PC.form_shift (hΔ i) _ _ _).1 ρ d
      | tee V => exact (PC.form_shift (hΔ i) _ _ _).2 V
      | psi => exact absurd lf.1.1 nb
      | _ => exact absurd lf.1 nb
    · rfl
theorem moves_comm (X : Explain) (pl : List (Nat × Id)) (l : List VS) (z : ∀ i, (m, i) ∈ pl → i.val < 128 → ∀ o : Sec, o.add (Δ i) = o)
    (k : ∀ r, l[m]? = some r → r.1.R.kind = .keygen) :
    AB.moves X trueT pl (l.modify m (addO Δ)) = ((AB.moves X trueT pl l).1, (AB.moves X trueT pl l).2.modify m (addO Δ)) := by
  induction pl generalizing l with
  | nil => rfl
  | cons x pl ih =>
    obtain ⟨n, i⟩ := x
    have z' := fun i c => z i (List.mem_cons_of_mem _ c)
    by_cases e : n = m
    · subst e
      cases hn : l[n]? with
      | none => simp only [AB.moves, List.getElem?_modify_eq, hn, Option.map_eq_map, Option.map_none]; exact ih l z' k
      | some r =>
        have kk := k r hn
        have nr : ¬ r.1.R.kind = .reshare := by rw [kk]; exact nofun
        have c : r.1.corruption X i (tgt (addO Δ r) i) (AW.slice i r.2.lt) = r.1.corruption X i (tgt r i) (AW.slice i r.2.lt) := corruption_congr fun _ c =>
          ⟨(if_neg fun d => nr d.1).trans ((z i List.mem_cons_self (c.resolve_left nr) _).trans (if_neg fun d => nr d.1).symm), fun _ => rfl⟩
        simp only [AB.moves, List.getElem?_modify_eq, hn, Option.map_eq_map, Option.map_some, trueT]
        rw [show (addO Δ r).1 = r.1 from rfl, show (addO Δ r).2.lt = r.2.lt from rfl, c,
          show ∀ b, ((b, (addO Δ r).2) : VS) = addO Δ (b, r.2) from fun _ => rfl, set_mod_self, ih _ z' fun r' e' => ?_]
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hn).1] at e'; cases e'
        exact (congrArg Par.kind (corruption_keeps ..).1).trans kk
    · cases hn : l[n]? with
      | none => simp only [AB.moves, List.getElem?_modify_ne _ _ (Ne.symm e), hn]; exact ih l z' k
      | some r =>
        simp only [AB.moves, List.getElem?_modify_ne _ _ (Ne.symm e), hn]
        rw [set_mod _ _ _ e, ih _ z' fun r' e' => k r' (by rwa [List.getElem?_set_ne e] at e')]

end E2E.AS
