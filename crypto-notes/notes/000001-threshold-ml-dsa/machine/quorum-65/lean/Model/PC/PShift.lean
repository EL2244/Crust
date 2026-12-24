import Model.PC.Defs
import Model.PB.BaseAct
import Model.PB.HistF
import Model.PB.TrLin
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.step Par.stepR Par.fresh Par.outAt unifT verifyProg

abbrev RS := Par × Om × RunSt × Option Fix
noncomputable def stepD (R : Par) (ω : Om) (t : RunSt) (fx : Option Fix) (x : RunIn) : Dist (RunOut × RunSt × Option Fix) :=
  if R.kind = .reshare then (R.stepR ω t x).map fun y => (y.1, y.2, fx) else R.stepKB ω t (R.fresh ω (R.step ω t x).2) fx x
noncomputable def nk' (m : Nat) (R : Par) (ω : Om) (t : RunSt) (fx : Option Fix) (x : RunIn) : Nat :=
  if R.kind = .keygen ∧ fx = none ∧ IsPass (R.step ω t x).1 then m + 1 else m
def kp (g : G2) (m n : Nat) (i : Id) (R : Par) (ω : Om) (y : RunOut × RunSt × Option Fix) : VA × G2 :=
  ((keep { g.s with nk := m } n i R ω y).1, { g with s := (keep { g.s with nk := m } n i R ω y).2 })

variable {E : Env} {k : FKey} {J : Nat} {g : G2} {n : Nat} {x : RunIn}
theorem act2_none (hr : g.s.runs[n]? = none) : act2 E k J g n x = .zero := by unfold act2; simp only [hr]
theorem act2_kb (hl : g.s.lin = []) (hn : g.s.nk ≠ J) {R ω t fx} (hr : g.s.runs[n]? = some (R, ω, t, fx)) (h1 : ¬ R.kind = .reshare) :
    act2 E k J g n x = (R.stepKB ω t (R.fresh ω (R.step ω t x).2) fx x).map (kp g (nk' g.s.nk R ω t fx x) n (Par.actor x) R ω) := by
  unfold act2 nk'
  simp only [hr, h1, if_false]
  split
  · rename_i o cs f e
    by_cases h2 : R.kind = .keygen
    · rw [if_pos h2, if_neg hn, if_pos ⟨h2, rfl, _, _, _, e⟩]; rfl
    · rw [if_neg h2, if_neg (by rw [hl]; exact List.not_mem_nil), if_neg fun c => h2 c.1]; rfl
  · rename_i c
    rw [if_neg fun ⟨_, a, _, _, _, e⟩ => c _ _ _ e a]; rfl
theorem act2_E (hl : g.s.lin = []) (hn : g.s.nk ≠ J) {R ω t fx} (hr : g.s.runs[n]? = some (R, ω, t, fx)) (G) :
    (act2 E k J g n x).E G = (stepD R ω t fx x).E fun y => G (kp g (nk' g.s.nk R ω t fx x) n (Par.actor x) R ω y) := by
  unfold stepD
  by_cases h1 : R.kind = .reshare
  · unfold act2 nk'
    simp only [hr, h1, if_true, E_map, reduceCtorEq, false_and, if_false]; rfl
  · rw [act2_kb hl hn hr h1, if_neg h1, E_map]

def addMv (δ : Sec) (e : RS) : RS := (e.1, e.2.1, e.2.2.1, e.2.2.2.map fun x => { x with mv := x.mv.add δ })
noncomputable def φ (m : Nat) (C : List Id) (δ : Sec) (P : Id → Prop) (g : G2) : G2 :=
  { g with s := { g.s with
      runs := g.s.runs.modify m (addMv δ)
      v := { g.s.v with out := fun n i => if n = m ∧ P i then (g.s.v.out n i).add (δ.at C i) else g.s.v.out n i } } }
def Pd (h : VH) (m : Nat) (i : Id) : Prop := ∃ cs, h.Passed m i cs

variable {m : Nat} {C : List Id} {δ : Sec} {P : Id → Prop} {h : VH} {q : VQ}
theorem runs_ne (e : n ≠ m) : (φ m C δ P g).s.runs[n]? = g.s.runs[n]? := by
  show (List.modify _ _ _)[n]? = _
  rw [List.getElem?_modify_ne _ _ (Ne.symm e)]
theorem runs_eq {r} (e : g.s.runs[m]? = some r) : (φ m C δ P g).s.runs[m]? = some (addMv δ r) := by
  show (List.modify _ _ _)[m]? = _
  rw [List.getElem?_modify_eq, e]; rfl
theorem set_modify (l : List RS) (f : RS → RS) (r : RS) (e : n ≠ m) : (l.modify m f).set n r = (l.set n r).modify m f := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_set, List.getElem?_modify, List.length_modify]
  by_cases a : n = i <;> by_cases b : m = i <;> simp [a, b] <;> first | omega | (split <;> simp)
theorem set_modify_self (l : List RS) (f : RS → RS) (r : RS) : (l.modify m f).set m (f r) = (l.set m r).modify m f := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_set, List.getElem?_modify, List.length_modify]
  by_cases b : m = i <;> simp [b]
theorem secAt_ne (e : n ≠ m) : secAt (φ m C δ P g) n = secAt g n := by unfold secAt; rw [runs_ne e]
theorem add_assoc' (a b c : Sec) : a.add (b.add c) = (a.add b).add c :=
  Tr.Sec.ext' (fun _ => by simp only [Sec.add]; grind) fun _ => by simp only [Sec.add]; grind
theorem secAt_eq {a} (e : secAt g m = some a) : secAt (φ m C δ P g) m = some (a.add δ) := by
  unfold secAt at *
  split at e
  · rename_i hr; rw [runs_eq hr]; cases e; simp only [addMv, Option.map_some, add_assoc']
  · cases e
theorem pd_of {a : VA} (c : ∀ i y o cs f, q = .reply m i y → a ≠ .out (.pass o cs f)) : Pd ((q, a) :: h) m = Pd h m :=
  funext fun _ => propext ⟨fun ⟨cs, p⟩ => ⟨cs, (passed_cons.1 p).resolve_left fun ⟨_, _, _, e, e'⟩ => c _ _ _ _ _ e e'⟩,
    fun ⟨cs, p⟩ => ⟨cs, passed_cons.2 (.inr p)⟩⟩
theorem pd_pass {i y o cs f} : Pd ((.reply m i y, .out (.pass o cs f)) :: h) m = fun j => j = i ∨ Pd h m j :=
  funext fun j => propext ⟨fun ⟨_, p⟩ => (passed_cons.1 p).elim (fun ⟨_, _, _, e, _⟩ => by cases e; exact .inl rfl) fun p => .inr ⟨_, p⟩,
    fun c => c.elim (fun e => ⟨cs, passed_cons.2 (.inl ⟨y, o, f, by rw [e], rfl⟩)⟩) fun ⟨cs, p⟩ => ⟨cs, passed_cons.2 (.inr p)⟩⟩

theorem kp_pass (N : Nat) (i : Id) (R ω t') (o : Sec) (cs f) (z : Fix) :
    kp (φ m C δ P g) N m i R ω (.pass (o.add (δ.at C i)) cs f, t', some { z with mv := z.mv.add δ }) =
      ((kp g N m i R ω (.pass o cs f, t', some z)).1, φ m C δ (fun j => j = i ∨ P j) (kp g N m i R ω (.pass o cs f, t', some z)).2) := by
  simp only [kp, keep, φ]
  rw [← set_modify_self]
  congr 4
  funext n j
  by_cases c : n = m ∧ j = i
  · obtain ⟨rfl, rfl⟩ := c; simp
  · rw [upd2_ne _ _ c, upd2_ne _ _ c]
    by_cases d : n = m
    · have : ¬ j = i := fun e => c ⟨d, e⟩
      simp [d, this]
    · simp [d]
theorem moved_add (R : Par) (ω t) (z : Fix) (i : Id) : (R.outAt ω t z.cs i).add ((z.mv.add δ).at R.cOld i) =
    ((R.outAt ω t z.cs i).add (z.mv.at R.cOld i)).add (δ.at R.cOld i) :=
  Tr.Sec.ext' (fun _ => by simp only [Sec.add, Sec.at]; grind) fun _ => by simp only [Sec.add, Sec.at]; grind

theorem act_comm (hl : g.s.lin = []) (hn : g.s.nk ≠ J) {R ω t z} (hr : g.s.runs[m]? = some (R, ω, t, some z))
    (hk : R.kind = .keygen) (h1 : ∀ n' i y, q = .reply n' i y → n' = n ∧ x = .reply i y) (h2 : ∀ i y, x = .reply i y → q = .reply n i y)
    (G : VA × G2 → Rat) : (act2 E k J (φ m R.cOld δ (Pd h m) g) n x).E G =
      (act2 E k J g n x).E fun r => G (r.1, φ m R.cOld δ (Pd ((q, r.1) :: h) m) r.2) := by
  by_cases e : n = m
  · subst e
    have nr : ¬ R.kind = .reshare := by rw [hk]; exact nofun
    rw [act2_E (g := φ _ _ _ _ g) hl hn (runs_eq hr), act2_E hl hn hr]
    simp only [Option.map_some, stepD, if_neg nr, nk', reduceCtorEq, false_and, and_false, if_false]
    unfold Par.stepKB
    dsimp only
    cases hs : (R.step ω t x).1 with
    | pass o cs f =>
      obtain ⟨i, y, _, rfl, _⟩ := step_pass hs
      rw [h2 i y rfl]
      dsimp only
      split
      · rw [E_pure, E_pure]
        unfold Par.moved
        dsimp only [Par.actor]
        rw [add_priv hk, add_priv hk, moved_add, kp_pass]
        exact congrArg (fun p => G (_, φ _ _ _ p _)) pd_pass.symm
      · rw [E_zero_dist, E_zero_dist]
    | _ =>
      dsimp only
      rw [E_pure, E_pure, pd_of fun _ _ _ _ _ _ e => by cases e]
      simp only [kp, keep, φ]
      rw [← set_modify_self]; rfl
  · cases hr' : g.s.runs[n]? with
    | none => rw [act2_none hr', act2_none ((runs_ne e).trans hr'), E_zero_dist, E_zero_dist]
    | some r =>
      obtain ⟨R', ω', t', fx⟩ := r
      rw [act2_E (g := φ _ _ _ _ g) hl hn ((runs_ne e).trans hr'), act2_E hl hn hr']
      refine E_congr _ fun y => ?_
      rw [pd_of fun i y _ _ _ c _ => e (h1 _ _ _ c).1.symm]
      obtain ⟨o, y⟩ := y
      cases o with
      | pass o cs f =>
        simp only [kp, keep, φ]
        rw [set_modify _ _ _ e]
        congr 5
        funext n' j
        by_cases c : n' = n ∧ j = Par.actor x
        · obtain ⟨rfl, rfl⟩ := c; simp [e]
        · rw [upd2_ne _ _ c, upd2_ne _ _ c]
      | _ => simp only [kp, keep, φ]; rw [set_modify _ _ _ e]

def OnSd (δ : Sec) : Prop := (∀ n, n < 4482 ∨ 4494 ≤ n → δ.p n = 0) ∧ ∀ n, δ.q n = 0
theorem shift_p (hδ : OnSd δ) (o : Sec) (i : Id) {n : Nat} (c : n < 4482 ∨ 4494 ≤ n) : (o.add (δ.at C i)).p n = o.p n := by
  simp only [Sec.add, Sec.at, hδ.1 n c]; grind
theorem shift_q (hδ : OnSd δ) (o : Sec) (i : Id) : (o.add (δ.at C i)).q = o.q := funext fun n => by
  simp only [Sec.add, Sec.at, hδ.2 n]; grind
theorem form_shift (hδ : OnSd δ) (o key : Sec) (i : Id) : (∀ ρ d, form E (o.add (δ.at C i)) key (.tz ρ d) = form E o key (.tz ρ d)) ∧
    ∀ V, form E (o.add (δ.at C i)) key (.tee V) = form E o key (.tee V) := by
  refine ⟨fun ρ d => ?_, fun V => ?_⟩
  · simp only [form, shift_q hδ]
  · have rv : ∀ l, rowV V (o.add (δ.at C i)).p l = rowV V o.p l := fun l =>
      MM.lsum_congr fun n hn => by rw [shift_p hδ o i (.inl (by have := List.mem_range.1 hn; omega))]
    have a : ∀ l, (o.add (δ.at C i)).p (4494 + l) = o.p (4494 + l) := fun l => shift_p hδ o i (.inr (by omega))
    simp only [form, shift_q hδ, rv, a]
    rw [Alg.tab_congr (g := fun n => (o.add (δ.at C i)).p (4480 + n)) fun n hn => shift_p hδ o i (.inl (by omega))]
theorem stored_shift (hδ : OnSd δ) (kd : Kind) (o : Sec) (i : Id) (d : Vec) : stored kd (o.add (δ.at C i)) d = stored kd o d := by
  have cv : conved (o.add (δ.at C i)) d = conved o d := funext fun n => by unfold conved; rw [shift_q hδ]
  unfold stored
  rw [cv, shift_q hδ, Alg.tab_congr (g := (o.add (δ.at C i)).p) fun n hn => shift_p hδ o i (.inl (by omega)),
    Alg.tab_congr (g := fun n => (o.add (δ.at C i)).p n + d.p.getD n 0) fun n hn => by rw [shift_p hδ o i (.inl (by omega))]]

theorem core_comm {cap : Caps} (hal : AllLegal E cap h) (hδ : OnSd δ) (hl : g.s.lin = []) (hd : g.s.disks = []) (hn : g.s.nk ≠ J) {R ω t z}
    (hr : g.s.runs[m]? = some (R, ω, t, some z)) (hp : h.pars[m]? = some R) (hk : R.kind = .keygen) (lg : Legal E h cap q)
    (ns : ¬ Seed q m) (τ : Tb) (G : VA × G2 → Tb → Rat) : ex (core2 E k J (φ m R.cOld δ (Pd h m) g) q) τ G =
      ex (core2 E k J g q) τ fun r τ' => G (r.1, φ m R.cOld δ (Pd ((q, r.1) :: h) m) r.2) τ' := by
  have same : (∀ n i y, q ≠ .reply n i y) → ∀ a, Pd ((q, a) :: h) m = Pd h m := fun c a => pd_of fun _ _ _ _ _ e => absurd e (c _ _ _)
  cases q with
  | hash b => simp only [core2, ex_map, same nofun]
  | forge n k' M σ => simp only [core2, ex_map, same nofun]
  | guess n p b => simp only [core2, ex_ret, same nofun]; rfl
  | new R' =>
    simp only [core2, ex_ofD, newRun, E_map, same nofun]
    refine E_congr _ fun ω' => ?_
    have lt := (List.getElem?_eq_some_iff.1 hr).1
    simp only [φ]
    rw [show g.s.runs.modify m (addMv δ) ++ [(R', ω', RunSt.init, none)] = (g.s.runs ++ [(R', ω', RunSt.init, none)]).modify m (addMv δ) from
      List.ext_getElem? fun i => by
        simp only [List.getElem?_append, List.getElem?_modify, List.length_modify]
        by_cases a : i < g.s.runs.length
        · simp [a]
        · have : ¬ m = i := by omega
          simp [a, this]]
  | join n i l kn src =>
    simp only [core2, ex_ofD]
    have e : (joinS g.s n i src).lin = [] := by unfold joinS; cases src <;> simp [hd, hl]
    exact act_comm (g := { g with s := joinS g.s n i src }) e hn hr hk (fun _ _ _ e => by cases e) (fun _ _ e => by cases e) _
  | reply n i y =>
    simp only [core2, ex_ofD]
    exact act_comm hl hn hr hk (fun _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) (fun _ _ e => by cases e; rfl) _
  | fin n i => simp only [core2, ex_ofD]; exact act_comm hl hn hr hk (fun _ _ _ e => by cases e) (fun _ _ e => by cases e) _
  | peek n i l kn => simp only [core2, ex_ofD]; exact act_comm hl hn hr hk (fun _ _ _ e => by cases e) (fun _ _ e => by cases e) _
  | store n i p k' d =>
    simp only [core2, ex_ret, same nofun]
    congr 2
    have r : ((φ m R.cOld δ (Pd h m) g).s.runs[n]?).map (·.1.cStore) = (g.s.runs[n]?).map (·.1.cStore) := by
      by_cases c : n = m
      · subst c; rw [runs_eq hr, hr]; rfl
      · rw [runs_ne c]
    have o : stored (g.s.v.kinds.getD n .batch) ((φ m R.cOld δ (Pd h m) g).s.v.out n i) d =
        stored (g.s.v.kinds.getD n .batch) (g.s.v.out n i) d := by
      show stored _ (ite _ _ _) d = _
      split
      · exact stored_shift hδ _ _ _ _
      · rfl
    unfold storeS
    rw [r]
    show G2.mk (SSt.mk (VSt.mk _ _ _ (E2E.upd _ _ (stored (g.s.v.kinds.getD n .batch) _ d))) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ = _
    rw [o]; rfl
  | encResp n i I y =>
    have nl : ∀ g' : G2, g'.s.lin = [] → n ∉ g'.s.lin := fun g' e => by rw [e]; exact List.not_mem_nil
    simp only [core2, ex_map, same nofun, (tout_off (nl g hl) i).1, (tout_off (nl g hl) i).2,
      (tout_off (nl (φ m R.cOld δ (Pd h m) g) hl) i).1, (tout_off (nl (φ m R.cOld δ (Pd h m) g) hl) i).2]
    have ne : n ≠ m := fun e => by
      subst e
      have no : ∀ {w v}, h.Formed n i w v → (∀ h' cs, LegalForm E h' R n i cs w → R.kind = .batch) → False := fun f b => by
        obtain ⟨h', R', cs, sf, e', _, lf⟩ := formed_facts hal f
        have e'' := pars_mono sf e'
        rw [hp] at e''; cases e''
        have := b _ _ lf
        rw [hk] at this; cases this
      cases y with
      | encResp => obtain ⟨_, _, _, _, _, f, -⟩ := lg.2.2.2; exact no f fun _ _ l => l.1
      | part => obtain ⟨-, -, -, _, f⟩ := lg.2.2.2; exact no f fun _ _ l => l.1
    have o : (φ m R.cOld δ (Pd h m) g).s.v.out n i = g.s.v.out n i := if_neg fun c => ne c.1
    rw [o]; rfl
  | form n i w =>
    simp only [core2, ex_ret, same nofun]
    have en : ∀ g' : G2, g'.s.lin = [] → g'.entry E k n i w = form E (g'.s.v.out n i) (g'.s.v.key n i).sec w := fun g' e =>
      entry_off (by rw [e]; exact List.not_mem_nil) i w
    rw [en g hl, en (φ _ _ _ _ g) hl]
    congr 3
    show form E (ite _ _ _) _ w = _
    split
    · rename_i c
      obtain ⟨R', cs, e, _, lf⟩ := lg.2.2.2
      rw [c.1, hp] at e; cases e
      have nb : ¬ R.kind = .batch := by rw [hk]; exact nofun
      cases w with
      | seed => exact absurd ⟨i, by rw [c.1]⟩ ns
      | tz ρ d => exact (form_shift hδ _ _ _).1 ρ d
      | tee V => exact (form_shift hδ _ _ _).2 V
      | psi => exact absurd lf.1.1 nb
      | _ => exact absurd lf.1 nb
    · rfl

end E2E.PC
