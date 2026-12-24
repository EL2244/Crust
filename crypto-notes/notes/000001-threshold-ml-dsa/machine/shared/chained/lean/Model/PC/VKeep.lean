import Model.PC.VInv
import Model.PB.BaseAct
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB E2E.PB.Tr
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK Par.step Par.stepKB
  Par.stepR keep Par.xkn Par.ykn Par.outAt Par.cand

variable {E : Env} {cap : Caps} {k : FKey} {h : VH} {g g1 g' : G2}

theorem firsts_len (hl : AllLegal E cap h) : (h.firsts .keygen).length ≤ cap.kg + 1 := by
  cases h with
  | nil => exact Nat.zero_le _
  | cons x h =>
    have a := hl.1.2.2.1
    by_cases c : ∀ n, passOf x = some n → (VH.pars h)[n]?.map (·.kind) = some Kind.keygen → n ∈ VH.firsts h .keygen
    · rw [firsts_cons_same hl.2 c]; omega
    · obtain ⟨n, c⟩ := Classical.not_forall.1 c
      obtain ⟨c1, c⟩ := Classical.not_imp.1 c
      obtain ⟨c2, c3⟩ := Classical.not_imp.1 c
      rw [firsts_cons_new hl.2 c1 c2 c3, List.length_append]
      exact Nat.succ_le_succ a
theorem lin_nil (hB : Base E cap k (cap.kg + 1) h g) : g.s.lin = [] ∧ g.s.disks = [] := by
  have a : ∀ n, n ∉ g.s.lin := fun n hn => by
    obtain ⟨n0, c, -⟩ := (hB.lin n).1 hn
    have := (List.getElem?_eq_some_iff.1 c).1
    have := firsts_len hB.legal
    omega
  exact ⟨List.eq_nil_iff_forall_not_mem.2 a, List.eq_nil_iff_forall_not_mem.2 fun p hp =>
    let ⟨m, _, _, _, _, c⟩ := (hB.disks p).1 hp; a m c⟩

theorem val_act (hB : Base E cap k (cap.kg + 1) h g) (hV : Val h g1) {q} {n : Nat} {x} (A : Acts g g1 q n x)
    (nk : g1.s.nk ≤ cap.kg) (nl : g1.s.lin = []) {a} (s : (act2 E k (cap.kg + 1) g1 n x).Supp (a, g')) :
    Val ((q, a) :: h) g' := by
  unfold act2 at s
  split at s
  · exact (supp_zero s).elim
  rename_i R ω t fx r
  dsimp only at s
  split at s
  · rename_i c
    obtain ⟨y, sy, e⟩ := supp_map s
    cases e
    exact val_r hB hV A r c sy
  rename_i nr
  split at s
  · split at s
    · split at s
      · omega
      · obtain ⟨y, sy, e⟩ := supp_map s
        cases e
        exact val_kb hB hV A r nr _ sy rfl rfl
    · split at s
      · rename_i c; rw [nl] at c; cases c
      · obtain ⟨y, sy, e⟩ := supp_map s
        cases e
        exact val_kb hB hV A r nr _ sy rfl rfl
  · obtain ⟨y, sy, e⟩ := supp_map s
    cases e
    exact val_kb hB hV A r nr _ sy rfl rfl

theorem val_same (hV : Val h g) {q a} (nq : ∀ m i y, q ≠ .reply m i y) (e4 : g'.s.v.out = g.s.v.out)
    (run : ∀ (m : Nat) R ω t fx, g'.s.runs[m]? = some (R, ω, t, fx) → g.s.runs[m]? = some (R, ω, t, fx) ∨
      (fx = none ∧ ∀ i cs, ¬ h.Passed m i cs)) : Val ((q, a) :: h) g' := by
  have ps : ∀ {m i cs}, VH.Passed ((q, a) :: h) m i cs → h.Passed m i cs := fun p =>
    (passed_cons.1 p).resolve_left fun ⟨_, _, _, e, _⟩ => nq _ _ _ e
  refine ⟨fun m R ω t x r => ?_, fun m R ω t fx r c i cs p => ?_⟩
  · rcases run m R ω t _ r with r | ⟨e, -⟩
    · obtain ⟨b1, b2⟩ := hV.kb m R ω t x r
      exact ⟨fun i cs p => by rw [e4]; exact b1 i cs (ps p), b2⟩
    · cases e
  · rcases run m R ω t _ r with r | ⟨-, e⟩
    · rw [e4]; exact hV.rs m R ω t fx r c i cs (ps p)
    · exact absurd (ps p) (e i cs)

theorem val_step (hB : Base E cap k (cap.kg + 1) h g) (hV : Val h g) {q τ y} (L : Legal E h cap q)
    (s : ((core2 E k (cap.kg + 1) g q).run lz τ).Supp y) : Val ((q, y.1.1) :: h) y.1.2 := by
  have same : ∀ a, (∀ m i y, q ≠ .reply m i y) → Val ((q, a) :: h) g :=
    fun a a1 => val_same hV a1 rfl fun _ _ _ _ _ r => .inl r
  have nk : g.s.nk ≤ cap.kg := hB.nk ▸ L.2.2.1
  obtain ⟨nl, nd⟩ := lin_nil hB
  cases q with
  | hash x => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact same _ nofun
  | forge n k' M σ => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact same _ nofun
  | encResp n i I l c => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact same _ nofun
  | guess n p x => rw [supp_ret s]; exact same _ nofun
  | form n i w => rw [supp_ret s]; exact same _ nofun
  | new R =>
    obtain ⟨z, sz, e⟩ := supp_map (supp_ofD s).1
    obtain ⟨ω, -, rfl⟩ := supp_map sz
    rw [e]
    refine val_same hV nofun rfl fun m R1 ω1 t fx r => ?_
    by_cases c : m < g.s.runs.length
    · exact .inl (by rw [← r]; exact (List.getElem?_append_left c).symm)
    · refine .inr ⟨?_, fun i cs p => c ?_⟩
      · dsimp only at r
        rw [List.getElem?_append_right (by omega)] at r
        cases e : m - g.s.runs.length with
        | zero => rw [e] at r; cases r; rfl
        | succ u => rw [e] at r; cases r
      · have := hB.passRun m i cs p
        rwa [← hB.pars, List.length_map] at this
  | store n i p k' d => rw [supp_ret s]; exact val_same hV nofun rfl fun _ _ _ _ _ r => .inl r
  | join n i l kn src =>
    have A : Acts g { g with s := joinS g.s n i src } (.join n i l kn src) n (.join i ⟨l, kn, loadKey g.s src⟩) :=
      ⟨rfl, nofun, nofun⟩
    refine val_act hB (g1 := { g with s := joinS g.s n i src }) ⟨hV.kb, hV.rs⟩ A nk ?_ (supp_ofD s).1
    unfold joinS; dsimp only
    rw [nd, if_neg (by cases src <;> simp), nl]
  | reply n i x =>
    have A : Acts g g (.reply n i x) n (.reply i x) := ⟨rfl, fun _ _ e => by cases e; exact ⟨rfl, rfl⟩, nofun⟩
    exact val_act hB hV A nk nl (supp_ofD s).1
  | fin n i =>
    have A : Acts g g (.fin n i) n (.fin i) := ⟨rfl, nofun, nofun⟩
    exact val_act hB hV A nk nl (supp_ofD s).1
  | peek n i l kn =>
    have A : Acts g g (.peek n i l kn) n (.peek i ⟨l, kn, .nil⟩) := ⟨rfl, nofun, nofun⟩
    exact val_act hB hV A nk nl (supp_ofD s).1

theorem secAt_some {n : Nat} {a} (e : secAt g n = some a) : ∃ R ω t x, g.s.runs[n]? = some (R, ω, t, some x) ∧ a = secF R ω t x := by
  unfold secAt at e
  split at e
  · rename_i R ω t x r; cases e; exact ⟨R, ω, t, x, r, rfl⟩
  · cases e
theorem secAt_of {n : Nat} {R ω t x} (r : g.s.runs[n]? = some (R, ω, t, some x)) : secAt g n = some (secF R ω t x) := by
  unfold secAt; rw [r]; rfl

theorem sec_act {j} (hB : Base E cap k j h g) (e0 : g1.s.runs = g.s.runs) {n : Nat} {x} {y : VA × G2}
    (s : (act2 E k j g1 n x).Supp y) {m a} (c : secAt g m = some a) : secAt y.2 m = some a := by
  obtain ⟨R', ω', t', z, r', rfl⟩ := secAt_some c
  obtain ⟨R, ω, t, fx, r⟩ := act2_run s
  obtain ⟨t1, fx1, pc, A⟩ := act2_res r (hB.eng n R ω t fx (e0 ▸ r)) s
  by_cases e : m = n
  · subst e
    rw [e0, r'] at r; cases r
    have nr : R'.kind ≠ .reshare := fun c => by cases (hB.fix m R' ω' t' _ r').1 c
    obtain ⟨i0, cs0, p0⟩ := ((hB.fix m R' ω' t' _ r').2.1 nr).1 rfl
    have f1 : fx1 = some z := by
      cases hp : pc with
      | none => exact (A.nopass hp).2.2
      | some cs =>
        rcases (A.pass cs hp).2 with ⟨c, -⟩ | ⟨-, c | c, -⟩
        · exact absurd c nr
        · exact c
        · cases c
    subst f1
    rw [secAt_of (R := R') (ω := ω') (t := t1) (x := z)
      (by rw [A.runs, List.getElem?_set_self (by rw [e0]; exact (List.getElem?_eq_some_iff.1 r').1)])]
    unfold secF
    rw [secOf_congr fun i hi => outAt_congr z.cs (t := t') (t' := t1) ?_ ?_ fun p => ?_]
    · obtain ⟨a1, -⟩ := passed_all hB r' p0 i (hon_S_places hi)
      refine viewAt_join ?_
      rcases A.trans.join with ⟨c, -⟩ | ⟨i', J, -, -, -, c1, c2⟩
      · rw [c]
      · rw [c2, PB.upd_ne _ _ fun c => by rw [c, c1] at a1; cases a1]
    · obtain ⟨-, a2⟩ := passed_all hB r' p0 i (hon_S_places hi)
      rcases A.trans.tr i with c | ⟨y0, -, -, c⟩
      · rw [c]
      · rw [c]; cases e : t'.tr i with
        | nil => exact absurd e a2
        | cons b l => rfl
    · have a2 := passed_full hB r' p0 i (hon_S_places hi) p
      rcases A.trans.tr i with c | ⟨y0, -, -, c⟩
      · rw [c]
      · rw [c, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · exact secAt_of (by rw [A.runs, List.getElem?_set_ne (Ne.symm e), e0, r'])

theorem sec_step {j} (hB : Base E cap k j h g) {q τ y} (s : ((core2 E k j g q).run lz τ).Supp y) {m a}
    (c : secAt g m = some a) : secAt y.1.2 m = some a := by
  cases q with
  | hash x => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact c
  | forge n k' M σ => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact c
  | encResp n i I l c' => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact c
  | guess n p x => rw [supp_ret s]; exact c
  | form n i w => rw [supp_ret s]; exact c
  | store n i p k' d => rw [supp_ret s]; exact c
  | new R =>
    obtain ⟨z, sz, e⟩ := supp_map (supp_ofD s).1
    obtain ⟨ω, -, rfl⟩ := supp_map sz
    obtain ⟨R', ω', t', z, r', rfl⟩ := secAt_some c
    rw [e]
    exact secAt_of (by
      show (g.s.runs ++ _)[m]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 r').1, r'])
  | join n i l kn src => exact sec_act hB (g1 := { g with s := joinS g.s n i src }) rfl (supp_ofD s).1 c
  | reply n i x => exact sec_act hB rfl (supp_ofD s).1 c
  | fin n i => exact sec_act hB rfl (supp_ofD s).1 c
  | peek n i l kn => exact sec_act hB rfl (supp_ofD s).1 c

end E2E.PC
