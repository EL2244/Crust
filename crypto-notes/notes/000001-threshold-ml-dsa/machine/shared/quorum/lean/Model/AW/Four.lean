import Model.AW.Stmt
import Model.PW.Base
import Model.PW.Forms
import Model.PF2.BlkCodes
/-! Kits and late coins may be drawn when they are read. -/
namespace E2E.AW.Fo
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT draws unifNat batchDraw baseLaw bases pickSeed picks back selO kitDraw unifP prodF phNo HBat.v HBat.bit

def put (B : HBat) (x : Base) : HBat := { glue B x with lt := B.lt }
def comp (s : S3) (β : Nat → Base) : S3 := ({ s.1 with bats := s.1.bats.mapIdx fun b B => put B (β b) }, s.2)
theorem comp_get (s : S3) (β b) : (comp s β).1.bats[b]? = (s.1.bats[b]?).map (put · (β b)) := List.getElem?_mapIdx
theorem comp_K (s : S3) (β) : (comp s β).1.bats.map (·.K) = s.1.bats.map (·.K) :=
  List.ext_getElem? fun i => by simp only [List.getElem?_map, comp_get, Option.map_map]; rfl
theorem comp_rows (s : S3) (β b I) : ((comp s β).1.at b I).bind (·.2.1.rows) = (s.1.at b I).bind (·.2.1.rows) := by
  simp only [St3.at, comp_get]
  cases s.1.bats[b]? with
  | none => rfl
  | some B => simp only [Option.map_some, Option.bind_some, Option.bind_map]; rfl
structure Inv (n : Nat) (s : S3) : Prop where
  len : s.1.bats.length ≤ ((s.1.bats.map (·.K)).map (· / 4)).sum
  cap : s.1.bats.length ≤ n
  shape : ∀ φ ∈ s.1.phs, Shape φ.I
/-- φ and χ change only what has been read. -/
structure Keep (l : List P3) (φ : (Nat → Base) → Nat → Base) (χ : Kap → Kap) : Prop where
  nonceKit : ∀ β b t, (∀ p ∈ l, p.b = b → t ∉ p.ts) → (φ β b).1 t = (β b).1 t
  ex : ∀ β b m, (∀ p ∈ l, p.b = b → phNo p.I ≠ m / 8192) → (φ β b).2.1 m = (β b).2.1 m
  key : ∀ κ b x, (∀ p ∈ l, p.b = b → phNo p.I ≠ x) → χ κ (b, x) = κ (b, x)
noncomputable def mixed (ts : List Nat) (p : Nat) (y : Nat → Nat) (er : Er) (x : Base) : Base :=
  (fun t => if t ∈ ts then er.getD (ts.idxOf t) kit0 else x.1 t,
   fun m => if m / 8192 = p ∧ 0 ≤ m % 8192 ∧ m % 8192 < 0 + 10 then y (m % 8192 - 0) else x.2.1 m, x.2.2)
theorem mixed_law {ts : List Nat} (h : ∀ t ∈ ts, t < 128) {p : Nat} (hp : p < 32) (g : Base → Rat) : baseLaw.E g =
    (draws unifP 0 10).E fun y => (iid kitDraw ts.length).E fun er => baseLaw.E fun x => g (mixed ts p y er x) := by
  simp only [E_base, mixed]
  rw [← mix_er ts h, E_comm, E_comm (draws unifP 0 10)]
  refine E_congr _ fun er => ?_
  rw [E_comm (draws unifP 0 10)]
  refine E_congr _ fun a => ?_
  rw [← mix_slice p 0 10 hp (by omega), E_comm]
theorem rows_put (k : FKey) (B : HBat) (x : Base) (I : List Nat) {ts : List Nat} (er : Er) {cs : Ch} (h : cs.length = 2 * ts.length) :
    rowsOf k (put B x) I ts er cs = rowsOf k B I ts er cs := by
  unfold rowsOf withKits
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  have l : y.2 / 2 < ts.length := by have := List.snd_lt_of_mem_zipIdx hy; omega
  have a := Fm.vb_congr (k := k) (B := { B with d := { B.d with nonceKit := setKit B.d.nonceKit ts er } })
    (B' := { put B x with d := { (put B x).d with nonceKit := setKit (put B x).d.nonceKit ts er } })
    (a := (nonces I).getD (y.2 / 2) 0) (t := 2 * ts.getD (y.2 / 2) 0 + y.2 % 2) (t' := 2 * ts.getD (y.2 / 2) 0 + y.2 % 2) y.1 rfl
    (by rw [show (2 * ts.getD (y.2 / 2) 0 + y.2 % 2) / 2 = ts.getD (y.2 / 2) 0 by omega]
        simp only [setKit, if_pos (Fm.getD_mem l)]) rfl
  have z : ∀ a c, (put B x).z k a c = B.z k a c := fun a c => by
    unfold HBat.z; rw [show (put B x).yb = B.yb from rfl]
  simp only [Function.comp_def, a.1, a.2, z]
theorem map_idx {ts : List Nat} (n : ts.Nodup) {er : Er} (l : er.length = ts.length) : ts.map (fun t => er.getD (ts.idxOf t) kit0) = er :=
  List.ext_getElem (by rw [List.length_map, l]) fun i h1 h2 => by
    rw [List.getElem_map, n.idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat}
def Step (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat) (q : Q2) : Prop := ∀ (s : S3) φ χ, Inv n s → Keep s.1.phs φ χ →
  ∀ (f : A2 × S3 → Rat) (g : (A2 × S3) × Kap → Rat), (∀ r, 0 ≤ g r) →
    (∀ a t φ' χ', Inv n t → Keep t.1.phs φ' χ' → (bases n).E (fun β => f (a, comp t (φ' β))) ≤ (pool n).keys.E fun κ => g ((a, t), χ' κ)) →
    (bases n).E (fun β => (under O (fun3e E k n (comp s (φ β)) q)).E f) ≤ (pool n).keys.E fun κ => ((fun3 E k n s q).run (stR n O) (χ κ)).E g
theorem via_fail {Q A τ α : Type} (impl : τ → Q → Prog Bytes Y (A × τ)) (t : τ) (g : α × τ → Rat) :
    (under O ((Prog.fail : Prog Q A α).via impl t)).E g = 0 := by rw [under_via, E_run_fail]
theorem step_hash (x) : Step O E k n (.hash x) := fun s φ χ i h f g _ e => by
  simp only [fun3, E_run_map, run_liftP]
  simp only [fun3e, fun3, askH, liftP, Prog.map, Prog.bind, via, under_ask, under_ret]
  exact e _ s φ χ i h
theorem step_kg (q) : Step O E k n (.kg q) := fun s φ χ i h f g _ e => by
  simp only [fun3e, fun3, via, under_map, under_coin, under_ret, run, E_bind, E_pure]
  rw [E_comm (pool n).keys]
  exact Rat.le_trans (le_of_eq' (E_comm _ (k.kr E s.2.1 q) _)) (E_mono _ fun r => e _ (s.1, r.2, s.2.2) φ χ ⟨i.len, i.cap, i.shape⟩ h)
theorem step_chalIx (b I) : Step O E k n (.chalIx b I) := fun s φ χ i h f g g0 e => by
  simp only [fun3e, fun3, St3.chalIx, comp_rows]
  cases (s.1.at b I).bind (·.2.1.rows) with
  | none => simp only [Option.map_none, under_map, via_fail, E_run_fail, E_zero]; exact Rat.le_refl
  | some r => simp only [Option.map_some, under_map, via, under_ret, run, E_pure]; exact e _ s φ χ i h
theorem step_key (b I j) : Step O E k n (.key b I j) := fun s φ χ i h f g g0 e => by
  simp only [fun3e, fun3, St3.key, comp_rows]
  cases (s.1.at b I).bind (·.2.1.rows) with
  | none => simp only [Option.bind_none, under_map, via_fail, E_run_fail, E_zero]; exact Rat.le_refl
  | some r =>
    by_cases c : firstChalIx (r.map (·.2.1)) = some j
    · simp only [Option.bind_some, if_pos c, under_map, via, under_ret, run, E_pure]
      exact e _ ({ s.1 with ret := (back I j).map (b, ·) ++ s.1.ret }, s.2) φ χ ⟨i.len, i.cap, i.shape⟩ h
    · simp only [Option.bind_some, if_neg c, under_map, via_fail, E_run_fail, E_zero]; exact Rat.le_refl
theorem step_sample (d K H xk) : Step O E k n (.sample d K H xk) := fun s φ χ i h f g g0 e => by
  have v : ∀ β, (comp s β).2 = s.2 := fun _ => rfl
  simp only [fun3e, fun3, comp_K, v]
  by_cases c : SampleOk n d K s.2.1 H (s.1.bats.map (·.K))
  · simp only [if_neg (not_not_intro c), via, under_map, under_coin, under_ret, run, E_bind, E_pure]
    have kk : K = 32 := c.2.2.1
    have c6 := c.2.2.2.2.2.2
    have l := i.len
    have lt : s.1.bats.length < n := by omega
    let F : S3 → HBat → Rat := fun t B => f (.drawn B.d.sh (wsOf E k B), { t.1 with bats := t.1.bats ++ [{ B with lt := fun _ => 0 }] }, s.2)
    have a := fun t => sample_law d K H xk (F t)
    have a' : ∀ t y lt, F t ⟨d, K, H, xk, y, lt⟩ = F t ⟨d, K, H, xk, y, fun _ => 0⟩ := fun _ _ _ => rfl
    simp only [fun t y => funext (a' t y), PF.E_one PF.unifT_mass] at a
    refine Rat.le_trans (le_of_eq' ((E_congr _ fun β => a (comp s (φ β))).trans (E_comm ..))) ?_
    rw [E_comm (pool n).keys]
    refine E_mono _ fun y => ?_
    rw [bases_res lt]
    refine E_le_const _ (E_nonneg _ fun _ => g0 _) fun x0 _ => Rat.le_trans (le_of_eq' ?_)
      (e _ _ (fun β => setAt (φ (setAt β s.1.bats.length x0)) s.1.bats.length (β s.1.bats.length)) χ ⟨?_, ?_, i.shape⟩
        ⟨fun β b t p => ?_, fun β b t p => ?_, h.key⟩)
    · refine Eq.trans (E_comm ..) (Eq.trans ?_ (bases_res lt _).symm)
      refine E_congr _ fun x => E_congr _ fun β => congrArg f (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [setAt_setAt, setAt_self]
      refine congrArg (fun l => St3.mk l s.1.phs s.1.ret) ?_
      show List.mapIdx _ _ ++ [_] = List.mapIdx _ (s.1.bats ++ [_])
      rw [List.mapIdx_append]
      simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add, setAt_self]
      refine congr (congrArg _ (List.ext_getElem? fun j => ?_)) rfl
      rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
      cases hb : s.1.bats[j]? with
      | none => rfl
      | some B => simp only [Option.map_some, setAt_ne _ _ (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 hb).1)]
    · simp only [List.length_append, List.map_append, List.sum_append, List.length_cons, List.length_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · by_cases q : b = s.1.bats.length
      · rw [q, setAt_self]
      · rw [setAt_ne _ _ q, h.nonceKit _ b t p, setAt_ne _ _ q]
    · by_cases q : b = s.1.bats.length
      · rw [q, setAt_self]
      · rw [setAt_ne _ _ q, h.ex _ b t p, setAt_ne _ _ q]
  · simp only [if_pos c, under_map, via_fail, E_run_fail, E_zero]; exact Rat.le_refl
theorem step_psi (b I M kn ts) : Step O E k n (.psi b I M kn ts) := fun s φ χ i h f g g0 e => by
  have v : ∀ β, (comp s β).2 = s.2 ∧ (comp s β).1.phs = s.1.phs ∧ (comp s β).1.ret = s.1.ret := fun _ => ⟨rfl, rfl, rfl⟩
  have w : ∀ (B : HBat) x, (put B x).K = B.K ∧ (put B x).w E k = B.w E k ∧ (put B x).d.ex = x.2.1 := fun _ _ => ⟨rfl, rfl, rfl⟩
  simp only [fun3e, fun3, comp_get, v]
  cases hB : s.1.bats[b]? with
  | none => simp only [Option.map_none, under_fail, E_run_fail, E_zero]; exact Rat.le_refl
  | some B =>
  cases s.2.1.e with
  | none => simp only [Option.map_some, under_fail, E_run_fail, E_zero]; exact Rat.le_refl
  | some sh =>
  simp only [Option.map_some, w]
  by_cases c : PsiOk B.K b I ts (s.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.ret
  · have lt : b < n := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hB).1 i.cap
    have p32 := c.1.2.2.2.2.1
    have n3 : (nonces I).length ≤ 3 := by have := c.1.2.2.1; simp only [nonces, List.length_map, List.length_dropLast]; omega
    have t80 := c.2.2.2.2.2.1
    have np : ∀ p ∈ s.1.phs, p.b = b → phNo p.I ≠ phNo I := fun p m q z =>
      Bk.psi_unused c (Bk.shape_last c.1) ⟨p, m, q, Bk.last_eq (i.shape p m) c.1 z ▸ Bk.shape_last (i.shape p m)⟩
    have nt : ∀ t ∈ ts, ∀ p ∈ s.1.phs, p.b = b → t ∉ p.ts := fun t m p m' q => (c.2.2.2.2.2.2.1 _ (List.mem_map_of_mem m') q).2 t m
    simp only [if_neg (not_not_intro c), run_open (mem_none lt p32), h.key _ b _ np, run, E_bind, E_run_map, run_liftP, under_map, under_bind, muProg,
      askH, under_ask, under_ret, under_picks, under_pickSeed]
    rw [lift_mix (mixed ts (phNo I)) (mixed_law (fun t m => by have := t80 t m; unfold nKit at this; omega) p32) lt]
    unfold Pool.keys
    rw [resample (d := (pool n).law) key_massK _ (mem_none lt p32)]
    refine Rat.le_trans (E_mono _ fun y => ?_) (le_of_eq' (E_map (fun x : Nat → Nat => tab 10 fun e => (x e : FP)) (draws unifP 0 10) _).symm)
    rw [E_comm (prodF ..)]
    refine E_mono_supp fun er her => ?_
    have e1 : ∀ β, (tab 10 fun e => (((φ (setAt β b (mixed ts (phNo I) y er (β b))) b).2.1 (8192 * phNo I + e) : Nat) : FP)) =
        tab 10 fun e => (y e : FP) := fun β => PB.Alg.tab_congr fun j hj => by
      rw [h.ex _ b _ (by rwa [show (8192 * phNo I + j) / 8192 = phNo I by omega]), setAt_self]
      simp only [mixed]
      rw [if_pos (by omega), show (8192 * phNo I + j) % 8192 - 0 = j by omega]
    have e2 : ∀ β, ts.map (put B (φ (setAt β b (mixed ts (phNo I) y er (β b))) b)).d.nonceKit = er := fun β =>
      (List.map_congr_left fun t m => by
        simp only [put, glue, if_pos (t80 t m)]
        rw [h.nonceKit _ b t (nt t m), setAt_self]; exact if_pos m).trans (map_idx c.2.2.2.2.1 (iid_supp her).1)
    have e3 : ∀ ψ, ((pool n).pts (b, phNo I) ψ).map O = tab 3 fun j => O (gPt ψ j) := fun ψ => by simp only [pool, tab, List.map_map]; rfl
    simp only [e1, e2, e3, setAt_self]
    rw [zip_tab _ (by rwa [List.length_map]) _ (selO O E _ _)]
    generalize ho : List.map _ (List.zipIdx _) = o
    have lo : o.length = ts.length := by rw [← ho, List.length_map, List.length_zipIdx, List.length_map, c.2.2.2.1]
    have e4 : ∀ x, (o.mapM id).map (fun cs => rowsOf k (put B x) I ts er (flatP cs)) = (o.mapM id).map fun cs => rowsOf k B I ts er (flatP cs) :=
      fun x => by
        cases q : o.mapM id with
        | none => rfl
        | some cs => exact congrArg some (rows_put k B x I er (by rw [flatP_len, mapM_len o q, lo]))
    simp only [e4]
    have new : ∀ r, (⟨b, I, ts, r⟩ : P3) ∈ s.1.phs ++ [⟨b, I, ts, r⟩] := fun _ => List.mem_append_right _ List.mem_cons_self
    refine e _ ({ s.1 with phs := s.1.phs ++ [⟨b, I, ts, _⟩] }, s.2.1, M :: s.2.2) (fun β => φ (setAt β b (mixed ts (phNo I) y er (β b))))
      (fun κ => χ (setAt κ (b, phNo I) _)) ⟨i.len, i.cap, fun p m => (List.mem_append.1 m).elim (i.shape p) fun q => List.mem_singleton.1 q ▸ c.1⟩
      ⟨fun β b' t p => ?_, fun β b' t p => ?_, fun κ b' t p => ?_⟩
    · rw [h.nonceKit _ b' t fun x m => p x (List.mem_append_left _ m)]
      by_cases q : b' = b
      · subst q; rw [setAt_self]; exact if_neg (p _ (new _) rfl)
      · rw [setAt_ne _ _ q]
    · rw [h.ex _ b' t fun x m => p x (List.mem_append_left _ m)]
      by_cases q : b' = b
      · subst q; rw [setAt_self]; exact if_neg fun z => p _ (new _) rfl z.1.symm
      · rw [setAt_ne _ _ q]
    · rw [h.key _ b' t fun x m => p x (List.mem_append_left _ m)]
      exact setAt_ne _ _ fun z => p _ (new _) (congrArg Prod.fst z).symm (congrArg Prod.snd z).symm
  · simp only [if_pos c, under_fail, E_run_fail, E_zero]; exact Rat.le_refl
attribute [local irreducible] fun3e fun3
theorem main {α : Type} (G : α → KSt × List Bytes → Rat) (G0 : ∀ a m, 0 ≤ G a m) (A : Prog Q2 A2 α) : ∀ (s : S3) φ χ, Inv n s → Keep s.1.phs φ χ →
    (bases n).E (fun β => (under O (A.via (fun3e E k n) (comp s (φ β)))).E fun r => G r.1 r.2.2) ≤
      (pool n).keys.E fun κ => ((A.via (fun3 E k n) s).run (stR n O) (χ κ)).E fun r => G r.1.1 r.1.2.2 := by
  induction A with
  | ret a =>
    intro s φ χ _ _
    simp only [via, under_ret, run, E_pure, comp, PF.E_one (keys_mass n), PF.E_one (bases_mass n)]; exact Rat.le_refl
  | coin d c ih =>
    intro s φ χ i h
    simp only [via, under_coin, run, E_bind]
    rw [E_comm, E_comm (pool n).keys]; exact E_mono _ fun x => ih x s φ χ i h
  | ask q c ih =>
    intro s φ χ i h
    simp only [via, under_bind, E_run_bind]
    have st : Step O E k n q := by
      cases q with
      | hash x => exact step_hash x
      | kg q => exact step_kg q
      | sample f K H xk => exact step_sample f K H xk
      | psi b I M kn ts => exact step_psi b I M kn ts
      | chalIx b I => exact step_chalIx b I
      | key b I g => exact step_key b I g
    exact st s φ χ i h _ _ (fun _ => E_nonneg _ fun _ => G0 _ _) fun a t φ' χ' => ih a t φ' χ'
theorem _root_.E2E.AW.stL4 : StL4 := fun α E k n fin O A => by
  have := main (O := O) (E := E) (k := k) (n := n) (fun a m => (under O (fin m.1 a m.2)).E ind) (fun _ _ => E_nonneg _ ind_nonneg) A ({}, {}, []) id id
    ⟨Nat.le_refl _, Nat.zero_le _, nofun⟩ ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have e : ∀ β, comp ({}, {}, []) β = ({}, {}, []) := fun _ => rfl
  simp only [e, PF.E_one (bases_mass n), id] at this
  rw [game3e, under_bind, Pool.realGame, under_coin]
  refine Rat.le_trans this (le_of_eq' (E_congr _ fun κ => ?_))
  rw [under_map, under_via, prog3F]
  show _ = (Prog.run (stR n O) _ κ).E fun a => ind a.1
  rw [E_run_bind]
  simp only [run_liftP]

end E2E.AW.Fo
