import Twins.JudgeNoRecord
import Twins.ToyLastStep
/-! The judge with history formats passes what unfolds; a toy format with one gate. -/
open Classical
noncomputable section
namespace LazyTwins
namespace Sys
variable {T : Ty} {U : HTy} {S : Sys T} {Hs : List (HSys T U)} {D : L T}
theorem judL_total {l : List (HSys T U × HNode T U)} (g : ∀ y ∈ l, ∃ w, S.GotJ D y.1 y.2 w) :
    run (get D) (S.judL l D) = some (some D) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨⟨w, a, c, o⟩, g⟩ := List.forall_mem_cons.1 g
    simp only [judL, a, c, ite_true, run_bind, run_logged (a := ()) (each_pairs.2 o), Option.bind_some, ih g]
theorem judH_total (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {n u M} (x : S.AccJ Hs D u) :
    ∃ r, run (get D) (S.judH Hs n u (D, M)) = some r ∧ ∀ s ∈ r, s.1 = D := by
  induction n generalizing u M with
  | zero => exact ⟨none, rfl, nofun⟩
  | succ n ih =>
    obtain ⟨W, z, f, c⟩ := x.1.step H k h
    obtain ⟨o, a, -⟩ := f.acc
    simp only [judH, show run _ _ = _ from a, f.tab]
    split_ifs
    · exact ⟨_, rfl, fun s e => by cases e; rfl⟩
    swap
    · exact ⟨none, rfl, nofun⟩
    rw [run_bind, run_logged (a := ()) (each_pairs.2 (f.out h List.suffix_rfl).2), Option.bind_some]
    split_ifs
    swap
    · exact ⟨none, rfl, nofun⟩
    suffices ∀ (l : List (Node T)) M, (∀ c ∈ l, S.AccJ Hs D c) → ∃ r, run (get D) (every (S.judH Hs n) l (D, M)) = some r ∧
        ∀ s ∈ r, s.1 = D by
      obtain ⟨r, e, g⟩ := this _ M fun y m => ⟨(c y m).1, fun e r => x.2 e (.head ⟨_, f.tab, m⟩ r)⟩
      refine ⟨r.map fun s' => (s'.1, (u.id, u.rk, o.1) :: s'.2), ?_, fun s m => by
        obtain ⟨y, i, rfl⟩ := Option.map_eq_some_iff.1 m; exact g y i⟩
      rw [run_bind, run_bind, judL_total fun y m => by
        obtain ⟨F, i, j⟩ := List.mem_flatMap.1 m
        obtain ⟨c, j', rfl⟩ := List.mem_map.1 j
        exact x.2 u .refl _ f.tab F i c j', Option.bind_some, e]; rfl
    intro l
    induction l with
    | nil => exact fun M _ => ⟨_, rfl, fun s e => by cases e; rfl⟩
    | cons y l il =>
      intro M c
      obtain ⟨c1, c2⟩ := List.forall_mem_cons.1 c
      obtain ⟨_ | ⟨G, M'⟩, e, g⟩ := ih (M := M) c1 <;> simp only [every, run_bind, e, Option.bind_some]
      · exact ⟨none, rfl, nofun⟩
      · cases g _ rfl; exact il M' c2
theorem hearH_pass [Nonempty T.V] (ZH : ∀ H ∈ Hs, H.Sound S ∧ H.ls = none) (H : S.SoundL) (k : S.Keys D)
    (h : Free (S.EvJ Hs) D) {u} (x : S.AccJ Hs D u) : ∃ M, run (get D) (S.hearH Hs u (D, [])) = some (some (D, M)) := by
  obtain ⟨r, e, -⟩ := judH_total H.toBase k (EvJ.ev h) (n := S.size D) (M := []) x
  obtain ⟨o, a⟩ := x.1.1
  obtain ⟨z, ac⟩ := ver_at k h List.suffix_rfl a.1 le_rfl
  obtain ⟨_, _, _, v, -, -, -, m, p⟩ := ac.ch k
  obtain ⟨M, rfl, -⟩ := (judH_ok ZH H k h a ac (size_lt (older_cons (h.get m)) p) (M := []) nofun).2 r e
  exact ⟨M, run_bind_some.2 ⟨_, run_logged (run_bind_some.2 ⟨o, a.1, run_test.2 a.2⟩ : _ = some ()), e⟩⟩
end Sys
namespace BindingToy
open Sys
variable {K : Type} [Fintype K] [Inhabited K] {D : L (T K)}
abbrev SA (K : Type) [Fintype K] [Inhabited K] : Sys (T K) := S fun _ => True
/-- one step with body (a, y), statement y; its table has the one gate 'ledger call on a gives y' -/
def HF : HSys (T K) ⟨ℕ, K × K, K, Unit, K × K⟩ where
  enc k x := some (10, [k], [x.1, x.2], none)
  rank := id
  wn _ _ _ := none
  stp := id
  len := 0
  ls := none
  lam _ := default
  hid := 7
  qs _ := []
  colOf _ _ := ()
  col0 := ()
  dec y t _ _ := ∀ r ∈ t, r.1.2 = y
  xi _ := []
  bad _ _ _ _ := False
  Ext t := (t.head?.map (·.1)).getD default
  valid y w := w.2 = y
  Lam w := cd (default, [], [], [((9, [1], [w.1], none), w.2)])
  hist _ W := (prs W : L (T K)).filterMap fun q => match q.1 with
    | (10, [0], [a, y], none) => some ⟨y, [(a, y)], fun _ => [], True⟩ | _ => none
  links _ _ := []
theorem hist_mem {i W c} (m : c ∈ (HF (K := K)).hist i W) : ∃ a y v, ((10, [0], [a, y], none), v) ∈ (prs W : L (T K)) ∧
    c = ⟨y, [(a, y)], fun _ => [], True⟩ := by
  obtain ⟨⟨q, v⟩, i, e⟩ := List.mem_filterMap.1 m
  simp only at e
  split at e
  · exact ⟨_, _, v, i, (Option.some.inj e).symm⟩
  · cases e
theorem hsound : ∀ H ∈ [HF], H.Sound (SA K) ∧ H.ls = none := by
  refine List.forall_mem_singleton.2 ⟨⟨⟨fun k x k' x' c a e => ?_, nofun, fun _ _ => id, fun k x c e => ?_, nofun⟩,
    fun x t v0 => ?_, fun O s W _ _ _ => ⟨fun c => c.bs.map fun x =>
      (x, O (10, [0], [x.1, x.2], none)), fun c m => ?_, by simp [HSys.link, HF]⟩⟩, rfl⟩
  · have := a.trans e.symm
    simp only [HF, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at this
    exact Prod.ext this.2.1.1 (Prod.ext this.2.2.1.1 this.2.2.1.2.1)
  · cases e
    cases p : (SA K).parse (10, [k], [x.1, x.2], none) with
    | none => simp only [cls, p, Option.map_none, Option.getD_none]; split_ifs <;> simp
    | some y => rw [cls_parse p, ← un_cell (cell_parse p)]; simp [un, Ent.cls]
  · intro _ _ l d _ _
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 l
    exact ⟨d _ List.mem_cons_self, fun n => absurd rfl n⟩
  · obtain ⟨a, y, v, i, rfl⟩ := hist_mem m
    have : on O ((SA K).pairs s.id ((SA K).Lam s.id W)) (10, [0], [a, y], none) = some (O (10, [0], [a, y], none)) :=
      if_pos ⟨_, i, rfl⟩
    simp +contextual [HSys.ver, HSys.chain, HSys.ask, HF, test, each, this]
theorem closed_judge_hist {W : World (T K)} {q n Q : ℕ} (w : W.Bound q n) (hQ : Q = q + n * 9) :
    ex (fun r E => if (SA K).UpheldH [HF] [] r E then 0 else 1) (W.courtH (SA K) [HF] ([], []) []) [] ≤
      Q * (3 * Q + 5) / Fintype.card K + Q ^ 2 / 2 / Fintype.card K := by
  have z : ∀ H ∈ [HF (K := K)], ∀ t b x, dens (H.bad t b x) ≤ 0 :=
    List.forall_mem_singleton.2 fun _ _ _ => (dens_false (E := fun _ : K => False) fun _ => id).le
  refine (judge_unfold_hist (D0 := []) (Q := Q) rare le_rfl z
    soundL hsound keys trivial (len_ver_all (k := 8) fun _ _ => le_of_eq rfl) w (by simp [sizeH, hQ])).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (kap_le Q) le_rfl)
  simp only [List.length_singleton]; push_cast; ring
/-- closed instance of the form without records, set-up included -/
theorem closed_judge_norec {W : World (T K)} {q n Q : ℕ} (w : W.Bound q n) (hQ : Q = q + n * 9) :
    ex (fun r E => if (SA K).UpheldH [HF] [] r E then 0 else 1) (W.courtH (SA K) [HF] ([], []) []) [] ≤
      kapJ (1 / Fintype.card K) (fun _ : Unit => 0) (fun _ => 2) 0 0 1 1 Q := by
  have := judge_unfold_hist_setup (su := (.ret () : P (T K) Unit)) (Sig := fun _ => SA K) (s0 := 0) (m := 1) (Q := Q)
    ⟨fun _ _ x => by cases x; exact nofun, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ => [HF]) (fun _ => W) le_rfl
    (fun _ => ⟨soundL, fun _ _ => if_pos trivial, rare, rfl, fun H m => ⟨hsound H m, by
      cases List.mem_singleton.1 m; exact fun _ _ _ => (dens_false (E := fun _ : K => False) fun _ => id).le⟩,
      len_ver_all (k := 8) fun _ _ => le_of_eq rfl, w⟩) (fun _ _ x => by cases x; exact ⟨le_rfl, nofun⟩) (by omega)
  rwa [pr_zero fun _ _ _ n => n keys, add_zero] at this
/-- a leaf that holds one history proof on a -/
def honH (a : K) : P (T K) (St K) := .call (9, [1], [a], none) fun y => .call (10, [0], [a, y], none) fun v =>
  .call (9, [], [], none) fun r => grow (fun _ => True) 0 r [] [((9, [], [], none), r), ((10, [0], [a, y], none), v)] []
/-- every honest run without event is passed by the judge, and its table holds a history proof with a gate -/
theorem honH_ok {a s} (x : run (get D) (honH a) = some s) (f : Free ((SA K).EvJ [HF]) D) :
    (∃ M, run (get D) ((SA K).hearH [HF] (nd s.k) (D, [])) = some (some (D, M))) ∧ (HF (K := K)).hist 0 s.w ≠ [] ∧
      (SA K).tab D (nd s.k) = some s.w := by
  simp only [honH, run_call, Option.bind_eq_some_iff] at x
  obtain ⟨y, e1, v, e2, r, e3, x⟩ := x
  obtain ⟨i, z, q⟩ := grow_ok x (by simp [e2, e3]) (by simp) (by simp) nofun (.inl ⟨rfl, rfl⟩) (by simp [ap, LazyTwins.get])
  have h7 := EvJ.ev f
  have tb := i.tabLast (freeLast h7)
  obtain ⟨_, m, -⟩ := i.2.2.2
  obtain ⟨W, _, F, -⟩ := ((accBoth_ok i.2.2.1 i.semi m).accG sound keys (freeLast h7)).step sound.toBase keys h7
  cases F.tab.symm.trans tb
  have hw : (HF (K := K)).hist 0 s.w = [⟨y, [(a, y)], fun _ => [], True⟩] := by
    simp only [grow, run_call, Option.bind_eq_some_iff] at x
    obtain ⟨_, -, _, -, x⟩ := x
    iterate 8 obtain ⟨_, -, x⟩ := Option.bind_eq_some_iff.1 x
    cases x
    simp [HF, prs, dc_cd]
  refine ⟨hearH_pass hsound soundL keys f (.intro sound.toBase keys h7 i.semi tb (F.out f List.suffix_rfl).1
    (F.out f List.suffix_rfl).2 (List.forall_mem_singleton.2 fun c m => ?_) (q ▸ nofun)), by simp [hw], tb⟩
  cases List.mem_singleton.1 (hw ▸ m)
  refine ⟨(a, y), by simp [HSys.tab, HSys.ask, HSys.pre, HF, e2], rfl, fun p m => ?_⟩
  have : p ∈ (prs (cd (default, [], [], [((9, [1], [a], none), y)])) : L (T K)) := m
  simp only [prs, dc_cd] at this
  cases List.mem_singleton.1 (List.mem_of_mem_filter this)
  exact ⟨y, e1, rfl⟩
/-- such runs exist: with chance 1 - 13 (3·13 + 5 + 7) / |K| no event shows -/
theorem honH_pr (a : K) : 1 - (663 : ℝ) / Fintype.card K ≤ pr (honH a) [] fun E => ∃ u M W,
    run (get E) ((SA K).hearH [HF] u (E, [])) = some (some (E, M)) ∧ (SA K).tab E u = some W ∧ (HF (K := K)).hist u.id W ≠ [] := by
  have tot : Tot (honH a) 13 := by repeat (first | exact .ret | refine .call fun _ => ?_)
  refine le_trans ?_ (pr_mono (E := Free ((SA K).EvJ [HF])) fun r E x f => ?_)
  · have z : ∀ H ∈ [HF (K := K)], ∀ t b x, dens (H.bad t b x) ≤ 0 :=
      List.forall_mem_singleton.2 fun _ _ _ => (dens_false (E := fun _ : K => False) fun _ => id).le
    have := (restJ (P := honH a) (D0 := []) (Q := 13) rare le_rfl z (fun H m => (hsound H m).1.toForm) trivial
      (fun _ _ => trivial) trivial (Nat.zero_le _) fun r E x D s _ => (List.countP_le_length.trans s.length_le).trans
        (tot.ends x).2).trans (add_le_add (budget_bound (D0 := []) rare _ trivial 13) le_rfl)
    have k := kap_le (K := K) 13
    have : (0 : ℝ) ≤ 1 / Fintype.card K := by positivity
    rw [pr_not] at *
    simp only [List.length_singleton, div_eq_mul_one_div (663 : ℝ), div_eq_mul_one_div (_ * _ : ℝ)] at *
    push_cast at *
    linarith
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (tot.ends x).1
    obtain ⟨⟨M, e⟩, g, t⟩ := honH_ok x.ran f
    exact ⟨_, M, _, e, t, g⟩
end BindingToy
end LazyTwins
