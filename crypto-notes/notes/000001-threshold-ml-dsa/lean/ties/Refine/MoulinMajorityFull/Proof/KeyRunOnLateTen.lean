import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.KeyMakingPure
import Refine.MoulinMajorityFull.Proof.KeyMakingRuns
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyRunOnCut
import Refine.MoulinMajorityFull.Proof.KeyRunOnSquares
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

def yOf (N : ℕ) (ys : Ys) (i : ℕ) : ℕ → Fp := below 1 (after (N + i) ys)
def zOf (tv hv : Ys → ℕ → Fp) (sv : Ys → Fp) (pv : ℕ → Ys → ℕ → Fp) (y : Ys → ℕ → ℕ → Fp) (ys : Ys) :
    (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp) :=
  (tv ys, (gmOf (hv ys), sv ys), gatesDone (fun j => pv j ys) (y ys))

theorem to_vec_fp (v : Slice U64) : alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone v = ok ⟨v⟩ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone v fun _ _ => rfl)
  rw [e, h]

theorem foldr_par_fail {α : Type} (l : List (Program Fp α)) (h : Program.fail ∈ l) :
    l.foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure []) = .fail := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · rw [List.foldr_cons, ih h]
      cases x <;> rfl

theorem all_fail {α : Type} [Zero α] {n : ℕ} {p : ℕ → Program Fp α} {u : ℕ} (hu : u < n) (h : p u = .fail) :
    all n p = .fail := by
  unfold all
  rw [foldr_par_fail _ (List.mem_map.2 ⟨u, List.mem_range.2 hu, h⟩)]
  rfl

theorem after10_fail (r : Row) (kept e tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp) (y : ℕ → ℕ → Fp) {u : ℕ}
    (hu : u < 6) (h : ¬ (y u 0 = 0 ∨ y u 0 = 1)) : after10 r kept e tv gs pv y = .fail := by
  have hg : goodAfter (pv u) (y u) = .fail := by
    have : ¬ ∀ i < 1, y u i = 0 ∨ y u i = 1 := fun q => h (q 0 one_pos)
    simp only [goodAfter, needC]
    simp only [show ¬ (∀ i < 1, y u i = 0 ∨ y u i = 1) from this, if_false]
    rfl
  unfold after10
  rw [all_fail hu hg]
  rfl

theorem makingRest_fail (r : Row) (kept e : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp))
    (h : (foundOf z).length < 2) : makingRest r kept e z = .fail := by
  obtain ⟨tied, ⟨gm, x1⟩, gates⟩ := z
  simp only [foundOf] at h
  simp only [makingRest, needC]
  rw [if_neg (by omega)]
  rfl

theorem foundOf_zOf (tv hv : Ys → ℕ → Fp) (sv : Ys → Fp) (pv : ℕ → Ys → ℕ → Fp) (y : Ys → ℕ → ℕ → Fp) (ys : Ys) :
    foundOf (zOf tv hv sv pv y ys) = goodIn (fun u => y ys u 0) 6 := by
  simp only [foundOf, zOf, goodIn, gatesDone]
  exact List.filter_congr fun u hu => by simp [List.mem_range.1 hu]

theorem yOf_path {m M : Prog} (sums : List Fp) (hM : M.values = m.values ++ sums) (hm : m.values.length = m.count)
    (v : ℕ → Fp) {u : ℕ} (hu : u < sums.length) : yOf m.count (M.path v) u 0 = sums.getD u 0 := by
  simp only [yOf, below, after, Prog.path, hM, List.length_append, hm]
  rw [if_pos (by omega), if_pos (by omega), List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem fps_of_ok (l : List U64) (hok : ∀ x ∈ l, FpOk x) : Fps l l.length (fun u => (l.map fpOf).getD u 0) := by
  refine ⟨rfl, fun u hu => ?_⟩
  rw [getElem!_pos l u hu]
  show Fp1 l[u] ((List.map fpOf l).getD u 0)
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map]
  exact ⟨hok _ (List.getElem_mem hu), rfl⟩

theorem ShowsAt.congr {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {β γ : Type} {R : β → γ → Prop} {a : Affine → Fp}
    {plain kept : _root_.Array Fp} {Q Q' : Ys → Program Fp γ} {e : PreCommit G (β × List OpenedRelation × ℕ)} {m : Prog} {n : ℕ}
    (h : ShowsAt t i o R a plain kept Q e m n) (hq : ∀ v, Q (m.path v) = Q' (m.path v)) :
    ShowsAt t i o R a plain kept Q' e m n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, fun v => by rw [← hq v]; exact h4 v⟩

theorem ShowsAt.fail {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {β γ : Type} {R : β → γ → Prop} {a : Affine → Fp}
    {plain kept : _root_.Array Fp} {Q : Ys → Program Fp γ} {e : PreCommit G (β × List OpenedRelation × ℕ)} {m : Prog} {n : ℕ}
    (h : ShowsAt t i o R a plain kept Q e m n) (hq : Q (m.path 0) = .fail) : e = .fail := by
  obtain ⟨seen', h4, -⟩ := h.2.2.2 0
  rw [hq] at h4
  exact h4

theorem goodIn_congr {f g : ℕ → Fp} {k : ℕ} (h : ∀ u < k, f u = g u) : goodIn f k = goodIn g k :=
  List.filter_congr fun u hu => by rw [h u (List.mem_range.1 hu)]

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem ten_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {t : MoulinMajority.Task G} {i : Party G} (hL : ShowLaws p Rel nOf t i Flight Out Shown)
    (hfl : t.rounds.getD 9 [] = [.sum t.dealers [(false, 6)]]) {o : PartyState G}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 10) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hfolm : i ∈ t.dealers → m.follows = false) (hf : m.Fine (ptsG t i o))
    {e : ℕ → Fp} {tv hv : Ys → ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} {sv : Ys → Fp}
    {bounds : circuit.Comparisons} {K : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf bounds) (K ys))
    (hfree : m.SegsFree (segsOf bounds)) (hlen : (segsOf bounds).map (·.length) = List.replicate 6 1)
    (hfit : m.Fits 6) (hq : m.count + 6 < 2 ^ 31 ∧ m.products < 2 ^ 32)
    {fourth : key.Fourth} {tied half : program.Masked} {primed sum : program.Wires} {cls : params.Params}
    {e10 : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (fun ys => afterRounds t.row (ptsG t i o true) e (tv ys) (gmOf (hv ys), sv ys) (fun j => pv j ys) 0
        (fun j => (K ys).getD j [])) e10 m 10)
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hok : ∀ x' s' c' m9 (sums : List Fp) (val : Aeneas.Std.Array Usize 2#usize) e', Rel x' s' → nOf s' = 11 →
      p.own s' = o → Prog.Is c' (m9.land sums) → Ext c c' → m.Grows m9 6 → (m9.land sums).Fine (ptsG t i o) →
      m9.count = m.count + 6 → m9.products = m.products → m9.taken = m.taken → sums.length = 6 →
      (∀ u < 6, sums.getD u 0 = 0 ∨ sums.getD u 0 = 1) → 2 ≤ (goodIn (fun u => sums.getD u 0) 6).length →
      val.val.map (·.val) = (goodIn (fun u => sums.getD u 0) 6).take 2 →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
        (fun ys => keyTestC t.row (candsOf e (zOf tv hv sv pv (yOf m.count) ys)) (xOf t.row (zOf tv hv sv pv (yOf m.count) ys))
          >>= makingEnd (ptsG t i o true) (zOf tv hv sv pv (yOf m.count) ys)) e' (m9.land sums) 11 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterTen I x' c' val fourth tied half primed sum cls)
        ((earlyP p e').run s') (line x') Rf) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
      (afterFive I x c bounds fourth tied half primed sum cls) ((earlyP p e10).run s) (line x) Rf := by
  have hp : ptsG t i o false = rd' (plainTw t i o).p := rfl
  have hk : ptsG t i o true = rd' (keptTw t i o).p := rfl
  unfold afterFive
  refine Check.meets_step (results_spec hc hf bounds hK hfree hlen pv hfit hq) fun z hz => ?_
  obtain ⟨shown, c9⟩ := z
  obtain ⟨m9, hW, hpl9, hcnt9, hprod9, htk9, hst9⟩ := hz
  let Kc : core.result.Result Unit End → Self × program.Program →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue _ => do
      let s ← program.Program.revealed L.2 shown
      let good ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
      let s1 := alloc.vec.Vec.deref good
      let b ← key.all_bits s1
      let r5 ← circuit.check_bits b
      let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf5 with
      | core.ops.control_flow.ControlFlow.Continue _ => do
        let s2 := alloc.vec.Vec.deref good
        let r6 ← key.two_good s2
        let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf6 with
        | core.ops.control_flow.ControlFlow.Continue a2 => afterTen I L.1 L.2 a2 fourth tied half primed sum cls
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r7 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Outputs (core.convert.FromSame End) residual
          ok (r7, L.1, L.2)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r6 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
        ok (r6, L.1, L.2)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r5 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r5, L.1, L.2)
  show Meets _ _ _ (prep.reveal I x c9 >>= fun z => Kc z.1 z.2) _ _ _
  have hfly : ∀ ys, (afterRounds t.row (ptsG t i o true) e (tv ys) (gmOf (hv ys), sv ys) (fun j => pv j ys) 0
      (fun j => (K ys).getD j [])).Flies := by
    intro ys
    unfold afterRounds keyAnd
    have eg : (all 6 fun j => lessAt 0 ((K ys).getD j []) >>= goodThen (pv j ys)) =
        all 6 fun j => goodThen (pv j ys) (resultOf (K ys) j) := all_congr fun j _ => rfl
    rw [eg]
    have ha : (all 6 fun j => goodThen (pv j ys) (resultOf (K ys) j)).Flies :=
      all_sends (fun j _ => goodThen_sends _ _) (by norm_num)
    exact ((Program.flies_par (by exact trivial) ha.live (.inr ha)).bind _).1
  refine show_step hI hL.toShowParty hp hk hx ho hn hW.is hA
    (Q' := fun ys => after10 t.row (ptsG t i o true) e (tv ys) (gmOf (hv ys), sv ys) (fun j => pv j ys) (yOf m.count ys))
    (fun v => step10 _ _ _ _ _ _ _ (K (m.path v)) _ (fun _ _ => rfl) (hst9 (m.path v))) (fun v => hfly (m.path v))
    (by
      have hw9 : m9.waiting = 6 := by
        simp only [Prog.waiting, hcnt9, hW.grows.same.2.2.2.2, hA.2.1]; omega
      rw [hw9]; exact hfl)
    (fun hd => hW.grows.same.1.trans (hfolm hd)) (by norm_num)
    ⟨hW.grows.same.2.2.2.1, hW.grows.same.2.2.2.2⟩
    (fun y σ hyn hσ hσo => hL.quiet y σ hyn (by omega) (by omega)) ?_ ?_
  · intro x' c'' s' e' sums hR hn' ho' hsl his hext hA'
    have hlen9 : m9.values.length = m.count := by rw [hW.grows.same.2.2.2.2]; exact hA.2.1
    have hsl6 : sums.length = 6 := by rw [hsl]; simp only [Prog.waiting, Prog.count] at hcnt9 hlen9 ⊢; omega
    have hMv : (m9.land sums).values = m.values ++ sums := by simp [Prog.land, hW.grows.same.2.2.2.2]
    have hMl : m.values.length = m.count := hA.2.1
    simp only [Kc, prep_branch_ok, bind_tc_ok]
    refine Check.meets_step (Prog.shown_spec his shown (by rw [hpl9.1, hpl9.2]; omega)
      (by rw [hpl9.2, hMv, List.length_append, hsl6, hMl])) fun sv6 hsv => ?_
    rw [to_vec_fp, bind_tc_ok]
    have hsv' : sv6.val.map fpOf = sums := by
      rw [hsv.1, hMv, hpl9.1, hpl9.2, ← hMl, List.drop_left, show m.values.length + 6 - m.values.length = 6 by omega,
        List.take_of_length_le (by omega)]
    have hF : Fps (alloc.vec.Vec.deref (⟨sv6⟩ : alloc.vec.Vec field.Fp)).val 6 (fun u => sums.getD u 0) := by
      have h6 : sv6.val.length = 6 := by rw [← List.length_map (f := fpOf), hsv', hsl6]
      have := fps_of_ok sv6.val hsv.2
      rw [hsv', h6] at this
      have hd : (alloc.vec.Vec.deref (⟨sv6⟩ : alloc.vec.Vec field.Fp)).val = sv6.val := Slice.from_val ..
      rw [hd]
      exact this
    refine Check.meets_step (all_bits_spec _ 6 _ hF) fun b hb => ?_
    refine Check.meets_step (t7_spec b) fun r5 hr5 => ?_
    subst hr5
    have hy : ∀ v u, u < 6 → yOf m.count ((m9.land sums).path v) u 0 = sums.getD u 0 := fun v u hu =>
      yOf_path sums hMv hMl v (by omega)
    by_cases hbits : ∀ u < 6, sums.getD u 0 = 0 ∨ sums.getD u 0 = 1
    · rw [if_pos (hb.2 hbits)]
      simp only [prep_branch_ok, bind_tc_ok]
      refine Check.meets_step (two_good_spec _ 6 _ hF le_rfl) fun r6 hr6 => ?_
      rcases hr6 with ⟨h2, a, rfl, ha⟩ | ⟨h2, rfl⟩
      · simp only [prep_branch_ok, bind_tc_ok]
        refine hok x' s' c'' m9 sums a e' hR hn' ho' his (hW.ext.trans hext) hW.grows ?_ hcnt9 hprod9 htk9 hsl6 hbits h2 ha ?_
        · exact hW.fine.land (by show m9.values.length + sums.length = m9.count; rw [hlen9, hsl6, hcnt9])
        · refine ShowsAt.congr hA' fun v => ?_
          have hb' : ∀ u < 6, yOf m.count ((m9.land sums).path v) u 0 = 0 ∨ yOf m.count ((m9.land sums).path v) u 0 = 1 :=
            fun u hu => by rw [hy v u hu]; exact hbits u hu
          rw [after10_eq _ _ _ _ _ _ _ hb', makingRest_eq]
          · rfl
          · show 2 ≤ (foundOf (zOf tv hv sv pv (yOf m.count) ((m9.land sums).path v))).length
            rw [foundOf_zOf, goodIn_congr fun u hu => hy v u hu]; exact h2
      · simp only [prep_branch_err, bind_tc_ok, prep_residual_err]
        have : e' = .fail := ShowsAt.fail hA' (by
          have hb' : ∀ u < 6, yOf m.count ((m9.land sums).path 0) u 0 = 0 ∨ yOf m.count ((m9.land sums).path 0) u 0 = 1 :=
            fun u hu => by rw [hy 0 u hu]; exact hbits u hu
          show after10 _ _ _ _ _ _ _ = _
          rw [after10_eq _ _ _ _ _ _ _ hb']
          exact makingRest_fail _ _ _ (zOf tv hv sv pv (yOf m.count) ((m9.land sums).path 0))
            (by rw [foundOf_zOf, goodIn_congr fun u hu => hy 0 u hu]; exact h2))
        subst this
        exact fun _ => ⟨_, _, rfl, rfl, rfl⟩
    · rw [if_neg (fun q => hbits (hb.1 q))]
      simp only [prep_branch_err, bind_tc_ok, prep_residual_err]
      push Not at hbits
      obtain ⟨u, hu, hu'⟩ := hbits
      have : e' = .fail := ShowsAt.fail hA' (by
        show after10 _ _ _ _ _ _ _ = _
        exact after10_fail _ _ _ _ _ _ _ hu (by rw [hy 0 u hu]; exact fun q => q.elim hu'.1 hu'.2))
      subst this
      exact Check.meets_fail (by intro h; cases h) _ _
  · intro e' L'
    simp [Kc]

end Refine.MoulinMajorityFull.Key
