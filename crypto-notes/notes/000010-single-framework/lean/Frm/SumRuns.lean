import Frm.SumRunsBase
import Frm.SumRun
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (claim : List O → O) (P : Pol Pt)

abbrev DP (Pt Pb In Sl X O HX HY A C α : Type) := Prog (SH Pt In HX ⊕ RA Pt In Sl X O HX A) (SB Pb HY ⊕ RC Pt In Sl X O HY C) α
/-- The party i approves and begins, or gets the last report. -/
def wake (a : Sl) (m : In) (vs : List O) (i : Pt) : DP Pt Pb In Sl X O HX HY A C Unit := match vs.getLast? with
  | none => .ask (.inl (.approve (i, m, none))) fun _ => .ask (.inr (.inl (i, .begin a m))) fun _ => .ret ()
  | some v => .ask (.inr (.inl (i, .report a v))) fun _ => .ret ()
/-- **An honest coordinator**, for j steps. It computes the next map, wakes the honest members, and reports the sum that it
sees, or in a claimed step the value that claim gives. It returns its reports. -/
noncomputable def drive (a : Sl) (p : List Pb) (W : List Pt) (m : In) : Nat → List (Claim X O) → DP Pt Pb In Sl X O HX HY A C (List O)
  | 0, cl => .ret (vals cl)
  | j + 1, cl => (inR (inR (inR (Γ.next a p m (vals cl)).prog))).bind fun o => match o with
    | none => .ret (vals cl)
    | some φ => (inTurn (wake a m (vals cl)) (honest P.cor W)).bind fun _ =>
      if kind (cl.length + 1) = .silent then drive a p W m j (cl ++ [(φ, claim (vals cl))]) else
      .ask (.inr (.inr (.inl (.inl (.inr (.look (req Γ kind a W m cl φ))))))) fun b => match b with
        | .inr (.inr (.inl (.inl (.inr (.val (some v)))))) => drive a p W m j (cl ++ [(φ, v)])
        | _ => .ret (vals cl)
/-- The values of j steps on the records v, with claimed values in claimed steps, up to a conditional step with a false claim. -/
noncomputable def told (a : Sl) (p : List Pb) (m : In) (v : Nat → X) : Nat → List (Claim X O) → HP HX HY (List O)
  | 0, cl => .ret (vals cl)
  | j + 1, cl => Std.hbind (Γ.next a p m (vals cl)) fun o => match o with
    | none => .ret (vals cl)
    | some φ => if kind (cl.length + 1) = .silent then told a p m v j (cl ++ [(φ, claim (vals cl))])
      else if kind (cl.length + 1) = .gated ∧ ¬ Holds cl v then .ret (vals cl) else told a p m v j (cl ++ [(φ, φ v)])

variable {Γ kind claim P} {B : BoxPar Pt X O} {Q' : GReq Pt (Lab Sl In) X O → Prop} {uY : List HY} {S : Src Pt Pb X A C} {s : S.σ}
  {a : Sl} {m : In} {W : List Pt} {rec : Nat → Pb × X}
noncomputable def sysS (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (B : BoxPar Pt X O)
    (Q' : GReq Pt (Lab Sl In) X O → Prop) (uY : List HY) (S : Src Pt Pb X A C) :
    Step (RT Pt Pb In Sl X O HX HY S.σ) (SH Pt In HX ⊕ RA Pt In Sl X O HX A) (SB Pb HY ⊕ RC Pt In Sl X O HY C) :=
  (schemeS Γ kind P uY ((gbox B Q').on S)).sys.step
theorem sysS_l (z q F) : (sysS Γ kind P B Q' uY S z (.inl q)).E F = (reH S uY Γ kind P B Q' z q).E fun r => F (.inl r.1, r.2) := E_map _ _ _
theorem sysS_r (z q F) : (sysS Γ kind P B Q' uY S z (.inr q)).E F = (reA S uY Γ kind P B Q' z q).E fun r => F (.inr r.1, r.2) := E_map _ _ _
theorem sysS_hash (T : Prog HX HY α) (ps z τ F) : ((inR (inR (inR T))).run (sysS Γ kind P B Q' uY S) (ps, (z, τ))).E F =
    (T.run (lazy uY) τ).E fun r => F (r.1, (ps, (z, r.2))) :=
  (E_inR (s1 := reA S uY Γ kind P B Q') id (fun _ _ _ => sysS_r ..) _ _ F).trans
    ((E_inR (s1 := rA S uY B Q') (fun z => (ps, z)) (fun _ _ _ => reA_low ..) _ (z, τ) _).trans
      (E_inR (s1 := lazy uY) (fun τ => (z, τ)) (fun _ _ _ => rA_r ..) T τ _))
theorem g_info (b : BSt Pt Pb (Lab Sl In) X O) (log : GLog Pt In Sl X O) (i g F) : (gH S B Q' ((b, log), s) (.inl (.info i g))).E F =
    ((read1 b.c i g).run S.hon s).E fun r => F (.pub r.1.1, (({ b with c := r.1.2 }, log), r.2)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_run_map _ _ _ _ _))
theorem g_ask (b : BSt Pt Pb (Lab Sl In) X O) (log : GLog Pt In Sl X O) {i x} (h : B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B) (F) :
    (gH S B Q' ((b, log), s) (.inr (i, x))).E F = ((readAll i x.r.G b.c).run S.hon s).E fun r =>
      F (.bit r.1.1, (({ b with c := r.1.2 }, if r.1.1 then (i, x) :: log else log), r.2)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [gbox, if_pos h]; exact E_run_map _ _ _ _ _
theorem infos_gives {i G} (hS : ∀ g ∈ G, Eqv (S.hon s (i, g)) (.pure (some (rec g), s))) (log : GLog Pt In Sl X O) (τ : Table HX HY) :
    ∀ (l : List Nat) (b : BSt Pt Pb (Lab Sl In) X O), l ⊆ G → Fits b.c G rec → ∃ c', Fits c' G rec ∧ CExt b.c c' ∧ Has c' l rec ∧
      ∀ F, ((infos i l).run (rH S uY B Q') (((b, log), s), τ)).E F = F (some (data rec l), ((({ b with c := c' }, log), s), τ))
  | [], b, _, h => ⟨b.c, h, CExt.refl _, nofun, fun _ => E_ret _ _ _ _⟩
  | g :: l, b, u, h => by
    have m := u List.mem_cons_self
    obtain ⟨c', a1, a2, a3, a4⟩ := infos_gives hS log τ l { b with c := b.c.keep g (rec g) }
      (fun _ x => u (List.mem_cons_of_mem _ x)) (keep_fits h m).1
    refine ⟨c', a1, (Run.keep_ext _ _ _).trans a2, fun k x => ?_, fun F => ?_⟩
    · rcases List.mem_cons.1 x with rfl | x
      · exact a2 _ _ (keep_fits h m).2
      · exact a3 k x
    · simp only [infos, E_ask, rH_box, g_info, read1_gives hS h m, E_run_map, a4]; rfl

/-- The requests of the session lie in Q'. -/
def Admits (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (B : BoxPar Pt X O) (Q' : GReq Pt (Lab Sl In) X O → Prop) (a : Sl)
    (p : List Pb) (W : List Pt) (m : In) : Prop :=
  ∀ cl φ, Yields (Γ.next a p m (vals cl)) (some φ) → (∀ c ∈ cl, B.adm (Γ.G a) c.1) → kind (cl.length + 1) ≠ .silent →
    Q' (req Γ kind a W m cl φ)
section
variable (hc : B.cor = P.cor) (R : Session Γ P B S s a m W rec) (hQ : Admits Γ kind B Q' a (data rec (Γ.G a)) W m)
include hc R hQ
theorem advance_runs {i cl φ} {τ : Table HX HY} (hi : i ∈ honest P.cor W) (d : det τ (Γ.next a (data rec (Γ.G a)) m (vals cl)) = some (some φ))
    (hcl : ∀ c ∈ cl, B.adm (Γ.G a) c.1) (b : BSt Pt Pb (Lab Sl In) X O) (log) (h : Has b.c (Γ.G a) rec) :
    ∃ b' log', Has b'.c (Γ.G a) rec ∧ log ⊆ log' ∧ (kind (cl.length + 1) ≠ .silent → (i, req Γ kind a W m cl φ) ∈ log') ∧ ∀ F,
      ((advance Γ kind i a (data rec (Γ.G a)) W m cl).run (rH S uY B Q') (((b, log), s), τ)).E F =
        F (.at (data rec (Γ.G a)) W m cl φ, (((b', log'), s), τ)) := by
  obtain ⟨i1, i2⟩ := mem_honest.1 hi
  by_cases k : kind (cl.length + 1) = .silent
  · exact ⟨b, log, h, fun _ x => x, fun x => absurd k x, fun F => by
      simp only [advance, E_run_bind, rH_hash, Run.E_det d, if_pos k, E_ret]⟩
  · obtain ⟨c', -, -, a3, a4⟩ := readAll_gives (R.gives i i1 i2) (Γ.G a) b.c (fun _ x => x) h.fits
    refine ⟨{ b with c := c' }, (i, req Γ kind a W m cl φ) :: log, a3, fun _ x => List.mem_cons_of_mem _ x,
      fun _ => List.mem_cons_self, fun F => ?_⟩
    simp only [advance, E_run_bind, rH_hash, Run.E_det d, if_neg k, E_ask, rH_box, E_ret]
    rw [g_ask _ _ ⟨hc ▸ i2, i1, hQ cl φ (det_yields d) hcl k, R.adm _ _ (det_yields d), hcl⟩]
    exact (a4 _).trans (by simp only [if_true])
def Before (p : List Pb) (W : List Pt) (m : In) (cl : List (Claim X O)) (x : Ph Pt Pb In X O) : Prop :=
  (cl = [] ∧ x = .idle) ∨ ∃ cl0 c, cl = cl0 ++ [c] ∧ x = .at p W m cl0 c.1
theorem wake_runs {i cl φ} {τ : Table HX HY} (hi : i ∈ honest P.cor W) (d : det τ (Γ.next a (data rec (Γ.G a)) m (vals cl)) = some (some φ))
    (hcl : ∀ c ∈ cl, B.adm (Γ.G a) c.1) (ps) (b : BSt Pt Pb (Lab Sl In) X O) (log) (h : Fits b.c (Γ.G a) rec)
    (h' : cl ≠ [] → Has b.c (Γ.G a) rec) (hp : Before (data rec (Γ.G a)) W m cl ((ps i).ph a)) :
    ∃ t b' log', t.ph a = .at (data rec (Γ.G a)) W m cl φ ∧ Has b'.c (Γ.G a) rec ∧ log ⊆ log' ∧
      (kind (cl.length + 1) ≠ .silent → (i, req Γ kind a W m cl φ) ∈ log') ∧
      Runs (sysS Γ kind P B Q' uY S) (wake a m (vals cl) i) (ps, (((b, log), s), τ)) (put ps i t, (((b', log'), s), τ)) := by
  obtain ⟨i1, i2⟩ := mem_honest.1 hi
  rcases hp with ⟨rfl, e⟩ | ⟨cl0, c, rfl, e⟩
  · obtain ⟨c', -, -, a3, a4⟩ := infos_gives (uY := uY) (B := B) (Q' := Q') (R.gives i i1 i2) log τ (Γ.G a) b (fun _ x => x) h
    obtain ⟨b', log', b1, b2, b3, b4⟩ := advance_runs (uY := uY) hc R hQ hi d hcl { b with c := c' } log a3
    refine ⟨⟨(i, m, none) :: (ps i).appr, put (ps i).ph a (.at (data rec (Γ.G a)) W m [] φ)⟩, b', log', put_self _ _ _, b1, b2, b3, fun F => ?_⟩
    simp only [wake, vals, List.map_nil, List.getLast?_nil, E_ask, sysS_l, sysS_r, reH_appr, reA_act, i2, Bool.false_eq_true, if_false,
      put_self, party, e, E_run_bind, a4, Option.bind_some, R.set, Option.map_some]
    rw [if_pos ⟨R.ok, i1, .inl List.mem_cons_self⟩, E_run_map, b4, E_ret, put_twice]
  · obtain ⟨b', log', b1, b2, b3, b4⟩ := advance_runs (uY := uY) hc R hQ hi d hcl b log (h' (by simp))
    refine ⟨{ ps i with ph := put (ps i).ph a (.at (data rec (Γ.G a)) W m (cl0 ++ [c]) φ) }, b', log', put_self _ _ _, b1, b2, b3, fun F => ?_⟩
    simp only [wake, vals, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat, E_ask, sysS_r, reA_act, i2,
      Bool.false_eq_true, if_false, party, e, E_run_map, b4, E_ret]
theorem drive_told (hB : Reads B) (F : List O → Rat) : ∀ (j : Nat) (cl : List (Claim X O)) ps (b : BSt Pt Pb (Lab Sl In) X O) log τ,
    (∀ c ∈ cl, B.adm (Γ.G a) c.1) → Fits b.c (Γ.G a) rec → (cl ≠ [] → Has b.c (Γ.G a) rec) →
    (∀ i ∈ honest P.cor W, Before (data rec (Γ.G a)) W m cl ((ps i).ph a)) →
    (((drive Γ kind claim P a (data rec (Γ.G a)) W m j cl).run (sysS Γ kind P B Q' uY S) (ps, (((b, log), s), τ))).E fun r => F r.1) =
      ((told Γ kind claim a (data rec (Γ.G a)) m (values rec) j cl).prog.run (lazy uY) τ).E fun r => F r.1
  | 0, cl, _, _, _, _, _, _, _, _ => by simp only [drive, told, HP.prog, E_ret]
  | j + 1, cl, ps, b, log, τ0, hcl, hf, hh, hp => by
    rw [drive, told, E_run_bind, sysS_hash, E_hbind]
    refine E_hp_eq _ _ fun o τ d => ?_
    cases o with
    | none => simp only [HP.prog, E_ret]
    | some φ =>
      obtain ⟨z, dn, r, ⟨ps', b', log', rfl, f1, f2, f3⟩, e⟩ := inTurn_runs (st := sysS Γ kind P B Q' uY S) (f := wake a m (vals cl))
        (L := honest P.cor W) (fun dn z => ∃ ps b log, z = (ps, (((b, log), s), τ)) ∧ Fits b.c (Γ.G a) rec ∧
          (cl ≠ [] ∨ dn ≠ [] → Has b.c (Γ.G a) rec) ∧ ∀ i ∈ honest P.cor W, (i ∉ dn → Before (data rec (Γ.G a)) W m cl ((ps i).ph a)) ∧
            (i ∈ dn → (ps i).ph a = .at (data rec (Γ.G a)) W m cl φ ∧
              (kind (cl.length + 1) ≠ .silent → (i, req Γ kind a W m cl φ) ∈ log)))
        (fun dn i _ hi n ⟨ps, b, log, e, f1, f2, f3⟩ => by
          subst e
          obtain ⟨t, b', log', a1, a2, a3, a4, a5⟩ := wake_runs (uY := uY) hc R hQ hi d hcl ps b log f1 (fun x => f2 (.inl x)) ((f3 i hi).1 n)
          refine ⟨_, a5, _, _, _, rfl, a2.fits, fun _ => a2, fun k hk => ?_⟩
          by_cases c : k = i
          · subst c; rw [put_self]; exact ⟨fun x => absurd List.mem_cons_self x, fun _ => ⟨a1, a4⟩⟩
          · rw [put_ne _ _ c]
            exact ⟨fun x => (f3 k hk).1 fun y => x (List.mem_cons_of_mem _ y), fun x =>
              let y := (f3 k hk).2 ((List.mem_cons.1 x).resolve_left c); ⟨y.1, fun w => a3 (y.2 w)⟩⟩)
        (honest P.cor W) [] (ps, (((b, log), s), τ)) (fun _ x => x) (R.nodup.filter _) (fun _ _ => List.not_mem_nil)
        ⟨ps, b, log, rfl, hf, fun x => hh (x.resolve_right fun y => y rfl), fun i hi => ⟨fun _ => hp i hi, nofun⟩⟩
      obtain ⟨i0, i1, i2⟩ := R.one
      have i3 : i0 ∈ honest P.cor W := mem_honest.2 ⟨i1, i2⟩
      have all := fun i hi => (f3 i hi).2 ((e i).2 (.inl hi))
      have has := f2 (.inr (List.ne_nil_of_mem ((e i0).2 (.inl i3))))
      have ad := R.adm _ _ (det_yields d)
      have go := fun v => drive_told hB F j (cl ++ [(φ, v)]) ps' b' log' τ
        (fun c x => (List.mem_append.1 x).elim (hcl c) fun y => by cases List.mem_singleton.1 y; exact ad) f1 (fun _ => has)
        fun i hi => .inr ⟨cl, _, rfl, (all i hi).1⟩
      dsimp only
      rw [E_run_bind, r]
      by_cases k : kind (cl.length + 1) = .silent
      · simp only [if_pos k]; exact go _
      · have asked : AllAsked B.cor log' (req Γ kind a W m cl φ) :=
          ⟨⟨i0, (all i0 i3).2 k⟩, fun i x y => (all i (mem_honest.2 ⟨x, hc ▸ y⟩)).2 k⟩
        have hold : Holds cl (b'.c.val B.x0) ↔ Holds cl (values rec) :=
          forall_congr' fun c => forall_congr' fun x => by rw [has.val (hB _ _ (hcl c x))]
        simp only [if_neg k, E_ask, sysS_r, reA_net, gN, gbox, E_ret, asked, true_and]
        by_cases g : kind (cl.length + 1) = .gated ∧ ¬ Holds cl (values rec)
        · rw [if_pos g, if_neg fun x => g.2 (hold.1 (x (decide_eq_true g.1)))]
          simp only [HP.prog, E_ret]
        · rw [if_neg g, if_pos (show (req Γ kind a W m cl φ).gate = true → Holds (req Γ kind a W m cl φ).chk (b'.c.val B.x0) from
            fun x => hold.2 (Classical.byContradiction fun y => g ⟨of_decide_eq_true x, y⟩))]
          rw [show (req Γ kind a W m cl φ).r.fn (b'.c.val B.x0) = φ (values rec) from has.val (hB _ _ ad) _]
          exact go _
/-- **A session with sums and reports runs.** From any state in which the honest members have not used the slot, the coordinator sees the values of the program, up to a conditional step with a false claim. -/
theorem session_told (hB : Reads B) (j : Nat) (ps : Pt → PS Pt Pb In Sl X O) (hp : ∀ i ∈ W, P.cor i = false → (ps i).ph a = .idle)
    (b : BSt Pt Pb (Lab Sl In) X O) (hb : Fits b.c (Γ.G a) rec) (log τ) :
    Eqv (((drive Γ kind claim P a (data rec (Γ.G a)) W m j []).run (schemeS Γ kind P uY ((gbox B Q').on S)).sys.step
        (ps, (((b, log), s), τ))).map (·.1))
      (((told Γ kind claim a (data rec (Γ.G a)) m (values rec) j []).prog.run (lazy uY) τ).map (·.1)) := fun F => by
  rw [E_map, E_map]
  exact drive_told hc R hQ hB F j [] ps b log τ nofun hb (fun x => absurd rfl x) fun i hi =>
    .inl ⟨rfl, hp i (mem_honest.1 hi).1 (mem_honest.1 hi).2⟩
end
theorem told_true {p v} (h : ∀ vs φ, kind (vs.length + 1) = .silent → Yields (Γ.next a p m vs) (some φ) → claim vs = φ v) (F) :
    ∀ (j : Nat) (cl : List (Claim X O)) τ, Holds cl v → ((told Γ kind claim a p m v j cl).prog.run (lazy uY) τ).E F =
      ((Std.trace Γ a p m v j (vals cl)).prog.run (lazy uY) τ).E F
  | 0, _, _, _ => rfl
  | j + 1, cl, τ, x => by
    rw [told, Std.trace, E_hbind, E_hbind]
    refine E_hp_eq _ _ fun o τ d => ?_
    cases o with
    | none => rfl
    | some φ =>
      have go := told_true h F j (cl ++ [(φ, φ v)]) τ fun c y => (List.mem_append.1 y).elim (x c) fun z => by
        cases List.mem_singleton.1 z; rfl
      rw [vals_snoc] at go
      dsimp only; split
      · next k => rw [h _ φ (by simpa [vals] using k) (det_yields d)]; exact go
      · rw [if_neg fun y => y.2 x]; exact go
/-- The value of each claimed step is the one that claim gives on the earlier values. -/
def Kept (kind : Nat → Kind) (claim : List O → O) (vs : List O) : Prop :=
  ∀ k v, vs[k]? = some v → kind (k + 1) = .silent → v = claim (vs.take k)
theorem trace_unkept {p v} (F : List O → Rat) : ∀ j vs τ, ¬ Kept kind claim vs →
    ((Std.trace Γ a p m v j vs).prog.run (lazy uY) τ).E (fun r => if Kept kind claim r.1 then F r.1 else 0) ≤ 0
  | 0, vs, τ, b => by rw [Std.trace, HP.prog, E_ret, if_neg b]; exact Rat.le_refl
  | j + 1, vs, τ, b => by
    rw [Std.trace, E_hbind]
    refine E_le_const _ Rat.le_refl fun r _ => ?_
    obtain ⟨_ | φ, τ'⟩ := r
    · dsimp only; rw [HP.prog, E_ret, if_neg b]; exact Rat.le_refl
    · refine trace_unkept F j _ _ fun k => b fun n w e s => ?_
      have l := (List.getElem?_eq_some_iff.1 e).1
      rw [k n w (by rw [List.getElem?_append_left l]; exact e) s, List.take_append_of_le_length (Nat.le_of_lt l)]
theorem told_kept {p v} {F : List O → Rat} (hF : ∀ vs, 0 ≤ F vs) : ∀ (j : Nat) (cl : List (Claim X O)) τ, Holds cl v →
    ((Std.trace Γ a p m v j (vals cl)).prog.run (lazy uY) τ).E (fun r => if Kept kind claim r.1 then F r.1 else 0) ≤
      ((told Γ kind claim a p m v j cl).prog.run (lazy uY) τ).E fun r => F r.1
  | 0, _, _, _ => E_mono _ fun r => by split; exact Rat.le_refl; exact hF _
  | j + 1, cl, τ, x => by
    rw [told, Std.trace, E_hbind, E_hbind]
    refine E_mono _ fun ⟨o, τ⟩ => ?_
    cases o with
    | none => exact E_mono _ fun r => by split; exact Rat.le_refl; exact hF _
    | some φ =>
      have go := told_kept (p := p) hF j (cl ++ [(φ, φ v)]) τ fun c y => (List.mem_append.1 y).elim (x c) fun z => by
        cases List.mem_singleton.1 z; rfl
      rw [vals_snoc] at go
      dsimp only; split
      · next k =>
        by_cases e : claim (vals cl) = φ v
        · rw [e]; exact go
        · exact Rat.le_trans (trace_unkept F j _ τ fun h => e (by
            simpa using (h (vals cl).length (φ v) (by simp) (by simpa [vals] using k)).symm)) (E_nonneg _ fun _ => hF _)
      · rw [if_neg fun y => y.2 x]; exact go
/-- **Conditional release is complete whenever the claims are true**: the coordinator obtains each list of values on which its claims
are true at least as often as the ideal execution gives it. -/
theorem gated_claims (hc : B.cor = P.cor) (hB : Reads B) (R : Session Γ P B S s a m W rec)
    (hQ : Admits Γ kind B Q' a (data rec (Γ.G a)) W m)
    (j : Nat) (ps : Pt → PS Pt Pb In Sl X O) (hp : ∀ i ∈ W, P.cor i = false → (ps i).ph a = .idle)
    (b : BSt Pt Pb (Lab Sl In) X O) (hb : Fits b.c (Γ.G a) rec) (log τ) {F : List O → Rat} (hF : ∀ vs, 0 ≤ F vs) :
    ((Std.trace Γ a (data rec (Γ.G a)) m (values rec) j []).prog.run (lazy uY) τ).E (fun r => if Kept kind claim r.1 then F r.1 else 0) ≤
      ((drive Γ kind claim P a (data rec (Γ.G a)) W m j []).run (schemeS Γ kind P uY ((gbox B Q').on S)).sys.step
        (ps, (((b, log), s), τ))).E fun r => F r.1 := by
  have := session_told (claim := claim) (uY := uY) hc R hQ hB j ps hp b hb log τ F
  rw [E_map, E_map] at this
  exact this ▸ told_kept hF j [] τ nofun
/-- **Conditional release is complete.** If the claimed values are true, the session reveals the values of the ideal execution. -/
theorem gated_complete (hc : B.cor = P.cor) (hB : Reads B) (R : Session Γ P B S s a m W rec)
    (hQ : Admits Γ kind B Q' a (data rec (Γ.G a)) W m)
    (h : ∀ vs φ, kind (vs.length + 1) = .silent → Yields (Γ.next a (data rec (Γ.G a)) m vs) (some φ) → claim vs = φ (values rec))
    (j : Nat) (ps : Pt → PS Pt Pb In Sl X O) (hp : ∀ i ∈ W, P.cor i = false → (ps i).ph a = .idle)
    (b : BSt Pt Pb (Lab Sl In) X O) (hb : Fits b.c (Γ.G a) rec) (log τ) :
    Eqv (((drive Γ kind claim P a (data rec (Γ.G a)) W m j []).run (schemeS Γ kind P uY ((gbox B Q').on S)).sys.step
        (ps, (((b, log), s), τ))).map (·.1))
      (((Std.trace Γ a (data rec (Γ.G a)) m (values rec) j []).prog.run (lazy uY) τ).map (·.1)) := fun F => by
  rw [session_told hc R hQ hB j ps hp b hb log τ, E_map, E_map]; exact told_true h _ j [] τ nofun

end Frm.Sum
