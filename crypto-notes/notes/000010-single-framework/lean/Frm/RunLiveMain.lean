import Frm.RunLiveStep
import Frm.RunMore
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run Frm.Ad
variable {Pt Pb In Sl X O HX HY A C α : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C} {a : Sl} {m : In}
  {rec : Nat → Pb × X} {W V : List Pt} {I : S.σ → Prop}

theorem hp_mass (hY : uY ≠ []) (h : HP HX HY α) (τ : Table HX HY) : (h.prog.run (lazy uY) τ).mass = 1 := by
  obtain ⟨J, l⟩ := live_oracle (HX := HX) hY 0
  refine ((tot_hp h).run (I := fun _ => True) (fun s q _ _ => ⟨?_, fun _ _ => ⟨trivial, trivial⟩⟩) trivial).1
  unfold lazy; split
  · exact mass_pure _
  · exact (Unif.map_mass _ _).trans (mass_unif hY)
theorem trace_ext (p v) : ∀ n vs, Std.All (vs <+: ·) (Std.trace Γ a p m v n vs)
  | 0, vs => List.prefix_refl _
  | n + 1, vs => by
    have : ∀ h : HP HX HY (Option ((Nat → X) → O)), Std.All (vs <+: ·) (Std.hbind h fun o => match o with
        | some φ => Std.trace Γ a p m v n (vs ++ [φ v]) | none => .ret vs) := fun h => by
      induction h with
      | ask x k ih => exact ih
      | ret o =>
        cases o with
        | none => exact List.prefix_refl _
        | some φ => exact Std.all_imp (fun _ x => (List.prefix_append _ _).trans x) (trace_ext p v n (vs ++ [φ v]))
    exact this _

/-- The rows of n rounds, from a pending value v after which the list of values is vs, or after the end. -/
noncomputable def rest (Γ : Prg Pt Pb In Sl X O HX HY) (uY : List HY) (a : Sl) (m : In) (rec : Nat → Pb × X) (V : List Pt) (n : Nat)
    (g : List (List (Option O)) → Table HX HY → Rat) (τ : Table HX HY) : Option (List O × O) → Rat
  | none => g (rows V n []) τ
  | some (vs, v) => ((Std.trace Γ a (pd Γ a rec) m (fun g => (rec g).2) (n - 1) vs).prog.run (lazy uY) τ).E fun x =>
      g (rows V n (v :: x.1.drop vs.length)) x.2
/-- The test g does not see the calls of H in the step after d values. -/
def Blind (Γ : Prg Pt Pb In Sl X O HX HY) (uY : List HY) (a : Sl) (m : In) (rec : Nat → Pb × X) (d : Nat)
    (g : List (List (Option O)) → Table HX HY → Rat) : Prop :=
  ∀ vs : List O, vs.length = d → ∀ l τ, ((Γ.next a (pd Γ a rec) m vs).prog.run (lazy uY) τ).E (fun x => g l x.2) = g l τ
theorem join {d n vs g} (b : Blind Γ uY a m rec d g) (l : vs.length + n = d) (τ) :
    ((Γ.next a (pd Γ a rec) m vs).prog.run (lazy uY) τ).E (fun x => rest Γ uY a m rec V n g x.2
      (x.1.map fun φ => (vs ++ [φ fun g => (rec g).2], φ fun g => (rec g).2))) =
    ((Std.trace Γ a (pd Γ a rec) m (fun g => (rec g).2) n vs).prog.run (lazy uY) τ).E fun x => g (rows V n (x.1.drop vs.length)) x.2 := by
  cases n with
  | zero =>
    rw [E_congr (g := fun x => g [] x.2) _ fun ⟨o, _⟩ => by cases o <;> simp [rest, rows, Std.trace, HP.prog, E_ret], b vs l]
    simp [rows, Std.trace, HP.prog, E_ret]
  | succ n =>
    rw [Std.trace, Std.prog_hbind, E_run_bind]
    refine E_congr _ fun ⟨o, τ'⟩ => ?_
    cases o with
    | none => simp [rest, HP.prog, E_ret]
    | some φ =>
      simp only [rest, Option.map_some, Nat.add_sub_cancel]
      refine E_congr_supp fun x u => ?_
      obtain ⟨t, e⟩ := Std.ev_all (trace_ext _ _ n _) (Std.ev_supp _ u)
      simp [← e]

theorem E_rounds (H : Opens Γ P B a m rec W V) (h : Holds S V (Γ.G a) rec I) (d : Nat) : ∀ n j vs o (s : Run.LS Γ S) g,
    Blind Γ uY a m rec d g → j + n = d + 1 → Kept Γ a rec I s → (∀ i ∈ V, Pend a m rec j vs o i s) →
    (∀ r, o = some r → Fit B Γ a m W j r ∧ (j = 0 ∨ vs.length + 1 = j)) →
    ((rounds V a m n j).run (sy Γ P B uY S) s).E (fun r => g r.1 r.2.2.2) = rest Γ uY a m rec V n g s.2.2
      (o.map fun r => (if j = 0 then [] else vs ++ [r.fn fun g => (rec g).2], r.fn fun g => (rec g).2))
  | 0, j, vs, o, s, g, _, _, _, _, _ => by cases o <;> simp [rounds, rest, rows, Std.trace, HP.prog, E_ret]
  | n + 1, j, vs, none, s, g, b, c, k, p, _ => by
    rw [rounds, E_run_bind]
    refine ((sweep_done j vs).all H.nodup H.ne k p _ (fun x => g (rows V (n + 1) []) x.2) fun x y t _ ⟨y1, y2, y3, y4⟩ => ?_).trans
      (E_ret _ _ _ _)
    rw [E_run_map, y1, ← y2]
    exact E_rounds H h d n (j + 1) vs none t (fun l => g (_ :: l)) (fun v e _ => b v e _) (by omega) y3 y4 nofun
  | n + 1, j, vs, some r, s, g, b, c, k, p, f => by
    obtain ⟨f, l⟩ := f r rfl
    generalize e : (if j = 0 then [] else vs ++ [r.fn fun g => (rec g).2]) = vs'
    have len : vs'.length = j := by subst e; split <;> simp <;> omega
    rw [rounds, E_run_bind]
    refine ((sweep_wait H h f e.symm).all H.nodup H.ne ⟨k, fun i q => (p i q).2.2.1 r rfl⟩ p _ _
      fun x y t u ⟨y1, y2, y3, y4⟩ => ?_).trans ((join (V := V) (n := n) (vs := vs')
        (g := fun l => g (V.map (fun _ => some (r.fn fun g => (rec g).2)) :: l)) (fun v e _ => b v e _) (by omega) _).trans ?_)
    · rw [E_run_map, y1, ← y2]
      refine (E_rounds H h d n (j + 1) vs' _ t (fun l => g (_ :: l)) (fun v e _ => b v e _) (by omega) y3.1 y4 fun r' q => ?_).trans
        (by cases x.1 <;> rfl)
      obtain ⟨φ, w, rfl⟩ := Option.map_eq_some_iff.1 q
      exact ⟨⟨by rw [len]; rfl, rfl, fun _ => id, Std.ev_all (H.adm vs') (Std.ev_supp _ u) φ w⟩, .inr (by omega)⟩
    · simp only [Option.map_some, e]; rfl

theorem E_session (H : Opens Γ P B a m rec W V) (h : Holds S V (Γ.G a) rec I) {d g} (bl : Blind Γ uY a m rec d g) {ps b s}
    (n : New Γ a m rec W V ps b) (i : I s) (τ : Table HX HY) :
    ((session Γ.once V a m d).run (sy Γ P B uY S) (ps, ((b, s), τ))).E (fun r => g r.1 r.2.2.2) =
      ((Std.trace Γ a (pd Γ a rec) m (fun g => (rec g).2) d []).prog.run (lazy uY) τ).E fun x => g (delivered Γ V d x.1) x.2 := by
  have k : Kept Γ a rec I (ps, ((b, s), τ)) := ⟨i, n.1, CExt.refl _, rfl⟩
  refine (E_run_bind (sy Γ P B uY S) _ _ _ _).trans ?_
  cases o : Γ.once with
  | true =>
    refine ((sweep_begin H h (mk := fun _ => echoR Γ a m W) (f := .ret (some fun _ => Γ.o0)) 0 (fun _ => by rw [o]; rfl)
      fun i q φ _ => ⟨nofun, H.cor ▸ ((H.mem i).1 q).2, ((H.mem i).1 q).1, H.q, H.echo o⟩).all H.nodup H.ne k n.2 _
      (fun x => rest Γ uY a m rec V (d + 1) g x.2 (some ([], Γ.o0))) fun x y t u ⟨_, y2, y3, y4⟩ => ?_).trans ?_
    · cases supp_pure u
      exact y2 ▸ E_rounds H h d (d + 1) 0 [] _ t g bl (by omega) y3 y4 fun r q => by
        cases q; exact ⟨⟨rfl, rfl, nofun, H.echo o⟩, .inl rfl⟩
    · simp only [HP.prog, E_ret, delivered, o]; rfl
  | false =>
    refine ((sweep_begin H h (mk := req Γ a m W 1) (f := Γ.next a (pd Γ a rec) m []) 1 (fun _ => by rw [o]; exact advance_go _ _ _)
      fun i q => H.step q 1 []).all H.nodup H.ne k n.2 _ _ fun x y t u ⟨_, y2, y3, y4⟩ => ?_).trans
        ((join (V := V) (vs := []) bl (Nat.zero_add d) τ).trans ?_)
    · rw [← y2]
      refine (E_rounds H h d d 1 [] _ t g bl (by omega) y3 y4 fun r q => ?_).trans (by cases x.1 <;> rfl)
      obtain ⟨φ, w, rfl⟩ := Option.map_eq_some_iff.1 q
      exact ⟨⟨rfl, rfl, fun _ => id, Std.ev_all (H.adm []) (Std.ev_supp _ u) φ w⟩, .inr rfl⟩
    · simp only [delivered, o]; rfl

/-- **Completeness.** From a state in which the honest members V of the allowed set W hold the records, approved m and have not
begun the session, the network that delivers gives each of them the echo, on a one-time slot, and then the first d values that
the program opens, with their exact law. -/
theorem session_run (H : Opens Γ P B a m rec W V) (h : Holds S V (Γ.G a) rec I) (hY : uY ≠ []) (d : Nat) {ps b s}
    (n : New Γ a m rec W V ps b) (i : I s) (τ : Table HX HY) :
    Eqv (((session Γ.once V a m d).run (scheme Γ P uY ((vbox B).on S)).sys.step (ps, ((b, s), τ))).map (·.1))
      (((Std.trace Γ a ((Γ.G a).map fun g => (rec g).1) m (fun g => (rec g).2) d []).prog.run (lazy uY) τ).map fun x =>
        delivered Γ V d x.1) := fun g =>
  (E_map _ _ _).trans ((E_session H h (g := fun l _ => g l) (fun _ _ _ _ => by rw [E_const, hp_mass hY, Rat.one_mul]) n i τ).trans
    (E_map _ _ g).symm)

end Frm.Live
