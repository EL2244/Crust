import Frm.StdInv
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O Out HX HY : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (P : Pol Pt) (D : X → Dist X) (mk : List Pt → Pb)
  (idx : Sl → Option Nat) (d n : Nat) (uY : List HY) (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (ε : Rat) (x0 : X)

noncomputable def hid (m : Gh Pt In Sl X O HX HY) : Dist (Nat → X) := prodF m.lw (fun _ => x0) (List.range n)
def Next (f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat) (f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat) : Prop :=
  ∀ a m, Okay Γ F P D mk idx d n m → (hid n x0 m).E (fun es => f (a, real F.pub mk m es)) ≤ f' (a, idl m) + pot n ε m.op
def Goal (m : Gh Pt In Sl X O HX HY) (q : Qu Pt In Sl HX) (f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat)
    (f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat) : Prop :=
  (hid n x0 m).E (fun es => (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) q).E f) ≤
    (iStep Γ F P mk idx n sim uY (idl m) q).E f' + pot n ε m.op

variable {Γ F P D mk idx d n uY sim ε x0} {m : Gh Pt In Sl X O HX HY} {f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat}
  {f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat}
theorem det {q} (hf : Next Γ F P D mk idx d n ε x0 f f') (a) (m' : Gh Pt In Sl X O HX HY) (ok : Okay Γ F P D mk idx d n m')
    (lw : m'.lw = m.lw) (op : m'.op = m.op)
    (hr : ∀ es, (hid n x0 m).Supp es → (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) q).E f = f (a, real F.pub mk m' es))
    (hi : (iStep Γ F P mk idx n sim uY (idl m) q).E f' = f' (a, idl m')) : Goal Γ F P D mk idx n uY sim ε x0 m q f f' := by
  unfold Goal
  rw [E_congr_supp hr, hi, ← op]
  have := hf a m' ok
  unfold hid at this ⊢
  rw [lw] at this; exact this
theorem hash (hε : 0 ≤ ε) {q} (hf : Next Γ F P D mk idx d n ε x0 f f') (ok : Okay Γ F P D mk idx d n m) (x : HX) (A : HY → Ans Pt Pb In O HY)
    (hr : ∀ es, (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) q).E f =
      (lazy uY m.τ x).E fun r => f (A r.1, real F.pub mk { m with τ := r.2 } es))
    (hi : (iStep Γ F P mk idx n sim uY (idl m) q).E f' = (lazy uY m.τ x).E fun r => f' (A r.1, idl { m with τ := r.2 })) :
    Goal Γ F P D mk idx n uY sim ε x0 m q f f' := by
  unfold Goal
  rw [E_congr _ hr, hi, E_comm]
  refine Rat.le_trans (E_mono_supp fun r h => hf (A r.1) { m with τ := r.2 } (ok.table (Run.lazy_ext h).2)) ?_
  rw [E_add]
  exact ar2 (E_le_const _ (f := fun _ => pot n ε m.op) (pot_nonneg n hε _) fun _ _ => Rat.le_refl)

variable (hε : 0 ≤ ε) (hf : Next Γ F P D mk idx d n ε x0 f f') (ok : Okay Γ F P D mk idx d n m)
include hε hf ok
theorem step_hon (q : SH Pt In HX) : Goal Γ F P D mk idx n uY sim ε x0 m (.inl q) f f' := by
  cases q with
  | hash x =>
    refine hash hε hf ok x (fun y => .inl (.y y)) (fun es => (r_hon ..).trans ?_) ((i_hon ..).trans
      (E_map (fun r : HY × Table HX HY => ((.y r.1 : SB Pb HY), (m.k, r.2, m.appr, m.s.given))) (lazy uY m.τ x) _))
    exact (E_run_map _ _ _ _ _).trans ((E_H F.gen F.pub D mk n uY _ _ _ _).trans (E_call _ _ _ _))
  | approve a => exact det hf _ _ (ok.approve a) rfl rfl (fun es _ => (r_hon ..).trans (E_ret _ _ _ _)) ((i_hon ..).trans (E_pure _ _))
  | key i =>
    have e : ∀ es, (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) (.inl (.key i))).E f = _ := fun es =>
      (r_hon ..).trans ((E_run_map _ _ _ _ _).trans (E_read F.gen F.pub D mk n uY _ i 0 _ _ _))
    by_cases c : i ∈ m.s.given
    · refine det hf (.inl (.key (some (F.pub m.k)))) (m.cache 0) (ok.cache (i := i) c) rfl rfl (fun es _ => (e es).trans ?_)
        ((i_hon ..).trans ((E_pure _ _).trans (congrArg (fun o => f' (.inl (.key o), idl m)) (if_pos c))))
      exact congrArg (fun z : Option Pb × Cache Pb X => f (.inl (.key z.1), (⟨z.2, m.appr, m.s.held, m.s.ph⟩, (srcOf m es, m.τ))))
        (look_yes F.pub mk m es (g := 0) c ok.handed)
    · refine det hf (.inl (.key none)) m ok rfl rfl (fun es _ => (e es).trans ?_)
        ((i_hon ..).trans ((E_pure _ _).trans (congrArg (fun o => f' (.inl (.key o), idl m)) (if_neg c))))
      exact congrArg (fun z : Option Pb × Cache Pb X => f (.inl (.key z.1), (⟨z.2, m.appr, m.s.held, m.s.ph⟩, (srcOf m es, m.τ))))
        (look_no F.pub mk m es (g := 0) c)
theorem step_hash (x : HX) : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inr (.inr x))) f f' :=
  hash hε hf ok x (fun y => .inr (.inr (.inr y))) (fun _ => r_hash ..) (i_hash ..)
omit hε
theorem step_appr : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inl .appr)) f f' :=
  det hf (.inr (.inl (.appr m.appr))) m ok rfl rfl (fun _ _ => (r_net ..).trans (E_ret _ _ _ _))
    ((i_net ..).trans ((E_appr F P Γ.once uY _ _ _ _ _ _).trans (E_ret _ _ _ _)))
theorem step_hold (i : Pt) (g : Nat) : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inl (.hold i g))) f f' := by
  have e : ∀ es, (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) (.inr (.inl (.hold i g)))).E f = _ := fun es =>
    (r_net ..).trans ((E_run_map _ _ _ _ _).trans (E_read F.gen F.pub D mk n uY _ i g _ _ _))
  have k := fun es (z z' : Option Pb × Cache Pb X) (h : z = z') => congrArg (fun z : Option Pb × Cache Pb X =>
    f (.inr (.inl (.pub z.1)), (⟨z.2, m.appr, if z.1.isSome then (i, g) :: m.s.held else m.s.held, m.s.ph⟩, (srcOf m es, m.τ)))) h
  by_cases c : Avail m.s i g
  · refine det hf (.inr (.inl (.pub (some (entry F.pub mk m (fun _ => x0) g).1)))) _ (ok.hold c) rfl rfl
      (fun es _ => (e es).trans ((k es _ _ (look_yes F.pub mk m es c ok.handed)).trans (by cases g <;> rfl))) ((i_net ..).trans ?_)
    cases g with
    | zero =>
      have c' : i ∈ m.s.given := c
      simp only [simE, if_pos c']
      exact (E_getPub F P Γ.once uY _ _ _ _ _ _).trans (E_ret _ _ _ _)
    | succ g =>
      have c' : (g, i) ∈ m.s.handed := c
      simp only [simE, if_pos c']
      exact E_ret _ _ _ _
  · refine det hf (.inr (.inl (.pub none))) m ok rfl rfl
      (fun es _ => (e es).trans (k es _ _ (look_no F.pub mk m es c))) ((i_net ..).trans ?_)
    cases g with
    | zero => have c' : ¬ i ∈ m.s.given := c; simp only [simE, if_neg c']; exact E_ret _ _ _ _
    | succ g => have c' : ¬ (g, i) ∈ m.s.handed := c; simp only [simE, if_neg c']; exact E_ret _ _ _ _
theorem step_bind (hs : Shape Γ idx d) (a : Sl) (x : In) : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inl (.bind a x))) f f' := by
  let C : Prop := m.s.ph (Γ.name a x) = none ∧ (∃ W, Γ.W a (pubsOf mk idx m.s.ws (F.pub m.k) a) = some W) ∧ P.Signed Γ.once m.appr x ∧
    ∃ i, P.cor i = false ∧ ∀ g ∈ Γ.G a, (i, g) ∈ m.s.held
  have iff : ∀ es, ((real F.pub mk m es).1.ph (Γ.name a x) = none ∧ (real F.pub mk m es).1.Ready Γ P a x) ↔ C := fun es => by
    have pe : ∀ i, (∀ g ∈ Γ.G a, (i, g) ∈ m.s.held) → pubs (cacheOf F.pub mk m es) (Γ.G a) = some (pubsOf mk idx m.s.ws (F.pub m.k) a) :=
      fun i h => by rw [hs.groups] at h ⊢; exact pubs_eq F.pub mk m es fun g hg => ok.held i g (h g hg)
    constructor
    · rintro ⟨h0, p, W, h1, h2, h3, i, h4, h5⟩
      cases (pe i h5).symm.trans h1
      exact ⟨h0, ⟨W, h2⟩, h3, i, h4, h5⟩
    · rintro ⟨h0, ⟨W, h2⟩, h3, i, h4, h5⟩
      exact ⟨h0, _, W, pe i h5, h2, h3, i, h4, h5⟩
  have ie : (iStep Γ F P mk idx n sim uY (idl m) (.inr (.inl (.bind a x)))).E f' = _ :=
    (i_net ..).trans ((E_getPub F P Γ.once uY _ _ _ _ _ _).trans (E_appr F P Γ.once uY _ _ _ _ _ _))
  by_cases c : C
  · obtain ⟨i, _, h5⟩ := c.2.2.2
    refine det hf (.inr (.inl (.bit true))) _ (ok.bind (nm := Γ.name a x) c.1 c.2.2.1 fun g hg => ok.held i g (h5 g hg)) rfl rfl
      (fun es _ => (r_net ..).trans ?_) (ie.trans ?_)
    · simp only [exec]; rw [if_pos (by exact (iff es).2 c)]; exact E_ret _ _ _ _
    · dsimp only; rw [if_pos (by exact c)]; exact E_ret _ _ _ _
  · refine det hf (.inr (.inl (.bit false))) m ok rfl rfl (fun es _ => (r_net ..).trans ?_) (ie.trans ?_)
    · simp only [exec]; rw [if_neg (by exact fun h => c ((iff es).1 h))]; exact E_ret _ _ _ _
    · dsimp only; rw [if_neg (by exact c)]; exact E_ret _ _ _ _
theorem step_pub : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inr (.inl .pub))) f f' :=
  det hf (.inr (.inr (.inl (.inl (F.pub m.k))))) m ok rfl rfl (fun _ _ => (r_src ..).trans (E_pure _ _))
    ((i_src ..).trans ((E_getPub F P Γ.once uY _ _ _ _ _ _).trans (E_ret _ _ _ _)))
theorem step_give (i : Pt) : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inr (.inl (.give i)))) f f' :=
  det hf (.inr (.inr (.inl (.inr true)))) _ (ok.give i) rfl rfl (fun _ _ => (r_src ..).trans (E_pure _ _))
    ((i_src ..).trans ((E_give F P Γ.once uY _ _ _ _ _ _ _).trans (E_ret _ _ _ _)))
theorem step_hand (g : Nat) (i : Pt) : Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inr (.inl (.hand g i)))) f f' := by
  have iff : ∀ es, (∃ z, (srcOf m es).slot g = some z ∧ i ∈ z.1) ↔ ∃ W, m.s.ws g = some W ∧ i ∈ W := fun es => by
    show (∃ z, (m.s.ws g).map (fun W => (W, es g)) = some z ∧ i ∈ z.1) ↔ _
    cases m.s.ws g <;> simp
  by_cases c : ∃ W, m.s.ws g = some W ∧ i ∈ W
  · refine det hf (.inr (.inr (.inl (.inr true)))) _ (ok.hand (g := g) (i := i) (by obtain ⟨W, e, _⟩ := c; rw [e]; rfl)) rfl rfl
      (fun es _ => (r_src ..).trans ?_) ((i_src ..).trans ?_)
    · simp only [stdSrc]; rw [if_pos (by exact (iff es).2 c)]; exact E_pure _ _
    · simp only [simS]; rw [if_pos (by exact c)]; exact E_ret _ _ _ _
  · refine det hf (.inr (.inr (.inl (.inr false)))) m ok rfl rfl (fun es _ => (r_src ..).trans ?_) ((i_src ..).trans ?_)
    · simp only [stdSrc]; rw [if_neg (by exact fun h => c ((iff es).1 h))]; exact E_pure _ _
    · simp only [simS]; rw [if_neg (by exact c)]; exact E_ret _ _ _ _

end Frm.Std
