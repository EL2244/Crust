import Frm.GameSecStep
import Frm.StdKeyAt
namespace Comp
open Skel Skel.Prog Skel.Dist
variable {H B A C α : Type}
/-- **A live resource does not stop** under a program whose coins have mass 1, whose calls are admitted and whose costs add up to at
most n. -/
theorem Live.out {R : Res H B A C} {okH sh okA c n} (l : Live R okH sh okA c n) {T : Prog (H ⊕ A) (B ⊕ C) α}
    (t : Tot (Sum.elim okH okA) (fun _ _ => True) T fun _ => True) (b : Budget (Sum.elim (fun _ => 0) c) T n) :
    (T.out R.sys).mass = 1 := by
  obtain ⟨I, l⟩ := l
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) m s, I s m → Tot (Sum.elim okH okA) (fun _ _ => True) T (fun _ => True) →
      Budget (Sum.elim (fun _ => 0) c) T m → (T.run R.sys.step s).mass = 1 := fun T => by
    induction T with
    | ret x => exact fun _ _ _ _ _ => mass_pure _
    | coin d k ih => exact fun m s i t b => mass_bind_supp t.1 fun x hx => ih x m s i (t.2 x hx) (b x hx)
    | ask q k ih =>
      intro m s i t b
      cases q with
      | inl q =>
        have := l.hon m s q i t.1
        refine mass_bind_supp ((Unif.map_mass _ _).trans this.1) fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := supp_map hx
        exact ih _ m _ (this.2 y hy).1 (t.2 _ trivial) (b.2 _)
      | inr q =>
        have := l.adv m s q i t.1 b.1
        refine mass_bind_supp ((Unif.map_mass _ _).trans this.1) fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := supp_map hx
        exact ih _ _ _ (this.2 y hy) (t.2 _ trivial) (b.2 _)
  exact (Unif.map_mass _ _).trans (mass_bind_supp l.mass fun s hs => key T n s (l.init s hs) t b)
end Comp

namespace Frm.Sec
open Skel Skel.Prog Skel.Dist Comp Frm.Ev
variable {Pt Pb In HX HY K Out Q Y A C Sl X O α : Type} {δ ε : Rat}
variable (G : Sec K In Q Y HX HY) (P : Pol Pt) (once : Bool) (F : Alg K Pb In Out HX HY) (uY : List HY)
  {R : K → Res (SH Pt In HX) (SB Pb HY) A C} {σ : Simu A C (FA Pt In HX) (FC Pt Pb In Out HY)}

/-- The game with the bit b does not stop under T. -/
def Runs (gen : Dist K) (R : K → Res (SH Pt In HX) (SB Pb HY) A C) (T : Guess Pt Pb In HX HY Q Y A C) (b : Bool) : Prop :=
  ∀ k, gen.Supp k → (T.out ((G.challenger P once k b).on (R k)).sys).mass = 1

theorem avg_le {d : Dist K} {f g : K → Rat} (hδ : 0 ≤ δ) (h : ∀ k, d.Supp k → f k ≤ g k + δ) : d.E f ≤ d.E g + δ := by
  refine Rat.le_trans (E_mono_supp h) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ hδ fun _ _ => Rat.le_refl)
theorem fair_mass (k b) (R : Res (SH Pt In HX) (SB Pb HY) A C) (T : Guess Pt Pb In HX HY Q Y A C) :
    (T.fair.out ((G.challenger P once k b).on R).sys).mass = (T.out ((G.challenger P once k b).on R).sys).mass := by
  refine (Comp.E_out _ _ _).trans (Eq.trans (E_congr _ fun s => ?_) (Comp.E_out _ _ _).symm)
  refine (E_run_bind _ _ _ _ _).trans (E_congr _ fun ⟨g, t, s⟩ => ?_)
  exact (E_ask _ _ _ _ _).trans ((c_void G P once k b R t s _).trans (E_ret _ _ _ _))
theorem ideal_eq (T : Guess Pt Pb In HX HY Q Y A C) (b : Bool) :
    F.gen.E (fun k => (T.fair.out ((σ.right _ _).on ((G.challenger P once k b).on ((F.at k).res P once uY))).sys).Pr id) =
      G.single F uY (G.toSingle P once ((σ.right _ _).absorb T)) b :=
  (E_congr _ fun k => fair_absorb σ _ T _).trans (real_res G P once b F uY _)

/-- The probability of the output true is at most that of the single-party game plus δ, whether or not the system stops. -/
theorem real_le (hδ : 0 ≤ δ) (h : ∀ k, F.gen.Supp k → Realizes δ (R k) σ ((F.at k).res P once uY)) (T) (b : Bool) :
    G.real P once F.gen R T b ≤ G.single F uY (G.toSingle P once ((σ.right _ _).absorb T)) b + δ := by
  rw [← ideal_eq]
  exact avg_le hδ fun k hk => (h k hk).under (G.challenger P once k b) _ _ _ test_id
/-- The reverse bound, for a system that does not stop. -/
theorem le_real (hδ : 0 ≤ δ) (h : ∀ k, F.gen.Supp k → Realizes δ (R k) σ ((F.at k).res P once uY)) {T} {b : Bool}
    (r : G.Runs P once F.gen R T b) :
    G.single F uY (G.toSingle P once ((σ.right _ _).absorb T)) b ≤ G.real P once F.gen R T b + δ := by
  rw [← ideal_eq]
  exact avg_le hδ fun k hk => le_back ((h k hk).under (G.challenger P once k b)) ((fair_mass G P once k b _ T).trans (r k hk)) _ test_id

theorem ar_adv {r r' s s' : Rat} (h : r ≤ s + δ) (h' : s' ≤ r' + δ) : r - r' ≤ s - s' + 2 * δ := by grind
/-- **Games that hide a bit transfer.** If the system realizes the scheme key by key with one simulator and does not stop when the
bit is b', the advantage of T is at most that of one explicit adversary in the single-party game, plus 2δ. -/
theorem transfer (hδ : 0 ≤ δ) (h : ∀ k, F.gen.Supp k → Realizes δ (R k) σ ((F.at k).res P once uY)) {T} (b : Bool) {b' : Bool}
    (r : G.Runs P once F.gen R T b') :
    G.real P once F.gen R T b - G.real P once F.gen R T b' ≤
      G.single F uY (G.toSingle P once ((σ.right _ _).absorb T)) b - G.single F uY (G.toSingle P once ((σ.right _ _).absorb T)) b' +
        2 * δ :=
  ar_adv (real_le G P once F uY hδ h T b) (le_real G P once F uY hδ h r)

/-- Calls of H are answered by values of H. -/
def shape : SH Pt In HX → SB Pb HY → Prop | .hash _, b => ∃ y, b = .y y | _, _ => True
theorem tot_hashH {U : Prog HX HY α} (h : Tot any anyA U fun _ => True) :
    Tot any (shape (Pt := Pt) (In := In) (Pb := Pb)) (hashH U) fun _ => True := by
  induction U with
  | ret x => trivial
  | ask x k ih => simp only [hashH]; exact ⟨trivial, fun _ ⟨y, e⟩ => e ▸ ih y (h.2 y trivial)⟩
  | coin d k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
/-- The game does not stop on a live system, if the coins of T and of the challenge have mass 1 and T keeps to the admitted calls. -/
theorem runs_of_live {gen : Dist K} {okA c n} (l : ∀ k, gen.Supp k → Live (R k) any shape okA c n)
    (hG : ∀ k b q, Tot any anyA (G.chal k b q) fun _ => True) {T : Guess Pt Pb In HX HY Q Y A C}
    (t : Tot (Sum.elim any (Sum.elim any okA)) anyA T fun _ => True)
    (u : Budget (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) c)) T n) (b : Bool) : G.Runs P once gen R T b := fun k hk =>
  ((l k hk).on (G.challenger P once k b) (sh' := anyA) (fun _ _ _ => (Tot.call trivial).map fun _ _ => trivial) fun t q _ => by
    cases q with
    | void => trivial
    | chal q =>
      refine (tot_hashH ?_).map fun _ _ => trivial
      cases t.2 with
      | some c => trivial
      | none => exact (hG k b q).map fun _ _ => trivial).out t u
theorem scheme_shape (Γ : Prg Pt Pb In Sl X O HX HY) {uY : List HY} (h : uY ≠ [])
    {E : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {okA c n} (l : Live E any anyA okA c n) :
    Live (scheme Γ P uY E) any shape (Sum.elim any (Sum.elim okA any)) (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0)) n :=
  (l.par (live_oracle h n)).on (run Γ P) (fun t q _ => by
    cases q with
    | hash x => exact (Tot.call (ok := any) (sh := anyA) trivial).inR.map fun y _ => ⟨y, rfl⟩
    | approve a => trivial
    | key i => exact ⟨trivial, fun _ _ => trivial⟩) fun t q _ => by
    simp only [run]; split
    · trivial
    · exact (tot_party ..).map fun _ _ => trivial

/-- **Secrecy on any MPC layer.** A program that is simulatable from the output runs on a layer E k that realizes F_open on the standard
source with the key k, with one simulator, and answers the calls in okA with costs c adding up to at most u. An adversary within these limits has
at most the advantage of one explicit adversary in the single-party game, plus 2 (δ + n ε). -/
theorem engine_secret {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim}
    (G : Sec X In Q Y HX HY) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hs : Std.Shape Γ idx d) (h : Std.OutSim Γ F D mk idx d uY sim ε)
    {E : X → Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ okA c u}
    (hE : ∀ k, F.gen.Supp k → Realizes δ (E k) σ ((box B).on (Std.stdSrc (.pure k) F.pub D mk n)) ∧ Live (E k) any anyA okA c u)
    (hG : ∀ k b q, Tot any anyA (G.chal k b q) fun _ => True) {T}
    (t : Tot (Sum.elim any (Sum.elim any (Sum.elim any (Sum.elim okA any)))) anyA T fun _ => True)
    (v : Budget (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0)))) T u) (b b' : Bool) :
    let S := (((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (Std.simStd Γ P mk idx n sim)
    let Z := G.toSingle P Γ.once ((S.right _ _).absorb T)
    G.real P Γ.once F.gen (fun k => scheme Γ P uY (E k)) T b - G.real P Γ.once F.gen (fun k => scheme Γ P uY (E k)) T b' ≤
      G.single F uY Z b - G.single F uY Z b' + 2 * (δ + n * ε) :=
  transfer G P Γ.once F uY (Rat.add_nonneg hδ (Rat.mul_nonneg Rat.natCast_nonneg hε))
    (fun k hk => Ev.engine_alg_key P B hc hB n hY hε hs h hk (hE k hk).1) b
    (runs_of_live G P Γ.once (fun k hk => scheme_shape P Γ hY (hE k hk).2) hG t v b')

end Frm.Sec
