import Frm.AdPlainSch
import Frm.AdPlainLive
import Frm.AdWallMain
import Frm.AdEngInst
namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In Sl L X O Out HX HY H B A C : Type}

theorem dyn_runs (F : Fam Pt H B A C) (fit : List Pt → Prop) (hi : F.init.mass = 1) (hh : ∀ c s q, (F.hon c s q).mass = 1)
    (ha : ∀ c s q, (F.adv c s q).mass = 1) : Runs fit (F.dyn fit) := by
  refine ⟨Prod.fst, ⟨(Unif.map_mass _ _).trans hi, fun s h => ?_⟩, fun s q => ⟨(Unif.map_mass _ _).trans (hh _ _ _), fun r h => ?_⟩,
    fun s i f => ?_, fun s q => ?_⟩
  · obtain ⟨_, _, rfl⟩ := supp_map h; rfl
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact ⟨rfl, _, rfl⟩
  · simp only [Fam.dyn, f, if_true]; exact ⟨mass_pure _, fun r h => by cases supp_pure h; rfl⟩
  · cases q with
    | inl a => exact ⟨(Unif.map_mass _ _).trans (ha _ _ _), fun r h => by obtain ⟨_, _, rfl⟩ := supp_map h; rfl⟩
    | inr _ => exact ⟨mass_pure _, fun r h => by cases supp_pure h; rfl⟩
theorem Whole.on {H' B' N D : Type} {R : Res H B A C} (h : Whole R) (π : Proto H' B' N D H B)
    (hh : ∀ t q, Tot any anyA (π.hon t q) fun _ => True) (hn : ∀ t q, Tot any anyA (π.net t q) fun _ => True) : Whole (π.on R) :=
  have k : ∀ {α} {P : Prog H B α}, Tot any anyA P (fun _ => True) → ∀ s, (P.run R.hon s).mass = 1 := fun p s =>
    (p.run (I := fun _ => True) (fun s q _ _ => ⟨h.hon s q, fun _ _ => ⟨trivial, trivial⟩⟩) (s := s) trivial).1
  ⟨(Unif.map_mass _ _).trans h.init, fun s q => (Unif.map_mass _ _).trans (k (hh _ q) _), fun s q => match q with
    | .inl n => (Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans (k (hn _ n) _))
    | .inr a => (Unif.map_mass _ _).trans (h.adv _ a)⟩

variable {R : Src Pt Pb X A C}
/-- **F_open with adaptive corruptions stops only at a corruption beyond the bound**, on a source that does not stop. -/
theorem boxA_runs (fit : List Pt → Prop) (B : BoxPar Pt X O) (h : Whole R) : Runs fit (boxA (L := L) fit B R) :=
  have k : ∀ c, Whole ((box (L := L) (par B c)).on R) := fun c => h.on _ (fun t q => by
    cases q <;> simp only [box]
    · exact (tot_read1 ..).map fun _ _ => trivial
    · split
      · exact (tot_readAll ..).map fun _ _ => trivial
      · trivial
    · trivial) fun t q => by
    cases q <;> simp only [box]
    · trivial
    · split <;> trivial
  dyn_runs _ fit (k []).init (fun c => (k c).hon) fun c => (k c).adv

namespace Eng
open Lean.Grind
section
variable {K : Type} [CommRing K] [Mod K X] [Mod K O] (S : Sch K Pt X O) (B : BoxPar Pt X O) {D : Dist (Hid Pt X)}
/-- **The same on an ordinary dealer.** -/
theorem plain_runs (hD : D.mass = 1) (h : Whole R) (val) : Runs S.fit (plain (L := L) S B D R val) :=
  have k : ∀ c, Whole ((plainP (L := L) S B c).on R) := fun c => h.on _ (fun t q => by
    cases q <;> simp only [plainP, plainH]
    · exact (tot_read1 ..).map fun _ _ => trivial
    · split
      · exact (tot_readAll ..).map fun _ _ => trivial
      · trivial
    · trivial) fun _ _ => trivial
  dyn_runs _ _ (mass_bind_supp hD fun _ _ => (Unif.map_mass _ _).trans h.init) (fun c => (k c).hon) fun c => (k c).adv
end
/-- **A program on Shamir shares from an ordinary dealer stops only at corruption number d + 1.** -/
theorem onShares_runs {K : Type} [Field K] [DecidableEq K] [Mod K X] [Mod K O] (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop)
    (pt inv : Pt → K) {xs : List X} (hx : xs ≠ []) (d m : Nat) (V : O → Prop) (x0 : X) {uY : List HY} (hY : uY ≠ []) (h : Whole R) (val) :
    Runs (·.length ≤ d) (onShares Γ ok pt inv xs d m V x0 uY R val) :=
  schemeA_runs Γ ok hY (plain_runs (shamir X O pt inv d m) _ (uniform_mass hx d) h val)
end Eng

theorem stdEarly_whole {gen : Dist X} (pub : X → Pb) {D : X → Dist X} (mk : List Pt → Pb) (n : Nat) (hg : gen.mass = 1)
    (hD : ∀ k, gen.Supp k → (D k).mass = 1) : Whole (stdEarly gen pub D mk n) :=
  ⟨mass_bind_supp hg fun k c => (Unif.map_mass _ _).trans (prodF_mass _ (fun _ => hD k c) _), fun _ _ => mass_pure _, fun _ _ => mass_pure _⟩
theorem preEarly_whole {F : Pre.Two X Pb Pp In Out HX HY} (mk : List Pt → Pp → Pb) (n : Nat) (hg : F.gen.mass = 1)
    (hp : ∀ k g, F.gen.Supp k → (F.pre (F.leaf g k)).mass = 1) : Whole (preEarly F mk n) :=
  ⟨mass_bind_supp hg fun k c => (Unif.map_mass _ _).trans (prodF_mass _ (fun g => (Unif.map_mass _ _).trans (hp k g c)) _),
    fun _ _ => mass_pure _, fun _ _ => mass_pure _⟩
theorem sigSrc_whole {K Y : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K Y] {S : Sig.Sigma K X Y In HX HY} (sh : Nat → Bool) (n : Nat)
    (hg : S.gen.mass = 1) (hu : S.uX ≠ []) : Whole (Sig.src (Pt := Pt) S sh n) :=
  have k : ∀ m, (iid (unif S.uX) m).mass = 1 := fun m => by
    induction m with
    | zero => exact mass_pure _
    | succ m ih => exact mass_bind_supp (mass_unif hu) fun _ _ => (Unif.map_mass _ _).trans ih
  ⟨mass_bind_supp hg fun _ _ => (Unif.map_mass _ _).trans (k n), fun _ _ => mass_pure _, fun _ _ => mass_pure _⟩
/-- The three sources with values fixed at the start do not stop. -/
theorem early_whole {K Y : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K Y] (n : Nat) :
    (∀ (gen : Dist X) (pub : X → Pb) D (mk : List Pt → Pb), gen.mass = 1 → (∀ k, gen.Supp k → (D k).mass = 1) →
      Whole (stdEarly gen pub D mk n)) ∧
    (∀ (F : Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb), F.gen.mass = 1 →
      (∀ k g, F.gen.Supp k → (F.pre (F.leaf g k)).mass = 1) → Whole (preEarly F mk n)) ∧
    ∀ (S : Sig.Sigma K X Y In HX HY) sh, S.gen.mass = 1 → S.uX ≠ [] → Whole (Sig.src (Pt := Pt) S sh n) :=
  ⟨fun _ pub _ mk => stdEarly_whole pub mk n, fun _ mk => preEarly_whole mk n, fun _ sh => sigSrc_whole sh n⟩

/-- The system that draws late is at most the one that draws early, up to the weight that the early draw loses. -/
theorem ge_of_fill {σ σ' τ H B : Type} {i : Dist σ} {i' : Dist σ'} {h : Step σ H B} {h' : Step σ' H B} {a : Step σ A C} {a' : Step σ' A C}
    (κ : σ' → Dist τ) (fill : σ' → τ → σ) (hh : ∀ s q, (h s q).mass = 1) (ha : ∀ s q, (a s q).mass = 1)
    (init : ∀ G, i.E G = i'.E fun s => (κ s).E fun t => G (fill s t))
    (hon : ∀ s q (G : B × σ → Rat), (κ s).E (fun t => (h (fill s t) q).E G) = (h' s q).E fun r => (κ r.2).E fun t => G (r.1, fill r.2 t))
    (adv : ∀ s q (G : C × σ → Rat), (κ s).E (fun t => (a (fill s t) q).E G) = (a' s q).E fun r => (κ r.2).E fun t => G (r.1, fill r.2 t)) :
    Le (i'.E fun s => 1 - (κ s).mass) ⟨σ', i', h', a'⟩ ⟨σ, i, h, a⟩ := fun α T g hg => by
  have lost : ∀ {Y : Type} {d : Dist (Y × σ')} {s}, (κ s).mass = d.E (fun r => (κ r.2).mass) →
      d.E (fun r => 1 - (κ r.2).mass) ≤ 1 - (κ s).mass := fun {_ d s} e => by
    have k := E_add d (fun r => 1 - (κ r.2).mass) fun r => (κ r.2).mass
    rw [E_congr (g := fun _ => 1) d fun _ => by grind] at k
    have := mass_le_one d
    unfold mass at this e k ⊢
    grind
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) s, (T.run (Res.sys ⟨σ', i', h', a'⟩).step s).E (fun r => g r.1) ≤
      (κ s).E (fun t => (T.run (Res.sys ⟨σ, i, h, a⟩).step (fill s t)).E fun r => g r.1) + (1 - (κ s).mass) := fun T => by
    induction T with
    | ret x =>
      intro s; simp only [E_ret, E_const]
      have := Rat.mul_nonneg (Rat.le_iff_sub_nonneg _ _ |>.1 (hg x).2) (Rat.le_iff_sub_nonneg _ _ |>.1 (mass_le_one (κ s)))
      grind
    | coin d k ih =>
      intro s; simp only [E_coin]; rw [E_comm]
      refine Rat.le_trans (E_mono _ fun b => ih b s) ?_
      rw [E_add, E_const]
      have := Rat.mul_nonneg (Rat.le_iff_sub_nonneg _ _ |>.1 (mass_le_one d)) (Rat.le_iff_sub_nonneg _ _ |>.1 (mass_le_one (κ s)))
      grind
    | ask q k ih =>
      intro s
      cases q with
      | inl q =>
        simp only [E_ask, E_map]; rw [hon]
        refine Rat.le_trans (E_mono _ fun r => ih (.inl r.1) r.2) ?_
        rw [E_add]
        exact Rat.add_le_add_left.2 (lost ((E_congr _ fun t => (hh _ q).symm).trans (hon s q fun _ => 1)))
      | inr q =>
        simp only [E_ask, E_map]; rw [adv]
        refine Rat.le_trans (E_mono _ fun r => ih (.inr r.1) r.2) ?_
        rw [E_add]
        exact Rat.add_le_add_left.2 (lost ((E_congr _ fun t => (ha _ q).symm).trans (adv s q fun _ => 1)))
  rw [E_out, E_out]
  refine Rat.le_trans (E_mono _ fun s => key T s) (le_of_eq' ?_)
  rw [E_add]; exact congrArg (· + _) (init fun s => (T.run (Res.sys ⟨σ, i, h, a⟩).step s).E fun r => g r.1).symm

theorem draws_mass {J V : Type} [DecidableEq J] (d : Dist V) (e₀ : J → V) (u : List J) :
    (prodF (fun _ => d) e₀ u).mass = d.mass ^ u.length := by
  induction u with
  | nil => simp [prodF, mass]
  | cons j u ih =>
    rw [List.length_cons, Rat.pow_succ, ← ih, Rat.mul_comm, ← E_const]
    exact (E_bind ..).trans (E_congr _ fun _ => Unif.map_mass _ _)
/-- **Drawing the presignatures at the start shows no less than drawing each when it is called for**, up to the
probability that one of the n draws at the start stops. -/
theorem std_le_early (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) :
    Le (gen.E fun k => 1 - (D k).mass ^ n) (stdSrc gen pub D mk n) (stdEarly gen pub D mk n) := by
  have e : (gen.E fun k => 1 - (D k).mass ^ n) = (stdSrc gen pub D mk n).init.E fun s => 1 - (stdKer D n s).mass := by
    simp only [stdSrc, E_map, stdKer, if_true, draws_mass, List.length_range]
  rw [e]
  refine ge_of_fill (σ := Early Pt X X) (σ' := SSt Pt X) (stdKer D n) stdFill (fun _ _ => mass_pure _) (fun _ _ => mass_pure _)
    (fun G => ?_) (fun s q G => ?_) fun s q G => ?_
  · simp only [stdEarly, stdSrc, E_bind, E_map, stdKer, if_true]; rfl
  · rcases q with ⟨i, _ | g⟩
    · simp only [stdEarly, stdSrc, E_map, E_pure]; rfl
    · simp only [stdEarly, stdSrc, E_map, E_pure]
      refine E_congr _ fun t => ?_
      simp only [stdFill]; cases s.slot g <;> rfl
  · rcases q with _ | i | ⟨g, W⟩ | ⟨g, i⟩
    · simp only [stdEarly, stdSrc, E_map, E_pure]; rfl
    · simp only [stdEarly, stdSrc, E_map, E_pure]; rfl
    · simp only [stdEarly, stdSrc, E_map, E_pure, stdFill, Option.map_eq_none_iff]
      by_cases c : g < n ∧ s.slot g = none
      · simp only [c, and_self, if_true, E_map]
        rw [stdKer, prodF_extract _ _ List.nodup_range (List.mem_range.2 c.1) s.k, if_pos c.2]
        refine E_congr _ fun x => ?_
        have e : (fun j => if put s.slot g (some (W, x)) j = none then D s.k else Dist.pure s.k) =
            setAt (fun j => if s.slot j = none then D s.k else Dist.pure s.k) g (.pure s.k) := by
          funext j; unfold put setAt; split <;> simp
        simp only [stdKer, e]
        refine E_congr _ fun t => ?_
        simp only [stdFill, put_map (Option.map (·.1)) s.slot]
        congr 3; funext j; unfold put setAt
        split
        · next h => rw [h, c.2]; rfl
        · rfl
      · simp only [c, if_false, E_pure]
    · have e : (∃ W, (s.slot g).map (·.1) = some W ∧ i ∈ W) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by cases s.slot g <;> simp
      simp only [stdEarly, stdSrc, E_map, E_pure, stdFill, e]
      split
      · rw [E_pure]; rfl
      · rw [E_pure]
/-- **The same for public presignatures**, whose draws do not stop on generated keys. -/
theorem pre_le_early {F : Pre.Two X Pb Pp In Out HX HY} (mk : List Pt → Pp → Pb) (n : Nat)
    (hp : ∀ k g, F.gen.Supp k → (F.pre (F.leaf g k)).mass = 1) : Le 0 (Pre.preSrc F mk n) (preEarly F mk n) := by
  have e : 0 = (Pre.preSrc F mk n).init.E fun s => 1 - (preKer F n s).mass := by
    simp only [Pre.preSrc, E_map, preKer, if_true]
    refine ((E_congr_supp fun k h => ?_).trans (E_zero _)).symm
    rw [prodF_mass _ (fun g => (Unif.map_mass _ _).trans (hp k g h))]; exact Rat.sub_self
  rw [e]
  refine ge_of_fill (σ := Early Pt X (Option (Pp × X))) (σ' := Pre.PSt Pt Pp X) (preKer F n) preFill
    (fun _ _ => mass_pure _) (fun _ _ => mass_pure _) (fun G => ?_) (fun s q G => ?_) fun s q G => ?_
  · simp only [preEarly, Pre.preSrc, E_bind, E_map, preKer, if_true]; rfl
  · rcases q with ⟨i, _ | g⟩
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]; rfl
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]
      refine E_congr _ fun t => ?_
      simp only [preFill]; cases s.slot g <;> rfl
  · rcases q with _ | i | ⟨g, W⟩ | ⟨g, i⟩
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]; rfl
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]; rfl
    · simp only [preEarly, Pre.preSrc, E_map, E_pure, preFill, Option.map_eq_none_iff]
      by_cases c : g < n ∧ s.slot g = none
      · simp only [c, and_self, if_true, E_map]
        rw [preKer, prodF_extract _ _ List.nodup_range (List.mem_range.2 c.1) none, if_pos c.2, E_map]
        refine E_congr _ fun x => ?_
        have e : (fun j => if put s.slot g (some (W, x)) j = none then (F.pre (F.leaf j s.k)).map some else Dist.pure none) =
            setAt (fun j => if s.slot j = none then (F.pre (F.leaf j s.k)).map some else Dist.pure none) g (.pure none) := by
          funext j; unfold put setAt; split <;> simp
        simp only [preKer, e]
        refine E_congr _ fun t => ?_
        simp only [preFill, put_map (Option.map (·.1)) s.slot, setAt_self]
        congr 3; funext j; unfold put setAt
        split
        · next h => rw [h, c.2]; rfl
        · rfl
      · simp only [c, if_false, E_pure]
    · have e : (∃ W, (s.slot g).map (·.1) = some W ∧ i ∈ W) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by cases s.slot g <;> simp
      simp only [preEarly, Pre.preSrc, E_map, E_pure, preFill, e]
      split
      · rw [E_pure]; rfl
      · rw [E_pure]

end Frm.Ad
