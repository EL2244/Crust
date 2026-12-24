import Moulin.Proof.Chain.OneKey
import MoulinMajority.Proof.AllKeys.EndFit
import MoulinMajority.Proof.AllKeys.EndHost
import MoulinMajority.Proof.AllKeys.EndMove
open Common.Hop Moulin.Proof.OneKey MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Caps) (G : (z : Ora ⊕ Bytes) → OnBytes.Cells z)

def Fits (s : LeftS) (t : RightS) : Prop := s.1.2.2 = false ∧ s.1.1 = t.2 ∧ s.2.2 = t.1.2 ∧ Fit s.1.1 s.1.2.1 s.2.1 s.2.2 t.1.1
def Lost (s : LeftS) : Prop := s.1.2.2 = true

theorem step_pass (x : Call) {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen}
    (f : x.Reply → List Seen × Cover)
    (hx : ((toKeys C).host x (l, js, false) : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (x.Reply × Up)) =
      (fun r => (r.1, r.2, (js, false))) <$> side (IdealSigner.answer C (step C) x l))
    (hx' : ((toBare C).host x (ss, cov) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (x.Reply × (List Seen × Cover))) =
      .ask (.inl x) fun v => .ret (v, f v))
    (hb : ∀ κ u, x ≠ .under κ (.use u)) (hz : ∀ z, x ≠ .ora z)
    (hfit : ∀ a ∈ (fixed (fun z => G (.inl z)) (IdealSigner.answer C (step C) x l)).support,
      (f a.1).2 = cov ∧ Fit a.2 js ks cov (f a.1).1)
    (F : x.Reply × LeftS → ℝ≥0∞) (F' : x.Reply × RightS → ℝ≥0∞) (hF : ∀ r s' t', Fits s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed G (hostL C x ((l, js, false), ks, cov))) F ≤ avg (fixed (rightOf G) (hostR C x ((ss, cov), l))) F' := by
  rw [hostL_side C G _ _ hx, hostR_pass C G _ _ f hx', boxB_eq C _ hb, fixed_answer C G _ hb hz]
  exact avg_le_maps _ _ hF fun a ha => ⟨rfl, rfl, rfl, (hfit a ha).1.symm, (hfit a ha).2⟩

theorem step_key (cls : Moulin.Proof.Class) {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen}
    (hf : Fit l js ks cov ss) (F : (Call.key cls).Reply × LeftS → ℝ≥0∞) (F' : (Call.key cls).Reply × RightS → ℝ≥0∞)
    (hF : ∀ r s' t', Fits s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed G (hostL C (.key cls) ((l, js, false), ks, cov))) F ≤
      avg (fixed (rightOf G) (hostR C (.key cls) ((ss, cov), l))) F' := by
  refine step_pass C G (.key cls) (fun v => (if v.isSome then ss ++ [⟨cls, 0, none, ⟨[], []⟩⟩] else ss, cov)) rfl rfl
    (fun _ _ => nofun) (fun _ => nofun) (fun a ha => ?_) F F' hF
  simp only [IdealSigner.answer] at ha
  split_ifs at ha with c
  · rw [fixed_map, PMF.mem_support_map_iff] at ha
    obtain ⟨s, hs, rfl⟩ := ha
    exact ⟨rfl, fit_key hf cls (key_range s (by simpa [fixed_sample'] using hs))⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    exact ⟨rfl, hf⟩

theorem run_support (κ : ℕ) (y : IdealSigner.Step) (hy : y ≠ .publish) (hu : ∀ u, y ≠ .use u) (l : List KeyState)
    (a : Option y.Value × List KeyState)
    (ha : a ∈ (fixed (fun z => G (.inl z)) (IdealSigner.answer C (step C) (.under κ y) l)).support) :
    a = (none, l) ∨ ∃ k k' v, l[κ]? = some k ∧ a = (some v, l.set κ k') ∧ k' = { k with runs := k'.runs } ∧
      (y ≠ .seed 0 → omega0 k' = omega0 k) ∧ some (v, k') ∈ (fixed (fun z => G (.inl z)) (step C y k)).support := by
  simp only [IdealSigner.answer] at ha
  split at ha
  · rename_i k hk
    rw [fixed_map, PMF.mem_support_map_iff] at ha
    obtain ⟨_ | ⟨v, k'⟩, hr, rfl⟩ := ha
    · exact .inl rfl
    · obtain ⟨e1, e2⟩ := step_kept C _ y hy hu k _ hr _ rfl
      exact .inr ⟨k, k', v, hk, rfl, e1, e2, hr⟩
  · exact .inl ((PMF.mem_support_pure_iff ..).1 ha)
theorem fit_run {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen} (hf : Fit l js ks cov ss)
    {κ : ℕ} {k k' : KeyState} (hk : l[κ]? = some k) (e1 : k' = { k with runs := k'.runs }) {ss' : List Seen}
    (len : ss'.length = ss.length) (ne : ∀ i, i ≠ κ → ss'[i]? = ss[i]?) (hx : ∀ x, ss[κ]? = some x → ∃ x',
      ss'[κ]? = some x' ∧ x'.cls = x.cls ∧ x'.live = x.live ∧ x'.attempts = x.attempts ∧ ∀ ω ∈ omega0 k', x'.rho = rhoOf ω) :
    Fit (l.set κ k') js ks cov ss' :=
  fit_set hf hk ((congrArg KeyState.cls e1).trans rfl) ((congrArg KeyState.s e1).trans rfl) ((congrArg KeyState.live e1).trans rfl)
    ((congrArg KeyState.tries e1).trans rfl) (fun h => ((congrArg KeyState.live e1).trans rfl).trans
      (hf.shown k (List.mem_of_getElem? hk) (((congrArg KeyState.shown e1).trans rfl).symm.trans h)))
    len ne hx
theorem step_omega (κ : ℕ) {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen}
    (hf : Fit l js ks cov ss) (F : (Call.under κ (.seed 0)).Reply × LeftS → ℝ≥0∞)
    (F' : (Call.under κ (.seed 0)).Reply × RightS → ℝ≥0∞) (hF : ∀ r s' t', Fits s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed G (hostL C (.under κ (.seed 0)) ((l, js, false), ks, cov))) F ≤
      avg (fixed (rightOf G) (hostR C (.under κ (.seed 0)) ((ss, cov), l))) F' := by
  refine step_pass C G (.under κ (.seed 0)) (fun v : Option Omega => (v.elim ss fun ω => ss.modify κ ({ · with rho := rhoOf ω }), cov)) rfl rfl
    (fun _ _ => nofun) (fun _ => nofun) (fun a ha => ?_) F F' hF
  rcases run_support C G κ (.seed 0) (by simp) (fun _ => by simp) l a ha with rfl | ⟨k, k', v, hk, rfl, e1, -, hr⟩
  · exact ⟨rfl, hf⟩
  have e2 := omega_kept C _ k _ hr _ rfl
  refine ⟨rfl, fit_run hf hk e1 (List.length_modify ..) (fun i c => ?_) fun x hx =>
    ⟨{ x with rho := rhoOf v }, ?_, rfl, rfl, rfl, fun ω hω => ?_⟩⟩
  · dsimp only [Option.elim]; rw [List.getElem?_modify]; simp [Ne.symm c]
  · dsimp only [Option.elim]; rw [List.getElem?_modify, hx]; simp
  · rw [e2] at hω; cases hω; rfl
theorem step_moves (κ : ℕ) (y : IdealSigner.Step) (hy : y ≠ .publish) (hu : ∀ u, y ≠ .use u) (h0 : y ≠ .seed 0)
    {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen}
    (hf : Fit l js ks cov ss) (F : (Call.under κ y).Reply × LeftS → ℝ≥0∞) (F' : (Call.under κ y).Reply × RightS → ℝ≥0∞)
    (hF : ∀ r s' t', Fits s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed G (hostL C (.under κ y) ((l, js, false), ks, cov))) F ≤
      avg (fixed (rightOf G) (hostR C (.under κ y) ((ss, cov), l))) F' := by
  have hx : ((toKeys C).host (.under κ y) (l, js, false) : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (_ × Up)) =
      (fun r => (r.1, r.2, (js, false))) <$> side (IdealSigner.answer C (step C) (.under κ y) l) := by
    cases y with
    | publish => exact (hy rfl).elim
    | use u => exact (hu u rfl).elim
    | _ => rfl
  have hx' : ((toBare C).host (.under κ y) (ss, cov) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (_ × (List Seen × Cover))) =
      .ask (.inl (.under κ y)) fun v => .ret (v, (ss, cov)) := by
    rcases y with ⟨j, rid⟩ | ⟨_ | j⟩ | j | _ | u
    · rfl
    · exact (h0 rfl).elim
    · rfl
    · rfl
    · exact (hy rfl).elim
    · exact (hu u rfl).elim
  refine step_pass C G (.under κ y) (fun _ => (ss, cov)) hx hx' (fun _ _ e => hu _ (IdealSigner.Call.under.inj e).2) (fun _ => nofun)
    (fun a ha => ?_) F F' hF
  rcases run_support C G κ y hy hu l a ha with rfl | ⟨k, k', v, hk, rfl, e1, e2, -⟩
  · exact ⟨rfl, hf⟩
  refine ⟨rfl, fit_run hf hk e1 rfl (fun _ _ => rfl) fun x hx => ⟨x, hx, rfl, rfl, rfl, fun ω hω => ?_⟩⟩
  rw [e2 h0] at hω
  exact (hf.seen κ k x hk hx).2.2 ω hω
end MoulinMajority.AllKeys.End
