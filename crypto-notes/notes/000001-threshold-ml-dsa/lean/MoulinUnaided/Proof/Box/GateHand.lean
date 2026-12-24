import MoulinUnaided.Proof.Box.GateHandRun
import MoulinUnaided.Proof.Box.GateMake
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {P : Finset (Party G)} {key : StoredShare} {N : Named G} {h : Party G} {o : ReshareOut G (Sh G)}

abbrev IdleH := (Moulin.F × (Fin 256 × Fin 2 → Moulin.F)) × Moulin.F × (Tn → Keys × Moulin.F)
def freeHand (z : Conversion Moulin.Fp) (wb : Fin 21 → ℤ) (g : Omega → Weights) (κ : Auth Moulin.Fp) (c : Streams G (Auth Moulin.Fp)) :
    Omega × Streams G (Auth Moulin.Fp) × OwnH × Rest ≃ (FreeH × (Fin 127 → Mv Fq) × Streams G (Auth Moulin.Fp)) × IdleH where
  toFun x := let y := x.2.2.2; let α := lineKeys y.2.2.1
    (((κ - x.2.2.1.1, y.2.2.2.1, y.1, maskB z wb x.2.2.1.2.1, rowed 4 3 Moulin.Fp x.1, α.2.1, α.1),
      freeQ (g x.1) (y.2.1, x.2.2.1.2.2), x.2.1 + c), α.2.2, y.2.2.2.2)
  invFun x := let a := x.1.1.2.2.2; let ω := (rowed 4 3 Moulin.Fp).symm a.2.1; let ψ := (freeQ (g ω)).symm x.1.2.1
    (ω, x.1.2.2 - c, (κ - x.1.1.1, (maskB z wb).symm a.1, ψ.2), x.1.1.2.2.1, ψ.1, lineKeys.symm (a.2.2.2, a.2.2.1, x.2.1),
      x.1.1.2.1, x.2.2)
  left_inv x := by simp only [Equiv.symm_apply_apply, Prod.mk.eta, sub_sub_cancel, add_sub_cancel_right]
  right_inv x := by simp only [Equiv.apply_symm_apply, Prod.mk.eta, sub_sub_cancel, sub_add_cancel]

theorem holder_hand (hk : key.of < D.2.length) (wm ω wb π x) (i : ℕ) : let D' := (bothHand O D P key N h o wm ω wb π x).2
    (D'.holder i).s = (D.holder i).s ∧ (D'.holder i).shown = (D.holder i).shown ∧ (D'.holder i).tries = (D.holder i).tries := by
  intro D'
  by_cases hi : i = key.of
  · subst hi
    rw [show D'.holder key.of = _ from holder_set hk _]
    exact ⟨rfl, rfl, rfl⟩
  · rw [show D'.holder i = D.holder i from holder_ne (m' := D.1) hi _]
    exact ⟨rfl, rfl, rfl⟩
theorem grows_hand (f : D.Facts O) (hk : key.of < D.2.length) (n : Noises G) (wm ω wb π x y) :
    Grows O D n (bothHand O D P key N h o wm ω wb π x).2 (setRest n D.1.s.runs.length y) (.reshare P key N.ρ N.rid) where
  runs := rfl
  member _ hr := update_of_ne hr _ _
  waves := rfl
  held _ hr := update_of_ne hr _ _
  started := started_lt f
  known r u hu := by
    obtain ⟨h1, h2, h3⟩ := holder_hand (O := O) (P := P) (N := N) (h := h) (o := o) hk wm ω wb π x u.of
    exact known_ext h1 h2 (fun _ => by rw [h3]) (setRest_tk _ _) (update_of_ne (lt_of_run hu).ne _ _) rfl
  rest _ hr := setRest_ne _ hr _
theorem known_hand (hk : key.of < D.2.length) (n n' : Noises G) (hn : (nth n' key.of).1 = (nth n key.of).1) (wm ω wb π x) :
    let r := D.1.s.runs.length; let D' := (bothHand O D P key N h o wm ω wb π x).2; let s := (D.holder key.of).s
    D'.known O n' r (.reshare P key N.ρ N.rid) = ⟨(G.cls N.ρ).row, s, ((D'.holder key.of).shown.map (·.1)).getD 0, (nth n key.of).1,
      ⟨x.1, ω, (o.move.map (stand P h)).told (shows O s N.rid wm ω wb) x.2.1, 0, 0⟩, O (.a (rhoOf ω)), O (.tie N.rid ω),
      D'.try key.of r, D'.1.notes r⟩ := by
  intro r D' s
  have h1 : (D'.holder key.of).s = s := (holder_hand hk wm ω wb π x key.of).1
  have h2 : D'.1.told r = _ := update_self _ _ _
  unfold Duo.known Noise.tk Run.of
  dsimp only
  rw [h1, h2, hn]
  rfl
theorem base_eq (hR : Reads) (row : Moulin.Proof.Row) (s : Pair) (tk : Fin 3 → Moulin.Fp) (d : Auth Moulin.Fp) :
    (whole row s tk - d).v.s.1 = (modP s).1 - d.v.s.1 :=
  (first_sub _ _).trans (congrArg (· - d.v.s.1) (congrArg Prod.fst (hR.1 _ _).1))
theorem handing_lead (hR : Reads) (row : Moulin.Proof.Row) (s : Pair) (qm tk d A τ note) (n : Noise) (run : Run G) (z : Conversion Moulin.Fp)
    (e : KeyRows) {v : Moved} (u : Fin 21 → Moulin.Fp) {wb : Fin 21 → ℤ} (hX : v.Xi = weigh v.g s.1 + wb) :
    (Known.mk row s qm tk ⟨d, v.ω, z.told v u, 0, 0⟩ A v.g τ note).member n run ⟨[], .resharing e (z.aim v d.v.s.1 u)⟩ =
    ⟨[], .resharing (fun b => (e b).plus ((whole row s tk - d).rowed b) (n.β b))
      (z.plus (whole row s tk - d).v.s.1 (maskB z wb u) (rowed 4 3 Moulin.Fp v.ω) (lineKeys n.α).2.1 (lineKeys n.α).1)⟩ := by
  rw [base_eq hR]
  exact congrArg (PartyRun.mk []) (congrArg (Stage.resharing _)
    (move_aim (.mk row s qm tk ⟨d, v.ω, z.told v u, 0, 0⟩ A v.g τ note) n z u rfl rfl rfl hX))
theorem sub_shift (k d w : Auth Moulin.Fp) : k - d - w = k + (-d - w) := by abel
theorem hand_point (hR : Reads) (f : D.Facts O) (hc : D.1.s.canReshare P key N = some (h, o)) (n : Noises G) {κ : Auth Moulin.Fp}
    (hκ : κ = whole (G.cls N.ρ).row (D.holder key.of).s (nth n key.of).1) {c : Party G → Auth Moulin.Fp}
    (h3 : ∀ j, (D.plus O n).sh key j = D.1.s.sh key j + c j) (h4 : ∑ j ∈ P \ G.C, weight Moulin.Fp P j • c j = κ) (wm wb ω π)
    (x : OwnH) (y : Rest) : let α := lineKeys y.2.2.1; let b := bothHand O D P key N h o wm ω wb π x
    realHand (D.plus O n) P key N o (drawnHand P N h o
      (κ - x.1, y.2.2.2.1, y.1, maskB (o.move.map (stand P h)) wb x.2.1, rowed 4 3 Moulin.Fp ω, α.2.1, α.1))
      (loosed N h wm wb (freeQ (O (.tie N.rid ω)) (y.2.1, x.2.2))) (π + fan h fun j => weight Moulin.Fp P j • c j) =
      (b.1, b.2.plus O (setRest n D.1.s.runs.length y)) := by
  intro α b
  obtain ⟨h1, -, h2, ht, -⟩ := canHand_some hc
  have hh := mem_sdiff.1 (lead_mem h1)
  have hk := (has_key f h1 ht).lt
  have hr : D.1.s.runs.length < G.runs := by have := f.counts; unfold Setup.runs; omega
  have hK := known_hand (O := O) (P := P) (N := N) (h := h) (o := o) hk n _ (setRest_tk n (r := D.1.s.runs.length) y) wm ω wb π x
  have hy := setRest_rest n hr y
  refine Prod.ext (congrArg some (funext fun j => if_ctx_congr Iff.rfl
      (fun hj => congrArg some (congrArg₂ (First.mk · (fun _ => none) ·) ?_ ?_)) fun _ => rfl))
    ((grows_hand f hk n wm ω wb π x y).plus (fun _ hr => update_of_ne hr _ _) (fun _ hr => update_of_ne hr _ _)
      (fun j => ?_) fun j => ?_)
  · rw [State.entry, State.entry, h3, padded h1 h4 π _ hj]
    simp only [drawnHand]
    split_ifs
    · simp only [Loading.plus]; abel
    · rw [add_zero]
  · simp only [drawnHand, loosed]
    split_ifs with hj
    · subst hj
      rw [update_self, hκ, base_eq hR]
      exact sent_plus _ _ _ x.2.1 wb _ _ _ rfl
    · rw [update_of_ne hj]
  · refine (congrFun (update_self _ _ _) j).trans ?_
    have e1 : b.2.1.s.place D.1.s.runs.length j = _ := congrFun (update_self _ _ _) j
    rw [e1, show lead (Run.reshare P key N.ρ N.rid).parties = some h from h1, hK, member_rest _ (v := (0, y)) hy]
    by_cases hj : j = h
    · subst hj
      simp only [drawnHand, if_true, if_neg hh.2, if_pos hh.1, hκ]
      exact (handing_lead hR _ _ _ _ _ _ _ _ (0, y) _ _ _
        (v := shows O (D.holder key.of).s N.rid wm ω wb) x.2.1 rfl).symm
    · simp only [drawnHand, if_neg hj, Option.some.injEq, if_neg (Ne.symm hj)]
  · refine (congrFun (update_self _ _ _) j).trans ?_
    have e1 : b.2.1.s.held D.1.s.runs.length j = _ := congrFun (update_self _ _ _) j
    rw [e1, hK, Known.held_congr _ (v := (0, y)) (congrArg (·.1) hy) (congrArg (·.2.1) hy), hκ]
    exact Prod.ext ((congrArg (_ + curve Moulin.Fp N.ρ · y.1 j) (sub_shift _ _ _)).trans (held_key _ _ _ _ _ j))
      (held_loose N hh.1 (v := shows O (D.holder key.of).s N.rid wm ω wb) rfl rfl y.2.1 x.2.2 j)
theorem order_hand {α β γ δ ε ζ : Type} (p : PMF α) (p' : PMF β) (p'' : PMF γ) (q' : PMF δ) (r : PMF ε) (s : PMF ζ)
    (g : α → β → γ → δ → ε → ζ → ℝ≥0∞) :
    (avg p fun a => avg p' fun b => avg p'' fun c => avg q' fun d => avg r fun e => avg s fun x => g a b c d e x) =
      avg s fun x => avg p fun a => avg p'' fun c => avg p' fun b => avg q' fun d => avg r fun e => g a b c d e x := by
  simp only [mean_comm p' p'']
  simp only [mean_comm _ s]
end MoulinUnaided.Box.Gate

namespace MoulinUnaided.Box
open MoulinUnaided.Box.Gate Shared.Games Common
theorem couplesHand (hH : ReshareGives) (hL : WideGives) (hC : Curves) (hR : Reads) : CouplesHand := fun G O D hG f P key N F _ => by
  refine le_add_right (le_of_eq ?_)
  cases hc : D.1.s.canReshare P key N with
  | none => rw [both_hand_none hc]; exact congrArg _ (funext fun n => answer_hand_none (s := D.plus O n) hc F)
  | some x =>
    obtain ⟨h, o⟩ := x
    obtain ⟨h1, -, h2, ht, h5, -⟩ := canHand_some hc
    have hr : D.1.s.runs.length < G.runs := by have := f.counts; unfold Setup.runs; omega
    refine Eq.trans ?_ (congrArg (avg _) (funext fun r => redraw_rest hr _)).symm
    rw [both_hand f hc, order_hand]
    refine congrArg _ (funext fun n => ?_)
    obtain ⟨ψ, _, hs⟩ := record_shares (has_key f h1 ht) n
    rw [answer_hand (s := D.plus O n) hH hL hG hc, order_free]
    refine congrArg _ (funext fun wm => congrArg _ (funext fun wb => ?_))
    simp only [mean_join]
    exact mean_via (freeHand (o.move.map (stand P h)) wb (fun ω => O (.tie N.rid ω)) _ _)
      fun x => congrArg F (hand_point hR f hc n (by rw [h5]) (fun j => (hs j).1)
        ((hC.1 G key.home _ hG).2.2 _ ψ P ht.1 ht.2.1) wm wb _ _ _ _)
end MoulinUnaided.Box
