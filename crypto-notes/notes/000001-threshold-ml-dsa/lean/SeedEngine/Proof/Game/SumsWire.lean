import SeedEngine.Proof.Game.Spread
import SeedEngine.Proof.SharingTools
/-! The points of wires, masks and forms share their values. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {P : G.Program} {W : G.World} {D : G.H → G.World} {S : Set G.H}

/-- Values from seeds are shared, if each holder has the pieces of the sets without it. -/
theorem at_shares {R : Type} [CommRing R] (π : Points G.H R) {a : R} (ha : π.Slot a) {p : G.H → G.Sets → R} {p₀ : G.Sets → R}
    (hp : ∀ j ∈ S, ∀ U : G.Sets, j ∉ U.1 → p j U = p₀ U) :
    π.Shares a S G.f (fun j => π.at a (some j) (p j)) (π.at a none p₀) :=
  (Points.shares_point ha S p₀).congr (fun j hj => π.point_congr a fun U hU => (hp j hj U hU).symm) rfl

/-- The same for values that are known to one party. -/
theorem at_without_shares {R : Type} [CommRing R] (π : Points G.H R) {a : R} (ha : π.Slot a) (i : G.H) {p : G.H → G.Sets → R}
    {p₀ : G.Sets → R} (hp : ∀ j ∈ S, ∀ U : G.Sets, j ∉ U.1 → p j U = p₀ U) :
    π.Shares a S G.f (fun j => π.at a (some j) (without i (p j))) (π.at a none (without i p₀)) :=
  at_shares π ha fun j hj U hU => by unfold without; rw [hp j hj U hU]

theorem Spread.within_eq (h : Spread P W D S) {j : G.H} (hj : j ∈ S) {U : Finset G.H} (hU : j ∉ U) :
    P.within U (D j).vals = P.within U W.vals := by
  funext s c
  unfold Program.within
  split_ifs with hc
  · exact h.vals j hj s c (hc j hU)
  · rfl

/-- Wires that read lasting wires are shared too, if the lasting wires are. -/
theorem wire_shares_of (h : Spread P W D S) {k : Kind G.H G.σ} {w : G.Wire k} {lasting : Prop} (hw : P.Placed lasting w)
    (hl : lasting → Lasts P W D S) (e : G.Replies) :
    k.pts.Shares (k.slot w.slot) S G.f (fun j => P.wire w (some j) (D j).toHand e) (P.wire w none W.toHand e) := by
  unfold Program.wire
  refine (((at_shares k.pts (k.isSlot _) fun j hj U hU => ?_).add ?_).add ?_).add_const _
  · rw [(h.t j hj U hU).1, h.within_eq hj hU]
  · refine Points.Shares.sum _ fun s _ => Points.Shares.sum _ fun c _ => ?_
    cases hm : w.carried s c e with
    | none => exact Points.Shares.zero _ _ _ _
    | some m =>
      obtain ⟨a, ha, hs⟩ := hw.1 s c e (by simp [hm])
      exact hs ▸ (h.car s c a ha).map m
  · refine Points.Shares.sum _ fun s _ => Points.Shares.sum _ fun l _ => ?_
    cases hm : w.lasting s l e with
    | none => exact Points.Shares.zero _ _ _ _
    | some m =>
      obtain ⟨h1, h2, hs⟩ := hw.2 s l e (by simp [hm])
      exact hs ▸ (hl h1 s l h2).map m

/-- The value of a wire lies in the ring of values. -/
theorem wire_mem {h : G.Hand} (hv : P.Values h) {k : Kind G.H G.σ} (w : G.Wire k) (e : G.Replies) : P.wire w none h e ∈ k.W := by
  unfold Program.wire
  refine add_mem (add_mem (add_mem (sum_mem fun U _ => w.piece_mem _ _ _ _) ?_) ?_) (w.const_mem e)
  · refine sum_mem fun s _ => sum_mem fun c _ => ?_
    cases w.carried s c e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hv.1 s c).1
  · refine sum_mem fun s _ => sum_mem fun l _ => ?_
    cases w.lasting s l e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hv.2 s l)

theorem wire_shares (h : Spread P W D S) {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Placed False w) (e : G.Replies) :
    k.pts.Shares (k.slot w.slot) S G.f (fun j => P.wire w (some j) (D j).toHand e) (P.wire w none W.toHand e) ∧
      P.wire w none W.toHand e ∈ k.W := ⟨wire_shares_of h hw False.elim e, wire_mem h.values w e⟩

theorem masked_shares (h : Spread P W D S) (p : G.Place) :
    (G.kind (G.sort p)).pts.Shares ((G.kind (G.sort p)).slot (P.maskSlot p)) S G.f
      (fun j => P.masked p (some j) (D j).toHand) (P.masked p none W.toHand) := by
  unfold Program.masked
  cases P.role p with
  | input i _ => exact at_without_shares _ ((G.kind _).isSlot _) i fun j hj U hU => by rw [(h.t j hj U hU).1]
  | kept | loose => exact at_shares _ ((G.kind _).isSlot _) fun j hj U hU => by rw [(h.t j hj U hU).1]
  | _ => exact Points.Shares.zero _ _ _ _

/-- The value of a mask lies in the ring of values. -/
theorem masked_mem (h : G.Hand) (p : G.Place) : P.masked p none h ∈ (G.kind (G.sort p)).W := by
  unfold Program.masked
  cases P.role p with
  | input i _ =>
    refine sum_mem fun U _ => ?_
    unfold without
    split_ifs
    exacts [zero_mem _, (G.kind _).up_mem _]
  | kept | loose => exact sum_mem fun U _ => (G.kind _).up_mem _
  | _ => exact zero_mem _

/-- The value of a form lies in the ring of values. -/
theorem linear_mem {h : G.Hand} (hv : P.Values h) {k : Kind G.H G.σ} (ws : List (G.Wire k)) (e : G.Replies) :
    P.linear ws 1 none h e ∈ k.W := by
  unfold Program.linear
  refine list_sum_mem fun x hx => ?_
  obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
  exact mul_mem (one_mem _) (wire_mem hv w e)

theorem form_mem {h : G.Hand} (hv : P.Values h) {k : Kind G.H G.σ} (φ : G.Form k) (e : G.Replies) :
    P.form φ 1 none h e ∈ k.W := by
  unfold Program.form
  refine add_mem (list_sum_mem fun x hx => ?_) (linear_mem hv _ e)
  obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
  exact mul_mem (one_mem _) (mul_mem (wire_mem hv _ e) (wire_mem hv _ e))

/-- A weighted sum over a panel that exceeds the degree. -/
theorem sum_weights {R : Type} [CommRing R] {π : Points G.H R} {a : G.σ → R} {s : G.σ} {d : ℕ} {y : G.H → R} {v : R}
    (h : π.Shares (a s) S d y v) {A : Finset G.H} (hA : ↑A ⊆ S) (hd : d < #A) :
    ∑ j ∈ A, weights π a A (some j) s * y j = weights π a A none s * v :=
  (h.interpolate hA hd).trans (one_mul v).symm

theorem sum_list_sum {ι κ R : Type} [AddCommMonoid R] (A : Finset ι) (L : List κ) (y : ι → κ → R) :
    ∑ j ∈ A, (L.map (y j)).sum = (L.map fun t => ∑ j ∈ A, y j t).sum := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem sum_linear (h : Spread P W D S) {k : Kind G.H G.σ} {ws : List (G.Wire k)} {lasting : Prop}
    (hw : ∀ w ∈ ws, P.Placed lasting w) (hl : lasting → Lasts P W D S) {A : Finset G.H} (hA : ↑A ⊆ S)
    (hd : ws ≠ [] → G.f + 1 ≤ #A) (e : G.Replies) :
    ∑ j ∈ A, P.linear ws (weights k.pts k.slot A (some j)) (some j) (D j).toHand e =
      P.linear ws (weights k.pts k.slot A none) none W.toHand e := by
  unfold Program.linear
  rw [sum_list_sum]
  exact congrArg _ (List.map_congr_left fun w hm =>
    sum_weights (wire_shares_of h (hw w hm) hl e) hA (hd (List.ne_nil_of_mem hm)))

theorem sum_form (h : Spread P W D S) {k : Kind G.H G.σ} {φ : G.Form k} {lasting : Prop}
    (hw : φ.All (P.Placed lasting)) (hl : lasting → Lasts P W D S) {A : Finset G.H} (hA : ↑A ⊆ S)
    (hd : P.Panel A φ) (e : G.Replies) :
    ∑ j ∈ A, P.form φ (weights k.pts k.slot A (some j)) (some j) (D j).toHand e =
      P.form φ (weights k.pts k.slot A none) none W.toHand e := by
  unfold Program.form
  rw [sum_add_distrib, sum_linear h hw.2 hl hA (fun _ => hd.2.1), sum_list_sum]
  refine congrArg (· + _) (congrArg _ (List.map_congr_left fun t hm => ?_))
  obtain ⟨h1, h2, h3⟩ := hw.1 t hm
  exact sum_weights ((wire_shares_of h h1 hl e).mul_two (h3 ▸ wire_shares_of h h2 hl e)) hA
    (hd.2.2 (List.ne_nil_of_mem hm))

/-- The terms at a place of the program sum to the true reply. -/
theorem sum_terms_prog (hP : P.Shape X) (h : Spread P W D S) {p : G.Place} (np : ¬ P.Bundled (.prog p))
    (hS : ↑(P.senders (.prog p)) ⊆ S) (hl : ¬ P.IsSum (.prog p) → Lasts P W D S) (v : G.Seen) :
    ∑ j ∈ P.senders (.prog p), P.term (some j) (D j) v (.prog p) = P.term none W v (.prog p) := by
  have hf := (hP.places p).1
  have hm := masked_shares h p
  have nb : P.Checked p → ¬ (P.bundle p).isSome := fun a b => np ⟨p, rfl, a, b⟩
  unfold Program.Checked Program.Opens at nb
  unfold Program.Fitted at hf
  replace hl : (∀ A a w c b, P.role p ≠ .sum A a w c b) → Lasts P W D S :=
    fun k => hl fun ⟨_, _, _, _, _, _, e, e'⟩ => by cases e; exact k _ _ _ _ _ e'
  simp only [Program.senders, Program.term] at hS ⊢
  generalize P.role p = r at hf hl hS nb ⊢
  cases r with
  | kept A φ | opened A φ _ =>
    simp only [if_neg (nb (by simp))] at hf hS ⊢
    rw [← map_sum, sum_sub_distrib, sum_form h hf.2.2.1 (fun _ => hl nofun) hS hf.2.1,
      sum_weights hm hS hf.2.1.2.1]
  | loose A φ w =>
    simp only at hf hS ⊢
    rw [← map_sum, sum_sub_distrib, sum_form h hf.2.2.1 (fun _ => hl nofun) hS hf.2.1,
      sum_weights hm hS hf.2.1.2.1]
  | sum A _ ws _ _ =>
    simp only at hf hS ⊢
    rw [← map_sum, sum_linear h hf.2.2.1 False.elim hS hf.2.2.2]
  | _ => simp

end SeedEngine.Proof.Game
