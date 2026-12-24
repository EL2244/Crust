import Rime.Estimates.Repair.Proof.MoveZeroGift
open Common.Hop Rime.Estimates.Repair.Moves.Lidded
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind)
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL hostR KL mix sdOf Calm unit val_bind val_pure val_map val_bl side_old side_new avg_slack adopt_eq adopted adds_adopted)
open Rime.Estimates.Repair.Still.Keygen (answer₁)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]

def Agrees (t : Still.State T) (gid : Dig) (x x' : List (Still.Offer G)) : Prop :=
  x.length = x'.length ∧ x.filterMap (t.value gid) = x'.filterMap (t.value gid)
omit M in
theorem Agrees.append {t : Still.State T} {gid : Dig} {x x' y y' : List (Still.Offer G)} (h : Agrees t gid x x')
    (h' : Agrees t gid y y') : Agrees t gid (x ++ y) (x' ++ y') :=
  ⟨by simp [h.1, h'.1], by simp [List.filterMap_append, h.2, h'.2]⟩
omit M in
theorem agrees_keeps {t t' : Still.State T} (e : Keeps t t') {gid : Dig} {x x' : List (Still.Offer G)} :
    Agrees t' gid x x' ↔ Agrees t gid x x' := by
  have : t'.value gid = t.value gid := by funext y; unfold Still.State.value; rw [e.1]
  simp only [Agrees, this]
omit M in
theorem adopted_congr (g : Lidded.Fix T) (t : Still.State T) (c : Group G) (r : RecoveryData G) (q : Party G) {x x' : List (Still.Offer G)}
    (h : Agrees t c.gid x x') : adopted g t c r q x = adopted g t c r q x' := by
  unfold adopted; rw [h.1, h.2]
omit M in
theorem filterMap_inl (t : Still.State T) (gid : Dig) (cm : List (PieceSet G)) (ds : List Key) :
    (cm.zip (ds.map Sum.inl)).filterMap (t.value gid) = cm.zip ds := by
  induction cm generalizing ds with
  | nil => rfl
  | cons C cm ih => cases ds with
    | nil => rfl
    | cons d ds => simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, Still.State.value, ih]
omit M in
theorem filterMap_inr (t : Still.State T) (gid : Dig) {n : ℕ} {b : Group G × Held G} (hb : t.signers[n]? = some b)
    (bg : b.1.gid = gid) (cm : List (PieceSet G)) (ds : List Key) :
    (cm.zip (ds.map fun d => Sum.inr (n, d))).filterMap (t.value gid) = (cm.zip ds).map fun p => (p.1, xor (b.2.seed p.1) p.2) := by
  induction cm generalizing ds with
  | nil => rfl
  | cons C cm ih => cases ds with
    | nil => rfl
    | cons d ds =>
      have e : t.value gid (C, Sum.inr (n, d)) = some (C, xor (b.2.seed C) d) := by
        simp [Still.State.value, hb, Option.filter, bg]
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, e, ih]
def NoPad : Still.Call T ⊕ Spot G → Prop | .inr (.pad _) => False | _ => True
omit M in
theorem follow_le_np {H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)} {p : Mid T α} (h : Asks NoPad p)
    {I : α → Still.State T → Prop} {t : Still.State T} (f : Follow H I p t) {U U' : Tb G}
    (same : ∀ z, padded z = false → U z = U' z) {F F' : α → Wd T → ℝ≥0∞} {d : ℝ≥0∞}
    (le : ∀ a t' X X', I a t' → Calm padded U U' X X' → F a (t', X) ≤ F' a (t', X') + d) :
    Hop.val (mix H Spot.law) F p (t, U) ≤ Hop.val (mix H Spot.law) F' p (t, U') + d := by
  induction p generalizing t U U' with
  | ret a => rw [val_ret, val_ret]; exact le a t U U' f ⟨same, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw q k ih => rw [val_draw, val_draw]; exact avg_slack fun b _ => ih b (h b) (f b) same le
  | ask y k ih =>
    refine (val_bind _ F (call y) k (t, U)).le.trans (le_trans ?_ (add_le_add (val_bind _ F' (call y) k (t, U')).ge le_rfl))
    rcases y with x | z
    · rw [Lidded.val_below, Lidded.val_below]
      exact avg_slack fun r hr => ih r.1 (h.2 r.1) (f r hr) same le
    · have pz : padded z = false := by cases z <;> first | rfl | exact h.1.elim
      have e := same z pz
      rcases hz : U z with _ | v
      · rw [Lidded.val_new hz, Lidded.val_new (e ▸ hz)]
        refine avg_slack fun v _ => ih v (h.2 v) (f v) (fun y hy => ?_) fun a t' X X' i c => le a t' X X' i ⟨c.1, fun y hy => ?_⟩
        · by_cases n : y = z
          · subst n; simp only [update_self]
          · simp only [update_of_ne n, same y hy]
        · have n : y ≠ z := by rintro rfl; simp [pz] at hy
          simpa only [update_of_ne n] using c.2 y hy
      · rw [Lidded.val_old hz, Lidded.val_old (e ▸ hz)]; exact ih v (h.2 v) (f v) same le
omit M in
theorem asks_np_text {γ : Type} (h : Home G) (p : Y T γ) : Asks NoPad (text h p) :=
  Keygen.asks_via (fun z => by unfold route; split <;> exact ⟨trivial, fun _ => trivial⟩) _
omit M in
theorem asks_nj_text {γ : Type} (h : Home G) (p : Y T γ) : Asks NoJoin (text h p) :=
  Keygen.asks_via (fun z => by unfold route; split <;> exact ⟨trivial, fun _ => trivial⟩) _
theorem offer_le (g : Lidded.Fix T) {s : Over G} {t : Still.State T} {U U' : Tb G} (h : Tied s t U U') (k : ℕ) (gid : Dig) (q : Party G)
    (dk : G.W.kem.DK) (b : Party G × Parcel G) {F F' : List (Still.Offer G) → Wd T → ℝ≥0∞} {d : ℝ≥0∞}
    (le : ∀ x x' t' X X', Keeps t t' → Agrees t gid x x' → Calm padded U U' X X' → F x (t', X) ≤ F' x' (t', X') + d) :
    Hop.val (KL g) F (offers 4 s k gid q dk b) (t, U) ≤ Hop.val (KL g) F' (offers 5 s k gid q dk b) (t, U') + d := by
  unfold offers
  simp only [Nat.reduceLeDiff, if_true]
  rcases ho : s.sent.find? (fun o => decide (o.k = k ∧ o.gid = gid ∧ o.q = q ∧ o.ct = b.2.1)) with _ | o
  · rw [ho]; dsimp only
    refine follow_le_np (asks_map _ ?_) (follow_stays g (asks_map _ ?_) t t ⟨rfl, rfl, rfl, rfl⟩) h.2.off
      fun x t' X X' e c => le x x t' X X' e ⟨rfl, rfl⟩ c
    · unfold plain; exact asks_map _ (asks_np_text _ _)
    · unfold plain; exact asks_map _ (asks_nj_text _ _)
  · rw [ho]; dsimp only
    simp only [false_and, if_false, true_and]
    have hmem := List.mem_of_find?_eq_some ho
    have hc := List.find?_some ho
    simp only [decide_eq_true_eq] at hc
    obtain ⟨-, ⟨b0, hb0, b0g, b0i⟩, -⟩ := h.1.sent o hmem
    by_cases hi : b.1 = o.i
    · rw [if_pos hi]
      have s4 : streamOf (T := T) 4 o b.1 = side (.pad o.m) := by simp only [streamOf, hi, and_true, Nat.reduceLeDiff, if_true]
      rw [s4]
      obtain ⟨y5, e5, e4, live⟩ := h.2.some o hmem
      rw [val_map, val_map, side_old e4, side_old e5]
      refine le _ _ t U U' ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp [hide, List.length_zipWith], ?_⟩ ⟨h.2.off, fun _ _ => ⟨rfl, rfl⟩⟩
      rw [filterMap_inl, filterMap_inr t gid hb0 (b0g.trans hc.2.1)]
      refine List.ext_getElem (by simp [hide, List.length_zipWith, List.length_zip]) fun j a1 a2 => ?_
      have jc : j < (common b.1 q).length := by simp [List.length_zip] at a1; omega
      have jw : j < G.width := jc.trans_le (common_le _ _)
      have mkj : maskOf t o ⟨j, jw⟩ = b0.2.seed ((common b.1 q)[j]) := by
        unfold maskOf; dsimp only
        rw [← hi, hc.2.2.1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
        unfold sdOf; rw [hb0]; rfl
      simp only [List.getElem_zip, List.getElem_map, hide, List.getElem_zipWith, List.getElem_ofFn, xorPad, Prod.mk.injEq,
        true_and]
      rw [mkj, ← xor_assoc', Rime.xor_comm _ (b0.2.seed _)]
    · rw [if_neg hi]
      have s4 : streamOf (T := T) 4 o b.1 = streamOf 5 o b.1 := by simp only [streamOf, hi, and_false, if_false, Nat.reduceLeDiff]
      rw [s4]
      have sq : Asks NoPad (streamOf (T := T) 5 o b.1) ∧ Asks NoJoin (streamOf (T := T) 5 o b.1) := by
        simp only [streamOf, hi, and_false, if_false, Nat.reduceLeDiff, if_true]
        exact ⟨asks_bind ⟨trivial, fun _ => trivial⟩ fun _ => ⟨trivial, fun _ => trivial⟩,
          asks_bind ⟨trivial, fun _ => trivial⟩ fun _ => ⟨trivial, fun _ => trivial⟩⟩
      exact follow_le_np (asks_map _ sq.1) (follow_stays g (asks_map _ sq.2) t t ⟨rfl, rfl, rfl, rfl⟩) h.2.off
        fun x t' X X' e c => le x x t' X X' e ⟨rfl, rfl⟩ c
omit M in
theorem calm_trans {U U' X X' Y Y' : Tb G} (c : Calm padded U U' X X') (c' : Calm padded X X' Y Y') : Calm padded U U' Y Y' :=
  ⟨c'.1, fun z hz => ⟨(c'.2 z hz).1.trans (c.2 z hz).1, (c'.2 z hz).2.trans (c.2 z hz).2⟩⟩
theorem mapM_le (g : Lidded.Fix T) {s : Over G} (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (L : List (Party G × Parcel G)) :
    ∀ {t : Still.State T} {U U' : Tb G}, Tied s t U U' → ∀ {F F' : List (List (Still.Offer G)) → Wd T → ℝ≥0∞} {d : ℝ≥0∞},
    (∀ xs xs' t' X X', Keeps t t' → Agrees t gid xs.flatten xs'.flatten → Calm padded U U' X X' →
      F xs (t', X) ≤ F' xs' (t', X') + d) →
    Hop.val (KL g) F (L.mapM (offers 4 s k gid q dk)) (t, U) ≤ Hop.val (KL g) F' (L.mapM (offers 5 s k gid q dk)) (t, U') + d := by
  induction L with
  | nil =>
    intro t U U' h F F' d le
    simp only [List.mapM_nil, val_pure]
    exact le [] [] t U U' ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨h.2.off, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons b L ih =>
    intro t U U' h F F' d le
    rw [List.mapM_cons, List.mapM_cons, val_bind, val_bind]
    refine offer_le g h k gid q dk b fun x x' t' X X' e ag c => ?_
    rw [val_bind, val_bind]
    have h' : Tied s t' X X' := h.same c e ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
    refine ih h' fun xs xs' t'' Y Y' e' ag' c' => ?_
    rw [val_pure, val_pure]
    exact le (x :: xs) (x' :: xs') t'' Y Y' (e.trans e')
      (by simp only [List.flatten_cons]; exact ag.append ((agrees_keeps e).1 ag')) (calm_trans c c')
end Rime.Estimates.Repair.Moves.Zeroed
