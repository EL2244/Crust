import Rime.Estimates.Repair.Proof.MoveWrapLow
import Rime.Estimates.Repair.Proof.MoveWrapTwoRename
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via leaves_mono leaves_fmap leaves_serve serve_via serve_still serve_bind')
variable {G : Setting} {T : Signer G} {β : Type}

def Fits (l : List (Sent G)) (c : RQ G) : Prop :=
  ∃ o ∈ l, o.m = c.1 ∧ (c.2.1 = none ↔ c.2.2 = place o) ∧ ∀ y, c.2.1 = some y → y = c.2.2
def Logged (l : List (Sent G)) (u : List (RQ G)) : Prop := Unique l ∧ ∀ c ∈ u, Fits l c
theorem logged_matched {l : List (Sent G)} {u : List (RQ G)} (h : Logged l u) : Rename.Matched u := by
  intro a ha b hb e
  obtain ⟨oa, hoa, ma, na, sa⟩ := h.2 a ha
  obtain ⟨ob, hob, mb, nb, sb⟩ := h.2 b hb
  have hab : oa = ob := h.1 oa hoa ob hob (ma.trans (e.trans mb.symm))
  subst hab
  rcases h₁ : a.2.1 with _ | ya <;> rcases h₂ : b.2.1 with _ | yb
  · simp only [true_iff]; exact (na.1 h₁).trans (nb.1 h₂).symm
  · simp only [reduceCtorEq, false_iff]; intro hx; exact absurd (nb.2 (hx ▸ na.1 h₁)) (by simp [h₂])
  · simp only [reduceCtorEq, false_iff]; intro hx; exact absurd (na.2 (hx ▸ nb.1 h₂)) (by simp [h₁])
  · rw [sa ya h₁, sb yb h₂]; exact ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩
theorem fits_mono {l l' : List (Sent G)} (hl : ∀ o ∈ l, o ∈ l') {c : RQ G} (h : Fits l c) : Fits l' c :=
  let ⟨o, ho, r⟩ := h; ⟨o, hl o ho, r⟩
theorem place_ne_canon (gid : Dig) (j : Party G) (q : ℕ) (ct : G.W.kem.CT) : (gid, number j, q, ct) ≠ canon G := by
  intro h; have := congrArg (·.2.1) h; simp [canon, number] at this
theorem fits_read {l : List (Sent G)} (hU : Unique l) {o : Sent G} (ho : o ∈ l) {x : WX G} (hx : x ≠ canon G) :
    Fits l (o.m, nameOf l o.m x, x) := by
  refine ⟨o, ho, rfl, ?_, fun y hy => ?_⟩
  · simp only [nameOf, Own, find_unique hU ho, Option.map_some, Option.elim, hx, or_false]
    split_ifs with h
    · simp [h]
    · simp only [false_iff]; exact fun e => h e.symm
  · simp only [nameOf] at hy; split_ifs at hy; cases hy; rfl
theorem fits_new {l l' : List (Sent G)} {o : Sent G} (hl : l.find? (·.m = o.m) = none) (ho : o ∈ l') :
    Fits l' (o.m, nameOf l o.m (place o), place o) := by
  refine ⟨o, ho, rfl, ?_, fun y hy => ?_⟩
  · simp [nameOf, Own, hl]
  · simp [nameOf, Own, hl] at hy

def logOf (l : List (Sent G)) : Still.Call T ⊕ Spot G → List (RQ G)
  | .inr (.wrap m gid j q ct) => [(m, nameOf l m (gid, j, q, ct), (gid, j, q, ct))]
  | _ => []
def renDown (l : List (Sent G)) (b : Bool) :=
  Law.nest (fun (y : Still.Call T ⊕ Spot G) t => (down y t).via (rRoute (T := T) l).route) (Hop.under (V3 T) (renHost b))
theorem keep_inr (l : List (Sent G)) (b : Bool) (w : Ora T ⊕ Still.Keygen.Cell G) (u : List (RQ G)) :
    ((rRoute (T := T) l).route (Sum.inr w)).serve (Hop.under (V3 T) (renHost b)) u = (·, u) <$> call (Sum.inl (Sum.inr w)) := rfl
theorem renDown_log (l : List (Sent G)) (b : Bool) (y : Still.Call T ⊕ Spot G) (t : Still.State T) (u : List (RQ G)) :
    Leaves (fun r => r.2.2 = logOf l y ++ u) (renDown l b y (t, u)) := by
  rcases y with x | c
  · show Leaves _ ((fun r => (r.1.1, r.1.2, r.2)) <$> ((second (openHost x t)).via (rRoute l).route).serve _ u)
    rw [show (second (openHost x t) : Prog (Z3 T) (V3 T) _).via (rRoute l).route = (openHost x t).via fun w =>
      (rRoute l).route (Sum.inr w) from by simp only [second, Keygen.via_via, Keygen.via_call],
      Keygen.serve_via, Keygen.serve_still (fun w => keep_inr l b w u)]
    exact leaves_fmap (leaves_map _ fun _ => rfl)
  · cases c <;> exact fun _ => rfl

def Fine (l l' : List (Sent G)) (y : Still.Call T ⊕ Spot G) : Prop := ∀ c ∈ logOf l y, Fits l' c
theorem fine_quiet {l l' : List (Sent G)} {y : Still.Call T ⊕ Spot G} (h : Quiet y) : Fine l l' y := by
  rcases y with x | c
  · intro _ h; cases h
  · cases c <;> first | exact h.elim | (intro _ h; cases h)
theorem logged_keep {l l' : List (Sent G)} (b : Bool) {p : Mid T (β × Over G)} (hp : Asks (Fine l l') p) {P : Over G → Prop}
    (hP : Leaves (fun y => P y.2) p) (t : Still.State T) {u : List (RQ G)} (hu : Logged l' u) :
    Leaves (fun r => P r.1.2 ∧ Logged l' r.2.2) (p.serve (renDown l b) (t, u)) :=
  leaves_serve (c := Fine l l') (K := fun st => Logged l' st.2)
    (fun y st hy hk => leaves_mono (renDown_log l b y st.1 st.2) fun r e =>
      ⟨hk.1, fun c hc => by rw [e] at hc; rcases List.mem_append.1 hc with hc | hc; exacts [hy c hc, hk.2 c hc]⟩)
    hp hP (t, u) hu
theorem fine_stream {l l' : List (Sent G)} (hU : Unique l) (hl : ∀ o ∈ l, o ∈ l') {o : Sent G} (ho : o ∈ l) (j : Party G) :
    Asks (Fine l l') (streamOf 3 o j : Mid T _) := by
  simp only [streamOf, show ¬ 4 ≤ 3 by decide, false_and, if_false, le_refl, if_true]
  refine asks_bind ⟨fun c hc => ?_, fun _ => trivial⟩ fun _ => ⟨fine_quiet trivial, fun _ => trivial⟩
  simp only [logOf, List.mem_singleton] at hc; subst hc
  exact fits_mono hl (fits_read hU ho (place_ne_canon _ _ _ _))
theorem fine_offers {s : Over G} {l : List (Sent G)} (hl : s.sent = l) (hU : Unique l) (k : ℕ) (gid : Dig) (q : Party G)
    (dk : G.W.kem.DK) (b : Party G × Parcel G) : Asks (Fine l l) (offers 3 s k gid q dk b : Mid T _) := by
  subst hl
  simp only [offers, show 2 ≤ 3 by decide, if_true, show ¬ 5 ≤ 3 by decide, false_and, if_false]
  split
  next o e => exact asks_map _ (fine_stream hU (fun _ h => h) (List.mem_of_find?_eq_some e) _)
  next => exact asks_map _ (asks_mono (fun _ => fine_quiet) (plain_quiet ..))
end Rime.Estimates.Repair.Moves.Wrap
