import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Carries
/-! # The cell of h and the game that holds the move apart: the later rounds -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Padded Halves Public Stream honest)
open Graupel.Keygen.Links (Tools Order among)
open Wire (Spare Notes note)
open Rounds (Calm)
open Back.Gather (Low low)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public}
  {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {h : Party}

/-! ## Programs that ask for no fall -/
section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {G : Q' → Prop}
theorem calm_serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (c : ∀ x s, Calm G (fun _ => True) (k x s)) (p : Prog Q R α) (s : σ) :
    Calm G (fun _ => True) (p.serve k s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun a => ih a s
  | ask x f ih => exact (c x s).bind fun r => ih r.1 r.2
theorem calm_via {k : (x : Q) → Prog Q' R' (R x)} (c : ∀ x, Calm G (fun _ => True) (k x)) (p : Prog Q R α) :
    Calm G (fun _ => True) (p.via k) := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x f ih => exact (c x).bind ih
theorem calm_keeps {g : (x : Q') → σ → PMF (R' x × σ)} {I : σ → Prop} (step : ∀ x s, G x → I s → ∀ r ∈ (g x s).support, I r.2)
    {p : Prog Q' R' α} (c : Calm G (fun _ => True) p) {s} (i : I s) : ∀ r ∈ (lawWith g p s).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r m; rw [mem_lawWith_pure.1 m]; exact i
  | draw l f ih => intro r m; obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih a (c a) i r m
  | ask x f ih => intro r m; obtain ⟨a, q, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih a.1 (c.2 _) (step x s c.1 i a q) r m
end
def Mild (z : (After.Call After.ideal F T N ⊕ Stream) ⊕ Wire.Note Λ) : Prop := ∀ i, z ≠ .inl (.inl (.inl (.inl (.corrupt i))))
abbrev Still {α : Type} (p : Lower Λ T N F α) : Prop := Calm Mild (fun _ => True) p
theorem sheets_left (x) (t : Notes Λ × Low U) : sheets U (.inl x) t = (low U x t.2).map fun r => (r.1, t.1, r.2) := by
  simp only [sheets, under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem law_lower {α : Type} (p : Below T N F α) (t : Notes Λ × Low U) :
    lawWith (sheets U) (lower N p) t = (lawWith (low U) p t.2).map fun r => (r.1, t.1, r.2) := by
  rw [lower, lawWith_via]
  exact (lawWith_abs (h := low U) (fun l => (t.1, l)) (fun x l => by rw [lawWith_call, sheets_left]) p t.2).symm
theorem still_fallen {α : Type} {p : Lower Λ T N F α} (c : Still p) (t : Notes Λ × Low U) :
    ∀ r ∈ (lawWith (sheets U) p t).support, U.fallen r.2.2.2 = U.fallen t.2.2 :=
  calm_keeps (I := fun t' : Notes Λ × Low U => U.fallen t'.2.2 = U.fallen t.2.2) (fun x s m i r q => Eq.trans (by
    rcases x with (x | z) | n
    · rw [sheets_left] at q
      obtain ⟨a, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
      exact Back.Gather.Carry.calm_left (r := a) (fun j e => m j (by rw [e])) (by rw [lawWith_call]; exact q')
    · rw [sheets_left] at q
      obtain ⟨a, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
      exact Back.Gather.Carry.calm_right (r := a) (by rw [lawWith_call]; exact q')
    · obtain ⟨a, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
      have q₁ : a ∈ (lawWith (low U) (Wire.noting Λ n s.1) s.2).support := q'
      rcases n with z | _ | _ | _ <;> rw [Wire.noting] at q₁
      · cases v : s.1 z <;> rw [v] at q₁
        · obtain ⟨w, q₂, rfl⟩ := mem_lawWith_map.1 q₁; exact congrArg (fun l : Low U => U.fallen l.2) (mem_lawWith_sample.1 q₂).2
        · rw [mem_lawWith_pure.1 q₁]
      all_goals rw [mem_lawWith_pure.1 q₁]) i) c rfl
theorem still_note (x : Wire.Note Λ) : Still (T := T) (N := N) (F := F) (note x) := ⟨nofun, fun _ => trivial⟩
theorem still_relay (z) : Still (Λ := Λ) (lower N (relay T N F P z)) := by
  rcases z with z | (ω | ω | ω)
  · exact ⟨nofun, fun _ => trivial⟩
  all_goals
    simp only [relay]
    split_ifs
    exacts [trivial, ⟨nofun, fun _ => trivial⟩]
theorem still_reading (z : Wire.Cell Λ) : Still (T := T) (N := N) (F := F) (Wire.reading (relay T N F P) z) := by
  cases z; exacts [still_relay _, still_note _]
theorem still_real (w : Wire.Vault Λ) (C x) : Still (T := T) (N := N) (F := F) (w.real N (relay T N F P) C x) := by
  refine .map (calm_serve (fun x w => ?_) ..) fun _ => trivial
  rcases x with (z | z) | x
  exacts [.map (still_reading (.inl (.inl (.inl z)))) fun _ => trivial, .map (still_reading (.inl (.inr z))) fun _ => trivial,
    .map (calm_via (fun z => by
      rcases z with ((z | z) | z) | z | z
      exacts [still_reading (.inl (.inl (.inl z))), still_reading (.inl (.inr z)), still_note _, still_note _, still_note _]) _) fun _ => trivial]
theorem still_among {β : Type} [Zero β] {S : Party → Prop} {f : Party → Lower Λ T N F β} (c : ∀ j, Still (f j)) : Still (among S f) :=
  .each fun j => .ite (c j) trivial
theorem still_ordered (l : Party) (u : Stage Λ) (i r) : Still (ordered (T := T) (F := F) N loads P d b o e y l u i r) := by
  unfold ordered
  refine .bind ?_ fun _ => .bind (calm_serve (fun x w => ?_) ..) fun z => .ite trivial (.elim trivial fun p => .bind ?_ fun _ => .bind ?_ fun _ =>
    ⟨nofun, fun _ => trivial⟩)
  · rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> first | exact .ite (still_note _) trivial | trivial
  · rcases x with z | x
    · exact still_real (T := T) (N := N) (F := F) (P := P) w _ _
    cases x
    case pad i ι s x =>
      exact still_real (T := T) (N := N) (F := F) (P := P) w u.desk.fallen (.inr (.pad i ι s (if i = l ∧ ι = 23 then x + o else x)))
    case stored => exact .ite (.map (still_note _) fun _ => trivial) trivial
    case coinKey => trivial
    all_goals exact still_real (T := T) (N := N) (F := F) (P := P) w u.desk.fallen _
  · exact .map (.each fun _ => still_among fun _ => .map (.ite (.map (still_note _) fun _ => trivial) trivial) fun _ => trivial) fun _ => trivial
  · exact .map (still_among fun i => .map (still_among fun j => .map (still_real (T := T) (N := N) (F := F) (P := P) u.desk.vault _
      (.inr (.point i j true _))) fun _ => trivial) fun _ => trivial) fun _ => trivial

/-! ## Other rows, and a move -/
/-- The state with the rows H and the move m. -/
def moved (u : Stage Λ) (H : Party → Keygen.Whole.Held) (m : Option Keygen.Whole.Held) : Stage Λ :=
  ⟨{ u.desk with named := false, seats := fun j => { u.desk.seats j with held := H j } }, u.read, m⟩
theorem ordered_waits {u : Stage Λ} {i : Party} (q : (u.desk.seats i).round = 21) (l r) :
    ordered (T := T) (F := F) N loads P d b o e y l u i r = pure (none, u) := by
  have one : (primed y u.desk i r : Lower Λ T N F Unit) = pure () := by
    rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> first | exact if_neg (by omega) | rfl
  have two (a : Keygen.Links.Seat Λ) (q : a.round = 21) : a.step T N loads r = pure (none, none, a) :=
    (Keygen.Links.Counts.step_moves a r).resolve_right fun m => by omega
  rw [ordered, one, pure_bind, two _ (by exact q), serve_pure, pure_bind, if_neg fun m => nomatch m.1]
  show pure (none, ({ u with desk := { u.desk with seats := update u.desk.seats i (u.desk.seats i) } } : Stage Λ)) = _
  rw [update_eq_self]
theorem exacted_held (f) (a : Keygen.Links.Seat Λ) (x m) :
    exacted T f { a with held := x } m = ({ (exacted T f a m).1 with held := x }, (exacted T f a m).2) := by
  unfold exacted; dsimp only; split_ifs <;> rfl
theorem ordered_moved {u : Stage Λ} {H m i} (q : H i + (if i = h then Option.getD m 0 else 0) =
    (u.desk.seats i).held + if i = h then u.move.getD 0 else 0) (r) :
    ordered (T := T) (F := F) N loads P d b o e y h (moved u H m) i r = (fun z => (z.1, moved z.2 H m)) <$> ordered (T := T) (F := F) N loads P d b o e y h u i r := by
  have up (a : Keygen.Links.Seat Λ) : update (fun j => ({ u.desk.seats j with held := H j } : Keygen.Links.Seat Λ)) i { a with held := H i } =
      fun j => { update u.desk.seats i a j with held := H j } := funext fun j => by
    by_cases n : j = i
    · subst n; rw [update_self, update_self]
    · rw [update_of_ne n, update_of_ne n]
  simp only [ordered, moved, q, _root_.map_bind]
  refine bind_congr fun _ => bind_congr fun z => ?_
  refine Eq.trans (ite_congr rfl (fun _ => ?_) fun _ => ?_) (apply_ite (_ <$> ·) ..).symm
  · exact congrArg (fun s => pure (none, Stage.mk { u.desk with named := false, seats := s, vault := z.2 } _ m))
      (up { u.desk.seats i with round := 0 })
  obtain ⟨⟨a, p, c⟩, w⟩ := z
  have own := up { c with held := (u.desk.seats i).held }
  cases Option.filter (fun _ => u.desk.handle.isNone) p
  · cases a
    · dsimp only [Option.elim_none] at own ⊢; rw [own]; rfl
    · dsimp only [Option.elim_none, Option.elim_some]
      rw [update_idem, update_idem, exacted_held _ { c with held := (u.desk.seats i).held } (H i), up]
      rfl
  · simp only [Option.elim_some, _root_.map_bind, map_pure] at own ⊢
    rw [own]; rfl
/-- What an order keeps. -/
theorem ordered_keeps (l : Party) (u : Stage Λ) (i r) : Leaves (fun z => z.2.move = u.move ∧ z.2.desk.named = u.desk.named ∧
    z.2.desk.fallen = u.desk.fallen ∧ (∀ j, (z.2.desk.seats j).held = (u.desk.seats j).held) ∧ ∀ j, j ≠ i → z.2.desk.seats j = u.desk.seats j)
    (ordered (T := T) (F := F) N loads P d b o e y l u i r) := by
  have up (a : Keygen.Links.Seat Λ) (q : a.held = (u.desk.seats i).held) : (∀ j, (update u.desk.seats i a j).held = (u.desk.seats j).held) ∧
      ∀ j, j ≠ i → update u.desk.seats i a j = u.desk.seats j := ⟨fun j => by
    by_cases n : j = i
    · subst n; rw [update_self, q]
    · rw [update_of_ne n], fun _ n => update_of_ne n ..⟩
  refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun z _ => ?_
  dsimp only
  split_ifs
  on_goal 1 => exact ⟨rfl, rfl, rfl, up _ rfl⟩
  on_goal 1 => exact ⟨rfl, rfl, rfl, up _ rfl⟩
  all_goals
    cases Option.filter (fun _ => u.desk.handle.isNone) z.1.2.1
    · cases z.1.1
      · exact ⟨rfl, rfl, rfl, up _ rfl⟩
      · refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [Option.elim_none, Option.elim_some]
        rw [update_idem]
        exact up _ (by unfold exacted; split_ifs <;> rfl)
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
        Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨rfl, rfl, rfl, up _ rfl⟩
/-- The fall of j, from the answer g of the host below. -/
def felled (e : Spare) (u : Stage Λ) (j : Party) (g : State E × List (State E)) :
    Lower Λ T N F (Option (Keygen.Links.Seat Λ × State E × List (State E)) × Stage Λ) :=
  let k := u.desk; let g := (Wire.trim N g.1, g.2.map (Wire.trim N))
  (fun _ => (some (k.seats j, if (k.seats j).round = 32 then g else blank T N j), { u with desk := { k with fallen := insert j k.fallen } })) <$>
    k.shows T N 0 e j 0 g.1.secrets.share g.1.secrets.keys
theorem holding_fall (u : Stage Λ) (j : Party) : holding (T := T) (F := F) loads P d b o e y h (.fall j) u =
    if N ≤ j.val then pure (none, u) else lower N (pass T N F (.corrupt j)) >>= (·.elim (pure (none, u)) (felled e u j)) := by
  have none : ({ u with read := fun _ _ => none } : Stage Λ).handing (T := T) (F := F) N o j = pure () := by
    unfold Stage.handing; dsimp only; split_ifs <;> rfl
  simp only [holding, acting, none, pure_bind]
  by_cases q : N ≤ j.val
  · rw [if_pos q, if_pos q]; rfl
  rw [if_neg q, if_neg q, _root_.map_bind]
  refine bind_congr fun g => ?_
  cases g
  · rfl
  · simp only [Option.elim_some, bind_pure_comp]; exact Functor.map_map ..
theorem still_shows (k : Wire.Desk Λ) (j x z K) : Still (T := T) (N := N) (F := F) (k.shows T N 0 e j x z K) := by
  have last : Still (T := T) (N := N) (F := F) (if (k.seats j).round = 32 then note (.write (.inr (.inr (.coinKey j (k.seats j).hist
    (Λ.record (z, update K j 0))))) ((e.coins j).1, (e.coins j).2.1, (e.coins j).2.2.1, K j)) else pure ()) := .ite (still_note _) trivial
  unfold Wire.Desk.shows
  dsimp only
  split_ifs <;> repeat first | exact still_note _ | trivial | refine Calm.bind (.each fun _ => .ite (still_note _) trivial) fun _ => ?_ |
    refine Calm.bind (still_note _) fun _ => ?_
end Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
