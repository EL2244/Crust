import Graupel.Adaptive.Keygen.Witness.NetPlan
import Graupel.Adaptive.Keygen.Witness.NetCoins
import Graupel.Adaptive.Keygen.Witness.NetPath
/-! # Single moves of the game on the lattice engine, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure May sure_bind sure_map)
open Moulin.Engine (Crs Echo Got Steps Coins)

/-! ## Paths -/
section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z}
theorem may_mono {p : Prog Z V α} {P P' : α → Prop} (h : May g p P) (l : ∀ a, P a → P' a) : May g p P' := by
  induction p with
  | ret a => exact l a h
  | draw q k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact ih _ h
theorem may_bind {p : Prog Z V α} {f : α → Prog Z V β} {P} (h : May g p fun a => May g (f a) P) : May g (p >>= f) P :=
  let ⟨_, u, m⟩ := h.exists; m.next u
variable {h : (x : Q) → σ → Prog Z V (R x × σ)}
theorem may_serve {p : Prog Q R α} {f : α → Prog Q R β} {s P} (m : May g (p.serve h s) fun r => May g ((f r.1).serve h r.2) P) :
    May g ((p >>= f).serve h s) P := by rw [serve_seq]; exact may_bind m
theorem may_each {n : ℕ} {f : Fin n → Prog Q R α} {I : ℕ → σ → Prop} {P : Fin n → α → σ → Prop}
    (step : ∀ (i : Fin n) s, I i s → May g ((f i).serve h s) fun r =>
      I (i + 1) r.2 ∧ P i r.1 r.2 ∧ ∀ j a, j ≠ i → P j a s → P j a r.2) {s : σ} (hs : I 0 s) :
    May g ((each n f).serve h s) fun r => I n r.2 ∧ ∀ i, P i (r.1 i) r.2 := by
  induction n generalizing I s with
  | zero => exact ⟨hs, fun i => i.elim0⟩
  | succ n ih =>
    refine may_serve (may_mono (step 0 s hs) fun r u => may_serve ?_)
    refine may_mono (ih (I := fun k s => I (k + 1) s ∧ P 0 r.1 s) (P := fun i => P i.succ) (fun i s hs => may_mono (step i.succ s hs.1)
      fun y v => ⟨⟨v.1, v.2.2 0 _ (Fin.succ_ne_zero i).symm hs.2⟩, v.2.1, fun j a l => v.2.2 j.succ a (l ∘ Fin.succ_inj.1)⟩)
      ⟨u.1, u.2.1⟩) fun y v => ?_
    exact ⟨v.1.1, fun i => Fin.cases v.1.2 v.2 i⟩
theorem may_draws {p : Moulin.Engine.M α} : ∀ a ∈ (Moulin.Engine.distM 0 p).support, May g (Moulin.Engine.draws p) (· = a) := by
  induction p with
  | ret b => intro a m; exact ((PMF.mem_support_pure_iff ..).1 m).symm
  | coin n k ih => intro a m; obtain ⟨i, hi, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ⟨i, hi, ih i a m⟩
  | ask x k ih =>
    intro a m
    cases x with
    | hash x => exact ih _ a m
    | _ => obtain ⟨i, hi, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ⟨i, hi, ih i a m⟩
end

/-! ## The state after a step -/
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {s : Crs (Base N)} {g : Fixed N}
theorem party_val (most : N ≤ 128) (j : Seat N) : (Seat.party j).val = j.val := Nat.mod_eq_of_lt (j.2.trans_le most)
theorem party_inj (most : N ≤ 128) : Injective (Seat.party (N := N)) := fun a b e =>
  Fin.ext ((party_val most a).symm.trans ((congrArg Fin.val e).trans (party_val most b)))
def landed (d : Digest N) : Stop (Base N) (Option (Ends N)) → Run N | .inl a => ⟨d, none, a⟩ | .inr x => ⟨d, some (x.1.echo, x.2), none⟩
def mark : Stop (Base N) (Option (Ends N)) → Option Echo | .inl a => a.map fun _ => .final | .inr x => x.1.echo
def stepped (w : World N) (j : Seat N) (i : ℕ) (d : Digest N) (y : Stop (Base N) (Option (Ends N)) × List ℕ) : World N :=
  World.put { w with tape := update w.tape j y.2 } j i (landed d y.1) (mark y.1)
theorem landed_dg (d : Digest N) (r) : (landed d r).dg = d := by rcases r with _ | _ <;> rfl
theorem settle_eq (w : World N) (j i d p) :
    w.settle j i d p = (advance p.run (w.tape j)).map fun y => (said N y.1, stepped w j i d y) :=
  congrArg (PMF.map · _) (funext fun ⟨r, _⟩ => by rcases r with (_ | _) | _ <;> rfl)
variable (T N D F c) in
abbrev Later := (host T N (fun _ => True) D F c).S
variable (c n s) in
abbrev served := answer T N (fun _ => True) D F c n s
variable {w : World N} {u : Later T N D F c} {j : Seat N}
/-- The fallen parties. -/
abbrev down (u : Later T N D F c) : Finset Party := fallen T N F u.2.2.1

/-! ## Moves of the engine -/
theorem start_eq (good : Seat.party j ∉ down u) (room : (w.runs j).length < n) : served c n s (.start j) (w, u) =
    .draw ((advance (code N s j) (w.tape j)).map fun y => (said N y.1, stepped (w.fresh j) j (w.runs j).length [] y))
      fun r => .ret (r.1, r.2, u) := by
  refine (congrArg (_ <$> ·) (if_pos ⟨good, room⟩)).trans ?_
  rw [begin, settle_eq]
  rfl
theorem start_bad (bad : Seat.party j ∈ down u) : served c n s (.start j) (w, u) = pure (none, w, u) :=
  congrArg (_ <$> ·) (if_neg fun e => e.1 bad)
theorem reply_bad (bad : Seat.party j ∈ down u) (i r x) : served c n s (.reply j i r x) (w, u) = pure (none, w, u) := by
  have : (w.runs j)[i]?.filter (fun _ => Seat.party j ∉ fallen T N F u.2.2.1) = none :=
    Option.filter_eq_none_iff.2 fun _ _ => by simpa using bad
  simp only [served, answer, engine, this]
  rfl
theorem may_reply {i r x d e k P} (good : Seat.party j ∉ down u) (run : (w.runs j)[i]? = some ⟨d, some (e, k), none⟩)
    (takes : w.Takes (down u) j i d e r) {y}
    (m : y ∈ (advance (k ⟨r.body, x, 0, ((e.filter Opens).map fun e => g (.inr (e, root d))).getD (0, 0, 1, 0), 0, none⟩).run (w.tape j)).support)
    (h : P (said N y.1, stepped w j i (r :: d) y, u)) : May g (served c n s (.reply j i r x) (w, u)) P := by
  have : (w.runs j)[i]?.filter (fun _ => Seat.party j ∉ fallen T N F u.2.2.1) = some ⟨d, some (e, k), none⟩ := by
    rw [run]; exact Option.filter_eq_some_iff.2 ⟨rfl, by simpa using good⟩
  simp only [served, answer, engine, this, Option.elim_some]
  rw [if_pos (by exact takes)]
  have go (a : Coins (Base N)) (q : a = ((e.filter Opens).map fun e => g (.inr (e, root d))).getD (0, 0, 1, 0)) : May g
      ((fun r => (r.1, r.2, u)) <$> (sample (goes N j i r ⟨r.body, x, 0, a, 0, none⟩ ⟨d, some (e, k), none⟩ w) : Code N _)) P :=
    ⟨(said N y.1, stepped w j i (r :: d) y), by
      subst q; rw [goes, settle_eq]; exact (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩, h⟩
  generalize e.filter Opens = o at go
  cases o <;> exact go _ rfl
theorem opened_of {C e d} (t : w.Tagged C e d) : w.Opened C e d := fun j good r last _ named => ⟨d, t j good, r, last, named⟩
theorem coin_open {e d} (o : Opens e) (t : w.Opened (down u) e d) :
    served c n s (.coin e d) (w, u) = .ask (.inr (e, root d)) fun x => .ret (some x, w, u) := if_pos ⟨o, t⟩
theorem coin_shut {e d} (t : ¬ w.Opened (down u) e d) : served c n s (.coin e d) (w, u) = pure (none, w, u) := if_neg fun a => t a.2
theorem tape_eq : served c n s (.tape j) (w, u) = pure (if Seat.party j ∈ down u then w.tape j else [], w, u) := rfl

/-! ## A fall -/
/-- The state after the fall of party i. -/
def fell (u : Later T N D F c) (i : Party) : Later T N D F c :=
  (u.1, u.2.1, { u.2.2.1 with log := u.2.2.1.log.add (.corrupt i) }, u.2.2.2)
theorem mem_down {i : Party} : i ∈ down u ↔ .corrupt i ∈ u.2.2.1.log.events := mem_filter.trans (and_iff_right (mem_univ _))
theorem down_fell (i : Party) : down (fell u i) = insert i (down u) := by
  ext k
  rw [mem_insert, mem_down, mem_down]
  exact List.mem_cons.trans (or_congr_left ⟨Event.corrupt.inj, congrArg _⟩)
theorem fall_eq (most : N ≤ 128) (good : Seat.party j ∉ down u) (few : #(down u) + 1 < T) :
    served c n s (.base (.fall (Seat.party j))) (w, u) =
      pure (some (u.2.1.inside T u.1 (Seat.party j), u.2.2.1.state (Seat.party j)), w, fell u (Seat.party j)) := by
  obtain ⟨ω, r, k, l⟩ := u
  have lt : ¬ N ≤ (Seat.party j).val := by rw [party_val most]; exact not_le.2 j.2
  have ok : (model F T N).corruptible k.log (Seat.party j) ∧ ¬ k.log.Corrupt (Seat.party j) := ⟨few, by simpa [down, fallen] using good⟩
  simp only [served, answer, host, if_neg lt, signing, Model.answer, if_pos ok]
  rfl
end Graupel.Adaptive.Keygen.Net.Control
