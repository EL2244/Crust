import Common.Hops.Proof.Eval
import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Common.OracleGames.Proof.ReprogramWhole
import Common.Tools.Law
import Graupel.Adaptive.Whole.Proof.Boxes
/-! # The gate: xor, tables drawn whole, and the caller of the games on hidden keys -/
noncomputable section
namespace Graupel.Falls.Gate
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {Q Z α β σ Ω : Type} {R : Q → Type} {V : Z → Type} {n : ℕ}

/-! ## Xor -/
theorem xor_val (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
theorem xor_comm (a b : Fin n → Fin 256) : xor a b = xor b a :=
  funext fun i => Fin.ext (by rw [xor, xor, xor_val, xor_val, Nat.xor_comm])
theorem xor_assoc (a b c : Fin n → Fin 256) : xor (xor a b) c = xor a (xor b c) :=
  funext fun i => Fin.ext (by simp only [xor, xor_val, Nat.xor_assoc])
theorem xor_twice (a b : Fin n → Fin 256) : xor (xor a b) b = a :=
  funext fun i => Fin.ext (by rw [xor, xor, xor_val, xor_val, Nat.xor_xor_cancel_right])
theorem xor_left (a b : Fin n → Fin 256) : xor a (xor a b) = b := by rw [xor_comm a b, xor_comm, xor_twice]
theorem foldl_xor (l : List Key) (a b : Key) : l.foldl xor (xor a b) = xor (l.foldl xor a) b := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ← ih, xor_assoc, xor_comm b, ← xor_assoc]
theorem fold_update (w : ByParty Key) (j : Party) (v : Key) : ((List.finRange 128).filterMap (update w j (some v))).foldl xor 0 =
    xor (((List.finRange 128).filterMap (update w j none)).foldl xor 0) v := by
  have all (l : List Party) (nd : l.Nodup) (m : j ∈ l) (a : Key) : (l.filterMap (update w j (some v))).foldl xor a =
      xor ((l.filterMap (update w j none)).foldl xor a) v := by
    induction l generalizing a with
    | nil => cases m
    | cons k l ih =>
      obtain ⟨no, nd⟩ := List.nodup_cons.1 nd
      by_cases e : k = j
      · subst e
        have same : l.filterMap (update w k (some v)) = l.filterMap (update w k none) :=
          List.filterMap_congr fun i u => by rw [update_of_ne (ne_of_mem_of_not_mem u no), update_of_ne (ne_of_mem_of_not_mem u no)]
        rw [List.filterMap_cons_some (update_self ..), List.filterMap_cons_none (update_self ..), List.foldl_cons, same, foldl_xor]
      · have m' : j ∈ l := (List.mem_cons.1 m).resolve_left fun u => e u.symm
        rw [List.filterMap_cons, List.filterMap_cons, update_of_ne e, update_of_ne e]
        cases w k
        · exact ih nd m' a
        · exact ih nd m' _
  exact all _ (List.nodup_finRange _) (List.mem_finRange _) 0
theorem edge_inj {d d' : Digest} {i i' j j' : Party} (h : edgeOf d i j = edgeOf d' i' j') : d = d' ∧ i = i' ∧ j = j' := by
  simp only [edgeOf, Prod.mk.injEq] at h
  obtain ⟨⟨a, b⟩, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  rcases le_total i j with u | u <;> rcases le_total i j' with v | v <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, u, v] at a b <;> first | exact a | exact b | exact a.trans b | exact b.trans a
/-- The xor of the values of v for the key of i, over the signers P. -/
def total (v : Edge → Option Key) (d : Digest) (i : Party) (P : Finset Party) : Key :=
  ((List.finRange 128).filterMap fun j => if j ∈ P then v (edgeOf d i j) else none).foldl xor 0
theorem total_congr {v v' : Edge → Option Key} {d i P} (h : ∀ j ∈ P, v (edgeOf d i j) = v' (edgeOf d i j)) :
    total v d i P = total v' d i P := by
  unfold total; congr 2; funext j; split_ifs with m; exacts [h j m, rfl]
/-- One value may be taken out. -/
theorem total_take {v w : Edge → Option Key} {d i P j u} (m : j ∈ P) (hv : v (edgeOf d i j) = some u) (hw : w (edgeOf d i j) = none)
    (h : ∀ k ∈ P, k ≠ j → v (edgeOf d i k) = w (edgeOf d i k)) : total v d i P = xor (total w d i P) u := by
  have := fold_update (fun k => if k ∈ P then w (edgeOf d i k) else none) j u
  have a : (fun k => if k ∈ P then v (edgeOf d i k) else none) = update (fun k => if k ∈ P then w (edgeOf d i k) else none) j (some u) := by
    funext k; by_cases e : k = j
    · subst e; simp [m, hv]
    · rw [update_of_ne e]; split_ifs with c; exacts [h k c e, rfl]
  have b : update (fun k => if k ∈ P then w (edgeOf d i k) else none) j none = fun k => if k ∈ P then w (edgeOf d i k) else none :=
    update_eq_self_iff.2 (by simp [hw])
  rw [total, total, a, this, b]

/-! ## Tables drawn whole -/
theorem lazy_full (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (p : Prog Z V α) : lazy ν p (fun z => some (g z)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (lazy_ask_some k rfl).trans (ih _)
theorem lazy_whole {A : Type} [Fintype A] [Nonempty A] [Finite Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
    {ν : (z : Z) → PMF (V z)} (hν : ∀ z, ν z = unif (V z)) (tab : A ≃ ((z : Z) → V z)) (p : Prog Z V α) :
    lazy ν p (fun _ => none) = (unif A).bind fun a => fixed (tab a) p := by
  have := Fintype.ofFinite Z
  rw [← Moment.fill_all (e := id) injective_id hν (fun _ => rfl) (fun g z => some (g z)) (fun _ _ => rfl)
    (fun _ z h => (h z rfl).elim) p, Reprogram.unif_equiv tab fun g => fixed g p]
  exact congrArg _ (funext fun g => lazy_full ν g p)
theorem box_whole {A : Type} [Fintype A] [Nonempty A] [Finite Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
    {ν : (z : Z) → PMF (V z)} (hν : ∀ z, ν z = unif (V z)) (tab : A ≃ ((z : Z) → V z)) (s : σ)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (B : Caller R) : (Hop.box ν s h ok).chance B =
    (mean (unif A) fun a => val (fun x s => fixed (tab a) (h x s)) (fun (b : Bool) s => ind (b ∧ ok s)) (B ()) s).toReal := by
  rw [Hop.box, chance_on, lazy_whole hν tab, bind_true]
  congr 2; funext a
  refine (fixed_run (tab a) h (fun b s => pure (b && decide (ok s))) (B ()) s).trans ?_
  congr 1; funext b s
  by_cases c : b ∧ ok s
  · rw [ind_pos c]; simp [fixed_pure, c.1, c.2]
  · rw [ind_neg c]; cases b <;> simp_all [fixed_pure]

/-- One value of a uniform function may be drawn again. -/
theorem redraw {H N : Type} [Fintype H] [DecidableEq H] [Fintype N] [Nonempty N] (h : H) (F : (H → N) → ℝ≥0∞) :
    mean (unif (H → N)) F = mean (unif N) fun n => mean (unif (H → N)) fun f => F (update f h n) := by
  have e := congrArg (mean · F) (Reprogram.unif_update (Y := N) h PMF.pure)
  simp only [mean_bind, mean_pure] at e
  exact e.symm

/-! ## Sums over a set of tables -/
/-- The sum of F over the tables that meet C. -/
def mass (C : Ω → Prop) (F : Ω → ℝ≥0∞) : ℝ≥0∞ := ∑' g, ind (C g) * F g
theorem mass_congr {C C' : Ω → Prop} {F F' : Ω → ℝ≥0∞} (h : ∀ g, C g ↔ C' g) (h' : ∀ g, C g → F g = F' g) : mass C F = mass C' F' :=
  tsum_congr fun g => by
    rw [← ind_congr (h g)]
    by_cases c : C g; exacts [by rw [h' g c], by simp [ind_neg c]]
theorem mass_const (C : Ω → Prop) (c : ℝ≥0∞) : mass C (fun _ => c) = mass C 1 * c := by
  simp only [mass, Pi.one_apply, mul_one, ENNReal.tsum_mul_right]
theorem mass_mean (C : Ω → Prop) (p : PMF β) (F : β → Ω → ℝ≥0∞) :
    mass C (fun g => mean p fun b => F b g) = mean p fun b => mass C (F b) := by
  simp only [mass, mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm.trans (tsum_congr fun b => tsum_congr fun g => mul_left_comm ..)
theorem mass_fibres (C : Ω → Prop) (f : Ω → Key) (F : Key → Ω → ℝ≥0∞) :
    mass C (fun g => F (f g) g) = ∑' u, mass (fun g => C g ∧ f g = u) (F u) := by
  unfold mass
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun g => ?_
  rw [tsum_eq_single (f g) fun u h => by rw [ind_neg fun c => h c.2.symm, zero_mul]]
  simp only [and_true]
/-- If shifts that keep C move f by any amount, then f is uniform on C. -/
theorem mass_split {C : Ω → Prop} {f : Ω → Key} (shift : Key → Ω → Ω) (inv : ∀ δ, Involutive (shift δ))
    (keep : ∀ δ g, C g → C (shift δ g)) (move : ∀ δ g, f (shift δ g) = xor (f g) δ) {F : Key → Ω → ℝ≥0∞} {B : Key → ℝ≥0∞}
    (h : ∀ u, mass (fun g => C g ∧ f g = u) (F u) ≤ mass (fun g => C g ∧ f g = u) 1 * B u) :
    mass C (fun g => F (f g) g) ≤ mass C 1 * mean (unif Key) B := by
  have same (u) : mass (fun g => C g ∧ f g = u) 1 = mass (fun g => C g ∧ f g = 0) 1 := by
    unfold mass
    rw [← (inv u).toPerm.tsum_eq]
    refine tsum_congr fun g => congrArg (· * 1) (ind_congr ?_)
    show C (shift u g) ∧ f (shift u g) = u ↔ _
    rw [move]
    refine and_congr ⟨fun c => inv u g ▸ keep u _ c, keep u g⟩ ⟨fun e => ?_, fun e => ?_⟩
    · have := congrArg (xor · u) e
      simp only [xor_twice] at this
      rw [this, ← xor_twice (0 : Key) u, xor_comm 0 u]
      exact congrArg (xor · u) (funext fun i => Fin.ext (by rw [xor, xor_val]; exact (Nat.xor_zero _).symm))
    · rw [e, xor_comm]; exact funext fun i => Fin.ext (by rw [xor, xor_val]; exact Nat.xor_zero _)
  have all : mass C 1 = Fintype.card Key * mass (fun g => C g ∧ f g = 0) 1 := by
    refine (mass_fibres C f fun _ => 1).trans ?_
    simp only [same, tsum_fintype, sum_const, card_univ, nsmul_eq_mul]
  rw [mass_fibres, all, mean_unif, mul_comm (Fintype.card Key : ℝ≥0∞), mul_assoc,
    ENNReal.mul_div_cancel (by simp) (by simp), mul_sum, tsum_fintype]
  exact sum_le_sum fun u _ => same u ▸ h u
theorem mean_le_of_mass [Fintype Ω] [Nonempty Ω] {F : Ω → ℝ≥0∞} {c : ℝ≥0∞} (h : mass (fun _ => True) F ≤ mass (fun _ : Ω => True) 1 * c) :
    mean (unif Ω) F ≤ c := by
  simp only [mass, ind_true, one_mul, Pi.one_apply, tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [mean_unif]
  exact ENNReal.div_le_of_le_mul' h

/-! ## The caller of the games on hidden keys -/
/-- The handle of a key, and the rest of a call of the gate's oracle. -/
abbrev Handle := Digest × Party
abbrev Rest := Digest × Party × Attempt
abbrev may (h : Handle) (x : Rest) : Prop := h = (x.1, x.2.1)
abbrev Below := Prog (Keyed.Call Key may) (Keyed.Call.Reply (N := Key) (fun _ => Opener) may)
/-- The record of the real game, with the values that were shown. -/
abbrev Mid := Record × (Edge → Option Key)
/-- e is the last value that is not shown for the key of a message that waits. -/
def Record.Last (s : Record) (e : Edge) : Prop := ∃ y ∈ s.star e.2.1 e.2.2, ∃ j ∈ y.1.erase e.2.2, e = edgeOf e.2.1 e.2.2 j ∧
  ∀ k ∈ (y.1.erase e.2.2).erase j, s.read (edgeOf e.2.1 e.2.2 k)
/-- The other signers of such a message. -/
def Record.others (s : Record) (d : Digest) (i : Party) : Finset Party := ((s.star d i).elim ∅ (·.1)).erase i
/-- A new value is uniform, or solved from the hidden key if it is the last one. -/
def midEdge (e : Edge) (m : Mid) : Below (Key × Mid) := (m.2 e).elim
  ((fun u => (u, m.1.show e, update m.2 e (some u))) <$> if m.1.Last e then
    (xor (total m.2 e.2.1 e.2.2 (m.1.others e.2.1 e.2.2))) <$> call (Keyed.Call.show (e.2.1, e.2.2)) else sample (unif Key))
  fun u => pure (u, m.1.show e, m.2)
def midEdges (e : Party → Edge) : List Party → Mid → Below (ByParty Key × Mid)
  | [], m => pure (fun _ => none, m)
  | j :: l, m => midEdge (e j) m >>= fun r => (fun t => (update t.1 j (some r.1), t.2)) <$> midEdges e l r.2
/-- A value for the key of i is not shown. -/
def Record.Waits (s : Record) (d : Digest) (i : Party) (P : Finset Party) : Prop := ∃ j ∈ P.erase i, ¬ s.read (edgeOf d i j)
/-- The record after a message, before its values are shown. -/
def Record.post (s : Record) (d : Digest) (i : Party) (P : Finset Party) (I : Finset Attempt) (r : Attempt → Opener) : Record :=
  let s' := { s with sent := (d, i) :: s.sent, bad := s.bad || decide ((d, i) ∈ s.sent) }
  if s.Waits d i P then { s' with star := update s.star d (update (s.star d) i (some (P, fun a => if a ∈ I then some (r a) else none))) }
  else { s' with bad := s'.bad || decide (∃ a ∈ I, s.freed d i a ≠ some (r a)) }
def Record.release (s : Record) (d : Digest) (i : Party) (a : Attempt) (o : Opener) : Record := { s with
  freed := update s.freed d (update (s.freed d) i (update (s.freed d i) a (some o))), bad := s.bad || (s.freed d i a).isSome }
/-- The masks of a message. -/
def midMask (m : Mid) (d : Digest) (i : Party) (P : Finset Party) (a : Attempt) : Below Opener :=
  if m.1.Waits d i P then call (Keyed.Call.eval (d, i) (d, i, a) rfl) else call (Keyed.Call.ask (total m.2 d i (P.erase i)) (d, i, a))
def mid : (x : Call) → Mid → Below (x.Reply × Mid)
  | .ask d i κ a, m => (·, m) <$> call (Keyed.Call.ask κ (d, i, a))
  | .edge e, m => midEdge e m
  | .send d i P I r, m => (each 56 fun a => if a ∈ I then (fun u => some (xor (r a) u)) <$> midMask m d i P a else pure none) >>= fun y =>
      (fun t => ((y, t.1), t.2)) <$> midEdges (fun j => edgeOf d j i) (P.erase i).sort (m.1.post d i P I r, m.2)
  | .free d i a o, m => pure ((), m.1.release d i a o, m.2)
def caller (B : Caller Call.Reply) : Caller (Keyed.Call.Reply (N := Key) (fun _ => Opener) may) :=
  fun _ => (fun r => r.1 && !r.2.1.bad) <$> (B ()).serve mid (.start, fun _ => none)

theorem show_star (s : Record) (e : Edge) : (s.show e).star = s.star := by unfold Record.show; split_ifs <;> rfl
theorem show_sent (s : Record) (e : Edge) : (s.show e).sent = s.sent := by unfold Record.show; split_ifs <;> rfl
theorem show_freed (s : Record) (e : Edge) : (s.show e).freed = s.freed := by unfold Record.show; split_ifs <;> rfl
theorem show_read (s : Record) (e e' : Edge) : (s.show e).read e' ↔ e' = e ∨ s.read e' := by
  unfold Record.show
  split_ifs with h
  · exact ⟨.inr, fun c => c.elim (· ▸ h) id⟩
  · by_cases c : e' = e
    · subst c; simp
    · simp [c]
theorem show_bad {s : Record} (h : s.bad) (e : Edge) : (s.show e).bad := by unfold Record.show; split_ifs <;> simp [h]
theorem shows_bad {s : Record} (h : s.bad) (e : Party → Edge) (l : List Party) : (l.foldl (fun s j => s.show (e j)) s).bad := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih => exact ih (show_bad h _)
theorem send_bad {s : Record} {d i P I r} (h : s.bad ∨ (d, i) ∈ s.sent) : (s.post d i P I r).bad := by
  unfold Record.post; rcases h with h | h <;> split_ifs <;> simp [h]
/-- What the two records keep in step. -/
structure Fits (m : Mid) : Prop where
  read : ∀ e, m.1.read e ↔ (m.2 e).isSome
  sent : ∀ d i, (m.1.star d i).isSome → (d, i) ∈ m.1.sent
theorem Fits.old {m : Mid} (h : Fits m) {e u} (o : m.2 e = some u) : m.1.show e = m.1 := if_pos ((h.read e).2 (by simp [o]))
theorem Fits.new {m : Mid} (h : Fits m) (e u) : Fits (m.1.show e, update m.2 e (some u)) := by
  refine ⟨fun e' => (show_read ..).trans ?_, fun d i c => show_sent m.1 e ▸ h.sent d i (show_star m.1 e ▸ c)⟩
  by_cases c : e' = e
  · subst c; simp
  · simp [c, h.read]
theorem Fits.send {m : Mid} (h : Fits m) (d i P I r) : Fits (m.1.post d i P I r, m.2) := by
  unfold Record.post
  split_ifs
  · refine ⟨h.read, fun d' i' c => ?_⟩
    by_cases e : (d', i') = (d, i)
    · exact e ▸ List.mem_cons_self
    refine List.mem_cons_of_mem _ (h.sent d' i' ?_)
    by_cases a : d' = d
    · subst a
      have b : i' ≠ i := fun b => e (b ▸ rfl)
      simpa [update_of_ne b] using c
    · simpa [update_of_ne a] using c
  · exact ⟨h.read, fun d' i' c => List.mem_cons_of_mem _ (h.sent d' i' c)⟩
end Graupel.Falls.Gate
