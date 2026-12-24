import Graupel.Proof.Resharing.SigRel
import Graupel.Proof.Top.MirLogic
open Common Common.Hop Graupel.Proof
/-! # Graupel across resharing: rules for code on both sides of the simulation -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror hiding Ground seat Frame Takes Low Floor
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α α' β β' : Type}
/-- A call below that the member's host passes on as it is. -/
class Direct (x : Below (E := E) T N C) : Prop where no : ∀ j U u, x ≠ .b1 j U u
instance (r L) : Direct (E := E) (T := T) (N := N) (C := C) (.b2 r L) := ⟨nofun⟩
instance (r L) : Direct (E := E) (T := T) (N := N) (C := C) (.b3 r L) := ⟨nofun⟩
instance (r n I) : Direct (E := E) (T := T) (N := N) (C := C) (.bind r n I) := ⟨nofun⟩
instance (r i) : Direct (E := E) (T := T) (N := N) (C := C) (.b4 r i) := ⟨nofun⟩
instance (r x) : Direct (E := E) (T := T) (N := N) (C := C) (.ready r x) := ⟨nofun⟩
instance (r I m) : Direct (E := E) (T := T) (N := N) (C := C) (.w1 r I m) := ⟨nofun⟩
instance (r i) : Direct (E := E) (T := T) (N := N) (C := C) (.opens r i) := ⟨nofun⟩
instance (r i x) : Direct (E := E) (T := T) (N := N) (C := C) (.steer r i x) := ⟨nofun⟩
instance (r i) : Direct (E := E) (T := T) (N := N) (C := C) (.tell r i) := ⟨nofun⟩
instance (r i x) : Direct (E := E) (T := T) (N := N) (C := C) (.close r i x) := ⟨nofun⟩
namespace Ground
variable {G : Ground F T N C} {p : Secrets} {l : Seen E} {w : Under E T N C}

/-! ## The list of hashed inputs grows -/
theorem left_grows (x : Call E) (l : Seen E) : ∀ r ∈ (G.left p x l).support, l ⊆ r.2 := by
  intro r m
  cases x with
  | oracle z => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact List.Subset.refl _
  | hash x => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact List.subset_cons_self ..
  | prf j x => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact List.Subset.refl _
theorem val_dead {X : α → Seen E → ℝ≥0∞} (lost : ∀ x l', ¬ Apart F l' → X x l' = 0) (a : Code E α) (dead : ¬ Apart F l) :
    Hop.val (G.left p) X a l = 0 :=
  Up.val_lost (fun l => ¬ Apart F l) (fun x l d r m a => d (apart_mono (left_grows x l r m) a)) lost a l dead
theorem val_grown (X : α → Seen E → ℝ≥0∞) (a : Code E α) (l₀ : Seen E) : ∀ l, l₀ ⊆ l →
    Hop.val (G.left p) X a l ≤ Hop.val (G.left p) (fun x l' => if l₀ ⊆ l' then X x l' else 0) a l := by
  induction a with
  | ret x => intro l h; rw [val_ret, val_ret, if_pos h]
  | draw q k ih => intro l h; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b l h
  | ask x k ih => intro l h; rw [val_ask, val_ask]; exact avg_le_avg fun r m => ih _ _ (List.Subset.trans h (left_grows x l r m))

/-! ## Rules -/
section
variable {a : Code E α} {b : Mixed (E := E) T N C β} {P P₀ : α → Seen E → β → Under E T N C → Prop}
  {P' : α' → Seen E → β' → Under E T N C → Prop}
theorem Sim.pure {x y} (h : P x l y w) : G.Sim p (Pure.pure x) (Pure.pure y) l w P := fun _ _ _ e => by
  rw [val_pure, val_pure]; exact e _ _ _ _ h
theorem Sim.bind {k : α → Code E α'} {k' : β → Mixed (E := E) T N C β'} (h : G.Sim p a b l w P)
    (h' : ∀ x l' y w', P x l' y w' → G.Sim p (k x) (k' y) l' w' P') : G.Sim p (a >>= k) (b >>= k') l w P' :=
  fun X Y d e => by
    rw [val_bind, val_bind]; exact h _ _ (fun x l' u => val_dead d _ u) fun x l' y w' u => h' x l' y w' u X Y d e
theorem Sim.map {k : α → α'} {k' : β → β'} (h : G.Sim p a b l w P)
    (h' : ∀ x l' y w', P x l' y w' → P' (k x) l' (k' y) w') : G.Sim p (k <$> a) (k' <$> b) l w P' :=
  h.bind fun x l' y w' u => .pure (h' x l' y w' u)
theorem Sim.mono (h : G.Sim p a b l w P) (h' : ∀ x l' y w', P x l' y w' → P₀ x l' y w') : G.Sim p a b l w P₀ :=
  fun X Y d e => h X Y d fun _ _ _ _ u => e _ _ _ _ (h' _ _ _ _ u)
/-- A state in which two listed inputs collide is lost. -/
theorem Sim.assume (h : Apart F l → G.Sim p a b l w P) : G.Sim p a b l w P := fun X Y d e => by
  by_cases u : Apart F l
  exacts [h u X Y d e, (val_dead d a u).trans_le zero_le]
theorem Sim.grown (h : G.Sim p a b l w P) : G.Sim p a b l w fun x l' y w' => P x l' y w' ∧ l ⊆ l' ∧ Apart F l' :=
  fun X Y d e => (val_grown X a l l (List.Subset.refl _)).trans <| h _ Y (fun x l' u => by rw [d x l' u, ite_self])
    fun x l' y w' u => by
      split_ifs with m
      · by_cases v : Apart F l'
        exacts [e _ _ _ _ ⟨u, m, v⟩, (d x l' v).trans_le zero_le]
      · exact zero_le
/-- The left side first computes a value from the tables. -/
theorem Sim.left {x} {k : α → Code E α'} {b : Mixed (E := E) T N C β'} (y : Gives (G.left p) l a x)
    (h : G.Sim p (k x) b l w P') : G.Sim p (a >>= k) b l w P' := fun X Y d e => (y _ X k).trans_le (h X Y d e)
theorem Sim.right {y} {k : β → Mixed (E := E) T N C β'} {a : Code E α'} (u : Gives (G.mixed p) (G.low.up w) b y)
    (h : G.Sim p a (k y) l w P') : G.Sim p a (b >>= k) l w P' := fun X Y d e => (h X Y d e).trans_eq (u _ Y k).symm
theorem val_hash (x : HashInput E) (k : Digest → Code E α) (X) :
    Hop.val (G.left p) X (hash x >>= k) l = Hop.val (G.left p) X (k (F.hash x)) (x :: l) :=
  (val_bind ..).trans ((val_call (G.left p) (.hash x) ..).trans (avg_pure ..))
/-- The left side hashes, and lists the input. -/
theorem Sim.hash {x : HashInput E} {k : Digest → Code E α} (h : Apart F (x :: l) → G.Sim p (k (F.hash x)) b (x :: l) w P) :
    G.Sim p (Graupel.hash x >>= k) b l w P := fun X Y d e => (val_hash x k X).trans_le (Sim.assume h X Y d e)
/-- The left side draws a value that the right side does not draw. -/
theorem Sim.draw {q : PMF α'} {k : α' → Code E α} (h : ∀ v, G.Sim p (k v) b l w P) : G.Sim p (sample q >>= k) b l w P :=
  fun X Y d e => by
    rw [val_bind, val_sample]; exact (avg_le_avg fun v _ => h v X Y d e).trans (avg_const ..).le
end
/-- A loop whose rounds keep the invariant I, which may read the number of rounds that are done. -/
theorem Sim.each {n : ℕ} {a : Fin n → Code E α} {b : Fin n → Mixed (E := E) T N C β}
    (I : ℕ → Seen E → Under E T N C → Prop) (R : Fin n → α → β → Seen E → Under E T N C → Prop) (k : ℕ) (start : I k l w)
    (round : ∀ (i : Fin n) l u, I (k + i) l u → G.Sim p (a i) (b i) l u fun x l₁ y u₁ => I (k + i + 1) l₁ u₁ ∧
      R i x y l₁ u₁ ∧ ∀ j x' y', j < i → R j x' y' l u → R j x' y' l₁ u₁) :
    G.Sim p (_root_.Common.each n a) (_root_.Common.each n b) l w fun x l' y u => I (k + n) l' u ∧ ∀ i, R i (x i) (y i) l' u := by
  induction n generalizing I k l w with
  | zero => exact .pure ⟨start, fun i => i.elim0⟩
  | succ n ih =>
    refine (round 0 l w start).bind fun x t y u ⟨i0, r0, _⟩ => ?_
    refine (ih (a := fun i => a i.succ) (b := fun i => b i.succ) (fun m t u => I m t u ∧ R 0 x y t u) (fun i => R i.succ) (k + 1)
      ⟨i0, r0⟩ fun i t u ⟨h, r⟩ => ?_).bind fun x' t y' u ⟨⟨h, r⟩, rs⟩ =>
        .pure ⟨by rwa [← Nat.add_assoc, Nat.add_right_comm], Fin.cases r rs⟩
    have e : k + i.succ = k + 1 + i := by rw [Fin.val_succ]; omega
    exact (round i.succ t u (e ▸ h)).mono fun _ _ _ _ ⟨h1, h2, h3⟩ =>
      ⟨⟨e ▸ h1, h3 0 _ _ i.succ_pos r⟩, h2, fun j b b' l => h3 j.succ b b' (Fin.succ_lt_succ_iff.2 l)⟩

/-! ## Calls on the right side -/
theorem val_wide (x : Below (E := E) T N C) [d : Direct x] (Y) : Hop.val (G.mixed p) Y (wide x) (G.low.up w) = G.low.ask x Y w := by
  cases x <;> first | exact (d.no _ _ _ rfl).elim | exact val_call (G.mixed p) (Sum.inr _) ..
theorem val_start (j U u) (Y) : Hop.val (G.mixed p) Y (wide (.b1 j U u)) (G.low.up w) =
    G.low.ask (.b1 j (G.routed G.name U) (G.towardOf p U.set)) Y w := val_call (G.mixed p) (Sum.inr (.b1 j U u)) ..
theorem val_wide_bind (x : Below (E := E) T N C) [Direct x] (k : x.Reply → Mixed (E := E) T N C β) (Y) :
    Hop.val (G.mixed p) Y (wide x >>= k) (G.low.up w) = G.low.ask x (fun r s => Hop.val (G.mixed p) Y (k r) s) w :=
  (val_bind ..).trans (val_wide ..)
theorem val_own (a : Code E α) (Y) (s) : Hop.val (G.mixed p) Y (own a) s = avg (fixed (G.ans p) a) fun x => Y x s :=
  law_fixed (H := G.mixed p) (r := fun x => call (Sum.inl x)) (g := G.ans p) (fun _ _ => PMF.pure_bind ..) ..
/-- A party's own code gives the value that it has at the tables. -/
theorem gives_own {a : Code E α} {x s} (h : Yields (fixed (G.ans p) : Code E α → _) a x) : Gives (G.mixed p) s (own a) x :=
  fun _ _ k => by show Hop.val _ _ _ _ = _; rw [val_bind, val_own, h.fixed, avg_pure]
theorem own_hash (x : HashInput E) {s} : Gives (G.mixed p) s (own (Graupel.hash x)) (F.hash x) :=
  gives_own (Yields.call (G.ans p) (.hash x))
/-- The facts on an evaluation of code under which oracles and gate values read the tables. -/
structure Reads (G : Ground F T N C) (p : Secrets) {δ X : Type} (ev : Code E δ → X) : Prop where
  oracle : ∀ z, Yields ev (oracle z) (G.ora z)
  gate : ∀ j i k v t, Yields ev (call (Call.prf j (.gate i k v t))) (G.ans p (.prf j (.gate i k v t)))
theorem reads_ans {δ : Type} : G.Reads p (fixed (G.ans p) : Code E δ → _) :=
  ⟨fun z => Yields.call (G.ans p) (.oracle z), fun j i k v t => Yields.call (G.ans p) (.prf j (.gate i k v t))⟩

/-! ## Calls on the left side -/
theorem gives_oracle (z : Oracle) : Gives (G.left p) l (oracle z) (G.ora z) := fun _ _ _ =>
  (val_bind ..).trans ((val_call (G.left p) (.oracle z) ..).trans (avg_pure ..))
theorem gives_key {j x v} (h : G.key p j x = .pure v) : Gives (G.left p) l (call (Call.prf j x)) v := fun _ _ _ =>
  (val_bind ..).trans ((val_call (G.left p) (.prf j x) ..).trans ((Hyb.avg_map ..).trans (by rw [h, avg_pure])))
theorem reads_left {δ : Type} (X : δ → Seen E → ℝ≥0∞) : G.Reads p (Hop.val (G.left p) X · l) :=
  ⟨fun z => gives_oracle z _ _, fun j i k v t => gives_key (by
    simp only [key, ans]
    cases G.held j <;> rfl) _ _⟩
theorem val_coins (hp : G.held p.id = none) (s u x) (k : u.Coins → Code E α) (X) : Hop.val (G.left p) X (coins p s u x >>= k) l =
    avg (PrfInput.dist (.coins p.id s u x)) fun v => Hop.val (G.left p) X (k v) l :=
  (val_bind ..).trans ((val_call (G.left p) (.prf p.id (.coins p.id s u x)) ..).trans ((Hyb.avg_map ..).trans
    (by rw [key, hp])))
theorem Reads.digest {δ X : Type} {ev : Code E δ → X} (h : G.Reads p ev) (m : Bytes) :
    Yields ev (_root_.Common.digest shake G.table.pk m) (G.mu m) := Sign.yields_digest (fun y => h.oracle (.H y)) _ _
/-- The streams of the listed commitments. -/
theorem gives_openAll {S : Finset Party} {commit : Party → Opener → Code E (Digest × β)} (st : Party → Up.Stem)
    (f : Digest × Rounded → β) (h : ∀ j o, Gives (G.left p) l (commit j o) ((G.low.lot (st j) o).1, f (G.low.lot (st j) o).2))
    {L : ByParty Digest} (full : ∀ j ∈ S, (L j).isSome) (r : ByParty Opener) : Gives (G.left p) l (openAll S commit L r)
      ((G.low.opening S st L r).map fun y j => if j ∈ S then some (f (y j)) else none) := fun _ X => by
  have := Yields.map (ev := (Hop.val (G.left p) X · l))
    (fun y : Party → Option (Digest × β) => if ∀ j ∈ S, (y j).map (·.1) = L j then some fun j => (y j).map (·.2) else none)
    (.each (w := fun j => if j ∈ S then some ((G.low.lot (st j) ((r j).getD 0)).1, f (G.low.lot (st j) ((r j).getD 0)).2) else none)
      (f := fun j => if j ∈ S then some <$> commit j ((r j).getD 0) else Pure.pure none) fun j => by
      split_ifs; exacts [(h _ _ _ _).map _, .pure _])
  refine (?_ : _ = (G.low.opening S st L r).map fun y j => if j ∈ S then some (f (y j)) else none) ▸ this
  have e (j) (m : j ∈ S) (c : Digest) : some c = L j ↔ c = (L j).getD 0 := by
    obtain ⟨c', e⟩ := Option.isSome_iff_exists.1 (full j m); simp [e]
  by_cases a : ∀ j ∈ S, (G.low.lot (st j) ((r j).getD 0)).1 = (L j).getD 0
  · rw [Low.opening, if_pos a, if_pos fun j m => by rw [if_pos m]; exact (e j m _).2 (a j m)]
    refine congrArg some (funext fun j => ?_)
    by_cases m : j ∈ S <;> simp [m]
  · rw [Low.opening, if_neg a, if_neg fun b => a fun j m => (e j m _).1 (by simpa [m] using b j m)]; rfl

/-! ## Pads and shares -/
/-- A party's pad is its pad among the honest signers below, plus its pads toward corrupt signers. -/
theorem gives_pad {i : Party} {t : Task} (hi : G.Hides i) (mem : i ∈ t.signers ∧ G.Takes t) (m : Masked) (c : Context)
    (x : Wide.Input (setup E T N C)) (task : x.batch.task = G.task t) (name : x.name (links F T N C) = padName m c) :
    Gives (G.left (G.secrets i)) l (pad (G.secrets i) t.signers m c)
      (m.read (G.low.among x i) + m.read (G.toward i t.signers (padName m c))) := fun _ X => by
  let v (j : Party) : m.Pad := if j ∈ t.signers.erase i then (if j ∈ G.bad then
    F.prf ((G.held j).getD 0) (.pad (min i j) (max i j) m c) else
      m.read (G.spot (((G.target, G.record), padName m c), min i j, max i j))) else 0
  have := Yields.map (ev := (Hop.val (G.left (G.secrets i)) X · l)) (fun v : Party → m.Pad => ∑ j, if i < j then v j else -v j)
    (.each (w := v) (f := fun j => if j ∈ t.signers.erase i then call (Call.prf j (.pad (min i j) (max i j) m c)) else Pure.pure 0)
      fun j => by
        unfold v
        split_ifs with a b
        · obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 fun e => (hi.peers j (mem.2.2 j (mem_erase.1 a).2)).1 e b
          exact gives_key (by unfold key; rw [e]; rfl) _ _
        · exact gives_key (by
            unfold key; rw [(hi.peers j (mem.2.2 j (mem_erase.1 a).2)).2 b]; exact congrArg PMF.pure (if_pos ⟨rfl, rfl⟩)) _ _
        · exact .pure _)
  refine (?_ : (∑ j, if i < j then v j else -v j) =
    m.read (G.low.among x i) + m.read (G.toward i t.signers (padName m c))) ▸ this
  have hon : x.hon G.low.R = t.signers \ G.bad := by unfold Wide.Input.hon; rw [task]; rfl
  have spot : x.spot G.low.N = ((G.target, G.record), padName m c) := by unfold Wide.Input.spot; rw [task, name]; rfl
  let rd : Pads →+ m.Pad := ⟨⟨m.read, by cases m <;> rfl⟩, by cases m <;> exact fun _ _ => rfl⟩
  have e1 : m.read (G.low.among x i) = ∑ j, if j ∈ t.signers.erase i ∧ j ∉ G.bad then (if i < j then v j else -v j) else 0 := by
    refine (map_sum rd ..).trans (sum_congr rfl fun j _ => ?_)
    rw [hon, spot]
    by_cases a : j ∈ t.signers.erase i ∧ j ∉ G.bad
    · rw [if_pos a, if_pos ⟨mem_sdiff.2 ⟨mem.1, hi.good⟩, mem_erase.2 ⟨(mem_erase.1 a.1).1, mem_sdiff.2 ⟨(mem_erase.1 a.1).2, a.2⟩⟩⟩]
      simp only [v, if_pos a.1, if_neg a.2, Up.signed]
      split_ifs
      exacts [rfl, map_neg rd _]
    · rw [if_neg a, if_neg fun b => a ⟨mem_erase.2 ⟨(mem_erase.1 b.2).1, (mem_sdiff.1 (mem_erase.1 b.2).2).1⟩,
        (mem_sdiff.1 (mem_erase.1 b.2).2).2⟩]
      simp only [Up.signed, neg_zero, ite_self, map_zero]
  have e2 : m.read (G.toward i t.signers (padName m c)) =
      ∑ j, if j ∈ t.signers.erase i ∩ G.bad then (if i < j then v j else -v j) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine Eq.trans (b := ∑ j ∈ t.signers.erase i ∩ G.bad, let u := F.prf ((G.held j).getD 0) (.pad (min i j) (max i j) m c)
      if i < j then u else -u) (by cases m <;> rfl) (sum_congr rfl fun j a => ?_)
    simp only [v, if_pos (mem_inter.1 a).1, if_pos (mem_inter.1 a).2]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : j ∈ t.signers.erase i
  · by_cases b : j ∈ G.bad <;> simp only [a, b, mem_inter, and_self, and_true, and_false, not_true, not_false_iff, if_true, if_false,
      zero_add, add_zero]
  · simp only [a, v, mem_inter, false_and, if_false, neg_zero, ite_self, add_zero]
end Ground
end Graupel.Reshare.Mirror
