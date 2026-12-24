import Graupel.Turns.Whole.Proof.MirRel
open Common Common.Hop Graupel.Proof
/-! Graupel with tokens: rules for code on both sides of the simulation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α α' β β' : Type}
theorem apart_mono {l l' : Seen E} (h : l ⊆ l') (a : Apart F l') : Apart F l := fun x m y m' => a x (h m) y (h m')
theorem hash_lift (h : Wide.Tokens.HashIn (setup E Z C)) : (links F Z C).hash h = F.hash (hashed F Z C h) := rfl

/-! ## Graupel's code within the scheme's code -/
theorem old_bind (a : Graupel.Code E α) (k : α → Graupel.Code E β) : old (a >>= k) = old a >>= fun x => old (k x) :=
  Hop.via_bind ..
theorem old_map (f : α → β) (a : Graupel.Code E α) : old (f <$> a) = f <$> old a := Hop.via_map ..
theorem old_pure (x : α) : old (pure x : Graupel.Code E α) = pure x := rfl
theorem old_sample (q : PMF α) : old (sample q : Graupel.Code E α) = sample q := rfl
theorem old_ite (c : Prop) [Decidable c] (a b : Graupel.Code E α) : old (if c then a else b) = if c then old a else old b :=
  apply_ite ..
theorem old_each {n : ℕ} (f : Fin n → Graupel.Code E α) : old (each n f) = each n fun i => old (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, old_bind, old_pure, ih]
namespace Ground
variable {G : Ground F Z C} {p : Secrets} {l : Seen E} {w : Under E Z C}

/-! ## The list of hashed inputs grows -/
theorem left_grows (x : Call E ⊕ Extra) (l : Seen E) : ∀ r ∈ (G.left p x l).support, l ⊆ r.2 := by
  intro r m
  rcases x with (_ | _ | _) | _ | _ | _ | _
  case inl.prf | inr.prf => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact List.Subset.refl _
  case inl.hash | inr.hash => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact List.subset_cons_self ..
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact List.Subset.refl _
theorem val_dead {X : α → Seen E → ℝ≥0∞} (lost : ∀ x l', ¬ Apart F l' → X x l' = 0) (a : Code E α) (dead : ¬ Apart F l) :
    Hop.val (G.left p) X a l = 0 :=
  Up.val_lost (fun l => ¬ Apart F l) (fun x l d r m a => d (apart_mono (left_grows x l r m) a)) lost a l dead
theorem val_grown (X : α → Seen E → ℝ≥0∞) (a : Code E α) (l₀ : Seen E) : ∀ l, l₀ ⊆ l →
    Hop.val (G.left p) X a l ≤ Hop.val (G.left p) (fun x l' => if l₀ ⊆ l' then X x l' else 0) a l := by
  induction a with
  | ret x => intro l h; rw [val_ret, val_ret, if_pos h]
  | draw q k ih => intro l h; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b l h
  | ask x k ih => intro l h; rw [val_ask, val_ask]; exact avg_le_avg fun r m => ih _ _ (List.Subset.trans h (left_grows x l r m))
variable (G p) in
/-- The host of Graupel's code in the ideal game. -/
def plain (x : Call E) (l : Seen E) : PMF (x.Ans × Seen E) := G.left p (.inl x) l
theorem val_old (X : α → Seen E → ℝ≥0∞) (a : Graupel.Code E α) : ∀ l, Hop.val (G.left p) X (old a) l = Hop.val (G.plain p) X a l := by
  induction a with
  | ret a => exact fun s => (val_pure ..).trans (val_pure _ X a s).symm
  | draw q k ih => exact fun s => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask y k ih =>
    exact fun s => (val_bind ..).trans ((val_call (G.left p) (.inl y) ..).trans
      ((congrArg _ (funext fun u => ih _ _)).trans (val_ask (G.plain p) X y k s).symm))
theorem gives_old {a : Graupel.Code E α} {x} (h : Gives (G.plain p) l a x) : Gives (G.left p) l (old a) x := fun _ _ k => by
  show Hop.val _ _ _ _ = _; rw [val_bind, val_old, val_yields (h _ _)]

/-! ## Rules -/
section
variable {a : Code E α} {b : Mixed (E := E) Z C β} {P P₀ : α → Seen E → β → Under E Z C → Prop}
  {P' : α' → Seen E → β' → Under E Z C → Prop}
theorem Sim.pure {x y} (h : P x l y w) : G.Sim p (Pure.pure x) (Pure.pure y) l w P := fun _ _ _ e => by
  rw [val_pure, val_pure]; exact e _ _ _ _ h
theorem Sim.bind {k : α → Code E α'} {k' : β → Mixed (E := E) Z C β'} (h : G.Sim p a b l w P)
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
theorem Sim.left {x} {k : α → Code E α'} {b : Mixed (E := E) Z C β'} (y : Gives (G.left p) l a x)
    (h : G.Sim p (k x) b l w P') : G.Sim p (a >>= k) b l w P' := fun X Y d e => (y _ X k).trans_le (h X Y d e)
theorem Sim.right {y} {k : β → Mixed (E := E) Z C β'} {a : Code E α'} (u : Gives (G.mixed p) (G.low.up w) b y)
    (h : G.Sim p a (k y) l w P') : G.Sim p a (b >>= k) l w P' := fun X Y d e => (h X Y d e).trans_eq (u _ Y k).symm
theorem val_hash (x : HashInput E) (k : Digest → Code E α) (X) :
    Hop.val (G.left p) X (old (hash x) >>= k) l = Hop.val (G.left p) X (k (F.hash (.inl x))) (.inl x :: l) :=
  (val_bind ..).trans ((val_call (G.left p) (.inl (.hash x)) ..).trans (avg_pure ..))
theorem val_named (x : Named) (k : Digest → Code E α) (X) :
    Hop.val (G.left p) X (new (.hash x) >>= k) l = Hop.val (G.left p) X (k (F.hash (.inr x))) (.inr x :: l) :=
  (val_bind ..).trans ((val_call (G.left p) (.inr (.hash x)) ..).trans (avg_pure ..))
/-- The left side hashes, and lists the input. -/
theorem Sim.hash {x : HashInput E} {k : Digest → Code E α}
    (h : Apart F (.inl x :: l) → G.Sim p (k (F.hash (.inl x))) b (.inl x :: l) w P) :
    G.Sim p (old (Graupel.hash x) >>= k) b l w P := fun X Y d e => (val_hash x k X).trans_le (Sim.assume h X Y d e)
theorem Sim.hashOld {x : HashInput E} {k : Digest → Graupel.Code E α}
    (h : Apart F (.inl x :: l) → G.Sim p (old (k (F.hash (.inl x)))) b (.inl x :: l) w P) :
    G.Sim p (old (Graupel.hash x >>= k)) b l w P := old_bind (Graupel.hash x) k ▸ Sim.hash h
theorem Sim.named {x : Named} {k : Digest → Code E α}
    (h : Apart F (.inr x :: l) → G.Sim p (k (F.hash (.inr x))) b (.inr x :: l) w P) :
    G.Sim p (new (.hash x) >>= k) b l w P := fun X Y d e => (val_named x k X).trans_le (Sim.assume h X Y d e)
/-- The left side draws a value that the right side does not draw. -/
theorem Sim.draw {q : PMF α'} {k : α' → Code E α} (h : ∀ v, G.Sim p (k v) b l w P) : G.Sim p (sample q >>= k) b l w P :=
  fun X Y d e => by
    rw [val_bind, val_sample]; exact (avg_le_avg fun v _ => h v X Y d e).trans (avg_const ..).le
end
/-- A loop whose rounds keep the invariant I, which may read the number of rounds that are done. -/
theorem Sim.each {n : ℕ} {a : Fin n → Code E α} {b : Fin n → Mixed (E := E) Z C β}
    (I : ℕ → Seen E → Under E Z C → Prop) (R : Fin n → α → β → Seen E → Under E Z C → Prop) (k : ℕ) (start : I k l w)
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
theorem val_wide (x : Below (E := E) Z C) (Y) : Hop.val (G.mixed p) Y (wide x) (G.low.up w) = G.low.ask x Y w :=
  val_call (G.mixed p) (Sum.inr x) ..
theorem val_wide_bind (x : Below (E := E) Z C) (k : x.Reply → Mixed (E := E) Z C β) (Y) :
    Hop.val (G.mixed p) Y (wide x >>= k) (G.low.up w) = G.low.ask x (fun r s => Hop.val (G.mixed p) Y (k r) s) w :=
  (val_bind ..).trans (val_wide ..)
theorem val_own (a : Code E α) (Y) (s) : Hop.val (G.mixed p) Y (own a) s = avg (fixed (G.ans p) a) fun x => Y x s :=
  law_fixed (H := G.mixed p) (r := fun x => call (Sum.inl x)) (g := G.ans p) (fun _ _ => PMF.pure_bind ..) ..
/-- A party's own code gives the value that it has at the tables. -/
theorem gives_own {a : Code E α} {x s} (h : Yields (fixed (G.ans p) : Code E α → _) a x) : Gives (G.mixed p) s (own a) x :=
  fun _ _ k => by show Hop.val _ _ _ _ = _; rw [val_bind, val_own, h.fixed, avg_pure]
variable (G p) in
/-- The answers to the calls of Graupel's code above the layer. -/
def basic (x : Call E) : x.Ans := G.ans p (.inl x)
theorem fixed_old (a : Graupel.Code E α) : fixed (G.ans p) (old a) = fixed (G.basic p) a := by
  induction a with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem yields_old {δ : Type} {a : Graupel.Code E α} {x} (h : Yields (fixed (G.basic p) : Graupel.Code E α → _) a x) :
    Yields (fixed (G.ans p) : Code E δ → _) (old a) x := .of_fixed ((fixed_old a).trans h.fixed)
theorem own_old {a : Graupel.Code E α} {x s} (h : Yields (fixed (G.basic p) : Graupel.Code E α → _) a x) :
    Gives (G.mixed p) s (own (old a)) x := gives_own (yields_old h)
theorem own_hash (x : HashInput E) {s} : Gives (G.mixed p) s (own (old (Graupel.hash x))) (F.hash (.inl x)) :=
  own_old (Yields.call (G.basic p) (.hash x))
theorem own_named (x : Named) {s} : Gives (G.mixed p) s (own (new (.hash x))) (F.hash (.inr x)) :=
  gives_own (Yields.call (G.ans p) (.inr (.hash x)))
/-- Under this evaluation of Graupel's code, oracles read the tables. -/
structure Reads (G : Ground F Z C) {δ X : Type} (ev : Graupel.Code E δ → X) : Prop where
  oracle : ∀ z, Yields ev (oracle z) (G.ora (.inl z))
theorem reads_basic {δ : Type} : G.Reads (fixed (G.basic p) : Graupel.Code E δ → _) := ⟨fun z => Yields.call (G.basic p) (.oracle z)⟩
/-- Under this evaluation of the scheme's code, gate values, approvals and masks read the tables. -/
structure Masks (G : Ground F Z C) (p : Secrets) {δ X : Type} (ev : Code E δ → X) : Prop where
  gate : ∀ j i k v t, Yields ev (call (Sum.inl (Call.prf j (.gate i k v t)))) (G.kept p j (.inl (.gate i k v t)))
  approval : ∀ j x, Yields ev (new (.approval j x)) (G.approval p j x)
  mask : ∀ q, Yields ev (new (.mask q)) (G.ora (.inr q))
theorem masks_ans {δ : Type} : G.Masks p (fixed (G.ans p) : Code E δ → _) :=
  ⟨fun j i k v t => Yields.call (G.ans p) (.inl (.prf j (.gate i k v t))), fun j x => Yields.call (G.ans p) (.inr (.approval j x)),
    fun q => Yields.call (G.ans p) (.inr (.mask q))⟩

/-! ## Calls on the left side -/
theorem gives_oracle (z : Graupel.Oracle) : Gives (G.plain p) l (oracle z) (G.ora (.inl z)) := fun _ _ _ =>
  (val_bind ..).trans ((val_call (G.plain p) (.oracle z) ..).trans (avg_pure ..))
theorem gives_key {j x v} (h : G.key p j (.inl x) = .pure v) : Gives (G.plain p) l (call (Call.prf j x)) v := fun _ _ _ =>
  (val_bind ..).trans ((val_call (G.plain p) (.prf j x) ..).trans ((Hyb.avg_map ..).trans (by rw [h]; exact avg_pure ..)))
theorem gives_keyed {j x v} (h : G.key p j (.inr x) = .pure v) : Gives (G.left p) l (new (.prf j x)) v := fun _ _ _ =>
  (val_bind ..).trans ((val_call (G.left p) (.inr (.prf j x)) ..).trans ((Hyb.avg_map ..).trans (by rw [h]; exact avg_pure ..)))
theorem reads_plain {δ : Type} (X : δ → Seen E → ℝ≥0∞) : G.Reads (Hop.val (G.plain p) X · l) := ⟨fun z => gives_oracle z _ _⟩
theorem masks_left {δ : Type} (X : δ → Seen E → ℝ≥0∞) : G.Masks p (Hop.val (G.left p) X · l) :=
  ⟨fun j i k v t => gives_old (a := call (Call.prf j (.gate i k v t))) (gives_key (by
    by_cases b : j ∈ C
    exacts [(if_pos b).trans (congrArg PMF.pure (if_pos b).symm), (if_neg b).trans (congrArg PMF.pure (if_neg b).symm)])) _ _,
    fun j x _ => (val_bind ..).trans ((val_call (G.left p) (.inr (.approval j x)) ..).trans (avg_pure ..)),
    fun q _ => (val_bind ..).trans ((val_call (G.left p) (.inr (.mask q)) ..).trans (avg_pure ..))⟩
theorem val_coins (hp : p.id ∉ C) (s u x) (k : u.Coins → Graupel.Code E α) (X) : Hop.val (G.plain p) X (coins p s u x >>= k) l =
    avg (PrfInput.dist (.coins p.id s u x)) fun v => Hop.val (G.plain p) X (k v) l :=
  (val_bind ..).trans ((val_call (G.plain p) (.prf p.id (.coins p.id s u x)) ..).trans ((Hyb.avg_map ..).trans
    (by rw [key, if_neg hp])))
theorem val_drawn (hp : p.id ∉ C) (s u x) (k : u.Coins → Code E α) (X) : Hop.val (G.left p) X (old (coins p s u x) >>= k) l =
    avg (PrfInput.dist (.coins p.id s u x)) fun v => Hop.val (G.left p) X (k v) l :=
  (val_bind ..).trans ((val_call (G.left p) (.inl (.prf p.id (.coins p.id s u x))) ..).trans ((Hyb.avg_map ..).trans
    (by rw [key, if_neg hp])))
theorem val_token (hp : p.id ∉ C) (s T x) (k : Token T → Code E α) (X) :
    Hop.val (G.left p) X (new (.prf p.id (.token p.id s T x)) >>= k) l = avg (unif (Token T)) fun v => Hop.val (G.left p) X (k v) l :=
  (val_bind ..).trans ((val_call (G.left p) (.inr (.prf p.id (.token p.id s T x))) ..).trans ((Hyb.avg_map ..).trans
    (by rw [key, if_neg hp])))
theorem Reads.digest {δ X : Type} {ev : Graupel.Code E δ → X} (h : G.Reads ev) (m : Bytes) :
    Yields ev (_root_.Common.digest shake G.table.pk m) (G.mu m) := Sign.yields_digest (fun y => h.oracle (.H y)) _ _
/-- The streams of the listed commitments. -/
theorem gives_openAll {S : Finset Party} {commit : Party → Opener → Graupel.Code E (Digest × β)} (st : Party → Up.Stem)
    (f : Digest × Rounded → β) (h : ∀ j o, Gives (G.plain p) l (commit j o) ((G.low.lot (st j) o).1, f (G.low.lot (st j) o).2))
    {L : ByParty Digest} (full : ∀ j ∈ S, (L j).isSome) (r : ByParty Opener) : Gives (G.plain p) l (openAll S commit L r)
      ((G.low.opening S st L r).map fun y j => if j ∈ S then some (f (y j)) else none) := fun _ X => by
  have := Yields.map (ev := (Hop.val (G.plain p) X · l))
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
/-- The signed sum over all other members splits into the honest and the corrupt ones. -/
theorem sum_pads {V : Type} [AddCommGroup V] (rd : Pads →+ V) {i : Party} {t : Task} (hi : i ∉ C) (mem : i ∈ t.signers)
    (x : Wide.Tokens.Input (setup E Z C)) (task : x.batch.task = G.task t) (u v : Party → V)
    (hv : ∀ j, v j = if j ∈ t.signers.erase i then (if j ∈ C then u j
      else rd (G.spot (((0, 0), x.name (links F Z C)), min i j, max i j))) else 0) :
    (∑ j, if i < j then v j else -v j) = rd (G.low.among x i) + ∑ j ∈ t.signers.erase i ∩ C, if i < j then u j else -u j := by
  have hon : x.hon G.low.R = t.signers \ C := by unfold Wide.Tokens.Input.hon; rw [task]; rfl
  have spot : x.spot G.low.N = ((0, 0), x.name (links F Z C)) := by unfold Wide.Tokens.Input.spot; rw [task]; rfl
  have e1 : rd (G.low.among x i) = ∑ j, if j ∈ t.signers.erase i ∧ j ∉ C then (if i < j then v j else -v j) else 0 := by
    refine (map_sum rd ..).trans (sum_congr rfl fun j _ => ?_)
    rw [hon, spot]
    by_cases a : j ∈ t.signers.erase i ∧ j ∉ C
    · rw [if_pos a, if_pos ⟨mem_sdiff.2 ⟨mem, hi⟩, mem_erase.2 ⟨(mem_erase.1 a.1).1, mem_sdiff.2 ⟨(mem_erase.1 a.1).2, a.2⟩⟩⟩]
      simp only [hv, if_pos a.1, if_neg a.2, Up.signed]
      split_ifs
      exacts [rfl, map_neg rd _]
    · rw [if_neg a, if_neg fun b => a ⟨mem_erase.2 ⟨(mem_erase.1 b.2).1, (mem_sdiff.1 (mem_erase.1 b.2).2).1⟩,
        (mem_sdiff.1 (mem_erase.1 b.2).2).2⟩]
      simp only [Up.signed, neg_zero, ite_self, map_zero]
  have e2 : (∑ j ∈ t.signers.erase i ∩ C, if i < j then u j else -u j) =
      ∑ j, if j ∈ t.signers.erase i ∩ C then (if i < j then v j else -v j) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun j a => ?_
    simp only [hv, if_pos (mem_inter.1 a).1, if_pos (mem_inter.1 a).2]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : j ∈ t.signers.erase i
  · by_cases b : j ∈ C <;> simp only [a, b, mem_inter, and_self, and_false, not_true, not_false_iff, if_true, if_false,
      zero_add, add_zero]
  · simp only [a, hv, mem_inter, false_and, if_false, neg_zero, ite_self, add_zero]
/-- A party's pad is its pad among the honest members below, plus its pads toward corrupt members. -/
theorem gives_pad {i : Party} {t : Task} (hi : i ∉ C) (mem : i ∈ t.signers) (m : Masked) (hm : m ≠ .response) (c : Context)
    (x : Wide.Tokens.Input (setup E Z C)) (task : x.batch.task = G.task t) (name : x.name (links F Z C) = padName m c) :
    Gives (G.plain (G.secrets i)) l (pad (G.secrets i) t.signers m c)
      (readPad m (G.low.among x i) + readPad m (toward F C (G.secrets i) t.signers (padName m c))) := fun _ X => by
  let u (j : Party) : m.Pad := F.prf ((G.secrets i).keys j) (.inl (.pad (min i j) (max i j) m c))
  let v (j : Party) : m.Pad := if j ∈ t.signers.erase i then (if j ∈ C then u j
    else readPad m (G.spot (((0, 0), padName m c), min i j, max i j))) else 0
  have := Yields.map (ev := (Hop.val (G.plain (G.secrets i)) X · l)) (fun v : Party → m.Pad => ∑ j, if i < j then v j else -v j)
    (.each (w := v) (f := fun j => if j ∈ t.signers.erase i then call (Call.prf j (.pad (min i j) (max i j) m c)) else Pure.pure 0)
      fun j => by
        unfold v
        split_ifs with a b
        · exact gives_key (if_pos b) _ _
        · exact gives_key (by unfold key; rw [if_neg b]; exact congrArg PMF.pure (if_pos ⟨rfl, rfl, hm⟩)) _ _
        · exact .pure _)
  refine (?_ : (∑ j, if i < j then v j else -v j) =
    readPad m (G.low.among x i) + readPad m (toward F C (G.secrets i) t.signers (padName m c))) ▸ this
  let rd : Pads →+ m.Pad := ⟨⟨readPad m, by cases m <;> rfl⟩, by cases m <;> first | exact (hm rfl).elim | exact fun _ _ => rfl⟩
  refine (sum_pads rd hi mem x task u v fun j => by rw [name]; rfl).trans (congrArg _ ?_)
  cases m <;> first | exact (hm rfl).elim | rfl
/-- The same for the pad on z at the guard g. -/
theorem gives_padResponse {i : Party} {t : Task} (hi : i ∉ C) (mem : i ∈ t.signers) (g : Fin 9) (c : Context)
    (x : Wide.Tokens.Input (setup E Z C)) (task : x.batch.task = G.task t) (name : x.name (links F Z C) = nameOf (.z g) c) :
    Gives (G.left (G.secrets i)) l (padResponse (G.secrets i) t.signers g c)
      ((G.low.among x i).2.2.2 g + (toward F C (G.secrets i) t.signers (nameOf (.z g) c)).2.2.2 g) := fun _ X => by
  let u (j : Party) : Response g := F.prf ((G.secrets i).keys j) (.inr (.pad (min i j) (max i j) g c))
  let v (j : Party) : Response g := if j ∈ t.signers.erase i then (if j ∈ C then u j
    else (G.spot (((0, 0), nameOf (.z g) c), min i j, max i j)).2.2.2 g) else 0
  have := Yields.map (ev := (Hop.val (G.left (G.secrets i)) X · l)) (fun v : Party → Response g => ∑ j, if i < j then v j else -v j)
    (.each (w := v) (f := fun j => if j ∈ t.signers.erase i then new (.prf j (.pad (min i j) (max i j) g c)) else Pure.pure 0)
      fun j => by
        unfold v
        split_ifs with a b
        · exact gives_keyed (if_pos b) _ _
        · exact gives_keyed (by unfold key; rw [if_neg b]; exact congrArg PMF.pure (if_pos ⟨rfl, rfl⟩)) _ _
        · exact .pure _)
  refine (?_ : (∑ j, if i < j then v j else -v j) =
    (G.low.among x i).2.2.2 g + (toward F C (G.secrets i) t.signers (nameOf (.z g) c)).2.2.2 g) ▸ this
  let rd : Pads →+ Response g := ⟨⟨fun p => p.2.2.2 g, rfl⟩, fun _ _ => rfl⟩
  refine (sum_pads rd hi mem x task u v fun j => by rw [name]; rfl).trans (congrArg _ ?_)
  exact (Pi.single_eq_same (M := Response) g _).symm
end Ground
end Graupel.Turns.Whole.Mirror
