import OutsideTables.Witness.Controls.MovesHand

/-! # Controls on messages: rows, the set of signers and the number of corrupt parties -/
noncomputable section
namespace OutsideTables.Wire.Controls
open Common Common.KeyOnly SeedEngine Function Classical
open Finset hiding image
open MoulinTables (Name Item KeyTest)
open SeedEngine.Proof.Check (unif_map_onto)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {S : Finset p.Holder} {ε ε' : ℝ}

/-- Rows toward no honest signer weigh to the values, beside the named points of the corrupt senders. -/
theorem bare_rows (hR : R.Ok ε ε') (sub : C ⊆ C') (hC : #C' = p.h) (m : Mine R) (slot : Name → Slot R) (y : p.Helper → Mine R) (kits : ℕ) (z : Home p) {k : Kind}
    (hk : k.group = z.group) {s : Slot R} (hs : s ∈ k.slots R) (ρ : Streams R) : (k.grid R).weigh (R.senders z k) ∅
      (fun a => if a ∈ C then (y a).packed kits z a k else (m.fill C' slot y a).rows kits z a ∅ ρ k) s = m.vectors kits z k s := by
  refine (Grid.weigh_congr (fun a ha _ => ?_) s).trans (Mine.weigh_packed hR m C' slot y hC kits z z k hs)
  split_ifs with h
  · rw [Mine.fill_mem hR m C' slot y (sub h)]
  · rw [Mine.rows, if_pos ⟨hk, ha⟩, sum_empty, sub_zero]
/-- Toward one honest signer or more, the rows of all senders of a vector are uniform together. -/
theorem rows_hide (hS : S.Nonempty) (m : p.Helper → Mine R) (kits : ℕ) (z : Home p) {k : Kind} (hk : k.group = z.group) :
    (unif (Streams R)).map (fun ρ (a : R.senders z k) => (m a).rows kits z a S ρ k) = unif (R.senders z k → k.Val R) := by
  obtain ⟨j, hj⟩ := hS
  let φ : Streams R →+ (R.senders z k → k.Val R) := .mk' (fun ρ a => ∑ j ∈ S, ρ k a j) fun ρ ρ' => funext fun a => sum_add_distrib
  have onto : Surjective φ := fun v => ⟨Pi.single k fun a => Pi.single j (if h : a ∈ R.senders z k then v ⟨a, h⟩ else 0), funext fun a => by
    simp [φ, sum_pi_single', hj]⟩
  rw [← unif_map_sub fun a : R.senders z k => (m a).packed kits z a k, ← unif_map_onto φ onto, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun ρ => funext fun a => if_pos ⟨hk, a.2⟩)
/-- Control on values: with no streams on rows, the rows of the honest senders and the named points of the corrupt ones weigh to each value that is handed over, the
key and the lock keys among them. With streams toward one honest signer or more, the rows of a vector are uniform together. -/
theorem streams_needed (hR : R.Ok ε ε') (sub : C ⊆ C') (hC : #C' = p.h) (m : Mine R) (slot : Name → Slot R) (y : p.Helper → Mine R) (kits : ℕ) (z : Home p)
    {k : Kind} (hk : k.group = z.group) :
    (∀ s ∈ k.slots R, ∀ ρ, (k.grid R).weigh (R.senders z k) ∅ (fun a => if a ∈ C then (y a).packed kits z a k else
      (m.fill C' slot y a).rows kits z a (toward (some .streams) Cs S) ρ k) s = m.vectors kits z k s) ∧
    ((S \ Cs).Nonempty → (unif (Streams R)).map (fun ρ (a : R.senders z k) => (m.fill C' slot y a).rows kits z a (toward none Cs S) ρ k) =
      unif (R.senders z k → k.Val R)) :=
  ⟨fun s hs ρ => by rw [toward, if_neg (by simp)]; exact bare_rows hR sub hC m slot y kits z hk hs ρ,
    fun h => by rw [toward, if_pos (on_none _)]; exact rows_hide h _ kits z hk⟩

/-- The player that asks for the key with zero as its points, has all helpers enrol the set `S`, and weighs the rows of `s₁`. It calls no oracle. -/
def thief (R : Rings p) (S : Finset p.Holder) : Player R (Vec 5 Fq) :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  do let _ ← ask (.inr (.key fun _ _ => {}))
     let u : p.Helper → Option (Rows R) ← each p.M fun a => ask (.inr (.enrol a S))
     pure (R.gridQ.weigh (R.senders (.enrol S) .key) ∅ (fun a => ((u a).map (· .key)).getD 0) 0)
theorem serve_each {Q Z σ α : Type} {A : Q → Type} {V : Z → Type} {f : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (A x × σ)} {s : σ} {n : ℕ}
    {c : Fin n → Prog Q A α} {v : Fin n → α} (e : ∀ i, fixed f ((c i).serve h s) = .pure (v i, s)) : fixed f ((each n c).serve h s) = .pure (v, s) := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, serve_seq, fixed_bind, e 0, PMF.pure_bind, serve_seq, fixed_bind, ih (v := fun i => v i.succ) fun i => e i.succ, PMF.pure_bind,
      show Fin.cons (v 0) (fun i => v i.succ) = v from Fin.cons_self_tail v]
    rfl
/-- The desk after the key, with zero as the named points. -/
def keyed (R : Rings p) (key : Key) : Desk R := { book := { key := some key.pub, keyed := True } }
theorem fixed_key (r : Option Drop) (hk : KeyTest key.2) : fixed (oracles H g) (moveBy r C C' Cs cap key 0 (.key fun _ _ => {}) ({}, {})) =
    .pure (some key.pub, keyed R key, {}) := by
  have : lawWith (beside H key) (Book.step C Cs cap True .key ({} : Book p)) {} = .pure ((some key.pub, { key := some key.pub, keyed := True }), {}) := by
    simp only [Book.step, if_neg id, map_eq_pure_bind, lawWith_seq, vault, lawWith_call, beside, Stays, if_true, Vault.answer, if_pos hk, pure,
      PMF.pure_bind]
    rfl
  simp only [moveBy, move]
  rw [fixed_bind, law_booked, this, PMF.pure_map, PMF.pure_bind]
  simp only [if_true]
  rfl
theorem thief_ends (r : Option Drop) (hk : KeyTest key.2) : (fixed (oracles H g) (playedBy r C C' Cs cap key (thief R S))).map Prod.fst =
    .pure (R.gridQ.weigh (R.senders (.enrol S) .key) ∅ (fun a => if a ∉ C ∧ (On r .size → #S = p.T) then
      (pointsAt g C' key {} ((keyed R key).naming 0) 0 a).rows 0 (.enrol S) a (toward r Cs S) (g (.rows (.enrol S))) .key else 0) 0) := by
  rw [playedBy, thief, serve_seq, serve_call, fixed_bind]
  simp only []
  rw [fixed_key r hk, PMF.pure_bind, serve_seq, fixed_bind, serve_each (v := fun a => if a ∉ C ∧ (On r .size → #S = p.T) then
      some ((pointsAt g C' key {} ((keyed R key).naming 0) 0 a).rows 0 (.enrol S) a (toward r Cs S) (g (.rows (.enrol S)))) else none) fun a => by
    rw [serve_call]
    simp only [moveBy]
    by_cases h : a ∉ C ∧ (On r .size → #S = p.T)
    · rw [if_pos ⟨h.1, by simp [keyed], h.2⟩, if_pos h, fixed_bind, fixed_points, PMF.pure_bind]; rfl
    · rw [if_neg fun e => h ⟨e.1, e.2.2⟩, if_neg h]; rfl, PMF.pure_bind, serve_pure, fixed_pure, PMF.pure_map]
  refine congrArg _ (Grid.weigh_congr (fun a _ _ => ?_) 0)
  dsimp only
  split_ifs <;> rfl
theorem thief_wins {r : Option Drop} (hR : R.Ok ε ε') (sub : C ⊆ C') (hC : #C' = p.h) (hk : KeyTest key.2) (hS : S ⊆ Cs) (size : On r .size → #S = p.T) :
    (fixed (oracles H g) (playedBy r C C' Cs cap key (thief R S))).map Prod.fst = .pure (modq key.2.1) := by
  have e : toward r Cs S = ∅ := by rw [toward, sdiff_eq_empty_iff_subset.2 hS, ite_self]
  rw [thief_ends r hk, e]
  refine congrArg _ ((Grid.weigh_congr (fun a _ _ => ?_) 0).trans (bare_rows hR sub hC (truth key {} (g .locks)
    fun n => beyond (fun i : Fin p.most => g (.guards (nameOf 0 i))) n.unpair.2) ((keyed R key).naming 0).slot ((keyed R key).naming 0).points 0 (.enrol S)
    (k := .key) rfl (mem_singleton_self 0) (g (.rows (.enrol S)))))
  by_cases h : a ∈ C
  · rw [if_neg fun x => x.1 h, if_pos h]
    simp [Mine.packed, Grid.pack, Mine.vectors, Desk.naming, keyed]
  · rw [if_pos ⟨h, size⟩, if_neg h]; rfl
/-- Control, played from the start under fixed oracles: with `T` corrupt holders and a key that passes its test, a player that has their set enrolled reads `s₁`. With fewer
than `T` corrupt holders each set of `T` has an honest member, and the rows of `s₁` toward it are uniform together. -/
theorem holders_needed (hR : R.Ok ε ε') (sub : C ⊆ C') (hC : #C' = p.h) (hk : KeyTest key.2) (size : #S = p.T) :
    (S ⊆ Cs → (fixed (oracles H g) (playedBy none C C' Cs cap key (thief R S))).map Prod.fst = .pure (modq key.2.1)) ∧
    (#Cs < p.T → ∀ m : p.Helper → Mine R, (unif (Streams R)).map (fun ρ (a : R.senders (.enrol S) .key) => (m a).rows 0 (.enrol S) a (S \ Cs) ρ .key) =
      unif (R.senders (.enrol S) .key → Vec 5 Fq)) :=
  ⟨fun h => thief_wins hR sub hC hk h fun _ => size,
    fun h m => rows_hide (sdiff_nonempty.2 fun x => by have := card_le_card x; omega) m 0 (.enrol S) (k := .key) rfl⟩
/-- Control, played from the start under fixed oracles: let a helper enrol a set of any size. Then the same player reads `s₁` from each set of corrupt holders, also from
the empty set. With the test on the size of `S` the player reads zero from a set that does not have `T` members. In the proof all helpers refuse it. -/
theorem size_needed (hR : R.Ok ε ε') (sub : C ⊆ C') (hC : #C' = p.h) (hk : KeyTest key.2) :
    (S ⊆ Cs → (fixed (oracles H g) (playedBy (some .size) C C' Cs cap key (thief R S))).map Prod.fst = .pure (modq key.2.1)) ∧
    (#S ≠ p.T → (fixed (oracles H g) (playedBy none C C' Cs cap key (thief R S))).map Prod.fst = .pure 0) :=
  ⟨fun h => thief_wins hR sub hC hk h (by simp), fun h => by rw [thief_ends none hk]; simp [h, Grid.weigh]⟩

/-- Control on values: the points of any `h + 1` helpers weigh to `s₁`. The points of the `h` helpers of `C⁺` are the named ones, under each key. -/
theorem helpers_needed (hR : R.Ok ε ε') (hC : #C' = p.h) (V : Vault p) (ν : Named R) (b : Name) :
    (∀ a, fixed (oracles H g) (points C' key V ν b a) = .pure (pointsAt g C' key V ν b a)) ∧
    (∀ O : Finset p.Helper, #O = p.h + 1 → R.gridQ.weigh O ∅ (fun a => (pointsAt g C' key V ν b a).s₁) 0 = modq key.2.1) ∧
    ∀ a ∈ C', pointsAt g C' key V ν b a = ν.points a :=
  ⟨fun _ => fixed_points .., fun _ h => (Grid.fits_fill hR.apart.1 0 C' _ _).weigh (by omega), fun _ h => Mine.fill_mem hR _ C' _ _ h⟩

end OutsideTables.Wire.Controls
