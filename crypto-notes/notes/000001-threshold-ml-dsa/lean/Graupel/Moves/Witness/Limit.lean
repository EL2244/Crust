import Graupel.Moves.Witness.Claims
import Graupel.Moves.Witness.LimitHash
import Graupel.Moves.Witness.LimitSizes
/-! # The bound for named adversaries, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.Control (top fixed_false)
open Graupel.Control (Sure sure_bind sure_leaves)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type}

/-! ## In the real game -/
theorem answer_noted (x : Move (scheme F)) (w : Conf F) : Leaves (fun r => r.2.log = noted w.log x r.1) ((model F).answer x w) := by
  rcases x with z | ⟨i, run, x⟩ | i | _
  · exact fun _ => rfl
  · erw [Model.answer.eq_2]; split_ifs
    exacts [leaves_skip fun _ => leaves_skip fun _ => leaves_pure rfl, leaves_pure rfl]
  · rw [answer_fall]; split_ifs <;> exact leaves_pure rfl
  · erw [Model.answer.eq_4]; split_ifs
    exacts [leaves_skip fun _ => leaves_pure rfl, leaves_pure rfl]
theorem plays_wary {g y} {p : Player F (Bytes × Sig)} {w : Conf F} {P : _ → Prop} (e : w.log = ⟨y, []⟩) (h : Plays g p w fun u => ¬ Fit u.2.log ∧ P u) :
    Plays g (wary F y p) w fun u => ¬ Fit u.2.log ∧ P u := by
  have copy (p : Player F (Bytes × Sig)) (w : Conf F) {Q} (h : Plays g p w Q) :
      Plays g (p.serve (fun x w => (fun r => (r, noted w x r)) <$> call x) w.log) w fun u => Q (u.1.1, u.2) ∧ u.1.2 = u.2.log := by
    induction p generalizing w with
    | ret a => exact ⟨h, rfl⟩
    | draw q k ih => exact fun b m => ih b w (h b m)
    | ask x k ih => exact sure_bind.2 (((sure_bind.1 h).and (sure_leaves (answer_noted x w))).mono fun r u => (congrArg (fun l => Plays g ((k r.1).serve _ l) r.2 _) u.2).mp (ih r.1 r.2 u.1))
  exact Plays.map (Sure.mono (e ▸ copy p w h) fun u v => by dsimp only; rw [if_neg (v.2 ▸ v.1.1)]; exact v.1)
attribute [local irreducible] rings Tamper.Short Verdict chance varied Adaptive.After.Control.passes wary in
theorem raids : Raids := fun _ L _ F _ _ c d _ l sized opened aligned path len few none' miss P msg many inside => by
  subst none'
  have run {g k κ a} {w : Conf F} (m) (key) (short) (at' : Changed ∅ d k κ a w) := plays_wary (y := ((d.moved κ).table, k.1)) (by
      refine congrArg₂ Log.mk at'.stand.pub (List.eq_nil_iff_forall_not_mem.2 ?_)
      rintro (_ | i) m
      exacts [absurd rfl (List.countP_eq_zero.1 (Nat.le_zero.1 at'.stand.short) _ m), notMem_empty i ((at'.stand.corrupt i).1 m)])
    (plays_thief (g := g) (msg := msg) sized aligned path len few many (fun i v => ⟨inside i v, notMem_empty _⟩) m key short at')
  refine ⟨Eq.trans (varied_sure ∅ c d (fun _ => Reshare.Control.sure_rings opened) _ miss True _ _ fun _ _ _ _ _ m key short at' => ?_) (if_pos trivial),
    always_lost (fun _ => Reshare.Control.sure_rings opened) miss fun _ _ _ _ _ m key short at' => ?_⟩
  · exact Sure.mono (run m key short at') fun _ u => u.2.2.mono fun _ v => iff_true_intro ⟨trivial, v, u.2.1⟩
  · exact Sure.mono (run m key short at') fun _ u => u.1

/-! ## With no move -/
attribute [local irreducible] Walk signWith around wary in
/-- No machine calls its store, and the trace holds one input. -/
theorem walk_idle {c d P msg} (ek) : Walk ⟨fun x _ => ∀ s k y, x ≠ .key s k y, fun _ _ _ _ => True⟩ ((players F S (fun _ _ _ _ _ => True) (fun _ => true)
    (fun _ g => pure (twins F g.trace.hashed)) none).run (raider F S c d [] P msg) ek) () fun z => z.1 = none := by
  let u : Rule (Door.Reply (L := L) (kem := kem)) Unit := ⟨fun x _ => ∀ s k y, x ≠ .key s k y, fun _ _ _ _ => True⟩
  unfold raider players
  refine walk_around (J := fun _ _ _ => True) (Walk.map ((walk_right (right_dealing _)).mono fun _ _ => trivial))
    (fun _ _ _ _ m => (notMem_empty _ m).elim) fun _ g _ _ => Walk.map (walk_drawn fun b => Walk.map (walk_call (by exact nofun) fun _ _ _ => ?_))
  refine (Walk.serve' (u := ⟨fun x _ => (∃ i, x = .corrupt i) ∨ ∃ z, x = .oracle (.inl z), fun _ _ _ _ => True⟩) (s := ()) (P := fun _ => True)
    (Sim := fun _ (g : Players F) _ => (∀ i, g.past i = []) ∧ ∃ x, g.trace.hashed = [x]) ?_ (Walk.wary (P := fun _ => True) ?_) ⟨fun _ => rfl, _, rfl⟩).mono
    fun z ⟨_, _, _, x, e⟩ => ⟨rfl, walk_pure (twins_none (by simp [e]))⟩
  · rintro _ _ g _ i (⟨j, rfl⟩ | ⟨z, rfl⟩)
    · refine walk_ite (fun _ => walk_ask (by exact nofun) fun _ _ _ => Walk.map ?_) fun _ => walk_pure ⟨(), trivial, i⟩
      rw [i.1 j]
      exact walk_pure ⟨(), trivial, i⟩
    · exact Walk.map (walk_call trivial fun _ _ _ => ⟨(), trivial, i⟩)
  · refine walk_bind.2 (walk_bind.2 (walk_pure (Walk.mono (walk_takes (I := fun _ _ => True) (fun _ _ _ _ => walk_call (Or.inl ⟨_, rfl⟩) fun _ _ _ => trivial)
      _ _ trivial) fun _ _ => ?_)))
    exact walk_signs (I := fun _ => True) (fun _ _ _ => walk_call (Or.inr ⟨_, rfl⟩) fun _ _ _ => trivial) _ _ _ trivial
attribute [local irreducible] players raider rings in
theorem no_collision (c d P msg) : advCollision F (raider F S c d [] P msg) = 0 := by
  unfold advCollision collision odds toCollision
  rw [Hop.composes, fixed_false]; · rfl
  refine Leaves.map _ (Leaves.map _ (Key.leaves_served (P := (· = none)) _ (Leaves.bind (P := fun y : _ × Vault L kem => records (E := E) y.2.log = [])
    (Leaves.map _ (.of_forall (fun _ => rfl) _)) fun y e => Leaves.bind (P := fun z : _ × Vault L kem => z.1 = none ∧ records (E := E) z.2.log = [])
    (walk_leaves (u := free _) (fun _ _ => trivial) ((Walk.serve' (Sim := fun _ (v : Vault L kem) _ => records (E := E) v.log = []) ?_ (walk_idle y.1) e).mono
      fun _ ⟨_, u⟩ => u)) fun z u => ?_) _ |>.mono fun z e => decide_eq_false fun ⟨_, m, _⟩ => by simp [e] at m))
  · rintro (_ | _ | ⟨s, _⟩ | _ | _) _ v _ e c
    · exact (c _ _ _ rfl).elim
    · exact Walk.map (leaves_walk (P := fun _ => True) (fun _ => trivial) (top _) |>.mono fun _ _ => ⟨(), trivial, e⟩)
    · refine ⟨(), trivial, ?_⟩
      dsimp only; cases v.origin s <;> exact e
    all_goals exact ⟨(), trivial, e⟩
  · show Option.or _ _ = none
    rw [u.1, u.2]; rfl
attribute [local irreducible] limit raider in
theorem small : Small := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ((mute.1 ..).2 ..).trans (by simp [no_collision, advKem]),
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ((mute.2 ..).2 ..).trans (by simp [no_collision, advKem])⟩

/-! ## Counts -/
section
variable {o : Move (scheme F) → Bool} {a b w w' : ℕ} (fall : ∀ i, (o (.corrupt i)).toNat ≤ a) (ora : ∀ z, (o (.oracle z)).toNat ≤ b)
theorem paid {x : Move (scheme F)} {k n m : ℕ} (h : (o x).toNat ≤ k) (i : n + k ≤ m) : Walk (counting Move.Reply o) (call x) m fun y => n ≤ y.2 :=
  walk_call (by show _ ≤ m; omega) fun _ _ e => by rw [show _ = m - _ from e]; omega
include fall ora in
theorem ending_paid {y : Given L kem} {r : L.Place} {P : Finset Party} {msg z m} {f : Taken E L kem → RQ} (i : 4 * b + #P * a ≤ m) : Walk (counting Move.Reply o)
    (takes F (P.toList.map (r, ·)) z >>= fun z => signWith F y msg (f z)) m fun _ => True :=
  (walk_takes (I := fun l m => 4 * b + l.length * a ≤ m) (fun j l m i => paid (fall j) (by rw [List.length_cons, add_one_mul] at i; omega)) _ z
    (by rwa [List.length_map, length_toList])).bind fun _ i => (paid (n := 3 * b) (ora _) (by simp at i; omega)).bind fun _ i =>
    (paid (n := 2 * b) (ora _) (by omega)).bind fun _ i => (paid (n := b) (ora _) (by omega)).bind fun _ i =>
    (paid (n := 0) (ora _) (by omega)).bind fun _ _ => trivial
attribute [local irreducible] round Walk in
theorem moving_paid {y : Given L kem} {name P₀ r n m} (first : ∀ i run, (o (.step i run (order y.1.pk ⟨0, name, P₀, r⟩))).toNat ≤ w)
    (later : ∀ i run m, (o (.step i run (.inr (.inr m)))).toNat ≤ w') (i : n + 1536 * w' + 256 * w ≤ m) :
    Walk (counting Move.Reply o) (moving F y 0 name ⟨P₀, r, fun _ => ∅⟩ fun _ => none) m fun y => n ≤ y.2 := by
  have go {k : ℕ} {x : Number → Input' L kem} {M : Number → Prop} [DecidablePred M] {n m} (h : ∀ i run j, (o (.step i run (x j))).toNat ≤ k) (i : n + 256 * k ≤ m) :=
    walk_plain (u := counting Move.Reply o) (ek := y.2) (q := ⟨0, name, P₀, r⟩) (run := runTo r) (x := x) (P := M) (I := (· ≤ ·))
      (G := fun _ => True) trivial (fun _ _ _ => le_trans) (fun j _ _ _ i => Walk.map ((paid (h _ _ j) i).mono fun _ i => ⟨i, trivial⟩)) i
  unfold moving
  simp only [toList_empty, takes, pure_bind]
  refine (go (fun _ _ _ => first _ _) i).bind ?_
  rintro ⟨⟨_, _⟩, m⟩ ⟨i, rfl, -⟩
  refine (go (n := n + 1280 * w') (fun _ _ _ => later _ _ _) (by omega)).bind ?_
  rintro ⟨⟨_, _⟩, m⟩ ⟨i, rfl, -⟩
  refine (go (n := n + 1024 * w') (fun _ _ _ => later _ _ _) (by omega)).bind ?_
  rintro ⟨⟨_, _⟩, m⟩ ⟨i, rfl, -⟩
  refine (go (n := n + 768 * w') (fun _ _ _ => later _ _ _) (by omega)).bind ?_
  rintro ⟨⟨_, _⟩, m⟩ ⟨i, rfl, -⟩
  refine (go (n := n + 512 * w') (fun _ _ _ => later _ _ _) (by omega)).bind ?_
  rintro ⟨⟨_, _⟩, m⟩ ⟨i, rfl, -⟩
  refine (go (n := n + 256 * w') (fun _ _ _ => later _ _ _) (by omega)).bind ?_
  rintro ⟨⟨_, _⟩, m⟩ ⟨i, rfl, -⟩
  exact (go (n := n) (fun _ _ _ => later _ _ _) (by omega)).bind fun _ i => walk_pure i.1
include fall ora in
theorem raid_paid {y : Given L kem} {name P₀ r msg} {P : Finset Party} {f : Taken E L kem → RQ}
    (first : ∀ i run, (o (.step i run (order y.1.pk ⟨0, name, P₀, r⟩))).toNat ≤ w) (later : ∀ i run m, (o (.step i run (.inr (.inr m)))).toNat ≤ w') :
    Walk (counting Move.Reply o) (moving F y 0 name ⟨P₀, r, fun _ => ∅⟩ (fun _ => none) >>= fun v => takes F (P.toList.map (r, ·)) v.2 >>= fun z =>
      signWith F y msg (f z)) (4 * b + #P * a + 1536 * w' + 256 * w) fun _ => True :=
  (moving_paid first later le_rfl).bind fun _ i => ending_paid fall ora i
end
theorem around_paid {o : Call F S → Bool} {c d} {p : Given L kem → Player F α} {n k} (a : (o (.inr c)).toNat ≤ k) (b : (o (.inl (.inr d))).toNat ≤ k)
    (h : ∀ y, Walk (counting Move.Reply fun x => o (.inl (.inl x))) (p y) n fun _ => True) (y) : Law.Calls o (around F S ∅ c d p y) (2 * k + n) := by
  have more {p : Player F α} {n m} (h : Walk (counting Move.Reply fun x => o (.inl (.inl x))) p n fun _ => True) (l : n ≤ m) : Law.Calls o (moves F S p) m := by
    induction p generalizing n m with
    | ret => trivial
    | draw q f ih => exact fun b _ => ih b (h b) l
    | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r _ rfl) (Nat.sub_le_sub_right l _)⟩
  unfold around
  rw [toList_empty]
  exact ⟨by omega, fun _ => ⟨by omega, fun _ => more (h _) (by omega)⟩⟩
attribute [local irreducible] around wary moving takes signWith in
theorem counted : Counted := fun E L kem F S c d P₀ r P msg => by
  have none' {o : Call F S → Bool} {k a b} (h₁ h₂ h₃ h₄) y := around_paid (o := o) (c := c) (d := d) (k := k) h₁ h₂ (fun y => Walk.wary (y := y) (P := fun _ => True)
    (ending_paid (y := y) (r := 0) (P := P) (msg := msg) (z := fun _ => none) (f := fun z => ∑ i ∈ P, lagrange P i • (z (0, i)).elim 0 (shareOf ·.1))
      (a := a) (b := b) h₃ h₄ le_rfl)) y
  have one {o : Call F S → Bool} {k a b w w'} (h₁ h₂ h₃ h₄) (h₅ : ∀ (y : Given L kem) i run, (o (.inl (.inl (.step i run
      (order y.1.pk ⟨0, F.hash (AfterKeygen.title d.handle y.1), P₀, r⟩))))).toNat ≤ w) (h₆) y := around_paid (o := o) (c := c) (d := d) (k := k) h₁ h₂ (fun y => Walk.wary (y := y) (P := fun _ => True)
    (raid_paid (P := P) (msg := msg) (f := fun z => ∑ i ∈ P, lagrange P i • (z (r, i)).elim 0 (shareOf ·.1)) (a := a) (b := b) (w' := w') h₃ h₄ (h₅ y) h₆)) y
  rw [raider_calm]
  refine ⟨fun y => ⟨none' (k := 0) (a := 0) (b := 1) le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) y, Law.calls_mono
      (none' (k := 1) (a := 1) (b := 0) le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) y) (by omega),
      fun _ => none' (k := 0) (a := 0) (b := 0) le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) y⟩,
    fun y => ⟨one (k := 0) (a := 0) (b := 1) (w := 0) (w' := 0) le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) y,
      Law.calls_mono (one (k := 1) (a := 1) (b := 0) (w := 1) (w' := 1) le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
        (fun _ _ _ => le_rfl) y) (by omega), fun x => Law.calls_mono (one (k := 0) (a := 0) (b := 0) (w := if x = 0 ∨ x = r then 1 else 0) (w' := 0)
        le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => ?_) (fun _ _ _ => by simp [onBelow, told]) y) (by unfold twice; split_ifs <;> omega)⟩⟩
  show (decide (x ∈ told _)).toNat ≤ _
  rw [told_order]
  split_ifs with h
  exacts [Bool.toNat_le _, by simpa using not_or.1 h]

/-! ## The figure -/
theorem advKem_le {A : Adversary F S} {r : L.Place} {δ γ x : ℝ} (a : 0 ≤ δ) (b : 0 ≤ γ) (c : 0 ≤ x)
    (h : ∀ s j, |kem.cca ((toCca F s j).run (caller F S A))| ≤ x) : advKem F A δ γ (twice r) ≤ 2 ^ 16 * (x + δ + 2 ^ 17 * γ) + 2 ^ 34 * γ := by
  have few : ∑ c, twice r c ≤ 512 := by
    refine (sum_le_sum (g := fun c => (if c = 0 then 256 else 0) + if c = r then 256 else 0) fun c _ => ?_).trans (by simp [sum_add_distrib])
    unfold twice; split_ifs <;> simp_all
  have N : (256 * (∑ c, twice r c : ℕ) : ℝ) ≤ 2 ^ 17 := by exact_mod_cast (by omega : 256 * ∑ c, twice r c ≤ 2 ^ 17)
  have all : ((∑ s : Seat L with s.2.val < L.n s.1, twice r s.1 : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : ∑ s : Seat L with s.2.val < L.n s.1, twice r s.1 ≤ 128 * ∑ c, twice r c :=
      (sum_le_sum_of_subset (filter_subset ..)).trans_eq (by simp [Fintype.sum_prod_type, mul_sum])
    exact_mod_cast (by omega : _ ≤ 2 ^ 16)
  unfold advKem
  dsimp only
  refine add_le_add ((sum_le_sum fun s _ => sum_le_sum fun j _ => add_le_add (add_le_add_left (h s j) δ) (mul_le_mul_of_nonneg_right N b)).trans ?_)
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) N 2).trans_eq (by norm_num)) b)
  simp only [sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right all (by positivity)
set_option exponentiation.threshold 300 in
attribute [local irreducible] limit raider Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem below_floor : Below := by
  have one {S E L kem} {F : Prims E L (Kem.CT kem)} {c} {d : Change} {P₀ r} {P : Finset Party} {msg} (hash : F.hash = kinds) (none' : d.handle = none) (later : 0 < r)
      (spread : kem.Spread (1 / 2 ^ 256)) : let A := raider F S c d (calm P₀ r) P msg
      least 4 (1794 + #P) (2 ^ (-130.91 : ℝ)) (advCollision F A + advKem F A (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) (twice r)) ≤ 2 ^ (-130.8 : ℝ) := by
    refine least_le' ((card_le_univ P).trans_eq (Fintype.card_fin _)) ((add_le_add (apart _ _ _ _ _ _ _ _ _ _ _ hash none' later)
      (advKem_le (by positivity) (by positivity) (by positivity) (sealed _ _ _ _ _ _ _ _ _ _ _ _ (by positivity) spread))).trans ?_)
    have := fails_le
    norm_num at this ⊢; linarith
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ a b c d => ((mute.1 ..).2 ..).trans_le (one a b c d), fun _ _ _ _ _ _ _ _ _ _ _ a b c d => ((mute.2 ..).2 ..).trans_le (one a b c d)⟩
end Graupel.Reshare.Moves.Control.Paths
theorem Graupel.Reshare.Moves.Control.limits : Graupel.Reshare.Moves.Control.Limits :=
  open Graupel.Reshare.Moves.Control.Paths in ⟨raids, mute, counted, small, sealed, apart, below_floor, rates⟩
