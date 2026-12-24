import Common.Hops.Proof.SolveSolve
import Rime.Proof.Lists.Keep
import Rime.Proof.Lists.Plan
open Common Common.Hop Rime.Sess
noncomputable section
namespace Rime.Lists
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Sess
variable {ℓ : Line} {W : World ℓ.n} {Q Q' Z Z₀ α τ N E : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem calls_serve {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {k : ℕ}
    (hh : ∀ x t, Law.Calls c' (h x t) (k * (c x).toNat)) {p : Prog Q R α} {n : ℕ} (u : Law.Calls c p n) (t : τ) :
    Law.Calls c' (p.serve h t) (k * n) := by
  induction p generalizing n t with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (u b hb) t
  | ask x f ih => exact calls_le (hh x t) (fun r => ih r.1 (u.2 r.1) r.2) (by rw [← Nat.mul_add, Nat.add_sub_cancel' u.1])
theorem leaves_serve {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {I : τ → Prop} (hh : ∀ x t, I t → Leaves (I ·.2) (h x t))
    {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) {t : τ} (ht : I t) : Leaves (fun r => P r.1 ∧ I r.2) (p.serve h t) := by
  induction p generalizing t with
  | ret a => exact ⟨u, ht⟩
  | draw p f ih => exact fun b => ih b (u b) ht
  | ask x f ih => exact leaves_bind (hh x t ht) fun r hr => ih r.1 (u r.1) hr
abbrev far (p : Prog Z V α) : Prog (Q ⊕ Z₀ ⊕ Z) (Common.Two R (Common.Two V₀ V)) α := right (p.via fun z => call (Sum.inr z))
theorem calls_far {c : Q ⊕ Z₀ ⊕ Z → Bool} {s : Bool} (hc : ∀ z, c (.inr (.inr z)) = s) {p : Prog Z V α} {n : ℕ}
    (u : Law.Calls (fun _ => s) p n) : Law.Calls c (far (R := R) (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (u b hb)
  | ask x f ih => exact ⟨(hc x).symm ▸ u.1, fun r => (hc x).symm ▸ ih r (u.2 r)⟩
theorem leaves_far {P : α → Prop} {p : Prog Z V α} (u : Leaves P p) : Leaves P (far (R := R) (V₀ := V₀) p) := by
  induction p with
  | ret a => exact u
  | draw p f ih => exact fun b => ih b (u b)
  | ask x f ih => exact fun r => ih r (u r)
section
variable [Fintype N] [Nonempty N] (m c : ℕ)
theorem calls_late (s : Bool) (x) (t) : Law.Calls (fun _ => s) (late (N := N) (E := E) m c x t) (2 * s.toNat) := by
  cases x with
  | ask l => exact Law.calls_map.2 ⟨by dsimp only; omega, fun a => by dsimp only; split <;> exact ⟨by dsimp only; omega, fun _ => trivial⟩⟩
  | make => exact calls_ite ⟨by dsimp only; omega, fun _ => trivial⟩ trivial
  | take n =>
    refine calls_ite ?_ trivial
    split
    · exact ⟨by dsimp only; omega, fun _ => trivial⟩
    · exact calls_ite (fun _ _ => ⟨by dsimp only; omega, fun _ => ⟨by dsimp only; omega, fun _ => trivial⟩⟩) trivial
def Few (t : Late N) : Prop := t.prints.length = t.lists.length ∧ t.lists.length ≤ c
theorem few_late (x) (t) (h : Few c t) : Leaves (Few c ·.2) (late (N := N) (E := E) m c x t) := by
  cases x with
  | ask l => exact leaves_map _ fun _ => h
  | make => simp only [late]; split <;> [exact fun _ => h; exact h]
  | take n =>
    simp only [late]; split <;> [skip; exact h]
    split
    · exact fun _ => h
    · split <;> [skip; exact h]
      exact fun _ _ _ => ⟨by simp [h.1], by simpa using ‹_ < c›⟩
end
variable (C' : PieceSet (setting ℓ W))
theorem front_reads : (front C').Reads isOra bothOra (·.1.kept.cells) frontReads (max · 2) := by
  refine ⟨fun s x hx => ?_, fun t x k hx => ?_⟩
  · obtain ⟨s, t⟩ := s
    cases x <;> first
      | exact absurd hx Bool.false_ne_true
      | exact (congrArg _ (via_map ..)).trans (Functor.map_map ..)
  · cases x with
    | s x =>
      cases x <;> simp only [frontReads, Sess.reads, overlaid, split]
      case handle l => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
      all_goals first
        | exact ⟨by omega, fun _ => trivial⟩
        | (rcases t _ with _ | v <;> first | trivial | exact ⟨by omega, fun _ => trivial⟩ | exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩)
    | f y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => cases hx
theorem back_reads : (back ℓ W).Reads bothOra Tries.Call.isOra (·.prints) backReads (max · 2) := by
  refine ⟨?_, ?_⟩
  · rintro s (x | _ | _ | _) hx
    · rfl
    · exact via_map ..
    all_goals cases hx
  · rintro t (x | l | _ | _) k hx
    · exact ⟨hx, le_max_left _ _, fun _ => trivial⟩
    · refine weigh_mono (weigh_plain (n := 2) ⟨rfl, two_pos, fun a => ?_⟩) (le_max_right _ _)
      dsimp only; split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
    all_goals cases hx
theorem lean_start (i : Key × Mat) : Leaves (Lean ·.2) ((front C').first i) :=
  leaves_fmap (leaves_map _ fun _ => ⟨fun L => by simp [State.start, Kept.size, Kept.empty, Link.owed], Nat.zero_le _⟩)
theorem late_steps {c : (Tries.Call ℓ ⊕ Call (Digests ℓ)) ⊕ Sess.Own ℓ W → Bool} {c' : Tries.Call ℓ ⊕ Sess.Own ℓ W ⊕ Cell (Digests ℓ) → Bool}
    {s : Bool} {k w w' : ℕ} (hk : 1 ≤ k) (h₁ : ∀ x, c' (.inl x) = c (.inl (.inl x))) (h₂ : ∀ z, c' (.inr (.inl z)) = c (.inr z))
    (h₃ : ∀ z, c' (.inr (.inr z)) = s) (h₄ : ∀ y, 2 * s.toNat ≤ k * (c (.inl (.inr y))).toNat)
    (h : ∀ x, ¬ isOra x → ∀ t, Law.Calls c (answer C' x t) w) (l : k * w ≤ w') :
    (toTriesLate C').Steps isOra c' (fun t => Lean t.1 ∧ Few W.qC t.2) w' := by
  have calls : ∀ y t, Law.Calls c' ((back ℓ W).inner Own.Ans y t) (k * (c y).toNat) := by
    rintro ((x | y) | z) t
    · exact ⟨(h₁ x).symm ▸ Nat.le_mul_of_pos_left _ hk, fun _ => trivial⟩
    · exact Law.calls_mono (calls_far h₃ (calls_late _ _ s y t)) (h₄ y)
    · exact ⟨(h₂ z).symm ▸ Nat.le_mul_of_pos_left _ hk, fun _ => trivial⟩
  have keeps : ∀ y t, Few W.qC t → Leaves (Few W.qC ·.2) ((back ℓ W).inner (Own.Ans (W := W)) y t) := by
    rintro ((x | y) | z) t ht
    · exact fun _ => ht
    · exact leaves_far (few_late _ _ y t ht)
    · exact fun _ => ht
  refine ⟨fun i => spends_of ?_ ?_, fun x t hx ht => spends_of ?_ ?_, fun _ _ _ => trivial⟩
  · exact fun _ _ => trivial
  · exact leaves_fmap (leaves_serve keeps (lean_start C' i) ⟨rfl, Nat.zero_le _⟩)
  · exact Law.calls_map.2 (Law.calls_mono (calls_serve calls (h x hx t.1) t.2) l)
  · exact leaves_fmap (leaves_serve keeps (lean_answer C' x ht.1) ht.2)
theorem shape : Shape := by
  intro ℓ W C'
  have msg (x : Tries.Call ℓ) (hx : ¬ x.isOra) : x.isOra.toNat ≤ 0 := (congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le
  refine ⟨?_, _, fun s hs => ⟨le_self_add.trans ((hs.1.1 ∅).trans (Nat.cast_le.2 (Nat.mul_le_mul_left _ hs.1.2))), hs.2.1.le.trans hs.2.2⟩,
    late_steps C' (c := Sum.elim (Sum.elim Tries.Call.isOra fun _ => true) fun _ => true) (s := true) (k := 2) (w := work ℓ) one_le_two
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) (calls_answer C' (side := true) (b := 1) (e := 0) (d := 1)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => le_rfl) msg (fun _ => .inl le_rfl) ?_ ?_ ?_ (by simp)) (by omega),
    late_steps C' (c := onBelow (Sum.elim Tries.Call.isOra fun _ => false)) (s := false) (k := 1) (w := work ℓ) le_rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) (calls_answer C' (side := false) (b := 1) (e := 0) (d := 0)
        (fun _ => id) (fun _ => id) (fun _ => le_rfl) msg (fun _ => .inl le_rfl) (by simp) ?_ ?_ (by simp)) (by omega),
    late_steps C' (c := onBelow (Sum.elim (!Tries.Call.isOra ·) fun _ => false)) (s := false) (k := 1) (w := 2 ^ ℓ.n) le_rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) (calls_answer C' (side := false) (b := 0) (e := 1) (d := 0)
        (fun _ => id) (fun _ => id) (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) (fun _ => .inl le_rfl) (by simp)
        (by simpa using Nat.one_le_two_pow) (by simpa using Nat.one_le_two_pow) (by simp)) (by omega)⟩
  · have := (Made.solves _ _ _ _ _ _ _ _ _ (front C') _ _ _ _ _ (front_reads C')).2.1 _ _ _ _ _ (back ℓ W) _ _ _ _ (back_reads)
    simp only [max_assoc, max_self] at this
    exact this
  all_goals unfold work; simp <;> omega
theorem codes : Codes := by
  intro j hj ℓ W G _ code
  have one {Q' Z G : Type} {R' : Q' → Type} {V : Z → Type} [AddCommGroup G] (e : (y : Q' ⊕ Z) → Common.Two R' V y → G) (z : Z)
      (f : V z → G) : Ends (onSide fun _ => true) e (.ask (.inr z) fun r => .ret (f r)) j :=
    ⟨rfl, by rw [if_neg (by omega)]; exact ⟨hj, fun _ => trivial⟩⟩
  refine ⟨fun | .inl (.h x) => code _ | .inl (.pad _ _ _ d) => fun r => code (Dig × Wraps ℓ) (d, r) | .inr z => code _,
    fun h z h' => ?_, fun t x hx => ?_⟩
  · rcases z with (x | ⟨g, i, S, d⟩) | z
    · exact h'
    · exact fun a b e => (Prod.mk.inj (h (.s (.cm g i S 0)) rfl e)).2
    · exact h'
  · cases x with
    | s x =>
      refine .inr ?_
      cases x <;> simp only [lateReads, frontReads, Sess.reads, overlaid, split]
      case handle l =>
        refine ⟨rfl, ?_⟩
        rw [if_neg (by omega)]
        refine ⟨hj, fun a => ?_⟩
        dsimp only [Prog.bind]
        cases t.2.find? (fun x => decide (x.2 = a)) <;> refine ⟨rfl, ?_⟩ <;> split <;>
          first | exact ⟨0, fun r => by rw [zero_add]; rfl⟩ | exact ⟨by omega, fun _ => trivial⟩
      all_goals try exact one _ _ _
      all_goals rcases t.1 _ with _ | v <;> [skip; trivial]
      · exact one _ _ _
      · exact one _ _ _
      · refine ⟨rfl, ?_⟩
        rw [if_neg (by omega)]
        refine ⟨hj, fun r => ⟨rfl, ?_⟩⟩
        split
        · exact ⟨0, fun r => by rw [zero_add]; rfl⟩
        · exact ⟨by omega, fun _ => trivial⟩
    | f y => exact .inl ⟨.f y, id, rfl, rfl, fun _ => rfl⟩
    | _ => cases hx
end Rime.Lists
