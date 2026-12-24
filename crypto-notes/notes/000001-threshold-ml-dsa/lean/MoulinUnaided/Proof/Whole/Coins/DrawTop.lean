import MoulinUnaided.Proof.Whole.Channels.DrawRow
import MoulinUnaided.Proof.Whole.Coins.DrawSide
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Function Common Shared.Gauss
variable {ι L B I Q α I' Q' α' Z β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
namespace Hash

theorem own_none {S : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ S.Z → Bool} (first : ∀ i, Law.Calls c (S.first i) 0)
    (host : ∀ x s, ¬ o x → Law.Calls c (S.host x s) 0) (last : ∀ a s, Law.Calls c (S.last a s) 0) (A : I → Prog Q R α) :
    S.Own o c A 0 := by
  have all (p : Prog Q R α) : ∀ s n, S.Mine o c p s n := by
    induction p with
    | ret a => exact fun s n => Law.calls_mono (last a s) (Nat.zero_le n)
    | draw q k ih => exact fun s n b _ => ih b s n
    | ask x k ih =>
      intro s n
      unfold Layer.Mine
      split_ifs with hx
      · exact fun r => ih r s n
      · exact Law.spends_of_calls (host x s hx) (Nat.zero_le n) fun r m _ => ih _ _ m
  exact fun i => Law.spends_of_calls (first i) le_rfl fun y m _ => all _ _ m
variable (K : ℕ)
abbrev callsG : Indexed ι L ⊕ Key → Bool := marked fun _ => false
theorem up_silent (p : Prog (Indexed ι L ⊕ Z) (Two (fun _ => ℕ) V) β) : Law.Calls (onBelow callsG) (up B K p) 0 := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih => rcases y with y | z <;> exact ⟨le_rfl, ih⟩
theorem weigh_up {p : Prog (Indexed ι L ⊕ Z) (Two (fun _ => ℕ) V) β} {j j' n : ℕ} (h : Weigh (fun _ => false) j p n) :
    Weigh callsG j' (up B K p) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q k ih => exact h
  | ask y k ih =>
    rcases y with y | z
    · exact absurd h.1 (by simp)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable [Fintype B] [Nonempty B] {Γ : Game I R α} (m : Marking ι L Γ) (read : L → PMF ℕ → Option (B → ℕ)) {o : Q → Bool} {k : ℕ}
omit [Fintype B] [Nonempty B] in
theorem beside_profile (h : Γ.Profile o (fun _ => false) fun _ => k) : (m.beside B K).Profile (marked o) callsG (max k ·) := by
  rintro (x | y) s hx
  · obtain ⟨f, e, w⟩ := h x s.1 hx
    have plain := (e ▸ m.marks.2.1 x s.1 : Marks _ _).plain (w 1) s.2
    refine ⟨up B K (moved f), ((beside_eq K m).2.1 x s).trans ?_, fun j =>
      weigh_mono (weigh_up K (weigh_moved (w 1))) (le_max_left ..)⟩
    exact (congrArg (up B K) ((congrArg (_ <$> ·) plain).trans (Functor.map_map ..))).trans (Hop.via_map ..)
  · exact ⟨call (Sum.inl (Sum.inr y)), rfl, fun j => weigh_below rfl (le_max_right ..)⟩
omit [Fintype B] [Nonempty B] in
theorem beside_own (A : I → Prog _ (With B K R) α) : (m.beside B K).Own (marked o) (onBelow callsG) A 0 :=
  own_none (fun i => (beside_eq K m).1 i ▸ up_silent K _) (fun
    | .inl x, s, _ => (beside_eq K m).2.1 x s ▸ up_silent K _
    | .inr _, _, h => (h rfl).elim) (fun a s => (beside_eq K m).2.2 a s ▸ up_silent K _) A
omit [Fintype B] [Nonempty B] in
theorem names_profile {o' : _ → Bool} (ask : ∀ y, o' (.ask y ())) : (toNames ι K read).Profile callsG o' id := by
  rintro (y | y) s hx
  · exact absurd hx (by simp)
  · exact ⟨call (Sum.inl (Keyed.Call.ask y ())), rfl, fun j => weigh_below (ask y) le_rfl⟩
omit [Fintype B] [Nonempty B] in
theorem names_own {o' : _ → Bool} (eval : ∀ c, o' (.eval c () trivial) = false)
    (D : Caller (With B K fun _ : Indexed ι L => ℕ)) : (toNames ι K read).Own callsG (onBelow o') D 0 := by
  refine own_none (S := toNames ι K read) (fun _ => calls_pure _) ?_ (fun _ _ => calls_pure _) D
  rintro (⟨c, n, l, p⟩ | y) s hx
  · simp only [toNames]
    split_ifs
    · cases read l p with
      | none => exact fun _ _ => trivial
      | some r => exact ⟨(congrArg Bool.toNat (eval c)).le, fun _ => trivial⟩
    · exact fun _ _ => trivial
  · exact (hx rfl).elim
theorem hashing_profile : (hashing K read : Game Unit (With B K fun _ : Indexed ι L => ℕ) Bool).Profile callsG
    (fun _ => false) fun _ => 1 := by
  rintro (y | y) s hx
  · exact absurd hx (by simp)
  · exact ⟨call (Sum.inr y), rfl, fun j => weigh_side y le_rfl⟩
end Hash
open MoulinUnaided.Whole.Draws.Hash

theorem hashed : Hashed := fun ι L I Q α B R _ _ _ Γ m K read o k δ A v hδ hr hp hv => by
  intro N
  have state : Nonempty Γ.σ := ⟨(lazy Γ.ν (raise (Γ.first ())) fun _ => none).support_nonempty.some.2⟩
  have v₁ := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (beside_profile K m hp)).1 ⟨(state.some, fun _ => 0)⟩ A v 0 (beside_own K m A) hv
  have near := tools.keyed Key ι Unit (fun _ => Fin K → B) (fun _ _ => True) (fun _ => unif _) (Fintype.card ι) _ _
    (fun _ => Finset.card_le_univ _) ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (names_profile K read fun _ => rfl)).1 ⟨()⟩ _ _ 0
      (names_own K read (fun _ => rfl) _) v₁)
  have keys : (Fintype.card Key : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have late := late_apart K m read hδ hr A
  rw [Marking.hashed, chance_comp, early_eq]
  simp only [keys, Gains.under, id, Nat.mul_zero, Nat.add_zero, ← pow_succ'] at near
  exact near.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add late le_rfl)) le_rfl)
theorem passing : Passing := fun ι L I Q α B R _ _ K o => by
  refine ⟨fun Γ m read k h => (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (beside_profile K m h)).2.2 _ _ _ _ _ _ _
    (hashing_profile K read), ⟨fun _ => fun | .inl x => call (Sum.inl x) | .inr y => call (Sum.inr y), ?_, ?_⟩,
    ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩, fun _ => trivial, ?_, fun _ _ _ => trivial⟩
  · rintro s (x | y) _ <;> rfl
  · rintro t (x | y) j hx
    exacts [weigh_below hx (le_max_left ..), weigh_side y (le_max_right ..)]
  · rintro (x | y) s hx _
    · exact ⟨(congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le, fun _ => trivial⟩
    · exact (hx rfl).elim
  · rintro (x | y) s hx _
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · exact (hx rfl).elim
end MoulinUnaided.Whole.Draws
