import Rime.Proof.Shake.Full
import Rime.Proof.Shake.FullPass
import Rime.Proof.Shake.Relabel
import Rime.Proof.Shake.RowsSpec
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Rows
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Shake.Passing
section
variable {I Q α I' Q' α' β τ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem no_side {o : Q → Bool} : (Sum.elim o fun _ : _root_.Empty => true) = onBelow o :=
  funext fun | .inl _ => rfl | .inr e => e.elim
theorem leaves_bind {A : α → Prop} {B : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves A p) (h' : ∀ a, A a → Leaves B (f a)) :
    Leaves B (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem serve_still {h : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x s, Leaves (·.2 = s) (h x s)) (p : Prog Q R α) (s : τ) :
    Leaves (·.2 = s) (p.serve h s) := by
  induction p generalizing s with
  | ret _ => rfl
  | draw q k ih => exact fun b => ih b s
  | ask x k ih => exact leaves_bind (e x s) fun r c => c ▸ ih r.1 r.2
theorem leaves_right {Z₀ : Type} {V₀ : Z₀ → Type} {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Leaves P p) :
    Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | z <;> exact fun r => ih r (h r)
theorem spends_via {c : Q → Bool} {c' : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} {k : ℕ}
    (e : ∀ x, Law.Calls c' (r x) (k * (c x).toNat)) {p : Prog Q R β} {P : β → Prop} :
    ∀ {n}, Law.Spends c p n (fun a _ => P a) → Law.Spends c' (p.via r) (k * n) fun a _ => P a := by
  induction p with
  | ret a => exact fun h => h
  | draw q f ih => exact fun h b hb => ih b (h b hb)
  | ask x f ih =>
    intro n h
    refine Law.spends_bind.2 (Law.spends_of_calls (e x) (Nat.mul_le_mul_left k h.1) fun a m l => spends_mono (ih a (h.2 a)) ?_)
    rw [Nat.mul_sub]; exact l
theorem leads_rename (e : Q → Q') (back : (y : Q) → R' (e y) → R y) {o : Q → Bool} {o' : Q' → Bool} (same : ∀ y, o' (e y) = o y) (j) :
    ShapedAbove (Model.rename (I := I) (α := α) R' e back) o o' (fun _ => ()) (fun _ => True) id 0 1 j False :=
  ⟨fun _ y => .ask (.inl (e y)) fun r => .ret (back y r), fun _ => True,
    ⟨fun _ _ _ => rfl, fun _ y _ hy => ⟨(same y).trans hy, le_rfl, fun _ => trivial⟩⟩,
    ⟨fun _ => trivial, fun y _ hy _ => ⟨(congrArg Bool.toNat ((same y).trans (Bool.eq_false_iff.2 hy))).le, fun _ => trivial⟩,
      fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun _ _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
end
section
variable {ρ : Row} {W : World ρ.n} (C : Whole.Coding (signer ρ W))
theorem leads_down {O : Type} (Rep : O → Type) (j) :
    ShapedAbove (Model.down ρ W Rep) Sum.isLeft Sum.isLeft (fun _ => ()) (fun _ => True) id 0 2 j False := by
  refine ⟨fun _ => fun
      | .inl o => .ask (.inl (.inl o)) .ret
      | .inr y => Prod.fst <$> Model.relay y ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, fun _ => True, ⟨?_, ?_⟩,
    ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩, ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  · rintro s (o | y) h
    exacts [rfl, nomatch h]
  · rintro t (o | y) k h
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, nomatch h]
  · rintro (o | y) s h -
    · exact absurd rfl h
    · exact spends_of (no_side.symm ▸ Small.down_quiet y s) (leaves_true _)
  · rintro (o | y) s h -
    · exact absurd rfl h
    · exact spends_of (Small.relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y s) (leaves_true _)
theorem leads_bytes (j) : ShapedAbove (toBytes C true) Sum.isLeft Whole.Ask.isOra (fun _ => ()) (fun _ => True) id 0 1 j False :=
  leads_rename _ _ (by rintro (z | y) <;> rfl) j
theorem leads_whole (j) :
    ShapedAbove (Whole.toTyped C true) Whole.Ask.isOra Call.isOra (fun _ => ()) (fun _ => True) (Whole.weight true) 0 1 j False := by
  have t (m : Call (signer ρ W) ⊕ Bytes → Bool) (n) (e : ∀ x : Call (signer ρ W), ¬ x.isOra → (m (.inl x)).toNat ≤ n) :
      (Whole.toTyped C true).Steps Whole.Ask.isOra m (fun _ => True) n := ⟨fun _ => trivial, fun x s o _ => by
    rcases x with _ | ⟨x, ok⟩
    · exact (o rfl).elim
    · exact ⟨e x fun h => o ((Whole.point_ora C (.send x ok)).symm.trans h), fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact ⟨_, _, Whole.typed_reads C true, t _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], t _ 1 fun _ _ => Bool.toNat_le _,
    fun _ _ => trivial, False.elim⟩
theorem leads_recs (use j) : ShapedAbove (recs (signer ρ W) use) Call.isOra Call.isOra (fun _ => ()) (fun _ => True) id 0 1 j False := by
  have s (c : Call (signer ρ W) ⊕ _root_.Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) :
      (recs (signer ρ W) use).Steps Call.isOra c (fun _ => True) n :=
    ⟨fun _ => trivial, fun x s o _ => by cases x <;> exact ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => by cases use <;> trivial⟩
  exact ⟨fun _ x => .ask (.inl x) .ret, _, ⟨fun s x o => (by cases x <;> first | rfl | cases o), fun _ x k o => ⟨o, le_rfl, fun _ => trivial⟩⟩,
    s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], s _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
theorem leads_mat (j) : ShapedAbove (toMat C) (Wide.Ask.isOra Sum.isLeft) Sum.isLeft (fun _ => ()) (fun _ => True) (· + 1) 0 1 j False :=
  ⟨_, _, Wide.narrow_reads fun _ => rfl, Wide.narrow_steps _ _ fun _ o => (congrArg Bool.toNat (Bool.eq_false_iff.2 o)).le,
    Wide.narrow_steps _ _ fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
theorem leads_spots (j) :
    ShapedAbove (toSpots C) Sum.isLeft (Wide.Ask.isOra Sum.isLeft) (fun _ => ()) (fun _ => True) (max · 1) 0 1 j False := by
  have s (c) (n) (e : ∀ y h, (c (.inl (.send (.inr y) h))).toNat ≤ n) : (toSpots C).Steps Sum.isLeft c (fun _ => True) n :=
    ⟨fun _ => trivial, fun | .inl _, _, o, _ => (o rfl).elim | .inr y, _, _, _ => ⟨e y _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact ⟨_, _, Fully.spots_reads C, s _ 0 fun _ _ => le_rfl, s _ 1 fun _ _ => le_rfl, fun _ _ => trivial, False.elim⟩
end
variable {ρ : Row} {σ VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) {S : Coded C.L VK σ} {c : ℕ}
theorem leads_marker (ok : S.Ok c) (j) :
    ShapedAbove (marker C S) Sum.isLeft Plan.onHash (fun _ => ()) (fun _ => True) id (ρ.n * (c + 3) + 3) 2 j False := by
  have b : Bits (W₀ := W₀) (lab := lab) (σ := σ) Plan.onHash true false false := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have b' : Bits (W₀ := W₀) (lab := lab) (σ := σ) (!Plan.onHash ·) false true true := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun _ => fun | .inl z => .ask (.inl (.inl (.inl z))) .ret | .inr y => Prod.fst <$> relay C S y ⟨fun _ => none, none, []⟩,
    fun _ => True, ⟨?_, ?_⟩, no_side.symm ▸ ⟨fun _ => trivial, ?_, fun a s _ => ?_⟩, ⟨fun _ => trivial, ?_, fun a s _ => ?_⟩,
    fun _ _ => trivial, False.elim⟩
  · rintro s (z | y) h
    exacts [rfl, nomatch h]
  · rintro t (z | y) k h
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, nomatch h]
  · rintro (z | y) s u -
    · exact (u rfl).elim
    · exact some_of _ (on_relay _ ok b y s) (by simp)
  · exact Law.calls_mono (on_last _ ok b a s) (by simp)
  · rintro (z | y) s u -
    · exact (u rfl).elim
    · exact some_of _ (on_relay _ ok b' y s) (by simp)
  · exact Law.calls_mono (on_last _ ok b' a s) (by simp)
theorem rekey_still (x s) : Leaves (·.2 = s) ((rekey C S).inner Nothing x s) := by
  rcases x with (((z | x) | ⟨j, m, rnd⟩) | e)
  · exact leaves_right (Whole.leaves_fmap (leaves_true _) fun _ _ => rfl)
  · refine leaves_right ?_
    cases x
    case name p => obtain ⟨a, _ | τ⟩ := s; exacts [rfl, fun _ => rfl]
    all_goals exact fun _ => rfl
  · exact leaves_right (Whole.leaves_fmap (leaves_true _) fun _ _ => rfl)
  · exact e.elim
theorem leads_lift (ok : S.Ok c) (j) :
    ShapedAbove (lift C S) Sum.isLeft Sum.isLeft (·.2.2) (Carried ρ.n) id ((ρ.n + 1) * (c + 4)) 1 j False := by
  have l : ρ.n * (c + 3) + 3 + c ≤ (ρ.n + 1) * (c + 4) := by ring_nf; omega
  have l' : ρ.n * c ≤ (ρ.n + 1) * (c + 4) := by ring_nf; omega
  have side : (Sum.elim Sum.isLeft fun _ : (lift C S).Z => true) =
      onBelow (Sum.isLeft (α := Hash) (β := Model.Move ρ (marked W₀ lab σ))) :=
    funext fun | .inl _ => rfl | .inr (.inl e) => e.elim | .inr (.inr e) => e.elim
  have first (vk) : Leaves (fun y => Carried ρ.n y.2.2.2) ((lift C S).first vk) :=
    leaves_bind (leaves_right (Whole.leaves_fmap (B := fun y => Carried ρ.n y.2.2) (leaves_true _) fun _ _ _ => carrying_length))
      fun y h => (h : Carried ρ.n y.2.2)
  have host (y s) (h : Carried ρ.n s.2.2) : Leaves (fun r => Carried ρ.n r.2.2.2) ((lift C S).host (.inr y) s) :=
    Whole.leaves_fmap (serve_still (rekey_still C) _ s.2) fun r e => by rw [← e] at h; exact h
  refine ⟨fun τ => fun
      | .inl z => Prod.fst <$> (lift C S).host (.inl z) (⟨fun _ => none, none, []⟩, fun _ => none, τ)
      | .inr y => Prod.fst <$> (lift C S).host (.inr y) (⟨fun _ => none, none, []⟩, fun _ => none, τ),
    fun s => Carried ρ.n s.2.2, ⟨?_, ?_⟩, side.symm ▸ ⟨fun i => ?_, ?_, fun a s _ => ?_⟩, ⟨fun i => ?_, ?_, fun a s _ => ?_⟩,
    fun _ h => h, False.elim⟩
  · rintro s ((z | z) | y) h
    exacts [rfl, rfl, nomatch h]
  · rintro t ((z | z) | y) k h
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, ⟨rfl, le_rfl, fun _ => trivial⟩, nomatch h]
  · exact spends_of (Law.calls_mono (on_start _ (h := true) (fun _ => rfl) ok i) (by simpa using l')) (first i)
  · rintro (z | y) s u h
    · exact (u rfl).elim
    · exact spends_of (Law.calls_mono (on_host _ (h := true) (y := false) (fun _ => rfl) (fun _ => rfl) ok y s) (by simpa using l))
        (host y s h)
  · exact Law.calls_mono (on_end _ (h := true) (y := false) (fun _ => rfl) (fun _ => rfl) ok a s) (by simp; omega)
  · exact spends_of (Law.calls_mono (on_start _ (h := false) (fun _ => rfl) ok i) (by simp)) (first i)
  · rintro (z | y) s u h
    · exact (u rfl).elim
    · exact spends_of (Law.calls_mono (on_host _ (h := false) (y := true) (fun _ => rfl) (fun _ => rfl) ok y s) (by simp)) (host y s h)
  · exact Law.calls_mono (on_end _ (h := false) (y := true) (fun _ => rfl) (fun _ => rfl) ok a s) (by simp)
end Rime.Shake.Rows
