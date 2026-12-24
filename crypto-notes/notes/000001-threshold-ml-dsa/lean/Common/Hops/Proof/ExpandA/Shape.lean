import Common.Hops.Main
import Common.Hops.Reduction
import Common.Hops.Statement.ShortStream
/-! # The calls of the reduction -/
noncomputable section
namespace Common.ExpandA
open Classical Function Hop
variable {I Q α : Type} {R : Q → Type} {o : Q → Bool} {ok : Q → Prop} {ask : Rho → Q} {rd : (rho : Rho) → R (ask rho) → Mat}
theorem narrow_reads (h : ∀ rho, o (ask rho)) : (narrow I R α ok ask rd).Reads (Ask.isOra o) o (fun _ => ()) (narrowAns ask rd) (· + 1) :=
  ⟨fun _ x _ => by cases x <;> rfl, fun _ x k e => by
    cases x with
    | x p => exact ⟨h _, by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    | send c _ => exact ⟨e, by omega, fun _ => trivial⟩⟩
theorem narrow_steps (c : Q ⊕ Spot → Bool) (n : ℕ) (e : ∀ x, ¬ o x → (c (.inl x)).toNat ≤ n) :
    (narrow I R α ok ask rd).Steps (Ask.isOra o) c (fun _ => True) n :=
  ⟨fun _ => trivial, fun | .x _, _, u, _ => (u rfl).elim | .send y _, _, u, _ => ⟨e y u, fun _ => trivial⟩, fun _ _ _ => trivial⟩
theorem forwards {I' Q' α' D : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o' : Q' → Bool} {data : L.σ → D} {ans c}
    (ne : Nonempty L.σ) (p : L.Reads o o' data ans c) (s : L.Steps o (onBelow o') (fun _ => True) 0)
    (f : ∀ i, Law.Calls (onBelow (!o' ·)) (L.first i) 0) (g : ∀ x s, ¬ o x → Law.Calls (onBelow (!o' ·)) (L.host x s) 1)
    (l : ∀ a s, Law.Calls (onBelow (!o' ·)) (L.last a s) 0) {A} {v : Gains} {N} (b : v.Bounds o A) (n : Sends o A N) :
    (v.under c 0).Bounds o' (L.run A) ∧ Sends o' (L.run A) N := by
  have P := Hop.passes _ _ _ _ _ _ _ _ L o o' c (solves _ _ _ _ _ _ _ _ _ L o o' data ans c p).1
  refine ⟨P.1 ne A v _ (by simpa using (owns _ _ _ _ _ _ _ _ L o _ A N n).1 _ 0 s) b,
    P.2.1 A _ ((owns _ _ _ _ _ _ _ _ L o _ A N n).2.1 (fun _ m => m) N ⟨fun i => ?_, fun x s m e => ?_, fun a s m => Law.calls_mono (l a s) (Nat.zero_le _)⟩)⟩
  · exact Law.spends_of_calls (f i) (Nat.zero_le _) fun _ _ u => by omega
  · exact Law.spends_of_calls (g x s e) (by omega) fun _ _ u => by omega
theorem passing : Passes := fun _ _ _ _ o _ _ _ _ _ _ h b n =>
  forwards ⟨()⟩ (narrow_reads h) (narrow_steps _ _ fun x e => by show (o x).toNat ≤ 0; simp [e]) (fun _ => trivial)
    (fun | .x _, _, u => (u rfl).elim | .send y _, _, u => ⟨Bool.toNat_le _, fun _ => trivial⟩) (fun _ _ => trivial) b n
theorem small_ask (h : Small o R) : Small (Ask.isOra o) (Ask.Reply R (ok := ok)) := by
  obtain ⟨M, h⟩ := h
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (Stream ↪ Fin N) := ⟨_, ⟨(Fintype.equivFin Stream).toEmbedding⟩⟩
  exact ⟨M + N, fun | .x _, _ => ⟨e.trans (Fin.natAddEmb M)⟩ | .send c _, u => (h c u).map (·.trans (Fin.castAddEmb N))⟩
theorem narrow_flat : Flat (narrow I R α ok ask rd).ν := by
  have flat {β : Type} (f : Fintype β) (n : Nonempty β) : Flat (V := fun _ : Spot => β) fun _ => @unif β f n := fun _ => ⟨f, n, rfl⟩
  unfold narrow; dsimp only; exact flat _ _
theorem narrow_cheap : Cheap := fun I _ α R _ o ok ask rd h s =>
  reduces _ _ _ _ _ _ _ _ _ (narrow I R α ok ask rd) _ _ _ _ _ [Full] (· + 1) (fun _ => True) 0 4 (narrow_reads h)
    (narrow_steps _ _ fun x e => by show (o x).toNat ≤ 0; simp [e]) (fun _ _ => trivial)
    ⟨narrow_flat, fun _ => List.mem_singleton.2 rfl⟩ (small_ask s) s (.inl le_rfl)
end Common.ExpandA
