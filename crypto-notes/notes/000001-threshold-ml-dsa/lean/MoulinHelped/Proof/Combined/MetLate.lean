import MoulinHelped.Proof.Combined.MetEarly
import MoulinHelped.Proof.Packed.BoundWiden
import MoulinHelped.Proof.TopCallsState
open MoulinHelped.ByteBlame MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinHelped.ByteBlame
variable {G : Setup} {β : Type} {o : ℕ} {l : Link G}

theorem tri_late (S : List (Party G)) (p : PostCommit G β) (v : ByteBlame.View G) (x : Party G → ByteMove G) (new opens : Bool) (c : Party G → ℕ) (due : Option MoulinMajority.Vals)
    (g : Sized l) (f : Fine p o fun _ _ => True) :
    Tri (2 ^ 22) (ByteBlame.coordAfterCommit S p l v x new opens c due) o 128 0 128 fun e => ∀ y, e = .inr y → Sized y.2.1 := by
  induction p generalizing l v x new opens c due o with
  | done b =>
    exact (tri_gather g _ _ _).bind fun _ _ => tri_pure (Nat.zero_le _) le_rfl
      (by split_ifs <;> first | exact fun _ h => h.elim | (rintro _ ⟨⟩; exact g))
  | fail =>
    exact (tri_gather g _ _ _).bind fun _ _ => tri_pure (Nat.zero_le _) le_rfl
      (by split_ifs <;> first | exact fun _ h => h.elim | (rintro _ ⟨⟩; exact g))
  | ask z k ih =>
    rw [ByteBlame.coordAfterCommit]
    exact (costs_oracles (calls_serve ..)).after (o' := o - z.cost) (by have := f.1; omega) fun y _ => ih _ _ _ _ _ _ _ g (f.2 _)
  | send s k ih =>
    have done {a : Finding G} {n : ℕ} : Tri (2 ^ 22) (pure (.inl a) : ByteBlame.Coordinator G _) n 128 0 128
        fun e : Finding G ⊕ Option β × Link G × (Party G → ℕ) => ∀ y, e = .inr y → Sized y.2.1 := tri_pure (Nat.zero_le _) le_rfl nofun
    have g₁ : Sized (match s.step with | .testValue y => { l with live := (List.range 32).countP (y · ≠ none) } | _ => l) := by
      split; exacts [⟨g.old, g.new, g.tries, g.audited⟩, g]
    rw [ByteBlame.coordAfterCommit]
    refine (tri_gather g₁ _ _ _).bind fun ⟨w, at'⟩ _ => tri_ite done (tri_ite done ?_)
    split
    · refine tri_ite (tri_pure (Nat.zero_le _) le_rfl (by rintro _ ⟨⟩; exact g₁)) ?_
      exact (costs_taking g₁ _).after (o' := 1024) (by omega) fun ⟨l', r, _⟩ g' =>
        ih _ _ _ _ _ _ _ _ ⟨g'.old, g'.new, g'.tries, g'.audited⟩ (f _ _)
    · exact done
theorem Sized.among (g : Sized l) {s : Finset (Party G)} (h : s ⊆ l.task.parties) : Sized { l with task := l.task.among s } := by
  have g' := g
  obtain ⟨g1, g2, g3, g4⟩ := g
  unfold Task.among
  split
  · rename_i S key K e
    rw [e] at g1 g2 g3 h
    exact ⟨(card_le_card h).trans g1, g2, g3, g4⟩
  · exact g'
theorem tri_brief (S : List (Party G)) (p : PostCommit G β) (v : ByteBlame.View G) (x : Party G → ByteMove G) (new : Bool) (c : Party G → ℕ)
    (g : Sized l) (f : Fine p o fun _ _ => True) : Tri (2 ^ 22) (ByteBlame.fastSession S p l v x new c) o 128 0 128 fun _ => True := by
  induction p generalizing l v x new c o with
  | done b => exact (tri_gather (g.among (Task.keepers_old _)) _ _ _).bind fun _ _ => tri_pure (Nat.zero_le _) le_rfl trivial
  | fail => exact (tri_gather (g.among (Task.keepers_old _)) _ _ _).bind fun _ _ => tri_pure (Nat.zero_le _) le_rfl trivial
  | ask z k ih =>
    rw [ByteBlame.fastSession]
    exact (costs_oracles (calls_serve ..)).after (o' := o - z.cost) (by have := f.1; omega) fun y _ => ih _ _ _ _ _ g (f.2 _)
  | send s k ih =>
    have g₁ : Sized (match s.step with | .testValue y => { l with live := (List.range 32).countP (y · ≠ none) } | _ => l) := by
      split; exacts [⟨g.old, g.new, g.tries, g.audited⟩, g]
    rw [ByteBlame.fastSession]
    refine (tri_gather (g₁.among (Task.keepers_old _)) _ _ _).bind fun ⟨w, at'⟩ _ =>
      tri_ite (tri_pure (Nat.zero_le _) le_rfl trivial) (tri_ite (tri_pure (Nat.zero_le _) le_rfl trivial) ?_)
    refine (tri_hear _).bind fun a _ => ?_
    exact (costs_taking g₁ _).after (o' := 1024) (by omega) fun ⟨l', r, _⟩ g' => ih _ _ _ _ _ _ g' (f _ _)
theorem Sized.turn (g : Sized l) {T : Task G} (h1 : #T.parties ≤ 128) (h2 : T.receivers = ∅) (h3 : T.attempts ≤ 32) (c : Prop) [Decidable c] :
    Sized (if c then l else { l with task := T, n := 17 }) := by
  split_ifs; exacts [g, ⟨h1, h2, h3, g.audited⟩]
theorem tri_waves (g : Sized l) (S : List (Party G)) (c : Party G → ℕ) (n : ℕ) (p : ReadyBatch) (signed : Bool) :
    Tri (2 ^ 22) (ByteBlame.signingSessions l S c n p signed) o 128 0 128 fun _ => True := by
  induction n generalizing p signed o with
  | zero => exact tri_pure (Nat.zero_le _) le_rfl trivial
  | succ n ih =>
    rw [ByteBlame.signingSessions]
    refine (tri_hear _).bind fun a _ => ?_
    extract_lets kind
    split
    · refine (costs_hashAt _ _).after (o' := 1024) (by omega) fun d _ => ?_
      extract_lets l' x
      refine (tri_ite (Tri.map _ (tri_brief _ _ _ _ _ _ (by exact ⟨g.old, g.new, g.tries, g.audited⟩) (Fast.Top.calm_short _ _ _ _ _)))
        ((tri_late _ _ _ _ _ _ _ _ (by exact ⟨g.old, g.new, g.tries, g.audited⟩) (calm_signing _ _ _ _ _)).mono le_rfl le_rfl le_rfl le_rfl
          fun _ _ => trivial)).bind fun e _ => ?_
      split
      exacts [tri_pure le_rfl le_rfl trivial, (tri_hear _).bind fun _ _ => ih _ _]
    · exact tri_pure (Nat.zero_le _) le_rfl trivial
theorem tri_batch (a : ByteBlame.CorruptReply G) (S : List (Party G)) (i : Party G) (K : Size) (n : ℕ) (hS : #S.toFinset ≤ 128) (hK : K.attempts ≤ 32) :
    Tri (2 ^ 22) (ByteBlame.batch a S i K n) 1027 128 0 128 fun _ => True := by
  unfold ByteBlame.batch
  refine (costs_oracles (Hop.calls_one _)).after (o' := 1026) le_rfl fun A _ => (costs_hashAt _ _).after (o' := 1025) le_rfl
    fun _ _ => (costs_hashAt _ _).after (o' := 1024) le_rfl fun y _ =>
      (tri_early _ _ _ _ _ _ _ (by exact ⟨hS, rfl, hK, Nat.zero_le _⟩)).bind fun e g => ?_
  split
  · have g₁ := g _ rfl
    have h1 : #(Task.batch S.toFinset a.key K : Task G).afterCommit.parties ≤ 128 := by
      rw [Task.after_old]; exact (card_le_card (Task.holders_subset _)).trans hS
    have h2 : (Task.batch S.toFinset a.key K : Task G).afterCommit.receivers = ∅ := by rw [Task.after_new]; rfl
    have h3 : (Task.batch S.toFinset a.key K : Task G).afterCommit.attempts ≤ 32 := by rw [Task.after_tries]; exact hK
    refine Tri.map _ ((tri_late _ _ _ _ _ _ _ _ (g₁.turn h1 h2 h3 _) (calm_loading _ _ _ _ _)).bind fun e g => ?_)
    split
    exacts [tri_waves (g _ rfl) _ _ _ _ _, tri_pure le_rfl le_rfl trivial]
  · exact tri_pure (Nat.zero_le _) le_rfl trivial
theorem widen_card (ok : G.Ok) {ρ : ℕ} {p q : Selector G} {z : Search G} {W : List (Party G)} (h : p.pick ρ z = (q, some W)) :
    #(q.widen ρ W).1.toFinset ≤ 128 := by
  have h' : (p.pick ρ z).2 = some W := by rw [h]
  obtain ⟨hWA, -, -, hon⟩ := Bound.pick_prefix h'
  rw [h] at hWA hon
  obtain ⟨-, hSA⟩ := Bound.widen_between (ρ := ρ) q hWA
  refine (card_le_card fun i hi => ?_).trans (Linking.Count.card_on ok ρ)
  exact hon i (hSA.subset (List.mem_toFinset.1 hi))
theorem tri_life (ok : G.Ok) (a : ByteBlame.CorruptReply G) (K n : ℕ) (p : Selector G) (hK : K ≤ 32) :
    Tri (2 ^ 22) (ByteBlame.lifetime a K n p) o 128 0 128 fun _ => True := by
  induction n generalizing p o with
  | zero => exact tri_pure (Nat.zero_le _) le_rfl trivial
  | succ n ih =>
    rw [ByteBlame.lifetime]
    refine (tri_hear _).bind fun a' _ => ?_
    split
    · rename_i p₁ i W e
      have hc := widen_card ok e
      split
      rename_i S k w hw
      rw [hw] at hc
      exact ((tri_batch a _ i _ n hc (show (if p₁.failed then 4 else K) ≤ 32 by split_ifs <;> omega)).mono (by omega) le_rfl le_rfl le_rfl
        fun _ => id).bind fun ⟨_, _, _⟩ _ => (ih _).bind fun ⟨_, _, _⟩ _ => tri_pure le_rfl le_rfl trivial
    · exact tri_pure (Nat.zero_le _) le_rfl trivial
theorem paced_hub (ok : G.Ok) (n : ℕ) : Paced (2 ^ 22) (coordinator (G := G) n) 0 128 fun _ _ _ => True := by
  refine paced_bind (Paced.mono (((tri_hear _).bind fun a _ => (tri_life ok a _ n _ ?_).bind (o'' := 0) (m'' := 0) (Q' := fun _ => True)
    fun _ _ => tri_pure le_rfl (Nat.zero_le _) trivial) _) le_rfl le_rfl fun _ _ _ _ _ _ _ _ => trivial)
  split_ifs with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · omega
end MoulinHelped.OnBytes
