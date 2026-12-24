import Quantum.Proof.BuiltOwn
import Rime.Mldsa87.Proof.Costs.AskBox
import Rime.Mldsa87.Proof.Costs.AskStep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shape
variable {G : Setting} {T : Signer G} {α : Type} {a : Mldsa87.Keygen.Op T → Bool} {g : ℕ} {C' : PieceSet G} {ld : Party G} {r : ℕ}
theorem few_spill (h : Quiet a) {k m : ℕ} {i : Party G} (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (b y) :
    Shape.Few a (spend G 0 k b) (spill (T := T) i m b y) := by
  unfold spill; split
  · refine Shape.Few.mono (few_map (few_list (n := k) (len_below i) fun _ => ?_)) (Nat.le_add_left ..)
    exact mk_of (hd _)
  · exact (zero_text h).mono (Nat.zero_le _)
theorem spends_after {β γ δ : Type} {p : Mid T β} {q : β → Mid T γ} {f : β → γ → δ} {n n' : ℕ} {S : β → Prop} {P : δ → Prop}
    (u : Law.Spends a p n fun o _ => S o) (v : ∀ o, Law.Calls a (q o) n') (w : ∀ o c, S o → P (f o c)) :
    Law.Spends a (p >>= fun o => f o <$> q o) (n + n') fun y _ => P y := by
  induction p generalizing n with
  | ret b => exact Law.spends_map.2 (Law.spends_of_calls (v b) (Nat.le_add_left ..) fun c _ _ => w b c u)
  | draw d k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1.trans (Nat.le_add_right ..), fun y => by
      rw [show n + n' - (a x).toNat = n - (a x).toNat + n' by have := u.1; omega]; exact ih y (u.2 y)⟩
theorem serve_moves (h : Quiet a) (hg : Ids a g) (k : ℕ → ℕ) (hd : ∀ m ct, (a (.dec m ct)).toNat ≤ k m) (s : Up T)
    (ht : ∀ R ∈ s.run, ∀ i j V ct, (a (.take i j V ct)).toNat ≤ k (R.ms i)) (x : Call T) :
    (Law.Spends a (serve C' ld r x s) 0 fun y _ => y.2.insts = s.insts ∨ s.insts.length < G.W.qRun ∧ ∃ e, y.2.insts = s.insts ++ [e]) ∨
    ∃ m i b, s.insts[m]? = some (i, some b) ∧ Law.Spends a (serve C' ld r x s) (spend G g (k m) b + spend G 0 (k m) b) fun y _ =>
      ∃ o, stage o < stage (some b) ∧ y.2.insts = s.insts.set m (i, o) := by
  cases x with
  | ora z => exact .inl ⟨h.off rfl, fun _ => .inl rfl⟩
  | name p => exact .inl (.inl (by dsimp only; split <;> rfl))
  | start i =>
    left; rw [serve]; split
    · split
      · rename_i e
        exact Law.spends_map.2 ((spends_of (zero_start h _) (leaves_true _)).imp fun _ _ _ => .inr ⟨e.2.1, _, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  | step m y =>
    rw [serve]; split
    · rename_i p i b _ e
      refine .inr ⟨m, i, b, e, spends_after (spends_of (few_step' h hg (hd m) s (fun R u v => v ▸ ht R u i) b y) (next_step s b y))
        (fun o => by cases o; exacts [few_spill h (hd m) b y, trivial]) fun o _ u => ⟨_, ?_, rfl⟩⟩
      cases o
      · cases b <;> simp [stage]
      · exact u _ rfl
    · exact .inl (.inl rfl)
  | recover i y =>
    left; rw [serve]; split
    · split
      · refine spends_after (n := 0) (n' := 0) (spends_of (zero_recover h s y) (next_recover s y))
          (fun o => by cases o; exacts [zero_text h, trivial]) fun o _ u => .inl ?_
        cases o; exacts [rfl, (u _ rfl).1]
      · exact .inl rfl
    · exact .inl rfl
  | request n l y =>
    left; rw [serve]; split
    · exact Law.spends_map.2 ((spends_of (calls_via (k := 0) (Shape.calls_none _) fun _ => mk_of (h.off rfl)) (leaves_true _)).imp
        fun _ _ _ => .inl rfl)
    · exact ⟨h.off rfl, fun _ => .inl rfl⟩
    · exact .inl rfl
  | away i y =>
    left; rw [serve]; split
    · exact Law.spends_map.2 ((spends_of (zero_text h) (leaves_true _)).imp fun _ _ _ => .inl rfl)
    · exact .inl rfl
theorem spends_alone {p : Mid T α} {n : ℕ} {P : α → ℕ → Prop} (h : Law.Spends a p n P) : Law.Spends (onBelow a) (alone p) n P := by
  induction p generalizing n with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem ends_quiet (h : Quiet a) : (∀ i, Law.Spends (onBelow a) ((upper C' ld T r).first i) 0 fun y _ => y.2.insts = [] ∧ y.2.run = none) ∧
    ∀ b s, Law.Calls (onBelow a) ((upper C' ld T r).last b s) 0 := by
  refine ⟨fun _ => spends_alone (spends_of (calls_add (n := 0) (m := 0) ?_ fun _ => trivial) (leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩)),
    fun b s => Law.calls_iff.2 (spends_alone (Law.calls_iff.1 ?_))⟩
  · simpa using calls_each (n := 0) fun i => by split; exacts [zero_text h, trivial]
  · exact few_then (p := OptionT.mk (pure s.params)) trivial fun _ => few_then (zero_text h) fun _ => few_then (zero_claim h ..) fun _ =>
      few_then (few_discard trivial) fun _ => trivial
def ahead (x : Party G × Option (Run G)) : ℕ := min 2 (stage x.2 - 1)
theorem sum_set {β : Type} (f : β → ℕ) {l : List β} {m : ℕ} {x : β} (e : l[m]? = some x) (y : β) :
    ((l.set m y).map f).sum + f x = (l.map f).sum + f y := by
  induction l generalizing m with
  | nil => cases e
  | cons z l ih =>
    cases m with
    | zero => cases e; simp; omega
    | succ m => have := ih e; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
def owed (l : List (Party G × Option (Run G))) : ℕ := (l.map ahead).sum + 2 * (G.W.qRun - l.length)
theorem quiet_ids : Quiet (keyIds (T := T)) := ⟨fun {y} e => by cases y <;> first | exact le_rfl | cases e⟩
theorem ids_step (x : Call T) (s : Up T) (m : ℕ) : Law.Spends keyIds (serve C' ld r x s) (G.n * owed s.insts + m)
    fun y j => G.n * owed y.2.insts + m ≤ j := by
  rcases serve_moves (g := 1) quiet_ids ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩ (fun _ => 0) (fun _ _ => le_rfl) s
    (fun _ _ _ _ _ _ => le_rfl) x with u | ⟨n, j, b, e, u⟩
  · refine Pass.spends_up u (Nat.zero_le _) fun y _ _ v l => ?_
    rcases v with v | ⟨v, z, w⟩
    · rw [v]; omega
    · have : owed y.2.insts ≤ owed s.insts := by
        have := min_le_left 2 (stage z.2 - 1); rw [w]; simp only [owed, List.map_append, List.sum_append, List.length_append]
        simp [ahead]; omega
      have := Nat.mul_le_mul_left G.n this; omega
  · have c : ∃ d, spend G 1 0 b = G.n * d ∧ ∀ o, stage o < stage (some b) → ahead (j, o) + d ≤ ahead (j, some b) := by
      cases b
      case two => exact ⟨1, rfl, fun o l => by simp only [stage, ahead] at l ⊢; omega⟩
      case three => exact ⟨1, by simp [spend], fun o l => by simp only [stage, ahead] at l ⊢; omega⟩
      all_goals exact ⟨0, rfl, fun o l => by simp only [ahead]; omega⟩
    obtain ⟨d, c, c'⟩ := c
    have z : spend G 0 0 b = 0 := by cases b <;> simp [spend]
    have k (o) (l : stage o < stage (some b)) : G.n * owed (s.insts.set n (j, o)) + G.n * d ≤ G.n * owed s.insts := by
      have := sum_set ahead e (j, o); have := c' o l
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by simp only [owed, List.length_set]; omega)
    have := k none (by cases b <;> simp [stage])
    exact Pass.spends_up u (by omega) fun y _ _ ⟨o, v, w⟩ l => by have := k o v; rw [w]; omega
theorem upper_ids (A : Attacker T) (i) : Law.Calls keyIds ((upper C' ld T r).run A i) (2 * G.n * G.W.qRun) := by
  have := run_pays (upper C' ld T r) (a := fun _ => false) (c := keyIds) (Inv := fun _ => True)
    (Φ := fun s : Up T => G.n * owed s.insts) (n := 0) (n₀ := 2 * G.n * G.W.qRun)
    (fun i => Pass.spends_up ((ends_quiet quiet_ids).1 i) (Nat.zero_le _) fun y _ _ e l => ⟨trivial, ?_⟩)
    (fun x (s : Up T) m _ => spends_alone (Pass.spends_up (ids_step x s m) (by simp) fun _ _ _ v l => ⟨trivial, v.trans (Nat.le.intro l)⟩))
    (fun b s _ => Law.calls_mono ((ends_quiet quiet_ids).2 b s) (Nat.zero_le _)) (fun i => Shape.calls_none (A i)) i
  · simpa using this
  · have : G.n * owed (Up.insts y.2) = 2 * G.n * G.W.qRun := by rw [e.1]; simp [owed]; ring
    exact this.trans_le (by omega)
end Rime.Mldsa87.Costs
