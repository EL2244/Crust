import Rime.Estimates.Repair.Proof.Costs.AskStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Classical Function Shared.Games Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
open Rime.Estimates.Costs (leaves_imp)
variable {G : Setting} {T : Signer G} {α : Type} {a : Keygen.Op T → Bool} {C' : PieceSet G} {ld : Party G} {r : ℕ}
theorem few_spill (h : Quiet a) {k m : ℕ} {i : Party G} (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (b y) :
    Few a (spend G k b) (spill (T := T) i m b y) := by
  unfold spill; split
  · refine Few.mono (few_map (few_list (n := k) (below_le i) fun _ => ?_)) le_rfl
    exact few_mk (mk_of (hd _))
  · exact (zero_text h).mono (Nat.zero_le _)
theorem spends_after {β γ δ : Type} {p : Mid T β} {q : β → Mid T γ} {f : β → γ → δ} {n n' : ℕ} {S : β → Prop} {P : δ → Prop}
    (u : Law.Spends a p n fun o _ => S o) (v : ∀ o, Law.Calls a (q o) n') (w : ∀ o c, S o → P (f o c)) :
    Law.Spends a (p >>= fun o => f o <$> q o) (n + n') fun y _ => P y := by
  induction p generalizing n with
  | ret b => exact Law.spends_map.2 (Law.spends_of_calls (v b) (Nat.le_add_left ..) fun c _ _ => w b c u)
  | draw d k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1.trans (Nat.le_add_right ..), fun y => by
      rw [show n + n' - (a x).toNat = n - (a x).toNat + n' by have := u.1; omega]; exact ih y (u.2 y)⟩
theorem zero_adopt (h : Quiet a) (p : Description G) (q : Party G) (s : Up T) (x : RecoveryData G) (l : List (Still.Offer G)) :
    Few a 0 (Still.Keygen.adopt p q s x l) := by
  unfold Still.Keygen.adopt
  refine few_then (zero_text h) fun _ => few_then (zero_claim h ..) fun o => ?_
  cases o
  · exact few_then (zero_keep h _) fun _ => few_map (few_lift (calls_via (k := 0) (Shape.calls_none _) (zero_route h)))
  · refine few_then (few_mapM fun y => ?_) fun _ => zero_pure _
    unfold Still.Keygen.meets; split
    · exact zero_text h
    · split
      · split
        · exact zero_text h
        · exact zero_pure _
      · exact zero_pure _
theorem next_adopt (p : Description G) (q : Party G) (s : Up T) (x : RecoveryData G) (l : List (Still.Offer G)) :
    Gives (fun y => y.2.insts = s.insts) (Still.Keygen.adopt p q s x l) := by
  unfold Still.Keygen.adopt
  refine gives_any fun _ => gives_any fun o => ?_
  cases o
  · exact gives_any fun _ => gives_map fun _ => rfl
  · exact gives_any fun _ => gives_pure rfl
theorem serve_moves (h : Quiet a) (k : ℕ → ℕ) (hd : ∀ m ct, (a (.dec m ct)).toNat ≤ k m) (s : Up T)
    (ht : ∀ R ∈ s.run, ∀ i j V ct, (a (.take i j V ct)).toNat ≤ k (R.ms i)) (x : Still.Call T) :
    (Law.Spends a (serve C' ld r x s) 0 fun y _ => y.2.insts = s.insts ∨ s.insts.length < G.W.qRun ∧ ∃ e, y.2.insts = s.insts ++ [e]) ∨
    ∃ m i b, s.insts[m]? = some (i, some b) ∧ Law.Spends a (serve C' ld r x s) (spend G (k m) b + spend G (k m) b) fun y _ =>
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
      refine .inr ⟨m, i, b, e, spends_after (spends_of (few_step' h (hd m) s (fun R u v => v ▸ ht R u i) b y) (next_step s b y))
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
  | spare n o q => exact .inl (.inl rfl)
  | adopt y q l =>
    left; rw [serve]; split
    · split
      · exact Law.spends_map.2 ((spends_of (zero_adopt h ..) (next_adopt ..)).imp fun o _ u => .inl (by cases o <;> simp_all))
      · exact .inl rfl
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
end Rime.Estimates.Repair.Costs
