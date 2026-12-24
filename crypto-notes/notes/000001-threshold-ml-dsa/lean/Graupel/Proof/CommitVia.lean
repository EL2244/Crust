import Graupel.Proof.CommitRun
import Graupel.Proof.Games.Base.Mean
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open scoped ENNReal
variable {Z Z' W α β : Type} {V : Z → Type} {V' : Z' → Type} {VW : W → Type} {S : Setup}

theorem via_call (r : (z : Z) → Prog Z' V' (V z)) (z : Z) : (call z : Prog Z V _).via r = r z := bind_pure (r z)
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Leaves P p)
    (h' : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_map {P : β → Prop} (p : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_then {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → β} (h : Leaves P p) (h' : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_bind h h'
theorem after_left {ν : (z : Z) → PMF (V z)} (μ : (w : W) → PMF (VW w)) {p : Prog Z V β} {P : β → Prop} (hp : Leaves P p)
    (T : Tab (Two V VW)) (T' : Tab V) (e : ∀ z, T (.inl z) = T' z) {F F'}
    (h : ∀ b T₂ T₂', P b → (∀ z, T₂ (.inl z) = T₂' z) → (∀ w, T₂ (.inr w) = T (.inr w)) → F b T₂ ≤ F' b T₂') :
    after (laws ν μ) (p.via fun z => call (Sum.inl z)) T F ≤ after ν p T' F' := by
  induction p generalizing T T' with
  | ret b => exact (after_ret ..).trans_le ((h b T T' hp e fun _ => rfl).trans (after_ret ..).ge)
  | draw q k ih => exact (after_draw ..).trans_le ((avg_mono _ fun b => ih b (hp b) T T' e h).trans (after_draw ..).ge)
  | ask z k ih =>
    refine (after_ask (Sum.inl z) _ T F).trans_le (le_trans (peek_le _ (e z) (fun v => ih v (hp v) T T' e h) fun _ v =>
      ih v (hp v) _ _ (fun z' => ?_) fun b T₂ T₂' a c d => h b T₂ T₂' a c fun w => (d w).trans (put_ne _ (by simp) _))
      (after_ask ..).ge)
    by_cases c : z' = z
    · subst c; rw [put_same, put_same]
    · rw [put_ne _ (by simpa using c), put_ne _ c, e]

variable (r : (z : Z) → Prog Z' V' (V z)) (s : State S) (cell : Cell S → Prog Z V (Value S))
theorem read_via (st n) : (s.read cell st n).via r = s.read (fun c => (cell c).via r) st n := by
  unfold State.read; cases s.place st n <;> rfl
theorem lot_via (first h st b) : (s.lot first h st b : Prog Z V _).via r = s.lot first h st b := by
  unfold State.lot; split
  · rw [apply_ite (Prog.via r)]; rfl
  · rfl
theorem opens_via (h x) : (s.opens h x : Prog Z V _).via r = s.opens h x := by unfold State.opens; split <;> rfl
theorem test_via (g st c n) : (s.test cell g st c n).via r = s.test (fun c => (cell c).via r) g st c n := by
  unfold State.test; rw [apply_ite (Prog.via r), Hop.via_map, read_via]; rfl
theorem late_via (other : (z : S.O) → Prog Z V (S.VO z)) (first g) (x : Call S) (s : Late S) :
    (lateHost other cell first g x s).via r = lateHost (fun z => (other z).via r) (fun c => (cell c).via r) first g x s := by
  rcases x with (z | c) | ⟨h, st, v⟩ | h | ⟨st, c, n⟩ <;>
    simp only [lateHost, Hop.via_map, Hop.via_bind, read_via, lot_via, opens_via, test_via]
  cases s.2 h <;> rfl

def State.sealAt (h : Handle S) (st : S.Stem) (c : Dig) : State S := { s with
  stage := update s.stage h (.sealed st c), drawn := c :: s.drawn, clash := s.clash || decide ((st, c) ∈ s.named ∨ c ∈ s.drawn) }
def State.openAt (h : Handle S) (st : S.Stem) (y : Value S) (n : Seed) : State S :=
  { s with stage := update s.stage h (.opened st y), shown := s.shown ++ [(h, n)] }
variable {s} in
theorem lot_new {h st} (e : s.stage h = .new) (ok : S.kind st = h.1) (first b) : (s.lot first h st b : Prog Z V _) =
    sample first >>= fun c => sample (if b then (unif S.Stream).map some else pure none) >>= fun y =>
      pure (some (c, y), s.sealAt h st c) := by rw [State.lot, e]; exact if_pos ok
variable {s} in
theorem lot_no {h st} (e : ¬ (s.stage h = .new ∧ S.kind st = h.1)) (first b) : (s.lot first h st b : Prog Z V _) = pure (none, s) := by
  unfold State.lot; split
  · next a => exact if_neg fun ok => e ⟨a, ok⟩
  · rfl
variable {s} in
theorem opens_sealed {h st c} (e : s.stage h = .sealed st c) (x) : (s.opens h x : Prog Z V _) =
    (fun n => (some n, s.openAt h st (c, x) n)) <$> sample (unif Seed) := by rw [State.opens, e]; rfl
variable {s} in
theorem opens_no {h} (e : ∀ st c, s.stage h ≠ .sealed st c) (x) : (s.opens h x : Prog Z V _) = pure (none, s) := by
  unfold State.opens; split
  · next a => exact absurd a (e _ _)
  · rfl

structure Keeps (s s' : State S) : Prop where
  opened : ∀ h st y, s.stage h = .opened st y → s'.stage h = .opened st y
  stray : s.stray → s'.stray
  clash : s.clash → s'.clash
theorem Keeps.refl : Keeps s s := ⟨fun _ _ _ e => e, id, id⟩
theorem kept_update {s : State S} {h : Handle S} (n : ∀ st y, s.stage h ≠ .opened st y) (k : Stage S) (h' st y)
    (e : s.stage h' = .opened st y) : update s.stage h k h' = .opened st y := by
  rw [update_of_ne fun c : h' = h => n st y (c ▸ e), e]
theorem lot_keeps (first h st b) : Leaves (fun r => Keeps s r.2) (s.lot first h st b : Prog Z V _) := by
  unfold State.lot; split
  · next e =>
    by_cases ok : S.kind st = h.1
    · rw [if_pos ok]; exact fun _ _ => ⟨kept_update (by simp [e]) _, id, fun c => by simp [c]⟩
    · rw [if_neg ok]; exact .refl s
  · exact .refl s
theorem opens_keeps (h x) : Leaves (fun r => Keeps s r.2) (s.opens h x : Prog Z V _) := by
  unfold State.opens; split
  · next e => exact fun _ => ⟨kept_update (by simp [e]) _, id, id⟩
  · exact .refl s
theorem test_keeps (g st c n) : Leaves (fun r => Keeps s r.2) (s.test cell g st c n) := by
  unfold State.test; split_ifs
  · exact ⟨fun _ _ _ e => e, id, id⟩
  · exact leaves_map _ fun _ => ⟨fun _ _ _ e => e, fun c => by simp [c], id⟩
theorem late_keeps (other : (z : S.O) → Prog Z V (S.VO z)) (first g) (x : Call S) (s : Late S) :
    Leaves (fun r => Keeps s.1 r.2.1) (lateHost other cell first g x s) := by
  rcases x with (z | c) | ⟨h, st, v⟩ | h | ⟨st, c, n⟩
  · exact leaves_map _ fun _ => .refl _
  · exact leaves_map _ fun _ => .refl _
  · exact leaves_then (lot_keeps ..) fun _ k => k
  · exact leaves_bind (leaves_true _) fun _ _ => leaves_then (opens_keeps ..) fun _ k => k
  · exact leaves_then (test_keeps ..) fun _ k => k

variable (S)
abbrev Coins : (S.O ⊕ Cell S) ⊕ Handle S → Type := Two (Mid S) fun _ => S.Stream
def Coins.law : (z : (S.O ⊕ Cell S) ⊕ Handle S) → PMF (Coins S z) := laws (Mid.dist S) fun _ => unif S.Stream
def coinRest := lateHost (V := Coins S) (fun z => call (Sum.inl (Sum.inl z))) (fun c => call (Sum.inl (Sum.inr c)))
  (fun _ => unif Dig) false
def coinHost : (x : Call S) → Late S → Prog _ (Coins S) (x.Reply × Late S)
  | .opens h, s => match s.1.stage h with
    | .sealed .. => (s.2 h).elim (call (Sum.inr h)) pure >>= fun x => (fun r => (r.1, r.2, s.2)) <$> s.1.opens h x
    | _ => pure (none, s)
  | .ora z, s => coinRest S (.ora z) s
  | .lot h st v, s => coinRest S (.lot h st v) s
  | .test st c n, s => coinRest S (.test st c n) s
theorem coin_le (p : Prog (Call S) (Call.Reply S) Bool) :
    wins (Coins.law S) (coinHost S) (fun b _ => b) p (.start S, fun _ => none) (fun _ => none) ≤
      wins (Mid.dist S) (midHost S (fun _ => unif Dig) false) (fun b _ => b) p (.start S, fun _ => none) fun _ => none := by
  refine wins_le (fun s T t T' => s = t ∧ (∀ z, T (.inl z) = T' z) ∧ ∀ h, (∀ st y, s.1.stage h ≠ .opened st y) → T (.inr h) = none)
    (fun _ => False) (fun _ _ d => d.elim) (fun _ _ d => d.elim) (fun _ _ _ _ _ _ e => by exact e) ?_ _ _ _ _ _
    ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  rintro x s T _ T' F F' ⟨rfl, e, u⟩ le - -
  have rest (x : Call S) (F F') (le : ∀ r s T t T', s = t ∧ (∀ z, T (.inl z) = T' z) ∧
      (∀ h, (∀ st y, s.1.stage h ≠ .opened st y) → T (.inr h) = none) → F (r, s) T ≤ F' (r, t) T') :
      after (Coins.law S) (coinRest S x s) T F ≤ after (Mid.dist S) (midHost S (fun _ => unif Dig) false x s) T' F' := by
    have := after_left (ν := Mid.dist S) (fun _ : Handle S => unif S.Stream) (late_keeps (V := Mid S) (fun c => call (Sum.inr c))
      (fun z => call (Sum.inl z)) (fun _ => unif Dig) false x s) T T' e (F := F) (F' := F') fun b T₂ T₂' k a c =>
        le _ _ _ _ _ ⟨rfl, a, fun h n => (c h).trans (u h fun st y o => n st y (k.opened h st y o))⟩
    rwa [late_via] at this
  rcases x with z | ⟨h, st, v⟩ | h | ⟨st, c, n⟩
  · exact rest (.ora z) F F' le
  · exact rest (.lot h st v) F F' le
  · simp only [coinHost, midHost, lateHost]
    split
    · next st c hs =>
      simp only [opens_sealed hs]
      have one (x : S.Stream) (T₂) (a : ∀ z, T₂ (.inl z) = T' z) (b : ∀ h', h' ≠ h → T₂ (.inr h') = T (.inr h')) (n : Seed) :=
        le (some n) (s.1.openAt h st (c, x) n, s.2) T₂ _ T' ⟨rfl, a, fun h' o => by
          have d : h' ≠ h := fun d => o st (c, x) (by simp [d, State.openAt])
          exact (b h' d).trans (u h' (by simpa [State.openAt, update_of_ne d] using o))⟩
      cases s.2 h with
      | some x =>
        simp only [Option.elim, after_bind, after_map, after_pure, after_sample]
        exact avg_mono _ (one x T e fun _ _ => rfl)
      | none =>
        simp only [Option.elim, after_bind, after_map, after_call, after_sample, u h (by simp [hs]), peek]
        exact avg_mono _ fun x => avg_mono _ (one x _ (fun z => (put_ne _ (by simp) _).trans (e z)) fun h' d =>
          put_ne _ (by simpa using d) _)
    · next hs =>
      rw [after_pure]
      cases s.2 h <;> simp only [opens_no hs, Option.elim, after_bind, after_map, after_pure, after_sample, avg_const] <;>
        exact le _ _ _ _ _ ⟨rfl, e, u⟩
  · exact rest (.test st c n) F F' le
end Graupel.Proof.Commit
