import Graupel.Flat.Statement.Steps
import Common.Hops.Proof.Basic
open Common.Hop
/-! # Flat Graupel: counts of calls in a party's step -/
noncomputable section
namespace Graupel.Flat.Outside
open Classical Finset Function Common
variable {E : Evaluator} {Q α β : Type} {R : Q → Type} {c : Q → Bool} {h : ℕ}

theorem none_bind {p : Prog Q R α} {f : α → Prog Q R β} (u : Law.Calls c p 0) (u' : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) 0 := calls_add u u'
theorem none_map {p : Prog Q R α} (f : α → β) (u : Law.Calls c p 0) : Law.Calls c (f <$> p) 0 := Law.calls_map.2 u
theorem none_each {n : ℕ} {f : Fin n → Prog Q R α} (u : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (each n f) 0 := by
  simpa using calls_each (k := n) u
theorem none_mapM {γ : Type} {f : γ → Prog Q R α} (u : ∀ b, Law.Calls c (f b) 0) : ∀ l : List γ, Law.Calls c (l.mapM f) 0
  | [] => calls_pure _
  | b :: l => by rw [List.mapM_cons]; exact none_bind (u b) fun _ => none_bind (none_mapM u l) fun _ => calls_pure _
theorem calls_forEach {n m : ℕ} {L : Fin n → Option β} {f : Fin n → β → Prog Q R α} (u : ∀ k v, Law.Calls c (f k v) m) :
    Law.Calls c (forEach L f) (n * m) :=
  calls_each fun k => by cases L k; exacts [calls_pure (none : Option α), Law.calls_map.2 (u k _)]
theorem none_forEach {n : ℕ} {L : Fin n → Option β} {f : Fin n → β → Prog Q R α} (u : ∀ k v, Law.Calls c (f k v) 0) :
    Law.Calls c (forEach L f) 0 := by simpa using calls_forEach (m := 0) u
theorem calls_digest {H : Bytes → Prog Q R Out} (u : ∀ y, Law.Calls c (H y) h) (pk msg) :
    Law.Calls c (digest H pk msg) (2 * h) :=
  calls_le (u _) (fun _ => calls_add (m := 0) (u _) fun _ => calls_pure _) (by omega)
theorem calls_pick {H : Bytes → Prog Q R Out} (u : ∀ y, Law.Calls c (H y) h) (A μ w) : Law.Calls c (pick H A μ w) (32 * h) :=
  calls_le (calls_each fun _ => u _) (fun _ => calls_add (m := 0) (calls_each fun _ => Law.calls_map.2 (u _))
    fun _ => calls_pure _) (by omega)
/-- The hash of FIPS 204 makes h marked calls, and the other acts but commit make none. -/
structure Sparing (c : Q → Bool) (X : Acts R E) (h : ℕ) : Prop where
  shake : ∀ y, Law.Calls c (X.shake y) h
  label : ∀ z, Law.Calls c (X.oracle (.label z)) 0
  hash : ∀ x, Law.Calls c (X.hash x) 0
  reveal : ∀ t d L o, Law.Calls c (X.reveal t d L o) 0
  test : ∀ d j e o, Law.Calls c (X.test d j e o) 0
  body : ∀ t L x, Law.Calls c (X.body t L x) 0
  key : ∀ x y m W, Law.Calls c (X.key x y m W) 0
  value : ∀ x y r o, Law.Calls c (X.value x y r o) 0
  response : ∀ x y m, Law.Calls c (X.response x y m) 0
variable {X : Acts R E}
theorem Sparing.toss (u : Sparing c X h) (t d L o) : Law.Calls c (X.toss t d L o) 0 :=
  none_bind (none_each fun _ => calls_ite (u.test ..) (calls_pure _)) fun _ =>
    calls_ite (none_map _ (u.label _)) (calls_pure _)
theorem Sparing.tell (u : Sparing c X h) (p v a x) : Law.Calls c (X.tell p v a x) 0 :=
  none_bind (u.hash _) fun _ => u.value ..
theorem Sparing.close (u : Sparing c X h) (p rid I μ v a x) : Law.Calls c (X.close p rid I μ v a x) 0 :=
  none_bind (u.hash _) fun _ => none_bind (none_each fun _ => u.hash _) fun _ => none_bind (u.hash _) fun _ =>
    none_bind (u.hash _) fun _ => none_map _ (u.response ..)
/-- A step calls the hash of FIPS 204 at most 56 × 32 times, in R2. -/
theorem Sparing.step (u : Sparing c X h) (s : State E) (r : ℕ) (x : Input)
    (start : ∀ t, s.run r = .idle → x = .start t → ∀ y d, Law.Calls c (X.commit t y d) 0) :
    Law.Calls c (step X s r x) (1792 * h) := by
  have zero {p : Prog Q R (Output × State E)} (v : Law.Calls c p 0) : Law.Calls c p (1792 * h) :=
    Law.calls_mono v (Nat.zero_le _)
  unfold Flat.step
  split
  all_goals dsimp only
  case h_1 t idle =>
    exact zero (calls_ite (none_bind (calls_sample _) fun _ => none_bind (u.hash _) fun _ =>
      none_bind (start t idle rfl _ _) fun _ => calls_pure _) (calls_pure _))
  case h_2 => exact zero (calls_ite (none_map _ (u.reveal ..)) (calls_pure _))
  case h_3 =>
    refine zero (calls_ite (calls_pure _) (none_bind (u.toss ..) fun y => ?_))
    rcases y with _ | coin
    · exact calls_pure _
    · exact none_bind (none_each fun _ => none_bind (u.label _) fun _ => none_map _ (u.label _)) fun _ =>
        none_bind (u.hash _) fun _ => none_bind (none_mapM (fun _ => u.hash _) _) fun _ => none_bind (u.hash _) fun _ =>
          calls_ite (none_bind (none_forEach fun _ _ => none_map _ (u.body ..)) fun _ => calls_pure _) (calls_pure _)
  case h_4 =>
    split
    · exact zero (calls_ite (none_map _ (u.hash _)) (calls_pure _))
    · exact calls_pure _
  case h_5 =>
    split
    · exact calls_ite (calls_le (m := 0) (calls_digest u.shake _ _) (fun _ => none_bind (u.hash _) fun _ =>
        none_bind (none_forEach fun _ _ => u.key ..) fun _ => calls_pure _) (by omega)) (calls_pure _)
    · exact calls_pure _
  case h_6 =>
    exact calls_ite (calls_pure _) (calls_ite (calls_pure _) (calls_le (u.hash _) (fun _ => calls_add (m := 0)
      (calls_forEach fun _ _ => calls_pick u.shake _ _ _) fun _ => none_map _ (none_forEach fun _ _ => u.tell ..)) (by omega)))
  case h_7 =>
    exact zero (calls_ite (calls_pure _) (calls_ite (calls_pure _) (none_bind (u.hash _) fun _ =>
      none_map _ (none_forEach fun _ _ => u.close ..))))
  case h_8 => exact calls_pure _

/-- Marks the calls of the hash of FIPS 204 if a holds, and the reads of openers if b holds. -/
def mark (a b : Bool) : Call E → Bool
  | .oracle (.inl (.inl (.inl (.inl (.H _))))) => a
  | .prf _ (.coins _ _ .opener _) => b
  | _ => false
variable {a b : Bool} (p : Secrets)
theorem none_pad (S m x) : Law.Calls (mark (E := E) a b) (pad p S m x) 0 :=
  none_map _ (none_each fun _ => calls_ite (calls_call _ le_rfl) (calls_pure _))
theorem none_noise (y m x) : Law.Calls (mark (E := E) a b) (coins p y (.noise m) x) 0 := calls_call _ le_rfl
theorem own_sparing : Sparing (mark (E := E) a b) (.own p) a.toNat where
  shake _ := calls_call _ le_rfl
  label _ := calls_call _ le_rfl
  hash _ := calls_call _ le_rfl
  reveal _ _ _ _ := calls_pure _
  test _ _ _ _ := none_map _ (calls_call _ le_rfl)
  body _ _ _ := none_bind (none_noise ..) fun _ => none_map _ (none_pad ..)
  key _ _ _ _ := none_bind (none_noise ..) fun _ => none_map _ (none_pad ..)
  value _ _ _ _ := none_bind (none_noise ..) fun _ => none_map _ (none_pad ..)
  response _ _ _ := none_bind (none_bind (none_each fun _ => calls_call _ le_rfl) fun _ =>
    none_bind (calls_call _ le_rfl) fun _ => calls_pure _) fun _ => none_bind (none_noise ..) fun _ =>
      none_bind (none_noise ..) fun _ => none_bind (none_pad ..) fun _ => none_bind (none_pad ..) fun _ => calls_pure _
theorem hashes_step (s : State E) (r x) : Law.Calls (mark true false) (step (.own p) s r x) 1792 :=
  (own_sparing p).step s r x fun _ _ _ _ _ => none_bind (calls_call _ le_rfl) fun _ => none_map _ (calls_call _ le_rfl)
theorem openers_step (s : State E) (r x) (h : ¬ (s.run r = .idle ∧ ∃ t, x = .start t)) :
    Law.Calls (mark false true) (step (.own p) s r x) 0 :=
  (own_sparing p).step s r x fun t idle e => (h ⟨idle, t, e⟩).elim
end Graupel.Flat.Outside
