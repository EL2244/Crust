import Common.Ladder.Statement.Forgery
import Common.Ladder.Proof.Law
import Common.Ladder.Proof.Ring
/-! # The verifier as a sequence of four hash calls, and the use of a consistent hash -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type}

section Unfold
variable (hash : Bytes → Prog Q R Out) (k : PK) (m : Bytes) (s : Sig)
theorem digest_eq : digest hash k m = hash k.encode >>= fun tr => hash (take 64 tr ++ m) >>= fun o => pure (take 64 o) := rfl
theorem recompute_eq : recompute hash k m s =
    digest hash k m >>= fun mu => hash s.ct >>= fun o => pure (mu, w1At k s o, sampleInBall o) := rfl
theorem verify_eq : verify hash k m s = digest hash k m >>= fun mu => hash s.ct >>= fun o =>
    hash (mu ++ w1Encode (w1At k s o)) >>= fun o' => pure (size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 o') := by
  simp only [verify, recompute_eq, bind_assoc, pure_bind]
theorem accepts_eq (ω : ℕ) : accepts hash ω k m s = digest hash k m >>= fun mu => hash s.ct >>= fun o =>
    hash (mu ++ w1Encode (w1At k s o)) >>= fun o' =>
      pure ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 o') ∧ weight s.h ≤ ω) := by
  simp only [accepts, verify_eq, bind_assoc, pure_bind]
theorem challengeOf_eq (mu : Bytes) (w1) : challengeOf hash mu w1 =
    hash (mu ++ w1Encode w1) >>= fun o => hash (take 48 o) >>= fun o' => pure (take 48 o, sampleInBall o') := rfl
variable {hash} {o : Q → Bool} {c : ℕ} (hc : ∀ y, (hash y).Calls o c)
include hc
theorem calls_digest : (digest hash k m).Calls o (2 * c) :=
  calls_mono (calls_bind (hc _) fun _ => calls_bind (hc _) fun _ => calls_pure _ 0) (by omega)
theorem calls_recompute : (recompute hash k m s).Calls o (3 * c) :=
  calls_mono (calls_bind (calls_digest k m hc) fun _ => calls_bind (hc _) fun _ => calls_pure _ 0) (by omega)
theorem calls_verify : (verify hash k m s).Calls o (4 * c) := by
  rw [verify_eq]
  exact calls_mono (calls_bind (calls_digest k m hc) fun _ => calls_bind (hc _) fun _ => calls_bind (hc _) fun _ =>
    calls_pure _ 0) (by omega)
theorem calls_accepts (ω : ℕ) : (accepts hash ω k m s).Calls o (4 * c) :=
  calls_bind (calls_verify k m s hc) (m := 0) fun _ => calls_pure _ 0
end Unfold

/-! ## Supports -/
section Support
variable {h : (x : Q) → σ → PMF (R x × σ)}
theorem mem_bind {p : Prog Q R α} {f : α → Prog Q R β} {s : σ} {r : β × σ} :
    r ∈ (lawWith h (p >>= f) s).support ↔ ∃ x ∈ (lawWith h p s).support, r ∈ (lawWith h (f x.1) x.2).support := by
  rw [lawWith_bind, PMF.mem_support_bind_iff]
theorem mem_pure {a : α} {s : σ} {r : α × σ} : r ∈ (lawWith h (pure a) s).support ↔ r = (a, s) := by
  rw [lawWith_pure, PMF.mem_support_pure_iff]
theorem mem_map {f : α → β} {p : Prog Q R α} {s : σ} {r : β × σ} :
    r ∈ (lawWith h (f <$> p) s).support ↔ ∃ x ∈ (lawWith h p s).support, r = (f x.1, x.2) := by
  rw [map_eq_pure_bind, mem_bind]; simp only [mem_pure]
theorem digest_length {hash : Bytes → Prog Q R Out} {k m s} {r : Bytes × σ}
    (hr : r ∈ (lawWith h (digest hash k m) s).support) : r.1.length = 64 := by
  simp only [digest_eq, mem_bind, mem_pure] at hr
  obtain ⟨_, -, _, -, rfl⟩ := hr
  exact take_length _ (by omega)
variable (h) in
/-- Some program leads from the state `s` to the state `s'`. -/
def Reach (s s' : σ) : Prop := ∃ p : Prog Q R Unit, ((), s') ∈ (lawWith h p s).support
theorem Reach.refl (s : σ) : Reach h s s := ⟨pure (), mem_pure.2 rfl⟩
theorem Reach.trans {s s' s'' : σ} (a : Reach h s s') (b : Reach h s' s'') : Reach h s s'' := by
  obtain ⟨p, hp⟩ := a; obtain ⟨p', hp'⟩ := b
  exact ⟨p >>= fun _ => p', mem_bind.2 ⟨_, hp, hp'⟩⟩
theorem Reach.of {p : Prog Q R α} {s : σ} {r : α × σ} (hr : r ∈ (lawWith h p s).support) : Reach h s r.2 :=
  ⟨(fun _ => ()) <$> p, mem_map.2 ⟨r, hr, rfl⟩⟩
/-- A true proposition at the end of any program wins for sure. -/
theorem win_bind_pure {p : Prog Q R α} {P : α → Prop} {s : σ} (e : ∀ r ∈ (lawWith h p s).support, P r.1) :
    win h (p >>= fun a => pure (P a)) s = 1 :=
  win_eq_one h fun r hr => by
    obtain ⟨x, hx, hr⟩ := mem_bind.1 hr
    rw [mem_pure.1 hr]; exact e x hx
theorem win_pure_le {P : Prop} {s : σ} {x : ℝ≥0∞} (e : P → 1 ≤ x) : win h (pure P) s ≤ x := by
  rw [win_pure]; split_ifs with hP
  · exact e hP
  · exact zero_le
/-- A program that can win only if `P` holds wins no more often than `pure P`. -/
theorem win_le_of_support {p : Prog Q R Prop} {s : σ} {x : ℝ≥0∞}
    (e : ∀ r ∈ (lawWith h p s).support, r.1 → 1 ≤ x) : win h p s ≤ x := by
  by_cases c : ∃ r ∈ (lawWith h p s).support, r.1
  · obtain ⟨r, hr, hw⟩ := c
    exact (win_le_one h p s).trans (e r hr hw)
  · rw [win_eq_zero h fun r hr hw => c ⟨r, hr, hw⟩]; exact zero_le
end Support

variable {W : World}
/-- A later call of the hash at the same input gives the same answer. -/
theorem again (hW : W.Consistent) {x s s'} {r r' : Out × W.env.σ} (hr : r ∈ (lawWith W.env.answer (W.hash x) s).support)
    (hs : Reach W.env.answer r.2 s') (hr' : r' ∈ (lawWith W.env.answer (W.hash x) s').support) : r.1 = r'.1 := by
  obtain ⟨p, hp⟩ := hs
  exact hW x (fun _ => p) s (r.1 = r'.1, r'.2) (mem_bind.2 ⟨r, hr, mem_bind.2 ⟨_, hp, mem_bind.2 ⟨r', hr', mem_pure.2 rfl⟩⟩⟩)
/-- A later digest of the same key and message is the same. -/
theorem digest_again (hW : W.Consistent) {k m s s'} {r r' : Bytes × W.env.σ}
    (hr : r ∈ (lawWith W.env.answer (digest W.hash k m) s).support) (hs : Reach W.env.answer r.2 s')
    (hr' : r' ∈ (lawWith W.env.answer (digest W.hash k m) s').support) : r.1 = r'.1 := by
  simp only [digest_eq, mem_bind, mem_pure] at hr hr'
  obtain ⟨a, ha, b, hb, rfl⟩ := hr
  obtain ⟨a', ha', b', hb', rfl⟩ := hr'
  have e := again hW ha ((Reach.of hb).trans hs) ha'
  rw [← e] at hb'
  exact congrArg (take 64) (again hW hb (hs.trans (Reach.of ha')) hb')
/-- A signature that passes gives a solution of the problem `P`, whose check asks the hash for the challenge again. -/
theorem accepts_le (hW : W.Consistent) (ω : ℕ) (k : PK) (m : Bytes) (s : Sig) (st : W.env.σ) (extra : Prop)
    (P : Bytes → Vec 6 (ZMod 16) → (Fin 256 → ℤ) → (Fin 256 → ℤ) → Prop)
    (hP : ∀ mu o, mu.length = 64 → size (centred s.z) < 524288 - 196 → extra →
      P mu (w1At k s o) (sampleInBall o) (sampleInBall o)) :
    win W.env.answer (accepts W.hash ω k m s >>= fun v => pure (v ∧ extra)) st ≤
      win W.env.answer (recompute W.hash k m s >>= fun r => challengeOf W.hash r.1 r.2.1 >>= fun c =>
        pure (P r.1 r.2.1 r.2.2 c.2)) st := by
  simp only [accepts_eq, recompute_eq, challengeOf_eq, bind_assoc, pure_bind]
  refine win_bind_mono _ _ _ fun mu hmu => win_bind_mono _ _ _ fun o ho => win_bind_mono _ _ _ fun o' ho' => ?_
  refine win_pure_le fun hw => (win_bind_pure fun r hr => ?_).ge
  rw [← hw.1.1.2] at hr
  rw [← again hW ho (Reach.of ho') hr]
  exact hP _ _ (digest_length hmu) hw.1.1.1 hw.2

/-! ## The named worlds -/
section Random
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem random_answer {T : (Env.random ν).σ} {z} {r : V z × (Env.random ν).σ} (hr : r ∈ ((Env.random ν).answer z T).support) :
    (T z = some r.1 ∧ r.2 = T) ∨ (T z = none ∧ r.2 = update T z (some r.1)) := by
  change r ∈ PMF.support (match T z with | some v => .pure (v, T) | none => (ν z).map fun v => (v, update T z (some v))) at hr
  cases e : T z with
  | some u => rw [e] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact .inl ⟨rfl, rfl⟩
  | none => rw [e] at hr; obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inr ⟨rfl, rfl⟩
theorem random_keeps (p : Prog Z V α) {T : (Env.random ν).σ} {z v}
    (hT : T z = some v) {r : α × (Env.random ν).σ} (hr : r ∈ (lawWith (Env.random ν).answer p T).support) :
    r.2 z = some v := by
  induction p generalizing T with
  | ret a => rw [mem_pure.1 hr]; exact hT
  | draw p k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b hT hb
  | ask x k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih y.1 ?_ hb
    rcases random_answer ν hy with ⟨-, e⟩ | ⟨e', e⟩ <;> rw [e]
    · exact hT
    · have : z ≠ x := fun c => by subst c; rw [e'] at hT; cases hT
      exact (update_of_ne this _ _).trans hT
theorem random_call {T : (Env.random ν).σ} {z} {r : V z × (Env.random ν).σ}
    (hr : r ∈ (lawWith (Env.random ν).answer (call z) T).support) : r.2 z = some r.1 ∧ ∀ v, T z = some v → r.1 = v := by
  rw [lawWith_call] at hr
  rcases random_answer ν hr with ⟨e', e⟩ | ⟨e', e⟩ <;> rw [e]
  · exact ⟨e', fun v hv => Option.some.inj (e'.symm.trans hv)⟩
  · exact ⟨update_self .., fun v hv => by rw [e'] at hv; cases hv⟩
theorem random_consistent (z : Z) (between : V z → Prog Z V Unit) (T) (r)
    (hr : r ∈ (lawWith (Env.random ν).answer (call z >>= fun o => between o >>= fun _ => call z >>= fun o' => pure (o = o'))
      T).support) : r.1 := by
  obtain ⟨a, ha, hr⟩ := mem_bind.1 hr
  obtain ⟨b, hb, hr⟩ := mem_bind.1 hr
  obtain ⟨c, hc, hr⟩ := mem_bind.1 hr
  rw [mem_pure.1 hr]
  exact ((random_call ν hc).2 _ (random_keeps ν _ (random_call ν ha).1 hb)).symm
end Random
theorem worlds : Worlds := by
  have one (ν : PMF Out) M : World.Consistent ⟨Bytes, fun _ => Out, .random fun _ => ν, call, M⟩ :=
    fun x b s r hr => @random_consistent Bytes (fun _ => Out) (fun _ => ν) x b s r hr
  have two (Z : Type) (V : Z → Type) (ν : (z : Bytes ⊕ Z) → PMF (Two (fun _ => Out) V z)) M :
      World.Consistent ⟨Bytes ⊕ Z, Two (fun _ => Out) V, .random ν, fun x => call (Sum.inl x), M⟩ :=
    fun x b s r hr => @random_consistent (Bytes ⊕ Z) (Two (fun _ => Out) V) ν (Sum.inl x) b s r hr
  refine ⟨⟨one _ _, calls_sample _ _⟩, fun Z V ν => ⟨two Z V _ _, calls_sample _ _⟩,
    fun H E => ⟨fun x b s r hr => ?_, fun _ => trivial⟩⟩
  obtain ⟨a, ha, hr⟩ := mem_bind.1 hr
  obtain ⟨b, hb, hr⟩ := mem_bind.1 hr
  obtain ⟨c, hc, hr⟩ := mem_bind.1 hr
  rw [mem_pure.1 hr, mem_pure.1 ha, mem_pure.1 hc]
end Common.Ladder
