import MoulinCores.Proof.Wire.Relay.Sem

/-! # One step of the book under three hosts -/
noncomputable section
namespace MoulinCores.Wire.Relay
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {τ α : Type} (g : Bytes → Out) (C : Finset p.Party) (N : Counts)

/-- The book with no record of verdicts. -/
@[reducible] def blank (B : Book p) : Book p := { B with agreed := fun _ => none, asked := ∅, tests := 0 }
/-- A host of the vault's calls beside the function `g`. -/
def withG (h : (x : Ask p) → τ → PMF (x.Reply × τ)) : (x : Bytes ⊕ Ask p) → τ → PMF (Two (fun _ => Out) Ask.Reply x × τ)
  | .inl x, s => .pure (g x, s)
  | .inr x, s => h x s
/-- The steps that stay ideal. -/
def half (key : Key) (z : Ask p) (V : Vault p) : PMF (z.Reply × Vault p) := if Ask.Ahead z then Vault.answer key z V else .pure (z.refuse, V)
/-- The replies to the copy of the book. -/
def echoed (x : Call p) (r : x.Reply) (z : Ask p) (u : Unit) : PMF (z.Reply × Unit) := .pure (echo x r z, u)
/-- The calls that neither send a message nor ask for a verdict. -/
def Plain : Call p → Prop | .act _ (.top ..) | .act _ (.open ..) | .act _ (.release ..) | .act _ (.ask _) => False | _ => True

theorem lawWith_vault (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (z : Ask p) (t : τ) : lawWith (withG g h) (vault z) t = h z t :=
  lawWith_call _ _ _
theorem lawWith_hash (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (z : Bytes) (f : Out → Code p α) (t : τ) :
    lawWith (withG g h) (hash z >>= f) t = lawWith (withG g h) (f (g z)) t := PMF.pure_bind _ _

/-- A plain step makes no call of the vault, or one call of a step that stays ideal, and its book reads no reply but the key. -/
inductive Shape (x : Call p) (B : Book p) : Prop
  | none (r : x.Reply) (B' : Book p) (same : B'.asked = B.asked ∧ B'.tests = B.tests)
      (run : ∀ (τ : Type) (h : (z : Ask p) → τ → PMF (z.Reply × τ)) t, lawWith (withG g h) (Book.step C N x B) t = .pure ((r, B'), t) ∧
        lawWith (withG g h) (Book.step C N x (blank B)) t = .pure ((r, blank B'), t))
  | one (z : Ask p) (ahead : Ask.Ahead z) (f : z.Reply → x.Reply) (B' : z.Reply → Book p)
      (same : ∀ y, (B' y).asked = B.asked ∧ (B' y).tests = B.tests ∧ B' (echo x (f y) z) = B' y)
      (run : Book.step C N x B = (fun y => (f y, B' y)) <$> vault z)
      (run' : Book.step C N x (blank B) = (fun y => (f y, blank (B' y))) <$> vault z)

theorem shape_act (B : Book p) {k n r} (hk : B.key = some k) (hr : B.requests[n]? = some r) (x : Act p) (hx : Plain (.act n x)) :
    Shape g C N (.act n x) B := by
  have e : Book.step C N (.act n x) B = B.act C N k.pk n r x := by simp only [Book.step, hk, hr]
  have e' : Book.step C N (.act n x) (blank B) = (blank B).act C N k.pk n r x := by simp only [Book.step, hk, hr]
  have quiet (P : Prop) (B' : Book p) (y : x.Shows)
      (a : B.act C N k.pk n r x = if P then (fun o => (some o.1, o.2)) <$> pure (y, B') else pure (none, B))
      (same : B'.asked = B.asked ∧ B'.tests = B.tests)
      (a' : (blank B).act C N k.pk n r x = if P then (fun o => (some o.1, o.2)) <$> pure (y, blank B') else pure (none, blank B)) :
      Shape g C N (.act n x) B := by
    by_cases h : P
    · exact .none (some y) B' same fun _ _ _ => by rw [e, e', a, a', if_pos h, if_pos h]; exact ⟨rfl, rfl⟩
    · exact .none none B ⟨rfl, rfl⟩ fun _ _ _ => by rw [e, e', a, a', if_neg h, if_neg h]; exact ⟨rfl, rfl⟩
  have once (P : Prop) (B' : Book p) (z : Ask p) (f : z.Reply → x.Shows)
      (a : B.act C N k.pk n r x = if P then (fun o => (some o.1, o.2)) <$> (fun y => (f y, B')) <$> vault z else pure (none, B))
      (hz : Ask.Ahead z) (same : B'.asked = B.asked ∧ B'.tests = B.tests)
      (a' : (blank B).act C N k.pk n r x =
        if P then (fun o => (some o.1, o.2)) <$> (fun y => (f y, blank B')) <$> vault z else pure (none, blank B)) :
      Shape g C N (.act n x) B := by
    by_cases h : P
    · exact .one z hz (fun y => some (f y)) (fun _ => B') (fun _ => ⟨same.1, same.2, rfl⟩) (by rw [e, a, if_pos h, Functor.map_map])
        (by rw [e', a', if_pos h, Functor.map_map])
    · exact .none none B ⟨rfl, rfl⟩ fun _ _ _ => by rw [e, e', a, a', if_neg h, if_neg h]; exact ⟨rfl, rfl⟩
  cases x with
  | join | fail | pass | spoil => refine quiet _ _ _ rfl ?_ ?_; exacts [⟨rfl, rfl⟩, rfl]
  | nonce | kit | block | start | enter | round | showBlock | showDither => 
    refine once _ _ _ _ rfl ?_ ?_ ?_; exacts [rfl, ⟨rfl, rfl⟩, rfl]
  | top | «open» | release | ask => exact hx.elim
  | close i j => exact .none (some ()) (B.close j (n, i)) ⟨rfl, rfl⟩ fun _ _ _ => by rw [e, e']; exact ⟨rfl, rfl⟩
  | hear i j w =>
    simp only [Book.act] at e e'
    split at e
    · next v h =>
      simp only [h, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind] at e e'
      refine .none (some ()) _ ?_ fun _ _ _ => ⟨by rw [e]; simp only [lawWith_hash]; rfl, ?_⟩
      · split_ifs <;> exact ⟨rfl, rfl⟩
      · rw [e']; simp only [lawWith_hash, lawWith_pure]; split_ifs <;> rfl
    · next h =>
      split at e'
      · next v h' => exact (h v h').elim
      · exact .none none B ⟨rfl, rfl⟩ fun _ _ _ => by rw [e, e']; exact ⟨rfl, rfl⟩
  | tell i j ψ D =>
    simp only [Book.act] at e e'
    split at e
    · next s v h =>
      simp only [h] at e'
      refine .none (some ()) _ ?_ fun _ _ _ => ⟨by rw [e]; rfl, ?_⟩
      · split_ifs <;> exact ⟨rfl, rfl⟩
      · rw [e', lawWith_pure]; split_ifs <;> rfl
    · next h =>
      split at e'
      · next s v h' => exact (h s v h').elim
      · exact .none none B ⟨rfl, rfl⟩ fun _ _ _ => by rw [e, e']; exact ⟨rfl, rfl⟩

theorem shape (B : Book p) (x : Call p) (hx : Plain x) : Shape g C N x B := by
  cases x with
  | key =>
    by_cases h : B.keyed
    · exact .none B.key B ⟨rfl, rfl⟩ fun _ _ _ => by simp only [Book.step, if_pos h]; exact ⟨rfl, rfl⟩
    · exact .one .key rfl id (fun k => { B with key := k, keyed := True }) (fun _ => ⟨rfl, rfl, rfl⟩) (by simp only [Book.step, if_neg h]; rfl)
        (by simp only [Book.step, if_neg h]; rfl)
  | propose r | restart j => refine .none () _ ?_ fun _ _ _ => ⟨rfl, ?_⟩; exacts [⟨rfl, rfl⟩, rfl]
  | drop j y =>
    refine .none () _ ?_ fun _ _ _ => ⟨rfl, ?_⟩
    · split <;> exact ⟨rfl, rfl⟩
    · simp only [Book.step, lawWith_pure]; split <;> rfl
  | act n x =>
    cases hk : B.key with
    | none => exact .none none B ⟨rfl, rfl⟩ fun _ _ _ => by simp only [Book.step, hk]; exact ⟨rfl, rfl⟩
    | some k =>
      cases hr : B.requests[n]? with
      | none => exact .none none B ⟨rfl, rfl⟩ fun _ _ _ => by simp only [Book.step, hk, hr]; exact ⟨rfl, rfl⟩
      | some r => exact shape_act g C N B hk hr x hx

/-- A plain step is one run under the three hosts. -/
theorem plain_runs (key : Key) (B : Book p) (V : Vault p) (x : Call p) (hx : Plain x) :
    lawWith (withG g (half key)) (Book.step C N x (blank B)) V =
      (lawWith (withG g (Vault.answer key)) (Book.step C N x B) V).map (fun o => ((o.1.1, blank o.1.2), o.2)) ∧
    ∀ o ∈ (lawWith (withG g (Vault.answer key)) (Book.step C N x B) V).support, o.1.2.asked = B.asked ∧ o.1.2.tests = B.tests ∧
      ∃ r, lawWith (withG g (echoed x o.1.1)) (Book.step C N x (blank B)) () = .pure ((r, blank o.1.2), ()) := by
  cases shape g C N B x hx with
  | none r B' same run =>
    rw [(run _ _ _).1, (run _ _ _).2, PMF.pure_map]
    refine ⟨rfl, fun o ho => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
    exact ⟨same.1, same.2, r, (run _ _ _).2⟩
  | one z ahead f B' same run run' =>
    rw [run, run', lawWith_map, lawWith_map, lawWith_vault, lawWith_vault, half, if_pos ahead, PMF.map_comp]
    refine ⟨rfl, fun o ho => ?_⟩
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    refine ⟨(same y.1).1, (same y.1).2.1, f (echo x (f y.1) z), ?_⟩
    rw [lawWith_map, lawWith_vault, echoed, PMF.pure_map, (same y.1).2.2]

end MoulinCores.Wire.Relay
