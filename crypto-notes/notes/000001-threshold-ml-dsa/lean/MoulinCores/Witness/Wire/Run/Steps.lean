import MoulinCores.Witness.Wire.Run.Joint
import MoulinCores.Proof.Wire.Relay.Shape
import MoulinCores.Proof.Wire.Invariant

/-! # One step of the book beside the true vault and beside the steps that stay ideal -/
noncomputable section
namespace MoulinCores.Wire.Witness.Run
open Common Common.KeyOnly Finset Function Classical Relay Outer
variable {p : Profile} (H : Bytes → Out) (N : Counts) (key : Key) (B : Book p) (V : Vault p)

/-- All members of `O` have sent under the label. -/
def All (B : Book p) (O : Finset p.Party) (l : Label) : Prop := ∀ i ∈ O \ ∅, Sent B i l
/-- The two runs of a step that leaves the vault. -/
def Both (x : Call p) (r r' : x.Reply) (B' : Book p) : Prop :=
  lawWith (withG H (half key)) (Book.step ∅ N x (blank B)) V = .pure ((r, blank B'), V) ∧
  lawWith (withG H (Vault.answer key)) (Book.step ∅ N x B) V = .pure ((r', B'), V)
theorem vault_seq {τ α : Type} (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (z : Ask p) (f : z.Reply → Code p α) (t : τ) :
    lawWith (withG H h) (vault z >>= f) t = (h z t).bind fun r => lawWith (withG H h) (f r.1) r.2 := rfl
theorem law_true {α : Type} {x : Ask p} {r : x.Reply} (h : Vault.answer key x V = pure (r, V)) (f : x.Reply → Code p α) :
    lawWith (withG H (Vault.answer key)) (vault x >>= f) V = lawWith (withG H (Vault.answer key)) (f r) V := by
  rw [vault_seq, h]; exact PMF.pure_bind _ _
theorem law_half {α : Type} {x : Ask p} (h : Ask.Ahead x = false) (f : x.Reply → Code p α) :
    lawWith (withG H (half key)) (vault x >>= f) V = lawWith (withG H (half key)) (f x.refuse) V := by
  rw [vault_seq, half, if_neg (by simp [h])]; exact PMF.pure_bind _ _
theorem Both.refused {n y} (e : Book.step ∅ N (.act n y) B = pure (none, B)) (e' : Book.step ∅ N (.act n y) (blank B) = pure (none, blank B)) :
    Both H N key B V (.act n y) none none B := ⟨by rw [e']; rfl, by rw [e]; rfl⟩
theorem act_cases (n : ℕ) (y : Act p) : Both H N key B V (.act n y) none none B ∨ ∃ pk q, B.At n q ∧
    Book.step ∅ N (.act n y) B = B.act ∅ N pk n q y ∧ Book.step ∅ N (.act n y) (blank B) = (blank B).act ∅ N pk n q y := by
  cases hk : B.key with
  | none => exact .inl (.refused H N key B V (by simp only [Book.step, hk]) (by simp only [Book.step, hk]))
  | some k =>
    cases hr : B.requests[n]? with
    | none => exact .inl (.refused H N key B V (by simp only [Book.step, hk, hr]) (by simp only [Book.step, hk, hr]))
    | some q => exact .inr ⟨k.pk, q, hr, by simp only [Book.step, hk, hr], by simp only [Book.step, hk, hr]⟩

theorem top_runs (n i j msg) : Both H N key B V (.act n (.top i j msg)) none none B ∨ ∃ q B', B.At n q ∧ B'.agreed = B.agreed ∧
    B'.requests = B.requests ∧ Both H N key B V (.act n (.top i j msg)) (some 0) (some (if All B' (p.signers q.crew) (.top (n, i) msg) then
      (V.tries (n, i)).arc else onSlots {b | j ∈ p.openers q.crew b ∧ All B' (p.openers q.crew b) (.top (n, i) msg)} (V.tries (n, i)).arc)) B' := by
  rcases act_cases H N key B V n (.top i j msg) with h | ⟨pk, q, hr, e, e'⟩
  · exact .inl h
  simp only [Book.act] at e e'
  let B₁ : Book p := { B.setPhase j (n, i) (some (.topped, { msg })) with tops := update B.tops (n, i) (update (B.tops (n, i)) j (some msg)) }
  by_cases h : (B.phase j (n, i)).map (·.1) = some .ready
  · rw [if_pos h] at e e'
    by_cases all : ∀ l ∈ p.signers q.crew \ ∅, update (B.tops (n, i)) j (some msg) l = some msg
    · rw [if_pos all, Functor.map_map, map_eq_pure_bind] at e e'
      refine .inr ⟨q, { B₁ with signed := msg :: B.signed }, hr, rfl, rfl, ?_, ?_⟩
      · rw [e', vault_seq]; exact PMF.pure_bind ..
      · rw [e, vault_seq, if_pos (by simpa [All, Sent, B₁] using all)]; exact PMF.pure_bind ..
    · rw [if_neg all, Functor.map_map, map_eq_pure_bind] at e e'
      refine .inr ⟨q, B₁, hr, rfl, rfl, ?_, ?_⟩
      · rw [e', vault_seq]; exact PMF.pure_bind ..
      · rw [e, vault_seq, if_neg (by simpa [All, Sent, B₁] using all)]
        simp only [All, Sent, B₁, update_self]
        exact PMF.pure_bind ..
  · rw [if_neg h] at e e'; exact .inl (.refused H N key B V e e')

theorem open_runs (n i j κ) : Both H N key B V (.act n (.open i j κ)) none none B ∨ ∃ q B' s v r r', B.At n q ∧ B'.agreed = B.agreed ∧
    B'.requests = B.requests ∧ B'.phase j (n, i) = some (.after s, v) ∧ Both H N key B V (.act n (.open i j κ)) (some r) r' B' ∧
    blur (.act n (.open i j κ)) r' = some (onSlots {b | p.stage b = s ∧ j ∈ p.openers q.crew b ∧ All B' (p.openers q.crew b) (.stage (n, i) s v)}
      (V.low key (n, i) v.chal), if s = p.last ∧ All B' (p.signers q.crew) (.stage (n, i) s v) then some (V.masked key (n, i) v, False, none) else none) := by
  rcases act_cases H N key B V n (.open i j κ) with h | ⟨pk, q, hr, e, e'⟩
  · exact .inl h
  simp only [Book.act] at e e'
  split at e
  · next s v h =>
    simp only [h] at e'
    by_cases c : (∀ b, p.stage b = s → B.held j (.block (q.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → B.Free j q.crew (.kit κ))
    · erw [if_pos c] at e e'
      generalize (if s = p.last then ({ v with kit := κ } : View) else v) = v' at e e'
      by_cases all : s = p.last ∧ ∀ l ∈ p.signers q.crew \ ∅, update (B.opens (n, i) s) j (some v') l = some v'
      · simp only [if_pos all] at e e'
        refine .inr ⟨q, _, s, v', (0, some (0, False, none)), _, hr, ?_, ?_, ?_, ⟨?_, by
          rw [e, lawWith_map, law_true H key V rfl, law_true H key V rfl, law_true H key V rfl]; exact PMF.pure_map ..⟩, ?_⟩
        · rfl
        · rfl
        · simp [Book.setPhase]
        · rw [e', lawWith_map, law_half H key V rfl, law_half H key V rfl, law_half H key V rfl]
          exact PMF.pure_map ..
        · simp only [blur, All, Sent, update_self, if_pos all]
      · simp only [if_neg all] at e e'
        refine .inr ⟨q, _, s, v', (0, none), _, hr, ?_, ?_, ?_, ⟨?_, by
          rw [e, lawWith_map, law_true H key V rfl]; exact PMF.pure_map ..⟩, ?_⟩
        · rfl
        · rfl
        · simp [Book.setPhase]
        · rw [e', lawWith_map, law_half H key V rfl]
          exact PMF.pure_map ..
        · simp only [blur, All, Sent, update_self, if_neg all]
    · erw [if_neg c] at e e'; exact .inl (.refused H N key B V e e')
  · next h =>
    split at e'
    · next s v h' => exact (h s v h').elim
    · exact .inl (.refused H N key B V e e')

theorem release_runs (n i j) : Both H N key B V (.act n (.release i j)) none none B ∨ ∃ q B' v r r', B.At n q ∧
    B'.requests = B.requests ∧ B'.releases (n, i) j = some v ∧ Both H N key B V (.act n (.release i j)) (some r) (some r') B' ∧
    ∀ a u, B'.agreed a = some u → B.agreed a = some u ∨ (a = (n, i) ∧ u = v ∧ All B' (p.signers q.crew) (.release (n, i) v) ∧
      v.top = (V.tries (n, i)).arc ∧ v.low = V.low key (n, i) v.chal ∧ v.mask = V.masked key (n, i) v) := by
  rcases act_cases H N key B V n (.release i j) with h | ⟨pk, q, hr, e, e'⟩
  · exact .inl h
  simp only [Book.act] at e e'
  split at e
  · next v h =>
    simp only [h] at e'
    by_cases c : B.held j (.nonce (q.nonce i)) = some (.bound (n, i))
    · rw [if_pos c] at e e'
      by_cases all : ∀ l ∈ p.signers q.crew \ ∅, update (B.releases (n, i)) j (some v) l = some v
      · rw [if_pos all] at e e'
        refine .inr ⟨q, _, v, some False, _, hr, ?_, ?_, ⟨?_, by
          rw [e, lawWith_map, law_true H key V rfl]; exact PMF.pure_map ..⟩, fun a u => ?_⟩
        · split_ifs <;> rfl
        · split_ifs <;> simp
        · rw [e', lawWith_map, law_half H key V rfl]
          refine (PMF.pure_map ..).trans ?_
          split_ifs with f
          exacts [f.elim, f.elim, rfl, rfl]
        · split_ifs with t
          · by_cases ea : a = (n, i)
            · subst ea
              intro x
              obtain rfl : v = u := by simpa using x
              exact .inr ⟨rfl, rfl, fun l hl => by simpa [Sent] using all l hl, t⟩
            · exact fun x => .inl ((update_of_ne ea ..).symm.trans x)
          · exact .inl
      · rw [if_neg all] at e e'
        exact .inr ⟨q, { (B.mark j (· = .nonce (q.nonce i)) .spent).close j (n, i) with
          releases := update B.releases (n, i) (update (B.releases (n, i)) j (some v)) }, v, none, none, hr, rfl, by simp, ⟨by rw [e']; rfl, by rw [e]; rfl⟩, fun _ _ => .inl⟩
    · rw [if_neg c] at e e'; exact .inl (.refused H N key B V e e')
  · next h =>
    split at e'
    · next v h' => exact (h v h').elim
    · exact .inl (.refused H N key B V e e')

/-- The call for the verdict. -/
theorem ask_runs (n i) : ∃ r B', lawWith (withG H (Vault.answer key)) (Book.step ∅ N (.act n (.ask i)) B) V = .pure ((r, B'), V) ∧
    B'.signed = B.signed ∧ ∀ z, r = some (some z) → ∃ v q, B.At n q ∧ B.agreed (n, i) = some v ∧ (V.kits v.kit).Passes p.k v.mask ∧
      z = modq ((V.tries (n, i)).noise.1 + scale v.chal key.2.1) := by
  rcases act_cases H N key B V n (.ask i) with h | ⟨pk, q, hr, e, -⟩
  · exact ⟨none, B, h.2, rfl, nofun⟩
  simp only [Book.act] at e
  split at e
  · next v h =>
    by_cases c : (n, i) ∉ B.asked ∧ B.tests < N.tests
    · rw [if_pos c] at e
      refine ⟨some (if (V.kits v.kit).Passes p.k v.mask then some (modq ((V.tries (n, i)).noise.1 + scale v.chal key.2.1)) else none),
        { B with asked := insert (n, i) B.asked, tests := B.tests + 1 }, by rw [e, Functor.map_map, map_eq_pure_bind, law_true H key V rfl]; rfl, rfl, fun z x => ⟨v, q, hr, h, ?_⟩⟩
      split_ifs at x with b
      · exact ⟨b, by simpa using x.symm⟩
      · simp at x
    · rw [if_neg c] at e; exact ⟨none, B, by rw [e]; rfl, rfl, nofun⟩
  · exact ⟨none, B, by rw [e]; rfl, rfl, nofun⟩

/-- A plain step records no verdict, and only a proposal adds a request. -/
theorem plain_keeps (x : Call p) (hx : Plain x) : Ends (fun o => o.2.agreed = B.agreed ∧
    (o.2.requests = B.requests ∨ ∃ r, x = .propose r ∧ o.2.requests = B.requests ++ [r])) (Book.step ∅ N x B) := by
  cases x with
  | key => simp only [Book.step]; split_ifs; exacts [⟨rfl, .inl rfl⟩, (Ends.map_iff _ _).2 (Ends.all (fun _ => ⟨rfl, .inl rfl⟩) _)]
  | propose r => exact ⟨rfl, .inr ⟨r, rfl, rfl⟩⟩
  | restart j => exact ⟨rfl, .inl rfl⟩
  | drop j y => simp only [Book.step, Ends.pure_iff]; split <;> exact ⟨rfl, .inl rfl⟩
  | act n x =>
    simp only [Book.step]; split
    swap
    · exact ⟨rfl, .inl rfl⟩
    cases x with
    | top | «open» | release | ask => exact hx.elim
    | join | fail | pass | spoil => simp only [Book.act]; split_ifs <;> exact ⟨rfl, .inl rfl⟩
    | nonce | kit | block | start | enter | round | showBlock | showDither =>
      simp only [Book.act]; split_ifs
      exacts [(Ends.map_iff _ _).2 ((Ends.map_iff _ _).2 (Ends.all (fun _ => ⟨rfl, .inl rfl⟩) _)), ⟨rfl, .inl rfl⟩]
    | close => exact ⟨rfl, .inl rfl⟩
    | hear i j w =>
      simp only [Book.act]; split
      · refine (Ends.seq_iff _ _).2 (Ends.all (fun _ => (Ends.seq_iff _ _).2 (Ends.all (fun _ => ?_) _)) _)
        simp only [Ends.pure_iff]; split_ifs <;> exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inl rfl⟩
    | tell i j ψ D =>
      simp only [Book.act]; split
      · simp only [Ends.pure_iff]; split_ifs <;> exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inl rfl⟩

end MoulinCores.Wire.Witness.Run
