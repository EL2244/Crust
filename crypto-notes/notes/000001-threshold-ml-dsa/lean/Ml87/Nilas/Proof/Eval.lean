import Ml87.Nilas.Proof.Collides
import Ml87.Nilas.Proof.Runs
-- A copy of `Nilas.Proof.Eval` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The parties' steps at a fixed table

Each step but a signature draws nothing, so at a fixed table of the protocol's points it has one value. -/
noncomputable section
namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function
variable {IK : Type} {P : Params} {a : Rho × Mat} (o : (x : Point IK P.b) → x.Ans)

theorem noDraw_ite {Z α : Type} {V : Z → Type} {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') :
    NoDraw (if c then p else p') := by split_ifs <;> assumption
theorem noDraw_challenge (mu w1) : NoDraw (challengeOf (hashH (IK := IK) (b := P.b)) mu w1) := fun _ _ => trivial
theorem noDraw_open (S ds salt sum terms) (r : Run IK P.b) : NoDraw («open» P S ds salt sum terms r) := by
  unfold «open»
  exact noDraw_ite trivial (noDraw_ite trivial (noDraw_ite trivial (noDraw_ite trivial
    (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial))))
theorem noDraw_finish (ops) (r : Run IK P.b) : NoDraw (finish P a ops r) := by
  unfold finish; split
  · exact noDraw_ite trivial (noDraw_bind (noDraw_mapM fun _ => noDraw_call _) fun _ => noDraw_ite trivial trivial)
  · trivial
theorem noDraw_commit (y op) (r : Run IK P.b) : NoDraw (commit P a y op r) := by
  unfold commit; split
  · exact noDraw_ite (noDraw_bind (noDraw_call _) fun _ => trivial) trivial
  · trivial
theorem noDraw_reveal (n salt ds sum ctx M) (r : Run IK P.b) : NoDraw (reveal P a n salt ds sum ctx M r) := by
  unfold reveal; split
  · exact noDraw_ite trivial (noDraw_ite trivial (noDraw_ite trivial (noDraw_ite trivial
      (noDraw_bind (noDraw_digest _ _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial))))
  · trivial
theorem noDraw_answer (n ops) (r : Run IK P.b) : NoDraw (answer P a n ops r) := by
  unfold answer; split
  · exact noDraw_ite trivial (noDraw_ite trivial (noDraw_bind (noDraw_mapM fun _ => noDraw_call _) fun _ =>
      noDraw_ite trivial (noDraw_bind (noDraw_challenge _ _) fun _ => noDraw_ite trivial trivial)))
  · trivial

/-- The digest of a message and the challenge at a point. -/
def muAt (pk : PK) (m : Bytes) : Bytes := take 64 (o (.h (take 64 (o (.h pk.encode)) ++ m)))
def chAt (mu : Bytes) (w1 : Vec 8 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (o (.h (take 64 (o (.h (mu ++ w1Encode w1))))))
theorem eval_mu (pk m) : eval o (digest hashH pk m) = muAt o pk m := rfl
theorem eval_challenge (mu w1) :
    eval o (challengeOf hashH mu w1) = (take 64 (o (.h (mu ++ w1Encode w1))), chAt o mu w1) := rfl
/-- Open refuses and keeps the run, or passes its tests and binds the key. -/
theorem eval_open (S ds salt sum terms) (r : Run IK P.b) :
    (∃ e, eval o («open» P S ds salt sum terms r) = (.error e, r)) ∨
    (r.opened = none ∧ SignerSet P.T r.L S r.i ∧ ds.length = P.T ∧ ds[r.place S]? = some r.cm ∧
      eval o («open» P S ds salt sum terms r) = (.ok r.op, { r with opened := some ⟨S, ds, salt, sum, terms,
        o (.key r.h S ds salt terms), o (.turn (o (.key r.h S ds salt terms)))⟩ })) := by
  unfold «open»
  split_ifs with h1 h2 h3 h4
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨by simpa using h1, h2.1, h2.2, by simpa using h3, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
/-- Finish refuses and keeps the run, or the openings give the digests and the key is formed from their pads. -/
theorem eval_finish (ops) (r : Run IK P.b) : (∃ e, eval o (finish P a ops r) = (.error e, r)) ∨
    ∃ k, r.opened = some k ∧ r.key = none ∧ ops.length = P.T ∧
      let got := (k.S.zip ops).map fun x => o (.share r.h x.1 x.2)
      let t := k.sum - turned k.r (got.map (·.2))
      got.map (·.1) = k.ds ∧ eval o (finish P a ops r) =
        (.ok (formatted vouchContext (Vouch.bytes ⟨r.h, k.S, PK.of a t, k.terms⟩)), { r with key := some t }) := by
  unfold finish; split
  next k hk ht =>
    split_ifs with h1
    · exact .inl ⟨_, rfl⟩
    · have e : eval o ((k.S.zip ops).mapM fun x => G (.share r.h x.1 x.2)) =
          (k.S.zip ops).map fun x => o (.share r.h x.1 x.2) := eval_mapM ..
      rw [eval_bind, e]
      by_cases h2 : ((k.S.zip ops).map fun x => o (.share r.h x.1 x.2)).map (·.1) ≠ k.ds
      · exact .inl ⟨_, by rw [if_pos h2]; rfl⟩
      · exact .inr ⟨k, hk, ht, by simpa using h1, not_not.1 h2, by rw [if_neg h2]; rfl⟩
  · exact .inl ⟨_, rfl⟩
/-- Reveal refuses and keeps the run, or passes its tests and binds the nonce. -/
theorem eval_reveal (n salt ds sum ctx M) (r : Run IK P.b) :
    (∃ e, eval o (reveal P a n salt ds sum ctx M r) = (.error e, r)) ∨
    ∃ k t e, r.opened = some k ∧ r.key = some t ∧ r.nonces n = some e ∧ ds.length = P.T ∧ e.bound = none ∧
      ds[r.place k.S]? = some e.cm ∧ r.count < P.cap ∧
      let mu := muAt o (PK.of a t) (formatted ctx M)
      let e' : Nonce P.b := { e with bound := some ⟨mu, salt, ds, sum, o (.spin k.kid mu salt ds)⟩ }
      eval o (reveal P a n salt ds sum ctx M r) =
        (.ok e.op, { r with nonces := update r.nonces n (some e'), count := r.count + 1 }) := by
  unfold reveal; split
  next k t e hk ht he =>
    split_ifs with h1 h2 h3 h4
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨k, t, e, hk, ht, he, by simpa using h1, h2.1, h2.2, by omega, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
/-- Answer refuses and keeps the run, or uses the nonce up and refuses, or answers. -/
theorem eval_answer (n ops) (r : Run IK P.b) : (∃ e, eval o (answer P a n ops r) = (.error e, r)) ∨
    ∃ k y op cm β, r.opened = some k ∧ r.nonces n = some ⟨y, op, cm, some β⟩ ∧ ops.length = P.T ∧
      let r' : Run IK P.b := { r with nonces := update r.nonces n none, spent := ⟨y, op, cm, some β⟩ :: r.spent }
      (∃ e, eval o (answer P a n ops r) = (.error e, r')) ∨
      let got := (k.S.zip ops).map fun x => o (.nonce k.kid x.1 x.2)
      let c := chAt o β.mu (steered P.R a.2 (dec (β.sum - turned β.g (got.map (·.2)))))
      got.map (·.1) = β.ds ∧ (∀ j, r.ledger j + worst * (r.count - r.answered - 1) + charge c j ≤ P.B * 2 ^ 32) ∧
        eval o (answer P a n ops r) = (.ok (rot (turn β.g (r.place k.S)) y.1 + scale c (rot (turn k.r (r.place k.S)) r.s.1)),
          { r' with ledger := fun j => r.ledger j + charge c j, answered := r.answered + 1 }) := by
  unfold answer; split
  next k y op cm β hk he =>
    split_ifs with h1 h2
    · exact .inl ⟨_, rfl⟩
    · refine .inr ⟨k, y, op, cm, β, hk, he, by simpa using h1, ?_⟩
      dsimp only
      have e : eval o ((k.S.zip ops).mapM fun x => G (.nonce k.kid x.1 x.2)) =
          (k.S.zip ops).map fun x => o (.nonce k.kid x.1 x.2) := eval_mapM ..
      rw [eval_bind, e]
      by_cases h3 : ((k.S.zip ops).map fun x => o (.nonce k.kid x.1 x.2)).map (·.1) ≠ β.ds
      · exact .inl ⟨_, by rw [if_pos h3]; rfl⟩
      · rw [if_neg h3, eval_bind, eval_challenge]
        generalize steered P.R a.2 _ = w1
        generalize chAt o β.mu w1 = c
        by_cases h4 : ∀ j, r.ledger j + worst * (r.count - r.answered - 1) + charge c j ≤ P.B * 2 ^ 32
        · exact .inr ⟨not_not.1 h3, h4, by rw [if_neg (not_not.2 h4)]; exact eval_pure ..⟩
        · exact .inl ⟨_, by rw [if_pos h4]; rfl⟩
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
end Nilas.Plan
