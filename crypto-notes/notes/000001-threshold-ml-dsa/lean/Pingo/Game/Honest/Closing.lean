import Pingo.Game.Honest.Steps

/-! # Pingo, an honest run: Prove and Answer at one signer, and the steps of a machine -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {X : Ctx Γ} {s t : Vault Γ × Ideal Γ} {x : Pool Γ} {m : Place Γ → Roots Γ} {tr ct : Dig} {b k : Serial}
  {o : Slot Γ → Coin.Score}

theorem can_proving {y : Serial → Dig} {c : Pick} {own : Coin.Score} {a : Secret Γ} {out : Option (Said Γ)} {u : Block Γ}
    (mine : ∀ p, Γ.seat X.j b p = X.j → o p = own) (pass : Passes x b k o) (ha : s.1.att b k = some a)
    (h : Can X.rel (proving X.L X.j x tr b k o y ct c own) s (out, u) t) : t = s ∧
    let n : Name Γ := ⟨x.pid, b, X.L.S X.j, ct, k, c.ct⟩; let P := publicOf c.c (twistOf X.g tr b k (X.L.S X.j)) own
    (out = none ∧ Fails X.L X.j s.2.tapes (X.part (X.L.team b)) n P a ∨ ∃ π, out = some (.proof π) ∧ u = .proved ct k c own π ∧
      Proved X.g X.L X.j s.2.tapes (X.part (X.L.team b)) n P a π ∧
      π.path = pathOf (nodeAt X.g x.pid b (X.L.S X.j)) (placed X.L y) X.L.depth 0 (2 ^ X.L.depth + k)) := by
  rw [proving, if_pos ⟨mine, pass⟩] at h
  replace h := can_bind.1 ((gives_hash _).seq.1 h)
  obtain ⟨π, w, c', h⟩ := h
  obtain ⟨rfl, q⟩ := can_proof (n := ⟨x.pid, b, X.L.S X.j, ct, k, c.ct⟩) ha c'
  cases π with
  | none => exact ⟨(can_pure.1 h).2, .inl ⟨congrArg Prod.fst (can_pure.1 h).1, q⟩⟩
  | some π =>
    replace h := (gives_path (node := nodeAt X.g x.pid b (X.L.S X.j)) _ (fun _ _ _ => gives_dig _) _ _ _).seq.1 h
    obtain ⟨e, e'⟩ := can_pure.1 h
    exact ⟨e', .inr ⟨_, congrArg Prod.fst e, congrArg Prod.snd e, q, rfl⟩⟩
/-- The item of the proof of place `p`, and the tests on it. -/
def itemAt (g : Table Γ) (L : Layout Γ) (pid : Dig) (m : Place Γ → Roots Γ) (tr ct : Dig) (b k : Serial) (c : Pick) (o : Coin.Score)
    (p : Place Γ) (π : Proof) : Item Γ := itemOf g ⟨pid, b, L.S p, ct, k, c.ct⟩ (publicOf c.c (twistOf g tr b k (L.S p)) o) p
  (((m p).kappa (turnOf p b)).getD 0) π
def Tested (g : Table Γ) (L : Layout Γ) (pid : Dig) (m : Place Γ → Roots Γ) (tr : Dig) (b k : Serial) (p : Place Γ) (π : Proof) : Prop :=
  (⟨((m p).kappa (turnOf p b)).getD 0, π.leaf, π.later⟩ : Relation.Sent).Lengths Γ.row ∧ π.path.length = L.depth ∧
  (m p).root b = some (climbOf (nodeAt g pid b (L.S p)) (2 ^ L.depth + k) (digOf g (.leaf pid b k (L.S p) π.salt π.leaf))
    (π.path.take L.depth)) ∧
  ¬ Γ.tw.void (twistOf g tr b k (L.S p))
theorem gives_checked (c : Pick) (o : Coin.Score) (p : Place Γ) (π : Proof) : Gives X.rel (checked X.L X.j x m tr b k ct c o p π) s
    (Tested X.g X.L x.pid m tr b k p π, itemAt X.g X.L x.pid m tr ct b k c o p π) :=
  (gives_dig _).bind ((gives_climb (node := nodeAt X.g x.pid b (X.L.S p)) (fun _ _ _ => gives_dig _) _ _ _).bind
    ((gives_hash _).bind ((gives_on (gives_coins _ _)).bind (.pure _))))
/-- The digest of a view and its weights. -/
abbrev viewOf (g : Table Γ) (v : View Γ) : Dig × (Slot Γ → F) := g (.view v)
theorem gives_answering {c : Pick} {π : Slot Γ → Proof} (hk : k < X.L.size) (pass : Passes x b k o)
    (hc : c.c = sampleInBall (hashOf X.g (List.ofFn c.ct))) (tests : ∀ p, Tested X.g X.L x.pid m tr b k (Γ.seat X.j b p) (π p)) :
    let v := viewOf X.g ⟨ct, k, c.ct, o, π⟩
    let sc : Scene Γ := ⟨ct, k, v.2, fun p => itemAt X.g X.L x.pid m tr ct b k c (o p) (Γ.seat X.j b p) (π p)⟩
    Gives X.rel (answer X.L X.j x m tr b k c.ct o π ct) s (some (.answer
      (fun p => if Keeps p then some (sc.partAt s.2.tapes X.L v.1 (Γ.seat X.j b p) X.j) else none)
      (if Γ.Active b X.j then some (responseOf X.g s.2.tapes X.L v.1 b c.c X.j (X.part (X.L.team b)) ((s.1.att b k).elim 0 (·.nonce)))
        else none))) := by
  obtain ⟨pick, c⟩ := c
  dsimp only at hc
  subst hc
  rw [answer, if_pos ⟨hk, pass⟩]
  refine (gives_hash _).bind (Gives.bind (Gives.every fun p => gives_checked _ (o p) (Γ.seat X.j b p) (π p)) ?_)
  rw [if_pos tests]
  exact (gives_on (.call _)).bind ((gives_answer _ _ _ _ _ _ _).map _)

/-! ## A machine -/
variable {g : Table Γ} {bad : Party Γ → Prop} {z z' : Ideal Γ} {q q' : State Γ} {L : Layout Γ} {j : Place Γ} {out : Option (Said Γ)}
/-- The context of place `j` with the state `q`. -/
abbrev ctx (g : Table Γ) (bad : Party Γ → Prop) (q : State Γ) (L : Layout Γ) (j : Place Γ) : Ctx Γ := ⟨g, bad, q.pub.key.1.2, q.part, L, j⟩
/-- The store and the approvals stay. -/
def Same (q q' : State Γ) : Prop := q'.pub = q.pub ∧ q'.part = q.part ∧ q'.desk.approved = q.desk.approved
theorem can_run {p : Acts Γ (Option (Said Γ) × Stage Γ)} {x} (e : q.desk.step q.pub (L.S j) 0 x = .inr (L, j, p))
    (h : Can (codeRel g bad (L.S j)) (q.step (L.S j) 0 x) z (out, q') z') : Same q q' ∧ ∃ u, q'.desk.pool 0 = some ⟨L, j, u⟩ ∧
      Can (ctx g bad q L j).rel p (q.vault 0, z) (out, u) (q'.vault 0, z') := by
  rw [State.step, e] at h
  obtain ⟨⟨⟨o, u⟩, v⟩, c, e⟩ := can_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨⟨rfl, rfl, rfl⟩, u, by simp only [Desk.after, update_self], by simp only [update_self]; exact can_serve.1 c⟩
theorem can_name (f : 0 < L.blocks.val * L.size ∧ L.blocks.val * L.size ≤ 2 ^ 16)
    (h : Can (codeRel g bad (L.S j)) (q.step (L.S j) 0 (.inl (.other (some L)))) z (out, q') z') :
    z' = z ∧ Same q q' ∧ ∃ x, out = some (.fresh x) ∧ q'.desk.pool 0 = some ⟨L, j, .named x⟩ := by
  have k : ∃ j', L.S j' = L.S j := ⟨j, rfl⟩
  obtain ⟨a, u, e, c⟩ := can_run (p := (fun x => (some (.fresh x), .named x)) <$> act .fresh)
    (by rw [Desk.step, dif_pos ⟨k, f⟩, L.S.injective k.choose_spec]) h
  obtain ⟨x, c', e'⟩ := can_map.1 c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨congrArg Prod.snd (can_fresh c'), a, x, rfl, e⟩
theorem can_message {u : Stage Γ} {y : In Γ} (e : q.desk.pool 0 = some ⟨L, j, u⟩)
    (h : Can (codeRel g bad (L.S j)) (q.step (L.S j) 0 (.inr y)) z (out, q') z') : Same q q' ∧ ∃ u', q'.desk.pool 0 = some ⟨L, j, u'⟩ ∧
      Can (ctx g bad q L j).rel (u.step q.pub.key q.desk.approved L j y) (q.vault 0, z) (out, u') (q'.vault 0, z') :=
  can_run (by rw [Desk.step, e]; rfl) h
theorem can_approve {i : Party Γ} {D : Finset (Party Γ)} {msg : Bytes × Bytes} (len : msg.1.length < 256)
    (h : Can (codeRel g bad i) (q.step i 1 (.inl (.sign ⟨holding q.pub, D, msg, none⟩))) z (out, q') z') :
    z' = z ∧ q'.pub = q.pub ∧ q'.part = q.part ∧ q'.desk.pool = q.desk.pool ∧ q'.vault = q.vault ∧ q'.desk.approved 1 = some (D, msg) := by
  rw [State.step, Desk.step, if_pos ⟨rfl, rfl, len⟩] at h
  obtain ⟨e, e'⟩ := can_pure.1 h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  exact ⟨e', rfl, rfl, rfl, rfl, by simp only [update_self]⟩
theorem can_block {y : In Γ} (hy : y.block = some b) (hb : b < L.blocks) (e : q.desk.pool 0 = some ⟨L, j, .ready x m tr⟩)
    (h : Can (codeRel g bad (L.S j)) (q.step (L.S j) 0 (.inr y)) z (out, q') z') : Same q q' ∧ ∃ u,
      q'.desk.pool 0 = some ⟨L, j, .ready { x with block := update x.block b u } m tr⟩ ∧
      Can (ctx g bad q L j).rel (blocking q.pub.key L j x m tr b q.desk.approved y (x.block b)) (q.vault 0, z) (out, u) (q'.vault 0, z') := by
  obtain ⟨a, u, e, c⟩ := can_message e h
  unfold Stage.step at c
  rw [hy] at c
  dsimp only at c
  rw [if_pos hb] at c
  obtain ⟨⟨_, u'⟩, c', e'⟩ := can_map.1 c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨a, u', e, c'⟩
end Pingo.Honest
