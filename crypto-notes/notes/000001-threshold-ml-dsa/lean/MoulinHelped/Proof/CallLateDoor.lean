import MoulinHelped.Proof.CallLateMoves
import MoulinHelped.Proof.CallWalkGather
import MoulinHelped.Proof.CallWireRun
import MoulinHelped.Proof.LinkPureChain
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' : St G} {l : Link G} {K : Party G → Party G → ℕ} {j : Party G}
  {c : Party G → ℕ}

theorem digest_rid {s : Wires G} {σ : Mach G} (F : Firm k g s σ) {d} (h : Digests g s σ l d) :
    d.past ≠ [] ∧ List.ofFn (d.reply 1).sid = l.sid := by
  obtain ⟨-, one, nb, c⟩ := h
  have len := Pure.hashed_length F (Pure.chain_base c).2
  have go {t y n tr st past} (c : Chain g s σ t l.parts nb l.sid y n tr st past) : (n = 0 → past = []) ∧
      (1 ≤ n → ∃ r, past.getLast? = some r ∧ r.sid = fun e : Fin 64 => l.sid.getD e 0) := by
    induction c with
    | base => exact ⟨fun _ => rfl, nofun⟩
    | @view _ _ _ n _ _ past _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      refine ⟨nofun, fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos n with e | e
      · rw [ih.1 e]; exact ⟨_, rfl, marked_rid ..⟩
      · obtain ⟨r, a, b⟩ := ih.2 e
        exact ⟨r, by rw [List.getLast?_cons, a]; rfl, b⟩
    | @pass t _ past _ _ _ ih =>
      obtain ⟨r, a, b⟩ := ih.2 (by omega)
      refine ⟨nofun, fun _ => ⟨r, (Transcript.after_last (d := ⟨t, past⟩) fun _ => ?_).trans a, b⟩⟩
      exact List.length_pos_iff.2 fun e => by simp [show past = [] from e] at a
    | @wave t _ _ _ _ _ _ _ _ p _ _ _ _ _ ih =>
      have := Pure.passAt_pos (t := t)
      obtain ⟨r, a, b⟩ := ih.2 (by omega)
      exact ⟨by omega, fun _ => ⟨r, by rw [List.getLast?_cons, a]; rfl, b⟩⟩
  obtain ⟨r, a, b⟩ := (go c).2 one.1
  refine ⟨fun e => by simp [e] at a, ?_⟩
  rw [Transcript.reply, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, List.head?_reverse, a, Option.getD_some, b]
  exact List.ext_getElem (by simp [len]) fun e h₁ h₂ => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h₂]
theorem digests_same {l' : Link G} {d d'} (hz : Good k g z) (k0 : l.task.slots = 0) (k0' : l'.task.slots = 0) (h : Digests g z.1 (view z.2) l d)
    (h' : Digests g z.1 (view z.2) l' d') (e : l.digest = l'.digest) : d.past = d'.past := by
  rw [(Pure.digests_inj hz.1.1 hz.2.1 (absurd k0) (absurd k0') h h' e).1]
def Paired (t : Task G) (K : Party G → Party G → ℕ) (z : St G) : Prop := ∀ i ∈ t.parties \ G.corrupt, ∀ j ∈ t.parties \ G.corrupt, i ≠ j →
  ∃ c, (sh z.2).pairs[K i j]? = some c ∧ (sh z.2).pairs[K j i]? = some c
theorem Paired.grown {t} (h : Paired t K z) (e : Grown g z z') : Paired t K z' := fun i hi j hj ne =>
  (h i hi j hj ne).imp fun _ u => ⟨get_of_prefix e.later.pairs u.1, get_of_prefix e.later.pairs u.2⟩
structure Beside (l : Link G) (K : Party G → Party G → ℕ) (j : Party G) (l' : Link G) (e : ℕ) : Prop where
  (like : Like l l') (seat : l'.party = j) (keys : l'.keys = K j) (at' : l'.runBelow = .inr e)
def Idle (l : Link G) (K : Party G → Party G → ℕ) (j : Party G) (o : OutputShares) (c : ℕ) (b : Option ReadyBatch) (z : St G) : Prop :=
  ∃ l' e, z.1.links[c]? = some l' ∧ Beside l K j l' e ∧ Lies j l.task o e b (lt z.2)
variable (g) in
def Went (l : Link G) (K : Party G → Party G → ℕ) (n : ℕ) (j : Party G) (o : OutputShares) (c : ℕ) (q : PostCommit G (Option ReadyBatch)) (w : Option Bytes)
    (z : St G) : Prop := ∃ l' e x, Beside l K j l' e ∧ Sat j l.task o e (q.run (oras g)) x (lt z.2) ∧ Put g l' c (l'.deposits x) w z ∧
  ∀ f p, q.run (oras g) = .send f p → (l'.live = liveAt f l.live ∧ l'.picks = picksOf f.step) ∧ (n = 5 → (∀ y, f.step ≠ .testValue y) → l'.taken = l.taken)
theorem put_owed {c x y} (h : Put g l c x y z) (n : ¬ (l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0)) : Put g l c (l.deposits x) y z :=
  (deposits_none n x).symm ▸ h
theorem went_keeps {n o c q w} : Keeps k g [c] (Went g l K n j o c q w) := fun z z' _ gr sp ⟨l', e, x, h1, h2, h3, h4⟩ => by
  have go {l'' : Link G} (a : z.1.links[c]? = some l'') (b : l''.runBelow = .inr e) :
      z'.1.links[c]? = some l'' ∧ Sat j l.task o e (q.run (oras g)) x (lt z'.2) := by
    obtain ⟨u1, u2⟩ := sp c (List.mem_singleton_self _) l'' a
    rw [b] at u2
    exact ⟨u1, h2.imp fun _ u => ⟨u2.1.trans u.1, u.2⟩⟩
  cases x
  case sent b => exact ⟨l', e, _, h1, (go h3.1 h1.at').2, ⟨(go h3.1 h1.at').1, h3.2.imp fun _ u => ⟨u.1.later gr.later, u.2⟩⟩, h4⟩
  all_goals exact ⟨l', e, _, h1, (go h3.1 h1.at').2, ⟨(go h3.1 h1.at').1, h3.2⟩, h4⟩
theorem seats_apart {L : Party G → Link G} {H : Finset (Party G)} (h : ∀ j ∈ H, z.1.links[c j]? = some (L j) ∧ (L j).party = j) :
    ∀ j ∈ H, ∀ j' ∈ H, j' ≠ j → ∀ e ∈ [c j'], e ∉ [c j] := fun j hj j' hj' ne e he he' => by
  rw [List.mem_singleton] at he he'
  have := (h j' hj').1.symm.trans ((he.symm.trans he') ▸ (h j hj).1)
  exact ne ((h j' hj').2.symm.trans ((congrArg Link.party (Option.some.inj this)).trans (h j hj).2))
end MoulinHelped.ByteBlame.Road
