import Refine.MoulinMajorityFull.Proof.JoinMsgRun
import Refine.MoulinMajorityFull.Proof.StartEval
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Refine.MoulinMajorityFull.Msg (runW)
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

def firstK (t : MoulinMajority.Task G) (j : Party G) : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G) :=
  match t.plan.party t j with | .send _ kf => kf | _ => fun _ _ => .fail
theorem party_send (t : MoulinMajority.Task G) (j : Party G) : t.plan.party t j = .send {} (firstK t j) := rfl
theorem firstK_const (t : MoulinMajority.Task G) (j : Party G) (r r' : Broadcast G) (l l' : Party G → Vals) : firstK t j r l = firstK t j r' l' := rfl

def firstRun (t : MoulinMajority.Task G) (j : Party G) : PrepRun G :=
  ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], some (firstK t j), none⟩

theorem runW_count (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (MoulinMajority.down .count) w b f = ((some b.1.1.runs.length, w), b, f) := rfl

private theorem runW_vault (x : Vault G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (MoulinMajority.down x) w b f = ((some (vaultAt k X ch x b f).1, w), (vaultAt k X ch x b f).2.1, (vaultAt k X ch x b f).2.2) := rfl

theorem answer_start (z : World G) (st : State G) (j : Party G) (t : MoulinMajority.Task G)
    (hc : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.runs.length < G.maxRuns ∧ (st.share t j).isSome ∧
      (t.IsLeader j → z.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)) :
    (MoulinMajority.answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) z).run st =
      (pure ((.sent {}, { z with runs := z.runs ++ [firstRun t j] }), st) : Box.X _) := by
  simp only [MoulinMajority.answer, mode, StateT.run_bind]
  show (pure ((st.share t j).isSome, st) >>= _ : Box.X _) = _
  rw [LawfulMonad.pure_bind]
  simp only
  rw [if_pos hc, party_send]
  simp only [World.settle, Run.send, StateT.run_pure]
  congr
  simp [firstRun]

theorem vaultAt_start (z : World G) (st : State G) (sb : Safe G × KemState G) (f : Feed) (j : Party G) (t : MoulinMajority.Task G)
    (hc : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.runs.length < G.maxRuns ∧ (st.share t j).isSome ∧
      (t.IsLeader j → z.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)) :
    vaultAt k X ch (.start j t) ((z, st), sb) f = (.sent {}, (({ z with runs := z.runs ++ [firstRun t j] }, st), sb), f) := by
  have e : coreAt X ch (.move (.start j t)) (z, st) f = (.sent {}, ({ z with runs := z.runs ++ [firstRun t j] }, st), f) := by
    unfold coreAt
    simp only [StepCall.answer, host, answer_start z st j t hc]
    rfl
  unfold vaultAt
  simp only [Vault.answer, bare]
  show (let w := coreAt X ch (.move (.start j t)) (z, st) f; (w.1, (w.2.1, sb), w.2.2)) = _
  rw [e]

theorem runW_start (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (j : Party G) (t : MoulinMajority.Task G)
    (hc : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ b.1.1.runs.length < G.maxRuns ∧ (b.1.2.share t j).isSome ∧
      (t.IsLeader j → b.1.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)) :
    runW k X ch (MoulinMajority.down (.start j t)) w b f =
      ((some (.sent {}), w), (({ b.1.1 with runs := b.1.1.runs ++ [firstRun t j] }, b.1.2), b.2), f) := by
  obtain ⟨⟨z, st⟩, sb⟩ := b
  rw [runW_vault, vaultAt_start k X ch z st sb f j t hc]

theorem runP_sixty {Q σ α : Type} {R : Q → Type} (ans : (q : Q) → σ → Feed → R q × σ × Feed) (p : PMF Sixty')
    (kk : Sixty' → Prog Q R α) (s : σ) (x : Sixty') (u : List Sixty') (i : ℕ) :
    runP ch ans (Prog.draw p kk) s ⟨x :: u, i⟩ = runP ch ans (kk x) s ⟨u, i⟩ := by
  simp only [runP]; rw [dif_pos trivial]; rfl

theorem runP_sample {Q σ : Type} {R : Q → Type} (ans : (q : Q) → σ → Feed → R q × σ × Feed) (p : PMF Sixty')
    (s : σ) (x : Sixty') (u : List Sixty') (i : ℕ) : runP ch ans (sample p : Prog Q R Sixty') s ⟨x :: u, i⟩ = (x, s, ⟨u, i⟩) :=
  runP_sixty ch ans p .ret s x u i

def sourced (X : Tables) (sf : Safe G) (x : Sixty') : Safe G :=
  { sf with hedge := (sf.hedge.1, sf.hedge.2 + 1), u := X.fn (.g (label "source") (encode [List.ofFn x, sf.hedge.1, le 8 sf.hedge.2])), pos := 0 }
theorem safeAt_source (sf : Safe G) (rg : KemState G) (x : Sixty') (us : List Sixty') (i : ℕ) :
    safeAt k X ch SecretCall.source (sf, rg) ⟨x :: us, i⟩ = ((), (sourced X sf x, rg), ⟨us, i⟩) := by
  unfold safeAt
  simp only [Safe.answer, Safe.source, if_true, fresh, runP_map, runP_bind, runP_sample]
  rfl

theorem safeAt_nonce (sf : Safe G) (rg : KemState G) (f : Feed) (hp : sf.pos + 64 ≤ 2 ^ 25) :
    safeAt k X ch SecretCall.nonce (sf, rg) f = (sf.u.read sf.pos 64, ({ sf with pos := sf.pos + 64 }, rg), f) := by
  unfold safeAt
  simp only [Safe.answer, Safe.next, if_true, if_neg (not_lt.2 hp), runP_map, runP_pure]
theorem safeAt_seed (sf : Safe G) (rg : KemState G) (f : Feed) (hp : sf.pos + 64 ≤ 2 ^ 25) :
    safeAt k X ch SecretCall.seed (sf, rg) f =
      (sf.names.length, ({ sf with pos := sf.pos + 64, names := sf.names ++ [sf.u.read sf.pos 64] }, rg), f) := by
  unfold safeAt
  simp only [Safe.answer, Safe.next, if_true, if_neg (not_lt.2 hp), runP_map, runP_pure]
theorem safeAt_enc_key (sf : Safe G) (rg : KemState G) (f : Feed) (key : Bytes) (hp : sf.pos + 32 ≤ 2 ^ 25) :
    safeAt k X ch (SecretCall.enc (.inr key)) (sf, rg) f =
      (let y := k.K.enc key ((sf.u.read sf.pos 32).getD · 0)
       (some (y.1, sf.kems.length), ({ sf with pos := sf.pos + 32, kems := sf.kems ++ [List.ofFn y.2] }, rg), f)) := by
  unfold safeAt
  simp only [Safe.answer, Safe.next, if_true, if_neg (not_lt.2 hp), runP_map, runP_pure, runP_bind]
  rfl
def ringEntry (ch : Pick) (i : ℕ) (rg : KemState G) (h : Party G) : Party G × Bytes × Bytes :=
  let m := ch i (unif (Coins × Coins)); let y := k.K.enc (k.K.gen (rg.1 h)).1 m.1; (h, y.1, List.ofFn y.2)
theorem safeAt_enc_host (sf : Safe G) (rg : KemState G) (f : Feed) (h : Party G) (hp : sf.pos + 32 ≤ 2 ^ 25)
    (hm : rg.2.length < k.m) (hh : k.host h = h) :
    safeAt k X ch (SecretCall.enc (.inl h)) (sf, rg) f =
      (let y := k.K.enc (sf.pk h) ((sf.u.read sf.pos 32).getD · 0)
       (some (y.1, sf.kems.length), ({ sf with pos := sf.pos + 32, kems := sf.kems ++ [List.ofFn y.2] },
         (rg.1, rg.2 ++ [ringEntry k ch f.i rg h])), ⟨f.u, f.i + 1⟩)) := by
  have hr : ringAt k ch (KemCall.enc h) rg f = (some ((ringEntry k ch f.i rg h).2.1, (ringEntry k ch f.i rg h).2.2),
      (rg.1, rg.2 ++ [ringEntry k ch f.i rg h]), ⟨f.u, f.i + 1⟩) := by
    unfold ringAt
    simp only [KemCall.answer, if_pos (And.intro hm hh)]
    rfl
  have hq : ∀ (ans : (q : KemCall G ⊕ Fun) → KemState G → Feed → Two KemCall.Reply Fun.Ans q × KemState G × Feed) (r : KemState G) (f : Feed),
      runP ch ans (Safe.ringed (KemCall.enc h)) r f = ans (.inl (KemCall.enc h)) r f := fun _ _ _ => rfl
  unfold safeAt
  simp only [Safe.answer, Safe.next, if_true, if_neg (not_lt.2 hp), runP_map, runP_pure, runP_bind, Sum.elim_inl, hq, hr]
  simp
end Refine.MoulinMajorityFull
