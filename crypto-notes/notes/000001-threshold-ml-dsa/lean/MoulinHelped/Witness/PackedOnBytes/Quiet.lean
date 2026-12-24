import MoulinHelped.Witness.OnBytes.Core
import MoulinHelped.Witness.OnBytes.Walk
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinHelped.ByteMove.PkWit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit
open Common (Layer Game Nothing)
variable {G : Setup} {β γ : Type} (k : Kit G) (g : Wit.Tab k)

def Keeps (q : Vault G) (R : q.Reply → Prop) : Prop :=
  ∀ st r st', (r, st') ∈ (fixed g (raise (handler k q st))).support → st' = st ∧ R r

inductive Qu (w : Wires G) (P : β → Prop) : Prog (Vault G) Vault.Reply (Option β × Wires G) → Prop
  | fail : Qu w P (.ret (none, w))
  | done {b : β} : P b → Qu w P (.ret (some b, w))
  | ask {q : Vault G} {K : q.Reply → Prog (Vault G) Vault.Reply (Option β × Wires G)} :
      (∀ st r st', (r, st') ∈ (fixed g (raise (handler k q st))).support → st' = st) →
      (∀ st r st', (r, st') ∈ (fixed g (raise (handler k q st))).support → Qu w P (K r)) → Qu w P (.ask q K)

variable {k g}
theorem walk_ret_inv {st st' : (Mid G).σ × (Lows k).σ} {b b' : β} (h : Walk k g st (.ret b) b' st') : b' = b ∧ st' = st := by
  have := (PMF.mem_support_pure_iff _ _).1 h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
theorem walk_ask_inv {st st'' : (Mid G).σ × (Lows k).σ} {q : Vault G} {K : q.Reply → Prog (Vault G) Vault.Reply β} {b : β}
    (h : Walk k g st (.ask q K) b st'') :
    ∃ r st', (r, st') ∈ (fixed g (raise (handler k q st))).support ∧ Walk k g st' (K r) b st'' := by
  unfold Walk at h
  change _ ∈ (fixed g (raise (handler k q st >>= fun r => (K r.1).serve (handler k) r.2))).support at h
  erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨r, st'⟩, a, b⟩ := h
  exact ⟨r, st', a, b⟩
theorem qu_walk {w : Wires G} {P : β → Prop} {p} (h : Qu k g w P p) {st st'} {b} (u : Walk k g st p b st') :
    st' = st ∧ (b = (none, w) ∨ ∃ x, b = (some x, w) ∧ P x) := by
  induction h generalizing st with
  | fail => obtain ⟨rfl, rfl⟩ := walk_ret_inv u; exact ⟨rfl, .inl rfl⟩
  | done v => obtain ⟨rfl, rfl⟩ := walk_ret_inv u; exact ⟨rfl, .inr ⟨_, rfl, v⟩⟩
  | ask h _ ih =>
    obtain ⟨r, st₁, m, u'⟩ := walk_ask_inv u
    have e := h _ _ _ m
    subst e
    exact ih _ _ _ m u'

theorem run_bind (p : W G β) (f : β → W G γ) (w : Wires G) : (p >>= f) w =
    p w >>= fun r => match r.1 with | some x => f x r.2 | none => .ret (none, r.2) := by
  show (p w >>= _) = _
  congr 1; funext r; rcases r with ⟨_ | x, s'⟩ <;> rfl
theorem qu_bind {w : Wires G} {P : β → Prop} {Q : γ → Prop} {p : W G β} {f : β → W G γ} (h : Qu k g w P (p w))
    (hf : ∀ b, P b → Qu k g w Q (f b w)) : Qu k g w Q ((p >>= f) w) := by
  rw [run_bind]
  generalize p w = q at h
  induction h with
  | fail => exact .fail
  | done v => exact hf _ v
  | ask h _ ih => exact .ask h ih
theorem qu_pure {w : Wires G} {P : β → Prop} {b : β} (h : P b) : Qu k g w P ((pure b : W G β) w) := .done h
theorem qu_failure {w : Wires G} {P : β → Prop} : Qu k g w P ((failure : W G β) w) := .fail
theorem qu_get {w : Wires G} : Qu k g w (· = w) ((get : W G (Wires G)) w) := .done rfl
theorem qu_need {w : Wires G} (c : Prop) : Qu k g w (fun _ => c) ((need' c : W G Unit) w) := by
  unfold need'; split_ifs with h; exacts [.done h, .fail]
theorem qu_down {w : Wires G} {q : Vault G} {R : q.Reply → Prop} (h : Keeps k g q R) : Qu k g w R ((down q : W G q.Reply) w) :=
  .ask (fun st r st' m => (h st r st' m).1) fun st r st' m => .done (h st r st' m).2
theorem qu_mono {w : Wires G} {P P' : β → Prop} {p} (h : Qu k g w P p) (u : ∀ b, P b → P' b) : Qu k g w P' p := by
  induction h with
  | fail => exact .fail
  | done v => exact .done (u _ v)
  | ask h _ ih => exact .ask h ih

theorem answer_start_bad (t : Task G) (j : Party G) (w : World G) (st : State G) (ht : ¬ t.Ok) :
    (answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) w).run st = pure ((.quiet, w), st) := by
  simp only [answer, mode, StateT.run_bind]
  rw [show (StateT.run (fun s => pure ((s.share t j).isSome, s) : StateT (State G) X Bool) st) =
    pure ((st.share t j).isSome, st) from rfl, pure_bind]
  dsimp only
  rw [if_neg (fun h => ht h.1)]
  rfl
theorem handler_start_bad (t : Task G) (j : Party G) (m : (Mid G).σ) (lo : (Lows k).σ) (ht : ¬ t.Ok) :
    handler k (.start j t) (m, lo) = .ret (.quiet, m, lo) := by
  obtain ⟨⟨⟩, z⟩ := m
  have bare : StepCall.answer (.move (.start j t)) z = .ret (.quiet, z.1, z.2) := by
    show (fun r => (r.1.1, r.1.2, r.2)) <$> (answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) z.1).run z.2 = _
    rw [answer_start_bad t j z.1 z.2 ht]
    rfl
  have mid : (Mid G).host (.start j t) ((), z) = .ret (.quiet, (), z.1, z.2) := by
    show (fun r : (Response G × Unit) × GameState G => (r.1.1, r.1.2, r.2)) <$>
      Prog.bind (right ((StepCall.answer (.move (.start j t)) z).via fun y => .ask (.inr y) .ret)) _ = _
    rw [bare]
    rfl
  show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Lows k).inner (Two Nothing (Mid G).V))
    (right ((Mid G).host (.start j t) ((), z))) lo = _
  rw [mid]
  rfl
theorem keeps_start_bad {t : Task G} (j : Party G) (ht : ¬ t.Ok) : Keeps k g (.start j t) (· = .quiet) := by
  rintro ⟨m, lo⟩ r st' h
  rw [handler_start_bad t j m lo ht] at h
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h) with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩
theorem keeps_count : Keeps k g .count (fun _ => True) := by
  rintro ⟨m, lo⟩ r st' h
  rw [core_handler_count] at h
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h) with ⟨rfl, rfl⟩
  exact ⟨rfl, trivial⟩
theorem keeps_hash (y : Bytes) (e : (SecretCall.hash (G := G) y).kept = false) : Keeps k g (.sec (.hash y) e) (fun _ => True) := by
  rintro ⟨m, lo⟩ r st' h
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h) with ⟨rfl, rfl⟩
  exact ⟨rfl, trivial⟩
theorem keeps_ora (z : Ora) : Keeps k g (.ora z) (fun _ => True) := by
  rintro ⟨m, lo⟩ r st' h
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h) with ⟨rfl, rfl⟩
  exact ⟨rfl, trivial⟩

theorem refused_start {s : St k} {j : Party G} {data : Bytes} (h : Qu k g s.1.1 (fun _ : Bytes => False) (startRun k j data s.1.1)) :
    ∀ r s', Answers k g s (.start j data) r s' → r = none ∧ s' = s := by
  intro r s' a
  unfold Answers at a
  rw [host_serve] at a
  erw [raise_map, ← bind_pure_comp, fixed_bind, PMF.mem_support_bind_iff] at a
  obtain ⟨⟨⟨r', w'⟩, st'⟩, m, e⟩ := a
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 e) with ⟨rfl, rfl⟩
  obtain ⟨e1, e2⟩ := qu_walk h m
  subst e1
  rcases e2 with e2 | ⟨_, -, f⟩
  · rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · exact f.elim

theorem qu_keyHash {w : Wires G} {P : Bytes → Prop} (hP : ∀ b, P b) (key : KeyInfo) : Qu k g w P (keyHash key w) := by
  unfold keyHash
  exact qu_bind (qu_down (keeps_ora _)) fun A _ => qu_bind (qu_down (keeps_hash _ _)) fun y _ =>
    qu_mono (qu_down (keeps_hash _ _)) fun b _ => hP b
end MoulinHelped.ByteMove.PkWit
