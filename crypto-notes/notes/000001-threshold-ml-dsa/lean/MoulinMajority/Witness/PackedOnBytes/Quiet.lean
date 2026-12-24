import MoulinMajority.Witness.OnBytes.Walk
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.PkWit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
open Common (Layer Game Nothing)
variable {G : Setup} {β γ : Type} (k : Kit G) (g : Wit.Tab k)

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
theorem qu_get {w : Wires G} : Qu k g w (· = w) ((get : W G (Wires G)) w) := .done rfl
theorem qu_need {w : Wires G} (c : Prop) : Qu k g w (fun _ => c) ((need' c : W G Unit) w) := by
  unfold need'; split_ifs with h; exacts [.done h, .fail]

end MoulinMajority.ByteMove.PkWit
