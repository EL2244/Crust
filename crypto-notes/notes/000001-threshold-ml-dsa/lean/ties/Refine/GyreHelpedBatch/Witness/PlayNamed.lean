import Refine.GyreHelpedBatch.Main.Game
/-! # The premises of the claim on digests are met -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

/-- A digest that tells the inputs of this play apart: it reads the lengths of the label and of the last part. -/
def byLen (O : Oracles) : Oracles := { O with digest := fun l p => dig (2 ^ 20 * l.length + (p.getLastD []).length) }
theorem nonce_zero : ofFn (nonceAt 0 0) = List.replicate 64 0 := by decide
theorem blank_new (e : Entry c) (hv : e.y.view = []) (ht : e.t.val ≤ 1) : ∃ x y f, e.blank O key = .deal x y (.take f) := by
  have small : ¬ 2 ^ 24 < (e.part key 0).z.randoms + (e.part key 0).z.covers := by
    have : (e.part key 0).z = sizes c.k e.t.val := rfl
    rw [this]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with z | z <;> rw [z] <;>
      simp only [sizes, Sizes.randoms, Sizes.covers, Circuit.length_freshList, Circuit.length_keptList, Circuit.shows_eq] <;>
      (try split_ifs) <;> omega
  unfold Entry.blank Helper.node Plan.run
  rw [hv, List.foldl_nil]
  unfold batch
  rw [if_neg small]
  exact ⟨_, _, _, rfl⟩
theorem speak_new (γ : CoinIn c.p → Ext Fq) (n : ℕ) (e : Entry c) (hv : e.y.view = []) (ht : e.t.val ≤ 1) (hp : e.y.pairs = 0) :
    ∃ v e', Can γ (speak O key n e) (.ok (v, e', false)) ∧ e'.y.stage = e.y.stage := by
  obtain ⟨x, y, f, hn⟩ := blank_new O key e hv ht
  unfold speak
  dsimp only
  rw [hn]
  dsimp only
  rw [if_neg (by rw [hp]; omega)]
  exact ⟨_, { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨x, y⟩] } }, ⟨[], fun _ h => (by cases h), rfl⟩, rfl⟩
theorem can_bind' {γ : CoinIn c.p → Ext Fq} {α β : Type} {p : Moves c α} {f : α → Moves c β} {a b} (h : Can γ p a) (h' : Can γ (f a) b) :
    Can γ (p >>= f) b := by
  induction p with
  | ret x => cases h; exact h'
  | draw _ k ih => obtain ⟨u, h⟩ := h; exact ⟨u, ih u h⟩
  | ask mv k ih => obtain ⟨u, h1, h⟩ := h; exact ⟨u, h1, ih u h⟩
theorem join_runs (γ : CoinIn c.p → Ext Fq) (n : ℕ) (e : Entry c) (k : Book c) (b : Bytes) (hs : e.y.stage = .nonces) (hv : e.y.view = [])
    (ht : e.t.val ≤ 1) (hp : e.y.pairs = 0) (hb : b.length = 64 * c.M) (own : (b.drop (64 * e.j)).take 64 = ofFn (nonceAt n e.given.2)) :
    ∃ a, Can γ (round O key n e k b) a ∧ ∃ e', a.2.2.procs n = some e' ∧ e'.y.stage = .running := by
  unfold round
  dsimp only
  rw [hs]
  dsimp only
  rw [if_neg (not_not.2 hb), if_neg (not_not.2 own)]
  generalize ofFn (O.digest (label "batch") [ofFn (dig e.r), ofFn e.given.2, b]) = rid
  generalize (fun a : Fin c.M => listed e.given.2 ((b.drop (64 * a)).take 64)) = ns
  obtain ⟨v, e', can, st⟩ := speak_new O key γ n { e with ns := ns, y := { e.y with stage := .running, rid := rid, dg := rid } } hv ht hp
  refine ⟨_, can_bind' (a := []) ⟨[], fun _ h => (by cases h), rfl⟩ (can_bind' can rfl), e', ?_, st⟩
  simp only [update_self]
/-- A running helper is reached with no clash among the listed inputs, if the task name zero stands for at most one group. -/
theorem stands (γ : CoinIn c.p → Ext Fq) (j : Fin c.M) (r : Run c.p) (few : (c.size 0).val ≤ 1) : ∃ e l, Stands (byLen O) key γ e l ∧
    ∀ x ∈ l ++ l, ∀ y ∈ l ++ l, (byLen O).digest x.1 x.2 = (byLen O).digest y.1 y.2 → x = y := by
  have hM := c.valid.2.2.1
  let t : TaskName := 0
  let e₀ : Entry c := ⟨j, r, c.size t, 0, .new _, [], [], 0, t⟩
  let k₁ : Book c := { (Book.empty : Book c) with procs := update (Book.empty (c := c)).procs 0 (some e₀) }
  have K₁ : Kept (byLen O) key γ k₁ ([] ++ (Book.empty : Book c).hashes (.start j r t)) :=
    .step (v := some 0) (h := .helper 0 e₀ none []) .empty ⟨some 0, fun _ h => (by cases h), by
      show (ite _ _ _ : _ × _ × Book c) = _
      rw [if_pos (by norm_num)]⟩
  have p₁ : k₁.procs 0 = some e₀ := by simp [k₁]
  let b₁ : Bytes := ofFn t
  let e₁ : Entry c := { e₀ with y := { e₀.y with stage := .nonces } }
  let k₂ : Book c := { k₁ with procs := update k₁.procs 0 (some e₁) }
  have s₁ : GyreHelped.Small b₁ := by simp [GyreHelped.Small, b₁]
  have K₂ : Kept (byLen O) key γ k₂ (_ ++ k₁.hashes (.round 0 b₁)) :=
    .step (a := .round 0 b₁) (v := Except.ok (1 :: ofFn (nonceAt 0 t))) (h := .helper 0 e₀ none []) K₁ (by
      simp only [shim, toParty, p₁, s₁, if_true]
      show (ite _ _ _ : _ × _ × Book c) = _
      rw [if_pos rfl])
  have p₂ : k₂.procs 0 = some e₁ := by simp [k₂]
  let b₂ : Bytes := List.replicate (64 * c.M) 0
  have s₂ : GyreHelped.Small b₂ := by simp only [GyreHelped.Small, b₂, List.length_replicate]; omega
  have own : (b₂.drop (64 * j)).take 64 = ofFn (nonceAt 0 t) := by
    rw [nonce_zero]; have := j.2
    simp only [b₂, List.drop_replicate, List.take_replicate]; congr 1; omega
  have step : ∃ a, Can γ (shim (byLen O) key (.round 0 b₂) k₂) a ∧ ∃ e, a.2.2.procs 0 = some e ∧ e.y.stage = .running := by
    simp only [shim, toParty, p₂, s₂, if_true]
    exact join_runs (byLen O) key γ 0 e₁ k₂ b₂ rfl rfl few rfl (by simp [b₂]) own
  obtain ⟨⟨v, h, k₃⟩, can, e, p₃, run⟩ := step
  refine ⟨e, _, .waits (.step K₂ can) p₃ (.inl run), ?_⟩
  have lb : (label "batch").length = 17 := by decide
  have lc : (label "common").length = 18 := by decide
  have l1 : b₁.length = 32 := by simp [b₁]
  have l2 : b₂.length = 64 * c.M := by simp [b₂]
  intro x hx y hy q
  have q' := dig_inj (m := 2 ^ 20 * x.1.length + (x.2.getLastD []).length) (n := 2 ^ 20 * y.1.length + (y.2.getLastD []).length)
  simp only [Book.hashes, p₁, p₂, Option.elim_some, Entry.hashes, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx hy
  have big (m : ℕ) (h : m < 2 ^ 30) : m < 2 ^ 512 := h.trans (Nat.pow_lt_pow_right (by decide) (by decide))
  rcases hx with (rfl | rfl) | rfl | rfl <;> rcases hy with (rfl | rfl) | rfl | rfl <;> first
    | rfl
    | (exfalso
       have := q' (big _ (by simp only [lb, lc, List.getLastD_cons, List.getLastD_nil, l1, l2]; omega))
         (big _ (by simp only [lb, lc, List.getLastD_cons, List.getLastD_nil, l1, l2]; omega)) (congrArg ofFn q)
       simp only [lb, lc, List.getLastD_cons, List.getLastD_nil, l1, l2] at this
       omega)
end Refine.GyreHelpedBatch.Play.Witness
