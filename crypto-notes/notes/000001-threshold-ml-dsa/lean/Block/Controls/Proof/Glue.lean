import Block.Controls.Proof.Sign
import Common.Threshold.Proof.Average
import Common.Threshold.Proof.Fixed
/-! # From runs of the relay to chances, and what the log protects -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open scoped ENNReal

variable {e : Fetched → Fetched} {g : Table} {α β : Type}
/-! ## Chances at a fixed table -/
def start (s : Pair) : Cfg e := ⟨⟨(), ({1, 3} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
theorem at_start (s) : At (start (e := e) s) [] [] 0 .init .init ((.empty, s), .init _) :=
  ⟨good0, funext fun i => by simp [start, Log.Corrupt, bad], fun _ _ _ => by simp [start, Log.Started],
    fun _ _ _ => by simp [start, Log.Noted], nofun, rfl, rfl, rfl⟩
/-- The chance that the goal holds for an output and a last state. -/
def wins (g : Table) (win : Goal (upon caps (edited caps e)) β) (b : β) (c : Cfg e) : ℝ≥0∞ := fixed g (win b c) True
theorem game_eq {Ω : Type} (μ : PMF Ω) (p : Ω → Relay e α) (out : Option α → β) (win : Goal (upon caps (edited caps e)) β) :
    fixed g ((capped _ caps).game {1, 3} win fun _ => do let γ ← sample μ; out <$> (p γ).run) True =
      mean Stock.key fun s => mean μ fun γ => mean (law g (p γ) (start s)) fun r => wins g win (out r.1) r.2 := by
  rw [← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => ?_)
  refine (congrArg (mean · _) (fixed_bind' g _ _)).trans ((mean_bind ..).trans ((mean_bind ..).trans (mean_congr _ fun γ _ => ?_)))
  show mean (fixed g ((out <$> (p γ).run).serve _ (start s))) _ = _
  rw [serve_map, fixed_map, mean_map]
  exact mean_congr _ fun r _ => mean_ind_true _
theorem game_eq' (p : Relay e α) (out : Option α → β) (win : Goal (upon caps (edited caps e)) β) :
    fixed g ((capped _ caps).game {1, 3} win fun _ => out <$> p.run) True =
      mean Stock.key fun s => mean (law g p (start s)) fun r => wins g win (out r.1) r.2 := by
  rw [← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => ?_)
  refine (congrArg (mean · _) (fixed_bind' g _ _)).trans ((mean_bind ..).trans ?_)
  show mean (fixed g ((out <$> p.run).serve _ (start s))) _ = _
  rw [serve_map, fixed_map, mean_map]
  exact mean_congr _ fun r _ => mean_ind_true _
variable (g) in
def tr (msg : Bytes) (s : Pair) (x x' : Keying) (b : Batch) : Trial := ⟨s, x, x', b.tries 0, A0 g x, pickOf g (key g s x) b msg⟩
abbrev law₀ (s : Pair) : PMF Keying := Keying.law (authOf s <$> unif F)
abbrev law₁ : PMF Keying := Keying.law (unif Auth)
attribute [local irreducible] pick in
theorem trial_eq (msg) (E : Trial → Prop) : fixed g (E <$> trial msg) True = mean Stock.key fun s => mean (law₀ s) fun x =>
    mean law₁ fun x' => mean (unif kit.Pub) fun κ => mean (Batch.law κ) fun b => ind (E (tr g msg s x x' b)) := by
  rw [← mean_ind_true, fixed_map, mean_map]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => (mean_bind ..).trans (mean_congr _ fun x _ => (mean_bind ..).trans
    (mean_congr _ fun x' _ => (mean_bind ..).trans (mean_congr _ fun κ _ => (mean_bind ..).trans (mean_congr _ fun b _ => ?_)))))
  have n : NoDraw (Core.pickOn call (key g s x) msg (phase ((A0 g x).app (nonce (b.tries 0)).1 + (nonce (b.tries 0)).2)) : Prog Oracle Oracle.Answer _) :=
    fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
  refine (congrArg (mean · _) ((fixed_bind' g (Core.pickOn call (key g s x) msg _) _).trans (congrArg (PMF.bind · _) (Hop.fixed_eval g n)))).trans ?_
  rw [PMF.pure_bind]; exact mean_pure ..
instance : ∀ z : Oracle, Countable z.Answer := fun z => by cases z <;> infer_instance
open Common.Threshold.Witness in
theorem random_le {p q : Prog Oracle Oracle.Answer Prop} (n : ℕ) (h : ∀ g, fixed g p True ≤ n * fixed g q True) :
    (Env.random Oracle.law).Pr p ≤ n * (Env.random Oracle.law).Pr q := by
  have := random_le_sum Oracle.law (range n) p (fun _ => q) fun g => by
    rw [sum_const, card_range, nsmul_eq_mul, Threshold.Witness.Env.Pr_fixed, Threshold.Witness.Env.Pr_fixed, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) (h g)
  rwa [sum_const, card_range, nsmul_eq_mul] at this
open Common.Threshold.Witness MeasureTheory in
theorem random_le_const {p : Prog Oracle Oracle.Answer Prop} {ε : ℝ≥0∞} (hε : ε ≠ ⊤) (h : ∀ g, fixed g p True ≤ ε) :
    (Env.random Oracle.law).Pr p ≤ ε.toReal := by
  let : ∀ z : Oracle, MeasurableSpace z.Answer := fun _ => ⊤
  have : ∀ z : Oracle, DiscreteMeasurableSpace z.Answer := fun _ => ⟨fun _ => trivial⟩
  rw [Env.Pr, Env.law_random, lazy_eq_lintegral]
  exact ENNReal.toReal_mono hε ((lintegral_mono fun g => h g).trans (by simp))
theorem mem_law₀ {s x} (h : x ∈ (law₀ s).support) : ∃ χ, x.M = authOf s χ := by
  simp only [Keying.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, h, _, -, _, -, rfl⟩ := h
  obtain ⟨χ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨χ, rfl⟩
theorem stores {cov chk msg s x x' b} (hs : s ∈ Stock.key.support) (hx : x ∈ (law₀ s).support) (h : (tr g msg s x x' b).Keeps) :
    Stores cov chk g s x := by
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  refine ⟨(accepted_iff ..).2 h.1, ?_⟩
  have : own g 0 gen x (got0 cov chk s x) = listing (W0 g 0 x) (dealt x).2 := by simp [own, got0, fetched_got, edit, Task.gen]
  simp only [zero_add, this]
  exact conforms (Stock.key_short hs).1 (by rw [hM]; exact add_zero _) h.2 good0

/-! ## The log -/
variable {c : Cfg e} {cmds notes i} {m w : Machine} {z} {k : Key}
theorem party {w : Log (upon caps (edited caps e))} {j : ℕ} {P : ℕ → Prop} : w.Party j P ↔ P j := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨j, rfl, p⟩⟩
theorem bears {i} (G : Good i) {P : ℕ → Prop} {d : DecidablePred P} (h : ∀ c, P c → bad c) :
    (capped (upon caps (edited caps e)) caps).tolerates (com i) (@filter _ P d (com i).parties) := by
  have : #(@filter _ P d (com i).parties) ≤ 1 := (card_le_card (t := (com i).parties.filter bad) fun c hc =>
    mem_filter.2 ⟨(mem_filter.1 hc).1, h c (mem_filter.1 hc).2⟩).trans (by rw [G.filter, card_singleton])
  exact ⟨this.trans_lt one_lt_two, this⟩
theorem At.protects (A : At c cmds notes i m w z) (h₀ : cmd₀ ∈ cmds) (h₁ : (0, 0, .key k) ∈ notes)
    (h : ∀ j n h new aux, (j, n, .reshare h new aux) ∈ cmds → h = ⟨k, com 0⟩ ∧ new = com 2) :
    (capped _ caps).Protects c.log false ⟨k, com 0⟩ := by
  refine ⟨.inr ⟨0, by simp [com], party.2 ⟨0, _, (A.started ..).2 h₀, (A.noted ..).2 h₁⟩⟩, fun x r => ?_⟩
  have : ∃ j, Good j ∧ x = ⟨k, com j⟩ := by
    induction r with
    | first => exact ⟨0, good0, rfl⟩
    | next _ a _ =>
      obtain ⟨aux, j, -, p⟩ := a
      obtain ⟨n, p⟩ := party.1 p
      obtain ⟨rfl, rfl⟩ := h _ _ _ _ _ ((A.started ..).1 p)
      exact ⟨2, good2, rfl⟩
  obtain ⟨j, G, rfl⟩ := this
  exact bears G fun c p => by_contra fun b => p ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
end Block.Controls
