import Sylvanite.Spec.Passwords.LimitBlind
import Sylvanite.Spec.Passwords.AccountClaims
import Sylvanite.Spec.Passwords.WebProbeQuota
import Sylvanite.Spec.Claims.Hardening
import Sylvanite.Spec.Forms.PasswordsAccounts
import Sylvanite.Spec.Forms.PasswordsIndWebProbe
/-! What the budgets of `Claim.hidden` admit: any hash queries and any calls, at one unit each (two for a step of an account). -/
namespace Sylvanite.Witness.PwBudgets
open Final Final.Model Pw
variable {M : Model Bytes H} {Leak G : Type} {RG : G → Type}

abbrev Q (M : Model Bytes H) (G : Type) := (M.E ⊕ Bytes) ⊕ (G ⊕ Unit)

/-- Makes the queries in turn. -/
def inTurn : List (Q M G) → Adv M Leak G RG Bool
  | [] => .pure true
  | q :: l => .query q fun _ => inTurn l

theorem cost (w : Q M G → ℕ) : ∀ l, (inTurn (Leak := Leak) (RG := RG) l).Cost w (l.map w).sum
  | [] => .pure ..
  | q :: l => .query q _ _ fun _ => cost w l

/-- The hash queries `hs`, then the calls `qs`. -/
def plays (hs : List Bytes) (qs : List G) : Adv M Leak G RG Bool := inTurn (hs.map (.inl ∘ .inr) ++ qs.map (.inr ∘ .inl))

theorem calls (hs qs) (w : G → ℕ) : Calls (plays (M := M) (Leak := Leak) (RG := RG) hs qs) (Sum.elim w fun _ => 0) (qs.map w).sum := by
  refine (cost _ _).mono (le_of_eq ?_)
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  simp [Function.comp_def]

theorem bounds (w : Weights G) (k : ∀ q, w.key q = 0) (t : ∀ q, w.theft q = 0) (hs qs) :
    w.Bounds (plays (M := M) (Leak := Leak) (RG := RG) hs qs) ⟨hs.length, 1, 0, (qs.map w.own).sum, (qs.map w.call).sum⟩ where
  hash := by
    refine (cost _ _).mono (le_of_eq ?_)
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    simp [Function.comp_def]
  keys := (calls hs qs w.key).mono (by simp [funext k])
  thefts := (calls hs qs w.theft).mono (by simp [funext t])
  own := calls ..
  calls := calls ..
  pos := Nat.one_pos

theorem ones {α} (l : List α) : (l.map fun _ => 1).sum = l.length := by simp

variable (hs : List Bytes) {u t₀ t₁ : ℕ}

theorem blind (qs) : (Harden.Blind.weights.timed u t₀ t₁).Bounds
    (plays (M := M) (Leak := Leak) (RG := (·.1.Ans)) hs qs) ⟨hs.length, 1, 0, qs.length, qs.length⟩ :=
  ones qs ▸ bounds _ (fun _ => rfl) (fun _ => rfl) hs qs
theorem rogue (qs) : (Harden.Rogue.weights.timed u t₀ t₁).Bounds
    (plays (M := M) (Leak := Leak) (RG := (·.1.Ans)) hs qs) ⟨hs.length, 1, 0, qs.length, qs.length⟩ :=
  ones qs ▸ bounds _ (fun _ => rfl) (fun _ => rfl) hs qs
theorem probe (qs) : Probe.Op.weights.Bounds (plays (M := M) (Leak := Leak) (RG := Probe.Op.Ans) hs qs)
    ⟨hs.length, 1, 0, qs.length, qs.length⟩ := ones qs ▸ bounds _ (fun _ => rfl) (fun _ => rfl) hs qs
theorem gated (qs) : Probe.Gated.weights.Bounds (plays (M := M) (Leak := Leak) (RG := (·.2.Ans)) hs qs)
    ⟨hs.length, 1, 0, qs.length, qs.length⟩ := ones qs ▸ bounds _ (fun _ => rfl) (fun _ => rfl) hs qs
theorem accounts (qs) : Account.weights.Bounds (plays (M := M) (Leak := Leak) (RG := Ind.Obs.Ans _) hs qs)
    ⟨hs.length, 1, 0, 2 * qs.length, 2 * qs.length⟩ :=
  have b := bounds (M := M) (Leak := Leak) (RG := Ind.Obs.Ans _) Account.weights (fun _ => rfl) (fun _ => rfl) hs qs
  have : (qs.map Account.weights.call).sum ≤ 2 * qs.length := by
    induction qs with
    | nil => rfl
    | cons q l ih =>
      have : Account.weights.call q ≤ 2 := by cases q <;> simp [Account.weights]
      have := ih (bounds _ (fun _ => rfl) (fun _ => rfl) hs l)
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  { b with own := b.own.mono this, calls := b.calls.mono this }

/-- With a known decoy secret, only unknown names that differ are barred. -/
theorem renames (qs : List (Timed Harden.Blind u t₀ t₁)) (h : ∀ q ∈ qs, ∀ c a pw, q.1 = .verify c (.inr a) pw → a.1 = a.2) :
    Calls (plays (M := M) (Leak := Leak) (RG := (·.1.Ans)) hs qs) (Sum.elim (·.1.renames) fun _ => 0) 0 := by
  refine (calls hs qs _).mono (le_of_eq (List.sum_eq_zero ?_))
  simp only [List.mem_map]
  rintro _ ⟨⟨q, x⟩, m, rfl⟩
  rcases q with _ | _ | ⟨c, _ | a, pw⟩ | _ | _ <;> try rfl
  exact if_pos (h _ m c a pw rfl)

/-! ### The calls that reach the code -/

open Impl.Pw Harden in
/-- Calls with strings below 2^20 bytes, replies below 2^23 and numbers that fit are not refused. -/
theorem small (X : Setting) (l : Claim.Limit) (O d b j win) {c : Cfg} (hc : HardenPlay.okCfg c) {k : Web.Desk} (hk : WebPlay.okDesk k)
    {x y z w r : Final.Bytes} (hx : x.length < 2 ^ 20) (hy : y.length < 2 ^ 20) (hz : z.length < 2 ^ 20) (hw : w.length < 2 ^ 20)
    (hr : r.length < 2 ^ 23) (pk s s' : Final.Bytes) (i n : ℕ) (t : Fin l.n × Set.Icc l.t₀ l.t₁) (m) :
    (∀ q ∈ [Blind.load pk x, .enrol c (x, y) (z, w) (s, s'), .verify c (.inl i) (z, w), .verify c (.inr (x, y)) (z, w), .rekey c i,
      .finish i r], (LimitBlind.onBlind X l.J l.rate l.zero l.n l.t₀ l.t₁ d b O).small (q, t)) ∧
    (∀ q ∈ [Rogue.load pk x, .enrol c x y s, .verify c x y none, .verify c x y (some z), .rekey c i, .finish i r],
      (LimitPlay.onRogue X l.J l.rate l.zero l.n l.t₀ l.t₁ win O).small (q, t)) ∧
    (∀ e ∈ [Account.Event.named x, .enrol (.inl i), .enrol (.inr x), .check (.inl i) .quiet, .check (.inr x) .seen,
      .check (.inl i) .moves, .change (.inr x) (.inl i), .renew, .answer i n (.ok r), .answer i n (.error none), .lose],
      (AccountPlay.onPorter X O).small (.step n m (c, k, i, e))) ∧
    (∀ q ∈ [Ind.Obs.tell n x, .ask (pk, x), .leak n m], (AccountPlay.onPorter X O).small q) ∧
    (∀ e ∈ [Probe.Event.visit (.enrol x y), .visit (.check x y), .visit (.change x y z), .renew i, .answer i (.ok r),
      .answer i (.error none), .lose x, .load pk x], (ProbePlay.onProbe X b j O).small (.step c k e)) ∧
    (ProbePlay.onProbe X b j O).small (.seed c s (pk, s')) := by
  have ht : t.2.1 < 2 ^ 64 := by have := t.2.2.2; have := l.window.s₁; omega
  have one : HardenPlay.short [x] := by simpa [HardenPlay.short] using hx
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ⟨show x.length < _ by omega, hx, trivial⟩, ?_, trivial⟩
  · refine ⟨⟨one, ht⟩, ⟨⟨hc, ?_⟩, ht⟩, ⟨⟨hc, ?_, nofun⟩, ht⟩, ⟨⟨hc, ?_, ?_⟩, ht⟩, ⟨hc, ht⟩, hr, ht⟩ <;> simp [HardenPlay.short] <;> omega
  · refine ⟨⟨one, ht⟩, ⟨⟨hc, ?_⟩, ht⟩, ⟨⟨hc, ?_⟩, ht⟩, ⟨⟨hc, ?_⟩, ht⟩, ⟨hc, ht⟩, hr, ht⟩ <;> simp [HardenPlay.short] <;> omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨hc, hk, ?_⟩ <;>
      simp [AccountPlay.okEvent, AccountPlay.okRef] <;> omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨hc, hk, ?_⟩ <;>
      simp [ProbePlay.okEvent] <;> omega

open Impl.Pw in
theorem settings : HardenPlay.okCfg ⟨[1, 2, 3], 7, [0, 1], ⟨2 ^ 16, 3, 4⟩, List.replicate 32 1⟩ ∧
    WebPlay.okDesk { rate := ⟨4, 21600000⟩, now := 2 ^ 41, ledger := [some (2 ^ 41), none], get := .works, swap := .odd, faults := [true] } := by
  simp [HardenPlay.okCfg, HardenPlay.short, WebPlay.okDesk]

end Sylvanite.Witness.PwBudgets
