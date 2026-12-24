import AllLive.Proof.Deal.Generic
/-! # Sessions make no call of the dealer's kind -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {G : Setting} {Q α β : Type} {R : Q → Type}

/-- The points that the dealer alone reads, apart from Load. -/
def ofDealer : Ora G.r G.κ → Bool
  | .inr (.deal ..) | .inr (.expandS _) | .inr (.parcelPad _) | .inr (.parcelTag ..) => true | _ => false
section
variable {c : Q → Bool}
theorem zero_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : p.Calls c 0) (h' : ∀ a, (f a).Calls c 0) : (p >>= f).Calls c 0 :=
  Prog.Calls.bind h h'
theorem zero_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls c 0) : (each n f).Calls c 0 := Prog.Calls.each h
end
theorem zero_H (x : Point G.r G.κ) (h : ofDealer (G := G) (.inr x) = false := by rfl) : (H x).Calls ofDealer 0 := Prog.Calls.call_zero h 0
theorem zero_fips (y) : (fips (r := G.r) (κ := G.κ) y).Calls ofDealer 0 := Prog.Calls.call_zero rfl 0
theorem zero_groupOf (rec) : (groupOf (r := G.r) (κ := G.κ) rec).Calls ofDealer 0 :=
  zero_bind (zero_H _) fun _ => zero_bind (zero_H _) fun _ => trivial
theorem zero_loadDealt (d i p) : (loadDealt (G := G) d i p).Calls ofDealer 0 := .ite (.map (zero_groupOf _)) trivial
theorem zero_verdict (o s) : (verdict (G := G) o s).Calls ofDealer 0 := by
  unfold verdict; split
  · exact zero_bind (zero_H _) fun _ => zero_bind (Prog.Calls.accepts (k := 0) zero_fips ..) fun _ => trivial
  · trivial
theorem zero_answer {c : Ora G.r G.κ → Bool} (hc : ∀ z, c z → ofDealer z) (ek) {loader} (hl : ∀ d i p, (loader d i p).Calls c 0)
    (x : Req G) (s) : (answer ek (fun _ => pure none) loader x s).Calls c 0 := by
  cases x <;> rw [answer]
  · exact .ite trivial trivial
  · split <;> [exact .ite (.map (hl ..)) trivial; trivial]
  all_goals refine .of_le hc ?_; split <;> [skip; trivial]
  · refine .ite (fun _ => zero_bind (p := commit _ _) ?_ fun _ => trivial) trivial
    unfold commit
    refine zero_bind ?_ fun _ => zero_bind ?_ fun _ => zero_bind ?_ fun _ => zero_bind (zero_each fun _ => .map ?_) fun _ =>
      zero_bind (zero_each fun _ => ?_) fun _ => trivial <;> exact zero_H _
  · exact .ite (.map (.ite (zero_bind (Prog.Calls.digest (k := 0) zero_fips ..) fun _ => zero_bind (zero_H _) fun _ => trivial) trivial)) trivial
  · refine .map (zero_bind (zero_each fun _ => zero_H _) fun _ => .ite (zero_bind (zero_each fun _ => zero_each fun _ => zero_H _) fun _ =>
      zero_bind (zero_each fun _ => ?_) fun _ => zero_bind (zero_H _) fun _ => zero_bind (zero_each fun _ => .map (zero_H _)) fun _ =>
        zero_bind (zero_H _) fun _ => trivial) trivial)
    exact zero_bind (zero_each fun _ => .map (zero_fips _)) fun _ => zero_bind (zero_each fun _ => .map (zero_fips _)) fun _ => trivial
  · refine .map (.ite (.map (zero_each fun k => ?_)) trivial)
    split
    · exact .ite (.map (zero_bind (zero_each fun _ => .ite trivial (.map (zero_H _))) fun _ => trivial)) trivial
    · trivial

variable {c : Ora G.r G.κ → Bool} (hc : ∀ z, c z → ofDealer z) {loader : Loader G} (hl : ∀ s d i p, (loader s d i p).Calls c 0)
include hc hl
/-- Routes of honest code that agree off the marked points give one run. -/
theorem playG_quiet {ora ora' : (z : Ora G.r G.κ) → Prog Q R z.Ans} (e : ∀ z, c z = false → ora z = ora' z) (adv dealer A) :
    playG ora adv dealer loader A = playG ora' adv dealer loader A := by
  unfold playG
  congr 1
  · funext x s
    rcases x with z | x
    · rfl
    · cases x with
      | deal ek => rfl
      | _ => simp only [hostG, via_quiet (zero_answer hc _ (hl _) ..) e]
  · funext o s; exact via_quiet (.of_le hc (zero_verdict ..)) e
/-- The step on hidden names, for the games of the dealer. -/
theorem hide_playG {N H X O : Type} {Y : X → Type} {VO : O → Type} [Fintype N] [Nonempty N] [Fintype H] [∀ x, Countable (Y x)]
    (ν : (x : X) → PMF (Y x)) (νO : (z : O) → PMF (VO z)) {ora adv : (z : Ora G.r G.κ) → Prog (Ask N H X O) (Ask.Ans Y VO) z.Ans} {dealer}
    (ho : ∀ z, Law.Calls Ask.isPub (ora z) (c z).toNat) (ha : ∀ z, Law.Plain Ask.isOpen (adv z) 1)
    (hd : ∀ ek, Law.Calls Ask.isPub (dealer ek) (effort G.r)) {A : Adversary G} {v : Gains} {M : ℕ}
    (hv : v.Bounds isOra A) (hs : Sends isOra A M) : let μ : ℝ := Fintype.card H / Fintype.card N
    let p := playG ora adv dealer loader A
    Near (world ν νO false p) (world ν νO true p) (v.hideX 1 (mine G M) μ)
      (v.hideE 1 (mine G M) μ + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  have zero {γ : Type} {p : G.Code γ} (h : p.Calls c 0) : Law.Calls Ask.isPub (p.via ora) (effort G.r) :=
    Law.calls_mono (calls_via (k := 1) h.law fun z => by rw [one_mul]; exact ho z) (Nat.zero_le _)
  have : Nonempty ((G.Party → Dig) × State G) := ⟨0, .start⟩
  refine hide ν νO _ _ _ isOra (fun x t m => ?_) (fun _ _ => trivial) (fun x t m => ?_)
    (fun _ _ => zero (.of_le hc (zero_verdict ..))) hv hs
  · rcases x with z | x
    · exact ⟨_, rfl, ha z⟩
    · cases m
  · rcases x with z | x
    · exact absurd rfl m
    · cases x with
      | deal ek => exact calls_ite trivial (calls_map _ (hd _))
      | _ => exact calls_map _ (zero (zero_answer hc _ (hl _) ..))
end AllLive.Proof
