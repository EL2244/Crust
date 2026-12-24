import Freshet.Statement.Core
import ShortLived.Main
import Common.Tools.Calls
/-! # The reductions' counts, and the bound from the reduction's inequality

The reductions make at most five calls of `H` for each slot beside the adversary's own: three when a slot is shown and two
when it is bound. So the bound of `ShortLived` applies with `q + 5 cap` calls and one signature, which is `shortBound`. -/
noncomputable section
namespace Freshet.Core.Counts
open Common ShortLived Classical Finset Function

variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path the program makes at most `n` calls that `o` marks, and its result meets `B` with the count that is left. -/
def Within (o : Q → Bool) (B : α → ℕ → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, n => B a n
  | .draw _ k, n => ∀ b, Within o B (k b) n
  | .ask x k, n => (o x).toNat ≤ n ∧ ∀ r, Within o B (k r) (n - (o x).toNat)

theorem within_bind {o : Q → Bool} {B : α → ℕ → Prop} {p : Prog Q R α} {k : α → Prog Q R β} {c n : ℕ}
    (hp : Within o B p n) (hk : ∀ a m, B a m → (k a).Calls o (c + m)) : (p.bind k).Calls o (c + n) := by
  induction p generalizing n with
  | ret a => exact hk a n hp
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih =>
    refine ⟨hp.1.trans (Nat.le_add_left _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [Nat.add_sub_assoc hp.1]

/-- A host that, from states of an invariant, answers a call that `o` marks by at most one marked call below and another
by none, beside what its potential `φ` pays, serves a program with `m` marked calls by at most `m + φ s` calls below. -/
theorem serve_calls {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (φ : σ → ℕ)
    (Inv : σ → Prop) (hh : ∀ x s, Inv s → Within o' (fun r m => φ r.2 ≤ m ∧ Inv r.2) (h x s) ((o x).toNat + φ s))
    (p : Prog Q R α) {m : ℕ} (hp : p.Calls o m) {s : σ} (hs : Inv s) : (p.serve h s).Calls o' (m + φ s) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b) hs
  | ask x f ih =>
    have e : m + φ s = (m - (o x).toNat) + ((o x).toNat + φ s) := by have := hp.1; omega
    rw [e]
    exact within_bind (hh x s hs) fun r c ⟨h1, h2⟩ =>
      (ih r.1 (hp.2 r.1) h2).mono (by omega)
end Freshet.Core.Counts

namespace Freshet.Core.Counts
open Common ShortLived Classical Finset Function
variable {Q α β : Type} {R : Q → Type}

/-- The count that is left pays `f` of the result, which meets `P`. -/
def Budget (f : α → ℕ) (P : α → Prop) : α → ℕ → Prop := fun a m => f a ≤ m ∧ P a

theorem within_budget_mono {o : Q → Bool} {f : α → ℕ} {P : α → Prop} {p : Prog Q R α} {n n' : ℕ}
    (h : Within o (Budget f P) p n) (hn : n ≤ n') : Within o (Budget f P) p n' := by
  induction p generalizing n n' with
  | ret a => exact ⟨h.1.trans hn, h.2⟩
  | draw l k ih => exact fun b => ih b (h b) hn
  | ask x k ih => exact ⟨h.1.trans hn, fun r => ih r (h.2 r) (by omega)⟩
theorem within_bind' {o : Q → Bool} {B : β → ℕ → Prop} {B' : α → ℕ → Prop} {p : Prog Q R α} {k : α → Prog Q R β}
    {n : ℕ} (hp : Within o B' p n) (hk : ∀ a m, B' a m → Within o B (k a) m) : Within o B (p >>= k) n := by
  show Within o B (p.bind k) n
  induction p generalizing n with
  | ret a => exact hk a n hp
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem within_pure {o : Q → Bool} {B : α → ℕ → Prop} {a : α} {n : ℕ} (h : B a n) :
    Within o B (pure a : Prog Q R α) n := h
theorem within_call_seq_free {o : Q → Bool} {B : α → ℕ → Prop} {x : Q} {k : R x → Prog Q R α} (hx : o x = false)
    {n : ℕ} (h : ∀ r, Within o B (k r) n) : Within o B (call x >>= k) n :=
  ⟨by simp [hx], fun r => by simp only [hx, Bool.toNat_false, Nat.sub_zero]; exact h r⟩
theorem within_call_seq_one {o : Q → Bool} {B : α → ℕ → Prop} {x : Q} {k : R x → Prog Q R α} (hx : o x = true)
    {n : ℕ} (h : ∀ r, Within o B (k r) n) : Within o B (call x >>= k) (n + 1) :=
  ⟨by simp [hx], fun r => by simp only [hx, Bool.toNat_true, Nat.add_sub_cancel]; exact h r⟩
theorem within_sample_seq {o : Q → Bool} {B : α → ℕ → Prop} {l : PMF β} {k : β → Prog Q R α} {n : ℕ}
    (h : ∀ b, Within o B (k b) n) : Within o B (sample l >>= k) n := fun b => h b
theorem within_map {o : Q → Bool} {B : β → ℕ → Prop} {p : Prog Q R α} {g : α → β} {n : ℕ}
    (h : Within o (fun a m => B (g a) m) p n) : Within o B (g <$> p) n := by
  rw [← bind_pure_comp]; exact within_bind' h fun a m hb => hb

/-! ## The potential of the reductions' state -/
variable {S : Signer}
/-- What a slot may still cost: five calls before it is shown, two while it waits for its binding, none after. -/
def slotCost : Option SimSlot → ℕ
  | none => 5
  | some e => if e.bound.isNone then 2 else 0
/-- The potential: what the slots below `cap` may still cost. -/
def pot (S : Signer) (st : Sim) : ℕ := ∑ k ∈ range S.cap, slotCost (st.slots k)
/-- Only slots below `cap` are shown. -/
def Inv (S : Signer) (st : Sim) : Prop := ∀ k, (st.slots k).isSome → k < S.cap

theorem pot_slots {st st' : Sim} (h : st'.slots = st.slots) : pot S st' = pot S st := by simp [pot, h]
theorem inv_slots {st st' : Sim} (h : st'.slots = st.slots) : Inv S st' ↔ Inv S st := by simp [Inv, h]

theorem pot_update {st : Sim} {k : ℕ} (hk : k < S.cap) (e : Option SimSlot) :
    pot S { st with slots := update st.slots k e } + slotCost (st.slots k) = pot S st + slotCost e := by
  unfold pot
  have hm : k ∈ range S.cap := mem_range.2 hk
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  simp only [update_self]
  have : ∑ x ∈ (range S.cap).erase k, slotCost (update st.slots k e x) =
      ∑ x ∈ (range S.cap).erase k, slotCost (st.slots x) :=
    Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; ring
end Freshet.Core.Counts

namespace Freshet.Core.Counts
open Common ShortLived Classical Finset Function
variable {S : Signer}

theorem within_weaken {Q α : Type} {R : Q → Type} {o : Q → Bool} {B B' : α → ℕ → Prop} {p : Prog Q R α} {n : ℕ}
    (h : Within o B p n) (hB : ∀ a m, B a m → B' a m) : Within o B' p n := by
  induction p generalizing n with
  | ret a => exact hB a n h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- The adversary's view of `H` makes at most one call below and changes no slot. -/
theorem lookBelow_within (st : Sim) (x : Bytes) (n : ℕ) :
    Within ShortLived.Move.isHash (fun r m => n ≤ m ∧ r.2.slots = st.slots ∧ r.2.t = st.t)
      (lookBelow (S := S) st x) (n + 1) := by
  unfold lookBelow
  split
  · exact within_pure ⟨Nat.le_succ n, rfl, rfl⟩
  · split
    · split
      · exact within_pure ⟨Nat.le_succ n, rfl, rfl⟩
      · exact within_sample_seq fun v => within_pure ⟨Nat.le_succ n, rfl, rfl⟩
    · exact within_map (within_call_seq_one rfl fun r => within_pure ⟨le_rfl, rfl, rfl⟩)

theorem pot_update_none {st : Sim} {k : ℕ} (hk : k < S.cap) (hs : st.slots k = none) (e : SimSlot)
    (he : e.bound = none) : pot S { st with slots := update st.slots k (some e) } + 3 = pot S st := by
  have := pot_update (S := S) (st := st) hk (some e)
  simp only [hs, slotCost, he, Option.isNone_none, if_true] at this
  omega
theorem pot_update_bound {st : Sim} {k : ℕ} (hk : k < S.cap) {e : SimSlot} (hs : st.slots k = some e)
    (he : e.bound = none) (e' : SimSlot) (he' : e'.bound.isSome) :
    pot S { st with slots := update st.slots k (some e') } + 2 = pot S st := by
  have := pot_update (S := S) (st := st) hk (some e')
  have h' : e'.bound.isNone = false := by simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using he'
  simp only [hs, slotCost, he, Option.isNone_none, if_true, h', Bool.false_eq_true, if_false] at this
  omega
theorem pot_update_same {st : Sim} {k : ℕ} (hk : k < S.cap) {e : SimSlot} (hs : st.slots k = some e)
    (e' : SimSlot) (he : e'.bound = e.bound) : pot S { st with slots := update st.slots k (some e') } = pot S st := by
  have := pot_update (S := S) (st := st) hk (some e')
  simp only [hs, slotCost, he] at this
  omega
theorem inv_update {st : Sim} (hst : Inv S st) {k : ℕ} (hk : k < S.cap) (e : Option SimSlot) :
    Inv S { st with slots := update st.slots k e } := fun i hi => by
  by_cases h : i = k
  · subst h; exact hk
  · exact hst i (by simpa [update_of_ne h] using hi)
end Freshet.Core.Counts

namespace Freshet.Core.Counts
open Common ShortLived Classical Finset Function
variable {S : Signer}
theorem pot_bound_any {st : Sim} {k : ℕ} (hk : k < S.cap) {e : SimSlot} (hs : st.slots k = some e)
    (he : e.bound = none) (e' : SimSlot) (he' : e'.bound.isSome) (st' : Sim) (h : st'.slots = update st.slots k (some e')) :
    pot S st' + 2 = pot S st := by
  rw [← pot_update_bound (S := S) hk hs he e' he']; congr 1; exact pot_slots h
theorem pot_same_any {st : Sim} {k : ℕ} (hk : k < S.cap) {e : SimSlot} (hs : st.slots k = some e)
    (e' : SimSlot) (he : e'.bound = e.bound) (st' : Sim) (h : st'.slots = update st.slots k (some e')) :
    pot S st' = pot S st := by
  rw [← pot_update_same (S := S) hk hs e' he]; exact pot_slots h
end Freshet.Core.Counts

namespace Freshet.Core.Counts
open Common ShortLived Classical Finset Function
variable {S : Signer}

/-- Each answer of the reductions' host pays its calls below from the adversary's call of `H` and the potential. -/
theorem simHost_within (a : Rho × Mat) (o₀ : S.Off) (guess : Option ℕ) (x : Move S.X S.Off) (st : Sim) (hst : Inv S st) :
    Within ShortLived.Move.isHash (Budget (fun r => pot S r.2) (fun r => Inv S r.2)) (simHost a o₀ guess x st)
      ((Move.isHash x).toNat + pot S st) := by
  cases x with
  | hash y =>
    show Within _ _ (lookBelow st y) (1 + pot S st)
    rw [Nat.add_comm]
    exact within_weaken (lookBelow_within st y (pot S st)) fun r m ⟨h1, h2, _⟩ =>
      ⟨(le_of_eq (pot_slots h2)).trans h1, (inv_slots h2).2 hst⟩
  | key r o =>
    simp only [simHost, Move.isHash, Bool.toNat_false, Nat.zero_add]
    refine within_call_seq_free rfl fun rep => within_pure ?_
    cases rep <;> exact ⟨le_rfl, hst⟩
  | «show» k g =>
    simp only [simHost, Move.isHash, Bool.toNat_false, Nat.zero_add]
    split
    · exact within_pure ⟨le_rfl, hst⟩
    · rename_i t _
      split
      · exact within_pure ⟨le_rfl, hst⟩
      · rename_i hk
        have hk' : k < S.cap := by push_neg at hk; exact hk.2
        have hs : st.slots k = none := by
          push_neg at hk; exact Option.not_isSome_iff_eq_none.1 (by simpa using hk.1)
        split
        · refine within_sample_seq fun u => within_pure ⟨?_, inv_update hst hk' _⟩
          have := pot_update_none (S := S) hk' hs ⟨none, [], 0, none, false⟩ rfl
          dsimp only; omega
        · rename_i k' _
          refine within_sample_seq fun d => within_call_seq_free rfl fun rep => ?_
          split
          · have e0 := pot_update_none (S := S) hk' hs ⟨none, [], 0, none, false⟩ rfl
            rw [show pot S st = ((pot S st - 3) + 1 + 1) + 1 by omega]
            refine within_call_seq_one rfl fun h0 => within_call_seq_one rfl fun hD =>
              within_call_seq_one rfl fun v => within_pure ⟨?_, inv_update hst hk' _⟩
            have := pot_update_none (S := S) hk' hs
              ⟨some k', [take 64 h0 ++ ([1] ++ List.ofFn d),
                take 64 hD ++ w1Encode (S.point o₀ (by assumption))], v, none, false⟩ rfl
            dsimp only; omega
          · exact within_pure ⟨le_rfl, hst⟩
  | bind k msg w1 =>
    simp only [simHost, Move.isHash, Bool.toNat_false, Nat.zero_add]
    rcases ht : st.t with _ | t
    · exact within_pure ⟨le_rfl, hst⟩
    rcases hs : st.slots k with _ | e
    · exact within_pure ⟨le_rfl, hst⟩
    simp only []
    rcases hb : e.bound with _ | bb
    · have hk' : k < S.cap := hst k (by simp [hs])
      have e0 := pot_update_bound (S := S) hk' hs hb { e with bound := some (msg, default) } (by simp)
      refine within_sample_seq fun salt => ?_
      rw [show pot S st = (pot S st - 1) + 1 by omega]
      refine within_bind' (lookBelow_within st _ (pot S st - 1)) fun r m ⟨hm, hs1, ht1⟩ => ?_
      obtain ⟨h0, st1⟩ := r
      have hm' : m = (m - 1) + 1 := by omega
      rw [hm']
      refine within_bind' (lookBelow_within st1 _ (m - 1)) fun r' m' ⟨hm2, hs2, ht2⟩ => ?_
      obtain ⟨hX, st2⟩ := r'
      have hs2' : st2.slots = st.slots := hs2.trans hs1
      have e2 : pot S st2 = pot S st := pot_slots hs2'
      refine within_pure ⟨?_, ?_⟩
      · dsimp only
        split
        all_goals
          refine Nat.le_of_add_le_add_right (b := 2) ((le_of_eq (pot_bound_any (S := S) (st := st2) hk' (e := e)
            (by rw [hs2', hs]) hb { e with bound := some (msg, salt) } (by simp) _ (by rfl))).trans ?_)
          omega
      · dsimp only
        split <;> exact inv_update ((inv_slots hs2').2 hst) hk' _
    · exact within_pure ⟨le_rfl, hst⟩
  | answer k =>
    simp only [simHost, Move.isHash, Bool.toNat_false, Nat.zero_add]
    rcases hs : st.slots k with _ | e
    · exact within_pure ⟨le_rfl, hst⟩
    have hk' : k < S.cap := hst k (by simp [hs])
    simp only []
    split
    · rcases hi : e.inShort with _ | k'
      · exact within_pure ⟨le_rfl, hst⟩
      · simp only []
        refine within_call_seq_free rfl fun rep => within_pure ?_
        cases rep
        · exact ⟨le_rfl, hst⟩
        · refine ⟨?_, inv_update hst hk' _⟩
          dsimp only
          exact (le_of_eq (pot_same_any (S := S) hk' hs { e with inShort := some k', answered := true } rfl _ (by rfl))).trans
            (by omega)
    · exact within_pure ⟨le_rfl, hst⟩
end Freshet.Core.Counts

namespace Freshet.Core.Counts
open Common ShortLived Classical Finset Function
variable {S : Signer}

theorem pot_start : pot S ⟨fun _ => none, fun _ => none, none, fun _ => none, false⟩ = 5 * S.cap := by
  simp [pot, slotCost, Finset.sum_const, Finset.card_range, mul_comm]

/-- **The reductions' calls.** With an adversary that makes at most `q` calls of `H`, each reduction makes at most
`q + 5 cap`. -/
theorem embedWith_calls (o₀ : S.Off) (guess : Option ℕ) (𝒜 : Adversary S) {q : ℕ}
    (hq : ∀ a, (𝒜 a).Calls Move.isHash q) (a : Rho × Mat) :
    (embedWith o₀ guess 𝒜 a).Calls ShortLived.Move.isHash (q + 5 * S.cap) := by
  have h := serve_calls (pot S) (Inv S) (fun x st hst => simHost_within a o₀ guess x st hst) (𝒜 a) (hq a)
    (s := ⟨fun _ => none, fun _ => none, none, fun _ => none, false⟩) (fun k hk => by simp at hk)
  rw [pot_start] at h
  have := Prog.Calls.bind h (f := fun r => (pure (if r.2.stopped then ([], []) else
    (formatted r.1.2.1 r.1.1, [r.1.2.2])) : Prog (ShortLived.Move S.X S.Off) ShortLived.Move.Reply (Bytes × List Sig)))
    (b := 0) fun _ => Prog.Calls.pure _ _
  simpa [embedWith] using this

/-- The reductions output at most one signature. -/
theorem embedWith_leaves (o₀ : S.Off) (guess : Option ℕ) (𝒜 : Adversary S) (a : Rho × Mat) :
    Leaves (fun r => r.2.length ≤ 1) (embedWith o₀ guess 𝒜 a) :=
  Steps.leaves_seq' _ fun r => by
    show (if r.2.stopped then (([] : Bytes), ([] : List Sig)) else (formatted r.1.2.1 r.1.1, [r.1.2.2])).2.length ≤ 1
    split <;> simp

/-- The bound of `ShortLived` for a reduction, in the form `shortBound`. -/
theorem short_le (W : Widths) (eS μ : ℝ) (fit : S.Fit W eS μ) (o₀ : S.Off) (guess : Option ℕ) (𝒜 : Adversary S)
    {q : ℕ} (hq : ∀ a, (𝒜 a).Calls Move.isHash q) :
    ShortLived.chance S (embedWith o₀ guess 𝒜) ≤ shortBound S W eS μ q (embedWith o₀ guess 𝒜) := by
  have := ShortLived.bound S W eS μ fit (embedWith o₀ guess 𝒜) (q + 5 * S.cap) 1 (embedWith_calls o₀ guess 𝒜 hq)
    (embedWith_leaves o₀ guess 𝒜)
  refine this.trans (le_of_eq ?_)
  unfold shortBound; push_cast; ring
end Freshet.Core.Counts
