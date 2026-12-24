import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Witness.Model.Run
import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace Wit

def outHeld (σ : St) (o : Out ℕ Z) : Bool :=
  σ.procs.any fun x => hasB x fun y => match y with
    | .holds o' => decide (o' = o)
    | _ => false

theorem outHeld_sound {σ : St} {o : Out ℕ Z} (h : outHeld σ o = true) : σ.Had (.holds o) := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, e⟩ := hasB_sound h
  cases y <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at e
  exact ⟨x, hx, e ▸ hy⟩

def twoKeys (σ : St) (o o' : Out ℕ Z) : Bool :=
  outHeld σ o && outHeld σ o' && decide (o.sid.origin = o'.sid.origin) &&
    o.body.key.any fun y => o'.body.key.any fun y' => decide (y ≠ y')

theorem not_oneKey {σ τ : St} (hm : ∀ y, σ.Had y → τ.Had y) {o o' : Out ℕ Z} (h : twoKeys σ o o' = true) :
    ¬ ctx.OneKey τ := by
  simp only [twoKeys, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, y, hy, y', hy', hne⟩ := h
  exact fun hK => hne ((hK bitsOk).2 o o' y y' (hm _ (outHeld_sound h1)) (hm _ (outHeld_sound h2)) h3 hy hy')

def keygenStart : List (St → List Ac) := keygenDeal ++ keygenKing

def keygenAcked : List (St → List Ac) := keygenStart ++ giving (fun _ => keygenSid) 4

def fourAcks (r : ℕ) : ℕ × ℕ × Share Z := (4, r, [(0, 0), (0, 0), (0, 0)])

def fixAndStart (e : St → Acks Z) : List (St → List Ac) :=
  deciding (fun _ => keygenSid) .fix (fun σ => .fix keygenSid (e σ)) ++ [fun _ => [ar 0 (.toKings keygenSid .coms)]]

theorem not_of_three {σ : St} (hJ : σ.Joined keygenSid) {js : List ℕ} (hs : positionSet 4 js = true) (hl : js.length = 3)
    (h : ∀ j ∈ js, ctx.Knows Faults.none σ (.share keygenSid j)) :
    ¬ ctx.SharesTotal Faults.none σ ∧ ¬ ctx.KeyHidden Faults.none σ :=
  ⟨fun hT => absurd (hT keygenSid js hJ (by decide) hs h) (by rw [hl]; decide),
    fun hK => (hK keygenSid rfl hJ).1 (.valOfShares hJ (by decide) hs (by rw [hl]; decide) h)⟩

def fixesPass (σ : St) (p : Acks Z → Bool) : Bool :=
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .held (.fix _ acks) => p acks
    | _ => true

theorem fixesPass_sound {σ : St} {p : Acks Z → Bool} (h : fixesPass σ p = true) {s : Sd} {acks : Acks Z}
    (hf : σ.Had (.held (.fix s acks))) : p acks = true := by
  obtain ⟨x, hx, hy⟩ := hf
  exact List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hy

def startedB (σ : St) (js : List ℕ) : Bool :=
  σ.procs.any fun x => hasB x fun y => match y with
    | .used s .coms _ pub => decide (s = keygenSid) && js.all fun j => decide (j ∈ unacked keygenSid (pub.acks.getD []))
    | _ => false

theorem startedB_sound {σ : St} {js : List ℕ} (h : startedB σ js = true) :
    ∀ j ∈ js, ctx.Knows Faults.none σ (.share keygenSid j) := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, e⟩ := hasB_sound h
  split at e
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at e
    obtain ⟨rfl, e⟩ := e
    exact fun j hj => .shareOpened ⟨x, hx, hy⟩ (e j hj)
  · cases e

end Wit

end Gyre.Async
