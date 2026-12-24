import Sylvanite.Witness.PwAccountRuns
/-! Three weakened web servers lose the swap game of Spec/Ind, on a toy OPRF and with any hash function that gives two
names different decoy handles. The adversary tries the names `[0]` and `[1]` before they have records, has the two
accounts hidden in the class of the later steps, and finds the first handle again or not. -/
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Ind Recover
variable {M : Model Bytes H}
attribute [local instance] Renews.shipped

abbrev Plan (M : Model Bytes H) := M.Adv (Swap Λ) Swap.Ans
def all (since : ℕ) : Mode := ⟨since, .univ, .univ, .univ⟩
def go (since n k s : ℕ) (e : Event) : Plan M (Option (Option (Out × List Unit) × Option ℕ)) :=
  Model.call (RG := Swap.Ans (Λ := Λ)) (.obs (.step n (all since) (cfg k, desk, s, e)))
def handle (o : Option (Option (Out × List Unit) × Option ℕ)) : Bytes := ((o.bind (·.1)).map (sent ·.1)).getD []
def pw : Ref := .inr []

/-- `rest` is given the handle that `[0]` showed. -/
noncomputable def plan (rest : Bytes → Plan M Bool) : Plan M Bool :=
  Model.call (RG := Swap.Ans) (.obs (.ask ([], [1]))) >>= fun _ =>
  Model.call (RG := Swap.Ans) (.obs (.ask ([], [2]))) >>= fun _ =>
  go 0 0 0 2 (.named [0]) >>= fun _ => go 0 1 0 3 (.named [1]) >>= fun _ =>
  go 0 0 0 4 (.check pw .seen) >>= fun o => go 0 1 0 5 (.check pw .seen) >>= fun _ =>
  Model.call (RG := Swap.Ans) (.hide (all 6) [0, 1] (Equiv.swap 0 1)) >>= fun _ => rest (handle o)

def differs (h : Bytes) (o : Option (Option (Out × List Unit) × Option ℕ)) : Plan M Bool := pure (decide (handle o ≠ h))
def enrols (k : Plan M Bool) : Plan M Bool := go 6 0 0 6 (.enrol pw) >>= fun _ => go 6 0 0 7 (.answer 6 0 (.ok [])) >>= fun _ => k

def shipped : Begin := begin shape
def plain : Resume := fun _ => resume
theorem weak_shipped : weak shipped plain = clients shape := rfl

open Classical in
noncomputable def windows : Windows Λ := fun n => if n ∈ [0, 1] then some (all 6, [0, 1], Equiv.swap 0 1) else none
def who (b : Bool) : ℕ := if b then 1 else 0
def nameOf (b : Bool) : Bytes := if b then [1] else [0]

variable {f : Bytes → Block} {B : Begin} {Z : Resume} {b : Bool}
theorem routed : route b windows 0 (all 6) = some (who b) := by cases b <;> simp [route, windows, who]

/-- The adversary names the bit, whatever the coins. -/
def Wins (f : Bytes → Block) (B : Begin) (Z : Resume) (A : Plan M Bool) : Prop :=
  ∀ b, ((weak B Z).play (low (M := M) f) (swapped b A)).All (· = b)

variable (hf : ∀ d, dec f d [0] ≠ dec f d [1])
include hf

theorem named_bit {d s t o l} (e : sent o = dec f d (nameOf b)) :
    Goes f B Z b (differs (M := M) (dec f d [0]) (some (some (o, l), none))) s t (· = b) := by
  refine .pure _ ?_
  show decide (sent o ≠ _) = b
  cases b
  exacts [decide_eq_false fun x => x e, decide_eq_true fun x => hf d (x.symm.trans e)]

omit hf in
theorem wins {rest : Bytes → Plan M Bool}
    (hB : ∀ d (x : Acct ℕ), x.name.length = 1 → x.record = none →
      Always (P f) (Sends fun h _ => h = dec f d x.name) ((B (web d [1]) (.check x.name [])).run (on x)))
    (hr : ∀ b (d : Bytes) a c, d.length = 32 → Is (a (who b)) (nameOf b) (log₁ (who b + 2) (who b + 4)) none [] →
      Goes f B Z b (rest (dec f d [0])) windows (a, sh d 6, c) (· = b)) : Wins f B Z (plan rest) := fun b => by
  refine .map ?_
  erw [swapped, wrap_map]
  refine .map (show Goes f B Z b (plan rest) _ (fun _ => {}, {}, _) (· = b) from ?_)
  refine .load fun _ _ => .load fun _ _ => ?_
  refine .step rfl ⟨Nat.zero_le _, rfl⟩ (named_run (by simp) (by decide)) ?_
  rintro ⟨_, x, _⟩ _ _ ⟨i, d, l, rfl⟩
  refine .step rfl ⟨Nat.zero_le _, rfl⟩ (named_run (by simp) (by decide)) ?_
  rintro ⟨_, y, _⟩ _ _ ⟨j, _, rfl, rfl⟩
  have ad {z : Acct ℕ} {k} : leakage.admits (all 0) (cfg 0, desk, k, .check pw .seen) (z.book.shows (all 0)) :=
    ⟨Nat.zero_le _, trivial, nofun, .inl rfl⟩
  refine .step rfl ad (first_run l (by decide) i (hB d x (congrArg _ i.name) i.record)) ?_
  rintro ⟨o, x', _⟩ _ _ ⟨⟨-, e⟩, i', rfl⟩
  refine .step rfl ad (first_run l (by decide) j (hB d y (congrArg _ j.name) j.record)) ?_
  rintro ⟨_, y', _⟩ _ _ ⟨-, j', rfl⟩
  have e : handle (some (some (o, ‹_›), none)) = dec f d [0] := i.name ▸ e
  refine .hide ?_ (e ▸ hr b d _ _ l (by cases b; exacts [i', j']))
  show x'.book.shows _ = y'.book.shows _
  rw [i'.book, j'.book]
  rfl

omit hf in
theorem late {z : Acct ℕ} {p q k s} (hs : 6 ≤ s) (e : z.book = ⟨[], log₃ p q⟩) :
    leakage.admits (all 6) (cfg k, desk, s, .check pw .seen) (z.book.shows (all 6)) := by
  rw [e]; exact ⟨hs, trivial, nofun, .inr nofun⟩

omit hf in
theorem enrolled {d a c k} (l : d.length = 32) (i : Is (a (who b)) (nameOf b) (log₁ (who b + 2) (who b + 4)) none [])
    (hB : ∀ w x y, B (K := ℕ) (St := ℕ) (SK := ℕ) w (.enrol x y) = begin shape w (.enrol x y))
    (hZ : ∀ w y j, Z (K := ℕ) (St := ℕ) (SK := ℕ) w (.ok y) j = resume (.ok y) j)
    (next : ∀ a c (h e : Bytes), h.length = 32 → e.length = num(64 + digestBytes) →
      Is (a (who b)) (nameOf b) (log₃ (who b + 2) (who b + 4)) (some (recOf [1] h e)) [none] →
      Goes f B Z b k windows (a, sh d 8, c) (· = b)) : Goes f B Z b (enrols (M := M) k) windows (a, sh d 6, c) (· = b) := by
  refine .step routed ⟨le_rfl, trivial, .inr (by rw [i.book]; exact nofun)⟩
    (enrol_run l i (hB .. ▸ enrol_none (by rw [i.name]; cases b <;> decide) i.record)) ?_
  rintro ⟨_, x, _⟩ _ _ ⟨j, s, i', rfl⟩
  have u : Function.update a (who b) x (who b) = x := Function.update_self ..
  refine .step routed ⟨by decide, le_rfl⟩ (u ▸ store_run l i' (hZ .. ▸ stores (i'.name ▸ i.name ▸ s) i'.record)) ?_
  rintro ⟨_, y, _⟩ _ _ ⟨h, e, lh, le, i'', rfl⟩
  exact next _ _ h e lh le (by rwa [Function.update_self])

omit hf in
private theorem usual (d) (x : Acct ℕ) (n : x.name.length = 1) (e : x.record = none) :
    Always (P f) (Sends fun h _ => h = dec f d x.name) ((begin shape (web d [1]) (.check x.name [])).run (on x)) :=
  check_none (by rw [n]; decide) e

/-- **One handle for life**: the enrolment shows the handle that the name showed before. -/
theorem life_loses : Wins (M := M) f life plain (plan fun h => go 6 0 0 6 (.enrol pw) >>= differs h) :=
  wins usual fun b d a c l i => .step routed ⟨le_rfl, trivial, .inr (by rw [i.book]; exact nofun)⟩
    (enrol_run (Z := plain) l i (life_enrol i.record)) fun _ _ _ ⟨_, e, _⟩ => named_bit hf (i.name ▸ e)

/-- **The decoy for a retired record**: the key is retired, and the next check shows it. -/
theorem retired_loses : Wins (M := M) f retired plain
    (plan fun h => enrols (go 6 0 1 8 (.check pw .seen) >>= differs h)) :=
  wins (fun d x _ e => retired_check (by decide) (by rw [looked e]; rfl)) fun b d a c l i =>
    enrolled l i (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun a c h e lh le i => .step routed (late (by decide) i.book)
      (check_run l (by simp) i (retired_check (k := [2]) (by decide) (by simp only [on, i.record, if_true, Option.filter, unusable lh le]; rfl)))
      fun _ _ _ ⟨_, e, _⟩ => named_bit hf (i.name ▸ e)

/-- **The retry without the record**: the service answers with an error. -/
theorem retry_loses (y) : Wins (M := M) f shipped retry
    (plan fun h => enrols (go 6 0 0 8 (.check pw .seen) >>= fun _ => go 6 0 0 9 (.answer 6 1 (.error y)) >>= differs h)) :=
  wins usual fun b d a c l i => enrolled l i (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun a c h e lh le i => by
    refine .step routed (late (by decide) i.book)
      (check_run (B := shipped) (Z := retry) (k := 0) l (by simp) i (check_kept (by rw [i.name]; cases b <;> decide) lh le i.record)) ?_
    rintro ⟨_, x, _⟩ _ _ ⟨_, ⟨p, u, v, _, rfl, s⟩, i', rfl⟩
    have w : Function.update a (who b) x (who b) = x := Function.update_self ..
    refine .step routed ⟨show 6 ≤ 9 by decide, le_rfl⟩ (Ψ := fun o => ∃ _ : Job ℕ, sent o.1 = dec f d x.name) (by
      rw [w]; exact error_run (B := shipped) (Z := retry) l i' (retry_error (s.trans (i.name.trans i'.name.symm)))) ?_
    exact fun _ _ _ ⟨_, e⟩ => named_bit hf (e.trans (congrArg _ i'.name))

omit hf in
/-- Such a hash function: its value is all zeros if the input ends in the byte 0, and all ones if not. -/
theorem some_hash : ∃ f, ∀ d, dec f d [0] ≠ dec f d [1] := by
  refine ⟨fun s _ => if s.getLast? = some 0 then 0 else -1, fun d => ?_⟩
  simp only [dec, hashF, frame, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc,
    List.getLast?_concat, if_true]
  decide

end Sylvanite.Pw.Account.Wit
