import MoulinCores.Witness.Tiny
import Common.Tools.Prog

/-! # Signers that forget a mark, and scripts that run them -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α β : Type}

/-- The two acts in which a signer marks an item spent. -/
def spends : Call p → Bool | .act _ (.open ..) | .act _ (.release ..) => true | _ => false
/-- The spent items of the kind `K` are free again. -/
def unspend (K : Item p → Prop) (B : Book p) : Book p :=
  { B with held := fun j y => if K y ∧ B.held j y = some .spent then some .free else B.held j y }
/-- The code of the signers, changed so that an item of the kind `K` does not keep the mark *spent*. -/
def forgetful (K : Item p → Prop) (C : Finset p.Party) (N : Counts) :
    (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => (fun r => (r.1, if spends x then unspend K r.2 else r.2)) <$> Book.step C N x B
/-- The adversary with such signers around it. -/
def aroundForgetful (K : Item p → Prop) (C : Finset p.Party) (N : Counts) (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (forgetful K C N) {}
/-- Signers that forget no mark are the true ones. -/
theorem aroundForgetful_none (C : Finset p.Party) (N : Counts) (A : Adversary p α) :
    aroundForgetful (fun _ => False) C N A = around C N A := by
  unfold aroundForgetful around
  congr 1
  funext x B
  cases x with
  | inl x => rfl
  | inr x => simp [forgetful, unspend]

/-- The adversary that makes these calls in order and reads no reply. -/
def script : List (Call p) → Adversary p Unit
  | [] => pure ()
  | x :: l => call (R := Two (fun _ => Out) Call.Reply) (.inr x) >>= fun _ => script l

/-- An answer of the hash on which SampleInBall keeps no byte, so that its challenge is 0. -/
def dull : Out := fun _ => 255
/-- A residue in the middle of the window. -/
def middle : Vec 6 Fq := fun _ => 4000000
/-- Replies of the vault: a key, a low part in the middle of the window, the word that reported values are true, and zeros. -/
def plainReply : (x : Ask p) → x.Reply
  | .key => some 0
  | .low .. => middle
  | .truth .. => True
  | x => x.refuse

/-- Under these answers and replies, the code comes to a call that meets `bad`, and all calls before it are allowed. -/
def Hits (N : Counts) (bad : Seen p → Ask p → Prop) : Code p α → Seen p → Prop
  | .ret _, _ | .draw .., _ => False
  | .ask (.inl _) k, s => Hits N bad (k dull) s
  | .ask (.inr x) k, s => bad s x ∨ s.Allows N x ∧ Hits N bad (k (plainReply x)) (s.note x (plainReply x))

variable {N : Counts} {bad : Seen p → Ask p → Prop}
theorem Hits.not_obeys (hb : ∀ s x, bad s x → ¬ s.Allows N x) {c : Code p α} {s : Seen p} (h : Hits N bad c s) : ¬ Obeys N c s := by
  induction c generalizing s with
  | ret _ => exact h.elim
  | draw _ _ _ => exact h.elim
  | ask x k ih =>
    cases x with
    | inl x => exact fun o => ih _ h (o _)
    | inr x => exact fun o => h.elim (fun b => hb _ _ b o.1) fun h => ih _ h.2 (o.2 _)

theorem hits_hash (x : Bytes) (f : Out → Code p α) (s : Seen p) : Hits N bad (hash x >>= f) s ↔ Hits N bad (f dull) s := Iff.rfl
theorem hits_vault (x : Ask p) (f : x.Reply → Code p α) (s : Seen p) : Hits N bad (vault x >>= f) s ↔
    bad s x ∨ s.Allows N x ∧ Hits N bad (f (plainReply x)) (s.note x (plainReply x)) := Iff.rfl

theorem foldl_still {σ γ : Type} {f : σ → γ → σ} {s : σ} : ∀ l : List γ, (∀ j ∈ l, f s j = s) → l.foldl f s = s
  | [], _ => rfl
  | j :: l, h => by rw [List.foldl_cons, h j (by simp)]; exact foldl_still l fun j hj => h j (by simp [hj])
theorem ball_dull : sampleInBall dull = 0 := by
  funext k
  rw [sampleInBall, foldl_still]
  · rfl
  · intro j hj
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hj)
    have : j = 255 := hi.symm
    subst this
    exact if_neg (by decide)

/-- The rest of a script, from the book `B` on. -/
def rest (K : Item p → Prop) (C : Finset p.Party) (N : Counts) (l : List (Call p)) (B : Book p) : Code p (Unit × Book p) :=
  (script l).serve (forgetful K C N) B
theorem around_script (K : Item p → Prop) (C : Finset p.Party) (l : List (Call p)) :
    aroundForgetful K C N (script l) = rest K C N l {} := rfl
theorem rest_cons (K : Item p → Prop) (C : Finset p.Party) (x : Call p) (l : List (Call p)) (B : Book p) :
    rest K C N (x :: l) B = Book.step C N x B >>= fun r => rest K C N l (if spends x then unspend K r.2 else r.2) := by
  simp [rest, script, forgetful]

/-! ## Requests of size one under the small profile -/
variable {last : ℕ}
def oneAttempt (ν : Name) (c : Option Name) : Request (tiny last) := ⟨.attempts, (), 1, fun _ => ν, fun _ _ => c⟩
def oneNonce : Request (tiny last) := ⟨.nonces, (), 1, 0, fun _ _ => none⟩
def oneKit : Request (tiny last) := ⟨.kits, (), 1, 0, fun _ _ => none⟩
def points : ℕ → Split (tiny last) := fun _ => ⟨1, 0⟩

theorem pass_one (B : Book p) (n : ℕ) (r : Request p) (j : p.Party) (h : r.size = 1) : B.pass n r j =
    let W := r.program = .attempts ∧ ∀ y, r.Names n 0 y → r.New n y ∨ B.held j y = some (.locked n)
    { B.setStatus j n .passed with
      held := update B.held j fun y => if W ∧ r.Names n 0 y then some (.bound (n, 0))
        else if r.New n y ∨ B.held j y = some (.locked n) then some .free else B.held j y
      phase := update B.phase j fun a => if a = (n, 0) ∧ W then some (.ready, { msg := [] }) else B.phase j a } := by
  simp only [Book.pass, h, Nat.lt_one_iff]
  congr 2
  · funext y
    by_cases e : ∃ i, (r.program = .attempts ∧ i = 0 ∧ ∀ y, r.Names n i y → r.New n y ∨ B.held j y = some (.locked n)) ∧ r.Names n i y
    · obtain ⟨⟨a, b, c⟩, d⟩ := e.choose_spec
      rw [dif_pos e, b, if_pos ⟨⟨a, b ▸ c⟩, b ▸ d⟩]
    · rw [dif_neg e]
      exact (if_neg fun g => e ⟨0, ⟨g.1.1, rfl, g.1.2⟩, g.2⟩).symm
  · funext a
    refine if_congr ⟨fun g => ⟨Prod.ext g.1 g.2.2.1, g.2.1, g.2.2.1 ▸ g.2.2.2⟩, fun g => ?_⟩ rfl rfl
    obtain ⟨rfl, g⟩ := g
    exact ⟨rfl, g.1, rfl, g.2⟩

end MoulinCores.Witness
