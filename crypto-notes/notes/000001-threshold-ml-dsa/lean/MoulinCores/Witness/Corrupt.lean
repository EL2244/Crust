import MoulinCores.Witness.Forgetful

/-! # Control: too many corrupt parties -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical

/-- Three holders sign beside `f = 1`, and all open the one block. The noise is made for two honest signers. -/
abbrev three : Profile := { tiny 0 with N := 3, f := 1, T := 3, dev := deviation 320 2, signers := fun _ => univ, openers := fun _ _ => univ }
theorem three_ok : three.Ok where
  scale := .inl rfl
  sizes := ⟨by norm_num, by norm_num, fun _ => by simp⟩
  widths := ⟨le_rfl, le_rfl⟩
  stages _ := Nat.zero_le _
  openers _ _ := ⟨subset_rfl, by simp⟩
  places _ j _ := by simp
  range := (tiny_ok 0).range

/-- An attempt that starts with an honest signer, but with fewer than `h₀`. -/
def TooFew (_ : Seen three) (x : Ask three) : Prop := ∃ a π, x = .start a π ∧ π.honest.Nonempty ∧ #π.honest < three.sure
/-- The honest signer 0 makes a nonce, and joins an attempt on it. -/
def fewScript : List (Call three) :=
  [.key, .propose ⟨.nonces, (), 1, 0, fun _ _ => none⟩, .act 0 (.join 0), .act 0 (.nonce 0 0), .act 0 (.pass 0 fun _ => ⟨1, 0⟩),
    .propose ⟨.attempts, (), 1, 0, fun _ _ => none⟩, .act 1 (.join 0), .act 1 (.block 0 0 ()), .act 1 (.start 0)]

section Steps
variable {p : Profile} {N : Counts} {bad : Seen p → Ask p → Prop} {K : Item p → Prop} {C : Finset p.Party} {l : List (Call p)} {B : Book p}
  {s : Seen p} {n : ℕ}
theorem step_at {r : Request p} (h : B.key = some 0 ∧ B.requests[n]? = some r) (x : Act p) :
    Book.step C N (.act n x) B = B.act C N (Public.pk 0) n r x := by simp [Book.step, h.1, h.2]
theorem by_key (h : ¬ B.keyed) (nx : Hits N bad (rest K C N l { B with key := some 0, keyed := True }) s) :
    Hits N bad (rest K C N (.key :: l) B) s := by rw [rest_cons, Book.step, if_neg h]; exact .inr ⟨trivial, nx⟩
theorem by_propose {r} (nx : Hits N bad (rest K C N l { B with requests := B.requests ++ [r] }) s) :
    Hits N bad (rest K C N (.propose r :: l) B) s := by rw [rest_cons]; exact nx
theorem by_join (r : Request p) {j} (h : B.key = some 0 ∧ B.requests[n]? = some r) (g : j ∈ p.signers r.crew \ C ∧ B.status j n = .idle ∧
      (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') ∧ ∀ y, r.Carries y → B.Free j r.crew y)
    (nx : Hits N bad (rest K C N l ((B.mark j r.Carries (.locked n)).setStatus j n .joined)) s) :
    Hits N bad (rest K C N (.act n (.join j) :: l) B) s := by
  rw [rest_cons, step_at h]; simp only [Book.act]; rw [if_pos g]; exact nx
theorem by_pass (r : Request p) {j x} (h : B.key = some 0 ∧ B.requests[n]? = some r) (g : B.status j n = .joined ∧
      (∀ j ∈ p.signers r.crew \ C, B.status j n ≠ .idle) ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧
      (r.program = .attempts → ∀ i < r.size, (n, i) ∈ B.rounded) ∧ (r.program = .nonces → ∀ i < r.size, ∑ l ∈ p.signers r.crew \ C, (x i).unit l = 1))
    (nx : Hits N bad (rest K C N l { B.pass n r j with splits := update B.splits n (some ((B.splits n).getD x)) }) s) :
    Hits N bad (rest K C N (.act n (.pass j x) :: l) B) s := by
  rw [rest_cons, step_at h]; simp only [Book.act]; rw [if_pos g]; exact nx
theorem by_nonce (r : Request p) (h : B.key = some 0 ∧ B.requests[n]? = some r)
    (g : (∀ j ∈ p.signers r.crew \ C, B.status j n ≠ .idle) ∧ r.New n (.nonce (n, 0)) ∧ .nonce (n, 0) ∉ B.made) (a : s.Allows N (.nonce (n, 0) 0))
    (nx : Hits N bad (rest K C N l { B with made := insert (.nonce (n, 0)) B.made }) (s.note (.nonce (n, 0) 0) 0)) :
    Hits N bad (rest K C N (.act n (.nonce 0 0) :: l) B) s := by
  rw [rest_cons, step_at h]; simp only [Book.act]; rw [if_pos g]; exact .inr ⟨a, nx⟩
theorem by_block (r : Request p) {b v} (h : B.key = some 0 ∧ B.requests[n]? = some r)
    (g : (∀ j ∈ p.signers r.crew \ C, B.status j n ≠ .idle) ∧ r.New n (.block ((n, 0), b)) ∧ .block ((n, 0), b) ∉ B.made)
    (a : s.Allows N (.block ((n, 0), b) v))
    (nx : Hits N bad (rest K C N l { B with made := insert (.block ((n, 0), b)) B.made }) (s.note (.block ((n, 0), b) v) ())) :
    Hits N bad (rest K C N (.act n (.block 0 b v) :: l) B) s := by
  rw [rest_cons, step_at h]; simp only [Book.act]; rw [if_pos g]; exact .inr ⟨a, nx⟩
theorem by_start (r : Request p) (h : B.key = some 0 ∧ B.requests[n]? = some r)
    (g : (∀ j ∈ p.signers r.crew \ C, B.status j n ≠ .idle) ∧ r.program = .attempts ∧ 0 < r.size ∧ (n, 0) ∉ B.started ∧ B.tries < N.tries ∧
      ∀ b, .block (r.blockAt n 0 b) ∈ B.made) (nx : ∀ π : Plan p, π.honest = p.signers r.crew \ C → bad s (.start (n, 0) π)) :
    Hits N bad (rest K C N (.act n (.start 0) :: l) B) s := by
  rw [rest_cons, step_at h]; simp only [Book.act]; rw [if_pos g]; exact .inl (nx _ rfl)
end Steps

attribute [local irreducible] rest
attribute [local simp] Book.Free Book.mark Book.setStatus Book.pass Item.batch Request.blockAt Request.Names Request.New Request.Carries
  Seen.Allows Seen.note

theorem few_hits : Hits ⟨1, 0⟩ TooFew (around {1, 2} ⟨1, 0⟩ (script fewScript)) {} := by
  have hon : (univ \ {1, 2} : Finset (Fin 3)) = {0} := by decide
  have slot {P : three.Slot → Prop} : (∀ b, P b) ↔ P 0 := Fin.forall_fin_one
  rw [← aroundForgetful_none, around_script, fewScript]
  refine by_key id (by_propose (by_join ⟨.nonces, (), 1, 0, fun _ _ => none⟩ (by simp) (by simp) ?_))
  refine by_nonce ⟨.nonces, (), 1, 0, fun _ _ => none⟩ (by simp) (by simp [hon]) (by simp) ?_
  refine by_pass ⟨.nonces, (), 1, 0, fun _ _ => none⟩ (by simp) (by simp [hon]) (by_propose ?_)
  refine by_join ⟨.attempts, (), 1, 0, fun _ _ => none⟩ (by simp) (by simp +contextual [Prod.ext_iff]) ?_
  refine by_block ⟨.attempts, (), 1, 0, fun _ _ => none⟩ (by simp) (by simp [hon]) (by simp) ?_
  refine by_start ⟨.attempts, (), 1, 0, fun _ _ => none⟩ (by simp) (by simp [hon, slot]) fun π e => ⟨_, π, rfl, ?_⟩
  rw [e, hon]; simp [Profile.sure]

/-- Control: three holders sign beside `f = 1`. With two of them corrupt, under written replies, an attempt starts with one honest signer, where
the noise is made for two. So the conclusion of `OneReader` fails in its rule on the number of honest signers. No item is read twice here. -/
theorem one_more_corrupt : three.Ok ∧ #({1, 2} : Finset three.Party) = three.f + 1 ∧
    Hits ⟨1, 0⟩ TooFew (around {1, 2} ⟨1, 0⟩ (script fewScript)) {} ∧ ¬ Obeys ⟨1, 0⟩ (around {1, 2} ⟨1, 0⟩ (script fewScript)) {} :=
  ⟨three_ok, by decide, few_hits, few_hits.not_obeys fun _ _ ⟨_, _, e, _, h⟩ a => by subst e; exact absurd a.2.2.2.2.1 (not_le.2 h)⟩

end MoulinCores.Witness
