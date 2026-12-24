import RobustTables.Proof.Ahead.Feigned.Plan

/-! # The terms of Commit: the message of the middle game with the pads of corrupt ends added -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Wires wireBy Gives)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {τ : Type} {h : Hasher τ} {ε : ℝ}

/-- A step of the book reads no table. -/
theorem booked_same (γ γ' : Wires X) (F : Finset p.Party) (x : Call p) (s : Desk X.R × Vault p) (t : τ) :
    lawWith (wireBy h γ) (booked C Q key F x s) t = lawWith (wireBy h γ') (booked C Q key F x s) t := by
  refine ext_mean fun φ => ?_
  rw [booked, mean_lawWith_serve, mean_lawWith_serve]
  refine congrArg (fun k => mean (lawWith k _ _) _) (funext₂ fun z u => ?_)
  rcases z with z | z
  · simp only [under, lawWith_map, lawWith_call]; rfl
  · simp only [under]; split_ifs <;> rfl
/-- The padded terms of Commit on messages. -/
def wired (σ : Setting X.R) (o : Wire.Values X.R) (y : Pair) (j : p.Party) (a : Name) (pads : Sym2 p.Party → Pad) : Pad :=
  (Label.commit a).gather (R := X.R) j fun O => term C' σ o y 0 j (.commit a) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
theorem gives_send (γ : Wires X) (σ : Setting X.R) (o : Wire.Values X.R) (y : Pair) (j : p.Party) (a : Name) :
    Gives (wireBy h γ) (Wire.send C C' σ o y j (.commit a)) ((wired (C := C) (C' := C') σ o y j a (γ (.pads (.commit a))), 0) + 0) := fun t => by
  rw [Wire.send, show secretsOf (R := X.R) (.commit a) = pure 0 from rfl, pure_bind, Pairs.gives_seq (Pairs.gives_look h γ _)]; rfl
/-- The pads toward all members are those toward honest members and those toward corrupt members. -/
theorem pads_split {O M : Finset p.Party} (sub : O ⊆ M) (j : p.Party) (u v : p.Party → Pad) :
    ∑ i ∈ (O \ C).erase j, signed j i (u i) + ∑ l ∈ O.erase j, signed j l (if l ∈ M.erase j ∩ C then v l else 0) =
      ∑ l ∈ O.erase j, signed j l (if l ∈ M.erase j then (if l ∈ C then v l else u l) else 0) := by
  have : (O \ C).erase j = (O.erase j).filter (· ∉ C) := by ext; simp [and_assoc]
  rw [this, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have m : l ∈ M.erase j := erase_subset_erase j sub hl
  by_cases c : l ∈ C <;> simp [c, mem_erase.1 m, signed]
/-- The message of the middle game with the pads of corrupt ends is the whole Commit. -/
theorem commit_sum (ok : X.Ok ε) (σ : Setting X.R) (o : Wire.Values X.R) (y : Pair) (j : p.Party) (a : Name) (pads : Sym2 p.Party → Pad) (v : p.Party → Pad) :
    wired (C := C) (C' := C') σ o y j a pads + X.commitTerms 0 a j 0 0 (fun l => if l ∈ (members a).erase j ∩ C then v l else 0) =
      X.commitTerms σ.A a j ((σ.named (.attempt a)).atZero C' (o.μ a) j) y
        fun l => if l ∈ (members a).erase j then (if l ∈ C then v l else pads s(j, l)) else 0 := by
  have key (O : Finset p.Party) (sub : O ⊆ members a) (w : Fq) (t : Pad) :
      (t + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))) + (((modq (0 : Pair).1 - fun i => w * (0 : Vec 5 Fq) i, modq (0 : Pair).2 + fun i => w * (0 : Mat).app 0 i) : Pad) +
        ∑ l ∈ O.erase j, signed j l (if l ∈ (members a).erase j ∩ C then v l else 0)) =
      t + ∑ l ∈ O.erase j, signed j l (if l ∈ (members a).erase j then (if l ∈ C then v l else pads s(j, l)) else 0) := by
    have z : ((modq (0 : Pair).1 - fun i => w * (0 : Vec 5 Fq) i, modq (0 : Pair).2 + fun i => w * (0 : Mat).app 0 i) : Pad) = 0 := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [modq, app_zero]
    rw [z, zero_add, add_assoc, pads_split sub j fun i => pads s(j, i)]
  have w (i) : p.wide a i ⊆ members a := by rw [(ok.panels a).1 i]; exact subset_union_left
  have n (i) : p.narrow a i ⊆ members a := by rw [(ok.panels a).2.1 i]; exact subset_union_right
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [wired, commitTerms, Label.gather, Prod.fst_add, Pi.add_apply]
    split_ifs
    · exact congrArg (fun x : Pad => x.1 i) (key _ (w i) _ _)
    · exact add_zero _
  · simp only [wired, commitTerms, Label.gather, Prod.snd_add, Pi.add_apply]
    split_ifs
    · exact congrArg (fun x : Pad => x.2 i) (key _ (n i) _ _)
    · exact add_zero _

end RobustTables.Ahead.Feigned
