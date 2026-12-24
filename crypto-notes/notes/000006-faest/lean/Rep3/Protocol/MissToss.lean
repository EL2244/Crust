import Rep3.Protocol.MissPast
/-! A toss is uniform given all that `L` has received when it sends its share. -/
namespace Faest.Rep3.Three.Misses
variable {I : Inst} {box : Bits → Result} {final : BitVec I.B → Sent} {r : Nat} {σ σ' : BitVec I.B} {a b : Sent} {out : Result}

abbrev blk (I : Inst) (out : Result) (σ : BitVec I.B) (j : Party) := block (I.path out) j (I.streams σ j)

/-- The streams agree before step `r`, and give the same tag of `R` in it. -/
structure Shifted (I : Inst) (out : Result) (r : Nat) (σ σ' : BitVec I.B) : Prop where
  before : ∀ j s, s < r → blk I out σ' j s = blk I out σ j s
  tag : element (blk I out σ' (I.c + 2) r .pad) 0 + hash (blk I out σ' (I.c + 1) r .keys) (blk I out σ' (I.c + 2) r .main) =
    element (blk I out σ (I.c + 2) r .pad) 0 + hash (blk I out σ (I.c + 1) r .keys) (blk I out σ (I.c + 2) r .main)

/-- Adding `pat δ` to the hidden stream draws the toss of step `r` afresh. -/
def Redraws (I : Inst) (out : Result) (r : Nat) (pat : BitVec I.B → BitVec I.B) : Prop := ∀ p k, opAt (I.path out) r = .toss p k → ∀ σ,
  (∀ δ, Shifted I out r σ (σ ^^^ pat δ)) ∧ ∀ g : Bits → Rat,
    (avg fun δ => g (blk I out (σ ^^^ pat δ) I.c r .main ⊻ blk I out (σ ^^^ pat δ) (I.c + 1) r .main ⊻ blk I out (σ ^^^ pat δ) (I.c + 2) r .main)) =
      avg fun v : BitVec (128 * p.tossed k) => g (toBits v)

def outOf (I : Inst) (box : Bits → Result) (a : Sent) : Result := box (extract (I.P.inputs I.c) (I.known (I.c + 1)) (a (I.c + 2)))

theorem outOf_sub (h : Sub a b) (s : Supplied I.P I.c a) : outOf I box b = outOf I box a := by
  unfold outOf
  rcases s with s | s
  · rw [s]; rfl
  · obtain ⟨t, e⟩ := h (I.c + 2)
    obtain ⟨m, q, e'⟩ := List.exists_cons_of_ne_nil s
    rw [← e, e']; rfl

theorem supplied_of_reach {input} (h : (I.full σ input b out).reach a 1 (I.c + 2)) : Supplied I.P I.c a := by
  obtain ⟨_, _, _, m, ⟨g, _⟩, _⟩ := h
  refine Classical.or_iff_not_imp_left.2 fun n e => ?_
  change incoming (.input I.P.inputs :: _) I.c _ _ 0 = _ at g
  simp [incoming, opAt, Op.size, Op.sizeToPrev, n, e] at g

theorem at_shift (hc : CausalStep) (ad : I.Adaptive box final) {p k} (e : (I.sim box σ (final σ)).op r = .toss p k)
    (h : (I.sim box σ (final σ)).reach (final σ) r (I.c + 2)) (sh : Shifted I (outOf I box (final σ)) r σ σ') :
    outOf I box (final σ') = outOf I box (final σ) ∧ Same r (I.sim box σ (final σ)) (I.sim box σ' (final σ')) ∧
      (I.sim box σ' (final σ')).reach (final σ') r (I.c + 2) := by
  have causal (τ) {a b} (s : Sub a b) : (I.sim box τ b).seen a = (I.sim box τ a).seen a := hc I τ _ a b _ _ s (outOf_sub s)
  have tw : Twin r (I.sim box σ (final σ)) (I.sim box σ' (final σ)) :=
    ⟨⟨rfl, rfl, rfl, rfl, sh.before, fun _ _ => rfl⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨a, s1, s2, ha⟩ : ∃ a, Sub a (final σ) ∧ Sub a (final σ') ∧ (I.sim box σ (final σ)).reach a r (I.c + 2) := by
    rcases ad σ σ' with q | ⟨a, s1, s2, ne⟩
    · exact ⟨final σ, fun _ => List.prefix_refl _, fun _ => q ▸ List.prefix_refl _, h⟩
    refine ⟨a, s1, s2, Classical.not_not.1 fun no => ne ?_⟩
    rw [← causal σ' s1, ← causal σ s1]
    refine tw.seen rfl rfl e ((toss_tag (tw.op.trans e)).trans (.trans ?_ (toss_tag e).symm)) no
    rw [tw.shares (Nat.le_refl r)]
    exact congrArg (fun x => elements [x + _]) sh.tag
  have pos : 1 ≤ r := Nat.pos_of_ne_zero fun z => by subst z; cases e
  have sup := supplied_of_reach (reach_le ha pos)
  have ho : outOf I box (final σ') = outOf I box (final σ) := (outOf_sub s2 sup).trans (outOf_sub s1 sup).symm
  refine ⟨ho, ?_, reach_mono s2 ?_⟩
  · show Same r _ (I.full σ' _ _ (outOf I box (final σ')))
    rw [ho]
    refine ⟨rfl, rfl, rfl, rfl, sh.before, fun s hs => ?_⟩
    obtain ⟨_, _, _, m, ⟨g, _⟩, _⟩ := reach_le (s := s + 1) ha hs
    exact congrArg (fun x : Option Bits => fit _ (x.getD [])) ((incoming_mono (s2 _) g).trans (incoming_mono (s1 _) g).symm)
  · rw [reach_iff_seen, causal σ' s2, ← causal σ' s1, ← reach_iff_seen, tw.reach rfl rfl (Nat.le_refl r)]
    exact ha

/-- `Q` picks one toss, and `Λ` a rare set of values for it, both from the past. -/
theorem toss_le (hc : CausalStep) (ad : I.Adaptive box final) (hp : ∀ out r, ∃ pat, Redraws I out r pat)
    (Q : Full → Nat → Prop) (Λ : Full → Nat → Bits → Prop) {ε : Rat} (h0 : 0 ≤ ε)
    (unique : ∀ F r r', Q F r → Q F r' → r = r') (past : ∀ F G r, Same r F G → Q F r → Q G r ∧ Λ G r = Λ F r)
    (rare : ∀ F r, Q F r → ∃ p k, F.op r = .toss p k ∧ avg (fun v : BitVec (128 * p.tossed k) => ind (Λ F r (toBits v))) ≤ ε) :
    avg (fun σ => ind (∃ r, (Q (I.sim box σ (final σ)) r ∧ (I.sim box σ (final σ)).reach (final σ) r (I.c + 2)) ∧
      Λ (I.sim box σ (final σ)) r ((I.sim box σ (final σ)).drawn r))) ≤ ε := by
  classical
  obtain ⟨pat, hp⟩ : ∃ pat : Result → Nat → BitVec I.B → BitVec I.B, ∀ out r, Redraws I out r (pat out r) :=
    ⟨fun out r => (hp out r).choose, fun out r => (hp out r).choose_spec⟩
  let F σ := I.sim box σ (final σ)
  let At σ r := Q (F σ) r ∧ (F σ).reach (final σ) r (I.c + 2)
  let bad σ := ind (∃ r, At σ r ∧ Λ (F σ) r ((F σ).drawn r))
  obtain ⟨sh, sh_at, sh_no⟩ : ∃ sh : BitVec I.B → BitVec I.B → BitVec I.B,
      (∀ {σ r} δ, At σ r → sh δ σ = σ ^^^ pat (outOf I box (final σ)) r δ) ∧ ∀ {σ} δ, (¬ ∃ r, At σ r) → sh δ σ = σ := by
    refine ⟨fun δ σ => if h : ∃ r, At σ r then σ ^^^ pat (outOf I box (final σ)) h.choose δ else σ, fun {σ r} δ h => ?_,
      fun _ h => dite_eq_right h⟩
    have ex : ∃ r, At σ r := ⟨r, h⟩
    exact (dite_eq_left ex).trans (by rw [unique _ _ _ ex.choose_spec.1 h.1])
  have keep {σ r} (δ) (h : At σ r) :
      outOf I box (final (sh δ σ)) = outOf I box (final σ) ∧ At (sh δ σ) r ∧ Λ (F (sh δ σ)) r = Λ (F σ) r := by
    obtain ⟨p, k, e, _⟩ := rare _ _ h.1
    obtain ⟨x, y, z⟩ := at_shift hc ad e h.2 ((hp (outOf I box (final σ)) r p k e σ).1 δ)
    rw [sh_at δ h]
    exact ⟨x, ⟨(past _ _ _ y h.1).1, z⟩, (past _ _ _ y h.1).2⟩
  have inv (δ σ) : sh δ (sh δ σ) = σ := by
    by_cases h : ∃ r, At σ r
    · obtain ⟨r, h⟩ := h
      rw [sh_at δ (keep δ h).2.1, (keep δ h).1, sh_at δ h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · rw [sh_no δ h, sh_no δ h]
  show avg bad ≤ ε
  rw [← avg_const (α := BitVec I.B) (avg bad),
    ← avg_congr fun δ => avg_inj (sh δ) (fun x y e => by rw [← inv δ x, e, inv]) bad, avg_comm]
  refine avg_le fun σ => ?_
  by_cases h : ∃ r, At σ r
  · obtain ⟨r, h⟩ := h
    obtain ⟨p, k, e, le⟩ := rare _ _ h.1
    rw [← (hp (outOf I box (final σ)) r p k e σ).2 fun v => ind (Λ (F σ) r v)] at le
    refine Rat.le_trans (avg_mono fun δ => ind_mono fun ⟨r', x, l⟩ => ?_) le
    obtain ⟨k1, k2, k3⟩ := keep δ h
    obtain rfl := unique _ _ _ k2.1 x.1
    rw [k3] at l
    rw [← sh_at δ h, ← k1]
    exact l
  · refine avg_le fun δ => ?_
    rw [sh_no δ h, show bad σ = 0 from ind_false fun ⟨r, x, _⟩ => h ⟨r, x⟩]
    exact h0

end Faest.Rep3.Three.Misses
