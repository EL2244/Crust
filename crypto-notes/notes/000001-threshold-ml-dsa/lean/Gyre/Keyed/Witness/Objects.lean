import Gyre.Keyed.Witness.Steps
/-! # Witness: a member objects to links that fail, the dealers answer on its spare key, and its test then passes -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup}

/-- Toy primitives whose decapsulation keys are bits: a link decapsulates correctly only under the bit 1. -/
def toyF : Primitives where
  sig := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  kem := ⟨Unit, Bool, Key, (fun b => ((), b)) <$> sample (unif Bool), fun _ => (fun k => (k, k)) <$> sample (unif Key),
    fun b c => pure (if b then c else c + 1)⟩
  checks _ _ _ := True
  opens b c := if b then c else c + 1
  wrap _ r := (r, r)
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
  encaps_eq _ := rfl
/-- A table whose mask of a key is that key and whose digest tells the dealers' keys from all others. -/
def tableF (k : Party p → Party p → Key) : (x : In p toyF) → x.Out
  | .mask _ K _ _ _ _ _ => K
  | .kappa k' _ i l => if k' = k i l then 0 else 1
  | .stream .. | .pad .. => 0
  | .half .. | .tagKey .. | .tag .. => 0
  | .deal .. | .coin .. => 0
variable {enc : Text p toyF → Bytes} {z : Seeds p.N toyF} {k : Party p → Party p → Key}
theorem digest_ne : (1 : Digest) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
theorem key_ne (a : Key) : a + 1 ≠ a := fun h => by
  exact absurd (congrFun (add_eq_left.1 h) 0) (by decide)
theorem headOf_wire {sid : Batch p toyF} {i l : Party p} (hl : (sid.2 l).isSome) (ne : l ≠ i) :
    (headOf z (tableF k) sid i (k i)).wires l = some (wireOf z (tableF k) sid k i l) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hl
  simp [headOf, wireOf, hm, Option.filter, ne]
/-- With link keys whose bit is 0, a member finds every other dealer's key false and objects to it. -/
theorem objects (ok : p.Ok) {sid : Batch p toyF} {D : Finset (Party p)} (hD : ∀ i ∈ D, (sid.2 i).isSome) (hC : ∀ i ∈ D, i ∉ p.C) (hT : p.T ≤ #D)
    {x : Proc p toyF} (hx : x.party ∈ D) (own : x.own = some (headOf z (tableF k) sid x.party (k x.party))) (clean : x.objected = ∅)
    (σ : toyF.sig.Sig) (fail : ∀ l, (z.kem l).2 = false) (toyl : ∀ i l, (z.link i l).1 = (z.link i l).2)
    (two : ∃ i ∈ D, i ≠ x.party) :
    let h : Party p → Option (Head p toyF) := fun i => if i ∈ D then some (headOf z (tableF k) sid i (k i)) else none
    Ends z (tableF k) (fun r => r.2 = { x with objected := D.erase x.party }) (test enc x sid D h (fun _ => some σ) fun _ => none) := by
  intro h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hD _ hx)
  have wire (i) : (h i).bind (·.wires x.party) = if i ∈ D ∧ i ≠ x.party then some (wireOf z (tableF k) sid k i x.party) else none := by
    simp only [h]; split_ifs with c1 c2 c2 <;> try rfl
    · exact headOf_wire (by simp [hm]) (Ne.symm c2.2)
    · obtain rfl : i = x.party := by by_contra e; exact c2 ⟨c1, e⟩
      simp [headOf, Option.filter, hm]
    · exact absurd c2.1 c1
  refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun a ha => ?_
  · simp only [h]; split
    · exact ⟨trivial, fun _ h => h (hC i ‹_›)⟩
    · trivial
  rw [if_neg (by simpa using ha)]
  refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun b hb => ?_
  · by_cases c : i ∈ D
    · simp only [h, if_pos c, Option.elim]
      exact (ends_ask _).map fun _ e => by rw [e]; rfl
    · simp only [h, if_neg c, Option.elim]; trivial
  rw [if_neg (by simpa using hb)]
  have oks : ∀ i, (if (h i).isSome then i ∈ D ∧ (sid.2 i).isSome ∧ (((h i).bind (·.wires x.party)).isSome ∨ i = x.party) else i ∉ D) := by
    intro i
    by_cases c : i ∈ D
    · have : (h i).isSome := by simp [h, c]
      rw [if_pos this, wire]
      refine ⟨c, hD i c, ?_⟩
      by_cases e : i = x.party
      · exact .inr e
      · rw [if_pos ⟨c, e⟩]; exact .inl rfl
    · have : ¬ (h i).isSome := by simp [h, c]
      rw [if_neg this]; exact c
  rw [if_neg (not_not.2 ⟨hx, hT, by simp only [h, if_pos hx, own], oks⟩)]
  refine (Path.each (P := fun _ r => r = none) fun i => ?_).bind fun ks hk => ?_
  · beta_reduce; rw [wire]; split; swap; · rfl
    rename_i c
    simp only [Option.elim]
    rw [unmask_link _ (by simp [clean]) rfl]
    simp only [unmaskAt, Bool.false_eq_true, if_false]
    refine ⟨trivial, fun K e => (ends_ask _).bind fun _ e' => (ends_ask _).bind fun _ e'' => ?_⟩
    replace e := e (hC _ hx)
    subst e e' e''
    have ne : (k i x.party + (z.link i x.party).2 - (toyF.opens (z.kem x.party).2 (z.link i x.party).1 : Key)) ≠ k i x.party := by
      simp only [toyF, fail, toyl, Bool.false_eq_true, if_false]
      intro e
      apply key_ne (k i x.party)
      rw [← sub_eq_zero] at e ⊢
      rw [← e]; abel_nf; funext y; simp only [Pi.one_apply, Pi.smul_apply]; decide
    simp only [wireOf, tableF, Path.pure_iff]
    rw [if_neg ne, if_pos trivial, if_neg digest_ne]
  obtain rfl := funext hk
  obtain ⟨i, hi, hne⟩ := two
  rw [if_pos ⟨i, by simp [wire, hi, hne, wireOf]⟩]
  refine Path.map (path_true _) fun _ _ => ?_
  show { x with objected := _ } = _
  congr 1
  ext l; simp only [clean, empty_union, mem_filter, mem_univ, true_and, wire, mem_erase]
  by_cases c : l ∈ D ∧ l ≠ x.party
  · simp [c, wireOf]
  · simp only [if_neg c]; simp; tauto
/-- After its objections, a member that holds the answers on its spare key passes the test. -/
theorem answered (ok : p.Ok) {sid : Batch p toyF} {D : Finset (Party p)} (hD : ∀ i ∈ D, (sid.2 i).isSome) (hC : ∀ i ∈ D, i ∉ p.C) (hT : p.T ≤ #D)
    {x : Proc p toyF} (hx : x.party ∈ D) (own : x.own = some (headOf z (tableF k) sid x.party (k x.party)))
    (mine : x.mine = fun t => (pointsOf' (tableF k) sid x.party (k x.party) t).at x.party) (σ : toyF.sig.Sig)
    (co : Party p → Key) (spare : x.spare.2 = true) (obj : x.objected = D.erase x.party) :
    let h : Party p → Option (Head p toyF) := fun i => if i ∈ D then some (headOf z (tableF k) sid i (k i)) else none
    Ends z (tableF k) (fun r => r.2.script = some ⟨D, h, []⟩ ∧ r.2.objected = D.erase x.party)
      (test enc x sid D h (fun _ => some σ) fun i => if i ∈ D.erase x.party then some (co i, k i x.party + co i) else none) := by
  intro h
  refine Path.imp (passes_with enc ok hD hC hT k hx own mine σ _ fun i hi ne => ?_) fun r ⟨a, _, c⟩ => ⟨a, by rw [c, obj]⟩
  have hm : i ∈ D.erase x.party := mem_erase.2 ⟨ne, hi⟩
  rw [unmask_eq]
  simp only [obj, hm, if_true, Option.isSome_some, and_self, or_true, Option.getD_some, decide_true]
  simp only [unmaskAt, if_true]
  refine (ends_ask _).bind fun _ e' => (ends_ask _).bind fun _ e'' => ?_
  subst e' e''
  simp [tableF, toyF, spare, wireOf]
  rfl
/-- A dealer answers an objection with an encapsulation to the spare key and the masked key. -/
theorem answer_ok {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {sid : Batch p toyF} {y : Proc p toyF} {l : Party p} (n : ℕ) (s : State p toyF)
    (spares : Party p → toyF.kem.EK) (σ : toyF.sig.Sig)
    (own : y.own = some (headOf z (tableF k) sid y.party (k y.party))) (out : y.out = k y.party) (hl : (sid.2 l).isSome) (ne : l ≠ y.party)
    (hc : l ∉ p.C) :
    Ends z (tableF k) (fun r => r.1.ct = some (y.coins l) ∧ r.1.keys = [k y.party l + y.coins l])
      (step enc Γ H E n y sid spares (.answer n l σ) s) := by
  unfold step
  generalize place Γ H E s y = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  rw [own, Option.bind_some, headOf_wire hl ne]
  simp only [Option.elim]
  refine ⟨trivial, fun b hb => ?_⟩
  simp only [Plain] at hb
  rw [show b = True from propext ⟨fun _ => trivial, fun _ => hb hc⟩]
  dsimp only [Prog.bind]
  rw [if_neg (not_not.2 trivial)]
  refine (ends_ask _).bind fun _ e => ?_
  subst e
  simp [toyF, tableF, out]
  exact ⟨rfl, rfl⟩
variable (enc) in
/-- A member tests and objects, each dealer it objected to answers through its step, and the member tests again with the answers. -/
def objRun (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (x : Proc p toyF) (y : Party p → Proc p toyF) (sid : Batch p toyF)
    (D : Finset (Party p)) (h : Party p → Option (Head p toyF)) (σ : toyF.sig.Sig) (s₀ : State p toyF) :
    Code p toyF (Sent p toyF × Proc p toyF) := do
  let r₁ ← test enc x sid D h (fun _ => some σ) fun _ => none
  let as ← each p.N fun i => if i ∈ r₁.2.objected then
      (fun o => o.1.ct.map (·, o.1.keys.headD 0)) <$> step enc Γ H E 0 (y i) sid (fun _ => ()) (.answer 0 r₁.2.party σ) s₀
    else pure none
  test enc r₁.2 sid D h (fun _ => some σ) as
/-- Witness: with link keys whose bit is 0 and a spare key whose bit is 1, a member objects to every other dealer, each answers,
and the member then passes the test. -/
theorem objection_run {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} (ok : p.Ok) {sid : Batch p toyF} {D : Finset (Party p)}
    (hD : ∀ i ∈ D, (sid.2 i).isSome) (hC : ∀ i ∈ D, i ∉ p.C) (hT : p.T ≤ #D) {x : Proc p toyF} (hx : x.party ∈ D)
    (own : x.own = some (headOf z (tableF k) sid x.party (k x.party))) (clean : x.objected = ∅)
    (mine : x.mine = fun t => (pointsOf' (tableF k) sid x.party (k x.party) t).at x.party) (spare : x.spare.2 = true)
    (σ : toyF.sig.Sig) (fail : ∀ l, (z.kem l).2 = false) (toyl : ∀ i l, (z.link i l).1 = (z.link i l).2) (two : ∃ i ∈ D, i ≠ x.party)
    (y : Party p → Proc p toyF) (yown : ∀ i, (y i).own = some (headOf z (tableF k) sid i (k i))) (yout : ∀ i, (y i).out = k i)
    (yparty : ∀ i, (y i).party = i) (s₀ : State p toyF) :
    let h : Party p → Option (Head p toyF) := fun i => if i ∈ D then some (headOf z (tableF k) sid i (k i)) else none
    Ends z (tableF k) (fun r => r.2.script = some ⟨D, h, []⟩ ∧ r.2.objected = D.erase x.party) (objRun enc Γ H E x y sid D h σ s₀) := by
  intro h
  unfold objRun
  refine Path.bind (objects ok hD hC hT hx own clean σ fail toyl two) fun r₁ e₁ => ?_
  rw [e₁]
  refine Path.bind (Path.each (P := fun i a => a = if i ∈ D.erase x.party then some ((y i).coins x.party, k i x.party + (y i).coins x.party)
    else none) fun i => ?_) fun as has => ?_
  · dsimp only
    split
    · rename_i hi
      have ne : x.party ≠ (y i).party := by rw [yparty]; exact (Ne.symm (mem_erase.1 hi).1)
      refine Path.map (answer_ok (enc := enc) (Γ := Γ) (H := H) (E := E) 0 s₀ _ σ (by rw [yown, yparty]) (by rw [yout, yparty])
        (hD _ hx) ne (hC _ hx)) fun o ⟨a, b⟩ => ?_
      rw [a, b, yparty]; rfl
    · rfl
  obtain rfl := funext has
  exact answered (x := { x with objected := D.erase x.party }) ok hD hC hT hx own mine σ _ spare rfl
section Four
open Engine.Witness (four)
/-- The instance at 3 of 4: seeds whose decapsulation keys have the bit 0, keys 0, and member 0 with a spare key whose bit is 1. -/
def D4 : Finset (Party four) := {0, 1, 2}
def M4' : Members four := fun i => if i ∈ D4 then some i.val else none
abbrev sidF : Batch four toyF := (.keygen, M4')
def zF : Seeds four.N toyF := ⟨fun _ => ((), ()), fun _ => ((), false), fun _ _ => ((0 : Key), (0 : Key)), fun _ _ => 0⟩
def kF : Party four → Party four → Key := fun _ _ => 0
def dealerF (i : Party four) : Proc four toyF :=
  ⟨i, .keygen, ((), true), some (M4', fun _ => ()), kF i, 0, some (headOf zF (tableF kF) sidF i (kF i)),
    fun t => (pointsOf' (tableF kF) sidF i (kF i) t).at i, ∅, fun _ => none, 0, none, false, []⟩
/-- Witness at 3 of 4: member 0 objects to dealers 1 and 2, they answer, and member 0 passes the test. -/
theorem objection_four (enc : Text four toyF → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (s₀ : State four toyF) :
    Ends zF (tableF kF) (fun r => r.2.script.isSome ∧ r.2.objected = {1, 2})
      (objRun enc Γ H E (dealerF 0) dealerF sidF D4 (fun i => if i ∈ D4 then some (headOf zF (tableF kF) sidF i (kF i)) else none) ()
        s₀) :=
  Path.imp (objection_run (Γ := Γ) (H := H) (E := E) (by unfold Setup.Ok; decide) (by decide) (by decide) (by decide) (x := dealerF 0) (by decide) rfl rfl rfl rfl ()
    (fun _ => rfl) (fun _ _ => rfl) ⟨1, by decide, by decide⟩ dealerF (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s₀)
    fun r ⟨a, b⟩ => ⟨by rw [a]; rfl, by rw [b]; decide⟩
end Four
end Gyre.Keyed.Witness




