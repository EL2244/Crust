import Gyre.Adaptive.Proof.Change
import Gyre.Engine.Proof.Luck
/-! # The chance of luck under adaptive corruption -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Luck
open scoped ENNReal
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The real game on given coins. -/
def real (𝒜 : Adversary p) (ω : Coins p) :
    Prog Empty (fun _ => Unit) ((Name p × Bytes × Sig) × (State p × Inner p) × Unit) :=
  aside Ask.law (𝒜.serve (host Γ H E) ((⟨[], [], [], [], []⟩, ⟨∅, ω, 0⟩), ()))
abbrev isHash : Move p → Bool := (· matches .old (.hash _))
abbrev drives : Move p → Bool := fun x => !(x matches .old (.hash _) || x matches .old (.pad _))
theorem paths_extra {β : Type} {b l P} (e : PadIn p → Fq) {c : Act p Empty (fun _ => Unit) β}
    (h : Paths (Z := PadIn p) (F := Fq) b c l P) : Paths (Z := PadIn p) (F := Fq) b (withExtra e c) l P := by
  induction c generalizing l with
  | ret a => exact h
  | draw q k ih => exact fun c => ih c (h c)
  | ask x k ih => rcases x with e | x | z; exacts [e.elim, fun y => ih y (h y), fun y => ih _ (h _)]
theorem calls_extra {β : Type} {n} (e : PadIn p → Fq) {c : Act p Empty (fun _ => Unit) β} (h : c.Calls toHash n) :
    (withExtra e c).Calls toHash n := by
  rw [← one_mul n]
  refine Prog.Calls.via (o := toHash) ?_ h
  rintro (e | y | z)
  exacts [e.elim, .call_one _, .map (.call_zero rfl _)]
theorem host_logged (mv : Move p) (y : (State p × Inner p) × Unit) (l : Log (HashIn p) (Ext Fq)) (hs : Logged (y.1.1, ()) l) :
    Paths (isHash mv) (host Γ H E mv y) l fun r l' => Logged (r.2.1.1, ()) l' := by
  obtain ⟨⟨s, u⟩, ⟨⟩⟩ := y
  have keep {β : Type} (b) (c : Code (HashIn p) (PadIn p) (Ext Fq) Fq β) : Paths b c l fun _ l' => Logged (s, ()) l' :=
    (paths_grow b c l).imp fun _ _ i y hy => (hs y hy).mono i
  have run (mv : Engine.Move p) := paths_extra u.extra (Luck.host_logged Γ H E u.coins mv (s, ()) l hs)
  unfold host
  cases mv with
  | fall j => simp only [answer]; rw [paths_pure]; split <;> exact hs
  | say j sid y => simp only [answer]; rw [paths_pure]; split <;> exact hs
  | old mv =>
    simp only [answer]
    split
    · exact paths_map.2 (run (.hash _))
    · split
      · exact paths_map.2 (keep _ _)
      · exact paths_map.2 (run (.pad _))
    · split
      · exact hs
      · exact paths_map.2 (run (.start _ _))
    · rename_i nh _ _
      have b : isHash (.old mv) = false := by cases mv <;> first | rfl | exact (nh _ rfl).elim
      have b' : Luck.isHash mv = false := by cases mv <;> first | rfl | exact (nh _ rfl).elim
      rw [b]
      split
      · exact hs
      rename_i x hx
      have sx := hs x (List.mem_of_getElem? hx)
      split
      · exact hs
      split
      · refine paths_map.2 ?_
        unfold deal
        split
        · rename_i c
          refine paths_bind.2 ((paths_grow _ _ l).imp fun _ _ i => seen_set (fun y hy => (hs y hy).mono i) ?_)
          have v : x.view = [] := sx.1.1 c.1
          exact ⟨⟨by simp, fun k hk => by cases hk; rfl⟩, fun M _ => ⟨fun D g V e => by simp [v] at e, fun V r e => by simp [v] at e⟩⟩
        · exact hs
      · rename_i D₀ h₀ _ _
        refine paths_map.2 ?_
        unfold test
        rcases hM : x.members with _ | M
        · exact hs
        rw [Option.elim_some]
        split
        · exact hs
        rename_i hc
        have v : x.view = [] := by by_contra hv; exact hc (Or.inr hv)
        refine paths_bind.2 ((paths_each _ l).imp fun γ l' h => ?_)
        rw [paths_pure]
        refine seen_set (fun y hy => (hs y hy).mono h.1) ?_
        split
        · rename_i c
          have := (sx.mono h.1).next hM (.dealt D₀ h₀) (fun D g e i k hk hp => by
            cases e
            have c := c.2.2 i
            split at c
            · obtain ⟨-, k', hk', f, -⟩ := c
              obtain rfl : k' = k := by rw [Option.mem_def] at hk hk'; exact Option.some.inj (hk'.symm.trans hk)
              rcases f with f | ⟨m, -, y, hy, -, -, -, o⟩
              · have := h.2 i
                rw [Option.mem_def.1 hk] at this
                rw [f.2.2]; exact this
              · simp [(hs y (List.mem_of_getElem? hy)).1.2 k' o] at hp
            · simp [c] at hk) (by simp)
          rw [v, List.nil_append, hM] at this
          exact this
        · have := (sx.mono h.1).halt
          rw [hM] at this
          exact this
      · have := run mv
        rw [b'] at this
        exact paths_map.2 this
theorem host_calls (mv : Move p) (y : (State p × Inner p) × Unit) (hm : isHash mv = false) :
    (host Γ H E mv y).Calls toHash (p.N * (drives mv).toNat) := by
  obtain ⟨⟨s, u⟩, ⟨⟩⟩ := y
  have run (mv : Engine.Move p) (h) := calls_extra u.extra (Luck.host_calls Γ H E u.coins mv (s, ()) h)
  unfold host
  cases mv with
  | fall j => trivial
  | say j sid y => trivial
  | old mv =>
    simp only [answer]
    split
    · cases hm
    · exact .ite (.map (.call_zero rfl _)) (.map (run _ rfl))
    · exact .ite trivial (.map (run _ rfl))
    · rename_i nh np _
      have b : drives (.old mv) = true := by cases mv <;> first | rfl | exact (nh _ rfl).elim | exact (np _ rfl).elim
      have b' : Luck.drives mv = true := by cases mv <;> first | rfl | exact (nh _ rfl).elim | exact (np _ rfl).elim
      have b'' : Luck.isHash mv = false := by cases mv <;> first | rfl | exact (nh _ rfl).elim
      rw [b, Bool.toNat_true, mul_one]
      split
      · trivial
      rename_i x hx
      refine .ite trivial ?_
      split
      · exact .map (.ite (Prog.Calls.bind_le (a := 1) (b := 0) (.call_one _) (fun _ => trivial) x.party.pos) trivial)
      · refine .map ?_
        unfold test
        rcases x.members with _ | M
        · trivial
        · exact .ite trivial (Prog.Calls.bind_le (a := p.N * 1) (b := 0) (.each fun _ => .call_one _) (fun _ => trivial) (by simp))
      · have := run mv b''
        rw [b', Bool.toNat_true, mul_one] at this
        exact .map this
theorem relay_fits (s₀) {α : Type} (𝒜 : Prog (Move p) (fun _ => List Fq) α) (a : ℕ)
    (ha : Law.Calls drives 𝒜 a) {b c : Search.Call (PadIn p) (HashIn p) → Bool} (hb : ∀ x, b (.ask x) = true)
    (hc : ∀ z, c (.other z) = false) : (relay isHash (host Γ H E) s₀).Fits isHash b c 𝒜 1 (p.N * a) := by
  refine fits_of_own _ (fun x s hx => ?_) (own_of (d := drives) (fun x s hx => ?_) 𝒜 _ a _ ha le_rfl)
  · obtain ⟨x, rfl⟩ : ∃ y, x = .old (.hash y) := by
      cases x with
      | old mv => cases mv <;> first | exact ⟨_, rfl⟩ | cases hx
      | _ => cases hx
    exact ⟨.ask (.inl (.ask x)) fun r => .ret (List.ofFn r), ⟨hb x, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · show ((host Γ H E x s).via (carry (isHash x))).Calls _ _
    rw [hx, ← one_mul (p.N * _)]
    refine Prog.Calls.via (o := toHash) ?_ (host_calls Γ H E x s hx)
    rintro (e | y | z)
    exacts [e.elim, ⟨Bool.toNat_le _, fun _ => trivial⟩, ⟨(congrArg Bool.toNat (hc z)).le, fun _ => trivial⟩]
theorem luck_le (hp : p.Ok) (𝒜 : Adversary p) {qG a : ℕ} (hb : Bounded 𝒜 qG a) (ω : Coins p) :
    Env.closed.law ((fun y => Lucky Γ H E ω y.2.1.1) <$> real Γ H E 𝒜 ω) True ≤ .ofReal ((qG + p.N * a) * luck p) := by
  have rule := (counted.2.1 _ _ _ isHash 𝒜 qG 1 (p.N * a) (luck p) hb.1.law).2.2.1
  have := (bad_le Ask.law isHash (host Γ H E) ((⟨[], [], [], [], []⟩, ⟨∅, ω, 0⟩), ()) (rare Γ H E ω)
    (Inv := fun y l => Logged (y.1.1, ()) l) (bad := fun y => Lucky Γ H E ω y.1.1)
    (host_logged Γ H E) (fun y => lucky_logged Γ H E ω (y.1.1, ())) (fun _ h => by cases h) 𝒜).trans
    (rule Unit _ _ _ _ (Luck.target Ask.law (rare Γ H E ω)) (fun _ => .ofReal (luck p)) (fun _ => relay isHash (host Γ H E) _)
    (fun _ x => ⟨trivial, rare_le Γ H E coinFew hp ω x⟩) (by simp [Luck.target])
    fun _ => relay_fits Γ H E _ 𝒜 a hb.2.law (fun _ => rfl) fun _ => rfl)
  simpa [real] using this
end Gyre.Adaptive
