import Sylvanite.Proof.Math.Passwords.ToolsRun
/-! Renaming of private cells during a run: a program whose pairs of names are matched runs alike under either name. -/
open ENNReal
namespace Sylvanite.Pw
open Sylvanite.Comp Final Final.Model Privacy
variable {Q P N N' Z α : Type} {R : Q → Type} {M : Model Q R} {RP : P → Type} {RZ : Z → Type}

/-- A call `(n, n', z)` reads the cell `(n, z)`; under `bySnd` it reads `(n', z)`. -/
def byFst : ∀ q : (N × N' × Z) ⊕ P, M.Adv ((N × Z) ⊕ P) (SumR (fun q => RZ q.2) RP)
    (SumR (fun q : N × N' × Z => RZ q.2.2) RP q)
  | .inl q => Model.call (RG := SumR (fun q : N × Z => RZ q.2) RP) (.inl (q.1, q.2.2))
  | .inr p => Model.call (RG := SumR (fun q : N × Z => RZ q.2) RP) (.inr p)
def bySnd : ∀ q : (N × N' × Z) ⊕ P, M.Adv ((N' × Z) ⊕ P) (SumR (fun q => RZ q.2) RP)
    (SumR (fun q : N × N' × Z => RZ q.2.2) RP q)
  | .inl q => Model.call (RG := SumR (fun q : N' × Z => RZ q.2) RP) (.inl q.2)
  | .inr p => Model.call (RG := SumR (fun q : N' × Z => RZ q.2) RP) (.inr p)

def notePair : (M.E ⊕ Q) ⊕ ((N × N' × Z) ⊕ P) → List (N × N') → List (N × N')
  | .inr (.inl q), l => (q.1, q.2.1) :: l
  | _, l => l

/-- The program with the list of the pairs of names that it used. -/
def pairs {RJ : (N × N' × Z) ⊕ P → Type} (c : M.Adv ((N × N' × Z) ⊕ P) RJ α) (l : List (N × N')) :
    M.Adv ((N × N' × Z) ⊕ P) RJ (α × List (N × N')) :=
  c.sim (fun q l => (·, notePair q l) <$> Comp.ask q) l

/-- Equal names on one side are equal names on the other. -/
def Matched (l : List (N × N')) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 ↔ a.2 = b.2

variable [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)] [DecidableEq N] [DecidableEq N']
  [DecidableEq Z] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)]

theorem rename_arg {c : M.Adv ((N × N' × Z) ⊕ P) (SumR (fun q => RZ q.2.2) RP) α}
    (h : (pairs c []).All fun o => Matched o.2) : runP M (via byFst c) = runP M (via bySnd c) := by
  let D := unif (SumR (fun q : N × Z => RZ q.2) RP)
  let D' := unif (SumR (fun q : N' × Z => RZ q.2) RP)
  let h₁ : ∀ q : (N × N' × Z) ⊕ P, _ → PMF (SumR (fun q : N × N' × Z => RZ q.2.2) RP q × _) := fun
    | .inl q, L => ro D (.inl (q.1, q.2.2)) L
    | .inr p, L => ro D (.inr p) L
  let h₂ : ∀ q : (N × N' × Z) ⊕ P, _ → PMF (SumR (fun q : N × N' × Z => RZ q.2.2) RP q × _) := fun
    | .inl q, L => ro D' (.inl q.2) L
    | .inr p, L => ro D' (.inr p) L
  rw [runP_eq_runH, runP_eq_runH, runH_via (hg := h₁) (by rintro (_ | _) m t <;> exact run_call ..),
    runH_via (hg := h₂) (by rintro (_ | _) m t <;> exact run_call ..)]
  simp only [runH, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun m => ?_)
  let H := compose (fun q l => (·, notePair (M := M) q l) <$> Comp.ask q) (prodH M.step h₁)
  have eH : ∀ q s, H q s = (prodH M.step h₁ q s.2).map fun o => (o.1, notePair q s.1, o.2) := fun q s => by
    simp [H, compose, PMF.map_comp, Function.comp_def]
  have e1 : (c.run (prodH M.step h₁) (m, [])).map Prod.fst = (c.run H ([], m, [])).map Prod.fst := by
    rw [← run_map_state' (h := H) (h' := prodH M.step h₁) Prod.snd _ c ([], m, []), PMF.map_comp]; · rfl
    intro q s; rw [eH, PMF.map_comp]; exact PMF.map_id _
  refine e1.trans (close_zero ?_)
  have l := run_until_bad (h := H) (h' := prodH M.step h₂)
    (fun s t => s.2.1 = t.1 ∧ (∀ a ∈ s.1, ∀ z, t.2.get (.inl (a.2, z)) = s.2.2.get (.inl (a.1, z))) ∧
      (∀ n z, (∀ a ∈ s.1, a.1 ≠ n) → s.2.2.get (.inl (n, z)) = none) ∧
      (∀ n z, (∀ a ∈ s.1, a.2 ≠ n) → t.2.get (.inl (n, z)) = none) ∧
      ∀ p, t.2.get (.inr p) = s.2.2.get (.inr p))
    (fun s => ¬ Matched s.1) (fun _ => False) ?_ (by simp) ?_ c (s := ([], m, [])) (t := (m, []))
    ⟨rfl, nofun, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  · refine (l.mono_support (Ψ := fun o o' => o.1 = o'.1) fun a ha b _ hab => ?_).close fun _ _ h => h
    rcases hab with hb | hb | hb
    · rw [run_compose] at ha
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      exact absurd (h.run _ _ o ho) hb
    · exact hb.elim
    · exact hb.1
  · intro q s hs o ho hm
    rw [eH] at ho
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rcases q with q | q | q
    exacts [hs hm, hs fun a ha b hb => hm a (.tail _ ha) b (.tail _ hb), hs hm]
  · rintro q ⟨l, m, L⟩ ⟨_, L'⟩ ⟨rfl, g1, g2, g3, g4⟩ - -
    dsimp only at g1 g2 g3 g4
    rw [eH]
    by_cases hm : Matched (notePair (M := M) q l)
    swap
    · exact .map_left (.of_forall fun _ _ _ _ => .inl hm)
    refine .map_left ?_
    rcases q with q | ⟨n, n', z⟩ | p
    · exact .of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, rfl, g1, g2, g3, g4⟩)
    · have all : ∀ z, L'.get (.inl (n', z)) = L.get (.inl (n, z)) := fun z => by
        by_cases hn : ∃ a ∈ l, a.1 = n
        · obtain ⟨a, ha, e⟩ := hn
          have := g1 a ha z
          rwa [e, (hm a (.tail _ ha) (n, n') (.head _)).1 e] at this
        · rw [g2 n z fun a ha e => hn ⟨a, ha, e⟩, g3 n' z fun a ha e =>
            hn ⟨a, ha, (hm a (.tail _ ha) (n, n') (.head _)).2 e⟩]
      have g1' : ∀ a ∈ (n, n') :: l, ∀ z, L'.get (.inl (a.2, z)) = L.get (.inl (a.1, z)) := by
        rintro a (_ | ⟨_, ha⟩); exacts [all, g1 a ha]
      refine .map_iff (ro_lift (D := D) (D' := D') (q := .inl (n, z)) (q' := .inl (n', z)) id
        ((PMF.map_id _).trans (unif_eq ..)) (by simpa using all z) ?_ ?_)
      · exact fun _ _ => .inr (.inr ⟨rfl, rfl, g1', fun k z h => g2 k z fun a ha => h a (.tail _ ha),
          fun k z h => g3 k z fun a ha => h a (.tail _ ha), g4⟩)
      refine fun r _ => .inr (.inr ⟨rfl, rfl, fun a ha z' => ?_, fun k z h => ?_, fun k z h => ?_,
        fun p => ((Log.get_cons_ne (by simp) _ _).trans (g4 p)).trans (Log.get_cons_ne (by simp) _ _).symm⟩)
      · have := hm a ha (n, n') (.head _)
        obtain ⟨a, a'⟩ := a
        by_cases e : a = n ∧ z' = z
        · obtain ⟨rfl, rfl⟩ := e
          obtain rfl : a' = n' := this.1 rfl
          exact (Log.get_cons_self ..).trans (Log.get_cons_self ..).symm
        · exact ((Log.get_cons_ne (by simpa [← show a = n ↔ a' = n' from this] using e) _ _).trans
            (g1' _ ha z')).trans (Log.get_cons_ne (by simpa using e) _ _).symm
      · exact (Log.get_cons_ne (by simp [(h _ (.head _)).symm]) _ _).trans
          (g2 k z fun a ha => h a (.tail _ ha))
      · exact (Log.get_cons_ne (by simp [(h _ (.head _)).symm]) _ _).trans
          (g3 k z fun a ha => h a (.tail _ ha))
    · refine .map_iff (ro_lift (D := D) (D' := D') (q := .inr p) (q' := .inr p) id
        ((PMF.map_id _).trans (unif_eq ..)) (by simpa using g4 p) ?_ ?_)
      · exact fun _ _ => .inr (.inr ⟨rfl, rfl, g1, g2, g3, g4⟩)
      refine fun r _ => .inr (.inr ⟨rfl, rfl, fun a ha z => ((Log.get_cons_ne (by simp) _ _).trans
        (g1 a ha z)).trans (Log.get_cons_ne (by simp) _ _).symm,
        fun k z h => (Log.get_cons_ne (by simp) _ _).trans (g2 k z h),
        fun k z h => (Log.get_cons_ne (by simp) _ _).trans (g3 k z h), fun p' => ?_⟩)
      by_cases e : p' = p
      · subst e; exact (Log.get_cons_self ..).trans (Log.get_cons_self ..).symm
      · exact ((Log.get_cons_ne (by simpa using e) _ _).trans (g4 p')).trans
          (Log.get_cons_ne (by simpa using e) _ _).symm

end Sylvanite.Pw
