import Glaze.Game.Quantum.Proof.Tosses.SecretsBase
/-! # Secrets of late commitments: the two ends, where cells that are read once are draws -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Secret
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks (Lock fixed_via half half_off half_some half_none won good averages_won averages_kept' Embeds won_ne_top)
open scoped ENNReal
variable {P : Plan}
theorem sure {σ τ ρ : Type} {Q : σ → τ → Prop} {u : PMF (ρ × σ)} {u' : PMF (ρ × τ)} {r s t} (e : u = .pure (r, s)) (e' : u' = .pure (r, t))
    (h : Q s t) : Lock Q u u' := e ▸ e' ▸ Lock.pure h

/-! ## The real host, with secrets in cells -/
/-- The cell of a site is the commitment under its secret. -/
def sowing : (z : Cel P) → Prog (Cel P) Cel.Ans z.Ans
  | .own a => .ask (.name a) fun r => .ask (.hash (.commit a.1 a.2 r)) .ret
  | z => call z
def isName : Cel P → Prop | .name _ => True | _ => False
structure Sown (s : State P) (u : State P × Tab (Cel.Ans (P := P))) : Prop where
  written : ∀ x, written u.1 x = written s x
  blank : ∀ x, Secret.written s x = none
  done : u.1.done = s.done
  free : ∀ a, u.1.vowed a = none → s.vowed a = none ∧ u.2 (.name a) = none
  told : ∀ a c r, u.1.vowed a = some (c, some r) → s.vowed a = some (c, some r)
  held : ∀ a c, u.1.vowed a = some (c, none) → ∃ r, s.vowed a = some (c, some r) ∧ u.2 (.name a) = some r
theorem written_bound (z : State P) (a c o x) : written (bound z a c o) x = written z x := by cases x <;> rfl
theorem Sown.bound {s z T T'} (h : Sown (P := P) s (z, T)) (a c r o) (hT : ∀ b ≠ a, T' (.name b) = T (.name b))
    (ho : o = some r ∨ o = none ∧ T' (.name a) = some r) : Sown (bound s a c (some r)) (bound z a c o, T') := by
  refine ⟨fun x => by simp only [written_bound]; exact h.written x, fun x => by simp only [written_bound]; exact h.blank x, h.done, fun b => ?_,
    fun b c' r' => ?_, fun b c' => ?_⟩ <;> by_cases e : b = a <;> simp only [Secret.bound, e, update_self, update_of_ne, ne_eq, not_false_eq_true]
  · nofun
  · rw [hT b e]; exact h.free b
  · rintro ⟨⟩; rcases ho with ⟨⟨⟩⟩ | ⟨⟨⟩, -⟩; rfl
  · exact h.told b c' r'
  · rintro ⟨⟩; rcases ho with ⟨⟨⟩⟩ | ⟨-, t⟩; exact ⟨r, rfl, e ▸ t⟩
  · rw [hT b e]; exact h.held b c'
theorem sown_step (g : (z : Cel P) → z.Ans) (x : Call P) (s u) (h : Sown s u) : Lock Sown (fixed (fun x => g (.hash x)) (host (direct P) true x s))
    (Common.under (half isName Cel.law g) (fun x s => (keyed x s).via sowing) x u) := by
  obtain ⟨z, T⟩ := u
  have l (x : Hash P) : fixed (fun x => g (.hash x)) (answer (direct P) s x) = .pure (g (.hash x)) := by
    rw [answer_direct, told_fixed (f := fun x => g (.hash x)) (fun _ => rfl), h.blank]; rfl
  have r (T) (x : Hash P) : lawWith (half isName Cel.law g) ((answer ((direct P).via up) z x).via sowing) T = .pure (g (.hash x), T) := by
    rw [answer_via, told, show written z x = none from (h.written x).trans (h.blank x)]
    exact (lawWith_call _ (Cel.hash x) T).trans (half_off (c := isName) id)
  rcases x with x | ⟨a, j⟩ | ⟨a, j, k⟩ | ⟨a, k, o⟩
  · rw [host_G, fixed_told l, under_told (r T) (h := fun x s => (keyed x s).via sowing) (x := Call.G x) (p := call x) (o := id) (n := fun _ => z) (by
      simp only [keyed]; rw [host_G, Common.via_map, via_via]; rfl)]
    exact Lock.map _ fun _ => h
  · rcases e : z.vowed (a, j) with _ | ⟨c, _ | o⟩
    · have e' := (h.free _ e).1
      simp only [host, e', true_or, if_true]
      rw [vow_eq, fixed_told l]
      by_cases t : j ∈ P.late a
      · simp only [Common.under, keyed, e, if_pos t]
        show Lock _ (((Common.unif P.M).bind _).map _) (((Common.unif P.M).bind _).map _)
        rw [PMF.map_bind, PMF.map_bind]
        refine Lock.bind _ fun x => ?_
        show Lock _ (((Common.unif P.Rnd).bind _).map _) (((half isName Cel.law g (.name (a, j)) T).bind _).map _)
        rw [half_none (c := isName) (by trivial) (h.free _ e).2, PMF.bind_map, PMF.map_bind, PMF.map_bind]
        refine Lock.bind _ fun o => ?_
        show Lock _ _ (((half isName Cel.law g (.hash (.commit a j o)) _).bind _).map _)
        rw [half_off (c := isName) id, PMF.pure_bind]
        exact sure (PMF.pure_map ..) (PMF.pure_map ..) (h.bound _ _ o none (fun b e => by simp [e]) (.inr ⟨rfl, by simp⟩))
      · rw [under_told (r T) (h := fun x s => (keyed x s).via sowing) (x := Call.commit a j) (p := vowing a j) (o := (·.1)) (n := fun y => bound z (a, j) y.1 (some y.2)) (by
          simp only [keyed, e, if_neg t]; rw [vow_eq, Common.via_map, via_via])]
        exact Lock.map _ fun y => h.bound _ _ _ _ (fun _ _ => rfl) (.inl rfl)
    · obtain ⟨o, e', -⟩ := h.held _ _ e
      exact sure (r := c) (by simp only [host, e']; rfl) (by simp only [Common.under, keyed, e]; exact PMF.pure_map ..) h
    · exact sure (r := c) (by simp only [host, h.told _ _ _ e]; rfl) (by simp only [Common.under, keyed, e]; exact PMF.pure_map ..) h
  · rcases e : z.vowed (a, j) with _ | ⟨c, _ | o⟩
    · exact sure (r := default) (by simp only [host, (h.free _ e).1]; rfl) (by simp only [Common.under, keyed, e]; exact PMF.pure_map ..) h
    · obtain ⟨o, e', t⟩ := h.held _ _ e
      refine sure (r := o) (s := s) (t := (bound z (a, j) c (some o), T)) (by simp only [host, e']; rfl) ?_ ?_
      · simp only [Common.under, keyed, e]
        show ((half isName Cel.law g (.name (a, j)) T).bind _).map _ = _
        rw [half_some (c := isName) (by trivial) t, PMF.pure_bind]; exact PMF.pure_map ..
      · have := h.bound (a, j) c o (some o) (T' := T) (fun _ _ => rfl) (.inl rfl)
        rwa [show bound s (a, j) c (some o) = s by rw [bound, ← e', update_eq_self]] at this
    · exact sure (r := o) (by simp only [host, h.told _ _ _ e]; rfl) (by simp only [Common.under, keyed, e]; exact PMF.pure_map ..) h
  · rw [host_read, fixed_told l, under_told (r T) (h := fun x s => (keyed x s).via sowing) (x := Call.read a k o) (p := look (s.done a) a k o) (o := id) (n := fun _ => z) (by
      simp only [keyed]; rw [host_read, Common.via_map, via_via, show z.done = _ from h.done]; rfl)]
    exact Lock.map _ fun _ => h
theorem real_le [Countable P.V] [Countable P.U] (p : Prog (Call P) (Call.Ans P) Bool) : won (hashLaw P) (host (direct P) true) (fun _ => True) p (.init P) ≤
    won Cel.law (fun x s => (keyed x s).via sowing) (fun _ => True) p (.init P) := by
  have e : Embeds (hashLaw P) Cel.law Cel.hash fun _ y => y := ⟨fun _ _ => Cel.hash.inj, fun _ => PMF.map_id _⟩
  exact ((averages_won ..).read e.reads).le' (averages_kept' isName ..) fun g =>
    val_le_rel (fin := good fun _ => True) (fin' := good fun _ => True) Sown (fun _ _ _ _ => le_rfl) (fun x s u F F' r => sown_step g x s u r F F') p
      (.init P) (.init P, fun _ => none)
      ⟨fun _ => rfl, fun x => by cases x <;> rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-! ## Fingerprints and pads of late commitments are draws -/
def isHalf : Hash P ⊕ (P.S × P.Id) ⊕ (P.S × P.Id) → Prop | .inr _ => True | _ => False
structure Halved (u : State P × Tab (Halves P)) (t : State P) : Prop where
  same : u.1 = t
  print : ∀ a, t.vowed a = none → u.2 (.inr (.inl a)) = none
  pad : ∀ a, (∀ c r, t.vowed a ≠ some (c, some r)) → u.2 (.inr (.inr a)) = none
theorem halved_step (g : (z : _) → Halves P z) (x : Call P) (u t) (h : Halved u t) :
    Lock Halved (Common.under (half isHalf (Halves.law P) g) split x u) (fixed (fun x => g (.inl x)) (veiled (direct P) x t)) := by
  obtain ⟨z, T⟩ := u
  obtain rfl : z = t := h.same
  have r (x : Hash P) : fixed (fun x => g (.inl x)) (answer (direct P) z x) = .pure ((written z x).getD (g (.inl x))) := by
    rw [answer_direct, told_fixed (f := fun x => g (.inl x)) (fun _ => rfl)]
  have l (x : Hash P) : lawWith (half isHalf (Halves.law P) g) (answer ((direct P).via left) z x) T = .pure ((written z x).getD (g (.inl x)), T) := by
    rw [answer_via]
    exact told_law (f := fun x => g (.inl x)) (fun x => (lawWith_call _ (Sum.inl x) T).trans (half_off (c := isHalf) id)) z x
  rcases x with x | ⟨a, j⟩ | ⟨a, j, k⟩ | ⟨a, k, o⟩
  · rw [under_told l (h := split) (x := Call.G x) (p := call x) (o := id) (n := fun _ => z) (host_G _ _ false _), show veiled _ (.G x) z = _ from host_G _ _ false _, fixed_told r]
    exact Lock.map _ fun _ => h
  · rcases e : z.vowed (a, j) with _ | c
    swap
    · exact sure (r := c.1) (by simp only [Common.under, split, e]; exact PMF.pure_map ..) (by simp only [veiled, host, e]; rfl) h
    by_cases t : j ∈ P.late a
    · simp only [Common.under, split, veiled, host, e, t, if_true, not_true, or_false, Bool.false_eq_true, if_false]
      show Lock _ (((half isHalf (Halves.law P) g (.inr (.inl (a, j))) T).bind _).map _) ((Common.unif (P.Fp × P.W)).bind _)
      rw [half_none (c := isHalf) (by trivial) (h.print _ e), PMF.bind_map, PMF.map_bind]
      intro F F' le
      rw [mean_bind, mean_bind, mean_unif_prod]
      refine mean_mono _ fun fp _ => ?_
      show mean (((Common.unif P.W).bind _).map _) _ ≤ _
      rw [mean_map, mean_bind]
      refine mean_mono _ fun w _ => ?_
      refine (mean_pure ..).trans_le (.trans (le _ _ _ ⟨rfl, fun b => ?_, fun b => ?_⟩) (Eq.ge (mean_pure ..))) <;> by_cases q : b = (a, j)
      · simp [bound, q]
      · simpa [bound, q] using h.print b
      · intro _; simpa using h.pad b (by simp [q, e])
      · simpa [bound, q] using h.pad b
    · rw [under_told l (h := split) (x := Call.commit a j) (p := vowing a j) (o := (·.1)) (n := fun y => bound z (a, j) y.1 (some y.2)) (by
        simp only [split, e, if_neg t]; exact vow_eq ..)]
      simp only [veiled, host, e, t, not_false_eq_true, or_true, if_true]
      rw [vow_eq, fixed_told r]
      refine Lock.map _ fun y => ⟨rfl, fun b => ?_, fun b => ?_⟩ <;> by_cases q : b = (a, j)
      · simp [bound, q]
      · simpa [bound, q] using h.print b
      · simp [bound, q]
      · simpa [bound, q] using h.pad b
  · rcases e : z.vowed (a, j) with _ | ⟨c, _ | o⟩
    · exact sure (r := default) (by simp only [Common.under, split, e]; exact PMF.pure_map ..) (by simp only [veiled, e]; rfl) h
    · simp only [Common.under, split, veiled, e]
      show Lock _ (((Common.unif P.Rnd).bind _).map _) ((Common.unif P.Rnd).bind _)
      rw [PMF.map_bind]
      refine Lock.bind _ fun o => ?_
      show Lock _ (((half isHalf (Halves.law P) g (.inr (.inr (a, j))) T).bind _).map _) ((Common.unif P.W).bind _)
      rw [half_none (c := isHalf) (by trivial) (h.pad _ (by simp [e])), PMF.bind_map, PMF.map_bind]
      refine Lock.bind _ fun pad => sure (PMF.pure_map ..) rfl ⟨rfl, fun b => ?_, fun b => ?_⟩ <;> by_cases q : b = (a, j)
      · simp [shown, q]
      · simpa [shown, q] using h.print b
      · simp [shown, q]
      · simpa [shown, q] using h.pad b
    · exact sure (r := o) (by simp only [Common.under, split, e]; exact PMF.pure_map ..) (by simp only [veiled, e]; rfl) h
  · rw [under_told l (h := split) (x := Call.read a k o) (p := look (z.done a) a k o) (o := id) (n := fun _ => z) (host_read _ _ false ..), show veiled _ (.read a k o) z = _ from host_read _ _ false ..,
      fixed_told r]
    exact Lock.map _ fun _ => h
theorem split_le [Countable P.V] [Countable P.U] (p : Prog (Call P) (Call.Ans P) Bool) : won (Halves.law P) split (fun _ => True) p (.init P) ≤
    won (hashLaw P) (veiled (direct P)) (fun _ => True) p (.init P) := by
  have e : Embeds (hashLaw P) (Halves.law P) Sum.inl fun _ y => y := ⟨Sum.inl_injective, fun _ => PMF.map_id _⟩
  exact (averages_kept' isHalf ..).le' ((averages_won ..).read e.reads) fun g =>
    val_le_rel (fin := good fun _ => True) (fin' := good fun _ => True) Halved (fun _ _ _ _ => le_rfl) (fun x s u F F' r => halved_step g x s u r F F') p
      (.init P, fun _ => none) (.init P) ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
end Glaze.Game.Quantum.Tossing.Secret
