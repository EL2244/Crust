import OutsideTables.Proof.Wire.Parts.Fixed

/-! # The cells under the names of a batch are drawn at its first hand-off -/
set_option synthInstance.maxSize 4096
noncomputable section
namespace OutsideTables.Wire.Parts
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_seq)
open MoulinTables (Name Item Fp)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (g : Fn R)

def touchL (n : Name) : Work R Unit := tab (.makers n) >>= fun _ => tab (.parts n) >>= fun _ => tab (.seeds n) >>= fun _ => pure ()
def touchR (n : Name) : Work R Unit := hidden (.tokens n) >>= fun _ => mine (.gifts n) >>= fun _ => hidden (.seeds n) >>= fun _ => pure ()
def touchAll (t : Name → Work R Unit) (b : Name) : ℕ → Work R Unit
  | 0 => pure ()
  | k + 1 => touchAll t b k >>= fun _ => t (nameOf b k)
variable (R) in
abbrev Cells := Tab (Cell.Val R)
/-- What the tables hold under a name. -/
def heldL (T : Cells R) (n : Name) := (T (ofTable (.makers n)), T (ofTable (.parts n)), T (ofTable (.seeds n)))
def heldR (T : Cells R) (n : Name) := (T (ofHidden (.tokens n)), T (.inr (.gifts n)), T (ofHidden (.seeds n)))
/-- The cells under a name are undrawn on both sides, or drawn and tied. -/
def At (n : Name) (T T' : Cells R) : Option (Job R) → Prop
  | none => heldL T n = (none, none, none) ∧ heldR T' n = (none, none, none)
  | some J => ∃ l r, heldL T n = (some l.1.1, some l.1.2, some l.2) ∧ heldR T' n = (some r.1.1, some r.1.2, some r.2) ∧ Linked C Cs g J n l r
def Both (job : Name → Option (Job R)) (T T' : Cells R) : Prop := ∀ n, At C Cs g n T T' (job n)
abbrev host := mixed (Cell.law R) Late g

theorem unif_pair {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (K : α → β → PMF γ) :
    (unif α).bind (fun a => (unif β).bind (K a)) = (unif (α × β)).bind fun x => K x.1 x.2 := by
  rw [unif_prod, PMF.bind_bind]; simp only [PMF.bind_map]; rfl
variable {C Cs g}
theorem At.congr {n : Name} {T T' U U' : Cells R} {o} (h : At C Cs g n T T' o) (e : heldL U n = heldL T n) (e' : heldR U' n = heldR T' n) :
    At C Cs g n U U' o := by cases o <;> simpa only [At, e, e'] using h
theorem touch_one (ok : p.Ok) (hC : #C ≤ p.h) (few : #Cs < p.T) {J : Job R} (fits : J.order.Fits) {job : Name → Option (Job R)} {n : Name}
    (hn : job n = none) {T T' : Cells R} (h : Both C Cs g job T T') :
    Coupled (fun r r' => Both C Cs g (update job n (some J)) r.2 r'.2) 1 0 (lawWith (host g) (touchL n) T) (lawWith (host g) (touchR n) T') := by
  obtain ⟨j₀, hj⟩ : (J.order.signers \ Cs).Nonempty := by
    rw [sdiff_nonempty]; exact fun s => absurd (card_le_card s) (by rw [fits.1]; omega)
  obtain ⟨t₀, ht⟩ : ∃ t, p.keeper (.attempt n) t ∉ C := by
    by_contra! a
    have := card_le_card_of_injOn (s := univ) (t := C) _ (fun t _ => a t) (ok.keepers.1 (.attempt n)).injOn
    rw [card_univ, Fintype.card_fin] at this; omega
  have f := h n
  rw [hn, At, heldL, heldR, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at f
  obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := f
  let U (l : Pads p × Strands R) (e : p.Helper → p.Holder → Word) : Cells R :=
    put (put (put T (ofTable (.makers n)) l.1) (ofTable (.parts n)) l.2) (ofTable (.seeds n)) e
  let U' (r : Tokens R × Gifts R) (e : p.Helper → Word) : Cells R :=
    put (put (put T' (ofHidden (.tokens n)) r.1) (.inr (.gifts n)) r.2) (ofHidden (.seeds n)) e
  have eL : lawWith (host g) (touchL n) T = (unif (Pads p × Strands R)).bind fun l => (unif _).bind fun e => .pure ((), U l e) := by
    rw [← unif_pair fun a b => (unif _).bind fun e => PMF.pure ((), U (a, b) e)]
    refine (mixed_fresh _ _ g trivial a₁ _).trans (congrArg₂ PMF.bind (by rfl) (funext fun a => ?_))
    refine (mixed_fresh _ _ g trivial (by rw [put_ne _ _ (by simp), a₂]) _).trans (congrArg₂ PMF.bind (by rfl) (funext fun b => ?_))
    exact (mixed_fresh _ _ g trivial (by rw [put_ne _ _ (by simp), put_ne _ _ (by simp), a₃]) _).trans (congrArg₂ PMF.bind (by rfl) rfl)
  have eR : lawWith (host g) (touchR n) T' = (unif (Tokens R × Gifts R)).bind fun l => (unif _).bind fun e => .pure ((), U' l e) := by
    rw [← unif_pair fun a b => (unif _).bind fun e => PMF.pure ((), U' (a, b) e)]
    refine (mixed_fresh _ _ g trivial b₁ _).trans (congrArg₂ PMF.bind (by rfl) (funext fun a => ?_))
    refine (mixed_fresh _ _ g trivial (by rw [put_ne _ _ (by simp), b₂]) _).trans (congrArg₂ PMF.bind (by rfl) (funext fun b => ?_))
    exact (mixed_fresh _ _ g trivial (by rw [put_ne _ _ (by simp), put_ne _ _ (by simp), b₃]) _).trans (congrArg₂ PMF.bind (by rfl) rfl)
  rw [eL, eR]
  refine coupled_seq (tied_law C _ n hj (mem_sdiff.2 ⟨ok.keepers.2 _ _, ht⟩) ⟨t₀, rfl⟩ (fun a => modq (J.noise n a).1)
    (fun a κ => g (.inr (.oracle (.cover n a (κ + J.ν.token n a).1 ((κ + J.ν.token n a).2 true)))))
    fun a κ => g (.inr (.oracle (.wrap n a (κ + J.ν.token n a).1)))) fun l r t => ?_
  refine coupled_seq (seed_law _ hj) fun e e' s => Coupled.pure fun m => ?_
  by_cases hm : m = n
  · subst hm
    rw [update_self]
    exact ⟨(l, e), (r, e'), by simp [heldL, U], by simp [heldR, U'], t, s⟩
  · rw [update_of_ne hm]
    exact (h m).congr (by simp [heldL, U, hm]) (by simp [heldR, U', hm])
/-- The jobs by the names of items, once the first `k` names of the batch `b` are drawn. -/
def upTo (job : Name → Option (Job R)) (b : Name) (J : Job R) (k : ℕ) (n : Name) : Option (Job R) :=
  if n.unpair.1 = b ∧ n.unpair.2 < k then some J else job n
theorem touch_all (ok : p.Ok) (hC : #C ≤ p.h) (few : #Cs < p.T) {J : Job R} (fits : J.order.Fits) {job : Name → Option (Job R)} {b : Name}
    (hb : ∀ i, job (nameOf b i) = none) {T T' : Cells R} (h : Both C Cs g job T T') (k : ℕ) :
    Coupled (fun r r' => Both C Cs g (upTo job b J k) r.2 r'.2) 1 0 (lawWith (host g) (touchAll touchL b k) T) (lawWith (host g) (touchAll touchR b k) T') := by
  induction k with
  | zero => exact Coupled.pure fun n => by simpa [upTo] using h n
  | succ k ih =>
    rw [touchAll, touchAll, lawWith_seq, lawWith_seq]
    refine coupled_seq ih fun r r' h => (touch_one ok hC few fits (n := nameOf b k) (by simp [upTo, hb]) h).mono (fun _ _ h => ?_) le_rfl le_rfl
    convert h using 1
    funext n
    by_cases e : n = nameOf b k
    · subst e; simp [upTo]
    · have : ¬ (n.unpair.1 = b ∧ n.unpair.2 = k) := fun h => e (by rw [← h.1, ← h.2, nameOf, Nat.pair_unpair])
      rw [update_of_ne e, upTo, upTo]
      exact if_congr (by omega) rfl rfl
/-- Under a tied name the cells are drawn, and the laid functions are tied. -/
theorem At.laid {n : Name} {T T' : Cells R} {J} (h : At C Cs g n T T' (some J)) :
    (T (ofTable (.makers n)) ≠ none ∧ T (ofTable (.parts n)) ≠ none ∧ T (ofTable (.seeds n)) ≠ none) ∧
    (T' (ofHidden (.tokens n)) ≠ none ∧ T' (.inr (.gifts n)) ≠ none ∧ T' (ofHidden (.seeds n)) ≠ none) ∧
    Linked C Cs g J n (leftOf (lay Late g T) n) (rightOf (lay Late g T') n) := by
  obtain ⟨l, r, a, b, h⟩ := h
  simp only [heldL, heldR, Prod.mk.injEq] at a b
  refine ⟨by simp [a], by simp [b], ?_⟩
  convert h using 1
  · simp [leftOf, lay, Late, a]
  · simp [rightOf, lay, Late, b]

end OutsideTables.Wire.Parts
