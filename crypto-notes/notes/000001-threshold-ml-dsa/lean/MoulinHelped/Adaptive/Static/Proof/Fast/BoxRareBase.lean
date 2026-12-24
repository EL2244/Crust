-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxRareBase`.
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief.Hid
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {b : Box G} {c x : Call G} {d : Transcript G} {j h : Party G} {s n : Transcript G → Vals}

def Lead (d : Transcript G) (j : Party G) : Prop := (honest d).min = some j
theorem Lead.mem (e : Lead d j) : j ∈ honest d := mem_of_min e
theorem Lead.uniq (e : Lead d j) (e' : Lead d h) : j = h := Option.some.inj (e.symm.trans e')
theorem exists_lead (hj : j ∈ honest d) : ∃ h, Lead d h := min_of_mem hj
theorem lead_congr {d' : Transcript G} (e : d.task = d'.task) : Lead d j ↔ Lead d' j := by unfold Lead honest; rw [e]
def atLead (s : Transcript G → Vals) (d : Transcript G) (j : Party G) : Vals := if Lead d j then s d else 0
def shift (s n : Transcript G → Vals) (b : Box G) : Box G := { b with
  pads := fun d => (b.pads d).map (· + atLead s d), marks := fun j d => (b.marks j d).map (· + atLead s d j), notes := b.notes + n }
theorem lead_add (s s' : Transcript G → Vals) : atLead (s + s') d = atLead s d + atLead s' d := by
  funext j; simp only [atLead, Pi.add_apply]; split_ifs <;> simp
theorem shift_add (s s' n n' : Transcript G → Vals) : shift (s + s') (n + n') b = shift s' n' (shift s n b) := by
  simp only [shift, lead_add, Option.map_map, add_assoc, Box.mk.injEq, and_true]
  exact ⟨funext fun d => by congr 1; funext f; simp [add_assoc], funext₂ fun j d => by congr 1; funext f; simp [add_assoc]⟩
theorem shift_zero : shift 0 0 b = b := by
  have e (d : Transcript G) : atLead 0 d = 0 := funext fun j => by simp [atLead]
  simp [shift, e]
theorem shift_Last : (shift s n b).Last c ↔ b.Last c := by simp [Box.Last, shift]
theorem shift_last (e : ¬ Lead c.dg c.seat ∨ s (back c.dg 1) = 0) : (shift s n b).last c = b.last c := by
  have : atLead s (back c.dg 1) c.seat = 0 := by
    unfold atLead; split_ifs with l
    exacts [e.resolve_left (not_not.2 l), rfl]
  simp [Box.last, shift, this]
theorem shift_err (k : ℕ) : (shift s n b).err c k = b.err c k - n (back c.dg (k + 1)) := by
  simp only [Box.err, shift, Pi.add_apply]; abel
theorem sum_sent (hs : s c.dg = 0 ∨ (b.pads c.dg).isSome) (l : Lead c.dg h) :
    ∑ j ∈ (honest c.dg).erase c.seat, (((shift s n b).pads c.dg).getD 0) j =
      ∑ j ∈ (honest c.dg).erase c.seat, ((b.pads c.dg).getD 0) j + if h = c.seat then 0 else s c.dg := by
  have e : ((shift s n b).pads c.dg).getD 0 = (b.pads c.dg).getD 0 + atLead s c.dg := by
    rcases hp : b.pads c.dg with _ | f
    · have : s c.dg = 0 := hs.resolve_right (by simp [hp])
      funext j; simp [shift, hp, atLead, this]
    · simp [shift, hp]
  simp only [e, Pi.add_apply, sum_add_distrib]
  congr 1
  have o (j) : atLead s c.dg j = if j = h then s c.dg else 0 := if_congr ⟨fun e => e.uniq l, fun e => e ▸ l⟩ rfl rfl
  simp only [o, sum_ite_eq', mem_erase, l.mem, and_true]
  split_ifs with a a' <;> first | rfl | exact absurd a' a
def msg (c : Call G) (b : Box G) (u v : Vals) : Vals :=
  if b.Last c then c.all + v - ∑ j ∈ (honest c.dg).erase c.seat, ((b.pads c.dg).getD 0) j else u
theorem sends_shift {u v u₀ v₀ w w' : Vals} (hs : s c.dg = 0 ∨ (b.pads c.dg).isSome) (hw : ¬ Lead c.dg c.seat → w = s c.dg)
    (hy : msg c (shift s n b) u v = msg c b u₀ v₀ + if Lead c.dg c.seat then w else 0)
    (hn : if b.Last c then v = v₀ + w' else w' = n c.dg)
    (hv : c.shown (msg c (shift s n b) u v + c.named) = c.shown (msg c b u₀ v₀ + c.named)) :
    (shift s n b).sends c u v = ((b.sends c u₀ v₀).1, shift (update s c.dg w) (update n c.dg w') (b.sends c u₀ v₀).2) := by
  have o {d} (e : d ≠ c.dg) : atLead (update s c.dg w) d = atLead s d := funext fun j => by simp [atLead, e]
  have o' {j} (e : j ≠ c.seat) : atLead (update s c.dg w) c.dg j = atLead s c.dg j := by
    unfold atLead; split_ifs with l
    · rw [update_self, hw fun l' => e (l.uniq l')]
    · rfl
  have o'' : atLead (update s c.dg w) c.dg c.seat = if Lead c.dg c.seat then w else 0 := by simp [atLead]
  refine Prod.ext (congrArg some hv) ?_
  show Box.mk (update (shift s n b).pads c.dg (some (update (((shift s n b).pads c.dg).getD 0) c.seat (msg c (shift s n b) u v))))
    (update (shift s n b).marks c.seat (update ((shift s n b).marks c.seat) c.dg (some (msg c (shift s n b) u v + c.named))))
    (if (shift s n b).Last c then update (shift s n b).notes c.dg (c.true' + v) else (shift s n b).notes) b.guards =
    shift _ _ (Box.mk (update b.pads c.dg (some (update ((b.pads c.dg).getD 0) c.seat (msg c b u₀ v₀))))
      (update b.marks c.seat (update (b.marks c.seat) c.dg (some (msg c b u₀ v₀ + c.named))))
      (if b.Last c then update b.notes c.dg (c.true' + v₀) else b.notes) b.guards)
  rw [hy, shift_Last]
  simp only [shift, Box.mk.injEq, and_true]
  refine ⟨funext fun d => ?_, funext₂ fun j d => ?_, funext fun d => ?_⟩
  · by_cases e : d = c.dg
    · subst e
      simp only [update_self, Option.map_some, Option.some.injEq]
      funext j
      by_cases ej : j = c.seat
      · subst ej; simp only [update_self, Pi.add_apply, o'']
      · simp only [update_of_ne ej, Pi.add_apply, o' ej]
        rcases hp : b.pads c.dg with _ | f
        · have : s c.dg = 0 := hs.resolve_right (by simp [hp])
          simp [atLead, this]
        · simp
    · simp only [update_of_ne e, o e]
  · by_cases ej : j = c.seat
    · subst ej
      by_cases e : d = c.dg
      · subst e; simp only [update_self, Option.map_some, o'']; congr 1; abel
      · simp only [update_self, update_of_ne e, o e]
    · simp only [update_of_ne ej]
      by_cases e : d = c.dg
      · subst e; rw [o' ej]
      · rw [o e]
  · by_cases e : d = c.dg
    · subst e; split_ifs at hn ⊢ <;> simp [hn, add_assoc]
    · split_ifs <;> simp [update_of_ne e]

abbrev Noise (G : Setup) := Fin G.maxRuns → Fin 32 → Fin 8 → Fq
def Noise.at (δ : Noise G) (no τ e : ℕ) : Fq := nth (nth (nth δ no) τ) e
def tryAt (c : Call G) (k : ℕ) : ℕ := c.live.getD (k / (8 * #c.dg.task.signers)) 0
def vec (c : Call G) (A : ℕ → Prop) (δ : Noise G) : Vals := ofQ fun k =>
  if c.Own k ∧ A (tryAt c k) then δ.at c.no (tryAt c k) (k % (8 * #c.dg.task.signers) / #c.dg.task.signers) else 0
theorem vec_fst (A δ k) : (vec c A δ k).1 = 0 := rfl
theorem vec_off {A δ k} (h : ¬ (c.Own k ∧ A (tryAt c k))) : (vec c A δ k).2 = 0 := if_neg h
theorem vec_split (A B : ℕ → Prop) (δ : Noise G) : vec c A δ = vec c (fun τ => A τ ∧ B τ) δ + vec c (fun τ => A τ ∧ ¬ B τ) δ := by
  funext k
  refine Prod.ext (add_zero _).symm ?_
  by_cases h1 : c.Own k <;> by_cases h2 : A (tryAt c k) <;> by_cases h3 : B (tryAt c k) <;> simp [vec, ofQ, h1, h2, h3]
theorem tryAt_mem {k} (h : c.Own k) : tryAt c k ∈ c.live := by
  have : k / (8 * #c.dg.task.signers) < c.live.length := Nat.div_lt_of_lt_mul h.1
  rw [tryAt, List.getD_eq_getElem _ _ this]; exact List.getElem_mem _
theorem vec_congr {A} {δ δ' : Noise G} (h : ∀ τ ∈ c.live, A τ → ∀ e, δ.at c.no τ e = δ'.at c.no τ e) : vec c A δ = vec c A δ' := by
  funext k
  refine Prod.ext rfl ?_
  simp only [vec, ofQ]
  split_ifs with o
  exacts [h _ (tryAt_mem o.1) o.2 _, rfl]
theorem own_lt (F : c.Formed) {k} (h : c.Own k) : k < 2 ^ 21 := by
  have h1 := h.1
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 F.seat.2) (live_length F)
  omega
def flat (v : Vals) : Flat := fun k => v k
theorem nth_add_flat (F : c.Formed) (u : Flat) (A δ) : nth (u + flat (vec c A δ)) = nth u + vec c A δ := by
  funext k
  simp only [nth_eq, Pi.add_apply, flat]
  split_ifs with h
  · rfl
  · rw [zero_add]; exact Prod.ext rfl (vec_off fun o => h (own_lt F o.1)).symm
end MoulinHelped.Adaptive.Brief.Hid
