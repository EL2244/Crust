import Proof.ManyKeys.StepOne
/-! The signer's answers in terms of the cells, and what the past calls have fixed. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys.Key
open Scheme
variable {V : Type} {K : Key V}

/-- The number of the first stateless request for `m` that was answered. -/
def slotL : K.Past → K.Msg → Option (Fin K.limit)
  | [], _ => none
  | e :: s, m => (slotL s m).or (if h : e.1 = .signL m ∧ count s < K.limit then some ⟨_, h.2⟩ else none)
/-- The one-time key `p` signed `m`. -/
def SlotF : K.Past → K.KF → K.Msg → Prop
  | [], _, _ => False
  | e :: s, p, m => SlotF s p m ∨ e.1 = .signF p m ∧ K.Live (.inr p) ∧ ¬ Used s p
def Queried (s : K.Past) (i : K.In) : Prop := ∃ e ∈ s, e.1 = .query i

variable {e : Σ c, K.Answer c} {s : K.Past}
theorem dem_cons : Demanded (e :: s) ↔ e.1 = .demand ∨ Demanded s := by simp [Demanded]
theorem queried_cons {i} : Queried (e :: s) i ↔ e.1 = .query i ∨ Queried s i := by simp [Queried]
theorem used_cons {p} : Used (e :: s) p ↔ (∃ m, e.1 = .signF p m) ∨ Used s p := by simp [Used]
theorem count_cons : count (e :: s) = count s + if ∃ m, e.1 = .signL m then 1 else 0 := by
  simp [count, List.countP_cons]
theorem slotL_mono {m j} (h : slotL s m = some j) : slotL (e :: s) m = some j := by simp [slotL, h]
theorem slotL_none {m} (h : slotL (e :: s) m = none) : slotL s m = none := by
  cases k : slotL s m with
  | none => rfl
  | some j => rw [slotL_mono k] at h; cases h
theorem slotL_new {m a} (h : count s < K.limit) : ∃ j, slotL (⟨.signL m, a⟩ :: s) m = some j := by
  cases k : slotL s m <;> simp [slotL, k, h]
theorem Ok.mem {bad : K.Past → K.Call → Prop} (h : Ok bad s) (he : e ∈ s) : ∃ s', s' <:+ s ∧ ¬ bad s' e.1 := by
  induction s with
  | nil => cases he
  | cons e' s ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨s, List.suffix_cons .., h.2⟩
    · exact (ih h.1 he).imp fun _ k => ⟨k.1.trans (List.suffix_cons ..), k.2⟩
theorem Demanded.suffix {s' : K.Past} (h : Demanded s') (k : s' <:+ s) : Demanded s :=
  h.imp fun _ h => ⟨k.subset h.1, h.2⟩
theorem slotL_suffix {s' : K.Past} {m} (k : s' <:+ s) (h : slotL s m = none) : slotL s' m = none := by
  obtain ⟨l, rfl⟩ := k
  induction l with
  | nil => exact h
  | cons e l ih => exact ih (slotL_none h)
theorem SlotF.suffix {s' : K.Past} {p m} (h : SlotF s' p m) (k : s' <:+ s) : SlotF s p m := by
  obtain ⟨l, rfl⟩ := k
  induction l with
  | nil => exact h
  | cons e l ih => exact .inl ih

namespace Cells
variable (ω : K.Cells)
def gr (k : K.KL ⊕ K.KF) (x : V ⊕ K.DF) := grind (K := K) ⟨ω.seed, ω.bg⟩ k x
def lay (k : K.KL ⊕ K.KF) (y : Option (Fin K.counters) × V) : K.Layer := (y.1, (order k y.2).map ω.val)
def sigL (r : K.RL) (d : K.DL) : Option K.Sig :=
  ((K.route d).mapM fun k => (ω.gr (.inl k) (.inl (ω.val (K.signs k)))).map (ω.lay (.inl k))).map
    (.stateless r ((K.opens d).map ω.val ++ K.pad d))
def sigF (p : K.KF) (r : K.RF) (d : K.DF) : Option K.Sig :=
  ((ω.gr (.inr p) (.inr d)).map (ω.lay (.inr p))).map (.stateful p r)

theorem finishL_world (r d) : finishL ω.world r d = ω.sigL r d := by
  simp only [finishL, signLayer, val_world]; rfl
theorem table_hashF_ne {r p b} (h : ∀ m, b = K.bind .hashF ω.roots m → r ≠ ω.rf p m) :
    ω.table (.hashF r p b) = ω.bg (.hashF r p b) := dite_eq_right fun ⟨m, a, b⟩ => h m a b
theorem table_prfL_ne {ω : K.Cells} {z b j} (h : z ≠ ω.seed K.seedL) : ω.table (.prfL z b j) = ω.bg (.prfL z b j) :=
  dite_eq_right fun k => h k.1
theorem table_prfF_ne {ω : K.Cells} {z p b} (h : z ≠ ω.seed K.seedF) : ω.table (.prfF z p b) = ω.bg (.prfF z p b) :=
  dite_eq_right fun k => h k.1
theorem table_prf_ne {ω : K.Cells} {z a} (h : z ≠ ω.seed (K.seedV a)) : ω.table (.prf z a) = ω.bg (.prf z a) :=
  dite_eq_right fun k => h k.1
theorem hashL_eq (r m) : ω.hashL r (K.bind .hashL ω.roots m) = if r = ω.rl m then (ω.dl m).1 else ω.row m r := by
  have h : ∃ m', K.bind .hashL ω.roots m = K.bind .hashL ω.roots m' := ⟨m, rfl⟩
  simp only [hashL]; rw [dite_eq_left h, ← (K.bind ..).injective h.choose_spec]
theorem signF_world (p m) : signF ω.world p m = ω.sigF p (ω.rf p m) (ω.df p m) := by
  have a : ω.world.H (.prfF (ω.world.seed K.seedF) p (K.bind .prfF ω.roots m)) = _ := ω.table_prfF p m
  have b : ω.world.H (.hashF (ω.rf p m) p (K.bind .hashF ω.roots m)) = _ := ω.table_hashF p m
  unfold signF
  rw [roots_world]
  dsimp only
  rw [a, b]
  simp only [signLayer, val_world]; rfl

theorem hidden_signL (s m) : ω.hidden s (.signL m) =
    if count s < K.limit then (ω.sigL (ω.rl m) (ω.dl m), false) else (none, false) := by
  simp only [hidden, finishL_world]
theorem hidden_signF (s p m) : ω.hidden s (.signF p m) =
    if K.Live (.inr p) ∧ ¬ Used s p then ω.sigF p (ω.rf p m) (ω.df p m) else none := by
  simp only [hidden, answer, signF_world]
theorem hidden_pub (s) : ω.hidden s .pub = ω.roots := roots_world ω
end Cells
end Upgrade.ManyKeys.Key
