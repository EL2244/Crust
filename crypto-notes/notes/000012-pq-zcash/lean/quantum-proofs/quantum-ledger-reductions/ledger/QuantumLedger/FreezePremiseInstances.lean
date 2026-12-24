import QuantumLedger.TreeWordToy
import QuantumLedger.LedgerStatements
/-! The premise of Frz and the tests Beside, in the toy of TreeWordToy with room for three forms in a block. -/
open Classical TapeTheorems
set_option linter.deprecated false
namespace BindingLedger.FreezeToy
open Par Toy Toy.Tm

abbrev R : Par Tm := { Q true with dN := 5, dF := 4, room := 6, fitN := by decide, fitF := by decide }
instance (x y : Slot) : Decidable (R.Passes x y) := by unfold Passes; infer_instance
theorem valid {len} {ch : List R.Mined} (e : ∀ x ∈ ch, x.Ok) (h : ch.Pairwise (·.t ≤ ·.t) ∧ (∀ x ∈ ch, x.t < len) ∧
    (slots ch).Pairwise R.Passes ∧ ∀ t < len, load ch t ≤ 6) : Valid len ch :=
  ⟨h.1, h.2.1, e, h.2.2.1, fun t => if c : t < len then h.2.2.2 t c else by
    rw [load, List.filter_eq_nil_iff.mpr fun x hx => by have := h.2.1 x hx; simp; omega]; exact Nat.zero_le _⟩

def A : R.Acct := ⟨11, z 12, fun u => 20 + u, fun u => 30 + u, fun u => 40 + u, fun u => 40 + u, 50⟩
/-- Deposit number k. -/
def dep (k : ℕ) : R.Req := ⟨2, -10, [k], 60 + k, 10, 1, 9, fun _ => none, fun _ => .fill (61, z 61, 61) 65 (0, 0, 62 + k)⟩
def fd (k l : ℕ) : R.Form := (dep k).form A (70 + 2 * k + ·) l 1
def q0 : R.Ports := (dep 0).ports A (70 + 2 * 0 + ·) 0 1 (sgn 11 (R.tid ((dep 0).sd A))) 80 81 (82 + ·)
def n0 : R.InR := (dep 0).change A 1
def sp : R.Req := ⟨2, 0, [], 63, 4, 2, 9, fun i => if i = 1 then some n0 else none, fun _ => .pay (A.ak 1) (A.N 1) (A.ek 1) 5 64 () ()⟩
def V : View R := ⟨8, [(⟨0, fd 0 0⟩, q0)], 1, fun _ => A, [(0, dep 0)], [A.op n0]⟩
/-- Spend the change of deposit 0 in block 8, between deposits 1 and 2. -/
def J : Job R := ⟨0, sp, 6, 1, [⟨8, fd 1 7⟩], [⟨8, fd 2 8⟩], fun i t => 100 * (i + 1) + t, 85, 86, (87 + ·), 11, z 12,
  sgn 11 (R.tid (sp.sd A))⟩

theorem in1 {i y} (h : sp.ins i = some y) : i = 1 ∧ y = n0 := by
  simp only [sp] at h; split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩
theorem ok0 : (dep 0).Ok :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ _ _ h => (by cases h), by decide, by decide⟩
theorem m0 : (⟨0, fd 0 0⟩ : R.Mined).Ok := by okay
theorem m1 : (⟨8, fd 1 7⟩ : R.Mined).Ok := by okay
theorem m2 : (⟨8, fd 2 8⟩ : R.Mined).Ok := by okay
theorem premise : J.Premise V fun _ => False :=
  ⟨⟨by decide, id⟩, ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
      fun _ _ _ h => by rw [(in1 h).2]; decide +kernel, by decide, by decide⟩,
    by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide, by decide,
    fun _ _ _ h => ⟨0, by rw [(in1 h).2]; decide +kernel⟩, fun _ _ _ _ _ _ h h' _ => (in1 h).1.trans (in1 h').1.symm⟩, by decide,
    fun _ _ _ h => (in1 h).2 ▸ List.mem_cons_self,
    fun _ _ _ _ _ h _ _ _ _ _ => by obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2; nofun,
    fun _ _ _ _ => rfl, rfl⟩
def coins : ℕ → ℕ := (J.s V).getD id
theorem found : J.s V = some coins := by
  obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (J.s V).isSome = true)
  rw [coins, h]; rfl
theorem beside : Beside V.len V.ch J.B1 J.B2 (J.form V coins) :=
  ⟨valid (List.forall_mem_cons.mpr ⟨m0, List.forall_mem_cons.mpr ⟨m1, fun _ h => List.mem_singleton.mp h ▸ m2⟩⟩)
    (by decide +kernel), by decide, by decide +kernel, by decide +kernel, by decide, rfl⟩

/-- All hypotheses of no_double_spend hold for a job that meets the premise of Frz, with a real input and a form on each
side in the next block. The theorem then gives a valid block of three forms. -/
theorem freeze_premise_met : R.Bind ∧ V.Clean ∧ ¬ V.Clr (J.wide V) (J.short V) ∧ ¬ V.Fls ∧ (∀ s, ¬ V.Flagged s) ∧
    J.Premise V (fun _ => False) ∧ J.r.ins 1 = some n0 ∧ J.s V = some coins ∧
    Beside V.len V.ch J.B1 J.B2 (J.form V coins) ∧ J.Succeeds V ∧ Valid 9 (J.next V coins) ∧ (J.next V coins).length = 4 := by
  have bind : R.Bind := fun _ _ _ e => by simp at e; rw [e]
  have nc : ∀ C : List R.Cl, ¬ Col R.cut C := fun _ ⟨_, _, _, _, _, _, ne, e⟩ => ne (hh_inj e)
  obtain ⟨⟨w0, h0⟩, t0⟩ := witness_exists (valid (len := 0) (ch := []) (by simp) (by decide)) (A := A) (r := dep 0) (l := 0) (fee := 1)
    ⟨ok0, by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide, by decide, fun _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ h => by cases h⟩ (by decide) (by simp) 11 (z 12) (sgn 11 (R.tid ((dep 0).sd A))) (fun _ _ _ _ => rfl) rfl
    (70 + 2 * 0 + ·) 80 81 (82 + ·) (by simp [F, slots])
  rw [← fd, ← q0] at h0 t0
  have cl : V.Clean := ⟨valid (fun _ h => List.mem_singleton.mp h ▸ m0) (by decide +kernel), ⟨by decide, by decide⟩,
    fun _ h => List.mem_singleton.mp h ▸ t0, fun _ h => List.mem_singleton.mp h ▸ ok0, by unfold Opening.Fits; decide +kernel⟩
  have w := View.witnessed (V := V) bind (fun _ => w0) (fun _ h => List.mem_singleton.mp h ▸ h0) fun _ _ => nc _
  have cr : ¬ V.Clr (J.wide V) (J.short V) := fun c => c.elim (nc _) fun ⟨_, ha, _, hb, _, _, ne, e⟩ => ne (hh_inj
    ((by decide +kernel : ∀ x ∈ (V.short ++ J.short V).map hh, ∀ y ∈ (V.short ++ J.short V).map hh, R.bits x = R.bits y → x = y)
      _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) e))
  have su : J.Succeeds V := by_contra fun c => by
    rcases (LedgerResults.no_double_spend bind cl J _ cr (w true).1 (w true).2).2.2.2 ⟨premise, c⟩ with
      ⟨b, hb, -, _, -, x, hx, _, -, -, n⟩ | ⟨i, -, t, -, t', -, ne, e⟩
    · obtain rfl := List.mem_singleton.mp hx
      obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
      exact n ⟨_, List.mem_cons_self, rfl⟩
    · exact ne (Nat.add_left_cancel e)
  refine ⟨bind, cl, cr, (w true).1, fun s => (w s).2, premise, rfl, found, beside, su, ?_, rfl⟩
  obtain ⟨s, h, -, -, v⟩ := su
  obtain rfl := Option.some.inj (found.symm.trans h)
  exact (v beside).1
end BindingLedger.FreezeToy
