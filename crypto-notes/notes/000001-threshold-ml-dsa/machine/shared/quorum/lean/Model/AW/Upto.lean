import Model.AW.Safe
import Model.PW.ShutA
/-! The frame of step En, and its tables. -/
namespace E2E.AW
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab
section
variable {U A α β : Type} (u : U)
/-- The value g, or 1 at a hit. -/
noncomputable def upto (g : α → Rat) : Prog (((U → Bool) × Nat) × (U → A)) A α → Rat
  | .ret a => g a
  | .ask q k => if q.1.1 u then 1 else upto g (k (q.2 u))
  | .coin d k => d.E fun b => upto g (k b)
theorem upto_bind (g : β → Rat) (T : Prog (((U → Bool) × Nat) × (U → A)) A α) (f) : upto u g (T.bind f) = upto u (fun a => upto u g (f a)) T := by
  induction T with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, upto, ih]
  | coin d k ih => simp only [Prog.bind, upto, ih]
theorem upto_le (g : α → Rat) (h : ∀ a, 0 ≤ g a) (T : Prog (((U → Bool) × Nat) × (U → A)) A α) :
    upto u g T ≤ (T.run (fun (_ : Unit) q => .pure (q.2 u, ())) ()).E (fun r => g r.1) + ever u T := by
  induction T with
  | ret a => simp only [upto, run, E_pure, ever, Rat.add_zero]; exact Rat.le_refl
  | ask q k ih =>
    simp only [upto, run, E_bind, E_pure, ever]; split
    · have := E_nonneg ((k (q.2 u)).run (fun (_ : Unit) q => Dist.pure (q.2 u, ())) ()) (f := fun r => g r.1) fun r => h r.1
      grind
    · exact ih _
  | coin d k ih => simp only [upto, run, E_bind, ever, ← E_add]; exact E_mono _ ih
end
theorem look_app (a b : Table Bytes Y) (x) : look (a ++ b) x = (look a x).or (look b x) := by
  induction a with
  | nil => rfl
  | cons e a ih => simp only [List.cons_append, look]; split <;> simp [ih]
theorem look_none {a : Table Bytes Y} {x} : look a x = none ↔ x ∉ a.map (·.1) := by
  induction a with
  | nil => simp [look]
  | cons e a ih => simp only [look, List.map_cons, List.mem_cons, not_or]; split <;> simp_all [eq_comm]
theorem look_perm {a b : Table Bytes Y} (p : a.Perm b) (n : (a.map (·.1)).Nodup) (x) : look a x = look b x := by
  induction p with
  | nil => rfl
  | cons e _ ih => simp only [look, ih (List.nodup_cons.1 n).2]
  | swap e f l =>
    simp only [look]; split <;> split <;> try rfl
    next c d => exact absurd (List.mem_cons.2 (.inl (c.trans d.symm))) (List.nodup_cons.1 n).1
  | trans p _ i1 i2 => exact (i1 n).trans (i2 ((p.map _).nodup_iff.1 n))
/-- The true H on Lk is the own table behind w, the values at the points of closed strings. -/
def On (τ w tb : Table Bytes Y) : Prop := (w.map (·.1)).Nodup ∧ ∀ x, Lk x → look τ x = look (w ++ tb) x
theorem On.ask {τ w tb x} (h : On τ w tb) (l : Lk x) (m : x ∉ w.map (·.1)) (f g : Y × Table Bytes Y → Rat)
    (e : ∀ y τ' tb', On τ' w tb' → (∀ z, ¬ Lk z → look τ' z = look τ z) → f (y, τ') ≤ g (y, tb')) :
    (lazy (univ Y) τ x).E f ≤ (lazy (univ Y) tb x).E g := by
  have a := h.2 x l
  rw [look_app, look_none.2 m, Option.none_or] at a
  unfold lazy; rw [a]; split
  · simp only [E_pure]; exact e _ _ _ h fun _ _ => rfl
  · simp only [E_map]
    refine E_mono _ fun y => e _ _ _ ⟨h.1, fun z c => ?_⟩ fun z c => if_neg fun q : x = z => c (q ▸ l)
    rw [look_app]; simp only [look]; split
    · next q => rw [← q, look_none.2 m]; rfl
    · rw [h.2 z c, look_app]
theorem On.shut {τ w tb} (h : On τ w tb) {l : List Bytes} (n : l.Nodup) (m : ∀ x ∈ l, x ∉ w.map (·.1)) {c : List Y} (e : c.length = l.length) :
    On ((l.zip c).reverse ++ τ) (l.zip c ++ w) tb := by
  have f : (l.zip c).map (·.1) = l := List.map_fst_zip (by omega)
  refine ⟨by rw [List.map_append, f]; exact List.nodup_append.2 ⟨n, h.1, fun a p b q z => m a p (z ▸ q)⟩, fun x c => ?_⟩
  rw [List.append_assoc, look_app, look_app, h.2 x c, ← look_perm (List.reverse_perm _).symm (f.symm ▸ n)]
theorem On.corruption {τ w w1 w2 tb} (h : On τ w tb) (p : w.Perm (w2 ++ w1)) : On τ w2 (w1 ++ tb) :=
  ⟨(List.nodup_append.1 (List.map_append ▸ (p.map _).nodup_iff.1 h.1)).1, fun x c => by
    rw [h.2 x c, ← List.append_assoc, look_app, look_app (w2 ++ w1), look_perm p h.1]⟩
theorem under_mask (t : Bytes) (c : List Y) : under' t c = Su.mask (fun a i => t.getD (64 * a + i) 0) 0 c := by
  have : ∀ o, (c.zipIdx o).map (fun y (n : Fin 64) => Fin.ofNat 256 ((y.1 n).val ^^^ t.getD (64 * y.2 + n) 0)) =
      Su.mask (fun a i => t.getD (64 * a + i) 0) o c := by
    induction c with
    | nil => intro; rfl
    | cons y c ih => intro o; simp only [List.zipIdx_cons, List.map_cons, Su.mask, ih]; congr 1; funext n; simp only [Su.xF, Nat.xor_comm]
  exact this 0
/-- A closed string is a coin. -/
theorem pad {t : Bytes} (h : ∀ x ∈ t, x < 256) (n : Nat) (G : Bytes → List Y → Rat) :
    (iid (unifT Y) n).E (fun c => G (xorY t c) c) = (iid (unifT Y) n).E fun c => G (xorY (List.replicate t.length 0) c) (under' t c) := by
  rw [← Su.mask_law (w := fun a i => t.getD (64 * a + i) 0) (fun _ _ => Su.getD_lt h _) n 0]
  refine E_congr _ fun c => ?_
  rw [under_mask, Su.xor_mask (w := fun a i => t.getD (64 * a + i) 0) (fun _ _ => Su.getD_lt h _) c 0 (List.replicate t.length 0) t (by simp)
    fun a _ i _ => by simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp]

end E2E.AW
