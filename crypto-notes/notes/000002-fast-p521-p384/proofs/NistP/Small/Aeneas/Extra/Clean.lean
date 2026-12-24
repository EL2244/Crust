import NistP.Small.Macro
/-! # From Computes to Promise for the further runs -/
namespace NistP.Small.Aeneas
open NistP.SmallBase Expect
open Isa (W)
open NistP.SmallBase.Trace

/-- Whether a value follows from the inputs below rawBase -/
def low : Sig Bool Bool := ⟨⟨true, true, and, and, and⟩, id, id, fun _ _ l => l.all id, fun _ => true, fun h => Nat.blt h rawBase⟩
def clean : RTree Bool → Bool
  | .ret n v => n.all (·.2.all id) && v.all id
  | .fork n c a b => n.all (·.2.all id) && c && clean a && clean b
  | .more => true

theorem map_clean {δ ε} {k : δ → Bool} {f g : δ → ε} (h : ∀ d, k d = true → f d = g d) : ∀ t : RTree δ, clean (t.map k) = true → t.map f = t.map g := by
  have l (v : List δ) (c : (v.map k).all id = true) : v.map f = v.map g := List.map_congr_left fun d hd => h d (by simpa using List.all_eq_true.1 c _ (List.mem_map_of_mem hd))
  have n (v : List (String × List δ)) (c : (v.map fun x => (x.1, x.2.map k)).all (·.2.all id) = true) : v.map (fun x => (x.1, x.2.map f)) = v.map fun x => (x.1, x.2.map g) :=
    List.map_congr_left fun x hx => by rw [l _ (List.all_eq_true.1 c _ (List.mem_map_of_mem hx))]
  intro t
  induction t with
  | ret a v => simp only [RTree.map, clean, Bool.and_eq_true]; exact fun c => by rw [n _ c.1, l _ c.2]
  | fork a c x y i j => simp only [RTree.map, clean, Bool.and_eq_true]; exact fun q => by rw [n _ q.1.1.1, h _ q.1.1.2, i q.1.2, j q.2]
  | more => exact fun _ => rfl

theorem clean_congr {E : Expected} (N : Expected.Natural E) (c : clean (E low) = true) {α δ} (S : Sig α δ) {ι ι' : ℕ → δ} (s : ∀ h < rawBase, ι' h = ι h) :
    E { S with inp := ι' } = E { S with inp := ι } := by
  let P (β : Type) := {x : β × β × Bool // x.2.2 = true → x.1 = x.2.1}
  let two (f : α → α → α) (a b : P α) : P α := ⟨(f a.1.1 b.1.1, f a.1.2.1 b.1.2.1, a.1.2.2 && b.1.2.2), fun h => by
    rw [Bool.and_eq_true] at h; simp only [a.2 h.1, b.2 h.2]⟩
  let U : Sig (P α) (P δ) := ⟨⟨⟨(S.zero, S.zero, true), fun _ => rfl⟩, ⟨(S.one, S.one, true), fun _ => rfl⟩, two S.add, two S.sub, two S.mul⟩,
    fun d => ⟨(S.cast d.1.1, S.cast d.1.2.1, d.1.2.2), fun h => congrArg _ (d.2 h)⟩, fun a => ⟨(S.get a.1.1, S.get a.1.2.1, a.1.2.2), fun h => congrArg _ (a.2 h)⟩,
    fun f j l => ⟨(S.call f j (l.map (·.1.1)), S.call f j (l.map (·.1.2.1)), (l.map (·.1.2.2)).all id), fun h =>
      congrArg _ (List.map_congr_left fun d hd => d.2 (by simpa using List.all_eq_true.1 h _ (List.mem_map_of_mem hd)))⟩,
    fun n => ⟨(S.num n, S.num n, true), fun _ => rfl⟩, fun h => ⟨(ι' h, ι h, Nat.blt h rawBase), fun q => s h (Nat.blt_eq.mp q)⟩⟩
  have a : SigHom U { S with inp := ι' } (·.1.1) (·.1.1) := ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have b : SigHom U { S with inp := ι } (·.1.2.1) (·.1.2.1) := ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have k : SigHom U low (·.1.2.2) (·.1.2.2) := ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact (N a).symm.trans ((map_clean (fun d => d.2) _ ((congrArg clean (N k)).trans c)).trans (N b))

variable [Routines] {C : Curve} {D : Dump}

theorem _root_.NistP.Small.Computes.further {R : ℕ} {X : Format C.p} {i x y} (ok : D.Ok C R) (lo : 20 ≤ i) (hi : i < 100) (c : clean (program low D.consts i) = true)
    (h : Computes C D R X i x y) : Promise C D X i x y := fun ι G => by
  obtain ⟨h1, h2⟩ := h ι (by rwa [Dump.givenOf, if_pos hi])
  simp only [Dump.wantOf, treeOf, if_pos hi, Dump.refusing, if_neg (show i ≠ 3 by omega)] at h1 h2
  refine promise_one ok false (fun _ h => let ⟨r, a, b⟩ := h ι fun _ _ => rfl
    ⟨r, h1 r fun _ s => clean_congr (natural _ i) c (real C.p (ideal C R) ι) s ▸ a, b⟩) (fun j hh _ a b => ?_) fun j hh b => ?_
  · obtain rfl : i = 20 := by split_ifs at hh <;> first | omega | cases hh
    exact h2 j hh ⟨a, b⟩
  · have : i = 21 ∨ i = 22 := by unfold inRows at hh; split_ifs at hh <;> first | omega | cases hh
    exact h2 j (by rw [refusable, if_neg (by omega), if_neg (by omega)]; exact hh) (by rwa [Spoilt, if_pos this])

end NistP.Small.Aeneas
