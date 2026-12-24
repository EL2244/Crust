import NistP.Small.Net
import NistP.Small.Ideal
/-! # A call whose secrets are out of range returns 1 and zeros, whatever the other units do on the way -/
namespace NistP.Small
variable [Routines]
open Isa (W Calls Fn Stmt)
open NistP.SmallBase NistP.SmallBase.Trace
variable {C : Curve} {R : C.S} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod C.p}

instance : NeZero C.p := ⟨C.p_prime.ne_zero⟩

theorem basic : Basic (ideal C R) where
  set _ := rfl
  table _ := rfl
  id _ := rfl
  ext _ _ _ := rfl
  items _ := rfl
  join l := by
    simp only [ideal, gives, List.cons.injEq, and_true]
    induction l <;> simp_all [number]

theorem free_asks (f : String) (h : free f) (a) : (ideal C R).pre f a := by
  simp only [free, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ideal, asks]

/-- The number in the bytes b. -/
def bigEndian (b : List ℕ) : ℕ := b.foldl (256 * · + ·) 0

theorem loaded_eval {h n : ℕ} (l : (ι h).length = n) : (loaded h n).eval (ideal C R) ι ρ = [bigEndian (ι h)] := by
  have : ((List.range n).map fun j => ((ι h).map ([·])).getD j []) = (ι h).map ([·]) :=
    List.ext_getElem (by simp [l]) fun i h1 h2 => by simp at h1; simp [l, h1]
  simp only [loaded, DT.eval, DT.evals_list, List.map_map, Function.comp_def, List.map_cons, List.map_nil, ideal, gives, this, List.getD_cons_zero, bigEndian]
  congr 2
  induction ι h <;> simp_all

theorem chain_eval : ∀ {d : DT} {l}, chain d = some l → ∃ k, d.eval (ideal C R) ι ρ = [k] ∧ (k = 0 ∨ k = ones) ∧
    ∀ x ∈ l, ¬ (0 < (x.1.eval (ideal C R) ι ρ).headD 0 ∧ (x.1.eval (ideal C R) ι ρ).headD 0 < (x.2.eval (ideal C R) ι ρ).headD 0) → k = 0 := by
  intro d
  fun_induction chain d with
  | case1 => rintro _ ⟨⟩; exact ⟨_, rfl, .inr rfl, by simp⟩
  | case2 ok a m ih =>
    intro l e
    obtain ⟨t, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨k, h1, h2, h3⟩ := ih e'
    refine ⟨_, by simp only [DT.eval, DT.evals, ideal, gives] at h1 ⊢; rw [h1]; rfl, ?_, fun x hx z => ?_⟩
    · split; exacts [h2, .inl rfl]
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact if_neg z
      · simp [h3 x hx z]
  | _ => intro _ e; cases e

theorem refused_at {X : Format C.p} {ι' y want d a m ns v} (ft : refused (d, .num m) (.ret ns v) = true) (k : Met (ideal C R) ι' ρ ns → Shows X y want (v.map (·.eval (ideal C R) ι' ρ)))
    (l : d.eval (ideal C R) ι' ρ = [a]) (bad : ¬ (0 < a ∧ a < m)) : Shows X y want ([1] :: .replicate (want.length - 1) [0]) := by
  have zero {ok : DT} (z : (chain ok).any (·.contains (d, .num m))) : ok.eval (ideal C R) ι' ρ = [0] := by
    obtain ⟨t, e, z⟩ := (Option.any_eq_true _ _).1 z
    obtain ⟨k, h1, -, h3⟩ := chain_eval (C := C) (R := R) (ι := ι') (ρ := ρ) e
    rw [h1, h3 _ (List.contains_iff_mem.1 z)]
    rw [l]; exact bad
  unfold refused at ft
  split at ft
  · rename_i ns' ok rest z
    cases z
    simp only [Bool.and_eq_true, List.all_eq_true] at ft
    have := k fun a ha => by
      rcases Bool.or_eq_true _ _ ▸ ft.1.1 a ha with z | z
      · exact free_asks _ (by rcases Bool.or_eq_true _ _ ▸ z with z | z <;> simp [free, beq_iff_eq.1 z]) _
      · split at z
        all_goals first | cases z | skip
        all_goals
          obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 z
          obtain ⟨k, h1, h2, -⟩ := chain_eval (C := C) (R := R) (ι := ι') (ρ := ρ) e
          simp only [List.map_cons, List.map_nil, h1]; exact h2
    have len : want.length = rest.length + 1 := by obtain ⟨vs, a, b⟩ := this; simpa [a.length_eq] using congrArg List.length b
    convert this using 1
    simp only [List.map_cons, len, Nat.add_sub_cancel, List.cons.injEq]
    refine ⟨by simp only [DT.eval, DT.evals, zero ft.1.2]; rfl, (List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩).symm⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
    have := ft.2 d hd
    split at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [DT.eval, DT.evals, zero this.1]
      simp [ideal, gives, this.2]
    · cases this
  · cases ft

theorem refused_shows {X : Format C.p} {ι' y want h n m ns v} (ft : refused (loaded h n, .num m) (.ret ns v) = true) (k : Met (ideal C R) ι' ρ ns → Shows X y want (v.map (·.eval (ideal C R) ι' ρ)))
    (l : (ι' h).length = n) (bad : ¬ (0 < bigEndian (ι' h) ∧ bigEndian (ι' h) < m)) : Shows X y want ([1] :: .replicate (want.length - 1) [0]) := refused_at ft k (loaded_eval l) bad

/-- STATUS: the input h of n bytes is 0 or not below m; then the status is 1 and the wanted bytes are 0. -/
theorem refuseCheck_sound {X : Format C.p} {base} {F : Calls} {means given f want x h n m} (c : refuseCheck X.le means base given f want (loaded h n, .num m) = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X (ideal C R) (F.fn g) k (means g)) (G : ∀ g ∈ given, g.Holds X ι x)
    (hb : h < base) (l : (ι h).length = n) (bad : ¬ (0 < bigEndian (ι h) ∧ bigEndian (ι h) < m)) :
    Shows X (f.eval F x) want ([1] :: .replicate (want.length - 1) [0]) := by
  simp only [refuseCheck] at c
  obtain ⟨A, c⟩ := Isa.foundOk_elim c
  simp only [Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, T, e, ft⟩ := c
  let ι' := extend base ι (f.nodes F.fn x)
  have same : ∀ i < base, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) (ideal C R) ι' _ c2
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c1
  obtain ⟨ns, v, rfl, k⟩ := net_sound basic H (extend_node ι _) c0 (List.all_eq_true.2 fun g hg => (c1 g hg).1) e
    (fun g a k hg y L hL => M g a k hg y L (List.mem_filter.1 hL).1) fun g hg => by
      have := G g hg
      have s := same _ (c1 g hg).2
      cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show ι' _ = ι _ from s) ▸ this
  exact refused_shows ft k (by rw [same h hb, l]) (by rw [same h hb]; exact bad)

theorem refusedAll_each {xs t x} (h : refusedAll xs t = true) (hx : x ∈ xs) : refused x t = true := by
  unfold refusedAll at h
  split at h <;> [skip; cases h]
  simp only [refused, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨a, -⟩, -⟩, l, e, c⟩, r⟩ := h
  refine ⟨⟨a, l, e, c x hx⟩, fun d hd => ?_⟩
  have := r d hd
  split at this <;> [skip; cases this]
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  simp [this.1, this.2, e, List.contains_iff_mem.1 (c x hx)]

theorem loadedAt_eval {h n i : ℕ} (l : n * i + n ≤ (ι h).length) : (loadedAt h n i).eval (ideal C R) ι ρ = [bigEndian (((ι h).drop (n * i)).take n)] := by
  have : ((List.range n).map fun j => ((ι h).map ([·])).getD (n * i + j) []) = (((ι h).drop (n * i)).take n).map ([·]) :=
    List.ext_getElem (by simp; omega) fun j h1 h2 => by simp at h1; simp [show n * i + j < (ι h).length by omega]
  simp only [loadedAt, DT.eval, DT.evals_list, List.map_map, Function.comp_def, List.map_cons, List.map_nil, ideal, gives, this, List.getD_cons_zero, bigEndian]
  congr 2
  generalize ((ι h).drop (n * i)).take n = b
  induction b <;> simp_all

/-- STATUS: the same for string i of those in a row. -/
theorem refuseAll_sound {X : Format C.p} {base} {F : Calls} {means given f want x xs h n i m} (c : refuseAll X.le means base given f want xs = true) (hx : (loadedAt h n i, .num m) ∈ xs)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X (ideal C R) (F.fn g) k (means g)) (G : ∀ g ∈ given, g.Holds X ι x)
    (hb : h < base) (l : n * i + n ≤ (ι h).length) (bad : ¬ (0 < bigEndian (((ι h).drop (n * i)).take n) ∧ bigEndian (((ι h).drop (n * i)).take n) < m)) :
    Shows X (f.eval F x) want ([1] :: .replicate (want.length - 1) [0]) := by
  simp only [refuseAll] at c
  obtain ⟨A, c⟩ := Isa.foundOk_elim c
  simp only [Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, T, e, ft⟩ := c
  let ι' := extend base ι (f.nodes F.fn x)
  have same : ∀ i < base, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) (ideal C R) ι' _ c2
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c1
  obtain ⟨ns, v, rfl, k⟩ := net_sound basic H (extend_node ι _) c0 (List.all_eq_true.2 fun g hg => (c1 g hg).1) e
    (fun g a k hg y L hL => M g a k hg y L (List.mem_filter.1 hL).1) fun g hg => by
      have := G g hg
      have s := same _ (c1 g hg).2
      cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show ι' _ = ι _ from s) ▸ this
  exact refused_at (refusedAll_each ft hx) k (loadedAt_eval (by rwa [same h hb])) (by rw [same h hb]; exact bad)

end NistP.Small
