import Rime.Counted.Proof.Samplers.Enc
open Cost Rime.Model
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ} {ρ : Row}
set_option maxRecDepth 8000
theorem axpy_made : Made 400 fun c => ∀ n E (k : ℕ) (x y : Fin n → ℤ) u, n ≤ 1536 → sized 6 k u → (∀ i, |x i| < 2 ^ 17) → (∀ i, |y i| < 2 ^ 9) →
    Ev E (pair u (Data.code (x, y))) (fun i => x i + k * y i) exact c (n * 950 + 50) :=
  ⟨_, fun n E k x y u l p g g' => by
    have : Has _ k u := ⟨p⟩
    have h := Ev.zipWith (E := E) (v := pair u (Data.code (x, y))) (f := fun a b : ℤ => a + k * b) (s := sized _)
      (⟨_, 3, rfl, cells le_rfl fun i => ⟨rfl, size_abs (g i)⟩, le_rfl⟩ : Ev E _ (List.ofFn x) (many (sized 21) n) (.comp .fst .snd) 3)
      (⟨_, 3, rfl, cells le_rfl fun i => ⟨rfl, size_abs (g' i)⟩, le_rfl⟩ : Ev E _ (List.ofFn y) (many (sized 13) n) (.comp .snd .snd) 3)
      fun z => have : Ev E (pair (pair u (Data.code (x, y))) z.w) k (sized 6) (.comp .fst .fst) 3 := ⟨_, _, rfl, p, le_rfl⟩; inferInstance
    rw [show List.zipWith (fun a b : ℤ => a + k * b) (List.ofFn x) (List.ofFn y) = List.ofFn fun i => x i + k * y i from
      List.ext_getElem (by simp) (by simp)] at h
    refine (h.as fun _ p => many_exact (fun _ _ e => e.1) p).le ?_
    have : n.size ≤ 11 := Nat.size_le.2 (by omega)
    clear h; refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n (show _ ≤ 950 by omega)) _) le_rfl |>.trans (by omega),
    Sized.out.trans (by decide +kernel)⟩
section
variable {W : World ρ.n} (i : Fin ρ.n) (S : SignerSet (setting ρ W)) (f : PieceSet (setting ρ W) → Pair)
theorem weight_le (h : ρ ∈ Rime.rows) (C : Finset (Fin ρ.n)) : (setting ρ W).weight i S.1 C ≤ 6 := by
  have := row_facts ρ h; have := Nat.div_le_self ρ.L #(S.1 \ C)
  change ite _ _ _ ≤ _; split_ifs <;> omega
theorem abs_sum_list {g : α → ℤ} {B : ℤ} : ∀ l : List α, (∀ a, |g a| ≤ B) → |(l.map g).sum| ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast
    exact (abs_add_le _ _).trans (by have := h a; have := abs_sum_list l h; linarith)
def shareOn (l : List (PieceSet (setting ρ W))) : Pair := (l.map fun C => (setting ρ W).weight i S.1 C.1 • scaled (f C)).sum
theorem shareOn_le (h : ρ ∈ Rime.rows) (g : ∀ C, Slim 9 (f C)) (l : List (PieceSet (setting ρ W))) (hl : l.length ≤ 10) :
    (∀ k, |(shareOn i S f l).1 k| ≤ 60 * 2 ^ 9) ∧ ∀ k, |(shareOn i S f l).2 k| ≤ 60 * 2 ^ 11 := by
  have w (C : PieceSet (setting ρ W)) : (((setting ρ W).weight i S.1 C.1 : ℕ) : ℤ) ≤ 6 := by exact_mod_cast weight_le i S h C.1
  have l' : (l.length : ℤ) ≤ 10 := by exact_mod_cast hl
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have e := map_list_sum ((Pi.evalAddMonoidHom _ k).comp (AddMonoidHom.fst (Vec 5 ℤ) (Vec 6 ℤ))) (l.map fun C => (setting ρ W).weight i S.1 C.1 • scaled (f C))
    rw [List.map_map] at e
    refine (congrArg (|·|) e).trans_le ((abs_sum_list (B := 6 * 2 ^ 9) l fun C => ?_).trans (by linarith))
    have := (g C).1 k; have := w C
    change |(setting ρ W).weight i S.1 C.1 • (f C).1 k| ≤ _
    rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]; nlinarith [abs_nonneg ((f C).1 k)]
  · have e := map_list_sum ((Pi.evalAddMonoidHom _ k).comp (AddMonoidHom.snd (Vec 5 ℤ) (Vec 6 ℤ))) (l.map fun C => (setting ρ W).weight i S.1 C.1 • scaled (f C))
    rw [List.map_map] at e
    refine (congrArg (|·|) e).trans_le ((abs_sum_list (B := 6 * 2 ^ 11) l fun C => ?_).trans (by linarith))
    have := (g C).2 k; have := w C
    change |(setting ρ W).weight i S.1 C.1 • (4 * (f C).2 k)| ≤ _
    rw [nsmul_eq_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (four_pos (α := ℤ))]; nlinarith [abs_nonneg ((f C).2 k)]
theorem share_eq : shareOf f i S = shareOn i S f (sets ρ.n (ρ.t - 1)) := sum_sets _
theorem slim_on (h : ρ ∈ Rime.rows) (g : ∀ C, Slim 9 (f C)) (l : List (PieceSet (setting ρ W))) (hl : l.length ≤ 10) : Slim 17 (shareOn i S f l) :=
  have := shareOn_le i S f h g l hl; ⟨fun k => (this.1 k).trans_lt (by norm_num), fun k => (this.2 k).trans_lt (by norm_num)⟩
end
theorem weight_made (ρ : Row) : Made 300 fun c => ρ ∈ Rime.rows → ∀ (W : World ρ.n) E i (S : SignerSet (setting ρ W)) (C : PieceSet (setting ρ W)),
    Ev E (Data.code ((i, S), C)) ((setting ρ W).weight i S.1 C.1) (sized 4) c 1000 :=
  ⟨_, fun h W E i S C => by
    have : Fact (ρ ∈ Rime.rows) := ⟨h⟩
    have t := row_facts ρ h
    have H := Ev.once (E := E) (v := Data.code ((i, S), C)) (x := ((i, S), C)) (r := _root_.Cost.both (_root_.Cost.both (sized 4) (sized 6)) (sized 6))
      (f := fun z => if ¬ z.1.1 ∈ z.2.1 then ρ.L / #{j | j ∈ z.1.2.1 ∧ ¬ j ∈ z.2.1} else 0) (r' := sized _)
      (ev_id ⟨⟨⟨rfl, Tight.out _⟩, rfl, Tight.out _⟩, rfl, Tight.out _⟩) fun z =>
        have : Ev E z.w ρ.L (sized 4) _ _ := (ev_cst (b := 3) (N := 6) (by omega) (by decide)).as fun _ p => sized_le (by decide +kernel) (upto_sized p)
        inferInstance
    have e : #{j | j ∈ S.1 ∧ ¬ j ∈ C.1} = #(S.1 \ C.1) := by congr 1; ext j; simp
    simp only [e] at H
    exact H.mono (fun _ => sized_le (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shareStep_made : Made 1000 fun c => ∀ E (k : ℕ) (x y : Pair) u, sized 4 k u → Slim 17 x → Slim 9 y →
    Ev E (pair u (Data.code (x, y))) (x + k • scaled y) exact c 2676000 :=
  ⟨_, fun E k x y u p g g' => by
    have K : Ev E (pair u (Data.code (x, y))) k (sized 4) .fst 1 := ev_fst p
    have h₁ := K.via (⟨_, 11, rfl, rfl, le_rfl⟩ : Ev E (pair u (Data.code (x, y))) (x.1, y.1) exact (.pair (.comp .fst (.comp .fst .snd)) (.comp .fst (.comp .snd .snd))) 11)
      fun a _ p e => e ▸ axpy_made.spec _ E k x.1 y.1 a (by norm_num) (sized_le (by decide) p) g.1 g'.1
    have h₂ := (K.shl (ev_num 2 3) le_rfl).via
      (⟨_, 11, rfl, rfl, le_rfl⟩ : Ev E (pair u (Data.code (x, y))) (x.2, y.2) exact (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd (.comp .snd .snd))) 11)
      fun a _ p e => e ▸ axpy_made.spec _ E _ x.2 y.2 a le_rfl p g.2 g'.2
    refine ((Ev.codes h₁ h₂).as fun _ e => e.trans (congrArg Data.code (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))).le (by decide +kernel)
    · simp [scaled]
    · simp [scaled]; ring, Sized.out.trans (by decide +kernel)⟩
theorem share_made (ρ : Row) : Made 2000 fun c => ρ ∈ Rime.rows → ∀ (W : World ρ.n) E (f : PieceSet (setting ρ W) → Pair) i S,
    (∀ C, Slim 9 (f C)) → Ev E (Data.code (f, i, S)) (shareOf f i S) (pairs 17) c 27100000 :=
  ⟨_, fun h W E f i S g => by
    have : Fact (ρ ∈ Rime.rows) := ⟨h⟩
    have len := length_sets (k := ρ.t - 1) (row_facts ρ h).1
    have L := Ev.zipWith (E := E) (v := Data.code (f, i, S)) (f := Prod.mk) (evSets (n := ρ.n) (k := ρ.t - 1)) (ev_fst (bySets_of_code (f := f) (r := exact) fun _ => rfl))
      fun z => ev_snd z.ok
    rw [List.zipWith_map_right, List.zipWith_self] at L
    refine (L.walk (m'' := 2677100) (c'' := .comp shareStep_made.code (.pair (.comp (weight_made ρ).code (.pair (.comp .snd (.comp .fst .fst))
      (.comp .fst .snd))) (.pair (.comp .snd .fst) (.comp .snd .snd)))) (fun d s => s = Data.code (shareOn i S f (d.map Prod.fst))) (zero_made.spec E _) (fun _ e => e.1) (fun d y t e u s p e' => ?_)
      fun s e => ?_).le (by decide +kernel)
    · have y₂ : y.2 = f y.1 := by
        obtain ⟨C, -, rfl⟩ := List.mem_map.1 (show y ∈ _ from e ▸ List.mem_append_right _ List.mem_cons_self); rfl
      have l : (d.map Prod.fst).length ≤ 10 := by have := congrArg List.length e; simp at this ⊢; omega
      have A := Ev.on (E := E) (v := pair (pair (Data.code (f, i, S)) s) u) (x := ((i, S), y.1)) (r := exact)
        (c := .pair (.comp .snd (.comp .fst .fst)) (.comp .fst .snd)) ⟨_, 9, rfl, congrArg (pair _) p.1.1, le_rfl⟩ ((weight_made ρ).spec h W E i S y.1)
      refine ((A.via (⟨_, 7, rfl, congrArg₂ pair e' (y₂ ▸ p.2), le_rfl⟩ : Ev E (pair (pair (Data.code (f, i, S)) s) u) (shareOn i S f (d.map Prod.fst), f y.1) exact
        (.pair (.comp .snd .fst) (.comp .snd .snd)) 7) fun a _ p e => e ▸ shareStep_made.spec E _ _ _ a p (slim_on i S f h g _ l) (g _)).le (by omega)).as fun _ e => ?_
      rw [e]; simp [shareOn]
    · rw [List.map_map, show (Prod.fst ∘ fun a => (a, f a)) = id from rfl, List.map_id, ← share_eq] at e
      exact ⟨e, share_eq i S f ▸ slim_on i S f h g _ len⟩, Sized.out.trans (by decide +kernel)⟩

theorem Ev.sumCodes [Data β] [AddCommMonoid β] {f : Fin n → β} {N} {r : _root_.Cost.Rep β} (P : ℕ → β → Prop) [hn : Up E v n N d j]
    (h₀ : Ev E v (0 : β) r c m) [s : _root_.Cost.Sub r exact] (h : ∀ i : _root_.Cost.Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) exact c' m')
    (zero : P 0 0) (h' : ∀ (i : Fin n) x, P i x → P (i + 1) (x + f i) ∧ Ev E (Data.code (x, f i)) (x + f i) exact c'' m'') :
    Ev E v (∑ i, f i) (coded (P n)) (upToBy d c (.comp c'' (.pair .snd (.comp c' .fst))))
      (N * (1 + (1 + m' + 1) + 1 + m'' + 1 + 2 * N.size + 17) + m + j + 9) :=
  Ev.gather (fun i => coded (P i) (∑ x ∈ range i, wide_tight f 0 x)) hn.ev h h₀ (fun _ u => ⟨s.out 0 _ u, zero⟩)
    (fun i l s t u p => by
      have := h' ⟨i, l⟩ _ u.2
      rw [u.1, p]; exact this.2.as fun _ e => by rw [sum_range_succ, wide_lt l]; exact ⟨e, this.1⟩)
    fun _ u => sum_wide f ▸ u
theorem sum_erase' {ι : Type} [AddCommMonoid β] {i : Fintype ι} {g : DecidableEq ι} (f : ι → β) (C : ι) :
    ∑ D ∈ @erase _ g (@univ _ i) C, f D = ∑ D ∈ @univ _ i, if D = C then 0 else f D := by
  rw [← @sum_erase_add _ _ _ g univ _ _ (mem_univ C), if_pos rfl, add_zero]
  exact sum_congr rfl fun i e => (if_neg (ne_of_mem_erase e)).symm
theorem width_le {W : World ρ.n} (h : ρ ∈ Rime.rows) : (setting ρ W).width ≤ 15 := by
  have := (row_facts ρ h).1; have := length_sets (k := ρ.t - 1) this
  change ρ.n + (sets ρ.n (ρ.t - 1)).length ≤ _; omega
theorem pairNo_made : Made 200 fun c => ∀ (G : Setting) E (i j : Party G), G.n ≤ 5 → Ev E (Data.code (i, j)) (pairNumber i j) (upto 20485) c 300 :=
  ⟨_, fun G E i j h => by
    have H := Ev.once (E := E) (v := Data.code (i, j)) (x := (i.val, j.val)) (r := _root_.Cost.both (sized 4) (sized 4))
      (f := fun z => min (z.1 + 1) (z.2 + 1) + 2 ^ 12 * max (z.1 + 1) (z.2 + 1)) (r' := sized _)
      (ev_id ⟨⟨rfl, fin_size (b := 3) (by omega) i⟩, rfl, fin_size (b := 3) (by omega) j⟩) fun z => inferInstance
    exact (H.upto (by have := i.2; have := j.2; omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
