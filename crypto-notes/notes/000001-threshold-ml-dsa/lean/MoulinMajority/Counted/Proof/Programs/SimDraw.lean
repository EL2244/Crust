import Moulin.Counted.BoxAnnex
import MoulinMajority.Counted.Proof.Programs.SimTab
open Cost Moulin.Sampler
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 300
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {c : Code} {n : ℕ}

def levels : Fin 155 → ℕ := fun i => Moulin.Sampler.c 13.2 155 16 (i + 1)
theorem size_level (k : ℕ) : (code (Moulin.Sampler.c 13.2 155 16 k)).size ≤ 137 := by
  have one (j : ℕ) : Moulin.Sampler.m 13.2 155 16 j ≤ 2 ^ 128 := by
    have r (i : ℕ) : 0 ≤ Moulin.Sampler.r 13.2 i ∧ Moulin.Sampler.r 13.2 i ≤ 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity))⟩
    have z : 1 ≤ Z 13.2 155 := le_add_of_nonneg_right (mul_nonneg two_pos.le (sum_nonneg fun i _ => (r i).1))
    refine Nat.floor_le_of_le ((div_le_self (mul_nonneg (by positivity) (r j).1) z).trans ?_)
    exact (mul_le_of_le_one_right (by positivity) (r j).2).trans (by norm_num)
  have : Moulin.Sampler.c 13.2 155 16 k ≤ 156 * 2 ^ 128 := (sum_le_card_nsmul _ _ _ fun j _ => one j).trans (Nat.mul_le_mul_right _ (by simp))
  exact Nat.succ_le_succ (Nat.size_le.2 (this.trans_lt (by norm_num)))
theorem levels_made : Made 22000 fun c => ∀ E v, Ev E v levels (table (sized 137)) c 35000 := by
  have s : (code levels).size ≤ 155 * 138 + 1 := by
    have := code_of_many (many_spine (r := sized 137) (f := levels) ⟨_, code_listed _, fun i => ⟨rfl, size_level _⟩⟩ le_rfl)
    exact this.2.trans (by rw [List.length_ofFn])
  have : Sized (quote (code levels)) (155 * 138 + 1) := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E v => (Ev.load (f := levels) (c := quote (code levels)) (r := sized 137) (m := 155 * 138 + 1) ⟨_, _, run_quote E v _,
    ⟨_, code_listed _, fun i => ⟨rfl, size_level _⟩⟩, s⟩ fun _ => inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def levelDraw (T : Fin 155 → ℕ) (x : ℕ) : ℤ := if x % 2 = 1 then -(#{i | x / 2 < T i} : ℕ) else (#{i | x / 2 < T i} : ℕ)
def slight : Cost.Rep ℤ := fun a w => sized 12 a w ∧ a.natAbs ≤ 155
theorem levelDraw_made : Made 200 fun c => ∀ E T x u w, table (sized 137) T u → sized 129 x w →
    Ev E (pair u w) (levelDraw T x) slight c 140000 :=
  ⟨_, fun E T x u w h h' => by
    have : Has _ T u := ⟨h⟩; have : Has _ x w := ⟨h'⟩
    have b : (levelDraw T x).natAbs ≤ 155 := by
      have : #{i | x / 2 < T i} ≤ 155 := (card_filter_le ..).trans (by simp)
      unfold levelDraw; split_ifs <;> simpa
    refine ((Ev.tight (by unfold levelDraw; infer_instance) ?_).as fun _ g => ⟨g, b⟩).le (by decide +kernel)
    have := Nat.size_le_size b; have := size_int (levelDraw T x); have : Nat.size 155 = 8 := by decide +kernel
    omega, Sized.out.trans (by decide +kernel)⟩
theorem engine_draw_eq : Moulin.Sampler.draw 13.2 155 16 = (unif (Fin 16 → Fin 256)).map fun f => levelDraw levels (Cost.body (List.ofFn f)) := by
  refine congrArg (PMF.map · _) (funext fun f => ?_)
  have (y : ℕ) : #{k ∈ Icc 1 155 | y < Moulin.Sampler.c 13.2 155 16 k} = #{i | y < levels i} :=
    (card_bij (fun (i : Fin 155) _ => i.val + 1) (fun i h => mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, (mem_filter.1 h).2⟩)
      (fun _ _ _ _ e => Fin.ext (by omega)) fun k h => by
        simp only [mem_filter, mem_Icc] at h
        exact ⟨⟨k - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by
          change y < Moulin.Sampler.c 13.2 155 16 (k - 1 + 1); rw [Nat.sub_add_cancel h.1.1]; exact h.2⟩, Nat.sub_add_cancel h.1.1⟩).symm
  simp only [levelDraw, body_sum, this]
theorem engine_made : Made 23000 fun g => ∀ (E : Library) [Flips E] (Q : Type) (R : Q → Type) δ (J : Port Q R) u,
    Cost.Ex E δ J u (sample (Moulin.Sampler.draw 13.2 155 16)) slight g (2 ^ 18) :=
  ⟨.comp (.comp levelDraw_made.code (.pair levels_made.code .snd)) (.pair .id (.comp (.draw 1) (.pair (.num 0) (.num (8 * 16))))),
    fun E _ Q R δ J v => by
    have D : Cost.Ex E δ J v (sample (unif (Fin 16 → Fin 256))) _ _ _ :=
      Ex.bits (N := 8 * 16) (c := .num (8 * 16)) (n := 9) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩
    rw [engine_draw_eq]
    refine ((D.mapThrough' (r' := slight) (n' := 35000 + 1 + 1 + 140000 + 1) fun z => ?_).alike
      (alike_map _ _)).mono (fun _ _ => id) (by omega)
    obtain ⟨_, _, x, hx, rfl, rfl⟩ := z
    have X : Ev E (pair v (num x)) x (sized 129) .snd 1 := ⟨_, _, rfl, sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 hx)⟩, le_rfl⟩
    rw [body_bytesOf hx]
    exact ((levels_made.spec E _).two X).comp fun _ ⟨_, _, e, h, h'⟩ => e ▸ levelDraw_made.spec E _ _ _ _ h h',
    Sized.out.trans (by decide +kernel)⟩
theorem alike_chain (l : PMF ℤ) (ws : List ℕ) : ∀ p : PMF ℤ, Alike (sample (ws.foldl (fun p (w : ℕ) => do
      let x ← p; let a ← l; pure (x + w * a)) p) : Prog Q R ℤ)
    (sample p >>= fun x => ws.foldlM (fun x (w : ℕ) => (fun a => x + w * a) <$> sample l) x) := by
  induction ws with
  | nil => exact fun p => .refl _
  | cons w ws ih =>
    refine fun p => (ih _).trans (((alike_bind _ _).bind_left _).trans ?_)
    change Alike (Prog.bind (Prog.bind _ _) _) _
    rw [bind_bind]
    exact Alike.bind_right _ fun x => (alike_map l fun a => x + w * a).bind_left _
abbrev heavy : ℕ := 715 * 2 ^ 44
abbrev chain : Cost.Rep (List ℕ) := many (upto heavy) 21
def sofar (i : ℕ) : Cost.Rep ℤ := fun x w => w = code x ∧ x.natAbs + i * (heavy * 155) ≤ 21 * (heavy * 155)
theorem sofar_sized {i : ℕ} {x : ℤ} {w : Val} (h : sofar i x w) : sized 70 x w := by
  have : x.natAbs.size ≤ 66 := Nat.size_le.2 (by have := h.2; unfold heavy at this; omega)
  exact ⟨h.1, h.1 ▸ (size_int x).2.1.trans (by omega)⟩
theorem join_made : Made 400 fun g => ∀ E i u (x a : ℤ) (w : ℕ) s t z, sofar (i + 1) x s → upto heavy w t → slight a z →
    Ev E (pair (pair (pair u s) t) z) (x + w * a) (sofar i) g 4000 :=
  ⟨_, fun E i u x a w s t z hx hw ha => by
    have : Has (sized 70) x s := ⟨sofar_sized hx⟩
    have : Has (sized 55) w t := ⟨sized_num.2 ⟨hw.1, Nat.succ_le_succ (Nat.size_le.2 (by have := hw.2; unfold heavy at this; omega))⟩⟩
    have : Has (sized 12) a z := ⟨ha.1⟩
    refine ((inferInstance : Ev E (pair (pair (pair u s) t) z) (x + w * a) _ _ _).as fun _ g => ⟨g.1, ?_⟩).le (by decide +kernel)
    have := Int.natAbs_add_le x (w * a); rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    have := Nat.mul_le_mul hw.2 ha.2; have := hx.2
    unfold heavy at *; omega, Sized.out.trans (by decide +kernel)⟩
theorem chain_made : Made 24000 fun g => ∀ (E : Library) [Flips E] (Q : Type) (R : Q → Type) δ (J : Port Q R) (ws : List ℕ) u,
    chain ws u → Cost.Ex E δ J u (sample (value (Moulin.Sampler.draw 13.2 155 16) ws)) (sized 70) g 5600000 :=
  ⟨_, fun E _ Q R δ J ws u h => ((Ex.fold sofar (c := .id) (n := 1) ⟨_, _, rfl, h, le_rfl⟩
      ((ev_int 0).as fun _ g => ⟨g.1, by have := Nat.mul_le_mul_right (heavy * 155) h.1; simpa using this⟩)
      fun i _ y z => (engine_made.spec E Q R δ J _).mapThrough' fun a => join_made.spec E i u _ _ _ _ _ _ y.ok z.ok a.ok).alike
      ((alike_chain _ ws _).trans (.sure _ _))
      (.mute _ (mute_fold (g := fun (x : ℤ) (w : ℕ) => (fun a => x + w * a) <$> sample (Moulin.Sampler.draw 13.2 155 16)) (fun _ _ _ => trivial) ws _))).mono (fun x w => sofar_sized) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem many_heavy : ∀ {ws : List ℕ}, (∀ w ∈ ws, w ≤ heavy) → many (upto heavy) ws.length ws (code ws) ∧ (code ws).size ≤ 56 * ws.length + 1
  | [], _ => ⟨many_nil.2 rfl, le_rfl⟩
  | w :: ws, h => by
    obtain ⟨h1, h2⟩ := many_heavy fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h3 := h w List.mem_cons_self
    have : w.size ≤ 54 := Nat.size_le.2 (by unfold heavy at h3; omega)
    exact ⟨many.cons ⟨rfl, h3⟩ h1, by change w.size + 1 + (code ws).size + 1 ≤ _; rw [List.length_cons]; omega⟩
def Chained (d : ℕ × ℕ) : Prop := (weights d.1 d.2).length ≤ 21 ∧ ∀ w ∈ weights d.1 d.2, w ≤ heavy
instance (d : ℕ × ℕ) : Decidable (Chained d) := by unfold Chained; infer_instance
theorem ex_column {l : PMF ℤ} {g : Code} {m : ℕ} {u : Val} (hn : n ≤ 1536) (h : Cost.Ex E δ J u (sample l) (sized 70) g m) :
    Cost.Ex E δ J u (sample (each n fun _ => l)) (fits (n * 118 + 1) (table (sized 70)))
           (.comp (refitCode n) (times (.num n) (.num 0) (eachBody (.comp g .fst)))) (n * (m + 180) + 100) := by
  have s : n.size ≤ 11 := Nat.size_le.2 (by omega)
  have : Up E u n n (.num n) (wd n) := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq n).ge⟩
  have H : Cost.Ex E δ J u (each n fun _ => sample l) (table (sized 70)) _ _ :=
    Ex.each (s := fun _ => sized 70) (h := fun i => h.after (v := pair u i.w) (c' := .fst) rfl)
  refine ((H.alike (alike_each _ _)).recode fun z => (ev_refit z.ok fun _ _ g => g.2).as fun w g => ?_).mono (fun _ _ => id) ?_
  · exact ⟨g.fin.1, g.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by rw [wd_eq]; omega)))⟩
  · have := Nat.mul_le_mul_left n (show 1 + m + 1 + 4 * n.size + 28 ≤ m + 74 by omega)
    have := Nat.mul_le_mul_left n (show 2 * wd n + 4 * n.size + 28 ≤ 100 by rw [wd_eq]; omega)
    rw [wd_eq] at *; simp only [Nat.mul_add] at *; omega
abbrev columnCode (n : ℕ) (g : Code) : Code := .comp (refitCode n) (times (.num n) (.num 0) (eachBody (.comp g .fst)))
abbrev halvesCode (g : Code) : Code := .comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id (.comp (columnCode (6 * 256) g) (.comp .snd .fst))))
  (.pair .id (.comp (columnCode (5 * 256) g) .fst))
theorem ex_halves {l l' : PMF ℤ} {g : Code} {m : ℕ} {u u' : Val} (h : Cost.Ex E δ J u (sample l) (sized 70) g m)
    (h' : Cost.Ex E δ J u' (sample l') (sized 70) g m) : Cost.Ex E δ J (pair u u')
      (sample (do pure (← each _ fun _ => l, ← each _ fun _ => l') : PMF Pair)) (pairs 70) (halvesCode g) (2816 * (m + 180) + 300) := by
  have A := (ex_column (n := 5 * 256) (by omega) h).after (v := pair u u') (c' := .fst) rfl
  have K := Ex.bind (f := fun _ => pairs 70) (k := fun x => sample ((each (6 * 256) fun _ => l').map fun y => (x, y))) (h := A) (h' := fun x =>
    (((ex_column (n := 6 * 256) (by omega) h').after (v := pair (pair u u') x.w) (c' := .comp .snd .fst) rfl).mapThrough' (f := fun y => (x.a, y))
      (r' := pairs 70) (c' := .pair (.comp .snd .fst) .snd) (n' := 5)
      fun y => ⟨pair x.w y.w, _, rfl, ⟨⟨x.ok.1, y.ok.1⟩, by have := x.ok.2; have := y.ok.2; simp only [Val.size]; omega⟩, le_rfl⟩).alike
      (alike_map _ _))
  exact (K.alike (alike_bind _ _)).mono (fun _ _ => id) (by omega)
theorem gas_made (d : ℕ × ℕ) (h : Chained d) (n : ℕ) (hn : n ≤ 1536) : Made 27000 fun g => ∀ (E : Library) [Flips E] (Q : Type)
    (R : Q → Type) δ (J : Port Q R) u, Cost.Ex E δ J u (sample (each n fun _ => Moulin.Sampler.wide d)) (fits (n * 118 + 1) (table (sized 70))) g (n * 5600180 + 1300) := by
  have k := many_heavy h.2; have l := h.1
  have s : n.size ≤ 11 := Nat.size_le.2 (by omega)
  refine ⟨.comp (columnCode n chain_made.code) (quote (code (weights d.1 d.2))), fun E _ Q R δ J u =>
    ((ex_column hn (chain_made.spec E Q R δ J _ _ (k.1.le l))).after (run_quote E u _)).mono (fun _ _ => id) (by omega), ?_⟩
  have := (inferInstance : Sized chain_made.code _).out
  simp only [Code.size, size_quote, Nat.size_one, Nat.size_zero]; omega
end MoulinMajority.Counted.Programs.Simulator
