import Refine.GraupelKeygen.Statement.Same
import Graupel.Keygen.Program.Proof.Account
/-! # The two texts of the program agree -/
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical _root_.Moulin Finset Refine.MoulinUnaided

def up : Line → Graupel.Keygen.Program.Line
  | .links => .links | .trits => .trits | .thin s => .thin s | .tie f c => .tie f c | .lock j => .lock j | .pairs c => .pairs c
  | .cubes => .cubes | .range r => .range r | .mirror => .mirror | .points => .points | .squares => .squares | .norm => .norm
  | .good => .good | .masked => .masked | .ends r => .ends r
theorem up_inj : Function.Injective up := fun a b e => by cases a <;> cases b <;> simp_all [up]
theorem up_rounds (n : ℕ) : (rounds n).map up = Graupel.Keygen.Program.rounds n := by
  by_cases h : n < 18
  · revert n; decide +kernel
  · have a : rounds n = [] := by unfold rounds; split <;> first | omega | exact if_neg (by omega)
    have b : Graupel.Keygen.Program.rounds n = [] := by
      unfold Graupel.Keygen.Program.rounds; split <;> first | omega | exact if_neg (by omega)
    rw [a, b]; rfl
theorem up_order : order.map up = Graupel.Keygen.Program.order := by decide +kernel
theorem up_len (l : Line) : (up l).len = l.len := by cases l <;> rfl
theorem up_squares (l : Line) : (up l).Squares = l.Squares := by cases l <;> rfl
theorem up_before (l : Line) : Graupel.Keygen.Program.order.takeWhile (· ≠ up l) = (order.takeWhile (· ≠ l)).map up := by
  rw [← up_order, List.takeWhile_map]
  exact congrArg (fun p => (order.takeWhile p).map up) (funext fun x => by simp [up_inj.eq_iff])
theorem shown_eq : Layout.shown = Graupel.Keygen.Layout.shown := rfl
theorem up_start (l : Line) : (up l).start = l.start := by
  rw [Graupel.Keygen.Program.Line.start, up_before, List.map_map, Line.start, shown_eq]
  exact congrArg (fun f => _ + (List.map f _).sum) (funext up_len)
theorem up_blind (l : Line) : (up l).blind = l.blind := by
  rw [Graupel.Keygen.Program.Line.blind, up_before, List.filter_map, List.map_map, Line.blind, funext up_squares |>.symm]
  exact congrArg (fun f => _ + (List.map f _).sum) (funext up_len)
theorem up_mask (l : Line) (i : ℕ) : (up l).mask i = l.mask i := by
  have := up_blind l
  cases l <;> simp only [up] at this <;> simp only [up, Line.mask, Graupel.Keygen.Program.Line.mask, this] <;> rfl

variable (V : ℕ → Fp)
theorem told_up (l : Line) : told V l = Graupel.Keygen.Program.told V (up l) := funext fun i => by
  rw [told, Graupel.Keygen.Program.told, up_start]
theorem square_up (l : Line) : square V l = Graupel.Keygen.Program.square V (up l) := funext fun i => by
  rw [square, Graupel.Keygen.Program.square, up_blind, told_up]; rfl
theorem both_up (l : Line) : both V l = Graupel.Keygen.Program.both V (up l) := by
  funext i x y; rw [both, Graupel.Keygen.Program.both, square_up]
theorem times_up (l : Line) : times V l = Graupel.Keygen.Program.times V (up l) := by
  funext t i; rw [times, Graupel.Keygen.Program.times, told_up]; rfl
theorem sk_up : ∀ s, sk V s = Graupel.Keygen.Program.sk V s
  | 0 => rfl
  | s + 1 => funext fun k => by rw [sk, Graupel.Keygen.Program.sk, sk_up s, told_up]; rfl
theorem lockOk_up : lockOk V = Graupel.Keygen.Program.lockOk V := funext fun j => by rw [lockOk, times_up]; rfl
theorem skSquare_up : skSquare V = Graupel.Keygen.Program.skSquare V := by rw [skSquare, square_up]; rfl
theorem cube_up : cube V = Graupel.Keygen.Program.cube V := funext fun i => by rw [cube, told_up]; rfl
theorem trit_up : trit V = Graupel.Keygen.Program.trit V := funext fun i => by rw [trit, told_up]; rfl
theorem signing_up : signing V = Graupel.Keygen.Program.signing V := funext fun i => by rw [signing, trit_up]; rfl
theorem gram_up : gram V = Graupel.Keygen.Program.gram V := by rw [gram, times_up]; rfl
theorem pair_up : pair V = Graupel.Keygen.Program.pair V := by funext c i; rw [pair, both_up]; rfl
theorem digits_up : digits V = Graupel.Keygen.Program.digits V := by funext c k; rw [digits, pair_up]; rfl
theorem join_up (l : Line) : ∀ i x, join V l i x = Graupel.Keygen.Program.join V (up l) i x
  | _, [] => rfl
  | _, [_] => by simp [join, Graupel.Keygen.Program.join]
  | i, x :: y :: rest => by rw [join, Graupel.Keygen.Program.join, join_up l, both_up]
theorem segments_up (L : ℕ → Line) (c x) : ∀ r, segments V L c x r = Graupel.Keygen.Program.segments V (up ∘ L) c x r
  | 0 => rfl
  | r + 1 => by rw [segments, Graupel.Keygen.Program.segments, segments_up L c x r, join_up]; rfl
theorem ranges_up : ranges V = Graupel.Keygen.Program.ranges V := by funext c r; rw [ranges, segments_up, digits_up]; rfl
theorem goods_up : goods V = Graupel.Keygen.Program.goods V := by rw [goods, told_up]; rfl
theorem chosen_up : chosen V = Graupel.Keygen.Program.chosen V := funext fun x => by rw [chosen, goods_up]; rfl
theorem tested_up : tested V = Graupel.Keygen.Program.tested V := funext fun x => by
  rw [tested, square_up, square_up, gram_up]; rfl
theorem ends_up : ends V = Graupel.Keygen.Program.ends V := by
  funext e r; rw [ends, segments_up, digits_up, chosen_up, told_up]; rfl
theorem passes_up : passes V = Graupel.Keygen.Program.passes V := funext fun x => by rw [passes, ends_up, told_up]; rfl
theorem secret_up : secret V = Graupel.Keygen.Program.secret V := funext fun k => by
  rw [secret, sk_up, skSquare_up, lockOk_up, signing_up, gram_up, passes_up]; rfl
theorem value_up (l : Line) (i : ℕ) : value V l i = Graupel.Keygen.Program.value V (up l) i := by
  cases l <;> simp only [value, sk_up, secret_up, cube_up, ranges_up, signing_up, gram_up, skSquare_up, tested_up, chosen_up, ends_up] <;> rfl
theorem tie_up (k : ℕ) : ((carrier k).elim 0 fun y => told V y.1 y.2) = Graupel.Keygen.Program.tie V k := by
  have : Graupel.Keygen.Program.carrier k = (carrier k).map fun y => (up y.1, y.2) := by
    rw [Graupel.Keygen.Program.carrier, ← up_order, List.findSome?_map, carrier, List.map_findSome?]
    refine congrArg (List.findSome? · order) (funext fun l => ?_)
    cases l <;> first | rfl | simp [up, apply_ite (Option.map _)]
  rw [Graupel.Keygen.Program.tie, this]
  cases carrier k
  exacts [rfl, congrFun (told_up V _) _]

theorem same : Same := by
  refine ⟨rfl, rfl, rfl, fun V => ⟨fun n => ?_, .rfl, fun n => ?_, fun σ first one => ⟨?_, fun r => ?_⟩⟩⟩
  · rw [← up_rounds, Graupel.Keygen.Program.forms, List.flatMap_map]
    exact List.flatMap_congr fun l _ => by simp only [up_len, up_mask, value_up]; rfl
  · unfold test Wire.check Graupel.Keygen.Program.Passes
    rw [told_up, told_up, goods_up]
    split_ifs <;> simp_all [up, bind, Except.bind, pure, Except.pure]
  · refine Prod.ext rfl (Prod.ext (funext fun k => congrArg _root_.MoulinUnaided.el ?_) (funext fun k => ?_))
    · simp only [kept, tie_up, Graupel.Keygen.Program.kept, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Graupel.Keygen.Program.unit,
        Graupel.Keygen.Program.cell, show σ Graupel.Keygen.Layout.one = _ from one]
      cases first <;> simp <;> rfl
    · simp only [RowsOf.held, rowOf, kept, tie_up, ← Algebra.smul_def, ← map_smul, ← map_add]
      rw [told_up]; rfl
  · refine Prod.ext rfl (Prod.ext (funext fun k => congrArg _root_.MoulinUnaided.el ?_) (funext fun k => ?_))
    · simp only [kept, Pi.zero_apply, ite_self, add_zero]; rfl
    · simp only [RowsOf.held, kept, Pi.zero_apply, map_zero, zero_mul, add_zero]; rfl
section
open Graupel.Keygen.Program (On placeOf form form_at placeOf_onto placeOf_inj placeOf_lt known_le forms_mem)
theorem form_share {f : Val} (hf : f ∈ On Graupel.Keygen.Program.order) (σ : ℕ → Fp) : shareOf σ (form f) = f σ := by
  show (form f).on (fun v => σ (placeOf v)) + (form f).2 * σ Graupel.Keygen.Layout.one = _
  simp only [Moulin.Engine.Form.on, form_at, show ∀ f : Val, (form f).2 = f (Pi.single Graupel.Keygen.Layout.one 1) from fun _ => rfl]
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha, rfl⟩ := hf
    simp only [Graupel.Keygen.Program.cell, Pi.single_apply]
    rcases (known_le ha).lt_or_eq with lt | rfl
    · obtain ⟨v, hv, rfl⟩ := placeOf_onto lt
      rw [sum_eq_single v, if_pos hv, if_pos rfl, if_neg lt.ne, one_mul, zero_mul, add_zero]
      · intro w _ ne
        split_ifs with hw e
        exacts [absurd (placeOf_inj hw hv e.symm) ne, zero_mul _, zero_mul _]
      · exact fun n => absurd (mem_univ v) n
    · rw [sum_eq_zero, if_pos rfl, one_mul, zero_add]
      intro w _
      split_ifs with hw e
      exacts [absurd e (placeOf_lt hw).ne', zero_mul _, zero_mul _]
  | zero => simp
  | add f g _ _ hf hg =>
    rw [Pi.add_apply f g σ, ← hf, ← hg]
    simp only [Pi.add_apply, ite_add_zero, add_mul, sum_add_distrib]
    ring
  | smul c f _ hf =>
    rw [Pi.smul_apply c f σ, ← hf]
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_ite, ite_mul, mul_assoc, mul_zero, zero_mul]
theorem in_order (V : ℕ → Fp) {n : ℕ} (h4 : 4 ≤ n) (h : n < 18) {g : Val}
    (hg : g ∈ Graupel.Keygen.Program.forms V (Graupel.Keygen.Program.rounds n)) : g ∈ On Graupel.Keygen.Program.order := by
  obtain ⟨l, hl, hg⟩ := List.mem_flatMap.1 hg
  exact forms_mem (V := V) (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, List.mem_flatMap.2 ⟨n, List.mem_range'_1.2 ⟨h4, by omega⟩, hl⟩, hg⟩))
theorem map_through {α β γ : Type} (l : List α) (f : α → γ) (g : α → β) (h : β → γ) (e : ∀ a ∈ l, h (g a) = f a) :
    l.map f = (l.map g).map h := by
  rw [List.map_map]; exact List.map_congr_left fun a ha => (e a ha).symm
theorem sends (σ V : ℕ → Fp) {n : ℕ} (h4 : 4 ≤ n) (h : n < 18) :
    (forms V (rounds n)).map (· σ) = ((forms V (rounds n)).map form).map (shareOf σ) :=
  map_through _ _ form (shareOf σ) fun g hg => form_share (in_order V h4 h ((same.2.2.2 V).1 n ▸ hg)) σ
theorem walk_follows {G : Moulin.Engine.Setup} {ω : Type} (read : List (Val × Fp) → ω) (σ) (f : ℕ) : ∀ n say y, 4 ≤ n → n + f ≤ 18 →
    Follows (G := G) σ (walk read σ f n y) (Graupel.Keygen.Program.steps f n say y) := by
  induction f with
  | zero => exact fun _ _ _ _ _ => ⟨_, rfl, rfl⟩
  | succ f ih =>
    intro n say y h4 h18
    have lt : n < 18 := by omega
    rw [walk, Graupel.Keygen.Program.steps, ← (same.2.2.2 _).1 n, Follows]
    refine ⟨rfl, sends σ _ h4 lt, fun h e => ?_⟩
    rw [List.length_map] at e
    dsimp only
    rw [← e, List.take_length]
    rcases q : test ((y ++ h.v).getD · 0) n with a | ⟨⟨⟩⟩
    · rw [if_neg fun c => by rw [(((same.2.2.2 _).2.2.1 n).2 c)] at q; cases q]; trivial
    · rw [if_pos (((same.2.2.2 _).2.2.1 n).1 q)]; exact ih (n + 1) false _ (by omega) (by omega)
end
theorem laid : Laid := fun G t => ⟨⟨rfl, rfl, fun _ _ => .rfl⟩, fun ω read mine cells g => by
  simp only [run, Graupel.Keygen.Program.layout, shown_eq, (same.2.2.2 _).2.1]
  split_ifs
  exacts [walk_follows _ _ _ _ _ _ le_rfl le_rfl, trivial]⟩

/-! ## The numbers -/
abbrev Goal := Graupel.Keygen.Whole.Target
def code : Target → ℕ | .rows l => l | .key => 34 | .shares l => 35 + l
theorem code_inj : Function.Injective code := fun a b e => by
  cases a <;> cases b <;> simp only [code] at e <;> first | rfl | omega | exact congrArg _ (Fin.ext (by omega))
def kindOf : Goal → Target | .rows l _ => .rows l | .key _ => .key | .shares l _ => .shares l
theorem target_no (t : Goal) : target t.no = kindOf t := code_inj (by revert t; decide +kernel)
theorem no_onto : ∀ i < 248, ∃ t : Goal, t.no = i := by decide +kernel
theorem no_lt : ∀ t : Goal, t.no < 248 := by decide +kernel
def slot (t : Goal) : Fin 248 := ⟨t.no, no_lt t⟩
theorem no_inj (t t' : Goal) (e : t.no = t'.no) : t = t' := ((Fintype.bijective_iff_surjective_and_card slot).2
  ⟨fun i => let ⟨t, e⟩ := no_onto i i.2; ⟨t, Fin.ext e⟩, by decide +kernel⟩).1 (Fin.ext e)
theorem numbered : Numbered := by
  have coin (x k r a) : (Graupel.Keygen.Program.held x).2.2.1 k r a =
      x (.inr (.ofNat 16 ((12 * k + (3 * r.val + a.val)) / 3), .inr (.inl (.ofNat 3 (3 * r.val + a.val))))) := congrArg x (by revert k r a; decide)
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => ⟨(Nat.add_assoc ..).symm, (Nat.add_assoc ..).symm⟩, fun _ => (Nat.add_assoc ..).symm,
    coin, fun s V σ h k r a => ?_, fun t => ⟨(target_no t).trans (by cases t <;> rfl), fun j => ?_⟩⟩
  · have : 3 * r.val + a.val < 12 := by omega
    rw [coin]
    simp only [Late.coinShare, upTo, h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some]
    rfl
  have : ∑ t' : Goal with t'.no < t.no, Nat.clog 3 t'.p = firstDigit t.no :=
    sum_nbij (·.no) (fun _ h => mem_range.2 (mem_filter.1 h).2) (fun a _ b _ => no_inj a b)
      (fun i h => let ⟨a, e⟩ := no_onto i ((mem_range.1 h).trans (no_lt t)); ⟨a, by simpa [e] using h, e⟩)
      fun a _ => by rw [target_no]; cases a <;> rfl
  simp only [Graupel.Keygen.Whole.Cell.no, Graupel.Keygen.Whole.Bare.no, this, At.n]
  omega
end Refine.GraupelKeygen.Program
