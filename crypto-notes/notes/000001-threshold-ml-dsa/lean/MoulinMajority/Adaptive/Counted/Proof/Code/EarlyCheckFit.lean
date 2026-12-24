-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyCheckFit`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.AlgFit
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyPad
import MoulinMajority.Counted.Proof.Programs.ProgDot
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ ι : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

theorem sum_getD [AddCommMonoid γ] (f : α → γ) (x : α) : ∀ l : List α, (l.map f).sum = ∑ j ∈ range l.length, f (l.getD j x)
  | [] => rfl
  | y :: l => by rw [List.map_cons, List.sum_cons, sum_getD f x l, List.length_cons, sum_range_succ', add_comm]; rfl
def quick (l : List ((ι × ℕ) × Vals)) (g n : ℕ) : Option (ℕ → Vals) :=
  if ∀ z ∈ l.drop g, ∀ i < n, combo (weighted (l.take g) z.1.2) i = z.2 i then
    some fun _ i => if i < n then combo (weighted (l.take g) 0) i else 0 else none
theorem combo_eq {L : List ι} {S : Finset ι} {x : ι → ℕ} {y : ι → Vals} (h : Lists L S) (e : ℕ) :
    combo (weighted (L.map fun a => ((a, x a), y a)) e) = through x S y e := by
  rw [through, ← h.sum]; simp only [combo, weighted, List.map_map, Function.comp_def, ← weight_eq h]
theorem weighed64_made : Made 5200 fun c => ∀ (ι : Type) [Data ι] [Inj ι] E (z : Held (_root_.Cost.both (many (_root_.Cost.both node cellsT) 64) (sized 32) :
    _root_.Cost.Rep (List ((ι × ℕ) × Vals) × ℕ))), Ev E z.w (weighted z.a.1 z.a.2) (many (_root_.Cost.both twin cellsT) 64) c (2 ^ 28) :=
  ⟨_, fun ι _ _ E z => by
    have h0 := fun (l : Held (many (node (ι := ι)) 64)) (y : Held (_root_.Cost.both (node (ι := ι)) cellsT)) (e : Held (sized 32 : _root_.Cost.Rep ℕ)) =>
      show Ev E (pair (pair (pair z.w l.w) y.w) e.w) (apart l.a y.a.1.1 e.a) twin _ _ by unfold apart; exact seekAs E _ _ _
    have h1 := fun (l : Held (many (node (ι := ι)) 64)) (y : Held (_root_.Cost.both (node (ι := ι)) cellsT)) =>
      show Ev E (pair (pair z.w l.w) y.w) (weightOn l.a y.a.1 z.a.2) twin _ _ from call2 (f := fun a b : Twin => a * b⁻¹) (fun z : Held (_root_.Cost.both twin twin) => seekAs E z.w (z.a.1 * z.a.2⁻¹) twin)
        (hold (apart l.a y.a.1.1) (seek E _ z.a.2) (h0 l y)) (hold (apart l.a y.a.1.1) (seek E _ y.a.1.2) (h0 l y))
    exact Ev.le (hold (fun l : List (ι × ℕ) => z.a.1.map fun y : (ι × ℕ) × Vals => (weightOn l y.1 z.a.2, y.2)) (seek E z.w (z.a.1.map Prod.fst)) fun l =>
      have := h1 l
      seekAs E (pair z.w l.w) (z.a.1.map fun y : (ι × ℕ) × Vals => (weightOn l.a y.1 z.a.2, y.2)) (many (_root_.Cost.both twin cellsT) 64)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem comboAt_made : Made 400 fun c => ∀ E g (W : List (Twin × Vals)) (i : ℕ) u₁ u₂, g ≤ 64 → many (_root_.Cost.both twin cellsT) g W u₁ → upto (2 ^ 22) i u₂ →
    Ev E (pair u₁ u₂) (combo W i) twin c (g * 3045 + 5921) :=
  ⟨_, fun E g W i u₁ u₂ e p q => combo_at W i ▸ (ev_dotT (f := fun y : Twin × Vals => y.1) (g := fun y : Twin × Vals => y.2 i)
    (⟨_, _, rfl, p, le_rfl⟩ : Ev E (pair u₁ u₂) W _ .fst 1) (by omega) (m' := 62) fun z _ =>
      have : Has (upto (2 ^ 22)) i u₂ := ⟨q⟩; Ev.le (seekAs E _ _ _) (by decide +kernel)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem fit_le {X C K : ℕ} (hk : k ≤ 128) (h : (k + 1) * X ≤ K) : k * (n * X + C) + (n * X + C) ≤ n * K + 129 * C :=
  calc _ = n * ((k + 1) * X) + (k + 1) * C := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ (by omega))
theorem quick_made : Made 14000 fun c => ∀ (ι : Type) [Data ι] [Inj ι] E (l : List ((ι × ℕ) × Vals)) (g n : ℕ) u₁ u₂ u₃,
    Has (many (_root_.Cost.both node cellsT) 128) l u₁ → Has (upto 64) g u₂ → Has (upto (2 ^ 22)) n u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (quick l g n) (maybe (lower 1 (short n))) c (n * 13080000 + 33 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun ι _ _ E l g n u₁ u₂ u₃ hl hg hn => ?_, ?_⟩
  · have e := hg.out.2; have e' := hn.out.2; have e'' := hl.out.1
    have s₁ : n.size ≤ 23 := Nat.size_le.2 (by omega)
    have s₂ : (128 - g).size ≤ 8 := Nat.size_le.2 (by omega)
    have h0 := Ev.le (n := 2 ^ 15) ((seek E (pair (pair u₁ u₂) u₃) (l.take g)).as (r' := many (_root_.Cost.both node cellsT) g) fun _ p =>
      p.le (List.length_take_le ..)) (by decide +kernel)
    have wt := fun {v c₁ c₂} {B : List ((ι × ℕ) × Vals)} {k} (p₁ : Ev E v B (many (_root_.Cost.both node cellsT) g) c₁ 20) (p₂ : Ev E v k (sized 32) c₂ 40) =>
      (call2 (f := weighted) (weighed64_made.spec ι E) (p₁.as (r' := many (_root_.Cost.both node cellsT) 64) fun _ p => p.le (p.1.trans e)) p₂).as
        (r' := many (_root_.Cost.both twin cellsT) g) fun _ p => p.le (by simpa [weighted] using p₁.long)
    have cell := fun {v} (W : Held (many (_root_.Cost.both twin cellsT) g)) (i : Held (upto (2 ^ 22))) => use2
      (⟨_, 3, rfl, W.ok, le_rfl⟩ : Ev E (pair (pair v W.w) i.w) W.a _ (.comp .snd .fst) 3) (ev_snd i.ok) fun _ _ => comboAt_made.spec E g W.a i.a _ _ e
    have h1 := fun w (z : Held (_root_.Cost.both (node (ι := ι)) cellsT)) (W : Held (many (_root_.Cost.both twin cellsT) g)) (i : Held (upto (2 ^ 22))) =>
      Ev.le (n := g * 3045 + 6170) (hold (fun y : Twin => y = z.a.2 i.a) (cell (v := pair w z.w) W i)
        fun y => Ev.le (n := 230) (seekAs E _ _ (sized 2)) (by decide +kernel)) (by omega)
    have h2 := fun (B : Held (many (_root_.Cost.both (node (ι := ι)) cellsT) g)) (z : Held (_root_.Cost.both (node (ι := ι)) cellsT)) =>
      Ev.le (n := n * (g * 3045 + 6240) + (2 ^ 28 + 2 ^ 8)) (hold (fun W : List (Twin × Vals) => ∀ i < n, combo W i = z.a.2 i)
        (wt (Ev.le (⟨_, 3, rfl, B.ok, le_rfl⟩ : Ev E (pair (pair (pair (pair u₁ u₂) u₃) B.w) z.w) B.a _ (.comp .snd .fst) 3) (by decide))
          (Ev.le (seek E _ z.a.1.2) (by decide +kernel))) fun W =>
        Ev.le (n := n * (g * 3045 + 6240) + 20) (evAllBelow (N := n) (f := fun i => combo W.a i = z.a.2 i)
          (hn := ⟨⟨_, 7, rfl, ⟨hn.out.1, le_rfl⟩, le_rfl⟩⟩) (c' := .comp .snd (.comp .fst (.comp .fst .fst)))
          (h := fun i => h1 _ z W ⟨i.a, i.w, i.ok.1, i.ok.2.trans e'⟩)) (by
            simp only [Nat.add_assoc]; exact sum_le (by omega) (by omega))) (by omega)
    have h3 := fun B : Held (many (_root_.Cost.both (node (ι := ι)) cellsT) g) =>
      have := Ev.le (n := 2 ^ 13) ((seek E (pair (pair (pair u₁ u₂) u₃) B.w) (l.drop g)).as (r' := many (_root_.Cost.both node cellsT) (128 - g)) fun _ p =>
        p.le (by rw [List.length_drop]; omega)) (by decide +kernel)
      have := h2 B
      Ev.le (n := (128 - g) * (n * (g * 3045 + 6240) + (2 ^ 28 + 2 ^ 9)) + 2 ^ 14)
        (seek E (pair (pair (pair u₁ u₂) u₃) B.w) (∀ z ∈ l.drop g, ∀ i < n, combo (weighted B.a z.1.2) i = z.2 i)) (by
          rw [Nat.add_comm (2 ^ 13 + 2), Nat.add_assoc]; exact sum_le (by omega) (by omega))
    have h4 := fun B : Held (many (_root_.Cost.both (node (ι := ι)) cellsT) g) =>
      Ev.le (n := n * (g * 3045 + 6240) + (2 ^ 28 + 2 ^ 9)) (hold (fun W : List (Twin × Vals) => fun (_ i : ℕ) => if i < n then combo W i else 0)
        (wt (Ev.le (ev_snd (v := pair (pair u₁ u₂) u₃) B.ok) (by decide)) (Ev.le (ev_num 0 32) (by decide))) fun W =>
        ev_lower (N := 1) (ev_upto (by decide)) fun z _ => Ev.le (n := n * (g * 3045 + 6240) + 20) (ev_short (N := n)
          (⟨_, 7, rfl, ⟨hn.out.1, le_rfl⟩, le_rfl⟩ : Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) B.w) W.w) z.w) n (upto n)
            (.comp .snd (.comp .fst (.comp .fst .fst))) 7) (e'.trans (by decide))
          (fun i l => (use2 (⟨_, 5, rfl, W.ok, le_rfl⟩ : Ev E _ W.a _ (.comp .snd (.comp .fst .fst)) 5) (ev_snd (r := upto (2 ^ 22)) ⟨i.ok.1, i.ok.2.trans e'⟩)
            fun _ _ => comboAt_made.spec E g W.a i.a _ _ e).as fun _ p => by rw [if_pos l]; exact p) fun i l => if_neg (not_lt.2 l)) (by
            rw [Nat.add_assoc]; exact sum_le (by omega) (by omega))) (by rw [Nat.size_one]; omega)
    have h5 := fit_le (n := n) (C := 2 ^ 28 + 2 ^ 9) (Nat.sub_le 128 g)
      ((by decide +kernel : ∀ g ≤ 64, (128 - g + 1) * (g * 3045 + 6240) ≤ 13080000) g e)
    refine (h0.keep fun u p => (h3 ⟨_, u, p⟩).branch (fun _ => test_zero)
      (fun q => ((h4 ⟨_, u, p⟩).tag 1 fun _ t => And.intro rfl t).as fun _ t => by rw [quick, if_pos q]; exact t)
      fun q => evNone.as fun _ t => by rw [quick, if_neg q]; exact t).le ?_
    exact (show ∀ X Y, X + Y ≤ n * 13080000 + 129 * (2 ^ 28 + 2 ^ 9) → 1 + 2 ^ 15 + 1 + (X + 2 ^ 14 + max (Nat.size 1 + 1 + Y + 1) 1 + 1) + 1 ≤
      n * 13080000 + 33 * 2 ^ 30 by intro X Y h; rw [Nat.size_one]; omega) _ _ h5
  · exact Sized.out.trans (by decide +kernel)
section
variable {L : List ι} {S : Finset ι} {x : ι → ℕ} {y : ι → Vals} {f : ℕ}
theorem fit_through {S' : Finset ι} {C} (h : fit x S f y = some C) (sub : S' ⊆ S) (hx : Set.InjOn x S) (h128 : ∀ a ∈ S, x a ≤ 128)
    (hf : f + 1 ≤ #S') (e : ℕ) : curve f C e = through x S' y e := by
  rw [← through_curve (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e)) hf C]
  exact sum_congr rfl fun b hb => by rw [fit_spec h b (sub hb)]
theorem fit_quick (h : Lists L S) (hx : Set.InjOn x S) (h128 : ∀ a ∈ S, x a ≤ 128) (hf : f + 1 ≤ #S) (hf' : f ≤ 63)
    (h0 : ∀ a ∈ S, ∀ i, n ≤ i → y a i = 0) {r : _root_.Cost.Rep Vals} (u : maybe (lower 1 r) (quick (L.map fun a => ((a, x a), y a)) (f + 1) n) w) :
    maybe (lower 1 r) (fit x S f y) w := by
  have h1 : Lists (L.take (f + 1)) (L.take (f + 1)).toFinset := ⟨h.nodup.sublist (List.take_sublist ..), fun _ => List.mem_toFinset.symm⟩
  have sub : (L.take (f + 1)).toFinset ⊆ S := fun a e => (h.mem a).1 (List.mem_of_mem_take (List.mem_toFinset.1 e))
  have card : #(L.take (f + 1)).toFinset = f + 1 := by rw [← h1.length, List.length_take, h.length]; omega
  have dot := combo_eq (x := x) (y := y) h1
  have far (e i) (l : n ≤ i) : through x (L.take (f + 1)).toFinset y e i = 0 := by
    rw [through, Finset.sum_apply]; exact sum_eq_zero fun a g => by rw [Pi.smul_apply, h0 a (sub g) i l, smul_zero]
  simp only [quick, ← List.map_take, ← List.map_drop, dot, List.forall_mem_map] at u
  split_ifs at u with e
  · have all (a) (g : a ∈ S) : y a = curve f (coefs (based ((L.take (f + 1)).map fun a => ((a, x a), y a)))) (x a) := by
      rw [curve_coefs h1 card hf']
      rcases List.mem_append.1 ((List.take_append_drop (f + 1) L).symm ▸ (h.mem a).2 g) with g' | g'
      · exact (through_at (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e)) y (List.mem_toFinset.2 g')).symm
      · exact funext fun i => (lt_or_ge i n).elim (fun l => (e a g' i l).symm) fun l => by rw [far _ i l, h0 a g i l]
    obtain ⟨C, e'⟩ := fit_of_curve all
    have : C 0 = fun i => if i < n then through x (L.take (f + 1)).toFinset y 0 i else 0 := by
      have := fit_through e' sub hx h128 card.ge 0
      rw [curve, sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp), pow_zero, one_smul] at this
      funext i; rw [this]; split_ifs with l; exacts [rfl, far 0 i (not_lt.1 l)]
    rw [e']; exact ⟨u.1, fun i l => by obtain rfl := Nat.lt_one_iff.1 l; rw [this]; exact u.2 0 l⟩
  · cases e' : fit x S f y with
    | none => exact u
    | some C =>
      refine absurd (fun a g i _ => ?_) e
      rw [← fit_through e' sub hx h128 card.ge, ← fit_spec e' a ((h.mem a).1 (List.mem_of_mem_drop g))]
end
theorem ev_quick [Fair G] {S : Finset (Party G)} {y : Party G → Vals} {ρ f : ℕ} (e : S ⊆ G.members ρ) (hf : f + 1 ≤ #S) (h0 : ∀ a ∈ S, ∀ i, n ≤ i → y a i = 0)
    (h : Ev E v ((S.sort (· ≤ ·)).map fun a => ((a, G.point a), y a)) (many (_root_.Cost.both node cellsT) 128) c m) (h' : Ev E v f (upto 63) c' m')
    (hn : n ≤ 2 ^ 22) : Ev E v (fit G.point S f y) (maybe (lower 1 vals))
      (.comp quick_made.code (.pair (.pair c (ap .add c' (.num 1))) (.num n))) (m + m' + (n * 13080000 + 33 * 2 ^ 30) + 50) := by
  have h1 : Ev E v (f + 1) (upto (63 + 1)) (ap .add c' (.num 1)) _ := Ev.want
  refine ((use3 h h1 ((ev_upto (hn.trans (by decide))).as (r' := upto (2 ^ 22)) fun _ u => ⟨u.1, hn⟩) fun _ _ _ p₁ p₂ p₃ =>
    quick_made.spec _ E _ _ n _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩).as fun _ p => fit_quick (.sort S) (((Fair.ok (G := G)).2 ρ).1.injOn.mono (coe_subset.2 e))
      (fun a _ => point_le a) hf h'.most h0 ?_).le (by rw [show wd 63 = 7 by decide +kernel, show wd 1 = 2 by decide +kernel]; omega)
  revert p; cases quick _ _ n
  exacts [id, fun p => ⟨p.1, fun i l => short.le (p.2 i l) hn⟩]
end MoulinMajority.Adaptive.Code.Early
