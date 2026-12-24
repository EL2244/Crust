-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.AlgQuick`.
import MoulinMajority.Adaptive.Counted.Proof.Code.AlgFit
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatSet
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {α : Type} {E : Library} {v w : Val} {c c' d : Code} {j k m m' n N : ℕ} {r : _root_.Cost.Rep α} {ι : Type}

theorem weightedFew_made : Made 5000 fun g => ∀ (ι : Type) [Data ι] [Inj ι] (r : _root_.Cost.Rep Vals) E
    (z : Held (_root_.Cost.both (many (_root_.Cost.both node r) 64) (sized 32) : _root_.Cost.Rep (List ((ι × ℕ) × Vals) × ℕ))),
    Ev E z.w (weighted z.a.1 z.a.2) (many (_root_.Cost.both twin r) 64) g (2 ^ 31 + 2 ^ 15) :=
  ⟨_, fun ι _ _ r E z => by
    have A : Ev E z.w (z.a.1.map Prod.fst) (many node 256) _ _ :=
      (Ev.want (r := many node 64)).as fun _ q => q.le (q.1.trans (by decide))
    refine' (A.keep fun u p => ?a).le ?b
    case a =>
      unfold weighted
      generalize z.a.1.map Prod.fst = l at p
      have : Has _ l u := ⟨p⟩
      exact Ev.want
    case b => decide +kernel, Sized.out.trans (by decide +kernel)⟩
theorem passing_made : Made 6500 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E k N (l : List ((ι × ℕ) × Vals)) (e : ℕ) u wl we, k ≤ 64 → N ≤ longer →
    upto N N u → many (_root_.Cost.both node (short N)) k l wl → sized 32 e we →
    Ev E (pair (pair u wl) we) (combo (weighted l e)) (short N) g (N * (k * 3045 + 6051) + (2 ^ 31 + 2 ^ 16)) :=
  ⟨_, fun ι _ _ E k N l e u wl we hk hN h₀ h₁ h₂ => by
    have A := (call2 (f := weighted) (weightedFew_made.spec ι (short N) E) (⟨_, _, rfl, h₁.le (h₁.1.trans hk), le_rfl⟩ :
      Ev E (pair (pair u wl) we) l (many (_root_.Cost.both node (short N)) 64) (.comp .snd .fst) 3) (ev_snd h₂)).as (r' := many (_root_.Cost.both twin (short N)) k)
      fun _ p => p.le (by simpa [weighted] using h₁.1)
    exact (((⟨_, _, rfl, h₀, le_rfl⟩ : Ev E (pair (pair u wl) we) N (upto N) (.comp .fst .fst) 3).two A).comp fun _ ⟨x, y, q, p, p'⟩ => q ▸
      combo_made.spec E k N N _ x y (by omega) hN p p').le (by omega), Sized.out.trans (by decide +kernel)⟩
def atZero (l : List ((ι × ℕ) × Vals)) (f : ℕ) : Option (ℕ → Vals) :=
  if ∀ y ∈ l.drop (f + 1), y.2 = combo (weighted (l.take (f + 1)) y.1.2) then some fun _ => combo (weighted (l.take (f + 1)) 0) else none
theorem nodes_le {f : ℕ} (hf : f ≤ 63) (N X : ℕ) (e : X = N * ((f + 1) * 3045 + 6051)) :
    (127 - f) * (3 + max (5 + (3 + (15 + (X + (2 ^ 31 + 2 ^ 16)) + 1) + 1 + 5 + 500 * N + 20) + 1) 1 + 1 + (127 - f).size + 23) + X ≤
      N * 13093500 + 127 * (2 ^ 31 + 2 ^ 17) :=
  have e₂ : (127 - f).size ≤ 7 := Nat.size_le.2 (by omega)
  calc _ ≤ (127 - f) * (X + 500 * N + (2 ^ 31 + 2 ^ 17)) + (X + 500 * N) := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right ..)
    _ = N * ((127 - f + 1) * ((f + 1) * 3045 + 6551)) + (127 - f) * (2 ^ 31 + 2 ^ 17) := by rw [e]; ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ ((by decide +kernel : ∀ f ≤ 63, (127 - f + 1) * ((f + 1) * 3045 + 6551) ≤ 13093500) f hf))
      (Nat.mul_le_mul_right _ (by omega))
theorem atZero_made : Made 14000 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E N (l : List ((ι × ℕ) × Vals)) (f : ℕ) u wl wf, N ≤ longer →
    upto N N u → many (_root_.Cost.both node (short N)) 128 l wl → upto 63 f wf →
    Ev E (pair u (pair wl wf)) (atZero l f) (maybe (lower 1 (short N))) g (N * 13093500 + 2 ^ 38 + 2 ^ 25) :=
  ⟨_, fun ι _ _ E N l f u wl wf hN h₀ h₁ h₂ => by
    have hf := h₂.2
    have L : Ev E (pair u (pair wl wf)) l _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h₁, le_rfl⟩
    have F : Ev E (pair u (pair wl wf)) f (upto 63) (.comp .snd .snd) 3 := ⟨_, _, rfl, h₂, le_rfl⟩
    have F' : Ev E (pair u (pair wl wf)) (f + 1) (sized _) _ _ := Ev.wantCode
    have h1 : Ev E (pair u (pair wl wf)) (l.take (f + 1)) (many (_root_.Cost.both node (short N)) (f + 1)) _ _ :=
      (inferInstance : Ev E _ (l.take (f + 1)) _ _ _).as fun _ p => p.le (List.length_take_le ..)
    have h2 : Ev E (pair u (pair wl wf)) (l.drop (f + 1)) (many (_root_.Cost.both node (short N)) (127 - f)) _ _ :=
      (inferInstance : Ev E _ (l.drop (f + 1)) _ _ _).as fun _ p => p.le (by have := h₁.1; simp; omega)
    obtain ⟨X, hX⟩ : ∃ X, X = N * ((f + 1) * 3045 + 6051) := ⟨_, rfl⟩
    have P (e : ℕ) wB we (p : many (_root_.Cost.both node (short N)) (f + 1) (l.take (f + 1)) wB) (q : sized 32 e we) :
        Ev E (pair (pair u wB) we) (combo (weighted (l.take (f + 1)) e)) (short N) passing_made.code (X + (2 ^ 31 + 2 ^ 16)) :=
      hX ▸ passing_made.spec ι E _ N _ e u wB we (by omega) hN h₀ p q
    refine' (h1.keep fun wB p => ?a).le ?b
    case a =>
      have T (y : Held (_root_.Cost.both node (short N) : _root_.Cost.Rep ((ι × ℕ) × Vals))) :
          Ev E (pair (pair (pair u (pair wl wf)) wB) y.w) (y.a.2 = combo (weighted (l.take (f + 1)) y.a.1.2)) (sized 2) _ _ :=
        have g := Ev.comp (E := E) (v := pair (pair (pair u (pair wl wf)) wB) y.w) (e := ()) (r := fun _ t => t = pair (pair u wB) y.w.fst.snd)
          (c := .pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) (.comp (.comp .snd .fst) .snd))
          ⟨_, 15, rfl, rfl, le_rfl⟩ fun _ q => q ▸ P _ wB _ p y.ok.1.2
        ev_eqBy (ev_pair (ev_ss y.ok.2) g)
          (⟨_, _, rfl, h₀, le_rfl⟩ : Ev E (pair (pair (pair u (pair wl wf)) wB) y.w) N (upto N) (.comp .fst (.comp .fst .fst)) 5) hN
      have D := h2.inRound (s := wB)
      have Z := Ev.comp (E := E) (v := pair (pair u (pair wl wf)) wB) (e := ()) (r := fun _ t => t = pair (pair u wB) (num 0))
        (c := .pair (.pair (.comp .fst .fst) .snd) (.num 0)) ⟨_, 7, rfl, rfl, le_rfl⟩
        fun _ q => q ▸ P 0 wB _ p ⟨rfl, by decide⟩
      exact (inferInstance : Ev E _ (∀ y ∈ l.drop (f + 1), y.2 = combo (weighted (l.take (f + 1)) y.1.2)) (sized 2) _ _).branch (fun _ => test_zero)
        (fun e => ((ev_lower (f := fun _ => combo (weighted (l.take (f + 1)) 0)) (ev_upto (N := 1) (by decide)) fun _ _ => Z.inRound).tag 1
          fun _ q => And.intro rfl q).as fun _ q => by rwa [atZero, if_pos e]) fun e => evNone.as fun _ q => by rwa [atZero, if_neg e]
    case b =>
      have g := nodes_le hf N X hX
      clear P hX
      generalize (127 - f) * _ = A at g ⊢
      simp only [show wd 63 = 7 by decide +kernel, show wd 128 = 9 by decide +kernel, show Nat.size 128 = 8 by decide +kernel, Nat.size_one]
      omega, Sized.out.trans (by decide +kernel)⟩
variable {L : List ι} {S : Finset ι} {x : ι → ℕ} {y : ι → Vals} {f : ℕ}
theorem combo_through (h : Lists L S) (e : ℕ) : combo (weighted (L.map fun a => ((a, x a), y a)) e) = through x S y e := by
  rw [through, ← h.sum]; simp only [combo, weighted, List.map_map, Function.comp_def, ← weight_eq h]
theorem fit_atZero (h : Lists L S) (hx : Set.InjOn x S) (h128 : ∀ a ∈ S, x a ≤ 128) (hf : f + 1 ≤ #S) (hf' : f ≤ 63) {r : _root_.Cost.Rep Vals}
    (u : maybe (lower 1 r) (atZero (L.map fun a => ((a, x a), y a)) f) w) : maybe (lower 1 r) (fit x S f y) w := by
  have h1 : Lists (L.take (f + 1)) (L.take (f + 1)).toFinset := ⟨h.nodup.sublist (List.take_sublist ..), fun _ => List.mem_toFinset.symm⟩
  have sub : (L.take (f + 1)).toFinset ⊆ S := fun a e => (h.mem a).1 (List.mem_of_mem_take (List.mem_toFinset.1 e))
  have card : #(L.take (f + 1)).toFinset = f + 1 := by rw [← h1.length, List.length_take, h.length]; omega
  have via {C} (g : fit x S f y = some C) (e : ℕ) : curve f C e = through x (L.take (f + 1)).toFinset y e := by
    rw [← through_curve (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e)) card.ge C]
    exact sum_congr rfl fun b hb => by rw [fit_spec g b (sub hb)]
  simp only [atZero, ← List.map_take, ← List.map_drop, combo_through h1, List.forall_mem_map] at u
  split_ifs at u with e
  · have all (a) (g : a ∈ S) : y a = curve f (coefs (based ((L.take (f + 1)).map fun a => ((a, x a), y a)))) (x a) := by
      rw [curve_coefs h1 card hf']
      rcases List.mem_append.1 ((List.take_append_drop (f + 1) L).symm ▸ (h.mem a).2 g) with g' | g'
      · exact (through_at (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e)) y (List.mem_toFinset.2 g')).symm
      · exact e a g'
    obtain ⟨C, e'⟩ := fit_of_curve all
    have := via e' 0
    rw [curve, sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp), pow_zero, one_smul] at this
    rw [e']; exact ⟨u.1, fun i l => by obtain rfl := Nat.lt_one_iff.1 l; rw [this]; exact u.2 0 l⟩
  · cases e' : fit x S f y with
    | none => exact u
    | some C => exact absurd (fun a g => by rw [← via e', ← fit_spec e' a ((h.mem a).1 (List.mem_of_mem_drop g))]) e
variable {G : Setup}
abbrev zeroCode (c : Code) : Code := .comp atZero_made.code (.pair (.num long) (.comp (.pair .fst .snd) c))
theorem ev_fitZero [Fair G] {S : Finset (Party G)} {y : Party G → Vals} {ρ : ℕ} (e : S ⊆ G.members ρ) (hf : f + 1 ≤ #S)
    (g : Ev E v ((S.sort (· ≤ ·)).map fun a => ((a, G.point a), y a), f) (_root_.Cost.both (many (_root_.Cost.both node vals) 256) (upto 63)) c m) :
    Ev E v (fit G.point S f y) (maybe (lower 1 vals)) (zeroCode c) (m + 201 * 2 ^ 38) := by
  have hl : ((S.sort (· ≤ ·)).map fun a => ((a, G.point a), y a)).length ≤ 128 := by
    rw [List.length_map, length_sort]; exact (card_le_card e).trans (card_on ρ)
  refine (((ev_upto long_le).two (g.comp (e' := ()) (c' := .pair .fst .snd) (m' := 3) (r' := fun _ t => ∃ a b, t = pair a b ∧
    many (_root_.Cost.both node (short long)) 128 ((S.sort (· ≤ ·)).map fun a => ((a, G.point a), y a)) a ∧ upto 63 f b)
    fun _ u => ⟨_, _, rfl, ⟨_, _, rfl, u.1.le hl, u.2⟩, le_rfl⟩)).comp
    fun _ ⟨u, _, q, p, a, b, e', s, s'⟩ => q ▸ e' ▸ (atZero_made.spec _ E long _ f u a b long_le p s s').as fun _ p =>
      fit_atZero (.sort S) (((Fair.ok (G := G)).2 ρ).1.injOn.mono (coe_subset.2 e)) (fun a _ => point_le a) hf s'.2 p).le (by unfold long; omega)
theorem fitZero_made : Made 15000 fun c => ∀ (G : Setup) κ (E : Library) (β π : ℕ) [Lends E G κ β π] (ρ : ℕ)
    (z : Held (_root_.Cost.both seatSet (_root_.Cost.both (upto 63) (table vals)) : _root_.Cost.Rep (Finset (Party G) × ℕ × (Party G → Vals)))),
    z.a.1 ⊆ G.members ρ → z.a.2.1 + 1 ≤ #z.a.1 →
    Ev E z.w (fit G.point z.a.1 z.a.2.1 z.a.2.2) (maybe (lower 1 vals)) c (201 * 2 ^ 38 + 2 ^ 20 + 256 * π) :=
  ⟨_, fun G κ E β π l ρ z e hf => (ev_fitZero e hf ev_into).le (by
    rw [show Nat.size 256 = 9 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
