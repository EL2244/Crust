-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyCheckStep`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyParts
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowPad
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineMask
import MoulinMajority.Adaptive.Counted.Proof.Code.PlayMore
import MoulinMajority.Counted.Proof.Programs.AlgWide
open Cost Moulin MoulinMajority.Check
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
open MoulinMajority.Check (Sums weightAt)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ}
variable {x : Ctx G} {β : ℕ}

theorem quad_eq (x : Ctx G) (n : ℕ) : x.t.plan.quad x.at n =
    ofCoords fun c => (x.t.plan.points x.t x.i x.o false (x.t.plan.signs + x.t.plan.masks + n + c)).1 := rfl
theorem quad_made : Made 600 fun g => ∀ (G : Setup) E (x : Ctx G) (n : ℕ) u₁ u₂, Has ctx x u₁ → Has (upto (2 ^ 17)) n u₂ →
    Ev E (pair u₁ u₂) (x.t.plan.quad x.at n) four g (2700) :=
  ⟨_, fun _ _ _ _ _ _ _ _ => by rw [quad_eq]; exact Ev.le Ev.want (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance [h₁ : Ev E v x ctx c₁ m₁] [h₂ : Up E v n N c₂ m₂] [l : Le N (2 ^ 17)] :
    Ev E v (x.t.plan.quad x.at n) four (.comp quad_made.code (.pair c₁ c₂)) (m₁ + m₂ + 2700 + 2) :=
  use2 h₁ h₂.ev fun _ _ p₁ p₂ => quad_made.spec G E x n _ _ ⟨p₁⟩ ⟨p₂.1, p₂.2.trans l.out⟩
scoped instance (priority := 900) {x y : ℕ} [Numeral x] [h' : Up E v y N c' m'] :
    Ev E v (x * y) (upto (x * N)) (ap .mul (.num x) c') (wd x + m' + 1 + wd x * wd N + 1) :=
  Ev.upto (b := wd x + wd N) (have := h'.ev; have : Ev E v x (sized (wd x)) _ _ := evFixed; inferInstance) (Nat.mul_le_mul_left x h'.ev.most)
theorem masks_made : Made 800 fun g => ∀ (G : Setup) E (x : Ctx G) (n : ℕ) u₁ u₂, Has ctx x u₁ → Has (upto (2 ^ 16)) n u₂ →
    Ev E (pair u₁ u₂) (fun m => x.t.plan.quad x.at (n + 8 * m)) masks g (2 ^ 24) :=
  ⟨_, fun _ E x n _ _ _ _ => (ev_lower (N := 4100) Ev.want fun i _ => seek E _ (x.t.plan.quad x.at (n + 8 * i.a))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_masks (h₁ : Ev E v x ctx c₁ m₁) (h₂ : Ev E v n (upto (2 ^ 16)) c₂ m₂) :
    Ev E v (fun m => x.t.plan.quad x.at (n + 8 * m)) masks (.comp masks_made.code (.pair c₁ c₂)) (m₁ + m₂ + 2 ^ 24 + 2) :=
  use2 h₁ h₂ fun _ _ p₁ p₂ => masks_made.spec G E x n _ _ ⟨p₁⟩ ⟨p₂⟩
theorem ev_round {R : Fold} (h₁ : Ev E v R.len (upto 2049) c₁ m₁) (h₂ : Ev E v R.size (upto 2048) c₂ m₂) (h₃ : Ev E v R.first (upto 1) c₃ m₃)
    (h₄ : Ev E v R.at spots c₄ m₄) : Ev E v R rounding (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.num 0))))) (m₁ + m₂ + m₃ + m₄ + 5) :=
  ((h₁.two (h₂.two (h₃.two (h₄.two evEnd)))).as (by
    rintro _ ⟨_, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, -⟩; exact ⟨p₁, p₂, p₃, p₄⟩)).le (by omega)
theorem second_made : Made 3000 fun g => ∀ (G : Setup) E (t : Task G) u, Has view t u → Ev E u t.plan.second rounding g (2 ^ 32) := by
  apply Exists.intro; refine ⟨fun G E t u _ => ?_, ?_⟩
  · have h1 := seekAs E u ((lit 7 : Fp) ^ (lit (P - 1) / (2 * t.plan.k1))) fp
    have h2 := fun (z : Held fp) (i : Held (upto 4100)) =>
      seekAs E (pair (pair u z.w) i.w) (if i.a < t.plan.k1 then z.a ^ (2 * i.a) else z.a ^ (2 * (i.a - t.plan.k1) + 1)) fp
    exact (ev_round (R := t.plan.second) (seekUp E u t.plan.k1 2049) (seekUp E u t.plan.k2 2048) (seekUp E u 0 1)
      (h1.keep fun w p => ev_lower (N := 4100) (ev_upto (by decide) |>.le (le_refl 24)) fun i _ => h2 ⟨_, w, p⟩ i)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem fourth_made : Made 1000 fun g => ∀ (G : Setup) E (t : Task G) u, Has view t u → Ev E u t.plan.fourth rounding g (2 ^ 23) :=
  ⟨_, fun G E t u _ => (ev_round (R := t.plan.fourth) (seekUp E u (t.plan.k2 + 1) 2049) (seekUp E u 1 2048) (seekUp E u 1 1)
    (ev_lower (N := 4100) (ev_upto (by decide)) fun i _ => seekAs E (pair u i.w) (i.a : Fp) fp)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
scoped instance {t : Task G} [h : Ev E v t view c m] : Ev E v t.plan.second rounding (.comp second_made.code c) (m + 2 ^ 32 + 1) :=
  h.comp fun u p => second_made.spec G E t u ⟨p⟩
scoped instance {t : Task G} [h : Ev E v t view c m] : Ev E v t.plan.fourth rounding (.comp fourth_made.code c) (m + 2 ^ 23 + 1) :=
  h.comp fun u p => fourth_made.spec G E t u ⟨p⟩
theorem cons_made : Made 300 fun g => ∀ E (C : Pairing) (y : Kp × Kp) u₁ u₂, Has pairing C u₁ → Has (_root_.Cost.both four four) y u₂ →
    (∀ n, 2048 ≤ n → xy C n = 0) → Ev E (pair u₁ u₂) (C.cons y.1 y.2) pairing g (2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E C y u₁ u₂ _ _ e => ?_, ?_⟩
  · have h1 := fun i : Held (upto 2049) => seekAs E (pair (pair u₁ u₂) i.w) (if i.a = 0 then y else xy C (i.a - 1)) (_root_.Cost.both four four)
    exact (ev_pairing (C := C.cons y.1 y.2) (ev_table (N := 2049) (ev_upto (by decide)) (fun i _ => (h1 i).as fun _ q => by
      rcases i with ⟨_ | n, _⟩ <;> exact q) fun n l => by
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        exact (show xy (C.cons y.1 y.2) (n + 1) = 0 from e n (by omega)) ▸ Blank.out) (seek E _ C.z)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

scoped instance : _root_.Cost.Sub (seatOf x.t) cnt := ⟨fun _ _ u => sized_le (by decide) u.1⟩
theorem deal_on (x : Ctx G) (h : x.t.Ok) : x.t.dealers.toFinset ⊆ G.members x.t.committee := (dealers_subset x.t).trans h.1
theorem deal_many [F : Fair G] (h : x.t.Ok) : x.t.f + 1 ≤ #x.t.dealers.toFinset := by
  have := (dealers_card F.ok h).1; have := dealers_ge F.ok h; omega
theorem old_many [F : Fair G] (h : x.t.Ok) : x.t.f + 1 ≤ #x.t.parties := by have := f_bounds F.ok h; omega
theorem plays_fit [Fair G] {S : Finset (Party G)} {y : Party G → Vals} {ρ f : ℕ} (n : ℕ) (e : S ⊆ G.members ρ) (hf : f + 1 ≤ #S)
    (h : Ev E v ((S.sort (· ≤ ·)).map fun a => ((a, G.point a), y a)) (many (_root_.Cost.both node (short n)) 128) c m) (h' : Ev E v f (upto 63) c' m')
    (hn : n ≤ 2 ^ 22 := by decide) : PlaysEarly β E x.t x.o v (fitted S f y) (lower 1 vals) (.comp (.ite (.comp (.comp .fst .snd) .fst)
      (.comp (Plays.stay 0 .snd) (.pair (.comp (.pair .fst (.comp .snd .snd)) .fst) .snd))
      (.comp (Plays.stay 1 .id) (.pair (.comp .fst .fst) .snd))) (.pair (.comp (.pair .id
        (.comp quick_made.code (.pair (.pair c (ap .add c' (.num 1))) (.num n)))) .fst) .snd))
      (m + m' + (n * 13080000 + 33 * 2 ^ 30) + 50 + 32) :=
  Plays.fitted (ev_quick e hf (fun a g => let ⟨_, _, _, u, _⟩ := h.out
    let ⟨_, q⟩ := many_mem u ((a, G.point a), y a) (List.mem_map_of_mem ((mem_sort _).2 g)); q.2.2)
    (h.as fun _ u => many_mono (fun _ _ q => ⟨q.1, q.2.1.1⟩) u u.1) h' hn)
theorem field_made : Made 28000 fun g => ∀ (G : Setup) E N S (x : Ctx G) (R : Fold) (C : Pairing) (ρ : ℕ → Kp) (n k : ℕ) u₀ u₁ u₂ u₃ u₄ u₅,
    Has ctx0 x u₀ → Has rounding R u₁ → Has pairing C u₂ → Has masks ρ u₃ → Has (upto 63) n u₄ → Has (upto (2 ^ 22)) k u₅ →
    k ≤ N → R.size ≤ S → Stops R C k → Ev E (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅)
      (x.o.padded x.t x.i n (16 * R.len - 16) (flatten (R.masked C ρ))) vals g (N * (43200 * 2 ^ 11) + S * (1746200 * 2 ^ 11) + 20 * 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E N S x R C ρ n k u₀ u₁ u₂ u₃ u₄ u₅ _ p _ _ _ _ e e' st => ?_, ?_⟩
  · have hR : R.len ≤ 2049 := p.out.1.2
    have h1 := use4 (seek E (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) R) (seek E _ C) (seek E _ ρ) (seek E _ k) fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      Engine.halved_made.spec E N S R C ρ k _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ e e' st
    have h2 := fun (z : Held (lower (2 * R.len - 2) four)) (i : Held (upto (2 ^ 15))) (l : i.a < 16 * R.len - 16) =>
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) z.w) i.w) (f := z.a) (r := four) (n := 2 * R.len - 2)
        (x := i.a / 8) Ev.want Ev.wantCode (by omega)
      have : Ev E (pair (pair (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) z.w) i.w) (Fin.ofNat 8 i.a) _ _ _ :=
        (Ev.wantCode (e := i.a % lit 8)).fin rfl
      seekAs E (pair (pair (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) z.w) i.w) (Check.coords (z.a (i.a / 8)) (.ofNat 8 i.a)) fp
    have h3 := fun z : Held (lower (2 * R.len - 2) four) => Ev.le (n := 2 ^ 36 + 2 ^ 30) (ev_paddedTo (N := 2 ^ 15) (f := flatten z.a) (seek E _ x) (seek E _ n) ((seek E _ _).upto (by omega))
      (ev_lower (N := 2 ^ 15) (n := 16 * R.len - 16) ((seek E (pair (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) z.w) (16 * R.len - 16)).upto
        (by omega)) (h2 z))) (by decide +kernel)
    exact (h1.keep fun u q => h3 ⟨_, u, q⟩).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
scoped instance {r : Broadcast G} [h : Ev E v r (common β) c m] : Ev E v r.sum vals (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.1
theorem sums_made : Made 600 fun g => ∀ (G : Setup) E β (z : Held (_root_.Cost.both (common β) (sparse 0 vals) : _root_.Cost.Rep (Broadcast G × (Party G → Vals)))),
    Ev E z.w (fun m : Fin 6400 => (wide (skip (8 * m, 0) z.a.1.sum)).1) sums g (102 * 2 ^ 20) :=
  ⟨_, fun _ _ _ _ => Ev.le Ev.want (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem plays_summing {R : Fold} {y : PartyState G → ℕ → Kp} {f : Sums → PreCommit G γ} {r : _root_.Cost.Rep γ}
    (h : Ev E v (x.o.padded x.t x.i n (16 * R.len - 16) (flatten (y x.o))) vals c m)
    (h' : ∀ w (z : Held sums), PlaysEarly β E x.t x.o (pair (pair v w) z.w) (f z.a) r c' m') :
    PlaysEarly β E x.t x.o v ((foldRound x.t x.i n R y).bind f) r (.ite (Plays.head 1 0)
      (Plays.next (.comp c' (.pair (.comp (.pair .id (.comp sums_made.code .snd)) .fst) .snd)))
      (Plays.stay 2 (five (bodyCode c (.num 0) (.pair (.num 0) (.num 0)) (.pair (.num 0) (.num 0)) (.num 0) (.num 0)) (.num 0) (.num 0) (.num 0) (.num 0))))
      (max (m + 1 + 15 + 12) (1 + 102 * 2 ^ 20 + 1 + m' + 7) + 23) :=
  Plays.fly (s := { body := fun o => { sum := o.padded x.t x.i n (16 * R.len - 16) (flatten (y o)) } })
    (f := fun r _ => f fun m => (wide (skip (8 * m, 0) r.sum)).1) (ev_plain (ev_summed h ev_vals0)) fun z =>
    Plays.once ((ev_snd (x := ()) (r := fun _ u => u = z.w) rfl).comp fun _ e => e ▸ sums_made.spec G E β z) fun u p => h' z.w ⟨_, u, p⟩
end MoulinMajority.Adaptive.Code.Early
