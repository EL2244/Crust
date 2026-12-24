import Glaze.Game.Proof.Line.ShapeCode
import Glaze.Game.Proof.Line.SlopeCode
/-! # Code for the twist of one cheater -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Cheater
open Common hiding Vec
open MeasureTheory Real Classical JointTest Heavy Cost Cost.Val
open Cost.Leak (fits abs_lt_of abs_div_le held_lt below expNeg ev_pair scaled_le ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x : ℤ} {r : Rep α} {r' : Rep β}
open Cost.Short (ev_up ev_sf ev_fst)

theorem ex_each {p : Fin n → PMF α} [Fixed n] (h : ∀ i : Fin n, Ex E 0 J (.pair v (num i)) (sample (p i)) r c m) :
    Ex E 0 J v (sample (each n p)) (table r) (Cost.times (.num n) (.num 0) (eachBody c)) (n * (m + 4 * n.size + 28) + wd n + 12) :=
  Ex.alike (alike_each _ p) (Ex.each (f := fun i => sample (p i)) (s := fun _ => r) (hk := ⟨evFixedUpto⟩) (h := fun i => by rw [i.ok.1]; exact h i.a))
abbrev Coins := Fin 257 → Fin 257 → Fin (2 ^ 26)
theorem coins_made : Cost.Made 200 fun g => ∀ v, Plays v (Common.unif Coins) (table (table (sized 28))) g 12000000 :=
  ⟨_, fun v Q R J => Ex.mono (r := table (table (sized _))) inferInstance (fun _ _ q i j => sized_le (by decide +kernel) (q i j)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem flip_made : Cost.Made 200 fun g => ∀ E (σ : ℤ) (f : Fin 257 → ℤ) u w, σ = 1 ∨ σ = -1 → (∀ i, |f i| ≤ 2 ^ 16) → int 6 σ u → small f w →
    Ev E (.pair u w) (fun i => -σ * f i) small g 120000 :=
  ⟨_, fun E σ f u w h l p p' => have : Has _ σ u := ⟨p⟩; have : Has _ f w := ⟨p'⟩
    Ev.mono (r := table (sized _)) inferInstance (fun _ y i => ⟨(y i).1, (y i).1 ▸ (fits (a := 16) (by
      rcases h with rfl | rfl <;> simpa using l i)).trans (by decide)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The side picks one of two values. -/
theorem side_made : Cost.Made 20 fun g => ∀ (β : Type) (r : Rep β) E (f : ℤ → β) (σ : ℤ) u w, σ = 1 ∨ σ = -1 → int 6 σ u → both r r (f 1, f (-1)) w →
    Ev E (.pair u w) (f σ) r g 8 :=
  ⟨.ite (.comp .fst .fst) (.comp .snd .snd) (.comp .fst .snd), fun β r E f σ u w h p p' => by
    have S : Ev E (.pair u w) σ (sized 6) .fst 1 := ev_fst p
    have T := (inferInstance : Ev E (.pair u w) (σ < 0) (sized 2) _ _)
    refine (T.branch (m' := 3) (m'' := 3) (fun _ => test_zero) (fun e => ?_) fun e => ?_).le (by decide)
    · rw [show σ = -1 by omega]; exact rd _ _ p'.2
    · rw [show σ = 1 by omega]; exact rd _ _ p'.1, by decide⟩
theorem margin_le {ρ : Row} (h : ρ ∈ rows) {σ : ℤ} (s : σ = 1 ∨ σ = -1) : |margin ρ σ| ≤ 2 ^ 0 := by
  obtain ⟨a, b⟩ := (Prem.rowFacts h).B
  rw [margin, abs_le]
  rcases s with rfl | rfl <;> push_cast <;> constructor <;> nlinarith
theorem unit_le : |unit| ≤ 2 ^ 0 := by
  have a := log_two_gt_d9; have b := log_two_lt_d9
  rw [unit, abs_le]; constructor <;> linarith
theorem power_made : Cost.Made 600 fun g => ∀ E (z : (ℤ × ℕ) × (ℤ × ℤ) × ℤ) w, both (both (int 660) (sized 8)) (both (both (int 645) (int 2400)) (int 705)) z w →
    Ev E w (z.1.1 + z.1.2 * z.2.1.1 - z.1.2 * z.2.1.2 * z.2.2 / 2 ^ 60 : ℤ) (int 3200) g 1900000 :=
  ⟨_, fun E z w p => have : Has _ z w := ⟨p⟩
    Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

section
variable (ρ : Row) (κ : Chal) (σ : ℤ) (t : ℕ) (e : Entry)
/-- The test of the words and the last coin. -/
def lastBy (z : ℤ) (ω : Twist .spec) : PMF (Option (Twist .spec)) :=
  if Stays ω.word then keepBy (z + t * fix 640 (margin ρ σ) - t * utmost ρ κ σ e ω * fix 700 unit / 2 ^ 60) ω else pure none
/-- What follows the draws. -/
def closeBy (y : Shaped) (g₀ : Ints 257) (g : Fin 257 → Ints 258) (k : Coins) : PMF (Option (Twist .spec)) :=
  lastBy ρ κ σ t e (rise e (slope ρ κ t e) y) ⟨extendedBy e.a (startBy (fun i => -σ * keyOf ρ κ e i) e.a y.2 g₀) g, k, y.1.1, y.1.2⟩
theorem turned_eq : turnedBy ρ κ σ t e = shapeBy e (slope ρ κ t e) >>= fun y => (each 257 fun _ => normalBy) >>= fun g₀ => each 257 longBy >>= fun g =>
    Common.unif Coins >>= closeBy ρ κ σ t e y g₀ g := by unfold turnedBy closeBy lastBy; rfl
end
abbrev asked : Rep ((Chal × ℤ × ℕ) × Entry) := both (both chal (both (int 6) (sized 8))) entry
theorem last_made (hT : StaysCode) (hS : ScoreCode) {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made 86000 fun g => ∀ κ (σ : ℤ) (t : ℕ) e z ω u w, Cheats ρ κ σ t e →
    both asked (int 660) (((κ, σ, t), e), z) u → twist ω w → Plays (.pair u w) (lastBy ρ κ σ t e z ω) (maybe twist) g (2 ^ 46 + 2 ^ 42 + 40000000) :=
  have T : Cost.Made _ _ := hT
  have S := hS ρ hρ
  have B := const_made (fix_lt (k := 640) (margin_le hρ (.inl rfl)))
  have B' := const_made (fix_lt (k := 640) (margin_le hρ (.inr rfl)))
  have U := const_made (fix_lt (k := 700) unit_le)
  ⟨_, fun κ σ t e z ω u w h p q Q R J => by
    let v := Val.pair u w
    have test := (rd (E := lib) (v := v) (.comp .fst (.comp .fst .snd)) 5 q.1.1).comp (T.spec lib _)
    have s : Ev lib v σ (int 6) _ _ := rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 p.1.1.2.1
    have n : Ev lib v t (sized 8) _ _ := rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 p.1.1.2.2
    have score := ((ev_pair (ev_pair (rd (E := lib) (v := v) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 p.1.1.1)
      (rd (.comp .snd (.comp .fst .fst)) 5 p.1.2)) (ev_snd q)).comp fun y => S.spec lib κ e ω y h.fit h.small).comp fun y a => rd .snd 1 a.2
    have top := s.via score fun a b => side_made.spec _ (int 2400) lib (fun σ => utmost ρ κ σ e ω) σ a b h.side
    have rim := s.via (ev_pair (B.spec lib v) (B'.spec lib v)) fun a b => side_made.spec _ (int 645) lib (fun σ => fix 640 (margin ρ σ)) σ a b h.side
    have all := (ev_pair (ev_pair (rd (.comp .snd .fst) 3 p.2) n) (ev_pair (ev_pair rim top) (U.spec lib v))).comp (power_made.spec lib _)
    have yes := ex_via all (ev_snd q) fun a b a' b' => keep_made.spec _ twist _ ω 3200 a b a' b' Q R J
    have no : Ex lib 0 J v (sample (pure none : PMF (Option (Twist .spec)))) (maybe twist) (.num 0) 1 :=
      Ex.alike (.sure _ _) (Ex.pure (h := ⟨_, _, rfl, rfl, le_rfl⟩))
    rw [lastBy, apply_ite sample]
    exact (Ex.ite (h := test) (h' := yes) (h'' := no)).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tilt_le : ∀ ρ ∈ rows, tilt ρ ≤ 100 := by decide +kernel
theorem _root_.Glaze.Game.Line.turnedCode_of (hM : MassNear) (hN : NormalCode) (hL : LongCode) (hA : StartCode) (hC : ChainCode) (hT : StaysCode)
    (hS : ScoreCode) (h₁ : SlopeCode) (h₂ : ShapeCode) (h₃ : RiseCode) : TurnedCode := fun ρ hρ =>
  have N : Cost.Made _ _ := hN
  have L : Cost.Made _ _ := hL
  have A : Cost.Made _ _ := hA
  have C : Cost.Made _ _ := hC
  have D := h₁ ρ hρ
  have F : Cost.Made _ _ := h₂
  have G : Cost.Made _ _ := h₃
  have H := last_made hT hS hρ
  ⟨_, fun κ σ t e w h p Q R J => by
    obtain ⟨-, -, -, -, -, hl⟩ := hM ρ κ σ t e h
    have first := (ev_pair (ev_pair (rd (E := lib) (v := w) (.comp .fst .fst) 3 p.1.1) (rd (.comp .snd (.comp .snd .fst)) 5 p.1.2.2)) (rd .snd 1 p.2)).comp
      fun s => D.spec lib κ t e s h.fit h.small (h.tilt.trans (tilt_le ρ hρ))
    have rest := fun u (q : both small (sized 720) (keyOf ρ κ e, slope ρ κ t e) u) =>
      let v := Val.pair w u
      have l : sized 644 (slope ρ κ t e) u.snd := ⟨q.2.1, q.2.1 ▸ (held_lt (k := 643) (hl.trans_lt (by norm_num))).2⟩
      have X : Ev lib v (e, slope ρ κ t e) (both entry (sized 644)) _ _ := ev_pair (rd (.comp .snd .fst) 3 p.2) (rd (.comp .snd .snd) 3 l)
      have a : Ev lib v e.a small _ _ := rd (.comp .snd (.comp .fst (.comp .snd .fst))) 7 p.2.1.2
      have K := (rd (E := lib) (v := v) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 p.1.2.1).via (rd (.comp .fst .snd) 3 q.1)
        fun s s' => flip_made.spec lib σ _ s s' h.side (key_le h.small.2.2.2)
      have close := fun (y : Cost.Held shaped) (g₀ : Cost.Held (ints (n := 257))) (g : Cost.Held (table (ints (n := 258)) : Rep (Fin 257 → _)))
          (k : Cost.Held (table (table (sized 28)) : Rep Coins)) =>
        have Y : Ev lib (.pair (.pair (.pair (.pair v y.w) g₀.w) g.w) k.w) y.a (both shifts (int (P + 16))) _ _ := ev_up (ev_up (ev_sf y.ok.1))
        have a := ev_up (u := k.w) (ev_up (u := g.w) (ev_up (u := g₀.w) (ev_up (u := y.w) a)))
        have Z := (ev_pair (ev_pair (ev_up (ev_up (ev_up (ev_up K)))) a) (ev_pair (Y.comp fun s s' => rd .snd 1 s'.2) (ev_up (ev_sf g₀.ok)))).comp
          fun s s' => A.spec lib _ _ _ _ s s' y.ok.2
        have W := (ev_pair (ev_pair a Z) (ev_sf g.ok)).comp (C.spec lib _ _ _)
        have ω : Ev lib _ (⟨extendedBy e.a (startBy (fun i => -σ * keyOf ρ κ e i) e.a y.a.2 g₀.a) g.a, k.a, y.a.1.1, y.a.1.2⟩ : Twist .spec) twist _ _ :=
          (ev_pair (ev_pair W (ev_snd k.ok)) (Y.comp fun s s' => rd .fst 1 s'.1)).as fun _ => id
        have z := (ev_pair (ev_up (ev_up (ev_up (ev_up X)))) Y).comp fun s => G.spec lib e _ y.a s hl y.ok.2
        ex_via (p := sample (closeBy ρ κ σ t e y.a g₀.a g.a k.a)) (ev_pair (ev_up (ev_up (ev_up (ev_up (ev_fst (r := asked) p))))) z) ω
          fun s s' b b' => H.spec κ σ t e _ _ s s' h b b' Q R J
      ex_draw (f := fun y => (each 257 fun _ => normalBy) >>= fun g₀ => each 257 longBy >>= fun g => Common.unif Coins >>= closeBy ρ κ σ t e y g₀ g)
        (Ex.from X fun s s' => F.spec e _ s hl s' Q R J) fun y =>
      ex_draw (f := fun g₀ => each 257 longBy >>= fun g => Common.unif Coins >>= closeBy ρ κ σ t e y.a g₀ g) (ex_each (n := 257) fun i => N.spec _ Q R J) fun g₀ =>
      ex_draw (f := fun g => Common.unif Coins >>= closeBy ρ κ σ t e y.a g₀.a g) (ex_each (n := 257) fun i => (L.spec i Q R J).after (c' := .snd) (k := 1) rfl) fun g =>
      ex_draw (f := closeBy ρ κ σ t e y.a g₀.a g.a) (coins_made.spec _ Q R J) fun k => close y g₀ g k
    rw [turned_eq]
    exact (ex_keep first rest).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.turnedCode (hM : MassNear) (hN : NormalCode) (hL : LongCode) (hA : StartCode) (hC : ChainCode) (hT : StaysCode)
    (hS : ScoreCode) : TurnedCode := turnedCode_of hM hN hL hA hC hT hS slopeCode shapeCode riseCode

end Glaze.Game.Line.Cheater
