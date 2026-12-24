import Moulin.Counted.Absorb.Span
import Moulin.Counted.Stream.Calls
import MoulinMajority.Counted.Proof.Forgery.AnsCode
open Cost MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Ans
noncomputable section
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Cost.Circuit Cost.Circuit.Ab'
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Ans (tailC tail same look Short has_num has_bit bit live look_eq size_past ev_same)
open MoulinMajority.Counted.Programs.Ans renaming cut → cutN
open MoulinMajority.Counted.Programs.Ans renaming past → pastN
variable {E : Library} {v : Val} {c c' c'' : Code} {a b d k m m' m'' x y z : ℕ} {p : Prop}

def pick (x y z : ℕ) : ℕ := if x = 0 then z else y
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] [h'' : Ev E v z (sized d) c'' m''] :
    Ev E v (pick x y z) (sized (max b d)) (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (p := x ≠ 0) (fun _ g => by rw [(sized_num.1 g).1]; simp)
    (fun q => h'.as fun _ g => by rw [pick, if_neg q]; exact ⟨g.1, g.2.trans (le_max_left ..)⟩)
    fun q => h''.as fun _ g => by rw [pick, if_pos (not_not.1 q)]; exact ⟨g.1, g.2.trans (le_max_right ..)⟩
def blank (_ : Prop) : ℕ := 0
instance [h : Ev E v p (sized 2) c m] : Ev E v (blank p) (sized 2) (ap .sub c c) (m + m + 1 + 4 + 1) := Ev.op (k := 4) .sub h h fun u u' g g' => by
  rw [g.1, g'.1]; by_cases q : p <;> simp [Op.run, code, q, sized, blank, Val.nat, Val.size]
def top : ℕ := 2 ^ 512
instance : Ev E v top (sized 514) (.num (2 ^ 512)) 514 := ev_num _ _ (by rw [top, Nat.size_pow])
def dead (x : ℕ) : Prop := x = 0
instance (priority := 1100) [h : Ev E v x (sized a) c m] [h' : Ev E v p (sized b) c' m'] :
    Ev E v (dead x ∧ p) (sized 2) (.ite c (.num 0) c') (m + max 1 m' + 1) :=
  h.branch (p := ¬ dead x) (fun _ g => by rw [(sized_num.1 g).1]; simp [dead]) (fun q => ev_false fun e => q e.1)
    fun q => h'.test (by simp [not_not.1 q])
instance : Short (num (cutN x k)) (k + 1) := ⟨Nat.succ_le_succ (Ans.size_cut ..)⟩

section
variable (N S : Val) (w y : ℕ) (au : Prop)
def headP : Prop := cutN y 24 = 514
def nameN : ℕ := look N (num (cutN (cutN (pastN y 24) 512 + pick (pastN y 536) top (blank au)) 513))
def restN : ℕ := pick (pastN y 536) (pastN y 536) 1
def hitP : Prop := ¬ au ∧ live (nameN N y au) ∧ headP y
def okP : Prop := hitP N y au ∧ dead (pastN w 193) ∧ dead (pastN (restN y) 24801) ∧ True
def four (t c w y : ℕ) : Val := pair (num t) (pair (num c) (pair (num w) (num y)))
def highK : Val := if hitP N y au then four 8 (nameN N y au - 1) w (restN y) else four 4 0 w y
def lowK : Val := if tieP w y (headP y) then four 2 0 w y else highK N w y au
def heldK : Val := pair (num (nameN N y au - 1)) (pair (num (cutN w 193)) (num (cutN (restN y) 24801)))
def outV : Val := pair (pair (pair (pair (lowK N w y au) (num 10240)) (pair (highK N w y au) (num 268425216)))
  (pair (Ans.bit (¬ tieP w y (headP y) ∧ okP N w y au)) (Ans.bit (okP N w y au)))) (pair S (heldK N w y au))
end

section
variable {L : Lent} {g r i l : ℕ} {T : Val} {U Y : Ab'}
@[irreducible] def reads (k a : ℕ) : ℕ := (k + 2 * a) * a
theorem reads_le {X k' : ℕ} (e : reads k a = X) (h : k ≤ k') : X ≤ (k' + 2 * a) * a := by
  unfold reads at e; exact e ▸ Nat.mul_le_mul_right a (by omega)
instance (priority := 1050) [Live' Y] [Wire' Y r] [Txt' Y k] [Siz Y z] [Fits z] [Wire' U i] :
    Gt' L a g (.op .get) (node (tb T U) Y) U (reads (r + k + i) a + k + 1) := by unfold reads; exact gt_get
instance : Fits (min x 513 + 3) := ⟨by omega⟩
instance : Gt' L a g tailC (node (Ab'.span l (min x 584)) (kn (num Moulin.P))) (Ab'.nat 1 1) 3000 :=
  gt_tail.from (nodes (span_in (min_le_right ..)) (.refl _))
end
theorem slack_of (ℓ : ℕ) : ∃ σ, (∀ x ≤ 4 * ℓ + 8192, x / 18446744073709551616 ≤ σ) ∧ 1048576 * σ ≤ ℓ :=
  ⟨(4 * ℓ + 8192) / 18446744073709551616, fun _ h => Nat.div_le_div_right h, by omega⟩
abbrev keyAb (b u v : ℕ) : Ab' := node (Ab'.nat 4 4) (node (Ab'.nat b 0) (node (Ab'.nat u 0) (Ab'.nat (max v 1) 1)))
abbrev keysAb (b u v : ℕ) : Ab' :=
  node (node (node (keyAb b u v) (kn (num 10240))) (node (keyAb b u v) (kn (num 268425216)))) (node (Ab'.nat 1 1) (Ab'.nat 1 1))
abbrev heldAb (b u v : ℕ) : Ab' := node (reg b) (node (Ab'.nat (min u 193) 0) (Ab'.nat (min (max (v - 536) 1) 24801) 1))
abbrev inAb (N S : Val) (b u : ℕ) (U Y : Ab') : Ab' := node (Ab'.span 1 1) (node (node (Ab'.nat u 0) Y) (node (tb N (reg b)) (tb S U)))
theorem prep : Made 1800 fun c => (∀ o, Cost.Plain o c 0) ∧
    (∀ (E : Library) (N S : Val) (w y a b : ℕ) (au : Prop), Ans.cells 300 N N → w.size + 1 ≤ a → y.size + 1 ≤ b → 2 ≤ b →
      Ev E (pair (Ans.bit au) (pair (pair (num w) (num y)) (pair N S))) (outV N S w y au) same c (12000 + 4 * a + 12 * b)) ∧
    ∀ (L : Lent) (a g b u v : ℕ) (N S : Val) (U : Ab'), b ≤ 300 → ∃ n,
      Gt' L a g c (inAb N S b u U (if v ≤ 536 then Ab'.nat v 0 else Ab'.span 537 v)) (node (keysAb b u v) (node (tb S U) (heldAb b u v))) n ∧
      n + 2 * u + (u + v) / 64 ≤ 1060 + 8 * (u + v) + 4 * b + (min (max (v - 23) 2) 513 + 7 + b + 2 * a) * a := by
  unfold Made
  apply Exists.intro
  refine ⟨⟨?_, fun E N S w y a b au hN hw hy hb => ?_, fun L a g b u v N S U hb => ?_⟩, ?_⟩
  rotate_left
  · have : Cost.Has (Ans.cells 300) N N := ⟨hN⟩
    have : Cost.Has same S S := ⟨rfl⟩
    have := has_num hw; have := has_num hy; have := has_bit
    have tl := fun v x c m [h : Ev E v x (sized 585) c m] => Ans.tail_ev.at h (ev_num Moulin.P 45)
    have keep {v x c m} (h : Ev E v x same c m) : Ev E v (pair v x) same (.pair .id c) (1 + m + 1) :=
      ((ev_same (E := E) (c := .id) (v := v) rfl).two h).as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g']; rfl
    let v₀ := pair (Ans.bit au) (pair (pair (num w) (num y)) (pair N S))
    have s₁ := keep (inferInstance : Ev E (pair (Ans.bit au) (pair (pair (num w) (num y)) (pair N S))) (Ans.bit (cutN y 24 = 514)) same _ _)
    have s₂ := fun P : Prop => keep (inferInstance : Ev E (pair (pair (Ans.bit au) (pair (pair (num w) (num y)) (pair N S))) (Ans.bit P))
      (pair (num (look N (num (cutN (cutN (pastN y 24) 512 + pick (pastN y 536) top (blank au)) 513))))
        (pair (Ans.bit (w = 7249175142880567716409634230464365 ∧ P ∧ pastN y 1120 = 1 ∧ tail (cutN (pastN y 536) 584) Moulin.P))
          (num (pick (pastN y 536) (pastN y 536) 1)))) same _ _)
    have s₃ := fun (P T : Prop) (n r : ℕ) [Cost.Has (sized 301) n (num n)] => keep (inferInstance : Ev E
      (pair (pair (pair (Ans.bit au) (pair (pair (num w) (num y)) (pair N S))) (Ans.bit P)) (pair (num n) (pair (Ans.bit T) (num r))))
      (pair (Ans.bit (¬ au ∧ live n ∧ P)) (num (n - 1))) same _ _)
    have s₄ := fun (P T I : Prop) (n r c : ℕ) [Cost.Has (sized b) r (num r)] [Cost.Has (sized 301) c (num c)] => keep (inferInstance : Ev E
      (pair (pair (pair (pair (Ans.bit au) (pair (pair (num w) (num y)) (pair N S))) (Ans.bit P)) (pair (num n) (pair (Ans.bit T) (num r))))
        (pair (Ans.bit I) (num c)))
      (pair (if I then pair (num 8) (pair (num c) (pair (num w) (num r))) else pair (num 4) (pair (num 0) (pair (num w) (num y))))
        (Ans.bit (I ∧ dead (pastN w 193) ∧ dead (pastN r 24801) ∧ True))) same _ _)
    have s₅ := fun (P T I O : Prop) (n r c : ℕ) (K : Val) [Cost.Has (sized b) r (num r)] [Cost.Has (sized 301) c (num c)] [Cost.Has same K K] =>
      (inferInstance : Ev E
      (pair (pair (pair (pair (pair (Ans.bit au) (pair (pair (num w) (num y)) (pair N S))) (Ans.bit P)) (pair (num n) (pair (Ans.bit T) (num r))))
        (pair (Ans.bit I) (num c))) (pair K (Ans.bit O)))
      (pair (pair (pair (pair (if T then pair (num 2) (pair (num 0) (pair (num w) (num y))) else K) (num 10240)) (pair K (num 268425216)))
        (pair (Ans.bit (¬ T ∧ O)) (Ans.bit O))) (pair S (pair (num c) (pair (num (cutN w 193)) (num (cutN r 24801)))))) same _ _)
    have n₁ : (nameN N y au).size ≤ 300 := (look_eq hN _).2
    have := has_num (x := nameN N y au) (Nat.succ_le_succ n₁)
    have := has_num (x := nameN N y au - 1) (Nat.succ_le_succ ((Nat.size_le_size (Nat.sub_le ..)).trans n₁))
    have := has_num (x := restN y) (a := b) (by have := size_past y 536; unfold restN pick; split_ifs; exacts [hb, by omega])
    have : Cost.Has same (highK N w y au) (highK N w y au) := ⟨rfl⟩
    exact Ev.le (Ans.Ev.next (Ans.Ev.next (Ans.Ev.next (Ans.Ev.next s₁ (s₂ (headP y)))
      (s₃ (headP y) (tieP w y (headP y)) (nameN N y au) (restN y)))
      (s₄ (headP y) (tieP w y (headP y)) (hitP N y au) (nameN N y au) (restN y) (nameN N y au - 1)))
      (s₅ (headP y) (tieP w y (headP y)) (hitP N y au) (okP N w y au) (nameN N y au) (restN y) (nameN N y au - 1) (highK N w y au)))
      (by clear s₁ s₂ s₃ s₄ s₅; simp +ground only [wd_eq]; omega)
  · obtain ⟨σ, slack, hσ⟩ := slack_of (u + v)
    have zero := gt_eq₂ (L := L) (a := a) (g := g) (i := 0) (j := 1) (h := ⟨rfl⟩)
    split_ifs with h
    · have := gt_dead (L := L) (a := a) (g := g) (X := Ab'.nat v 0) (i := 536) h
      have := gt_dead (L := L) (a := a) (g := g) (X := Ab'.nat v 0) (i := 1120) (by omega)
      have := gt_dead (L := L) (a := a) (g := g) (X := kn (num 1)) (i := 24801) (by decide)
      have := gt_lowBy' (L := L) (a := a) (g := g) (X := kn (num 1)) (i := 24801)
      refine ⟨_, Gt'.into inferInstance ?_, ?_⟩
      · simp +ground only []
        repeat' first | exact .refl _ | apply nodes | exact nat_le (by omega) (by omega)
      · simp +ground only []
        generalize e₁ : reads _ a = k₁
        have h₁ := reads_le e₁ (k' := min (max (v - 23) 2) 513 + 7 + b) (by omega)
        clear e₁
        repeat (generalize e₂ : _ / 18446744073709551616 = q; replace e₂ := e₂ ▸ slack _ (by omega))
        omega
    by_cases h' : v ≤ 1120
    · have := gt_dead (L := L) (a := a) (g := g) (X := Ab'.span 537 v) (i := 1120) h'
      refine ⟨_, Gt'.into inferInstance ?_, ?_⟩
      · simp +ground only []
        repeat' first | exact .refl _ | apply nodes | exact nat_le (by omega) (by omega) | exact span_in (by omega)
      · simp +ground only []
        generalize e₁ : reads _ a = k₁
        have h₁ := reads_le e₁ (k' := min (max (v - 23) 2) 513 + 7 + b) (by omega)
        clear e₁
        repeat (generalize e₂ : _ / 18446744073709551616 = q; replace e₂ := e₂ ▸ slack _ (by omega))
        omega
    · clear zero
      refine ⟨_, Gt'.into inferInstance ?_, ?_⟩
      · simp +ground only []
        repeat' first | exact .refl _ | apply nodes | exact nat_le (by omega) (by omega) | exact span_in (by omega)
      · simp +ground only []
        generalize e₁ : reads _ a = k₁
        have h₁ := reads_le e₁ (k' := min (max (v - 23) 2) 513 + 7 + b) (by omega)
        clear e₁
        repeat (generalize e₂ : _ / 18446744073709551616 = q; replace e₂ := e₂ ▸ slack _ (by omega))
        omega
  · exact Sized.out.trans (by decide +kernel)
  · exact fun o => Cost.Plain.mono inferInstance (by decide)
end MoulinMajority.Counted.Forgery.Ans
