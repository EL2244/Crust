import Cost.Proof.IntRing
import Moulin.Counted.BytesGame
import Moulin.Counted.IntBall
import Moulin.Counted.IntRing
import Moulin.Counted.IntTop
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n t : ℕ}

abbrev padOf (b : ℕ) : Rep (Pad b) := table (sized (wd (2 ^ b)))
instance : Fact (23 ≤ 23) := ⟨le_rfl⟩
theorem wd_pow (h : b ≤ 23) : wd (2 ^ b) ≤ 25 := by rw [wd_eq, Nat.size_pow]; omega
theorem wd_q : wd q ≤ 25 := by decide +kernel

theorem rotMod (k : ℕ) [NeZero k] (hk : wd k ≤ 25) : Made 450 fun c => ∀ E g (y : Vec 6 (ZMod k)) u w, sized (wd 512) g u →
    table (sized (wd k)) y w → Ev E (pair u w) (rot g y) (table (sized (wd k))) c 3100000 :=
  ⟨_, fun E g y u w p p' => by
    have : Has _ g u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have := Nat.mul_le_mul hk hk
    refine Ev.mono (r := table (sized _)) inferInstance (fun _ z i => ⟨(z i).1, (z i).2.trans (by omega)⟩) ?_
    generalize wd k = x at *; simp only [wd_eq, sz, sz'', Nat.reduceMul, max_self] at *; omega, Sized.out.trans (by rw [wd_eq] at hk; simp only [sz, sz'']; omega)⟩
instance {g} {y : Pad b} {r} [f : Fact (b ≤ 23)] [h : Ev E v g (sized a) c m] [h' : Ev E v y r c' m'] [s : Sub r (padOf b)] :
    Ev E v (rot g y) (padOf b) (.comp (rotMod (2 ^ b) (wd_pow f.out)).code (.pair c c')) (m + m' + 1 + 3100000 + 1) :=
  h.via h' fun u w p p' => (rotMod (2 ^ b) (wd_pow f.out)).spec E g y u w ⟨p.1, p.1 ▸ Small.out g⟩ (s.out _ _ p')
instance {g} {y : Vec 6 Fq} {r} [h : Ev E v g (sized a) c m] [h' : Ev E v y r c' m'] [s : Sub r (vec 6)] :
    Ev E v (rot g y) (vec 6) (.comp (rotMod q wd_q).code (.pair c c')) (m + m' + 1 + 3100000 + 1) :=
  h.via h' fun u w p p' => (rotMod q wd_q).spec E g y u w ⟨p.1, p.1 ▸ Small.out g⟩ (s.out _ _ p')
theorem enc_tight (b : ℕ) (hb : b ≤ 23) : Made 330 fun c => ∀ E x w, vec 6 x w → Ev E w (enc' b x) (padOf b) c 5600000 :=
  have : Fixed b := ⟨⟩
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    refine Ev.le inferInstance ?_
    interval_cases b <;> decide +kernel, Sized.out.trans (by interval_cases b <;> decide +kernel)⟩
instance {x r} [f : Fact (b ≤ 23)] [h : Ev E v x r c m] [s : Sub r (vec 6)] :
    Ev E v (enc' b x) (padOf b) (.comp (enc_tight b f.out).code c) (m + 5600000 + 1) :=
  h.comp fun w p => (enc_tight b f.out).spec E x w (s.out _ _ p)
theorem addMod (k : ℕ) [NeZero k] (hk : wd k ≤ 25) : Made 250 fun c => ∀ E (x y : Vec 6 (ZMod k)) u w, table (sized (wd k)) x u →
    table (sized (wd k)) y w → Ev E (pair u w) (x + y) (table (sized (wd k))) c 1400000 :=
  ⟨_, fun E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have := Nat.mul_le_mul (Nat.succ_le_succ hk) hk
    refine Ev.le inferInstance ?_
    generalize wd k = x at *; simp only [wd_eq, sz, sz'', Nat.reduceMul, max_self, Nat.succ_eq_add_one] at *; omega, Sized.out.trans (by rw [wd_eq] at hk; simp only [sz, sz'']; omega)⟩
theorem subMod (k : ℕ) [NeZero k] (hk : wd k ≤ 25) : Made 250 fun c => ∀ E (x y : Vec 6 (ZMod k)) u w, table (sized (wd k)) x u →
    table (sized (wd k)) y w → Ev E (pair u w) (x - y) (table (sized (wd k))) c 2500000 :=
  ⟨_, fun E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have := Nat.mul_le_mul (Nat.succ_le_succ hk) hk
    have := Nat.mul_le_mul hk hk
    refine Ev.le inferInstance ?_
    generalize wd k = x at *; simp only [wd_eq, sz, sz'', Nat.reduceMul, max_self, Nat.succ_eq_add_one] at *; omega, Sized.out.trans (by rw [wd_eq] at hk; simp only [sz, sz'']; omega)⟩
section
variable {x y : Pad b} {r r' : Rep (Pad b)} [f : Fact (b ≤ 23)] [h : Ev E v x r c m] [s : Sub r (padOf b)] [h' : Ev E v y r' c' m']
  [s' : Sub r' (padOf b)]
instance : Ev E v (x + y) (padOf b) (.comp (addMod (2 ^ b) (wd_pow f.out)).code (.pair c c')) (m + m' + 1 + 1400000 + 1) :=
  h.via h' fun u w p p' => (addMod (2 ^ b) (wd_pow f.out)).spec E x y u w (s.out _ _ p) (s'.out _ _ p')
end
section
variable {x y : Vec 6 Fq} {r r' : Rep (Vec 6 Fq)} [h : Ev E v x r c m] [s : Sub r (vec 6)] [h' : Ev E v y r' c' m'] [s' : Sub r' (vec 6)]
instance : Ev E v (x + y) (vec 6) (.comp (addMod q wd_q).code (.pair c c')) (m + m' + 1 + 1400000 + 1) :=
  h.via h' fun u w p p' => (addMod q wd_q).spec E x y u w (s.out _ _ p) (s'.out _ _ p')
instance : Ev E v (x - y) (vec 6) (.comp (subMod q wd_q).code (.pair c c')) (m + m' + 1 + 2500000 + 1) :=
  h.via h' fun u w p p' => (subMod q wd_q).spec E x y u w (s.out _ _ p) (s'.out _ _ p')
end
theorem centred5' : Made 200 fun c => ∀ E (x : Vec 5 Fq) w, vec 5 x w → Ev E w (centred x) (table (sized 26)) c 400000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 5 Fq} {r} [h : Ev E v x r c m] [s : Sub r (vec 5)] :
    Ev E v (centred x) (table (sized 26)) (.comp centred5'.code c) (m + 400000 + 1) :=
  h.comp fun w p => centred5'.spec E x w (s.out _ _ p)
theorem modq5' : Made 260 fun c => ∀ a E (x : Vec 5 ℤ) w, table (sized a) x w → Ev E w (modq x) (vec 5) c (1100000 + 30720 * a) :=
  ⟨_, fun a E x w p => have : Has _ x w := ⟨p⟩
    Ev.mono (r := table (sized _)) inferInstance (fun _ z i => ⟨(z i).1, (z i).2.trans (by omega)⟩)
      (by simp only [wd_eq, sz, sz'', Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 5 ℤ} [h : Ev E v x (table (sized a)) c m] :
    Ev E v (modq x) (vec 5) (.comp modq5'.code c) (m + (1100000 + 30720 * a) + 1) := h.comp (modq5'.spec a E x)
theorem centred6 : Made 200 fun c => ∀ E (x : Vec 6 Fq) w, vec 6 x w → Ev E w (centred x) (table (sized 26)) c 480000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 6 Fq} {r} [h : Ev E v x r c m] [s : Sub r (vec 6)] :
    Ev E v (centred x) (table (sized 26)) (.comp centred6.code c) (m + 480000 + 1) :=
  h.comp fun w p => centred6.spec E x w (s.out _ _ p)
end Cost
