import Cost.Proof.StepPick
import Rime.Counted.Proof.Kem.Via
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Common Cost.Val Rime Rime.Keygen
open Common (Prog call)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking size_le_of_lt)
open Rime.Counted.Library.Programs.Safe
open scoped ENNReal
variable {x : Caps} {α : Type} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {t v : Val} {n : ℕ} {c : Code}

def askFee (φ : Fees) : ℕ := φ.op + 40 * φ.cell + 2 * φ.μ + 14000
def kemPort (x : Caps) (φ : Fees) : Port (KemAsk x.G) KemAsk.Reply where
  call | .key m, u => u = .inl (code (1, m)) ∧ m < 2 ^ 300 | .enc m .., u => u = .inl (code (2, m)) ∧ m < 2 ^ 300
       | .dec m ct, u => u = .inl (code (α := ℕ × ℕ × B 1568) (3, m, ct)) ∧ m < 2 ^ 300
  reply | .key _ => exact (α := Option (B 1568)) | .enc .. => exact (α := Option (B 1568 × Key)) | .dec .. => exact (α := Option Key)
  fee _ := askFee φ
abbrev kemLow (θ : Ghost x) (φ : Fees) := asking (pairPort x φ) (lowPort θ φ)
theorem kem_cell {m : ℕ} (h : Ev E v m (sized 301) c n) : Cost.Ex E δ (kemLow θ φ) v (kemSide (Keygen.cell (.kem m))) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 1) (.pair (.num 1) (.pair (.num 3) c)))) (n + 40 * φ.cell + 330) := by
  have s {w : Val} (g : w.size ≤ 301) : (pair (num 3) w).size ≤ 307 := (size_tagged 3 w).trans (by omega)
  refine (beside (W := lowPort θ φ) (z := .inr (.kem m)) (s := 310) (f := 40 * φ.cell) ((h.tag 3 (y := ())
    (r' := fun _ w => w = pair (num 3) (code m) ∧ w.size ≤ 307) fun _ g => ⟨by rw [g.1], s g.2⟩).tag 1 (y := ())
    (r' := fun _ w => w = pair (num 1) (code (Cell.kem (G := x.G) m)) ∧ w.size ≤ 310) fun _ g => ⟨by rw [g.1]; rfl, size_tag le_rfl g.2⟩)
    fun _ g => ⟨⟨congrArg Sum.inl g.1, (le_pair (g.1 ▸ g.2)).2.trans (by norm_num), trivial⟩, g.2, le_rfl⟩).mono (fun _ _ => small_of) ?_
  norm_num [size_lit]; omega
variable (x) [F : Fair x]
theorem ev_few : Ev E v x.W.qRun (sized 257) (.num x.W.qRun) 257 := ev_fixed (b := 256) _ F.few
theorem key_made : Made 400 fun c => ∀ E φ [Lends E x φ] θ δ (m : ℕ), m < 2 ^ 300 →
    Cost.Ex E δ (kemLow θ φ) (code (1, m)) (toPairing (T := x.T) (.inl (.key m))) (exact (α := Option (B 1568))) c
           (φ.op + 40 * φ.cell + φ.μ + 1300) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ m hm => ?_, ?_⟩
  · have M : ∀ t, Ev E (pair t (code m)) m (sized 301) .snd 1 := fun _ => ev_snd ⟨rfl, size_le_of_lt hm⟩
    have M : Ev E (code (1, m)) m (sized 301) .snd 1 := M _
    have N := ev_few x (E := E) (v := code (1, m))
    dsimp only [toPairing]
    apply exLe
    · apply exDite inferInstance
      · intro h
        apply exMap (below (U := pairPort x φ) (s := 307) (f := φ.op) (y := ()) (r := fun _ w => w = code (1, m)) (ev_id rfl)
          fun _ g => ⟨⟨_, rfl, g, by rw [g]; exact iff_of_false nofun nofun⟩, g ▸ (size_tagged 1 (code m)).trans (by have := size_le_of_lt hm; omega), le_rfl⟩)
        exact fun z => (ev_snd z.ok).tag 1 fun _ g => congrArg (pair (num 1)) g
      · intro _
        apply exMap (kem_cell M)
        exact fun z => Ev.wantCode.as fun _ => exact_of
    · norm_num; omega
  · have := size_fixed (b := 256) _ F.few
    exact Sized.out.trans (by decide +kernel)
theorem enc_made : Made 400 fun c => ∀ E φ [Lends E x φ] θ δ (m : ℕ) a j, m < 2 ^ 300 →
    Cost.Ex E δ (kemLow θ φ) (code (2, m)) (toPairing (T := x.T) (.inl (.enc m a j))) (exact (α := Option (B 1568 × Key))) c (φ.op + 1300) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ m a j hm => ?_, ?_⟩
  · have M : ∀ t, Ev E (pair t (code m)) m (sized 301) .snd 1 := fun _ => ev_snd ⟨rfl, size_le_of_lt hm⟩
    have M : Ev E (code (2, m)) m (sized 301) .snd 1 := M _
    have N := ev_few x (E := E) (v := code (2, m))
    dsimp only [toPairing]
    apply exLe
    · apply exDite inferInstance
      · exact fun h => below (U := pairPort x φ) (s := 307) (f := φ.op) (y := ()) (r := fun _ w => w = code (2, m)) (ev_id rfl)
          fun _ g => ⟨⟨_, rfl, g, by rw [g]; exact iff_of_false nofun nofun⟩, g ▸ (size_tagged 2 (code m)).trans (by have := size_le_of_lt hm; omega), le_rfl⟩
      · exact fun _ => exPure ((ev_num 0 1).as fun _ g => g.1)
    · norm_num; omega
  · have := size_fixed (b := 256) _ F.few
    exact Sized.out.trans (by decide +kernel)
theorem dec_made : Made 400 fun c => ∀ E φ [Lends E x φ] θ δ (m : ℕ) (ct : B 1568), m < 2 ^ 300 →
    Cost.Ex E δ (kemLow θ φ) (code (3, m, ct)) (toPairing (T := x.T) (.inl (.dec m ct))) (exact (α := Option Key)) c
           (φ.op + 40 * φ.cell + 2 * φ.μ + 13800) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ m ct hm => ?_, ?_⟩
  · have M : Has (both any (both (sized 301) (sized 12546))) ((), m, ct) (code (3, m, ct)) := ⟨trivial, ⟨rfl, size_le_of_lt hm⟩, small_of rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Unit × ℕ × B 1568, z = ((), m, ct) := ⟨_, rfl⟩
    rw [← hz] at M
    have N := ev_few x (E := E) (v := code (3, m, ct))
    dsimp only [toPairing]
    apply exLe
    · apply exDite (Ev.test (p := z.2.1 < x.W.qRun) inferInstance (by rw [hz]))
      · exact fun h => below (U := pairPort x φ) (s := 12854) (f := φ.op) (y := ()) (r := fun _ w => w = code (3, m, ct)) (ev_id rfl)
          fun _ g => ⟨⟨_, rfl, g, by rw [g]; exact iff_of_false nofun nofun⟩, g ▸ (size_tagged 3 (pair (code m) (code ct))).trans (by
            have := size_le_of_lt hm; have : (code ct).size ≤ 12546 := Small.out ct; simp only [Val.size]; omega), le_rfl⟩
      · intro _
        apply exMap (kem_cell ((Ev.want (e := z.2.1) (r := sized 301)).as fun _ g => by subst hz; exact g))
        exact fun y => (Ev.wantCode (e := some (x.k.dec (x.k.gen y.a).2 z.2.2))).as fun _ g => by subst hz; exact g.1
    · norm_num; omega
  · have := size_fixed (b := 256) _ F.few
    exact Sized.out.trans (by decide +kernel)
abbrev pairingCode : Code := .ite (.comp .fst .snd) (.comp .ask .snd)
  (.comp (Cost.pick .fst [.num 0, (key_made x).code, (enc_made x).code, (dec_made x).code] 0) (.comp .snd .snd))
variable {x}
theorem pairing_vias [L : Lends E x φ] :
    Vias E δ (asking (kemPort x φ) (lowPort θ (inner φ 0))) (kemLow θ φ) t toPairing (pairingCode x) := by
  refine Vias.of (fun z _ => by rcases z with z | z <;> rintro ⟨_, ⟨⟩, -⟩) ?_
  rintro (z | z) _ ⟨u, ⟨⟩, h⟩
  · have T : Ev E (pair t (pair (num 0) u)) False (sized 2) (.comp .fst .snd) 3 := ⟨num 0, 3, rfl, ⟨by simp [code], one_le_two⟩, le_rfl⟩
    rcases z with m | ⟨m, ct⟩ | ⟨m, a, j⟩ <;> obtain ⟨⟨⟩, h⟩ := h
    · exact ⟨_, ex_branch (m := 0) T False.elim fun _ => (Ex.pick (k := 1) rfl rfl ((key_made x).spec E φ θ δ m h)).after rfl,
        by norm_num [asking, kemPort, askFee]; omega⟩
    · exact ⟨_, ex_branch (m := 0) T False.elim fun _ => (Ex.pick (k := 3) rfl rfl ((dec_made x).spec E φ θ δ m ct h)).after rfl,
        by norm_num [asking, kemPort, askFee, size_lit]; omega⟩
    · exact ⟨_, ex_branch (m := 0) T False.elim fun _ => (Ex.pick (k := 2) rfl rfl ((enc_made x).spec E φ θ δ m a j h)).after rfl,
        by norm_num [asking, kemPort, askFee, size_lit]; omega⟩
  · have T : Ev E (pair t (pair (num 1) u)) True (sized 2) (.comp .fst .snd) 3 :=
      ⟨_, _, rfl, ⟨congrArg Val.num (if_pos trivial).symm, le_rfl⟩, le_rfl⟩
    have f := low_fee h
    have S : Cost.Ex E δ (kemLow θ φ) (pair t (pair (num 1) u)) (call (Sum.inr z)) _ _ _ := asked (s := u.size + 3) (f := (lowPort θ φ).fee z)
      (y := ()) (r := fun _ w => w = pair (num 1) u) (ev_snd rfl) fun _ g => by subst g; exact ⟨⟨u, rfl, f.1⟩, size_tag le_rfl le_rfl, le_rfl⟩
    refine ⟨_, ex_branch (m' := 0) T (fun _ => S.mono (by cases z <;> exact fun _ _ => id) le_rfl) fun n => (n trivial).elim, ?_⟩
    have := f.2; change _ ≤ (lowPort θ (inner φ 0)).fee z; omega
theorem ex_pairing [L : Lends E x φ] {p : KemLow x.T α} {r : Cost.Rep α} (h : Cost.Ex E δ (asking (kemPort x φ) (lowPort θ (inner φ 0))) v p r c n) :
    Cost.Ex E δ (kemLow θ φ) v (p.via toPairing) r (viaCode c .id (pairingCode x)) (n + 7) :=
  Ex.via (H := ⟨v, 1, rfl, le_rfl, pairing_vias⟩) (h := h)
end Rime.Counted.Kem
