import Refine.RimeEarned.Statement.Bodies
import Refine.RimeEarned.Proof.Math.Rows
import Refine.Mldsa.Proof.Verify
import Fips204.Main
/-! # A pick leads to a signature that verifies -/
namespace Refine.RimeEarned.Verifies
open Fips204 Rust
open Refine.Mldsa (used)
variable {φ : Fns} {ρ : Row}

theorem first_h (x : Bytes) (n : ℕ) : first (Keccak.shake256 x) n = real.h x n :=
  List.ext_getElem (by simp [first, Xof.h]) fun i _ _ => by simp [first, Xof.h, real]
/-- c' with the constant term 1 is the value of SampleInBall. -/
theorem fit_ball {ct : Bytes} {c : R} (h : fit φ ρ ct = some c) : φ.ball ρ.P ct = some (c.set 0 1) := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1
  obtain ⟨e, one⟩ := Option.filter_eq_some_iff.1 hz
  have one : z[0] = 1 := by simpa [co] using one
  rw [e, Vector.set_set, ← one, Vector.set_getElem_self]
/-- A pick holds a fit value, which is the hash of mu and its high bits. -/
theorem pick_fit {g : Group} {mu U a I y} (h : g.pick φ mu U a I = some y) :
    y.ctilde = first (φ.shake (mu ++ w1Encode g.ρ.P (polys g.ρ.k y.w₁))) (g.ρ.P.lambda / 4) ∧ fit φ g.ρ y.ctilde = some y.c := by
  unfold Group.pick at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨n, -, hn⟩ := List.mem_filterMap.1 (List.mem_of_mem_take (List.mem_of_find?_eq_some hx))
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hn
  exact ⟨rfl, hc⟩
theorem ball_H (P : Params) (H G G' B ct) : sampleInBall P ⟨H, G⟩ B ct = sampleInBall P ⟨H, G'⟩ B ct := (rfl)
/-- Under a key, a matrix and tr of FIPS 204, each signature that is assembled on a pick passes Verify. -/
theorem assembled {g : Group} (hφ : φ.shake = Keccak.shake256) (hP : Stock g.ρ.P) (lk : g.pk.length = g.ρ.P.pkLen)
    (hA : expandA g.ρ.P real used (pkDecode g.ρ.P g.pk).1 = some g.A) (htr : g.tr = real.h g.pk 64) {ctx msg U a I y z sig}
    (hc : ctx.length ≤ 255) (hy : g.pick φ (g.mu φ ctx msg) U a I = some y)
    (hs : Mldsa.assembleOn g.ρ.P g.A (y.c.set 0 1) g.pk y.ctilde z (polys g.ρ.k y.w₁) = some sig) :
    Fips204.verify g.ρ.P real used g.pk msg sig ctx = some (some true) := by
  obtain ⟨e, f⟩ := pick_fit hy
  have hb := fit_ball f
  rw [Fns.ball, hφ] at hb
  have hb : sampleInBall g.ρ.P real used _ = some _ := (ball_H _ _ Keccak.shake128 ..).trans hb
  rw [← Refine.Mldsa.assemble_on _ _ hA hb] at hs
  rw [hφ, first_h] at e
  have v := Fips204.Main.assembleSound g.ρ.P hP real used g.pk _ _ z _ sig lk e hs
  rw [Fips204.verify, if_neg (by omega), verifyInternal, ← htr]
  rw [Group.mu, hφ] at v
  simp only [first_h, List.append_assoc] at v
  simp only [List.append_assoc]
  exact congrArg (some <$> ·) v
theorem combined {g : Group} {t : Desk} {u y v sig} (h : t.combined g u y v = some sig) :
    Fips204.verify g.ρ.P real used g.pk t.msg sig t.ctx = some (some true) := by
  obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
  simpa using (Option.filter_eq_some_iff.1 h).2
theorem bind_ok {α β : Type} {x : Except Why α} {f : α → Except Why β} {b : β} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩
/-- A signature that the coordinator's last step gives has passed its last test. -/
theorem responded {g : Group} {t t' : Desk} {v sig} (h : t.responded φ g v = .ok (t', .signed sig)) :
    Fips204.verify g.ρ.P real used g.pk t.msg sig t.ctx = some (some true) := by
  unfold Desk.responded at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h
  obtain ⟨_, -, h⟩ := bind_ok h
  have last : ∀ {s : Option Bytes} {d : Desk}, (pure (d, s.elim Answer.failed .signed) : Except Why _) = .ok (t', .signed sig) → s = some sig := by
    intro s d e
    cases s with
    | none => cases e
    | some s => cases e; rfl
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    exact combined (last h)
  · cases last h
/-! ## The context and the message stay -/
section
variable {g : Group} {t t' : Desk}
theorem reveal_sets {ctx msg r} (h : t.reveal φ g ctx msg = .ok (t', r)) : t'.ctx = ctx ∧ t'.msg = msg := by
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact ⟨rfl, rfl⟩
theorem revealed_keeps {v r} (h : t.revealed φ g v = .ok (t', r)) : t'.ctx = t.ctx ∧ t'.msg = t.msg := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact ⟨rfl, rfl⟩
theorem flagged_keeps {v} (h : t.flagged g v = .ok t') : t'.ctx = t.ctx ∧ t'.msg = t.msg := by
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact ⟨rfl, rfl⟩
theorem ask_keeps {r} (h : t.ask φ g = some (t', r)) : t'.ctx = t.ctx ∧ t'.msg = t.msg := by
  unfold Desk.ask at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; exact ⟨rfl, rfl⟩
theorem responded_keeps {v r} (h : t.responded φ g v = .ok (t', r)) : t'.ctx = t.ctx ∧ t'.msg = t.msg := by
  unfold Desk.responded at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
theorem again_keeps {r} (h : t.again = .ok (t', r)) : t'.ctx = t.ctx ∧ t'.msg = t.msg := by
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact ⟨rfl, rfl⟩
end
theorem verified : Verified := fun _ _ _ _ => ⟨fun _ _ => responded, fun _ _ _ => reveal_sets, by
  rintro (⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
  exacts [revealed_keeps h, flagged_keeps h, ask_keeps h, responded_keeps h, again_keeps h]⟩
end Refine.RimeEarned.Verifies
