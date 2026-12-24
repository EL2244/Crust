import Rime.Counted.Proof.Forgery.Rep
import Rime.Counted.Proof.Protocol.Stub
import Rime.Counted.Proof.Signing.Stub
open Cost Rime.Counted.Library.Programs Rime.Counted.Protocol Rime.Counted.Signing
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen Rime.Keygen.Shell
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Mark)
open Cost.Data (code)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {θ : Ghost x} {v w : Val} {c c' : Code} {a b j m n : ℕ} {α : Type}

abbrev Plays (x : Caps) {ι : Type} (z : ι → Rime.Call x.T) (s : ℕ) (n : Fees → ℕ) : Prop := Made s fun c => ∀ E φ [Lends E x φ],
  ∀ ψ δ (θ : Ghost x) i, φ = textFees ψ → Plainly θ → Does E δ θ ψ (z i) (working (z i)) c (n φ)
abbrev arg₁ : Code := .comp .fst (.comp .snd .fst)
abbrev arg₂ : Code := .comp .fst (.comp .snd (.comp .snd .fst))
abbrev rest₁ : Code := .comp .snd .fst
abbrev rest₂ : Code := .comp .snd (.comp .snd .fst)
abbrev rest₃ : Code := .comp .snd (.comp .snd (.comp .snd .fst))
theorem pick_ev {tag : Code} {cs : List Code} {y : α} {r : _root_.Cost.Rep α} {N : ℕ} (k m n : ℕ) (h : run E tag v = pure (num k, m)) (hc : cs[k]? = some c)
    (e : run E c v = pure (w, n)) (hr : r y w) (hN : n + (k + 1) * (m + 3 * k.size + 6) ≤ N := by decide) : Ev E v y r (pick tag cs 0) N :=
  (Ev.pick h hc ⟨_, _, e, hr, le_rfl⟩).le hN
theorem name_plays (x : Caps) : Plays x .name 200 fun _ => 100 := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ p e P j s u t hj ⟨_, e', ⟨v, hu, hp⟩, _⟩ h => ?_, ?_⟩
  · dsimp only at *
    cases e'; subst hu
    have : Has _ (parts s) t := ⟨h.2⟩
    have := Var.by (v := pair (tuple [num 1, v, code (Keyed θ p)]) t) (c := arg₁) (fun _ => rfl) hp
    have := Var.by (v := pair (tuple [num 1, v, code (Keyed θ p)]) t) (c := arg₂) (r := sized 2) (a := Keyed θ p) (fun _ => rfl)
      ⟨rfl, Small.out _⟩
    rw [working_name]
    have k : Ev E (pair (tuple [num 1, v, code (Keyed θ p)]) t) ((0 : ℕ), (parts s).1, if (parts s).2.1 = none ∧ Keyed θ p then some p else
      (parts s).2.1, (parts s).2.2) (both (upto 0) (partsAt θ (textFees ψ) j j j (2 * j))) _ _ := Ev.want
    refine Ex.pure (h := (k.as fun w g => ⟨trivial, ?_⟩).le (by omega))
    have i : (s.2.1.description = none ∧ p ∉ s.2.1.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.2.1.vk i = some (p.keys i)) ↔
      (parts s).2.1 = none ∧ Keyed θ p := by simp [h.1.away, h.1.vk, Keyed, parts]
    have g := parts_le g.2 (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) (d' := 2 * (j + 1))
    by_cases q : (parts s).2.1 = none ∧ Keyed θ p
    · rw [if_pos (i.2 q)]; rw [if_pos q] at g; exact ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, g⟩
    · rw [if_neg (mt i.1 q)]; rw [if_neg q] at g; exact ⟨h.1, g⟩
  · exact Sized.out.trans (by decide +kernel)
theorem ack_plays (x : Caps) : Plays x (fun y : Party x.G × Dig × Key => .away y.1 (.ack y.2.1 y.2.2)) 600 fun _ => 3500 := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ ⟨i, d, rnd⟩ e P j s u t hj ⟨_, e', hu, _⟩ h => ?_, ?_⟩
  · dsimp only at *
    cases e'; obtain rfl : u = code (6, i, d, rnd) := hu
    have : Has _ (parts s) t := ⟨h.2⟩
    have := var_code (v := pair (code (6, i, d, rnd)) t) (y := i) (b := 4) arg₁ (party_size L.row i) fun _ => rfl
    have := var_code (v := pair (code (6, i, d, rnd)) t) (y := d) (b := 514) arg₂ ((dig_size d).le) fun _ => rfl
    have := var_code (v := pair (code (6, i, d, rnd)) t) (y := rnd) (b := 258) rest₃ ((key_size rnd).le) fun _ => rfl
    rw [working_ack s fun g => h.1.vk ▸ P.vk i g]
    have k : Ev E (pair (code (6, i, d, rnd)) t) (some (markOf "ack" d rnd), (parts s).1, (parts s).2.1, (parts s).2.2.1, (parts s).2.2.2.1,
      (parts s).2.2.2.2.1, (parts s).2.2.2.2.2.1, (i, context "ack", d.bytes) :: (parts s).2.2.2.2.2.2.1, (parts s).2.2.2.2.2.2.2)
      (both (maybe Protocol.mark) (partsAt θ (textFees ψ) j j j (2 * j))) _ _ := Ev.want
    refine (ex_if inferInstance (n' := 3400) (fun _ => Ex.pure (h := (k.as fun w g => ⟨?_, ⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, parts_le g.2⟩).le (by omega)))
      fun _ => Ex.pure (h := (ev_same (k := 0) ⟨⟨rfl, by decide⟩, nofun⟩ h).le (by omega))).mono (fun _ _ => id) (by omega)
    exact ⟨sized_le (by norm_num) (sized_maybe (o := some _) ⟨g.1.1, g.1.2.1, g.1.2.1 ▸ mark_size g.1.2.2⟩), fun _ e => by cases e; exact g.1.2.2⟩
  · exact Sized.out.trans (by decide +kernel)
theorem start_plays (x : Caps) : Plays x .start 6200 fun φ => (startPrice x).at φ + 4000 := Made.lent (by omega) fun _ _ L => by
  have := L.caps
  have a : wd x.W.qRun ≤ 257 := wd_cap (by omega); have b : wd x.W.qG ≤ 257 := wd_cap (by omega)
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ i e P j s u t hj ⟨_, e', hu, _⟩ h => ?_, ?_⟩
  · dsimp only at *
    cases e'; obtain rfl : u = code (2, i) := hu
    subst e
    have := Outer.wd_le hj
    have : Has _ (parts s) t := ⟨h.2⟩
    have := var_code (v := pair (code (2, i)) t) (y := i) (b := 4) rest₁ (party_size L.row i) fun _ => rfl
    obtain ⟨g, e⟩ := working_start s i
    rw [e, h.1.seed, ← party_false]
    refine' Ex.mono (ex_elim (E := E) (v := pair (code (2, i)) t) (o := (parts s).2.1) inferInstance (Ex.pure (h := ev_same (k := 0) (y := none) (r := maybe message) rfl h)) fun p pw hp _ => ?a)
      (fun _ _ => id) ?b
    case a =>
      have : Has _ p pw := ⟨hp⟩
      have k : Ev E (pair (pair (code (2, i)) t) pw) (Honest i ∧ (parts s).2.2.1.1 < lit x.W.qRun ∧ (i = x.W.h → (parts s).2.2.1.2.2 < lit x.W.qG))
        (sized 2) _ _ := Ev.want
      have k' := k.test (p' := Honest i ∧ s.2.1.runs.length < x.W.qRun ∧ (i = x.W.h → s.2.1.runs.countP (·.1 = i) < x.W.qG))
        (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun e => by subst e; rfl)
      refine' ex_if k' (n' := (startPrice x).at (textFees ψ) + 2000) (fun q => (ex_map (r := maybe (both message inst))
        (inferInstance : _root_.Cost.Ex E δ _ _ ((start p (0 : Key) i).run.via (party false i)) _ _ _) fun r w hr => ?c).mono (fun _ _ => id) ?d) fun _ =>
        Ex.pure (h := (evAfter (c' := .fst) (ev_same (k := 0) (y := none) (r := maybe message) rfl h) rfl).le (by omega))
      case c =>
        have : Has _ r w := ⟨hr⟩
        have k : Ev E (pair (pair (pair (code (2, i)) t) pw) w) (r.map (·.1), (parts s).1, (parts s).2.1, ((parts s).2.2.1.1 + 1,
          update (parts s).2.2.1.2.1 (parts s).2.2.1.1 (some (i, r.map (·.2))), if i = x.W.h then (parts s).2.2.1.2.2 + 1 else (parts s).2.2.1.2.2),
          (parts s).2.2.2) (both (maybe message) (partsAt θ (textFees ψ) (j + 1) (max (j + 1) j) j (2 * j))) _ _ := Ev.want
        refine k.as fun w g => ⟨g.1, ⟨h.1.1, h.1.2, h.1.3, fun z e => ?_⟩, ?_⟩
        · rcases List.mem_append.1 e with e | e
          exacts [h.1.4 z e, by obtain rfl := List.mem_singleton.1 e; exact q.1]
        · have := parts_le g.2 le_rfl (b' := j + 1) (by simp) (Nat.le_succ _) (d' := 2 * (j + 1))
          convert this using 1
          simp only [parts, List.length_append, List.length_singleton, get_append, List.countP_append, List.countP_singleton, decide_eq_true_eq]
          split_ifs <;> rfl
      case d => simp only [wd_small]; omega
    case b => dsimp only at *; omega
  · exact Sized.out.trans (by simp only [wd_eq, size_small, Nat.size_pow] at *; omega)
theorem request_plays (x : Caps) : Plays x (fun y : ℕ × ℕ × Masked.Req x.ρ x.W => .request y.1 y.2.1 y.2.2) 300000 fun φ =>
    (stepPrice x.ρ).at (answering.at φ) + 8 * φ.β + 30000 := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ ⟨n, l, y⟩ e P j s u t hj ⟨_, e', ⟨⟨hu, hb⟩, hl⟩, _⟩ h => ?_, ?_⟩
  · dsimp only at *
    cases e'; subst hu; subst e
    have := Outer.wd_le (show 2 * j < 2 ^ 293 by omega)
    have := Nat.size_le.2 hl
    simp only [size_pair, size_nat] at hb
    have : Has _ (parts s) t := ⟨h.2⟩
    have := var_code (v := pair (code (5, n, l, y)) t) (y := n) (b := ((textFees ψ).β + 400)) arg₁ (by rw [size_nat]; omega) fun _ => rfl
    have := var_code (v := pair (code (5, n, l, y)) t) (y := l) (b := 301) arg₂ (by rw [size_nat]; omega) fun _ => rfl
    have := var_code (v := pair (code (5, n, l, y)) t) (y := y) (b := ((textFees ψ).β + 2 ^ 10)) rest₃ (by omega) fun _ => rfl
    rw [working_request]
    refine' (ex_elim (o := (parts s).2.2.2.1.2 n) inferInstance (Ex.pure (h := ev_same (k := 0) ⟨rfl, by decide⟩ h))
      fun a aw ha _ => ?a).mono (fun _ _ => id) ?b
    case a =>
      have : Has _ a aw := ⟨ha⟩
      refine' ex_map (r := stepped (textFees ψ).β y) (inferInstance : _root_.Cost.Ex E δ _ _ (((Masked.step a.1 a.2.toShare
        (Rime.room (parts s).2.2.2.2.2.1 a.1.gid) y ((parts s).2.2.2.2.1 (n, l))).via (a.2.answer (T := x.T))).via Keygen.base) _ _ _)
        fun r w hr => ?c
      case c =>
        have : Has _ r w := ⟨hr⟩
        have k : Ev E (pair (pair (pair (code (5, n, l, y)) t) aw) w) (r.1, (parts s).1, (parts s).2.1, (parts s).2.2.1, (parts s).2.2.2.1,
          update (parts s).2.2.2.2.1 (n, l) r.2.1, r.2.2.map (fun y => (a.1.gid, a.2.i, y)) ++ (parts s).2.2.2.2.2.1, (parts s).2.2.2.2.2.2)
          (both (sized (2 ^ 23 - 2 ^ 17)) (partsAt θ (textFees ψ) j j j (2 * j + 2))) _ _ := Ev.want
        exact k.as fun w g => ⟨g.1, ⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, parts_le g.2⟩
    case b => omega
  · exact Sized.out.trans (by decide +kernel)
theorem offer_ex : ∀ (x : Caps) E φ (_ : Lends E x φ) δ (θ : Ghost x) (z : Base x) w, Signing.base z w → _root_.Cost.Ex E δ (askPort θ φ) w
    (Masked.step z.1 z.2.1 z.2.2.1 .offer z.2.2.2) (result (α := Dig) 514 5) offered_made.code (2900 + φ.call + 395 * φ.bit) :=
  offered_made.spec
theorem offer_plays (x : Caps) : Plays x (fun y : ℕ × ℕ => .request y.1 y.2 .offer) 20000 fun φ => φ.call + 395 * φ.bit + 8 * φ.β + 34000 := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ ⟨n, l⟩ e P j s u t hj ⟨_, e', ⟨⟨hu, hb⟩, hl⟩, _⟩ h => ?_, ?_⟩
  · dsimp only at *
    cases e'; subst hu; subst e
    have := Outer.wd_le (show 2 * j < 2 ^ 293 by omega)
    have := Nat.size_le.2 hl
    simp only [size_pair, size_nat] at hb
    have : Has _ (parts s) t := ⟨h.2⟩
    have := var_code (v := pair (code (5, n, l, (.offer : Masked.Req x.ρ x.W))) t) (y := n) (b := ((textFees ψ).β + 400)) arg₁ (by rw [size_nat]; omega) fun _ => rfl
    have := var_code (v := pair (code (5, n, l, (.offer : Masked.Req x.ρ x.W))) t) (y := l) (b := 301) arg₂ (by rw [size_nat]; omega) fun _ => rfl
    rw [working_request]
    refine' (ex_elim (o := (parts s).2.2.2.1.2 n) inferInstance (Ex.pure (h := ev_same (k := 0) ⟨rfl, by decide⟩ h))
      fun a aw ha _ => ?a).mono (fun _ _ => id) ?b
    case a =>
      have : Has _ a aw := ⟨ha⟩
      have := (Ex.from (inferInstance : Ev E (pair (pair (code (5, n, l, (.offer : Masked.Req x.ρ x.W))) t) aw) (a.1, a.2.toShare,
        Rime.room (parts s).2.2.2.2.2.1 a.1.gid, (parts s).2.2.2.2.1 (n, l)) _ _ _) fun w g => offer_ex x E _ (L.rates answering) δ θ _ w
          (Sub.out _ _ g)).mono (result_le (y := .offer) (a := 514) (b := 5) (β := (textFees ψ).β) (by omega) (by omega)) le_rfl
      refine' ex_map (r := stepped (textFees ψ).β .offer) (inferInstance : _root_.Cost.Ex E δ _ _ (((Masked.step a.1 a.2.toShare
        (Rime.room (parts s).2.2.2.2.2.1 a.1.gid) .offer ((parts s).2.2.2.2.1 (n, l))).via (a.2.answer (T := x.T))).via Keygen.base) _ _ _)
        fun r w hr => ?c
      case c =>
        have : Has _ r w := ⟨hr⟩
        have k : Ev E (pair (pair (pair (code (5, n, l, (.offer : Masked.Req x.ρ x.W))) t) aw) w) (r.1, (parts s).1, (parts s).2.1, (parts s).2.2.1, (parts s).2.2.2.1,
          update (parts s).2.2.2.2.1 (n, l) r.2.1, r.2.2.map (fun y => (a.1.gid, a.2.i, y)) ++ (parts s).2.2.2.2.2.1, (parts s).2.2.2.2.2.2)
          (both (sized (2 ^ 23 - 2 ^ 17)) (partsAt θ (textFees ψ) j j j (2 * j + 2))) _ _ := Ev.want
        exact k.as fun w g => ⟨g.1, ⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, parts_le g.2⟩
    case b => simp only [answering, Rates.at, Price.at]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Forgery
