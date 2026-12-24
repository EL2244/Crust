import Sylvanite.Proof.Leak.Final.Defs
import Sylvanite.Proof.Leak.Bound.Oracle
import Sylvanite.Proof.Leak.Bounds.P192T.Verify
import Sylvanite.Proof.Leak.Bounds.P192T.Validate
import Sylvanite.Proof.Leak.Bounds.V192.Verify
import Sylvanite.Proof.Leak.Bounds.V192.Validate
import Sylvanite.Proof.Leak.Bounds.V192T.Verify
import Sylvanite.Proof.Leak.Bounds.V192T.Validate
import Sylvanite.Proof.Leak.Bounds.B192.Verify
import Sylvanite.Proof.Leak.Bounds.B192.Validate
/-! The checks of public keys make at most 2^23 hash calls and those of requests 2^20, on strings shorter than 2^24. -/
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound Sylvanite.Cost
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Sylvanite.Impl.Code

theorem slight {α : Type} {m : Result α} {t P c n} (h : @B Wt.steps α m t P c) (e : ∃ a, m = .ok a)
    (l : c.h ≤ n) (l' : c.h = 0 ∨ c.a < 2 ^ 24) : Slight t n := e.elim fun _ e =>
  have w := (h.within e).2
  ⟨w.calls.trans l, fun b hb => l'.elim (fun z => absurd (w.calls.trans_eq z) (List.length_pos_of_mem hb).not_ge)
    (w.each b hb).trans_lt⟩

theorem Slight.append {t u m n} (h : Slight t m) (h' : Slight u n) : Slight (t ++ u) (m + n) := by
  rw [Slight, Seq.asked_append, List.length_append]
  exact ⟨add_le_add h.1 h'.1, fun b hb => (List.mem_append.1 hb).elim (h.2 b) (h'.2 b)⟩

theorem request_le {cx O pk info req n₁ n₂ n₃} (E : @Env O (.oracle O)) (e : cxOf E = cx) {P₁ P₂ c₁}
    {c₂ : Slice U8 → Bound.Cost}
    (h1 : @B Wt.steps _ (@keygen.shorten (Hasher.oracle O) cx pk)
      (@Of.sylvanite_core.keygen.shorten.tr (Hasher.oracle O) oracleTr cx pk) P₁ c₁)
    (h2 : ∀ b, @B Wt.steps _ (@keygen.load_short (Hasher.oracle O) cx b)
      (@Of.sylvanite_core.keygen.load_short.tr (Hasher.oracle O) oracleTr cx b) P₂ (c₂ b))
    (h3 : ∀ k, P₂ (.Ok k) → (∃ a, @server.verify_request (Hasher.oracle O) cx k info req = .ok a) →
      Slight (verifyTr cx info req O k) n₃)
    (l₁ : c₁.h ≤ n₁ ∧ c₁.a < 2 ^ 24) (l₂ : ∀ s, P₁ (.Ok s) → (c₂ s.deref).h ≤ n₂ ∧ (c₂ s.deref).a < 2 ^ 24) :
    Slight (requestTr cx pk info req O) (n₁ + (n₂ + n₃)) := by
  subst e
  let := Hashing.oracle O
  have nil : ∀ n, Slight [] n := fun _ => ⟨Nat.zero_le _, nofun⟩
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (shorten_sound E pk)
  rw [requestTr, Tr.seq, show @keygen.shorten (Hasher.oracle O) _ _ = _ from e, Tr.after_ok]
  refine Slight.append (slight h1 ⟨_, e⟩ l₁.1 (.inr l₁.2)) ?_
  rcases r with s | _
  swap; · exact nil _
  have l := l₂ s (h1.within e).1
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (load_short_sound E s.deref)
  rw [underShortTr, Tr.seq, show @keygen.load_short (Hasher.oracle O) _ _ = _ from e, Tr.after_ok]
  refine Slight.append (slight (h2 _) ⟨_, e⟩ l.1 (.inr l.2)) ?_
  rcases r with k | _
  swap; · exact nil _
  obtain ⟨_, _, _, -, -, hk⟩ := h k rfl
  obtain ⟨_, e', -⟩ := WP.spec_imp_exists (verify_request_spec E k hk info req)
  exact h3 k ((h2 _).within e).1 ⟨_, e'⟩

end Sylvanite.Impl.Code

namespace Sylvanite.Leak.Bounds.P192T
bound_inline transcript.grind_range
bound_theorem watch_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (api.PublicKey.validate_any 2#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 2#u8 b) _ _
bound_theorem watch_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.validate 2#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 2#u8 b r) _ _
bound_theorem watch_short : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.from_short 2#u8 b r) (Of.sylvanite_core.api.PublicKey.from_short.tr d 2#u8 b r) _ _
bound_theorem long_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8), 1048576 ≤ b.val.length →
  B (api.PublicKey.validate_any 2#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 2#u8 b) _ _
bound_theorem long_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8) r, 1048576 ≤ b.val.length →
  B (api.PublicKey.validate 2#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 2#u8 b r) _ _
bound_theorem long_info : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key (info req : Slice U8), 65535 ≤ info.val.length →
  ctx.post d hb cx → load_short.post d hb (.Ok key) →
  B (server.verify_request cx key info req) (Of.sylvanite_core.server.verify_request.tr d cx key info req) _ _

open Impl Code in
theorem few {cx lo hi} (e : params_ctx.Ctx.new suites.P192T = .ok cx) (h : hi < 2 ^ 20) (hi' : cx.s.id = 2#u8)
    (all : ∀ O, ∃ E : @Env O (.oracle O), cxOf E = cx) (tot : ∀ O, @Api.Total O (.oracle O) 2#u8) :
    Few cx lo hi (2 ^ 20) where
  any O b := hi' ▸ have t := @Api.Total.validateAny O (.oracle O) _ (tot O) b
    if l : 1048576 ≤ b.val.length then slight (@long_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  full O b r := hi' ▸ have t := @Api.Total.validate O (.oracle O) _ (tot O) b r
    if l : 1048576 ≤ b.val.length then slight (@long_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  short O b r := hi' ▸ slight (@watch_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) (@Api.Total.fromShort O (.oracle O) _ (tot O) b r)
    (by dsimp only; omega) (.inr (by dsimp only; omega))
  request O pk info req (_ : pk.val.length < _) _ (_ : req.val.length ≤ _) := (all O).elim fun E h =>
    have c := (@ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
    request_le (n₁ := 3 * 2 ^ 17) (n₂ := 3 * 2 ^ 17) (n₃ := 2 ^ 18) E h (@shorten Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx pk c)
      (@load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx · c) (fun k p t =>
        if l : 65535 ≤ info.val.length then slight (@long_info Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req l c p) t (Nat.zero_le _) (.inl rfl)
        else slight (@verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c p) t (by dsimp only; omega) (.inr (by dsimp only; omega)))
      (by dsimp only; omega) fun s (p : s.val.length = _) => by dsimp only; rw [deref_len, p]; omega
end Sylvanite.Leak.Bounds.P192T

namespace Sylvanite.Leak.Bounds.V192
bound_inline transcript.grind_range
bound_theorem watch_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (api.PublicKey.validate_any 3#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 3#u8 b) _ _
bound_theorem watch_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.validate 3#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 3#u8 b r) _ _
bound_theorem watch_short : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.from_short 3#u8 b r) (Of.sylvanite_core.api.PublicKey.from_short.tr d 3#u8 b r) _ _
bound_theorem long_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8), 1048576 ≤ b.val.length →
  B (api.PublicKey.validate_any 3#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 3#u8 b) _ _
bound_theorem long_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8) r, 1048576 ≤ b.val.length →
  B (api.PublicKey.validate 3#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 3#u8 b r) _ _
bound_theorem long_info : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key (info req : Slice U8), 65535 ≤ info.val.length →
  ctx.post d hb cx → load_short.post d hb (.Ok key) →
  B (server.verify_request cx key info req) (Of.sylvanite_core.server.verify_request.tr d cx key info req) _ _

open Impl Code in
theorem few {cx lo hi} (e : params_ctx.Ctx.new suites.V192 = .ok cx) (h : hi < 2 ^ 20) (hi' : cx.s.id = 3#u8)
    (all : ∀ O, ∃ E : @Env O (.oracle O), cxOf E = cx) (tot : ∀ O, @Api.Total O (.oracle O) 3#u8) :
    Few cx lo hi (2 ^ 20) where
  any O b := hi' ▸ have t := @Api.Total.validateAny O (.oracle O) _ (tot O) b
    if l : 1048576 ≤ b.val.length then slight (@long_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  full O b r := hi' ▸ have t := @Api.Total.validate O (.oracle O) _ (tot O) b r
    if l : 1048576 ≤ b.val.length then slight (@long_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  short O b r := hi' ▸ slight (@watch_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) (@Api.Total.fromShort O (.oracle O) _ (tot O) b r)
    (by dsimp only; omega) (.inr (by dsimp only; omega))
  request O pk info req (_ : pk.val.length < _) _ (_ : req.val.length ≤ _) := (all O).elim fun E h =>
    have c := (@ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
    request_le (n₁ := 3 * 2 ^ 17) (n₂ := 3 * 2 ^ 17) (n₃ := 2 ^ 18) E h (@shorten Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx pk c)
      (@load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx · c) (fun k p t =>
        if l : 65535 ≤ info.val.length then slight (@long_info Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req l c p) t (Nat.zero_le _) (.inl rfl)
        else slight (@verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c p) t (by dsimp only; omega) (.inr (by dsimp only; omega)))
      (by dsimp only; omega) fun s (p : s.val.length = _) => by dsimp only; rw [deref_len, p]; omega
end Sylvanite.Leak.Bounds.V192

namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_theorem watch_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (api.PublicKey.validate_any 4#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 4#u8 b) _ _
bound_theorem watch_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.validate 4#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 4#u8 b r) _ _
bound_theorem watch_short : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.from_short 4#u8 b r) (Of.sylvanite_core.api.PublicKey.from_short.tr d 4#u8 b r) _ _
bound_theorem long_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8), 1048576 ≤ b.val.length →
  B (api.PublicKey.validate_any 4#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 4#u8 b) _ _
bound_theorem long_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8) r, 1048576 ≤ b.val.length →
  B (api.PublicKey.validate 4#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 4#u8 b r) _ _
bound_theorem long_info : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key (info req : Slice U8), 65535 ≤ info.val.length →
  ctx.post d hb cx → load_short.post d hb (.Ok key) →
  B (server.verify_request cx key info req) (Of.sylvanite_core.server.verify_request.tr d cx key info req) _ _

open Impl Code in
theorem few {cx lo hi} (e : params_ctx.Ctx.new suites.V192T = .ok cx) (h : hi < 2 ^ 20) (hi' : cx.s.id = 4#u8)
    (all : ∀ O, ∃ E : @Env O (.oracle O), cxOf E = cx) (tot : ∀ O, @Api.Total O (.oracle O) 4#u8) :
    Few cx lo hi (2 ^ 20) where
  any O b := hi' ▸ have t := @Api.Total.validateAny O (.oracle O) _ (tot O) b
    if l : 1048576 ≤ b.val.length then slight (@long_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  full O b r := hi' ▸ have t := @Api.Total.validate O (.oracle O) _ (tot O) b r
    if l : 1048576 ≤ b.val.length then slight (@long_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  short O b r := hi' ▸ slight (@watch_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) (@Api.Total.fromShort O (.oracle O) _ (tot O) b r)
    (by dsimp only; omega) (.inr (by dsimp only; omega))
  request O pk info req (_ : pk.val.length < _) _ (_ : req.val.length ≤ _) := (all O).elim fun E h =>
    have c := (@ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
    request_le (n₁ := 3 * 2 ^ 17) (n₂ := 3 * 2 ^ 17) (n₃ := 2 ^ 18) E h (@shorten Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx pk c)
      (@load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx · c) (fun k p t =>
        if l : 65535 ≤ info.val.length then slight (@long_info Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req l c p) t (Nat.zero_le _) (.inl rfl)
        else slight (@verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c p) t (by dsimp only; omega) (.inr (by dsimp only; omega)))
      (by dsimp only; omega) fun s (p : s.val.length = _) => by dsimp only; rw [deref_len, p]; omega
end Sylvanite.Leak.Bounds.V192T

namespace Sylvanite.Leak.Bounds.B192
bound_inline transcript.grind_range
bound_theorem watch_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (api.PublicKey.validate_any 5#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 5#u8 b) _ _
bound_theorem watch_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.validate 5#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 5#u8 b r) _ _
bound_theorem watch_short : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (api.PublicKey.from_short 5#u8 b r) (Of.sylvanite_core.api.PublicKey.from_short.tr d 5#u8 b r) _ _
bound_theorem long_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8), 1048576 ≤ b.val.length →
  B (api.PublicKey.validate_any 5#u8 b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d 5#u8 b) _ _
bound_theorem long_full : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Slice U8) r, 1048576 ≤ b.val.length →
  B (api.PublicKey.validate 5#u8 b r) (Of.sylvanite_core.api.PublicKey.validate.tr d 5#u8 b r) _ _
bound_theorem long_info : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key (info req : Slice U8), 65535 ≤ info.val.length →
  ctx.post d hb cx → load_short.post d hb (.Ok key) →
  B (server.verify_request cx key info req) (Of.sylvanite_core.server.verify_request.tr d cx key info req) _ _

open Impl Code in
theorem few {cx lo hi} (e : params_ctx.Ctx.new suites.B192 = .ok cx) (h : hi < 2 ^ 20) (hi' : cx.s.id = 5#u8)
    (all : ∀ O, ∃ E : @Env O (.oracle O), cxOf E = cx) (tot : ∀ O, @Api.Total O (.oracle O) 5#u8) :
    Few cx lo hi (2 ^ 20) where
  any O b := hi' ▸ have t := @Api.Total.validateAny O (.oracle O) _ (tot O) b
    if l : 1048576 ≤ b.val.length then slight (@long_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) b) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  full O b r := hi' ▸ have t := @Api.Total.validate O (.oracle O) _ (tot O) b r
    if l : 1048576 ≤ b.val.length then slight (@long_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r l) t (Nat.zero_le _) (.inl rfl)
    else slight (@watch_full Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) t (by dsimp only; omega) (.inr (by dsimp only; omega))
  short O b r := hi' ▸ slight (@watch_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) b r) (@Api.Total.fromShort O (.oracle O) _ (tot O) b r)
    (by dsimp only; omega) (.inr (by dsimp only; omega))
  request O pk info req (_ : pk.val.length < _) _ (_ : req.val.length ≤ _) := (all O).elim fun E h =>
    have c := (@ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
    request_le (n₁ := 3 * 2 ^ 17) (n₂ := 3 * 2 ^ 17) (n₃ := 2 ^ 18) E h (@shorten Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx pk c)
      (@load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx · c) (fun k p t =>
        if l : 65535 ≤ info.val.length then slight (@long_info Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req l c p) t (Nat.zero_le _) (.inl rfl)
        else slight (@verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c p) t (by dsimp only; omega) (.inr (by dsimp only; omega)))
      (by dsimp only; omega) fun s (p : s.val.length = _) => by dsimp only; rw [deref_len, p]; omega
end Sylvanite.Leak.Bounds.B192
