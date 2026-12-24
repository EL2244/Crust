-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.PkEngineSent`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyKept
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyShowRound
import MoulinHelped.Adaptive.Counted.Proof.Code.PkEngineShow
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSem
open Cost Moulin MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinHelped.Adaptive.Code.Early MoulinHelped.Adaptive.Code.PkDeal MoulinHelped.Run MoulinHelped.Adaptive.Run
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {l : ℕ → ℕ} {r : Broadcast G}

theorem echo_made : Made 1000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctx0 x u → Ev E u (echo x.t x.i) (crew x.t 128) g (2 ^ 18 + 100) :=
  ⟨_, fun G E x u h => ((seek E u (x.i ∈ x.t.holders)).branch (fun _ => test_zero)
    (fun e => (seek E u x.t.parties).as fun _ p => by rwa [echo, if_pos e])
    fun e => (((ev_id h.out).place 1 (r' := seatOf x.t) fun _ p => p.2.1).two (evNil (r := seatOf x.t) (k := 0))).as fun _ ⟨_, _, q, p, p'⟩ => by
      rw [echo, if_neg e, crew, sort_singleton, q]; exact (many.cons p p').le (by simp)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_echoed {f : PartyState G → Message G} {st : Step} (h : Ev E v (f x.o) body c m) (h' : Ev E v x ctx0 c' m') (h'' : Ev E v st step c'' m'') :
    Ev E v ({ echo := echo x.t x.i, body := f, step := st } : Outgoing G (PartyState G)) (sent x.t x.o)
      (five c (.comp echo_made.code c') (.num 0) (.num 0) c'') (m + m' + m'' + 2 ^ 18 + 120) :=
  have g := ev_echo (h'.comp fun u p => echo_made.spec G E x u ⟨p⟩)
  (ev_sent (s := { echo := echo x.t x.i, body := f, step := st }) h g.1 g.2 (ev_bool false) (ev_bool false) h'').le (by omega)
theorem two_made : Made 120000 fun g => ∀ (G : Setup) E (x : Ctx G) y u, pk0 x u → Ev E u (sentAt x.t y x.i 2) (sent x.t x.o) g (2 ^ 46) :=
  ⟨_, fun G E x y u h => (ev_plain (f := fun o => { deal := fun b => entry x.t x.i o b, toCoordinator := toldCovers x.t x.i o })
    (ev_body ev_vals0 (toldCovers_made.spec G E x u ⟨h⟩) ev_entry0 (PkDeal.dealt_made.spec G E x u ⟨h⟩) ev_seeds0)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_packedr (h : pk x w) : Ev E w x ctxr (.pair (.comp (placeCode 0) .id) (.pair (.comp (placeCode 1) .id) (.pair (.comp (placeCode 2) .id)
    (.pair cx_made.code (.num 0))))) (2 ^ 31) :=
  (ev_ctxr (ev_id h.1.1) ((cx_made.spec G E x w ⟨h⟩).as fun _ q => by rw [Plan.cx_packed h.ok.packed]; exact q.le (by norm_num))).le (by norm_num)
theorem shows_long (F : Facts x.t) (hn : n ∈ Icc 3 11) : ∀ j < (linesOf x (showsAt x.t r n)).length,
    coverBy x.t (candidateOf x.t r) n j < 2 ^ 21 := fun j e =>
  cover_lt F hn (by rwa [linesOf, List.length_map, shows_len F coins_prof r hn] at e)
theorem three_made : Made 115000 fun g => ∀ (G : Setup) E (x : Ctx G) y u, pk x u → Ev E u (sentAt x.t y x.i 3) (sent x.t x.o) g (2 ^ 45 + 2 ^ 44) := by
  apply Exists.intro; refine ⟨fun G E x y u h => ?_, ?_⟩
  · have : Has pk x u := ⟨h⟩
    have e : linesOf x (showsAt x.t {} 3) = (List.range (Packed.roots x.t)).map fun n => ([(vA x n, vA x n)], 0) := by
      rw [linesOf, showsAt, if_pos rfl, List.map_map]; rfl
    have h1 := ev_turn (ev_down (f := fun n => ([(vA x n, vA x n)], (0 : Fp))) (seek E u (Packed.roots x.t)) fun i _ => seekAs E _ ([(vA x i.a, vA x i.a)], (0 : Fp)) line)
    rw [← e] at h1
    have h2 := use4 (ev_id h) (Ev.blank (x := (0 : ℕ → ℕ)) (r := lives)) (seekTo E u 3 11) h1 fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      shown_made.spec G E _ x 0 3 _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ p₄ le_rfl (shows_long (r := {}) h.ok.facts (n := 3) (by simp))
    exact (ev_echoed (f := fun o => { covered := covered x.t x.i {} 3 (showsAt x.t {} 3) o, toCoordinator := x.t.plan.roundingMessage x.t x.i o })
      (ev_fields ev_vals0 ((ev_packedr h).comp fun u p => Code.Early.told_made.spec G E x u ⟨p⟩) ev_entry0 ev_deal0 ev_seeds0 (showing_eq _ ▸ h2))
      (ev_id h.1.1) ev_other).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem seven_made : Made 130000 fun g => ∀ (G : Setup) E (x : Ctx G) (r : Broadcast G) u₁ u₂, pk x u₁ → lives (candidateOf x.t r) u₂ → Ev E (pair u₁ u₂)
    (x.o.padded x.t x.i 7 (256 * x.t.attempts) fun j => (crossRelations x.t r)[j]?.elim 0 (onPoints (hv x))) vals g (2 ^ 44 + 2 ^ 38) := by
  apply Exists.intro; refine ⟨fun G E x r u₁ u₂ h h' => ?_, ?_⟩
  · have : Has pk x u₁ := ⟨h⟩
    have ht : x.t.attempts ≤ 32 := h.1.1.1.tries.2
    have h1 := (ev_values (us_made.spec G E x _ u₁ u₂ ⟨h⟩ ⟨h'⟩) (by norm_num)).as
      (e' := fun j => (crossRelations x.t r)[j]?.elim 0 (onPoints (hv x))) (r' := lower (256 * x.t.attempts) fp) fun _ p j _ => by
        have := p j
        simp only [← us_eq, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map] at this
        revert this; beta_reduce; cases (crossRelations x.t r)[j]? <;> simp [value_line]
    exact (ev_padded (seekAs E _ x ctx0) (seekTo E _ 7 63) ((seek E _ (256 * x.t.attempts)).upto (by omega)) h1).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem mid_made : Made (2 ^ 18 + 265000) fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Broadcast G) (n : ℕ) u₁ u₂ u₃ u₄, pk x u₁ → lives (candidateOf x.t r) u₂ →
    common β r u₃ → upto 11 n u₄ → 4 ≤ n → n < 11 →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (sentAt x.t (fun _ => r) x.i n) (sent x.t x.o) g (2 ^ 45) := by
  apply Exists.intro; refine ⟨fun G E β x r n u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ e e' => ?_, ?_⟩
  · have : Has (upto 11) n u₄ := ⟨h₄⟩
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have a1 : Ev E V x pk (.comp .fst (.comp .fst .fst)) 5 := ev_at' _ _ h₁
    have a2 : Ev E V (candidateOf x.t r) lives (.comp .snd (.comp .fst .fst)) 5 := ev_at' _ _ h₂
    have a3 : Ev E V r (common β) (.comp .snd .fst) 3 := ev_at' _ _ h₃
    have e₀ : linesOf x (showsAt x.t r n) = lessV x n false := by
      rw [showsAt, if_neg (by omega), if_pos e', ← less_eq (r := r)]; rfl
    have h1 := use4 a1 (a1.comp fun u p => ready_made.spec G E x u ⟨p⟩) (ev_snd h₄) (ev_bool false) fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      less_made.spec G E x n false _ _ _ _ p₁ p₂ p₃ p₄ e
    rw [← e₀] at h1
    have h2 := use4 a1 a2 (ev_snd h₄) h1 fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      shown_made.spec G E _ x _ n _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ p₄ (by norm_num) (shows_long h₁.ok.facts (by simp; omega))
    have h3 := (seek E V (n = 7)).branch (e := if n = 7 then x.o.padded x.t x.i 7 (256 * x.t.attempts)
        fun j => (crossRelations x.t r)[j]?.elim 0 (onPoints (hv x)) else 0) (fun _ => test_zero)
      (fun g => by rw [if_pos g]; exact use2 a1 a2 fun _ _ p p' => seven_made.spec G E x r _ _ p p') fun g => by rw [if_neg g]; exact ev_vals0
    have h4 := (seek E V (n = 4)).branch (e := if n = 4 then x.t.plan.audit x.t x.i x.o r else {}) (fun _ => test_zero)
      (fun g => by rw [if_pos g]; exact use2 (a1.comp fun u p => ev_packedr p) a3 fun _ _ p p' => audit_made.spec G E β x r _ _ ⟨p⟩ ⟨p'⟩)
      fun g => by rw [if_neg g]; exact ev_body0
    rw [sentAt_show e e']
    have h5 := h4.keep fun u p => ev_plain (t := x.t) (o := x.o) (f := fun o => { (if n = 4 then x.t.plan.audit x.t x.i o r else {}) with
        covered := covered x.t x.i r n (showsAt x.t r n) o
        sum := if n = 7 then o.padded x.t x.i 7 (256 * x.t.attempts) fun j => (crossRelations x.t r)[j]?.elim 0 (onPoints (eval x.t x.i o)) else 0 })
      (ev_fields (x := { (if n = 4 then x.t.plan.audit x.t x.i x.o r else {}) with
        covered := covered x.t x.i r n (showsAt x.t r n) x.o
        sum := if n = 7 then x.o.padded x.t x.i 7 (256 * x.t.attempts) fun j => (crossRelations x.t r)[j]?.elim 0 (onPoints (hv x)) else 0 }) h3.inRound ((ev_told (h := ev_snd p)).as fun _ => id)
      ((ev_entry (h := ev_snd p)).as fun _ => id) ((ev_deal (h := ev_snd p)).as fun _ => id) ((ev_seeds (h := ev_snd p)).as fun _ => id) (showing_eq _ ▸ h2.inRound))
    exact h5.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem eleven_made : Made (2 ^ 18 + 81000) fun g => ∀ (G : Setup) E (x : Ctx G) (r : Broadcast G) u₁ u₂, pk x u₁ → lives (candidateOf x.t r) u₂ →
    Ev E (pair u₁ u₂) (sentAt x.t (fun _ => r) x.i 11) (sent x.t x.o) g (2 ^ 43) := by
  apply Exists.intro; refine ⟨fun G E x r u₁ u₂ h₁ h₂ => ?_, ?_⟩
  · have a1 : Ev E (pair u₁ u₂) x pk .fst 1 := ev_at' _ _ h₁
    have e₀ : linesOf x (showsAt x.t r 11) = claimsV x 11 := by
      rw [showsAt, if_neg (by omega), if_neg (by omega), linesOf, List.map_map]; rfl
    have h1 := use3 a1 (a1.comp fun u p => ready_made.spec G E x u ⟨p⟩) (seekTo E _ 11 11) fun _ _ _ p₁ p₂ p₃ =>
      claims_made.spec G E x 11 _ _ _ p₁ p₂ p₃ (by omega)
    rw [← e₀] at h1
    have h2 := use4 a1 (ev_snd h₂) (seekTo E _ 11 11) h1 fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      shown_made.spec G E _ x _ 11 _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ p₄ (by norm_num) (shows_long h₁.ok.facts (by simp))
    exact (ev_echoed (f := fun o => { covered := covered x.t x.i r 11 (showsAt x.t r 11) o })
      (ev_fields ev_vals0 ev_vals0 ev_entry0 ev_deal0 ev_seeds0 (showing_eq _ ▸ h2)) (a1.as fun _ p => p.1.1) ev_other).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def coinV (x : Ctx G) (z : ℕ → Option Tossed) (τ : ℕ) : Option (ℕ → Fp) :=
  if τ < x.t.attempts then (z (τ % x.t.slots)).bind (· (τ / x.t.slots)) else none
theorem coin_eq (y : ℕ → Broadcast G) (τ : ℕ) : coinV x (endsV x y) τ = (Packed.coinOf x.t y τ).map fun f j => hv x (f j) := by
  simp only [coinV, Packed.coinOf, endsV]; split_ifs
  · cases ends x.t y (τ % x.t.slots) <;> rfl
  · rfl
theorem coinV_made : Made 1000 fun g => ∀ (G : Setup) E (x : Ctx G) z u₁ u₂, Has pk x u₁ → slotted x z u₂ →
    Ev E (pair u₁ u₂) (coinV x z) Replay.tossed g (2 ^ 14) := by
  apply Exists.intro; refine ⟨fun G E x z u₁ u₂ h h' => ?_, ?_⟩
  · have ht : x.t.attempts ≤ 32 := h.out.1.1.1.tries.2
    have hk := h.out.ok.facts.k2
    have h1 := fun (i : Held (upto 32)) (y : Held Replay.tossed) => (ev_snd (E := E) (v := pair (pair u₁ u₂) i.w) y.ok).op .get
      (seekAs E _ (i.a / x.t.slots) (_root_.Cost.sized 7)) (z := y.a (i.a / x.t.slots)) (r'' := maybe (Replay.capped 121 fp)) (k := 14)
      fun _ _ p p' => ⟨p'.1 ▸ p.1 _, Nat.mul_le_mul_left 2 p'.2⟩
    have h2 := fun i : Held (upto 32) => Ev.caseOption (fun o : Option Tossed => o.bind (· (i.a / x.t.slots)))
      (ev_at (ev_at' (v := pair (pair u₁ u₂) i.w) (p := lower x.t.slots (maybe Replay.tossed)) (.comp .snd .fst) 3 h') (seek E _ (i.a % x.t.slots))
        (Nat.mod_lt _ (by omega))) evNone (h1 i)
    exact ((ev_table (f := coinV x z) (seek E _ x.t.attempts) (fun i e => (h2 i).as fun _ p => by rwa [coinV, if_pos e])
      fun i e => by rw [coinV, if_neg (not_lt.2 e)]; rfl).as (r' := Replay.tossed)
      fun _ p => ⟨p, fun i e => if_neg (by omega)⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def endedAt (x : Ctx G) (l : ℕ → ℕ) (z : Option (ℕ → Fp)) (f : ℕ → ℕ → Fp) (u : Vals) (y : Output) (k : ℕ) : Twin :=
  if y = .keyMask then (if k < 2816 then vKept x k else 0, 0)
  else z.elim 0 fun z => if y = .nonce (tryOf y) then (if k < 2816 then (f (tryOf y) k, (Packed.points x.t x.i x.o true (2816 * l (tryOf y) + k)).2) else 0)
    else if y = .cross (tryOf y) then (if k < 256 then vKept x (2816 + 256 * tryOf y + k) + (u (256 * tryOf y + k)).1 else 0, 0)
    else if y = .noise (tryOf y) then (z k, 0) else 0
def guardsAt (x : Ctx G) : Vals :=
  cut x.t.macCount (skip ((count x.t true).1 - 8 - x.t.macCount.1, 2816 * x.t.candidates) (Packed.points x.t x.i x.o true))
theorem guardsAt_made : Made 1500 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk x u → Ev E u (guardsAt x) vals g (2 ^ 26) :=
  ⟨_, fun G E x u h => ((seekAs E u (x.t.macCount, ((count x.t true).1 - 8 - x.t.macCount.1, 2816 * x.t.candidates), Packed.points x.t x.i x.o true)
    (_root_.Cost.both (_root_.Cost.both (upto 41092) (upto 34560)) (_root_.Cost.both counts cellsT))).comp fun w p => (fun z : Held (_root_.Cost.both (_root_.Cost.both (upto 41092) (upto 34560)) (_root_.Cost.both counts cellsT)) =>
      ev_vals (E := E) (v := z.w) (N := 41092) (x := cut z.a.1 (skip z.a.2.1 z.a.2.2)) (ev_upto (by decide)) (by decide) (fun i _ => ev_twin inferInstance)
        fun i l => cut_zero (z.ok.1.1.2.trans l) (z.ok.1.2.2.trans (le_trans (by decide) l))) ⟨_, w, p⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ended_guard (y : ℕ → Broadcast G) : (Packed.ended x.t y).out x.i x.o .macKeys = guardsAt x := by
  funext k; simp only [Packed.ended, Packed.outs, guardsAt, cut, skip, below, mid]; congr 1; split_ifs <;> rfl
theorem ended_eq (y : ℕ → Broadcast G) (a : Output) : (Packed.ended x.t y).out x.i x.o a = if a = .macKeys then guardsAt x else
    endedAt x (candidateOf x.t (y 3)) (coinV x (endsV x y) (tryOf a)) (nxV x (candidateOf x.t (y 3))) (y 7).sum a := by
  split_ifs with g
  · rw [g, ended_guard]
  have e (a : Affine) (z : Fp) : hv x (a + z • (1 : Affine)) = hv x a + z := congrArg (hv x a + ·) (mul_one z)
  have z : hv x 0 = 0 := rfl
  funext k
  rw [coin_eq]
  cases a <;> simp only [Packed.ended, Packed.outs, endedAt, tryOf, reduceCtorEq, if_false, if_true, below]
  case macKeys => exact absurd rfl g
  case keyMask => split_ifs <;> rfl
  case nonce τ => cases Packed.coinOf x.t y τ <;> simp [z, hv_nxOf]; split_ifs with g <;> simp [nxV, below, g]
  case cross τ => cases Packed.coinOf x.t y τ <;> simp [z]; split_ifs <;> simp [e, z, hv_kept]
  case noise τ => cases Packed.coinOf x.t y τ <;> simp [z]
  all_goals cases Packed.coinOf x.t y 0 <;> rfl
theorem loose {o : Option (ℕ → Fp)} (h : maybe (Replay.capped 121 fp) o w) : maybe (table fp) o w ∧ ∀ f ∈ o, ∀ i, 121 ≤ i → f i = 0 := by
  cases o; exacts [⟨h, nofun⟩, ⟨⟨h.1, h.2.1⟩, fun f q => by cases q; exact h.2.2⟩]
theorem ended_made : Made 18000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : ℕ → Broadcast G) u₁ u₂ u₃ u₄, pk x u₁ → lives (candidateOf x.t (y 3)) u₂ →
    vals (y 7).sum u₃ → slotted x (endsV x y) u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (Packed.ended x.t y) (keptAt x.i x.o) g (9 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun G E x y u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have e (a : Output) := ended_eq (x := x) y a
    have e' : (Packed.ended x.t y).revealed = fun τ => (coinV x (endsV x y) τ).map fun _ => 0 := funext fun τ => by rw [coin_eq, Option.map_map]; rfl
    generalize candidateOf x.t (y 3) = l at h₂ e
    generalize (y 7).sum = U at h₃ e
    have : Has pk x u₁ := ⟨h₁⟩
    have : Has lives l u₂ := ⟨h₂⟩
    have : Has vals U u₃ := ⟨h₃⟩
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have h0 := ev_pair (use2 (seek E V x) (ev_snd h₄) fun _ _ p p' => coinV_made.spec G E x _ _ _ ⟨p⟩ p')
      (use2 (seek E V x) (seek E V l) fun _ _ p p' => nxV_made.spec G E x l _ _ ⟨p⟩ ⟨p'⟩)
    have h1 := fun (z : Held (_root_.Cost.both Replay.tossed (lower 33 (table fp)) : _root_.Cost.Rep (Tossed × (ℕ → ℕ → Fp)))) (a : Held titled) =>
      (ev_at' (v := pair (pair V z.w) a.w) (E := E) (.comp .fst (.comp .snd .fst)) 5 z.ok.1).op .get (seekAs E _ (tryOf a.a) (_root_.Cost.sized 7))
        (z := z.a.1 (tryOf a.a)) (r'' := maybe (Replay.capped 121 fp)) (k := 14) fun _ _ p p' => ⟨p'.1 ▸ p.1 _, Nat.mul_le_mul_left 2 p'.2⟩
    have h2 := fun (z : Held (_root_.Cost.both Replay.tossed (lower 33 (table fp)) : _root_.Cost.Rep (Tossed × (ℕ → ℕ → Fp)))) (a : Held titled)
      (o : Held (maybe (table fp) : _root_.Cost.Rep (Option (ℕ → Fp)))) (o0 : ∀ f ∈ o.a, ∀ i, 121 ≤ i → f i = 0) =>
      ev_vals (N := 2816) (E := E) (v := pair (pair (pair V z.w) a.w) o.w) (x := endedAt x l o.a z.a.2 U a.a) (ev_upto (by decide)) (by decide)
        (fun i _ => by unfold endedAt; exact seekAs _ _ _ _) fun i g => by
          unfold endedAt; rw [if_neg (not_lt.2 g), if_neg (not_lt.2 g), if_neg (show ¬ i < 256 by omega)]
          rcases q : o.a with _ | f
          · simp
          · simp [o0 f q i (by omega), Prod.mk_zero_zero]
    have h3 := fun z : Held (_root_.Cost.both Replay.tossed (lower 33 (table fp)) : _root_.Cost.Rep (Tossed × (ℕ → ℕ → Fp))) =>
      ev_keep (o := fun a => if a = .macKeys then guardsAt x else endedAt x l (z.a.1 (tryOf a)) z.a.2 U a) fun a =>
        (seek E _ (a.a = .macKeys)).branch (fun _ => test_zero)
          (fun g => ((seek E _ x).comp fun u p => guardsAt_made.spec G E x u ⟨p⟩).as fun _ q => by rwa [if_pos g])
          fun g => ((h1 z a).keep fun u p => h2 z a ⟨_, u, (loose p).1⟩ (loose p).2).as fun _ q => by rwa [if_neg g]
    have h4 := fun z : Held (_root_.Cost.both Replay.tossed (lower 33 (table fp)) : _root_.Cost.Rep (Tossed × (ℕ → ℕ → Fp))) =>
      Replay.ev_live (E := E) (v := pair V z.w) (coin := z.a.1) (g := fun _ _ => some (0 : ℕ → Fp)) (x := none) (r := maybe vecP) rfl
        (ev_at' (.comp .fst .snd) 3 z.ok.1) fun _ _ => (Ev.blank (r := vecP) (x := 0)).tag 1 fun _ p => ⟨rfl, p⟩
    exact (h0.keep fun u p => ((h4 ⟨_, u, p⟩).two (h3 ⟨_, u, p⟩)).as (r' := keptAt x.i x.o) (e' := Packed.ended x.t y) fun _ ⟨_, _, g, q, q'⟩ => g ▸
      ⟨by
        have : (Packed.ended x.t y).revealed = fun i => (coinV x (endsV x y) i).elim none fun _ => some 0 :=
          e'.trans (funext fun τ => by cases coinV x (endsV x y) τ <;> rfl)
        rw [this]; exact q, funext e ▸ q', fun τ g => by
        rw [e']; dsimp only; rw [show coinV x (endsV x y) τ = none from p.1.2 τ g]; rfl⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Engine
