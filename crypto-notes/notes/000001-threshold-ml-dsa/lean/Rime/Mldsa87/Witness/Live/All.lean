import Rime.Mldsa87.Witness.Live.Box
import Rime.Mldsa87.Witness.Live.SignSession
import Rime.Witness.Live.All
noncomputable section
namespace Rime
namespace Mldsa87
namespace Live
namespace Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero goes_lower free)
open Rime.Mldsa87.Stamped
open Rime.Live (Case sizes)
attribute [local irreducible] keyCheckOne gaussianSample cells admissible accept narrow pointOf verdict
theorem rowed {e : Num.Sheet} (he : e ∈ Num.table.take 2) : Rowed e.row := by
  have d : ∀ e ∈ Num.table.take 2, let ρ := e.row; ρ.slots ≤ 256 ∧ 0 < ρ.K ∧ 0 < ρ.lam ∧ 1 ≤ ρ.most ∧ ρ.wb = 8 ∧ ρ.eb = 12 ∧ ρ.K ≤ ρ.m ∧
      (∀ b ∈ ρ.bases, 3 ≤ b / 2) ∧ 2 ^ 28 * ρ.lam ≤ 4 * 10 ^ 12 * ρ.m := by decide +kernel
  obtain ⟨a, b, c, -⟩ := first_rows e he
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉⟩ := d e he
  exact ⟨slot_mem he, ⟨piece_mem e (List.mem_of_mem_take he) (.inl he), gauss_rows e (List.mem_of_mem_take he)⟩, d₁, d₂, d₃, fine_admissible c, check_zero _ _ _ b,
    accept_zero a _, d₄, d₅, d₆, narrow_loud d₂ d₇ d₈ d₉⟩
def sheetTwo : Num.Sheet := Num.table[0]
def sheetThree : Num.Sheet := Num.table[1]
theorem two_first : sheetTwo ∈ Num.table.take 2 := List.mem_cons_self
theorem three_first : sheetThree ∈ Num.table.take 2 := List.mem_cons_of_mem _ List.mem_cons_self
theorem three_mem : sheetThree ∈ Num.table := List.mem_of_mem_take three_first
theorem rowed_two : Rowed (rowAt 0) := rowed two_first
theorem rowed_three : Rowed sheetThree.row := rowed three_first
theorem fair {n t l} (y : Case n t l) (F Q) : Fair (world n y.C y.h F Q) t l := ⟨y.card, y.few, y.honest, toyScheme_binds⟩
theorem signer_at {y : Toy} {t l} (x : Case y.n t l) (e : y.C = x.C) (T : Signer y.G) (i) (hi : i ∈ x.ms) :
    (keyState T).signers[i.val]? = some (group0 y, held0 y i) := by
  have := x.place i hi
  rw [← e] at this
  have e' : Live.honest y = (List.finRange y.n).filter (· ∉ y.C) := List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  simp only [keyState, st, List.getElem?_map, e', this, Option.map_some]
theorem requests {y : Toy} {T : Signer y.G} (l : List (Move T)) : Requests (l.map Move.whole) := by
  intro c hc; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; exact ⟨_, _, _, rfl⟩
theorem recovered_at {y : Toy} {t l} (x : Case y.n t l) (e : y.C = x.C) (T : Signer y.G) (m : List (Move T)) (i) (hi : i ∈ x.ms) :
    (Live.recovered (keyPlay T ++ m.map Move.whole))[i.val]? = some i := by
  have := x.place i hi
  rw [← e] at this
  have e' : Live.honest y = (List.finRange y.n).filter (· ∉ y.C) := List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  rw [recovered_key _ (requests m), e', this]
theorem mem_dealt {G : Setting} {T : Signer G} {l : List (Move T)} {i x r n} (h : (⟨i, x, r, n⟩ : Move T) ∈ l) :
    (⟨.request i (0, 0) true x, (r, n)⟩ : (c : Dealt.Call T) × c.Reply) ∈ l.map Move.dealt := List.mem_map.2 ⟨_, h, rfl⟩
theorem mem_whole {G : Setting} {T : Signer G} {l : List (Move T)} {i x r n} (h : (⟨i, x, r, n⟩ : Move T) ∈ l) :
    (⟨.request i.val 0 x, r⟩ : (c : Call T) × c.Reply) ∈ l.map Move.whole := List.mem_map.2 ⟨_, h, rfl⟩
theorem plays_zero {ρ : Row} {W : World ρ.n} {l} (h : Plays (four ρ W) l) : Plays (zero ρ W) l := h
theorem session_of {ρ : Row} {W : World ρ.n} {pre : Play (Call.Reply (T := signer ρ W))} {x : List (Move (signer ρ W))}
    {S : SignerSet (setting ρ W)} {m : Fin ρ.K} {ms : List (Fin ρ.n)} (hm : ∀ j ∈ S.1, j ∉ W.C → j ∈ ms)
    (hr : ∀ j ∈ ms, (recovered (pre ++ x.map Move.whole))[j.val]? = some j)
    (h : ∀ i ∈ ms, (∃ r n, (⟨i, .commit 0 0 S, some r, n⟩ : Move (signer ρ W)) ∈ x) ∧
      (⟨i, .bind 0 0 0, some (0 : Seed), []⟩ : Move (signer ρ W)) ∈ x ∧
      ∃ r n, (r m).isSome ∧ (⟨i, .sign 0 0 0 [] [], some r, n⟩ : Move (signer ρ W)) ∈ x) : Session (pre ++ x.map Move.whole) := by
  refine ⟨S, 0, 0, 0, 0, [], [], m, fun j hj hh => ?_⟩
  obtain ⟨⟨r₁, n₁, e₁⟩, e₂, o, n, a, e₃⟩ := h j (hm j hj hh)
  exact ⟨j.val, 0, 0, 0, o, hr j (hm j hj hh), ⟨r₁, List.mem_append_right _ (mem_whole e₁)⟩,
    List.mem_append_right _ (mem_whole e₂), List.mem_append_right _ (mem_whole e₃), a⟩
theorem dealt_wins {G : Setting} {T : Signer G} (C' : PieceSet G) (z : Zero G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) :
    ∃ B, 0 < (dealtGame T c C').chance B := by
  let v : Handler T := fun | .h x => any (T.law x) | .f _ => 0 | .own u => any u.law | .pair _ u => any u.law
  have := goes_setup T.step C' (tableOf v) z fun _ => none
  rw [Ctl.hosts G T C'] at this
  refine wins_of (dealtGame T c C') (tableOf v) (tableOf_support fun _ => any_mem _) ([], [], forged 0, forged 0) (first_mem c C' _)
    (goes_lower this) ?_
  change true ∈ (fixed (onGame _) (Hop.lower (verdict T c _ _ [] [] [] (forged 0) (forged 0)))).support
  exact (congrArg PMF.support (fixed_lower (tableOf v) _)).ge
    (Set.mem_of_eq_of_mem (ev_verdict (tableOf v) (hash := fun y => call (Dealt.Ora.f y)) (o := 0) T hT c
      (fun _ => rfl) _).symm (Rime.Live.ev_mem _ _))

variable {e : Num.Sheet} {l : ℕ} (he : e ∈ Num.table.take 2) (y : Case e.row.n e.row.t l)
abbrev W0 (stop : Bool) := Wd y.C y.h 99 stop
abbrev Y0 := rowToy e.row y.C y.h (F e.row false)
def g0 : Group (setting e.row (W0 y false)) := group0 (Y0 y)
def a0 (i : Fin e.row.n) : Held (setting e.row (W0 y false)) := held0 (Y0 y) i
def s0 : State (signer e.row (W0 y false)) := keyState (y := Y0 y) (signer e.row (W0 y false))
include he
theorem fit : (Y0 y).Fit := rowToy_fit e he _ _ _ (fun _ _ => use_piece ..) fun _ _ _ => use_id ..
theorem dealt_run : ∃ x, Plays (dealtGame (signer e.row (W0 y false)) .released ⟨y.C', y.part⟩) x ∧
    ∃ S : SignerSet (setting e.row (W0 y false)), ∃ cms total sd ctr ctx M m, ∀ j ∈ S.1, Honest j → ∃ k f u salt o n,
      (∃ r n, ⟨.request j k f (.commit u salt S), (some r, n)⟩ ∈ x) ∧ ⟨.request j k f (.bind u cms total), (some (sd j), [])⟩ ∈ x ∧
      ⟨.request j k f (.sign u sd ctr ctx M), (some o, n)⟩ ∈ x ∧ (o m).isSome := by
  have h := rowed he
  obtain ⟨x, L, r, hm, hl, q⟩ := session (g := group (G := setting e.row (W0 y false)) fun _ => none)
    (a := Sign.share (G := setting e.row (W0 y false))) h rfl y.ms y.nodup ⟨y.S, y.quorum⟩ (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) ⟨0, h.pos⟩
  refine ⟨_, plays_dealt _ ⟨rfl, rfl, rfl⟩ (h.zero _) _ (fun _ _ => rfl) (sess_support _ _) _ r
    (fun m t => ((y.mem _).1 (hm m t)).2) (by have := y.short; omega), ⟨y.S, y.quorum⟩, 0, 0, 0, 0, [], [], ⟨0, h.pos⟩, fun j hj hh => ?_⟩
  obtain ⟨⟨r₁, n₁, e₁⟩, e₂, o, n, a, e₃⟩ := q j ((y.mem j).2 ⟨hj, hh⟩)
  exact ⟨_, _, 0, 0, o, n, ⟨r₁, n₁, List.mem_append_right _ (mem_dealt e₁)⟩, List.mem_append_right _ (mem_dealt e₂),
    List.mem_append_right _ (mem_dealt e₃), a⟩
theorem abort_run : ∃ x, Plays (dealtGame (signer e.row (W0 y true)) .released ⟨y.C', y.part⟩) x ∧
    ∃ j k f u sd ctr ctx M, ⟨.request j k f (.sign u sd ctr ctx M), (some fun _ => none, [])⟩ ∈ x := by
  have h := rowed he
  obtain ⟨x, L, r, hm, hl, q⟩ := stopped (g := group (G := setting e.row (W0 y true)) fun _ => none)
    (a := Sign.share (G := setting e.row (W0 y true))) h rfl y.h ⟨y.S, y.quorum⟩ ((y.mem _).1 y.first).1
  exact ⟨_, plays_dealt _ ⟨rfl, rfl, rfl⟩ (h.zero _) _ (fun _ _ => rfl) (sess_support _ _) _ r
    (fun m t => (hm m t).symm ▸ y.honest) (by omega), _, _, _, _, _, _, _, _, List.mem_append_right _ (mem_dealt q)⟩
theorem whole_run : ∃ x, Plays (four e.row (W0 y false)) x ∧ Plays (zero e.row (W0 y false)) x ∧ Keyed x ∧ Session x := by
  have h := rowed he
  obtain ⟨x, L, r, hm, hl, q⟩ := session (g := g0 y) (a := fun i => (a0 y i).toShare) h rfl y.ms y.nodup ⟨y.S, y.quorum⟩
    (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) ⟨0, h.pos⟩
  obtain ⟨s', go⟩ := Runs.whole (T := signer e.row (W0 y false)) ⟨rfl, rfl, rfl⟩ (toyTable _ (sess 0 (calm e.row)) (hash fine))
    (a0 y) r (s0 y) (fun m t => ⟨signer_at (y := Y0 y) y rfl _ _ (hm m t), rfl⟩)
    (fun i x => by rcases x with x | x | x | x <;> rfl) (fun _ => rfl) (by have := y.short; change 0 + _ < _; omega)
  have p := plays_key (y := Y0 y) (fit he y) (sess_support _ _) .released go
  refine ⟨_, p, ?_, keyed_key (y := Y0 y) _ (requests (y := Y0 y) _), ?_⟩
  · exact plays_zero (W := W0 y false) p
  exact session_of (fun j a b => (y.mem j).2 ⟨a, b⟩) (recovered_at (y := Y0 y) y rfl _ x) q
omit he
def Led {n t l} (y : Case n t l) : Prop := (∀ j ∈ y.ms, y.h ≤ j) ∧ ∃ j ∈ y.ms, ∀ x ∈ y.ms, x = y.h ∨ x = j
theorem led : Led Rime.Live.Sign.O.three ∧ Led Rime.Live.Sign.O.two ∧ Led Rime.Live.Sign.O.both :=
  ⟨⟨by decide, 0, by decide, by decide⟩, ⟨by decide, 0, by decide, by decide⟩, by decide, 1, by decide, by decide⟩
theorem cases : ∀ z ∈ sizes, ∃ e ∈ Num.table.take 2, e.row.t = z.1 ∧ e.row.n = z.2.1 ∧ ∃ y : Case e.row.n e.row.t z.2.2, Led y := by
  simp only [sizes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, three_first, rfl, rfl, _, led.1⟩, ⟨_, two_first, rfl, rfl, _, led.2.1⟩, _, two_first, rfl, rfl, _, led.2.2⟩
theorem each_of {P : (ρ : Row) → World ρ.n → Prop} (stop : Bool)
    (h : ∀ e ∈ Num.table.take 2, ∀ l (y : Case e.row.n e.row.t l), Led y → P e.row (W0 y stop)) : Each P := fun z hz =>
  let ⟨e, he, a, b, y, p⟩ := cases z hz
  ⟨e, List.mem_of_mem_take he, a, b, _, fair y _ _, fun _ _ => rfl, h e he _ y p⟩
include he
theorem box_run (p : Led y) : ∃ x, Plays (box e.row (W0 y false) ⟨y.C', y.part⟩) x ∧
    ∃ n tk mu o k, ⟨.ask n tk mu, some (some o)⟩ ∈ x ∧ (o k).2.isSome := by
  obtain ⟨p, j, hj, q⟩ := p
  have m (x) : x ∈ Box.honest (W := W0 y false) ⟨y.S, y.quorum⟩ ↔ x ∈ y.ms := mem_sdiff.trans (y.mem x).symm
  exact box_plays _ (rowed he) ⟨rfl, rfl⟩ ⟨y.S, y.quorum⟩ y.h ⟨(m _).2 y.first, fun x hx => p x ((m x).1 hx)⟩ j ((m j).2 hj)
    fun x hx => q x ((m x).1 hx)
theorem wins : (∃ A, 0 < (zero e.row (W0 y false)).chance A) ∧ (∀ c, ∃ A, 0 < (game (signer e.row (W0 y false)) c).chance A) ∧
    ∃ C', (W0 y false).C ⊆ C'.1 ∧ (∀ c, ∃ B, 0 < (dealtGame (signer e.row (W0 y false)) c C').chance B) ∧
      ∃ B, 0 < (box e.row (W0 y false) C').chance B :=
  ⟨zero_wins (fit he y), game_wins (y := Y0 y) (fit he y) _ (salted_given _ _), ⟨y.C', y.part⟩, y.sub,
    dealt_wins _ ((rowed he).zero _) (salted_given _ _), box_wins _ ((rowed he).zero _)⟩
end Sign
open Rime.Mldsa87.Live.Sign in
theorem claims : Claims := ⟨each_of false fun _ he _ y _ => whole_run he y,
  each_of false fun _ he _ y _ => ⟨⟨y.C', y.part⟩, y.sub, dealt_run he y⟩,
  each_of true fun _ he _ y _ => ⟨⟨y.C', y.part⟩, y.sub, abort_run he y⟩,
  each_of false fun _ he _ y p => ⟨⟨y.C', y.part⟩, y.sub, box_run he y p⟩, each_of false fun _ he _ y _ => wins he y⟩
end Live
end Mldsa87
end Rime
