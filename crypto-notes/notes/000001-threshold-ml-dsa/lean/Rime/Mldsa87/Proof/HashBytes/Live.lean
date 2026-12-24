import Rime.Mldsa87.Proof.Bound.WitChoice
import Rime.Mldsa87.Proof.HashBytes.LiveBase
import Rime.Mldsa87.Proof.HashBytes.Top
import Rime.Mldsa87.Proof.Lemmas.OpenerC
import Rime.Mldsa87.Witness.Live.All
import Rime.Mldsa87.Witness.Live.Win
open Rime.Mldsa87.Live.Sign
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Live (Play Goes Case sizes)
open Rime.Mldsa87.Live (Toy toyTable keyPlay keyState goes_key first_mem keyed_key Requests fine forged bare0 p0 rec0 group0)
open Rime.Mldsa87.Live.Sign (Move Handler sess hand calm W0 Y0 g0 a0)
open Rime.Mldsa87.Streamed (Streams flows Bases)
set_option maxRecDepth 100000
attribute [local irreducible] keyCheckOne gaussianSample cells admissible accept narrow
namespace Live
theorem session_of {ρ : Row} {W : World ρ.n} {pre : Play (Call.Reply (T := Streamed.signer ρ W))} {x : List (Move (signer ρ W))}
    {S : SignerSet (setting ρ W)} {m : Fin ρ.K} {ms : List (Fin ρ.n)} (hm : ∀ j ∈ S.1, j ∉ W.C → j ∈ ms)
    (hr : ∀ j ∈ ms, (Live.recovered (pre ++ (x.map (moved (flows ρ W))).map Live.Sign.Move.whole))[j.val]? = some j)
    (h : ∀ i ∈ ms, (∃ r n, (⟨i, .commit 0 0 S, some r, n⟩ : Move (signer ρ W)) ∈ x) ∧
      (⟨i, .bind 0 0 0, some (0 : Seed), []⟩ : Move (signer ρ W)) ∈ x ∧
      ∃ r n, (r m).isSome ∧ (⟨i, .sign 0 0 0 [] [], some r, n⟩ : Move (signer ρ W)) ∈ x) :
    Session (pre ++ (x.map (moved (flows ρ W))).map Live.Sign.Move.whole) := by
  have mem {i n} {q : Req ρ W} {r : Option q.Rep} (h : (⟨i, q, r, n⟩ : Move (signer ρ W)) ∈ x) :
      (⟨.request i.val 0 q, r⟩ : (c : Call (Streamed.signer ρ W)) × c.Reply) ∈
        pre ++ (x.map (moved (flows ρ W))).map Live.Sign.Move.whole :=
    List.mem_append_right _ (Live.Sign.mem_whole (List.mem_map_of_mem (f := moved (flows ρ W)) h))
  refine ⟨S, 0, 0, 0, 0, [], [], m, fun j hj hh => ?_⟩
  obtain ⟨⟨r₁, n₁, e₁⟩, e₂, o, n, a, e₃⟩ := h j (hm j hj hh)
  exact ⟨j.val, 0, 0, 0, o, hr j (hm j hj hh), ⟨r₁, mem e₁⟩, mem e₂, mem e₃, a⟩

variable {e : Num.Sheet} {l : ℕ} (he : e ∈ Num.table.take 2) (y : Case e.row.n e.row.t l)
def wire : Wire (setting e.row (W0 y false)) := Carry.wire (Y0 y) 10 "rime/stamped-87/"
theorem wired : Wired (wire y) 10 "rime/stamped-87/" := Carry.wired (Y0 y) ..
include he
theorem orderly (c : Whole.Last (Streamed.signer e.row (W0 y false))) (n : Ending c) :
    (code (wire y)).Sound ∧ ∃ Inv, Orderly (code (wire y)) c Inv :=
  have s := served (Num.numbers e (List.mem_of_mem_take he)).1.1 (wired y)
  ⟨s.sound, orders _ _ _ c s.sound s.sizes s.clean n⟩
omit he in
theorem fair_after {y : Toy} {T : Signer y.G} (C : Coding T) (x : List (Move T)) :
    ∀ c ∈ keyPlay T ++ x.map Live.Sign.Move.whole, C.Fair c.1 := fun c hc =>
  (List.mem_append.1 hc).elim (key_fair C c) fun t => by obtain ⟨m, -, rfl⟩ := List.mem_map.1 t; trivial
omit he in
theorem plays_after {y : Toy} (hy : y.Fit) {T : Signer y.G} {C : Coding T} (whole : Bool) {c : Whole.Last T}
    (O : C.Sound ∧ ∃ Inv, Orderly C c Inv) {τ} {x : List (Move T)} {s}
    (go : Goes (toyTable T τ (Live.Sign.hash fine)) answer (keyState T) (x.map Live.Sign.Move.whole) s) :
    Rime.Live.Plays (both C whole c) (Wide.sent C _ (fair_after C x)) :=
  let ⟨S, _, O⟩ := O
  Carry.plays_both (τ := toyTable T τ (Live.Sign.hash fine)) whole S (fun _ => rfl)
    (fun | .f z => hash_plain z | .h _ | .a _ | .s _ => id) O (Carry.raise_mem (Live.first_mem .weak))
    ((goes_key hy).append go) _ (key_free (same_signers go (Live.Sign.requests x)))
abbrev Tr := Streamed.signer e.row (W0 y false)
open Rime.Mldsa87.Live.Sign in
theorem goes_on {L l L'} (r : Live.Sign.Runs (T := signer e.row (W0 y false)) step Rime.Live.Sign.free (hand 0 (calm e.row))
      (g0 y) (fun i => (a0 y i).toShare) L l L') (hm : ∀ m ∈ l, m.i ∈ y.ms) (hL : ∀ i, ⟨none, none⟩ = L i)
    (hn : 0 + 2 * (l.map (moved (flows e.row (W0 y false)))).length < 99) :
    ∃ s, Goes (toyTable (Tr y) flowing (Live.Sign.hash fine)) answer (keyState (y := Y0 y) (Tr y))
      ((l.map (moved (flows e.row (W0 y false)))).map Move.whole) s := by
  have hs : ∀ m ∈ l.map (moved (flows e.row (W0 y false))),
      (keyState (y := Y0 y) (Tr y)).signers[m.i.val]? = some (g0 y, a0 y m.i) ∧ (a0 y m.i).i = m.i :=
    List.forall_mem_map.2 fun m t => ⟨signer_at (y := Y0 y) y rfl (Tr y) m.i (hm m t), rfl⟩
  have hv (i x) : fixed (toyTable (Tr y) flowing (Live.Sign.hash fine)) ((a0 y i).answer x) = PMF.pure (handOn x) := by
    rcases x with x | x | x | x <;> rfl
  exact Live.Sign.Runs.whole (T := Tr y) ⟨rfl, rfl, rfl⟩ (toyTable (Tr y) flowing (Live.Sign.hash fine)) (a0 y)
    (runs_on (flows e.row (W0 y false)) (route_hand (lines e (List.mem_of_mem_take he)).1) r) (keyState (y := Y0 y) (Tr y)) hs hv hL hn
theorem plays_on (whole : Bool) {x : List (Move (Tr y))} {s} (go : Goes (toyTable (Tr y) flowing (Live.Sign.hash fine)) answer
      (keyState (y := Y0 y) (Tr y)) (x.map Live.Sign.Move.whole) s)
    (c : Session (keyPlay (y := Y0 y) (Tr y) ++ x.map Live.Sign.Move.whole)) :
    ∃ x ok, Rime.Live.Plays (four (wire y) whole) (Wide.sent (code (wire y)) x ok) ∧
      Rime.Live.Plays (zero (wire y) whole) (Wide.sent (code (wire y)) x ok) ∧ Live.Keyed x ∧ Session x :=
  ⟨keyPlay (y := Y0 y) (Tr y) ++ x.map Live.Sign.Move.whole, fair_after (y := Y0 y) (T := Tr y) (code (wire y)) x,
    plays_after (y := Y0 y) (Live.Sign.fit he y) whole (orderly he y _ (ending_game _)) go,
    plays_after (y := Y0 y) (Live.Sign.fit he y) whole (orderly he y _ (ending_pair _)) go,
    keyed_key (y := Y0 y) (T := Tr y) _ (Live.Sign.requests (y := Y0 y) x), c⟩
open Rime.Mldsa87.Live.Sign in
theorem whole_run (whole : Bool) : ∃ x ok, Rime.Live.Plays (four (wire y) whole) (Wide.sent (code (wire y)) x ok) ∧
    Rime.Live.Plays (zero (wire y) whole) (Wide.sent (code (wire y)) x ok) ∧ Live.Keyed x ∧ Session x := by
  obtain ⟨x, L, r, hm, hl, q⟩ := Live.Sign.session (g := g0 y) (a := fun i => (a0 y i).toShare) (rowed he) rfl y.ms y.nodup
    ⟨y.S, y.quorum⟩ (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) ⟨0, (rowed he).pos⟩
  have n : 0 + 2 * (x.map (moved (flows e.row (W0 y false)))).length < 99 := by rw [List.length_map]; have := y.short; omega
  have go := goes_on he y r hm (fun _ => rfl) n
  have hr := recovered_at (y := Y0 y) y rfl (Tr y) (x.map (moved (flows e.row (W0 y false))))
  have c := session_of (pre := keyPlay (y := Y0 y) (Tr y)) (fun j a b => (y.mem j).2 ⟨a, b⟩) hr q
  exact go.elim fun _ go => plays_on he y whole go c
omit he in
theorem fair_key : ∀ x ∈ keyPlay (y := Y0 y) (Tr y), (code (wire y)).Fair x.1 := key_fair (y := Y0 y) (T := Tr y) (code (wire y))
def foe : Foe (code (wire y)) := Carry.foe (code (wire y)) (keyPlay (y := Y0 y) (Tr y)) (fair_key y) (bare0 (Y0 y))
def turns : ℕ := (keyPlay (y := Y0 y) (Tr y)).length
omit he in
theorem foe_caps : (foe y).Caps (hashes (code (wire y))) 1 1 1 (turns y) ∧
    (∀ i, Law.Calls (hashes (code (wire y))) ((foe y).shadow i) (turns y + 1)) ∧
    Sends (hashes (code (wire y))) (foe y).shadow (turns y + 1) :=
  Carry.foe_caps (C := code (wire y)) (keyPlay (y := Y0 y) (Tr y)) (fair_key y) (bare0 (Y0 y))
theorem wins (whole : Bool) :
    0 < (four (wire y) whole).chance (foe y).shadow ∧ 0 < (zero (wire y) whole).chance (foe y).shadow := by
  have k := Live.val_check (y := Y0 y) (T := Tr y) (sess := flowing) (fips := fun _ => 0)
  rw [Live.val] at k
  have win (c) (n : Ending c) (h : true ∈ (fixed (toyTable (Tr y) flowing fun _ => 0)
      (Hop.raise (c (bare0 (Y0 y)) (keyState (y := Y0 y) (Tr y))))).support) : 0 < (both (code (wire y)) whole c).chance (foe y).shadow :=
    let ⟨s, _, O⟩ := orderly he y c n
    Carry.foe_wins (τ := toyTable (Tr y) flowing fun _ => 0) whole s (fun _ => rfl)
      (fun | .f _ => Carry.zero_plain.2 | .h _ | .a _ | .s _ => id) O (Carry.raise_mem (Live.first_mem (y := Y0 y) .weak))
      (goes_key (y := Y0 y) (Live.Sign.fit he y)) (fair_key y) (key_free (y := Y0 y) rfl) Carry.zero_plain.1 h
  exact ⟨win _ (ending_game _) (tries_mem (T := Tr y) (Live.salted_given _ _) _ (bare0 (Y0 y)) _ (p0 (Y0 y)) (group0 (Y0 y))
      rfl rfl k (Live.ev_forged (Tr y) _ _) List.length_replicate),
    win _ (ending_pair _) (pair_mem (T := Tr y) _ (bare0 (Y0 y)) _ (p0 (Y0 y)) (group0 (Y0 y)) rfl rfl k
      (Live.ev_forged (Tr y) _ _) List.length_replicate)⟩
end Live
theorem runs : Runs := Live.Sign.each_of false fun _ he _ y _ => ⟨Live.wire y, Live.wired y, Live.whole_run he y⟩
theorem choice_over {e : Num.Sheet} (he : e ∈ Num.table) (a b : ℝ) :
    ∃ (n : ℕ) (x : Bound.Choice e.row (Fin (n + 1))), x.Ok ∧ a ≤ 8 * x.s ^ 2 ∧ b ≤ 8 * x.s ^ 2 := by
  obtain ⟨n, x, ok, -, -, -, s, -⟩ := Bound.chosen_of Box.Wit.openers e he (fun _ => 0) 1 (10 + |a| + |b|)
    one_pos (by linarith [abs_nonneg a, abs_nonneg b])
  have big : ∀ u : ℝ, |u| ≤ x.s → u ≤ 8 * x.s ^ 2 := fun u hu => by
    have : 1 ≤ x.s := by rw [s]; linarith [abs_nonneg a, abs_nonneg b]
    nlinarith [le_abs_self u]
  exact ⟨n, x, ok, big _ (by rw [s]; linarith [abs_nonneg b]), big _ (by rw [s]; linarith [abs_nonneg a])⟩
attribute [local irreducible] growth Live.foe Live.turns in
theorem met : Met := by
  intro z hz whole
  obtain ⟨e, he, a, b, y, -⟩ := Live.Sign.cases z hz
  have f := Live.Sign.fit he y
  obtain ⟨ld, l⟩ := Live.lead_some (G := setting e.row (W0 y false)) f.one f.le ⟨y.C', y.part⟩
  obtain ⟨n, x, ok, g₁, g₂⟩ := choice_over (List.mem_of_mem_take he)
    (growth (W0 y false) whole (.counted (Live.turns y + 1)) (Live.turns y + 1))
    (growth (W0 y false) whole (.looks 1 1 (Live.turns y)) (Live.turns y + 1))
  have fit : Bound.Fit (ρ := e.row) (W := W0 y false) ⟨y.C', y.part⟩ ld :=
    ⟨y.honest, y.sub, l, (by norm_num : 99 ≤ 2 ^ 256), ⟨(by decide : 1 ≤ 99), (by norm_num : 99 ≤ 2 ^ 68)⟩, Live.toy_verifies⟩
  exact ⟨e, List.mem_of_mem_take he, a, b, W0 y false, Live.wire y, ⟨y.C', y.part⟩, ld, n, x, Live.foe y, Live.turns y,
    Live.turns y + 1, y.card, (by decide : 1 ≤ 99), (by decide : 1 ≤ 99), Live.wired y, fit, ok, (Live.foe_caps y).1,
    (Live.foe_caps y).2.1, (Live.foe_caps y).2.2, g₁, g₂, Live.wins he y whole⟩
end Rime.Mldsa87.Joined
