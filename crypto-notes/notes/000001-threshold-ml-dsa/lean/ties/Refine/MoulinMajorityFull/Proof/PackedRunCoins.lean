import Refine.MoulinMajorityFull.Proof.PackedRunBlockStage
import Refine.MoulinMajorityFull.Proof.PackedRunCoinEleven
import Refine.MoulinMajorityFull.Proof.PackedRunCoinGood
import Refine.MoulinMajorityFull.Proof.PackedRunCoinKeep
import Refine.MoulinMajorityFull.Proof.PackedRunCoinSpecs
import Refine.MoulinMajorityFull.Proof.PackedRunFourth
open MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}
variable {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {made : List packed.prepare.Made} {u : List program.Masked}
  {cs : Slice circuit.Coin} {n : ℕ}

def Before (C : Setting G Self S) (made : List packed.prepare.Made) (u : List program.Masked) (n : ℕ) (x : Self) (s : S)
    (γ : ℕ → Broadcast G) (fl : packed.prepare.Flow) (cs : Slice circuit.Coin) : Prop := ∃ mw ms, Stage C n x s γ fl mw ms ∧
  CoinsAt C.t (C.V s) n mw cs.val ∧ OnW C.t (C.V s) C.party γ (C.R.read s) fl.packed.summed ms made u
omit X in
theorem loop0_unfold {P : Type} (I : batch.Preparing P) (a : P) (b : packed.prepare.Flow) (c : Slice circuit.Coin) (r : Usize)
    (f : core.result.Result Unit End) : coin_rounds_loop0 I a b c r f =
      (coin_rounds_loop0.body I a b c r f >>= fun cf => match cf with
        | .cont (a', b', c', r', f') => coin_rounds_loop0 I a' b' c' r' f'
        | .done z => ok z) := by
  conv_lhs => unfold coin_rounds_loop0; rw [loop]
  show Std.bind _ _ = Std.bind _ _
  congr 1
  funext z
  rcases z with ⟨a', b', c', r', f'⟩ | z
  · simp only [coin_rounds_loop0]
  · rfl
omit X in
theorem loop0_err {P : Type} (I : batch.Preparing P) (a : P) (b : packed.prepare.Flow) (c : Slice circuit.Coin) (r : Usize) (e : End) :
    coin_rounds_loop0 I a b c r (.Err e) = ok (a, b, c, .Err e) := by
  rw [loop0_unfold]
  unfold coin_rounds_loop0.body
  have : (core.result.Result.Err e : core.result.Result Unit End).is_ok = ok false := rfl
  split <;> simp [this]
omit X in
theorem Stage.built {mw ms mw'} (h : Stage C n x s γ fl mw ms) (h8 : 8 ≤ n) (g : mw.Grows mw' (2 ^ 20))
    (tk : mw'.taken false = start C.t (min (n + 1) 11) ∧ mw'.taken true = mw.taken true) (pr : mw'.products ≤ mw.products + 2 ^ 24) :
    Built C.t n mw ms mw' ms :=
  have r := h.rests
  ⟨⟨g.mono (by omega), tk.1, tk.2.trans r.taken.2, pr, fun _ => by omega⟩, .refl _ _, Nat.le_add_right _ _, r.room.2.2.2.1, r.summed.2.2.2.1,
    by rw [r.summed.1, if_pos h8, if_pos (by omega)], by rw [r.summed.2.2.2.2, if_pos h8, if_pos (by omega)]⟩
omit X in
theorem Stage.rooms {mw ms mw'} (h : Stage C n x s γ fl mw ms) (h11 : n ≤ 11) (g : mw.Grows mw' (2 ^ 20)) :
    mw'.Fits (2 ^ 24) ∧ ms.Fits (2 ^ 24) ∧ ms.kept.length ≤ 2 ^ 30 :=
  have r := h.rests.room
  have : 2 * 2 ^ 26 ≤ (13 - n) * 2 ^ 26 := Nat.mul_le_mul_right _ (by omega)
  ⟨Prog.Fits.after (r.1.mono (by omega)) g, r.2.1.mono (by omega), by have := r.2.2.2.2.2; omega⟩
omit X in
theorem Stage.dy' {mw ms s'} (h : Stage C n x s γ fl mw ms) (h8 : 8 ≤ n) (k : C.R.Keeps n s s') :
    Tab IsQ fl.dy.val (if C.party = true then 0 else 2816 * C.t.candidates) (C.R.dy s') := by
  have := h.dy
  simp only [show n ≠ 3 by omega, or_false] at this
  rwa [k.dy (by omega)]

theorem rounds_meets (hC : C.Ok) {T L : Type} {line : L → Line} {γ₀ : ℕ → Broadcast G}
    {F : Self × packed.prepare.Flow × Slice circuit.Coin × core.result.Result Unit End → Result (core.result.Result T End × L)}
    {R : core.result.Result T End → L → Last (ℕ → Broadcast G) × S → Prop}
    (hok : ∀ x s γ fl cs, Before C made u 11 x s γ fl cs → Past 7 γ₀ γ →
      Meets X.toTables line endKind (F (x, fl, cs, .Ok ())) ((earlyP C.p (staged C.t C.i γ 10 1)).run s) (C.line x) R)
    (herr : ∀ e x fl cs, ∃ L', F (x, fl, cs, .Err e) = ok (.Err e, L') ∧ line L' = C.line x) :
    ∀ j m x s γ fl cs (r : Usize), 7 ≤ m → m + j = 10 → r.val + 4 = m → Before C made u (m + 1) x s γ fl cs → Past 7 γ₀ γ →
      Meets X.toTables line endKind (coin_rounds_loop0 C.I x fl cs r (.Ok ()) >>= F)
        ((earlyP C.p (staged C.t C.i γ m (j + 1))).run s) (C.line x) R
  | 0, m, x, s, γ, fl, cs, r, _, e, hr, h, hp => by
    obtain rfl : m = 10 := by omega
    rw [loop0_unfold]
    unfold coin_rounds_loop0.body
    rw [if_neg (by scalar_tac), bind_tc_ok, bind_tc_ok]
    exact hok x s γ fl cs h hp
  | j + 1, m, x, s, γ, fl, cs, r, h7, e, hr, ⟨mw, ms, hs, hc, hw⟩, hp => by
    have ht := hC.task
    have cnt := hs.count (by omega)
    have sp := hs.space ht (by omega) (by omega)
    have T := ht.facts.T_le
    rw [loop0_unfold]
    unfold coin_rounds_loop0.body
    have : (core.result.Result.Ok () : core.result.Result Unit End).is_ok = ok true := rfl
    rw [if_pos (by scalar_tac), this, bind_tc_ok, if_pos rfl]
    simp only [bind_assoc]
    have ah : Packed.ahead C.t (m + 1) = 0 := if_neg (by omega)
    refine meets_pre (round_spec (C := C) ht (n := m + 1) (by omega) (by omega) ⟨hs.pk.wide.1, hs.pk.wide.2.1, hs.pk.dealt.1, by rw [ah]; exact cnt.1,
      cnt.2.2, by rw [hs.rests.taken.1, max_eq_left (by omega), min_eq_left (by omega)], sp.1.mono (by omega),
      by have := sp.2.1; omega, by have := sp.2.2; omega⟩ hc (r := r) (by omega)) ?_
    rintro ⟨p1, cs1⟩ ⟨mw', hb⟩
    have zr : zeroed C.t (m + 1) ≤ 2 ^ 24 := by
      obtain rfl | rfl | rfl : m = 7 ∨ m = 8 ∨ m = 9 := by omega
      all_goals simp; omega
    have none : ({ fl.packed with wide := p1 } : packed.program.Packed).named.val.drop fl.packed.next.val = [] := by
      rw [hs.rests.named (by omega)]; exact List.drop_length
    have bd : Packed.Boardable { fl.packed with wide := p1 } C.t C.party (C.V s) γ (m + 1) mw' := by
      refine ⟨fun ys => ?_, ?_, fun e he => (by rw [none] at he; cases he), fun j _ hN => ?_⟩
      · rw [waiting_claims hb.went.grows (cnt.1.trans cnt.2.1.symm) hb.board, showsAt_tailing _ _ (by omega) (by omega), leading, ah]; rfl
      · rw [hb.takes.2.2.1, hb.went.grows.same.2.2.2.1, cnt.1, cnt.2.1, openedIn, ah, if_neg (by omega)]; omega
      · rcases hN with a | a | a <;> omega
    have fe : further C.t (m + 1) = [] := by
      obtain ⟨-, -, -, -, -, e8, e9, e10, -⟩ := further_eq ht.packed
      obtain rfl | rfl | rfl : m = 7 ∨ m = 8 ∨ m = 9 := by omega
      exacts [e8, e9, e10]
    have fly := send_meets hC (n := m + 1) (by omega) (by omega) hs.stage hs.r3 (hs.pk.went hb.went) bd hs.ground
      (fun e he => by rw [none] at he; cases he) (fun a => by omega) (fun a => by omega) hs.rests.reads (hs.rooms (by omega) hb.went.grows)
      (fun _ => hs.rests.ready.2) (fun a => by omega) (more := alloc.vec.Vec.new _) (data := alloc.vec.Vec.new _)
      (by rw [fe]; exact .nil) (fun _ h => by simp at h) (by rw [fe]; rfl)
    rw [decide_eq_true (show m + 1 ≠ 11 by omega), decide_eq_false (show ¬ m + 1 = 7 by omega), decide_eq_true (show m + 1 ≠ 4 by omega)] at fly
    simp only [if_neg (show ¬ m + 1 = 4 by omega)] at fly
    simp only [Std.uncurry, bind_assoc]
    have inc : ∃ r2, r + 1#usize = ok r2 ∧ r2.val = r.val + 1 := WP.spec_imp_exists (show (r + 1#usize : Result Usize) ⦃ y => y.val = r.val + 1 ⦄ by step*)
    obtain ⟨r2, e2, v2⟩ := inc
    refine meets_staged (Q := fun _ z y s' => C.At (m + 1 + 1) z.1 s' ∧ ∃ ms', Flew C (m + 1) γ s _ mw' ms y s' z.2 ms')
      (meets_weaken fly (fun _ _ h => h) fun _ _ _ ⟨d, y, a1, a2, _, a4, _, a6⟩ => ⟨d, y, a1, a2, a4, a6⟩) ?_ ?_
    · rintro d ⟨x', p'⟩ y s' ⟨ha, ms', hf⟩
      rw [if_pos (test_other (by omega))]
      simp only [bind_tc_ok, e2]
      have nx := hs.next hC (by omega) (hs.built (by omega) hb.went.grows ⟨by
        rw [hb.takes.1, hs.rests.taken.1, max_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega), start_succ _ (show 3 ≤ m + 1 by omega)],
        hb.takes.2.1⟩ (by rw [hb.takes.2.2.2]; omega)) bd hf ha (fun a => by omega) (fun a => by omega) (hs.dy' (by omega) hf.views)
      exact rounds_meets hC hok herr j (m + 1) x' s' _ _ cs1 r2 (by omega) (by omega) (by omega)
        ⟨_, _, nx, hb.next _ _ hf.agrees, OnW.flew ht (by omega) (p := { fl.packed with wide := p1 }) hw hs.pk.summed.2.1 hf⟩ fun e he => (update_of_ne (by omega) _ _).trans (hp e he)
    · rintro e ⟨x', p'⟩
      simp only [bind_tc_ok, e2, loop0_err]
      exact herr e x' _ _

theorem coins_meets (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {made u images} {cs : Slice circuit.Coin}
    (h : After7 C made (u, images) (x, fl, cs) γ s) :
    Meets X.toTables (line3 C) endKind (coin_rounds C.I x fl cs)
      ((earlyP C.p (staged C.t C.i γ 7 4)).run s) (C.line x)
      fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 7 γ γ' ∧ After11 C made u.val d z γ' v.2 := by
  obtain ⟨mw, ms, hs, hc, hm, hu, -⟩ := h
  have ht := hC.task
  have T := ht.facts.T_le
  unfold coin_rounds
  refine rounds_meets hC (made := made) (u := u.val) (γ₀ := γ) ?_ ?_ 3 7 x s γ fl cs 3#usize le_rfl rfl rfl ⟨mw, ms, hs, hc, hm, hu⟩ fun _ _ => rfl
  swap
  · intro e x fl cs
    simp only [Std.uncurry, branch_err', bind_tc_ok, residual_err']
    exact ⟨_, rfl, rfl⟩
  clear hs hc hm hu
  rintro x s γ₁ fl cs ⟨mw, ms, hs, hc, hw⟩ hp
  have cnt := hs.count (by omega)
  have sp := hs.space ht (by omega) le_rfl
  have lc := hc.1
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  refine meets_pre (Q := fun _ => True) (by unfold dist.CANDIDATES; step*) fun i1 _ => ?_
  obtain ⟨⟨f3, td, cs2⟩, e3, mw', ef, hd⟩ := WP.spec_imp_exists (eleven_bind ht fl hs.pk (hs.rests.named (by omega)) cnt.1 cs hc (sp.1.mono (by omega))
    ⟨by have := sp.2.1; omega, by have := sp.2.2; omega⟩ (tied := alloc.vec.Vec.with_capacity Usize i1) rfl (fun a z => ok (z.1, z.2, a))
    (Q := fun w => ∃ m, w.1 = { fl with packed := w.1.packed } ∧ Due11 C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s))
      (covers C.t C.i (C.p.own s)) γ₁ fl.packed mw ms w.1.packed m w.2.2.val w.2.1.val)
    fun a z m e1 e2 => (WP.spec_ok _).2 ⟨m, e1, e2⟩)
  obtain ⟨⟨f2, c2⟩, a1, e3⟩ := ok_inv e3
  obtain ⟨⟨f3', td'⟩, a2, e3⟩ := ok_inv e3
  obtain ⟨rfl, rfl, rfl⟩ : f3' = f3 ∧ td' = td ∧ c2 = cs2 := by simpa using e3
  dsimp only at ef hd
  refine meets_pre (Q := (· = (f2, c2))) (by rw [a1]; exact (WP.spec_ok _).2 rfl) ?_
  rintro _ rfl
  refine meets_pre (Q := (· = (f3', td'))) (by rw [a2]; exact (WP.spec_ok _).2 rfl) ?_
  rintro _ rfl
  refine meets_pre (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (alloc.vec.Vec U8)) (alloc.vec.Vec.new U8) (by rw [wide_max hC.wide]; exact (by norm_num : 0 < 2 ^ 64 - 1))) fun data hdata => ?_
  refine meets_pre (empty_field .Held ht.packed 10 false) ?_
  rintro v ⟨fd, ev, hv, thin⟩
  have fe := (further_eq ht.packed).2.2.2.2.2.2.2.2
  have gr : f3'.ground = fl.ground ∧ f3'.attempts = fl.attempts := by rw [ef]; exact ⟨rfl, rfl⟩
  have fly := send_meets hC (n := 11) (by omega) le_rfl hs.stage hs.r3 hd.is hd.boards (gr.1 ▸ hs.ground)
    (fun e he k => by rw [hd.kinds e he] at k; cases k) (fun a => by omega) (fun a => by omega) (hd.same.reads ▸ hs.rests.reads)
    (hs.rooms le_rfl hd.grows.1) (fun _ => hs.rests.ready.2) (fun a => by omega) (more := v) (data := data)
    (by rw [fe, ev]; exact .cons hv .nil) (by
      rw [ev]; intro f hf; obtain rfl := List.mem_singleton.1 hf
      exact thin)
    (by rw [fe, hdata]; simp only [entryAt, List.map_cons, List.map_nil, ite_self]; rfl)
  simp only [if_neg (show ¬ 11 = 4 by omega)] at fly
  refine meets_staged (m := 10) (j := 0) (Q := fun _ (z : Self × packed.program.Packed) y s' => C.At 12 z.1 s' ∧ ∃ ms', Flew C 11 γ₁ s _ mw' ms y s' z.2 ms')
    (meets_weaken fly (fun _ _ h => h) fun _ _ _ ⟨d, y, a1, a2, _, a4, _, a6⟩ => ⟨d, y, a1, a2, a4, a6⟩) ?_ ?_
  swap
  · rintro e ⟨x', p'⟩
    simp only [Std.uncurry, branch_err', bind_tc_ok, residual_err']
    exact ⟨_, rfl, rfl⟩
  rintro d ⟨x', p'⟩ y s' ⟨ha, ms', hf⟩
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  have nx := hs.next hC le_rfl (hs.built (by omega) hd.grows.1 ⟨hd.grows.2.1.trans hs.rests.taken.1, hd.grows.2.2.1⟩
    (by rw [hd.grows.2.2.2.2]; omega)) hd.boards hf ha (fun a => by omega) (fun a => by omega) (hs.dy' (by omega) hf.views)
  have hw' := OnW.flew ht (by omega) (hd.same.summed ▸ hw) hs.pk.summed.2.1 hf
  obtain ⟨b, q, lt, hot, hl⟩ := hd.last
  obtain ⟨l, l1, l2⟩ := hd.lens
  have c12 := nx.count (by omega)
  have g := hf.grows
  rw [landS, if_neg (by omega)] at g
  have fit : ms'.settle.Fits (2 ^ 26 + 2 ^ 20) := Prog.Fits.after (m' := ms') (hs.rests.room.2.1.mono (by omega)) g.1
  refine meets_pre (good_coins_spec ht nx.pk (c12.1.trans c12.2.1.symm) (hl.agrees hf.agrees) l1 (by rw [← l2, lensOf, lensOf, hf.records])
    c2 hd.bounds (alloc.vec.Vec.deref td') (by rw [Audit.deref_val, hf.named.1]; exact hd.outs) f3'.attempts (gr.2 ▸ hs.attempts)
    (fit.mono (by omega))) ?_
  rintro ⟨r1, p1⟩ ⟨ep, m2, ad, ⟨sw, sk⟩, res⟩
  dsimp only at ep ad res
  by_cases q : Packed.Test C.t (update γ₁ 11 y) 11
  · rw [if_pos q] at res ⊢
    obtain ⟨good, rfl, hg⟩ := res
    have r := nx.rests
    refine meets_done (line := line3 C) (L' := (x', { f3' with packed := p1 }, c2)) (d := good) (s := s') (b := update γ₁ 11 y) ?_
    refine ⟨good, _, rfl, rfl, fun e he => (update_of_ne (by omega) _ _).trans (hp e he),
      nextW C (C.V s') (update γ₁ 11 y 3) 11 mw', m2, ?_, q, ?_⟩
    · rw [ef, ep]
      exact show Stage C 12 x' s' _ { fl with packed := { p' with summed := p1.summed } } _ m2 from { nx with
        pk := nx.pk.withSummed ad.is (.of_grows ad.adds.grows) ad.adds.fine
        rests := ⟨r.named, r.reads, r.count, r.taken, ⟨r.ready.1, sw ▸ r.ready.2⟩, ⟨r.room.1, Prog.Fits.after (fit.mono (by omega)) ad.adds.grows,
          r.room.2.2.1, ad.adds.quiet.products ▸ r.room.2.2.2.1, r.room.2.2.2.2.1, sk ▸ r.room.2.2.2.2.2⟩, by
            rw [ad.adds.quiet.count, ad.adds.quiet.2, ad.adds.grows.same.2.2.2.1, ad.adds.grows.same.2.2.2.2]; exact r.summed⟩
        m := nx.m.grows ad.adds.grows }
    · have := hw'.grows nx.pk.summed.2.1 ad.adds.grows ad.adds.quiet ad.ext
      exact ⟨this.1, this.2, hg⟩
  · rw [if_neg q] at res ⊢
    subst res
    exact meets_fail (line := line3 C) (x := .SquareOrBit) (fun e => nomatch e) (x', { f3' with packed := p1 }, c2) s'
end Refine.MoulinMajorityFull.PackedRun
