import Gyre.Async.Quantum.Proof.Hashed.LiftInv
import Gyre.Async.Quantum.Proof.Hashed.LiftNew
import Gyre.Async.Quantum.Proof.Hashed.LiftVeil
open Gyre.Async.Dealing Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {S : Scene L} {σ σ' : State ℕ (V L)} {x x' : Proc ℕ (V L)} {way : Way (V L)}
  {r : Res ℕ (V L)} {au : ℕ → Signed ℕ (V L) → Bool}
attribute [local irreducible] Scene.c
theorem position_live (U : Pull S.c σ) (hx : x ∈ σ.procs) {s y} (hy : S.c.live x s = some y) :
    Mv.position x.party s = y.1 ∧ positionOf x s = y.1 := by
  refine ⟨(U.position x hx s _ _ (live_some hy).2).1, ?_⟩
  unfold Ctx.live at hy
  split at hy
  · simp only [positionOf, hy, Option.map_some, Option.getD_some]
  · cases hy
theorem toPosition_ok {s j l pay} (h : PayOk S σ' x' s l pay) (hk : payKind pay ≠ 1)
    (hp : ∀ st pf, pay ≠ .proof st pf) : FactOk S σ' x' (toPosition s j l pay) := by
  unfold toPosition
  split
  · rename_i e
    exact ⟨fun _ => ⟨e ▸ h, hk⟩, fun st pf e => absurd e (hp st pf)⟩
  · exact h
theorem mulSend_some {D : Digs ℕ (V L)} {c : Ctx Fq (V L) ℕ} {s st salts} (h : mulSend D c x s st salts = some r) : ∃ y pub ts ms,
    c.live x s = some y ∧ c.gate .none x s st 2 = some pub ∧ x.provedIn s st 2 = false ∧
    let pf : Proof ℕ (V L) := ⟨none, entries D c x s st salts y.1 pub, ts, ms⟩
    .proved s st 2 y.1 pf ∈ r.facts ∧ ∀ z ∈ r.facts, z = .used s st 2 pub ∨ z = .proved s st 2 y.1 pf ∨ z = .opened s st [] ∨
      z ∈ toAll s y.1 (fun k => .mulVec st (vecFor (c.colsOn .none s pub st y.1 (c.myPt x s)) (c.masksOn .none s pub st y.1 (c.myPt x s)) k)
        (salts.getD (k - 1) 0)) ∨ z ∈ toAll s y.1 fun _ => .proof st pf := by
  simp only [mulSend, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨y, hy, pub, hp, ⟨-, hv⟩, rfl⟩ := h
  refine ⟨y, pub, _, _, hy, hp, hv, List.mem_cons_of_mem _ List.mem_cons_self, fun z hz => ?_⟩
  simp only [List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · split at hz
    · exact .inr (.inr (.inl (List.mem_singleton.1 (List.mem_ite_nil_right.1 hz).2)))
    · exact .inr (.inr (.inr (List.mem_append.1 hz)))
variable (I : Inv S σ) (U : Pull S.c σ) (hx : x ∈ σ.procs)
  (hg : ∀ x ∈ σ.procs, ∃ x' ∈ σ'.procs, x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem) (e : x'.party = x.party)
  (hm : ∀ y ∈ x.mem, y ∈ x'.mem) (hr : ∀ y ∈ r.facts, y ∈ x'.mem)
include I U hx hg e hm hr
theorem dealing_ok {a : DealAct ℕ (V L)} (hb : Changed (.deal a : Async.Local ℕ (V L)))
    (hd : ∀ s b ks N, a = .deal s b ks N → ks = keys S.τ s b (positionOf x s)) (h : dealing S.dig S.c au x way a = some r) :
    ∀ y ∈ r.facts, FactOk S σ' x' y := by
  cases a
  case deal s b ks N =>
    simp only [dealing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨y, hy, prev, hp, ⟨-, hb⟩, rfl⟩ := h
    obtain ⟨e1, e2⟩ := position_live U hx hy
    have e3 : prev.length + 1 = b := by have := (Dealing.prevFor_spec hp).1; omega
    have hj := hm _ (live_some hy).2
    obtain rfl := hd _ _ _ _ rfl
    rw [e2] at hr ⊢
    rw [← e] at e1
    simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map] at hr ⊢
    refine ⟨⟨⟨e1 ▸ hr.1.2.1, y.2, e1 ▸ hj, fun l h1 h2 => e1 ▸ hr.2 l (List.mem_filter.2 ⟨h1, by simpa [e1] using h2⟩)⟩, trivial, trivial, trivial,
      fun _ h => absurd h List.not_mem_nil⟩, fun l hl => ?_⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
    simp only [FactOk, PayOk, e1, show (header S.dig S.c s y.1 prev N (keys S.τ s b y.1) y.2).b = b from e3]
    refine ⟨trivial, by simp [mkItem, header], h1, ?_, ⟨_, hj⟩, hr.1.1⟩
    have hb := Dealing.members_bounds h1
    simp only [rootOf, header, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [List.length_map, positions_length]; omega),
      positions_map_get _ (members_positions h1), Option.getD_some, if_pos (And.intro h1 (of_decide_eq_true h2)), e3]
  case answer s b j =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ⟨ks, H⟩, hH, pay, -, h⟩ := h
    split at h
    swap
    · cases h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨-, hn, -⟩, hs⟩, -⟩, rfl⟩ := h
    obtain ⟨e1, -⟩ := position_live U hx hy
    refine List.forall_mem_singleton.2 (toPosition_ok (fun lf hl _ => ?_) (by simp [payKind]) nofun)
    obtain ⟨l, h1, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h1
    have h2 : j ∈ s.members := of_decide_eq_true (Bool.and_eq_true_iff.1 h2).2
    refine ⟨Dealt.mono hg ?_, Nat.ne_of_gt (Dealing.members_bounds h2).1⟩
    obtain ⟨-, sh, k1, k2⟩ := I.facts x hx _ (Opening.dealtAt_mem hH)
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨-, -, rfl⟩ := U.one n n x x hn' hn' s _ _ _ _ k1 (live_some hy).2 (.inr rfl)
    exact ⟨x, hx, H, _, _, k2 l ((Dealing.memberSet_spec.1 hs).2 l h1) fun k => hn (e1 ▸ k ▸ h1),
      e1 ▸ List.mem_append_left _ (List.mem_map_of_mem h2)⟩
  case forward s b i l =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, H, hH, pay, hp, h⟩ := h
    split at h
    swap
    · cases h
    simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨lf, ⟨h1, h2⟩, -, rfl⟩ := h
    have n := (Turn.valid_names h2).2
    refine List.forall_mem_singleton.2 (toPosition_ok (fun k => (tested_dealt I U hx
      (b := .deal (.forward s b i l)) (H := H) ?_ ⟨n.1, n.2.2.1, n.2.2.2.1⟩ k).imp_left (Dealt.mono hg)) (by simp [payKind]) nofun)
    simp only [tested, hH, hp, Option.bind_some, h1, Option.map_some, Option.toList_some, List.mem_singleton]
  case rebuild s b i hs =>
    simp only [dealing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
    obtain ⟨y, hy, H, hH, q, -, -, h⟩ := h
    split at h <;> cases h
    · simp [FactOk]
    · exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_map.2 fun l _ =>
        toPosition_ok ⟨q, hr _ List.mem_cons_self⟩ (by simp [payKind]) nofun⟩
  case relay s b i l hs =>
    simp only [dealing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, -, H, -, q, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 (toPosition_ok trivial (by simp [payKind]) nofun)
  case help => exact hb.elim
  case helped => exact hb.elim
  case state => exact hb.elim
  case ask => exact hb.elim
  all_goals
    simp only [dealing, Option.bind_eq_some_iff] at h
    repeat' (first
      | (obtain rfl := Option.some.inj h)
      | (split at h)
      | (obtain ⟨_, _, h⟩ := h)
      | (cases h))
    all_goals simp [goodFacts, FactOk]
theorem act_ok {pid b} (hn : σ.running pid = some x) (hd : Drawn S σ (.loc pid b)) (h : act S.dig S.c .none au x way b = some r) :
    ∀ y ∈ r.facts, FactOk S σ' x' y := by
  by_cases hb : Changed b
  swap
  · intro y hy
    by_cases hh : ∃ s n i, b = .deal (.help s n i)
    · obtain ⟨s, n, i, rfl⟩ := hh
      obtain ⟨q, j, h1, h2⟩ := help_facts h
      obtain ⟨l, k, lf, rfl⟩ := h2 y hy
      exact toPosition_ok ⟨q, hm _ h1⟩ (by simp [payKind]) nofun
    have t := act_tame hb (fun s n i e => hh ⟨s, n, i, e⟩) h y hy
    cases y <;> try trivial
    · rename_i pay; cases pay <;> trivial
    · rename_i pay; cases pay <;> first | exact t.elim | exact ⟨fun _ => ⟨trivial, by simp [payKind]⟩, nofun⟩
    · exact ⟨t.2.2.2.1.imp fun _ k => hm _ (live_some k).2, .inl ⟨t.1, t.2.1, t.2.2.1⟩⟩
  rcases b with a | a | _ | _ | _ | _ | _ | _ <;> try exact hb.elim
  · exact dealing_ok I U hx hg e hm hr hb (fun s b ks N k => by subst k; exact hd x hn) h
  cases a <;> try exact hb.elim
  case mulSend s st salts =>
    obtain ⟨y, pub, ts, ms, hy, -, -, h1, h2⟩ := mulSend_some h
    obtain ⟨e1, e2⟩ := position_live U hx hy
    have hs (k) (hk : k ∈ s.positions) : salts.getD (k - 1) 0 = S.ς (s, st, y.1, k) := by
      rw [hd x hn, e2, List.getD_eq_getElem?_getD, positions_map_get _ hk]; rfl
    rw [← e] at e1
    intro z hz
    rcases h2 z hz with rfl | rfl | rfl | k | k
    · trivial
    · exact ⟨⟨_, hm _ (live_some hy).2⟩, .inr ⟨rfl, _, List.map_congr_left fun k hk => by rw [hs k hk]⟩⟩
    · trivial
    · have ok (l) (hl : l ∈ s.members) : PayOk S σ' x' s l (.mulVec st (vecFor (S.c.colsOn .none s pub st y.1 (S.c.myPt x s))
          (S.c.masksOn .none s pub st y.1 (S.c.myPt x s)) l) (salts.getD (l - 1) 0)) :=
        ⟨e1 ▸ hs l (members_positions hl), _, e1 ▸ hr _ h1, e1 ▸ positions_map_get _ (members_positions hl)⟩
      obtain ⟨l, hl, ⟨rfl, rfl⟩ | ⟨-, rfl⟩⟩ := Basic.mem_toAll k
      exacts [⟨fun _ => ⟨ok _ hl, by simp [payKind]⟩, nofun⟩, ok _ hl]
    · obtain ⟨l, hl, ⟨rfl, rfl⟩ | ⟨-, rfl⟩⟩ := Basic.mem_toAll k
      exacts [⟨fun _ => ⟨trivial, by simp [payKind]⟩, fun _ _ _ => .inl (U.position x hx s _ _ (live_some hy).2).2.2.2⟩, trivial]
  case mulKing s st js m =>
    simp only [act, mulKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, -, pub, -, zs, -, -, rfl⟩ := h
    simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    refine ⟨trivial, fun _ _ => trivial, fun z k => ?_⟩
    obtain ⟨l, hl, ⟨rfl, rfl⟩ | ⟨-, rfl⟩⟩ := Basic.mem_toAll k
    exacts [⟨fun _ => ⟨trivial, by simp [payKind]⟩, nofun⟩, trivial]
omit hx hg e hm hr
theorem take_ok (hx : x ∈ σ.procs) (e : x'.party = x.party) {q m} (hq : S.c.cor q = false ∨
    ∀ fr, m = .frame fr → ∀ st pf, fr.pay = .proof st pf → ∀ e ∈ pf.hashes, e.1 = []) : ∀ y ∈ S.c.take .none au x q m, FactOk S σ' x' y := by
  intro y hy
  cases m with
  | frame fr =>
    obtain ⟨⟨z, hz, -, hne⟩, h2, -⟩ := takeFrame_tests hy
    rcases takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl
    · trivial
    · refine ⟨fun k => absurd (k.trans (e ▸ (position_live U hx hz).1)) hne, fun st pf k => hq.imp (fun hq => ?_) fun hq => hq fr rfl st pf k⟩
      simp only [none_apply, Bool.false_or, decide_eq_true_eq] at h2
      simp [Ctx.honest, h2, hq]
  | give s j v => rw [(Output.takeGive_mem hy).1]; trivial
  | obj q' b => simp [Ctx.take] at hy
theorem proved_new {b s st run j pf} (h : act S.dig S.c .none au x way b = some r) (hy : .proved s st run j pf ∈ r.facts) :
    (∃ sh, S.c.live x s = some (j, sh)) ∧ x.provedIn s st run = false ∧ ∀ pf', .proved s st run j pf' ∈ r.facts → pf' = pf := by
  by_cases hb : Changed b
  swap
  · obtain ⟨rfl, -, -, h1, h2, h3⟩ := act_tame hb (by
      rintro s n i rfl
      obtain ⟨q, j, -, h2⟩ := help_facts h
      obtain ⟨l, k, lf, e⟩ := h2 _ hy
      unfold toPosition at e
      split at e <;> cases e) h _ hy
    exact ⟨h1, h2, h3⟩
  rcases b with a | a | _ | _ | _ | _ | _ | _ <;> try exact hb.elim
  · exfalso
    cases a <;> simp only [act, dealing, Option.bind_eq_some_iff] at h <;> try exact hb.elim
    all_goals
      repeat' (first
        | (obtain rfl := Option.some.inj h)
        | (split at h)
        | (obtain ⟨_, _, h⟩ := h)
        | (cases h))
      all_goals first | (simp [goodFacts] at hy; done) | (simp [toPosition] at hy; obtain ⟨_, -, hy⟩ := hy; split at hy <;> cases hy) | (simp only [List.mem_singleton, toPosition] at hy; split at hy <;> cases hy) |
        (obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h <;> (simp only [List.mem_singleton, toPosition] at hy; split at hy <;> cases hy))
  cases a <;> try exact hb.elim
  case mulSend s' st' salts =>
    obtain ⟨y, pub, ts, ms, h1, -, h2, -, h3⟩ := mulSend_some h
    have one {a b c d pf} (k : .proved a b c d pf ∈ r.facts) :
        Fact.proved a b c d pf = .proved s' st' 2 y.1 ⟨none, entries S.dig S.c x s' st' salts y.1 pub, ts, ms⟩ := by
      rcases h3 _ k with k | k | k | k | k
      exacts [(nomatch k), k, (nomatch k), absurd k Opening.proved_not_toAll, absurd k Opening.proved_not_toAll]
    cases one hy
    exact ⟨⟨y.2, h1⟩, h2, fun pf' k => by cases one k; rfl⟩
  case mulKing s' st' js m =>
    simp only [act, mulKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, -, pub, -, zs, -, -, rfl⟩ := h
    simp [Opening.proved_not_toAll] at hy
theorem inv_step {a} (hd : Drawn S σ a) (h : step S.dig S.c way a σ = some σ') (hc : S.p.Capped σ') : Inv S σ' := by
  have G := fun x => grows (x := x) h
  have up {n : ℕ} {x x'} (hx : σ.procs[n]? = some x) (hx' : σ'.procs[n]? = some x') : x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem := by
    obtain ⟨x'', k1, k2⟩ := later h hx
    rw [hx'] at k1
    cases k1
    exact ⟨k2.party, k2.mem⟩
  refine ⟨fun x' hx' y hy => ?_, fun s st run j pf pf' ⟨x₁, h1, m1⟩ ⟨x₂, h2, m2⟩ => ?_, hc⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx'
    rcases origin h hn hy with ⟨x, hx, k⟩ | ⟨x, fs, rfl, hx, hN, k, hf⟩
    · exact (I.facts x (List.mem_of_getElem? hx) y k).mono G (up hx hn).1 (up hx hn).2
    have h0 := (running_some.1 hx).1
    have hm := List.mem_of_getElem? h0
    cases a <;> try exact hN.elim
    · rw [hN] at k; rw [List.mem_singleton.1 k]; trivial
    · obtain ⟨r, h1, rfl⟩ := hN
      exact act_ok I U hm G (up h0 hn).1 (up h0 hn).2 hf hx hd h1 y k
    · obtain ⟨m, h1, rfl⟩ := hN
      exact take_ok I U hm (up h0 hn).1 (.inl (U.net m h1)) y k
    · obtain ⟨-, rfl⟩ := hN
      exact take_ok I U hm (up h0 hn).1 (.inr fun fr e => by subst e; exact hd) y k
  have new {x fs pf} (hN : New S.dig S.c way σ x fs a) (k : .proved s st run j pf ∈ fs) :
      ∃ b r, a = .loc (actor a) b ∧ act S.dig S.c .none (S.c.auth σ) x way b = some r ∧ fs = r.facts := by
    cases a <;> try exact hN.elim
    · rw [hN] at k; cases List.mem_singleton.1 k
    · exact ⟨_, _, rfl, hN.choose_spec⟩
    · obtain ⟨m, -, rfl⟩ := hN
      simpa [factKind] using take_kinds _ k
    · obtain ⟨-, rfl⟩ := hN
      simpa [factKind] using take_kinds _ k
  have clash {n : ℕ} {w x fs pf pf'} (hw : σ.procs[n]? = some w) (k : .proved s st run j pf ∈ w.mem) (hx : σ.running (actor a) = some x)
      (hN : New S.dig S.c way σ x fs a) (k' : .proved s st run j pf' ∈ fs) : False := by
    obtain ⟨b, r, -, h1, rfl⟩ := new hN k'
    obtain ⟨⟨sh, h2⟩, h3, -⟩ := proved_new I U h1 k'
    obtain ⟨⟨sh', h4⟩, -⟩ := I.facts w (List.mem_of_getElem? hw) _ k
    obtain ⟨rfl, -⟩ := U.one _ _ w x hw (running_some.1 hx).1 s _ _ _ _ h4 (live_some h2).2 (.inl rfl)
    rw [(running_some.1 hx).1] at hw
    cases hw
    exact Opening.not_proved h3 j pf k
  obtain ⟨n₁, e1⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨n₂, e2⟩ := List.mem_iff_getElem?.1 h2
  rcases origin h e1 m1 with ⟨w, hw, k⟩ | ⟨x, fs, rfl, hx, hN, k, -⟩ <;>
    rcases origin h e2 m2 with ⟨w', hw', k'⟩ | ⟨x', fs', rfl, hx', hN', k', -⟩
  · exact I.uniq s st run j pf pf' ⟨w, List.mem_of_getElem? hw, k⟩ ⟨w', List.mem_of_getElem? hw', k'⟩
  · exact (clash hw k hx' hN' k').elim
  · exact (clash hw' k' hx hN k).elim
  · rw [hx] at hx'
    cases hx'
    obtain ⟨b, r, e1, h1, rfl⟩ := new hN k
    obtain ⟨b', r', e2, h2, rfl⟩ := new hN' k'
    obtain rfl : b = b' := by rw [e1] at e2; injection e2
    rw [h1] at h2
    cases h2
    exact ((proved_new I U h1 k).2.2 _ k').symm
end Gyre.Async.Hashed.Lifts
