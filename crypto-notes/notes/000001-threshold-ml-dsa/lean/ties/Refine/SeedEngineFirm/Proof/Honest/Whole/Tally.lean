import Refine.SeedEngineFirm.Proof.Honest.Whole.Commit
/-! # The reveal passes -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngineFirm.Honest.Pair (InRound rank_mem stepOf entered)
open Slots (Claims)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x : ℕ → Member} {D : Desk} {r c : ℕ} {m : ℕ → Bytes}

/-- The reveal is the entry that the party holds. -/
theorem reveal_is (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {k} {x y : Member} {out} (E : Either k) (R : Member.Reached aes x) (n : x.now = .Working)
    (e : x.send aes k = .ok (.ok out, y)) (q : (revealIn x.plan (x.done + 1)).isSome) : ∃ p ∈ x.tally, Pair.tailOf x.plan (x.done + 1) x.me out = p.entry := by
  obtain ⟨-, ⟨r, R'⟩, -⟩ := safeFirm_holds W X aes A L x R
  unfold Member.send at e
  simp only [n, reduceCtorEq, false_and, if_false, if_true] at e
  split at e
  · cases halts_pure.1 e
  replace e := halts_map.1 e
  obtain ⟨a, e, f⟩ := e
  obtain rfl := Pair.ends_ok f
  obtain ⟨t, h, -⟩ := (Pair.round_sent W below A E (Safe.reached_good R) R' (not_not.1 ‹_›) n e).tail
  obtain ⟨p, hp, e, -⟩ := h.2.1 q
  exact ⟨p, hp, e⟩
theorem mapM_some {α β γ : Type} {f : γ → Option β} {e : α → γ} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f (e a) = some (g a)) → (l.map e).mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by rw [List.map_cons, List.mapM_cons, h a (by simp), mapM_some fun b hb => h b (by simp [hb])]; rfl
section
variable (F : FirmOk P) (each : ∀ j ∈ members (preparers P), Safe.Core (x j).toParty ∧ Pair.Logs (x j) ∧ (x j).plan = P ∧ (x j).me = j ∧
  (x j).done + 1 = r ∧ InRound (x j) D (m j))
include F each
theorem rank_holder {v} (hv : v ∈ ranks P) :
    holder P v ∈ members (preparers P) ∧ ((listed (preparers P)).map m)[v]! = m (holder P v) ∧ rank (x (holder P v)) = v := by
  obtain ⟨a, b⟩ := Pair.map_at F m hv
  have mem : holder P v ∈ members (preparers P) := listed_toFinset _ ▸ List.mem_toFinset.2 b
  obtain ⟨C, -, p, me, -⟩ := each _ mem
  have := rank_mem C
  rw [p, me] at this
  exact ⟨mem, a, Relay.holder_inj this.1 hv this.2⟩
/-- The coordinator finds all messages well formed. -/
theorem desk_round (n : D.next = some r) {b : Bytes} (lb : b.length = appended P r) : ∃ u, let M := (listed (preparers P)).map m
    ∃ o, let a := Desk.ending P r M (entered { D with more := u }); answer P D M b = (a.1, { a.2 with next := o }) := by
  obtain ⟨j0, h0⟩ := someone F
  obtain ⟨-, -, p0, -, d0, I0⟩ := each j0 h0
  have hr : r ≤ rounds P := d0 ▸ p0 ▸ I0.round
  obtain ⟨u, eu, lu⟩ : ∃ u, answer P D ((listed (preparers P)).map m) b = coordinateFirm P { D with more := u } ((listed (preparers P)).map m) ∧
      (0 < appended P r → appended P r = u.length) := by
    unfold answer
    split
    · exact ⟨D.more, rfl, fun q => by simp [← lb, ‹b = []›] at q⟩
    · exact ⟨b, if_neg (by simp [n, lb, ‹¬ b = []›]), fun _ => lb.symm⟩
  have rk := fun v => rank_holder (v := v) F each
  refine ⟨u, ?_⟩
  dsimp only
  generalize hM : (listed (preparers P)).map m = M at eu rk ⊢
  obtain ⟨l, el⟩ := Pair.entered_eq { D with more := u }
  have st : coordinateFirm P { D with more := u } M = ((stepOf P { D with more := u } M r).1, { (stepOf P { D with more := u } M r).2 with
      next := if (stepOf P { D with more := u } M r).1.toBool ∧ (stepOf P { D with more := u } M r).2.passed ≠ some false then
        some (if r = 0 ∧ D.commits = [] then 0 else r + 1) else none }) := by
    simp only [coordinateFirm, n]
    rw [if_neg (by rw [← hM, List.length_map, Pair.ranks_length F]; omega)]
    rfl
  rw [eu, st, stepOf, if_neg (by omega), if_pos hr, Desk.round_eq, if_neg (by rw [el]; exact fun q => q.2 (lu q.1)), Desk.naming_good fun v hv => ?_,
    Desk.naming_good fun v hv => ?_]
  · exact ⟨_, rfl⟩
  all_goals obtain ⟨mem, eM, er⟩ := rk v hv; obtain ⟨C, G, p, me, d, I⟩ := each _ mem
  · rintro ⟨i, hi, q, z⟩
    rw [Desk.partAt, eM] at z
    have := I.reads i
    rw [p, me, d] at this
    exact (this hi (Desk.mem_sendersAt.1 q).2).2 z
  · rw [Desk.Missized, eM, I.length, p, me, d]
    exact not_not.2 rfl
/-- The coordinator answers reveals that open their commits and cancel. -/
theorem desk_passes (n : D.next = some r) (e : revealIn P r = some c) {b : Bytes} (lb : b.length = appended P r)
    {s : ℕ → List Vec} (opens : ∀ j ∈ members (preparers P), entryOf (ringsOf P c) (Pair.tailOf P r j (m j)) = some (s j))
    (zero : Cancel (ringsOf P c) ((listed (preparers P)).map s)) : ∃ replies D', answer P D ((listed (preparers P)).map m) b = (.ok replies, D') ∧
      D'.passed = some true ∧ ∃ l, D'.views = l ++ [D'.g] := by
  obtain ⟨u, o, eu⟩ := desk_round F each n lb
  have r2 := (Desk.revealIn_some F e).2
  have rk := fun v => rank_holder (v := v) F each
  dsimp only at eu
  generalize (listed (preparers P)).map m = M at eu rk ⊢
  obtain ⟨l, el⟩ := Pair.entered_eq { D with more := u }
  have tl v (hv : v ∈ ranks P) : (Desk.tailsOf P r M)[v]! = Pair.tailOf P r (holder P v) (m (holder P v)) := (rk v hv).2.1 ▸ Pair.tails_at hv
  rw [eu, Desk.ending, e, Option.elim_some, Desk.listed, Desk.naming_good fun v hv => ?_]
  · refine ⟨_, _, rfl, congrArg some (decide_eq_true ⟨_, ?_, zero⟩), _, rfl⟩
    rw [show Desk.tailsOf P r M = (listed (preparers P)).map fun j => Pair.tailOf P r j (m j) from List.ext_getElem (by simp [Desk.tailsOf, Pair.ranks_length F])
      fun i a b => by
        have hv := (Pair.mem_ranks F).2 (by simpa using b)
        rw [← bang a, tl i hv, List.getElem_map, Pair.holder_eq F (by simpa using b)], Option.mem_def]
    exact mapM_some fun j hj => opens j (listed_toFinset _ ▸ List.mem_toFinset.2 hj)
  obtain ⟨mem, eM, er⟩ := rk v hv
  obtain ⟨C, G, p, me, d, I⟩ := each _ mem
  obtain ⟨⟨-, f, g⟩, -⟩ := I.reveal c (by rw [p, d]; exact e)
  rw [er, p, me, d] at f
  rw [p, me, d] at g
  simp only [tl v hv, Desk.after, r2.2, Option.isSome_none, Bool.false_eq_true, if_false, el, Desk.labelOf,
    show Pair.seen { D with more := u } = _ from I.even.2.2, G.2.1, f, show r - 2 = (x (holder P v)).done - 1 by omega]
  exact not_or.2 ⟨not_not.2 rfl, g⟩
end
/-- A level that fails has a coin that is a node. -/
theorem node_of {x v : Member} {a u} (F : FirmOk x.plan) (R : Acts a x) (p : v.plan = x.plan) (hu : u ∈ x.works) (f : Fails v r u) : NodeIn x.plan v.views[r]! r := by
  obtain ⟨⟨s, -, S⟩, -⟩ := R.firm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨-, -, a1, a2, held⟩ := (List.forall₂_iff_get.1 S.works).2 i (S.works.length_eq ▸ hi) hi
  obtain ⟨R, T', _, C, pt, slot, mk, B⟩ := ring_at F (z := (_, _)) ⟨a1, a2⟩
  obtain ⟨τ, e⟩ := B.held _ _ _ held
  obtain ⟨f1, f2, f3⟩ := f
  simp only [List.get_eq_getElem] at e B a1 a2
  rw [p] at f1 f2 f3
  rw [e, ((B.spread _ rfl _).2 τ).2.2, Slots.fold, Option.map_map] at f3
  obtain ⟨y, ey, q⟩ := Option.map_eq_some_iff.1 f3
  refine ⟨_, a1, _, bang_mem (by simpa [ringsOf] using a2), f1, (Nat.sub_le_iff_le_add'.1 f2 :), (B.inRing _).2 ⟨y, ey, ?_⟩⟩
  by_contra n
  simp only [Function.comp, if_neg n] at q
  cases q

theorem tally_passes : TallyPasses := by
  intro W X aes A L P setup seed k T x D m r c b U O E S h hd e sound lb
  have K : Keys k P := ⟨⟨_, _, O⟩, E⟩
  obtain ⟨C, B, h⟩ := stands W A L h K
  have F := C.firm
  obtain ⟨j0, h0⟩ := someone F
  obtain ⟨hc, r2, -⟩ := Desk.revealIn_some F e
  have ec : commitIn P (r - 1) = some c := by rwa [revealIn, if_neg (by omega)] at e
  obtain ⟨d, n, u, s, done, h⟩ := h.resolve_left fun ⟨_, J⟩ => by
    have := (((C.good h0).2 (now_eq (J j0 h0) nofun).1).1 (now_eq (J j0 h0) nofun).2).2.2.1
    have := hd j0 h0
    omega
  obtain rfl : r = d + 1 := by rw [← hd j0 h0, done j0 h0]
  have ev := (Safe.commit_some ec).2
  obtain ⟨z, Sd⟩ := h.resolve_left fun q => by have := (Safe.tally_ok F hc).rounds.2; omega
  have M j hj := mid (j := j) s Sd hj
  obtain ⟨v, opens, zero⟩ := committed W A L F S K (c := c) (fun i hi => by
    obtain ⟨R, T', _, C, pt, slot, mk, B⟩ := ring_at F (z := (c, i)) ⟨hc, hi⟩
    exact (B.inRing _).2 (((B.inRing _).1 (sound i hi)).imp_right (·.1))) s .refl hc ev fun i hi => by
    obtain ⟨R, T', _, C', pt, slot, mk, B⟩ := ring_at F (z := (c, i)) ⟨hc, hi⟩
    refine (B.inRing _).2 (gapOn_congr ((B.inRing _).1 (sound i hi)).2.2 fun j hj => ?_)
    refine Eq.trans ?_ (gapOn_weights (((congrArg _ (M j hj).post.same.2.1).trans (M j hj).pre.weights)))
    simp only [Member.gap, gapOn, (C.each j hj).2.1]
  have I j (hj : j ∈ members U) : (x j).On (k j) ∧ InRound (x j) D (m j) ∧ ∃ a, Acts a (x j) := by
    obtain ⟨R, -, fit, p⟩ := inv W A L (E j hj) (B j hj)
    refine ⟨fit, ?_, (safeFirm_holds W X aes A L _ R).2.1⟩
    cases p with
    | commit _ _ _ q => cases q.1 _ n
    | reveal _ _ q => cases q.1 _ n
    | round q => exact q
    | lock _ _ _ _ q => have := (M j hj).sent; rw [this.1, this.2.1] at q; omega
  obtain ⟨replies, D', a, p, l, el⟩ := desk_passes (x := x) F (fun j hj => let ⟨_, i, _, a⟩ := I j hj
    ⟨(C.good hj).1, Pair.logs_of a, (C.each j hj).2.1, (C.each j hj).2.2, hd j hj, i⟩) n e lb (s := v) (fun j hj => by
      obtain ⟨a1, a2, a3⟩ := (M j hj).start
      obtain ⟨q, hq, t⟩ := reveal_is W A L (E j hj) (s.common.each j hj).1 (Sd.all.state j hj).2.2.1 (Sd.each j hj).1 (by rw [a1, a3, e]; rfl)
      obtain ⟨q', hq', o⟩ := opens j hj
      rw [a1, a2, a3] at t
      rwa [t, Option.mem_unique hq hq']) zero
  refine ⟨replies, D', a, p, fun na j hj y ey => ?_⟩
  obtain ⟨fit, i, _, ac⟩ := I j hj
  obtain ⟨-, pl, me⟩ := C.each j hj
  have now : (x j).now = .Working := by
    have := i.phase
    rw [if_neg fun q => na (pl ▸ q.2)] at this
    simp [Member.now, this.1, this.2]
  have at' := rank_at (m := m) (C.good hj).1 pl me
  have a' : answer (x j).plan D ((listed (preparers P)).map m) b = (.ok replies, D') := by rwa [pl]
  obtain ⟨-, vw, ps⟩ := ((partyFollows W X aes A L _ _ _ _ _ _ _ _ (E j hj) (B j hj) at' a').1 y ey).2 now
  have rv : c ∈ revealIn (x j).plan ((x j).done + 1) := by rw [pl, hd j hj]; exact e
  have ps := (ps c rv).trans p
  obtain ⟨r1, r3, -⟩ := reply_reads (C.good hj).1 i at' a'
  obtain ⟨w, t, ⟨q1, q2⟩, q | ⟨-, ⟨f, l'⟩, q3, q4⟩⟩ := take_is (C.good hj).1.1 now ey fit i.phase.1 r1 fun i hi => by obtain ⟨_, -, q⟩ := r3 i hi; rw [q]; nofun
  · exact absurd (q1 ▸ ps) (q.2 c rv)
  refine ⟨ps, ?_⟩
  cases f
  swap
  · exact .inl (congrArg (·.1) ((if_pos rfl).mp q4))
  obtain ⟨a, ha, f⟩ := (if_neg Bool.false_ne_true).mp (fold_is q3)
  have := node_of (C.good hj).1.1 ac t.same.1.1 (t.same.2.1 ▸ ha) f
  rw [pl, hd j hj] at this
  refine .inr (cast (congrArg (NodeIn P · _) ?_) this)
  have g := t.same.2.2.2.2
  have len := (Pair.logs_of ac).1
  rw [g, getElem!_pos _ _ (by simp [len, hd j hj]), List.getElem_append_right (by rw [len, hd j hj])]
  simpa using (List.append_inj' (g.symm.trans (q2.symm.trans (vw.trans el))) rfl).2

end Refine.SeedEngineFirm.Honest.Whole
