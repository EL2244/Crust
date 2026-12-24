import Gyre.Async.Proof.Digests.Move
import Gyre.Async.Proof.Model.BasicInv
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename
open Classical Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def KeysOk (q : P) : Fact P A → Prop
  | .dealt s ks _ => ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1
  | .good s i _ k _ => Mv.position q s = i ∨ k.length = s.f + 1
  | _ => True

theorem position_of_joined {c : Ctx K A P} {x : Proc P A} (hL : Loc c x) {s : Sid P A} {j : ℕ} {sh : Share A}
    (h : .joined s j sh ∈ x.mem) : Mv.position x.party s = j := by
  obtain ⟨h1, -⟩ := hL.1 _ h
  simp [Mv.position, h1]

theorem pass_length {c : Ctx K A P} {s : Sid P A} {i : ℕ} {H : Header P A} {l : ℕ} {k it : List A}
    (h : c.pass s i H l k it = true) : k.length = s.f + 1 := by
  simp only [Ctx.pass, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2.2.2.1

theorem act_keysOk {c : Ctx K A P} {au : P → Signed P A → Bool} {x : Proc P A} (hL : Loc c x) {b : Local P A}
    {r : Res P A} (h : c.act Faults.none au x b = some r) : ∀ y ∈ r.facts, KeysOk x.party y := by
  intro y hy
  have hk := act_kinds h y hy
  cases y with
  | dealt s ks H =>
    cases b with
    | deal a =>
      cases a with
      | deal s0 b0 keys0 N =>
        simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at h
        obtain ⟨z, hz, prev, hprev, h⟩ := h
        obtain ⟨hc, rfl⟩ := ite_some h
        simp only [List.cons_append, List.mem_cons, Fact.dealt.injEq, reduceCtorEq, List.nil_append, List.mem_map,
          and_false, exists_false, or_false] at hy
        obtain ⟨rfl, rfl, -⟩ := hy
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        exact ⟨hc.1.1.1.2, hc.1.1.2⟩
      | _ => simp [factKind, actKinds, dealKinds] at hk
    | out a => cases a <;> simp [factKind, actKinds, outKinds] at hk
    | _ => simp [factKind, actKinds, calcKinds] at hk
  | good s i H k it =>
    cases b with
    | deal a =>
      cases a with
      | deal s0 b0 keys0 N =>
        simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at h
        obtain ⟨z, hz, prev, hprev, h⟩ := h
        obtain ⟨hc, rfl⟩ := ite_some h
        simp only [List.cons_append, List.mem_cons, Fact.good.injEq, reduceCtorEq, List.nil_append, List.mem_map,
          and_false, exists_false, or_false, false_or] at hy
        obtain ⟨rfl, rfl, -, -, -⟩ := hy
        exact .inl (position_of_joined hL (live_some hz).2)
      | good s0 i0 H0 =>
        simp only [Ctx.act, Ctx.actDealing, Ctx.actGood, Option.bind_eq_some_iff] at h
        obtain ⟨z, hz, pay, hpay, h⟩ := h
        cases pay with
        | deal H' key item =>
          simp only at h
          obtain ⟨hc, rfl⟩ := ite_some h
          simp only [Ctx.goodFacts, List.mem_cons, Fact.good.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hy
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hy
          simp only [Bool.and_eq_true, Ctx.passLoose_none] at hc
          exact .inr (pass_length hc.2)
        | _ => cases h
      | _ => simp [factKind, actKinds, dealKinds] at hk
    | out a => cases a <;> simp [factKind, actKinds, outKinds] at hk
    | _ => simp [factKind, actKinds, calcKinds] at hk
  | _ => trivial

theorem take_keysOk {c : Ctx K A P} {au : P → Signed P A → Bool} {x : Proc P A} {q : P} {m : Msg P A} :
    ∀ y ∈ c.take Faults.none au x q m, KeysOk x.party y := by
  intro y hy
  have := take_kinds y hy
  cases y <;> first | trivial | simp [factKind] at this

theorem keysOk_reach (c : Ctx K A P) : ∀ σ, c.Reachable Faults.none σ →
    ∀ x ∈ σ.procs, ∀ y ∈ x.mem, KeysOk x.party y := by
  have key : ∀ σ, c.Reachable Faults.none σ → ∀ (a : ℕ) (x : Proc P A), σ.procs[a]? = some x →
      ∀ y ∈ x.mem, KeysOk x.party y := by
    refine reach_induct_with c Faults.none (I := fun σ => ∀ x ∈ σ.procs, Loc c x) (loc_reach c)
      (fun a x hx => by simp [State.init] at hx) ?_
    intro s s' act _ hL _ ih hs a x' hx' y hy
    cases hn : s.procs[a]? with
    | none => rw [(step_new hs hn hx').2.2.1] at hy; cases hy
    | some x =>
      have hLx := hL x (List.mem_of_getElem? hn)
      rcases step_row hs hn hx' with rfl | ⟨_, _, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
      · exact ih a _ hn y hy
      · exact ih a x hn y hy
      · rcases List.mem_append.1 hy with hy | hy
        · cases act with
          | approve a0 t => obtain ⟨-, -, rfl⟩ := hA; simp only [List.mem_singleton] at hy; subst hy; trivial
          | loc a0 b => obtain ⟨-, r, hr, rfl⟩ := hA; exact act_keysOk hLx hr y hy
          | arrive a0 idx => obtain ⟨-, m, -, -, rfl⟩ := hA; exact take_keysOk (x := x) y hy
          | inject a0 q m => obtain ⟨-, -, rfl⟩ := hA; exact take_keysOk (x := x) y hy
          | _ => cases hA
        · exact ih a x hn y hy
      · exact ih a x hn y hy
  intro σ hσ x hx
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  exact key σ hσ a x ha

theorem here_of_reach' {m : Mv K A P} (hok : ∀ s, m.c.committeeOk s.committee = true → m.ok s) {σ : State P A}
    (hr : m.c.Reachable Faults.none σ) {x : Proc P A} (hx : x ∈ σ.procs) : Here m x := by
  have hL := loc_reach m.c σ hr x hx
  have hK := keysOk_reach m.c σ hr x hx
  have hc := proc_honest m.c Faults.none hr hx
  have jf : ∀ s y, x.joinedAt s = some y → FactOk m.c x (.joined s y.1 y.2) := fun s y h => hL.1 _ (joinedAt_some h)
  refine ⟨fun s y h => position_of_joined hL (joinedAt_some h), fun s y h => ?_, fun s y h => ?_, fun s y h => ?_,
    fun s ks H h => ?_,
    fun s i H k it h => hK _ h⟩
  · obtain ⟨h1, -⟩ := jf s y h
    simp [Ctx.honest, party_positionIn h1, hc]
  · obtain ⟨-, -, h3, -⟩ := jf s y h
    exact hok s (hL.1 _ h3)
  · obtain ⟨h1, h2, h3, -, h5, -⟩ := jf s y h
    refine ⟨hL.1 _ h3, ?_, ?_⟩
    · simp only [Ctx.openOk, none_apply, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h5
      exact h5.1.2
    · have hp := party_positionIn h1
      simp only [Sid.party, Committee.party] at hp
      split at hp
      · cases hp
      · have := (List.getElem?_eq_some_iff.1 hp).1
        simp only [Sid.members, Sid.positions, Sid.n, Committee.n, List.mem_filter, List.mem_range'_1, h2, Option.isSome_some,
          and_true]
        omega
  · obtain ⟨j, sh, hj⟩ := hL.1 _ h
    refine ⟨?_, hK _ h⟩
    cases hj' : x.joinedAt s with
    | some _ => rfl
    | none =>
      simp only [Proc.joinedAt, List.findSome?_eq_none_iff] at hj'
      have := hj' _ hj
      simp at this
end Gyre.Async.Rename
