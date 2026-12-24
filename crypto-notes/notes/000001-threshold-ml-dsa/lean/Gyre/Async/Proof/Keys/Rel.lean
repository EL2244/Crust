import Gyre.Async.Proof.Keys.RelAhead
open Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Tell Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {H : Bytes → Common.Out}
variable {σ σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

section
attribute [local irreducible] Setup.ahead Setup.move Setup.play
theorem answer_act (p : Game.Setup L) (u τ τ' υ ς π b) (m : Rec L) : p.answer u H τ τ' υ ς π (.old (.act b)) m =
    (p.ahead u H τ τ' υ ς π m b).bind fun m => .ret
      ((p.move τ (p.open ς) (p.play u H τ τ' υ π m) b m.σ).map fun σ' => (p.hide σ', []),
      { m with σ := (p.move τ (p.open ς) (p.play u H τ τ' υ π m) b m.σ).getD m.σ }) := rfl
theorem realH_act (b : Act ℕ (V L)) (σ : State ℕ (V L)) : realH E ω (.old (.act b)) σ =
    ((E.go ω b σ).map fun σ' => (E.p.hide σ', E.p.bared ω.τ σ'), (E.go ω b σ).getD σ) := rfl
end

theorem call_twin (h : OnRun E ω ω' σ σf msf Δ) (hf : Follows E ω ω' σ ms m g) (hs : m.σ = (E.move ω Δ).state σ)
    (x : Call₂ (V L)) (h' : OnRun E ω ω' (realH E ω x σ).2 σf msf Δ) (hx : ¬ Hid E ω x) (hm : ∀ y, y ∈ ms ↔ y ∈ pairs E σ)
    (hm' : ∀ y, y ∈ ms ++ (pairs E (realH E ω x σ).2).filter (· ∉ ms) ↔ y ∈ pairs E (realH E ω x σ).2)
    (hp : ms ++ (pairs E (realH E ω x σ).2).filter (· ∉ ms) <+: msf) (hN : msf.length ≤ E.p.NC) :
    (simH E ω' x (m, g)).1 = (realH E ω x σ).1 ∧ (simH E ω' x (m, g)).2.1.σ = (E.move ω Δ).state (realH E ω x σ).2 ∧
      Follows E ω ω' (realH E ω x σ).2 (ms ++ (pairs E (realH E ω x σ).2).filter (· ∉ ms))
        (simH E ω' x (m, g)).2.1 (simH E ω' x (m, g)).2.2 := by
  have hf' : Follows E ω ω' σ (ms ++ (pairs E σ).filter (· ∉ ms)) m g := by rwa [no_more hm fun _ k => k]
  rcases x with (y | ⟨s, b, i, l, j, y⟩ | y | b) | y | ⟨y, v⟩
  · have e : ω'.τ y = ω.τ y := h.link.rest y fun s b i l u hq e => hx (by subst e; exact ⟨hq, rfl⟩)
    cases y <;> first | exact ⟨e, hs, hf'⟩ | exact ⟨rfl, hs, hf'⟩
  · exact ⟨(decide_eq_false hx).symm, hs, hf'⟩
  · exact ⟨congrFun h.link.hash y, hs, hf'⟩
  · rw [realH_act] at h' hm' hp ⊢
    dsimp only at h' hm' hp ⊢
    obtain ⟨a1, a2, a3⟩ := ahead_follows h rfl h' hf hs hm hp hN m
    have a4 := move_twin h b h' a3 hm'
    have a5 := h'.now.bared h'.fit
    have a6 := hide_state h'
    simp only [simH, answer_act]
    rw [evalQ_bind _ a1 _ _ m, evalQ_ret]
    generalize evalQ (plain E ω') m (E.p.ahead E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.ς ω'.π m b) g = z at a2 a3 a4 ⊢
    dsimp only
    unfold Env.goSim at a4
    rw [a2, hs, a4]
    refine ⟨?_, ?_, ⟨a3.idle, a3.pre, a3.unpre, a3.fin, a3.unfin, a3.sent, a3.msgs, a3.keys, a3.known, a3.count, a3.com⟩⟩
    · cases hv : E.go ω b σ with
      | none => rfl
      | some σ₁ =>
        rw [hv, Option.getD_some] at a5 a6
        simp only [Option.map_some, a6, a5]
    · cases E.go ω b σ <;> rfl
  · exact ⟨congrFun h.link.kept.1 y, hs, hf'⟩
  · exact ⟨(if_neg hx).symm, hs, hf'⟩

theorem rel_all (hE : E.Fit) (_hp : Plain a) (hF : Fine E ω a n) (hL : Linked E ω ω' (realAt E ω a n).st (made E ω a n) Δ) :
    ∀ j ≤ n, Rel E ω ω' Δ a j := by
  have on : ∀ j ≤ n, OnRun E ω ω' (realAt E ω a j).st (realAt E ω a n).st (made E ω a n) Δ := fun j hj =>
    ⟨hE, inside hE j, inside hE n, below hj, hF.luck, hL⟩
  obtain ⟨-, hN, -, hpre⟩ := made_spec (ω := ω) (a := a) hE n
  intro j
  induction j with
  | zero =>
    exact fun _ => ⟨rfl, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ ⟨_, _, _, k, _⟩ => (nomatch k), fun _ k => (k rfl).elim,
      fun _ _ _ _ ⟨_, k, _⟩ => (nomatch k), fun _ k => (k rfl).elim, rfl, fun _ _ k => (nomatch k),
      ⟨rfl, List.nodup_nil, fun _ => ⟨fun k => (nomatch k), fun ⟨_, _, ⟨_, k, _⟩, _⟩ => nomatch k⟩⟩, fun _ k => (nomatch k),
      ⟨rfl, rfl, fun _ _ => ⟨fun k => (nomatch k), fun k => nomatch k⟩⟩, fun _ _ _ _ _ k => nomatch k⟩
  | succ j ih =>
    intro hj
    obtain ⟨r1, r2, r3⟩ := ih (by omega)
    have hB := on j (by omega)
    have hB' := on (j + 1) hj
    have hc := hF.clean j (by omega)
    have hm := (made_spec (ω := ω) (a := a) hE j).2.2.1
    have hm' := (made_spec (ω := ω) (a := a) hE (j + 1)).2.2.1
    have hp := hpre (j + 1) hj
    have e0 : made E ω a (j + 1) = made E ω a j ++ (pairs E (realAt E ω a (j + 1)).st).filter (· ∉ made E ω a j) := rfl
    have e1 : realAt E ω a (j + 1) = (realAt E ω a j).next (realH E ω) := stage_succ _ _ _ j
    have e2 : simAt E ω' a (j + 1) = (simAt E ω' a j).next (simH E ω') := stage_succ _ _ _ j
    suffices k : ((simAt E ω' a j).next (simH E ω')).prog = ((realAt E ω a j).next (realH E ω)).prog ∧
        ((simAt E ω' a j).next (simH E ω')).st.1.σ = (E.move ω Δ).state ((realAt E ω a j).next (realH E ω)).st ∧
        Follows E ω ω' ((realAt E ω a j).next (realH E ω)).st
          (made E ω a j ++ (pairs E ((realAt E ω a j).next (realH E ω)).st).filter (· ∉ made E ω a j))
          ((simAt E ω' a j).next (simH E ω')).st.1 ((simAt E ω' a j).next (simH E ω')).st.2 from
      ⟨by rw [e1, e2]; exact k.1, by rw [e1, e2]; exact k.2.1, by rw [e0, e1, e2]; exact k.2.2⟩
    rw [e0] at hm' hp
    rw [e1] at hB' hm' hp
    generalize made E ω a j = ms at r3 hm hm' hp ⊢
    generalize realAt E ω a j = u at r1 r2 r3 hB hB' hc hm hm' hp ⊢
    generalize simAt E ω' a j = v at r1 r2 r3 ⊢
    obtain ⟨pu, su⟩ := u
    obtain ⟨pv, m, g⟩ := v
    dsimp only at r1 r2 r3 hB hm
    subst r1
    have r4 : Follows E ω ω' su (ms ++ (pairs E su).filter (· ∉ ms)) m g := by rwa [no_more hm fun _ k => k]
    cases pv with
    | ret f => exact ⟨rfl, r2, r4⟩
    | coin k q => exact ⟨rfl, r2, r4⟩
    | ask x k =>
      obtain ⟨u1, u2, u3⟩ := call_twin hB r3 r2 x hB' (hc x rfl) hm hm' hp hN
      exact ⟨congrArg k u1, u2, u3⟩

theorem verify_pure (H : Bytes → Common.Out) (k : Key) (f : Forgery) :
    ∃ b, (Arith.verify (fun x => pure (H x)) k.rho k.A k.t f : Coin.P Bool) = pure b := ⟨_, rfl⟩
attribute [local irreducible] Arith.verify in
theorem forged_iff (H : Bytes → Common.Out) (f : Forgery) : ∀ ks : List (Key × List Bytes),
    ∃ b, forged (fun x => pure (H x)) ks f = pure b ∧ (b = true ↔ ∃ y ∈ ks,
      ((Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f : Coin.P Bool) = pure true ∧ hints f.h ≤ 55) ∧ f.msg ∉ y.2)
  | [] => ⟨false, rfl, by simp⟩
  | y :: ks => by
    obtain ⟨b, e, hb⟩ := forged_iff H f ks
    obtain ⟨c, ec⟩ := verify_pure H y.1 f
    refine ⟨c && decide (hints f.h ≤ 55) && decide (f.msg ∉ y.2) || b, ?_, ?_⟩
    · unfold forged at e ⊢
      rw [List.foldr_cons, e, ec]
      rfl
    · have : (pure c : Coin.P Bool) = pure true ↔ c = true := ⟨Coin.Prog.ret.inj, fun k => k ▸ rfl⟩
      simp only [List.mem_cons, exists_eq_or_imp, ec, this, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hb]

theorem carry {test : Test} (ht : Allowed test) (hE : E.Fit) (hL : Linked E ω ω' (realAt E ω a n).st (made E ω a n) Δ)
    (hR : Rel E ω ω' Δ a n) (h : RealWin E ω a test n) : SimWin E ω' a test n := by
  obtain ⟨f, h1, hn, h2⟩ := h
  refine ⟨f, hR.prog.trans h1, ?_⟩
  unfold Passes at h2 ⊢
  rw [hL.hash]
  rcases ht with rfl | ⟨D, rfl⟩
  · have on : OnRun E ω ω' (realAt E ω a n).st (realAt E ω a n).st (made E ω a n) Δ :=
      ⟨hE, inside hE n, inside hE n, Below.refl _, hn, hL⟩
    obtain ⟨b, e, hb⟩ := forged_iff ω.H f (E.p.keysIn E.u (E.c ω) (realAt E ω a n).st)
    obtain ⟨y, hy, hv, hout⟩ := hb.1 (Coin.Prog.ret.inj (e.symm.trans h2))
    obtain ⟨s, pub, k, e1, e2⟩ := keysIn_true on hy
    obtain ⟨b', e', hb'⟩ := forged_iff ω.H f ((simAt E ω' a n).st.2.order.map fun κ => (keyOf E ω' κ, (simAt E ω' a n).st.2.msgs κ))
    rw [e', hb'.2 ⟨_, List.mem_map_of_mem ((hR.follows.keys.2.2 _).2 ⟨s, pub, k, rfl⟩), e1 ▸ hv, fun z => ?_⟩]
    obtain ⟨s', j, msg, k1, k2, k3, k4⟩ := hR.follows.msgs _ _ z
    exact hout (k4 ▸ e2 s' j msg k1 k3 k2)
  · exact h2
end Gyre.Async.Coupling
