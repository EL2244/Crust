import Sponge.FullFace
import Sponge.FullLow
import Sponge.Main
/-! The functions of the program in which ML-KEM asks oracles. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {D : Data} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {k : Nat} {g : Nat → Nat → Nat → Nat → Processor.K Unit}
theorem walks5 (h : D.Ok vec S) (hF : D.FullOk vec S) (hK : D.PermOk S.core k) {c : Call} (hT : c.T = D.T) (hI : c.I = D.imageOn k) {s0 : State} {ins}
    (hR : c.Ready s0 ins) (O : Oracle) {N F : Next} (hN : Covers c N) (hC : Calls c N F (D.failed c.P.code))
    (hH : ∀ f a d j i, D.hook f = some (a, d, j) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee5 vec S)) d j vs s = some r →
      Runs c N F s0.mem i (fun _ => hookLeakIn (D.spongeOn S k) d c.P.code a) true vs fp s r.1 r.2.1 none r.2.2)
    (hA : ∀ q i, D.shaFn vec = some q → D.tbl ks = some i → ∀ d vs fp s t b s', vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O (D.callee5 vec S)) d q fp s = some (t, b, s') →
      Runs c N F s0.mem i (fun _ => g c.P.code) false vs fp s t b (some (q.res.val s')) s') :
    ∀ d f q i vs fp s t b s', D.callee5 vec S f = some (.proc q) → D.tbl f = some i → vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O (D.callee5 vec S)) d q fp s = some (t, b, s') →
      Runs c N F s0.mem i (leaks c.T c.P.code (D.frags5 vec S) (D.outs5 S k g c.P) d f) false vs fp s t b (some (q.res.val s')) s' := by
  have two : Two c.T := hT ▸ h.two
  have nr : Near D k c.I := hI ▸ near_on
  have nk : ∀ {f x}, D.callee5 vec S f = some x → (∀ q, x ≠ .proc q) → f ≠ ks := fun e n z => by
    subst z
    simp only [Data.callee5, if_true, Option.map_eq_some_iff] at e
    obtain ⟨q, -, rfl⟩ := e
    exact n q rfl
  refine walksOn c N F O _ D.tbl _ _ s0 ins hR (nr.1 ▸ unpack_lt _) two.ok hN (fun f q e5 => ?_) (fun f j e5 => ?_) fun f d j e5 => ?_
  · rcases callee5_proc e5 with ⟨rfl, z⟩ | ⟨rfl, -⟩ | ⟨n5, lk, e⟩
    · refine .inr ⟨if_pos rfl, fun i hi d vs fp s t b s' x y w => ?_⟩
      have : D.outs5 S k g c.P ks = fun _ => g c.P.code := by funext ex fp sp ra; exact if_pos rfl
      rw [this]; exact hA q i z hi d vs fp s t b s' x y w
    · exact .inr ⟨by simp [Data.frags5, e5, Data.frag, hF.free.2.2.2.1], fun i hi => nomatch hF.free.2.2.2.1.symm.trans (Option.mem_def.1 hi)⟩
    have e' := e
    unfold Data.callee at e'
    split at e'; · cases e'
    split at e'; · cases e'
    obtain ⟨q', a, b⟩ := Option.map_eq_some_iff.1 e'
    cases b
    have m : ∃ x ∈ S.E ++ S.L, x.1 = f := by
      unfold Data.fn Data.proc at a
      split at a
      · rename_i x e; obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e; exact ⟨(f, x), by simp [e], rfl⟩
      · obtain ⟨x, e, -⟩ := Option.bind_eq_some_iff.1 a
        obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e; exact ⟨(f, x), by simp [e], rfl⟩
    have ne : f ≠ kf := by
      rintro rfl
      exact nomatch lk.symm.trans hK.look
    obtain ⟨x, hx, rfl⟩ := m
    have kk := (h.fns x hx).1
    simp only [Data.fnOk, a, Bool.and_eq_true, Option.isSome_iff_exists] at kk
    obtain ⟨⟨γ, k1⟩, k2⟩ := kk
    obtain ⟨i, kt, -, k4⟩ := checked_near hK nr k1
    rw [kt] at k2
    exact .inl ⟨i, γ, kt, by simp only [Data.frags5, if_neg n5, e5, k1], hT ▸ k4, fun _ => nr.lookup (by simpa using k2) (hK.fns _ _ kt ne)⟩
  · have e := callee5_out e5
    have n5 := nk e5 nofun
    have o : isOut f = true ∧ j = f := by
      unfold Data.callee at e
      split at e
      · cases e; exact ⟨‹_›, rfl⟩
      · split at e
        · cases e
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e
    obtain ⟨o, rfl⟩ := o
    have o' : 1 ≤ j ∧ j ≤ 3 := by simpa [isOut] using o
    refine ⟨by simp only [Data.frags5, if_neg n5, e5], fun i hi vs fp s r hr => ?_⟩
    have nh : D.hook j = none := by
      cases z : D.hook j with
      | none => rfl
      | some x =>
        have := List.all_eq_true.1 h.hooks _ (mem_of_lookup z)
        simp [o] at this
    have z := h.stubs j (by simp; omega)
    unfold Data.stubOk at z
    rw [Option.mem_def.1 hi] at z
    split at z
    · rename_i i' a L e1 e2
      cases e1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at z
      obtain ⟨⟨⟨⟨⟨rfl, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩ := z
      obtain ⟨u, -, e3⟩ := Option.bind_eq_some_iff.1 e2
      have : D.outs5 S k g c.P j = stubLeak c.T c.P j i.at_ L := by
        funext ex fp sp ra; simp only [Data.outs5, if_neg n5, Data.outsIn, nh, Data.outs, o, e2, if_true, hT]
      rw [this]
      exact stub_runs hR two hN hC o' (hT ▸ z2) (chain_near hK hR hT nr h.two e3 z3 (hK.fns _ _ hi fun e => by rw [e, kf_out] at o; cases o)) ⟨z4, z5, z6⟩
        (fun e => by subst e; simp only [Data.failed, e2, hT]) O _ vs fp s r hr
    · cases z
  · have n5 := nk e5 nofun
    refine ⟨by simp only [Data.frags5, if_neg n5, e5], fun i hi vs fp s r hr => ?_⟩
    rcases callee5_hook e5 with ⟨rfl, -⟩ | e
    · exact nomatch hF.free.2.1.symm.trans (Option.mem_def.1 hi)
    have o : isOut f = false ∧ ∃ a, D.hook f = some (a, d, j) := by
      unfold Data.callee at e
      split at e
      · cases e
      · split at e
        · cases e; exact ⟨Bool.eq_false_iff.2 ‹¬isOut f = true›, _, ‹_›⟩
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e
    obtain ⟨o, a, o'⟩ := o
    have : D.outs5 S k g c.P f = fun _ => hookLeakIn (D.spongeOn S k) d c.P.code a := by
      funext ex fp sp ra; simp only [Data.outs5, if_neg n5, Data.outsIn, o']
    rw [this]
    exact hH f a d j i o' hi vs fp s r hr
end Small
