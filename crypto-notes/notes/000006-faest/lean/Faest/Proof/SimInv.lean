import Faest.Proof.Events
import Faest.Proof.ProbAtMost
import Faest.Proof.Bits
/-! Invariants of the simulated game. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

/-- The tags that the simulator programs. -/
def progTag (q : Query) : Bool := q.tag = .H21 || q.tag = .H22 || q.tag = .H23

theorem ext_append_left {m} (P : Cache m) {c c' : Cache m} (h : Ext c c') : Ext (P ++ c) (P ++ c') := by
  intro q a; simp only [List.lookup_append]
  cases P.lookup q with
  | some b => simp
  | none => simpa using h q a

/-- What running an oracle program against `logged` does. -/
theorem run_spec {α : Type} (p : Prog C.O α) (st : St C) (c : Cache C.P.M) (hn : KeysNodup c)
    (hl : ∀ e ∈ c, e.1 ∈ st.log) :
    All (fun r : (α × St C) × Cache C.P.M =>
        r.1.2.prog = st.prog ∧ r.1.2.recs = st.recs ∧ r.1.2.signed = st.signed ∧ Ext c r.2 ∧
        KeysNodup r.2 ∧ (∀ e ∈ r.2, e.1 ∈ r.1.2.log) ∧
        (NoCoin p → evalIn (st.prog ++ r.2) p = some r.1.1))
      (Faest.run (C.run (ask (S := C.O)) p st) c) := by
  induction p generalizing st c with
  | pure a => exact ⟨rfl, rfl, rfl, Ext.refl _, hn, hl, fun _ => rfl⟩
  | unif n k ih =>
    intro i
    exact (ih i st c hn hl).mono fun r h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun x => x.elim⟩
  | query q k ih =>
    show All _ (Faest.run ((C.logged (ask (S := C.O)) q st).bind _) c)
    unfold logged
    split
    · rename_i a ha
      refine (ih a st c hn hl).mono fun r h =>
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun x => ?_⟩
      simp only [evalIn, List.lookup_append, ha, Option.some_or, Option.bind_some]
      exact h.2.2.2.2.2.2 (x a)
    · rename_i ha
      rw [bind_assoc', all_run_bind]
      apply all_run_ask
      · intro a hc
        refine (ih a { st with log := q :: st.log } c hn
          (fun e he => List.mem_cons_of_mem _ (hl e he))).mono fun r h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun x => ?_⟩
        simp only [evalIn, List.lookup_append, ha, Option.none_or, h.2.2.2.1 q a hc, Option.bind_some]
        exact h.2.2.2.2.2.2 (x a)
      · intro hc a
        refine (ih a { st with log := q :: st.log } ((q, a) :: c) (hn.cons hc a)
          (fun e he => ?_)).mono fun r h =>
          ⟨h.1, h.2.1, h.2.2.1, (Ext.cons hc a).trans h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            fun x => ?_⟩
        · rcases List.mem_cons.1 he with rfl | he
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hl e he)
        · simp only [evalIn, List.lookup_append, ha, Option.none_or,
            h.2.2.2.1 q a (lookup_cons_self q a c), Option.bind_some]
          exact h.2.2.2.2.2.2 (x a)

theorem evalIn_append_of_avoid {m α} {P c : Cache m} (hP : ∀ e ∈ P, progTag e.1 = true)
    {p : Prog (RO m) α} (h : AtMost progTag p 0) : evalIn (P ++ c) p = evalIn c p := by
  induction p with
  | pure a => rfl
  | unif n k ih => rfl
  | query q k ih =>
    unfold AtMost at h
    split at h
    · omega
    · rename_i hq
      have : P.lookup q = none := lookup_eq_none_iff'.2 fun a ha => hq (hP _ ha)
      simp only [evalIn, List.lookup_append, this, Option.none_or]
      congr 1; funext a; exact ih a (h a)

theorem hash_avoid {t : Tag} (inp : Bits) (n : Nat) (ht : progTag ⟨t, inp⟩ = false) :
    AtMost progTag (C.hash t inp n) 0 := by
  simp [hash, ask, AtMost, ht]

theorem uhash_avoid (iv) : AtMost progTag (C.uhash iv) 0 := by
  unfold uhash; split
  · trivial
  · exact hash_avoid _ _ rfl

theorem reconstruct_avoid (iv uh δ coms nodes c cmult) :
    AtMost progTag (C.reconstruct iv uh δ coms nodes c cmult) 0 := by
  unfold reconstruct hashComs
  refine AtMost.bind (n := 0) (m := 0) (AtMost.bind (n := 0) (m := 0) ?_ fun _ => hash_avoid _ _ rfl)
    fun _ => AtMost.bind (n := 0) (m := 0) ?_ fun _ => trivial
  · exact atMost_mapList (n := 0) fun _ _ => hash_avoid _ _ rfl
  · exact atMost_mapList (n := 0) fun _ _ => hash_avoid _ _ rfl

theorem noCoin_hash (t inp n) : NoCoin (C.hash t inp n) := fun _ => trivial

theorem noCoin_verify' (pk msg σ) : NoCoin (C.verify pk msg σ) := by
  have hu : ∀ iv, NoCoin (C.uhash iv) := fun iv => by
    unfold uhash; split
    · trivial
    · exact noCoin_hash _ _ _
  unfold verify
  refine (noCoin_hash _ _ _).bind fun _ => (noCoin_hash _ _ _).bind fun _ => ?_
  dsimp only
  split
  · trivial
  refine (hu _).bind fun _ => ?_
  split
  · trivial
  refine NoCoin.bind ?_ fun _ => (noCoin_hash _ _ _).bind fun _ => (noCoin_hash _ _ _).bind fun _ =>
    (noCoin_hash _ _ _).bind fun _ => trivial
  unfold reconstruct hashComs
  exact ((noCoin_mapList (fun _ => noCoin_hash _ _ _) _).bind fun _ => noCoin_hash _ _ _).bind fun _ =>
    (noCoin_mapList (fun _ => noCoin_hash _ _ _) _).bind fun _ => trivial

theorem evalIn_hash_eq_some {c : Cache C.P.M} {t inp n x} :
    evalIn c (C.hash t inp n) = some x ↔ ∃ a, c.lookup ⟨t, inp⟩ = some a ∧ a.setWidth n = x := by
  show (c.lookup ⟨t, inp⟩).bind (fun a => some (a.setWidth n)) = some x ↔ _
  cases c.lookup ⟨t, inp⟩ <;> simp

structure SimInv (pk : PK C.P) (st : St C) (c : Cache C.P.M) : Prop where
  nodup : KeysNodup c
  log : ∀ e ∈ c, e.1 ∈ st.log
  prog : ∀ e ∈ st.prog, ∃ r ∈ st.recs, (e.1.tag = .H21 ∧ toBits r.mu <+: e.1.inp) ∨
    (e.1.tag = .H22 ∧ toBits r.ch1 <+: e.1.inp) ∨ (e.1.tag = .H23 ∧ toBits r.ch2 <+: e.1.inp)
  mu : ∀ r ∈ st.recs, ∃ msg ∈ st.signed, ∃ a, c.lookup ⟨.H20, C.z0 pk msg⟩ = some a ∧
    a.setWidth _ = r.mu

theorem SimInv.tags {pk st c} (h : SimInv (C := C) pk st c) : ∀ e ∈ st.prog, progTag e.1 = true := by
  intro e he
  obtain ⟨r, _, h | h | h⟩ := h.prog e he <;> simp [progTag, h.1]

theorem SimInv.run {pk st c} (h : SimInv (C := C) pk st c) {α : Type} (p : Prog C.O α) :
    All (fun r : (α × St C) × Cache C.P.M => SimInv pk r.1.2 r.2 ∧ r.1.2.prog = st.prog ∧
        r.1.2.recs = st.recs ∧ r.1.2.signed = st.signed ∧ Ext c r.2 ∧
        (NoCoin p → evalIn (st.prog ++ r.2) p = some r.1.1))
      (Faest.run (C.run (ask (S := C.O)) p st) c) :=
  (run_spec p st c h.nodup h.log).mono fun r ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨⟨h5, h6, by rw [h1, h2]; exact h.prog, by
      rw [h2, h3]; intro x hx
      obtain ⟨msg, hm, a, ha, e⟩ := h.mu x hx
      exact ⟨msg, hm, a, h4 _ _ ha, e⟩⟩, h1, h2, h3, h4, h7⟩

theorem prefix_toBits_eq {n} {a b : BitVec n} {r : Bits} (h : toBits a <+: toBits b ++ r) : a = b := by
  obtain ⟨s, hs⟩ := h; exact (toBits_append_inj hs).1

theorem all_run_noQuery {m α β} {P : β × Cache m → Prop} {p : Prog (RO m) α} {g : α → Prog (RO m) β}
    {c} (hp : AtMost (fun _ => true) p 0) (h : ∀ a, All P (Faest.run (g a) c)) :
    All P (Faest.run (p.bind g) c) := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact fun i => ih i (hp i)
  | query q k ih => simp [AtMost] at hp

theorem sampleUntil_noQuery (n : Nat) : AtMost (fun _ => true) (C.sampleUntil (S := C.O) n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine AtMost.bind (n := 0) (m := 0) (atMost_bits _ _) fun a => ?_
    split
    · trivial
    · exact ih.map _

theorem SimInv.sign {pk st c} (h : SimInv (C := C) pk st c) (msg rho)
    (body : C.Mu → C.Chal → C.Ch1 → C.Ch2 → Prog C.O (Transcript C)) :
    All (fun r : (_ × St C) × Cache C.P.M => SimInv pk r.1.2 r.2)
      (Faest.run (C.simSign (ask (S := C.O)) pk
        (fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (body mu δ ch1 ch2)) msg rho st) c) := by
  unfold simSign
  simp only [bind_eq, pure_eq]
  rw [all_run_bind]
  refine (h.run _).mono fun ⟨⟨mu, st1⟩, c1⟩ ⟨h1, hp, _, _, _, he⟩ => ?_
  have he := he (noCoin_hash _ _ _)
  rw [evalIn_append_of_avoid h.tags (hash_avoid _ _ rfl)] at he
  obtain ⟨a0, ha0, hmu⟩ := evalIn_hash_eq_some.1 he
  have h2 : SimInv pk { st1 with signed := msg :: st1.signed } c1 :=
    ⟨h1.nodup, h1.log, h1.prog, fun r hr => by
      obtain ⟨m, hm, x⟩ := h1.mu r hr
      exact ⟨m, List.mem_cons_of_mem _ hm, x⟩⟩
  dsimp only
  split
  · exact h2
  refine all_run_noQuery (atMost_bits _ _) fun a1 => all_run_noQuery (atMost_bits _ _) fun a2 =>
    all_run_noQuery (sampleUntil_noQuery _) fun a3 => ?_
  rw [all_run_bind]
  refine (h2.run _).mono fun ⟨⟨t, st3⟩, c3⟩ ⟨h3, _, _, hs, hx, _⟩ => ?_
  refine ⟨h3.nodup, h3.log, fun e he => ?_, fun r hr => ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | rfl | ⟨⟨a, i⟩, _, rfl⟩ | he
    · exact ⟨_, List.mem_cons_self, .inl ⟨rfl, by
        simp only [z1, List.append_assoc]; exact List.prefix_append _ _⟩⟩
    · exact ⟨_, List.mem_cons_self, .inr (.inl ⟨rfl, by
        simp only [z2, List.append_assoc]; exact List.prefix_append _ _⟩)⟩
    · exact ⟨_, List.mem_cons_self, .inr (.inr ⟨rfl, by
        simp only [z3, List.append_assoc]; exact List.prefix_append _ _⟩)⟩
    · obtain ⟨r, hr, x⟩ := h3.prog e he
      exact ⟨r, List.mem_cons_of_mem _ hr, x⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨msg, by show msg ∈ st3.signed; rw [show st3.signed = _ from hs]; exact List.mem_cons_self,
        a0, hx _ _ ha0, hmu⟩
    · exact h3.mu r hr

theorem lookup_prog_none {pk st c} (h : SimInv (C := C) pk st c) {q : Query}
    (hq : ∀ r ∈ st.recs, ¬((q.tag = .H21 ∧ toBits r.mu <+: q.inp) ∨
      (q.tag = .H22 ∧ toBits r.ch1 <+: q.inp) ∨ (q.tag = .H23 ∧ toBits r.ch2 <+: q.inp))) :
    (st.prog ++ c).lookup q = c.lookup q := by
  have : st.prog.lookup q = none := lookup_eq_none_iff'.2 fun a ha => by
    obtain ⟨r, hr, x⟩ := h.prog _ ha; exact hq r hr x
  simp [List.lookup_append, this]

theorem verify_genuine {pk st c msg σ} (h : SimInv (C := C) pk st c)
    (hv : evalIn (st.prog ++ c) (C.verify pk msg σ) = some true) (hm : msg ∉ st.signed)
    (hcoll : ¬ C.Coll c) (hch : ¬ C.Chain st c) : evalIn c (C.verify pk msg σ) = some true := by
  unfold verify at hv ⊢
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at hv ⊢
  obtain ⟨mu, h1, iv, h2, hv⟩ := hv
  rw [evalIn_append_of_avoid h.tags (hash_avoid _ _ rfl)] at h1 h2
  refine ⟨mu, h1, iv, h2, ?_⟩
  split at hv
  · simp at hv
  rename_i hg
  rw [ite_eq_right hg]
  obtain ⟨uh, h3, hv⟩ := evalIn_bind_eq_some.1 hv
  rw [evalIn_append_of_avoid h.tags (uhash_avoid _)] at h3
  refine evalIn_bind_eq_some.2 ⟨uh, h3, ?_⟩
  split at hv
  · simp at hv
  rename_i ho
  rw [ite_eq_right ho]
  simp only [evalIn_bind_eq_some] at hv ⊢
  obtain ⟨rc, h4, ch1, h5, ch2, h6, ch3, h7, hv⟩ := hv
  rw [evalIn_append_of_avoid h.tags (reconstruct_avoid _ _ _ _ _ _ _)] at h4
  obtain ⟨a0, ha0, e0⟩ := evalIn_hash_eq_some.1 h1
  obtain ⟨a1, ha1, e1⟩ := evalIn_hash_eq_some.1 h5
  obtain ⟨a2, ha2, e2⟩ := evalIn_hash_eq_some.1 h6
  obtain ⟨a3, ha3, e3⟩ := evalIn_hash_eq_some.1 h7
  rw [lookup_prog_none h fun r hr x => ?_] at ha1
  rotate_left
  · simp only [z1, List.append_assoc, reduceCtorEq, false_and, or_false, true_and] at x
    obtain ⟨m', hm', a', ha', e'⟩ := h.mu r hr
    refine hcoll ⟨_, mem_of_lookup ha0, _, mem_of_lookup ha', rfl, rfl, fun e => ?_, ?_⟩
    · simp only [z0, Query.mk.injEq, true_and, List.append_cancel_left_eq] at e
      exact hm (e ▸ hm')
    · rw [e0, e', prefix_toBits_eq x]
  rw [lookup_prog_none h fun r hr x => ?_] at ha2
  rotate_left
  · simp only [z2, List.append_assoc, reduceCtorEq, false_and, or_false, false_or, true_and] at x
    exact hch ⟨_, mem_of_lookup ha1, r, hr, .inl ⟨rfl, e1.trans (prefix_toBits_eq x).symm⟩⟩
  rw [lookup_prog_none h fun r hr x => ?_] at ha3
  rotate_left
  · simp only [z3, List.append_assoc, reduceCtorEq, false_and, false_or, true_and] at x
    exact hch ⟨_, mem_of_lookup ha2, r, hr, .inr ⟨rfl, e2.trans (prefix_toBits_eq x).symm⟩⟩
  exact ⟨rc, h4, ch1, evalIn_hash_eq_some.2 ⟨a1, ha1, e1⟩, ch2, evalIn_hash_eq_some.2 ⟨a2, ha2, e2⟩,
    ch3, evalIn_hash_eq_some.2 ⟨a3, ha3, e3⟩, hv⟩

theorem SimInv.simulate {pk} {α : Type} (A : Prog C.AdvSig α)
    (body : C.Mu → C.Chal → C.Ch1 → C.Ch2 → Prog C.O (Transcript C)) {st c}
    (h : SimInv (C := C) pk st c) :
    All (fun r : (α × St C) × Cache C.P.M => SimInv pk r.1.2 r.2)
      (Faest.run (A.simulate (C.simOracles (ask (S := C.O)) pk
        (fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (body mu δ ch1 ch2))) st) c) := by
  induction A generalizing st c with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i h
  | query q k ih =>
    rw [simulate_query, all_run_bind]
    cases q with
    | ro q =>
      have := h.run (ask (S := C.O) q)
      unfold Ctx.run at this
      rw [simulate_ask] at this
      exact this.mono fun r hr => ih r.1.1 hr.1
    | sign msg rho => exact (h.sign msg rho body).mono fun r hr => ih r.1.1 hr

/-- The full invariant at the end of the simulated game. -/
theorem sim_inv_full (A : C.Forger) (pk : PK C.P) :
    All (fun r : C.SimOut × Cache C.P.M => SimInv pk r.1.2 r.2 ∧
        evalIn (r.1.2.prog ++ r.2) (C.verify pk r.1.1.1 r.1.1.2.1) = some r.1.1.2.2)
      ((C.simGame A pk).simulate lazyRO []) := by
  unfold simGame simRun
  simp only [bind_eq, pure_eq]
  refine all_run_bind.2 ((SimInv.simulate (A pk) (C.simBody pk) (st := {}) (c := [])
    ⟨List.nodup_nil, by simp, by simp, by simp⟩).mono fun ⟨⟨⟨msg, σ⟩, st⟩, c⟩ h => ?_)
  refine all_run_bind.2 ((h.run _).mono fun ⟨⟨ok, st2⟩, c2⟩ ⟨h2, hp, _, _, _, he⟩ => ?_)
  refine ⟨h2, ?_⟩
  show evalIn (st2.prog ++ c2) _ = _
  rw [show st2.prog = _ from hp]
  exact he (noCoin_verify' _ _ _)

theorem sim_inv (_hC : C.OK) (A : C.Forger) (pk : PK C.P) :
    Prog.All (fun r : C.SimOut × Cache C.P.M =>
        (∀ e ∈ r.2, e.1 ∈ r.1.2.log) ∧
        (r.1.1.2.2 = true → r.1.1.1 ∉ r.1.2.signed → ¬ C.Coll r.2 → ¬ C.Chain r.1.2 r.2 →
          evalIn r.2 (C.verify pk r.1.1.1 r.1.1.2.1) = some true))
      ((C.simGame A pk).simulate lazyRO []) :=
  (sim_inv_full A pk).mono fun _ ⟨h, he⟩ =>
    ⟨h.log, fun ok hm hc hch => verify_genuine h (ok ▸ he) hm hc hch⟩

end Ctx
end Faest
