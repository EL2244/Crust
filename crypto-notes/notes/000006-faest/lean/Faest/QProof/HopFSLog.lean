import Faest.QProof.HopFSPred
import Faest.QProof.Rec
/-! Logs of classical queries in the simulated game without key tests. -/
namespace Faest
open Prog

section generic
variable {m d : Nat} {α σ : Type} {H : Fn m}

/-- The log holds values of `H`. -/
def LogOK (H : Fn m) (c : Cache m) : Prop := ∀ e ∈ c, e.2 = H e.1

theorem LogOK.cons {c : Cache m} (h : LogOK H c) (q) : LogOK H ((q, H q) :: c) := fun e he => by
  rcases List.mem_cons.1 he with rfl | he
  · rfl
  · exact h e he

theorem LogOK.lookup {c : Cache m} (h : LogOK H c) {q a} (hm : (q, a) ∈ c) : c.lookup q = some a := by
  cases e : c.lookup q with
  | none => exact absurd hm (lookup_eq_none_iff'.1 e a)
  | some b => rw [show a = H q from h _ hm, show b = H q from h _ (mem_of_lookup e)]

theorem lookup_app (P c : Cache m) (q : Query) : (P ++ c).lookup q = (P.lookup q).or (c.lookup q) := by
  induction P with
  | nil => simp
  | cons e P ih =>
    obtain ⟨q', a⟩ := e
    by_cases h : q = q'
    · subst h; simp
    · rw [List.cons_append, lookup_cons_ne h, lookup_cons_ne h, ih]

theorem ext_app (P : Cache m) {c c' : Cache m} (h : LogOK H c') (hs : ∀ e ∈ c, e ∈ c') :
    Ext (P ++ c) (P ++ c') := fun q a hq => by
  rw [lookup_app] at hq ⊢
  cases e : P.lookup q with
  | some b => rw [e] at hq; exact hq
  | none => rw [e] at hq; exact h.lookup (hs _ (mem_of_lookup hq))

theorem allLog_ofProg_all {p : Prog (RO m) α} {P : α → Prop} (hp : All P p) {c} (hc : LogOK H c) :
    (QProg.ofProg p : QProg (RO m) m d α).AllLog H c fun a c' => P a ∧ LogOK H c' := by
  induction p generalizing c with
  | pure a => exact ⟨hp, hc⟩
  | unif n k ih => exact fun i => ih i (hp i) hc
  | query q k ih => exact ih _ (hp _) (hc.cons q)

theorem allLog_simulate {S : Sig} {h : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)} {ov} {I : σ → Prop}
    (hh : ∀ q s, I s → All (fun r => I r.2) (h q s)) (p : QProg S m d α) {s c} (hs : I s) (hc : LogOK H c) :
    (p.simulate h ov s).AllLog H c fun r c' => I r.2 ∧ LogOK H c' := by
  induction p generalizing s c with
  | pure a => exact ⟨hs, hc⟩
  | unif n k ih => exact fun i => ih i hs hc
  | query q k ih =>
    simp only [QProg.simulate]
    rw [QProg.allLog_bind]
    exact (allLog_ofProg_all (hh q s hs) hc).mono fun r c' x => ih r.1 x.1 x.2
  | gate U _ k ih => exact ih hs hc
  | measure b k ih => exact fun r => ih r hs hc
  | qquery x put _ k ih => exact ih hs hc

/-- A coin-free program against programmed points evaluates in the programmed points and the log. -/
theorem allLog_prog (P : Cache m) {g : Query → Prog (RO m) (BitVec m)}
    (hs : ∀ q a, P.lookup q = some a → g q = .pure a) (hn : ∀ q, P.lookup q = none → g q = ask (S := RO m) q)
    {p : Prog (RO m) α} (hp : NoCoin p) {c} (hc : LogOK H c) :
    (QProg.ofProg (p.lift (S := RO m) g) : QProg (RO m) m d α).AllLog H c fun a c' =>
      LogOK H c' ∧ (∀ e ∈ c, e ∈ c') ∧ evalIn (P ++ c') p = some a := by
  induction p generalizing c with
  | pure a => exact ⟨hc, fun _ h => h, rfl⟩
  | unif => exact hp.elim
  | query q k ih =>
    simp only [Prog.lift]
    cases e : P.lookup q with
    | some a =>
      rw [hs q a e]
      refine (ih a (hp a) hc).mono fun b c' x => ⟨x.1, x.2.1, ?_⟩
      simp only [evalIn, lookup_app, e, Option.some_or, Option.bind_some]
      exact x.2.2
    | none =>
      rw [hn q e]
      refine (ih (H q) (hp _) (hc.cons q)).mono fun b c' x =>
        ⟨x.1, fun e he => x.2.1 e (List.mem_cons_of_mem _ he), ?_⟩
      have := x.1.lookup (x.2.1 _ (List.mem_cons_self ..))
      simp only [evalIn, lookup_app, e, Option.none_or, this, Option.bind_some]
      exact x.2.2

theorem exists_dedup (T : Query → Bool) {c : Cache m} (hc : LogOK H c) :
    ∃ D, KeysNodup D ∧ (∀ e ∈ D, e ∈ c ∧ T e.1 = true) ∧ ∀ e ∈ c, T e.1 = true → e ∈ D := by
  induction c with
  | nil => exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), fun _ h => nomatch h⟩
  | cons x c ih =>
    obtain ⟨D, k, s, t⟩ := ih fun e he => hc e (List.mem_cons_of_mem _ he)
    obtain ⟨q, a⟩ := x
    by_cases h : T q = true ∧ D.lookup q = none
    · refine ⟨(q, a) :: D, k.cons h.2 a, fun e he => ?_, fun e he te => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨List.mem_cons_self .., h.1⟩
        · exact ⟨List.mem_cons_of_mem _ (s e he).1, (s e he).2⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (t e he te)
    · refine ⟨D, k, fun e he => ⟨List.mem_cons_of_mem _ (s e he).1, (s e he).2⟩, fun e he te => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · cases e : D.lookup q with
        | none => exact absurd ⟨te, e⟩ h
        | some b =>
          have m1 := mem_of_lookup e
          have : a = b := (hc _ (List.mem_cons_self ..)).trans
            (hc _ (List.mem_cons_of_mem _ (s _ m1).1)).symm
          rw [this]; exact m1
      · exact t e he te

end generic

namespace Ctx
variable {C : Ctx}

theorem override_false (st : QSt C) (q) : C.override (fun _ => false) st q = st.prog.lookup q := by
  unfold override
  have : ∀ (iv : BitVec 128) (e : Nat) (X : C.Key), (st.recs.findSome? fun r =>
      if r.masks.iv = iv ∧ false = true then some (r.gate e (X ^^^ r.masks.vals.getD e 0)) else none)
      = none := fun _ _ _ => by simp
  simp only [this]
  split <;> simp

/-- Programmed points start with a recorded value. -/
def ProgInv (st : QSt C) : Prop := ∀ e ∈ st.prog, ∃ r ∈ st.recs,
  (e.1.tag = .H21 ∧ ∃ com c cm p, e.1.inp = C.z1 r.mu com c cm p) ∨
  (e.1.tag = .H22 ∧ ∃ ut vt d, e.1.inp = C.z2 r.ch1 ut vt d) ∨
  (e.1.tag = .H23 ∧ ∃ a ctr, e.1.inp = C.z3 r.ch2 a ctr)

theorem qSim_inv {S : Sig} (ro : Query → Prog S C.Ans) (sel pk) (body : C.QBody S) (q st) (h : ProgInv st) :
    All (fun r => ProgInv r.2) (C.qSimOracles ro sel pk body q st) := by
  cases q with
  | ro q => exact all_bind.2 (all_of_forall (fun _ => h) _)
  | sign msg =>
    simp only [qSimOracles, qSign, bind_eq, pure_eq]
    refine all_bind.2 (all_of_forall (fun mu => all_bind.2 (all_of_forall (fun a1 =>
      all_bind.2 (all_of_forall (fun a2 => all_bind.2 (all_of_forall (fun a3 =>
      all_bind.2 (all_of_forall (fun p => all_bind.2 (all_of_forall (fun tg => ?_) _)) _)) _)) _)) _)) _)
    intro e he
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | rfl | ⟨x, _, rfl⟩ | he
    · exact ⟨_, List.mem_cons_self .., Or.inl ⟨rfl, _, _, _, _, rfl⟩⟩
    · exact ⟨_, List.mem_cons_self .., Or.inr (Or.inl ⟨rfl, _, _, _, rfl⟩)⟩
    · exact ⟨_, List.mem_cons_self .., Or.inr (Or.inr ⟨rfl, _, _, rfl⟩)⟩
    · obtain ⟨r, hr, x⟩ := h e he
      exact ⟨r, List.mem_cons_of_mem _ hr, x⟩

end Ctx
end Faest
