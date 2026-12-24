import Nunatak.Engine.Keygen.Proof.Wire.Calm
import Nunatak.Engine.Keygen.Proof.Wire.Split
/-! # A step on fixed oracles and records

With the oracles and the honest pair's records fixed, a step has one law in every game (`stepLaw`), which changes nothing
outside the run, and each of its results meets `StepOk`. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids Sound Honest
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb X σ α : Type} {RX : X → Type} {L : ℕ} [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat) (T : (x : Call G κ) → x.Reply)
  (U : PrfCall (ℕ × Str64) → Rec G Yb L)

/-- The answers to the oracle and record calls of the parties of run `k`. -/
def ans (k : ℕ) : (x : PCall G κ) → x.Reply
  | .oracle x => T x
  | .seed p key s => if p = c then (U ((k, s), .inr s)).2 else (F key (.inr s)).2
  | .derive .. => 0
  | .keypair _ => (κ.keygen (Classical.arbitrary _)).1
  | .encaps _ ek => κ.encaps ek (Classical.arbitrary _)
  | .decaps .. => 0
/-- Each call gets that answer. -/
abbrev Fix (k : ℕ) (x : PCall G κ) (y : x.Reply) : Prop := y = ans F c T U k x
/-- The host answers the oracles by `T`, and `hid` gives the records of `U` for run `k`. -/
structure Fixes (H : (x : Call G κ ⊕ X) → σ → PMF (Two Call.Reply RX x × σ)) (k : ℕ)
    (hid : Str64 → Name → GProg G κ X RX (Rec G Yb L)) : Prop where
  oracle : ∀ x u, lawWith H (oracle x) u = .pure (T x, u)
  record : ∀ s x u, lawWith H (hid s x) u = .pure (U ((k, s), x), u)
/-- The mode with outer records. -/
abbrev modeO (hid : Str64 → Name → GProg G κ X RX (Rec G Yb L)) : Mode G κ (Yb × Link L) X RX := ⟨.uniform, .random, .outer hid⟩
/-- The plainest host: the oracles by `T` and the records by `U`. -/
abbrev fixL := both (fixedAt T) (fixedAt (V := fun _ => Rec G Yb L) U)
theorem fixes_plain (k : ℕ) : Fixes T U (fixL T U) k fun s x => outerCall ((k, s), x) :=
  ⟨fun x u => by rw [oracle, lawWith_call]; exact PMF.pure_map .., fun s x u => by
    rw [outerCall, lawWith_call]; exact PMF.pure_map ..⟩
variable {F c T U} {H : (x : Call G κ ⊕ X) → σ → PMF (Two Call.Reply RX x × σ)} {k : ℕ}
  {hid : Str64 → Name → GProg G κ X RX (Rec G Yb L)} (h : Fixes T U H k hid) (r : Run G κ (Yb × Link L)) (i : Party)
include h
theorem Fixes.answer (x : PCall G κ) (Tb : Tables G (Yb × Link L)) (u : σ) : lawWith H (answer F c (modeO hid) r i x Tb) u =
    (lawWith (fixL T U) (Keygen.answer F c (modeP k) r i x Tb) ((), ())).map fun y => (y.1, u) := by
  have h' := fixes_plain T U k
  cases x with
  | oracle x => simp only [Keygen.answer, lawWith_map, h.oracle, h'.oracle, PMF.pure_map]
  | derive p ss s =>
    simp only [Keygen.answer, pairRec]
    split
    · simp only [lawWith_map, lawWith_lookupRec, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]
  | seed p key s =>
    simp only [Keygen.answer, valsRec]
    split
    · simp only [lawWith_map, h.record, h'.record, PMF.pure_map]
    · simp only [lawWith_pure, PMF.pure_map]
  | decaps j ct =>
    simp only [Keygen.answer]
    split <;> simp only [map_pure, lawWith_pure, PMF.pure_map]
  | _ => simp only [Keygen.answer, lawWith_pure, PMF.pure_map]
theorem Fixes.serve (q : Prog (PCall G κ) PCall.Reply α) (Tb : Tables G (Yb × Link L)) (u : σ) :
    lawWith H (q.serve (Keygen.answer F c (modeO hid) r i) Tb) u =
      (lawWith (fixL T U) (q.serve (Keygen.answer F c (modeP k) r i) Tb) ((), ())).map fun y => (y.1, u) := by
  induction q using Prog.induction_do generalizing Tb with
  | hp a => simp only [serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, ih, PMF.map_bind]
  | hc x f ih =>
    simp only [serve_seq, serve_call, lawWith_seq, h.answer, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => ih ..)
/-- A program with renamed calls has results that the fixed answers explain, and changes nothing. -/
theorem Fixes.late (K : Party → Str32) (s : Str64) (q : Prog (PCall G κ) PCall.Reply α) (Tb : Tables G (Yb × Link L)) (u : σ) :
    ∀ y ∈ (lawWith H (q.serve (lateAns F c (modeO hid) r i K s) Tb) u).support,
      y.1.2 = Tb ∧ y.2 = u ∧ Ev (Fix F c T U k) (q.via (renCall K s)) y.1.1 := by
  induction q using Prog.induction_do with
  | hp a => intro y hy; cases mem_lawWith_pure.1 hy; exact ⟨rfl, rfl, rfl⟩
  | hs β l f ih =>
    intro y hy
    simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, -, hy⟩ := hy
    exact ⟨(ih b y hy).1, (ih b y hy).2.1, b, (ih b y hy).2.2⟩
  | hc x f ih =>
    intro y hy
    have one : ∃ v, lawWith H (lateAns F c (modeO hid) r i K s x Tb) u = .pure ((v, Tb), u) ∧
        Ev (Fix F c T U k) (renCall K s x) v := by
      cases x with
      | oracle x => exact ⟨T x, by simp only [lateAns, renCall, serve_call, Keygen.answer, lawWith_map, h.oracle, PMF.pure_map],
          _, rfl, rfl⟩
      | seed p key s' =>
        refine ⟨ans F c T U k (.seed p (K p) s), ?_, _, rfl, rfl⟩
        simp only [lateAns, renCall, serve_call, Keygen.answer, valsRec, ans]
        split
        · simp only [lawWith_map, h.record, PMF.pure_map]
        · rfl
      | _ => exact ⟨_, rfl, rfl⟩
    obtain ⟨v, e₁, e₂⟩ := one
    simp only [serve_seq, serve_call, lawWith_seq, e₁, PMF.pure_bind] at hy
    refine ⟨(ih v y hy).1, (ih v y hy).2.1, ?_⟩
    rw [via_bind, via_call]
    exact Sound.ev_bind.2 ⟨v, e₂, (ih v y hy).2.2⟩
theorem Fixes.heads (st : PState G κ) (ρ : ℕ) (j : Party) (Tb : Tables G (Yb × Link L)) (u : σ) :
    lawWith H ((headsFrom st ρ j).run.serve (Keygen.answer F c (modeO hid) r i) Tb) u =
      .pure ((ev (ans F c T U k) (headsFrom st ρ j), Tb), u) := by
  rw [heads_late F c _ r i st st.keys]
  refine ext_mean fun φ => (mean_congr _ fun y hy => ?_).trans ((mean_const _ _).trans (mean_pure _ _).symm)
  obtain ⟨⟨o, _⟩, _⟩ := y
  obtain ⟨rfl, rfl, e⟩ := h.late r i _ _ _ _ _ _ hy
  have par : (headsFrom st ρ j).run = _ := par_headsFrom (K := st.keys) (st := st) ⟨rfl, rfl⟩ ρ j
  rw [Option.map_id, id_map] at par
  rw [← par, result_of_ev (Calm.headsFrom st ρ j), (Calm.headsFrom st ρ j).result] at e
  cases e; rfl
omit h
variable (F c T U k)
/-- The law of a step of party `i` of run `k`. -/
def stepLaw (ib : Outbox G κ) : PMF (Option (Outbox G κ × PState G κ) × Run G κ (Yb × Link L)) :=
  (lawWith (fixL T U) (runStep F c expandA (modeP k) r i (fun _ => none) ib) ((), ())).map (·.1)
variable {F c T U k} in
theorem Fixes.step (h : Fixes T U H k hid) (ib : Outbox G κ) (u : σ) :
    lawWith H (runStep F c expandA (modeO hid) r i (fun _ => none) ib) u = (stepLaw F c expandA T U k r i ib).map (·, u) := by
  simp only [runStep, stepLaw, lawWith_map, h.serve, PMF.map_comp]; rfl
omit [Fintype Yb] [Nonempty Yb] in
/-- What a step from the state `st` on the input `ib` took and gave. -/
structure StepOk (st : PState G κ) (ib : Outbox G κ) (x : Outbox G κ × PState G κ) : Prop where
  base : Base st x.2
  stage : x.2.stage = st.stage + 1
  late : 3 ≤ st.stage → x.2.sid = st.sid ∧ x.2.keys = st.keys ∧ Took (Fix F c T U k) st (st.stage - 1) ib x.2 ∧
    ∀ ρ, ρ + 1 ≠ st.stage → x.2.got ρ = st.got ρ
  early : st.stage ≤ 2 → x.2.got = st.got
  cast : st.stage ≤ 1 → ∀ j, bodyOf (x.1 j) = none
  gave : 2 ≤ st.stage → Gave (Fix F c T U k) x.2 st.stage x.1
  dealt : st.stage = 2 → st.role = 0 → ∃ hd o lv, x.1 (st.roles 2) = some (.body hd (.dealt o lv)) ∧
    Ok (Fix F c T U k) x.2.dealtTwoAtD o
theorem step_ok (hme : (r.party i).me = i) (hi : i ≠ c) (ib : Outbox G κ) : ∀ y ∈ (stepLaw F c expandA T U k r i ib).support,
    y.2 = { r with tables := y.2.tables } ∧ ∀ x, y.1 = some x → StepOk F c T U k (r.party i) ib x := by
  have h := fixes_plain T U k
  intro y hy
  simp only [stepLaw, runStep, lawWith_map, PMF.map_comp, PMF.mem_support_map_iff] at hy
  obtain ⟨⟨⟨o, Tb⟩, u⟩, hy, rfl⟩ := hy
  refine ⟨rfl, ?_⟩
  rintro x rfl
  generalize r.party i = st at hme hy ⊢
  have evmap {q : Prog (PCall G κ) PCall.Reply (Option (Outbox G κ × PState G κ))} 
      {f : Outbox G κ × PState G κ → Outbox G κ × PState G κ} {o} (e : Ev (Fix F c T U k) q o) :
      Ev (Fix F c T U k) (Option.map f <$> q) (o.map f) := Sound.ev_bind.2 ⟨o, e, rfl⟩
  rcases (by omega : st.stage = 0 ∨ st.stage = 1 ∨ st.stage = 2 ∨ 3 ≤ st.stage) with e | e | e | e
  · rw [step_zero (h := e)] at hy
    cases mem_lawWith_pure.1 hy
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, by rw [e]; rfl, fun _ => by omega, fun _ => rfl, fun _ j => by dsimp only [out₀]; split <;> rfl,
      fun _ => by omega, fun _ => by omega⟩
  · rw [step_one (h := e)] at hy
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.1 (congrArg (·.1.1) (mem_lawWith_pure.1 hy)).symm
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, by rw [e]; rfl, fun _ => by omega, fun _ => rfl, fun _ j => by dsimp only [out₁]; split <;> rfl,
      fun _ => by omega, fun _ => by omega⟩
  · have n₂ : third i (third i c) = c := (by decide : ∀ i c : Party, third i (third i c) = c) _ _
    rw [step_two (h := e) (hme := hme) (hi := hi) (K := r.key)] at hy
    · cases e' : other₂ c st ib (r.coins i c) with
      | none => rw [e'] at hy; cases mem_lawWith_pure.1 hy
      | some so =>
        rw [e'] at hy
        obtain ⟨sid, -, hy⟩ := mem_lawWith_seq.1 hy
        obtain ⟨b, -, hy⟩ := mem_lawWith_seq.1 hy
        generalize e₂ : state₂ st ib sid.1 _ = s₂ at hy
        rw [tail_late₀] at hy
        obtain ⟨z, hz, hy⟩ := mem_lawWith_map.1 hy
        have ev := evmap (f := Hybrids.settle s₂) (h.late r i _ _ _ _ _ z hz).2.2
        rw [← show (tail₂ s₂).run = _ from late_tail s₂ s₂.keys, show z.1.1.map _ = some x from congrArg (·.1.1) hy] at ev
        obtain ⟨out, st'⟩ := x
        obtain ⟨rfl, g, d⟩ := tail_gave ev
        subst e₂
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, by rw [e]; rfl, fun _ => by omega, fun _ => rfl, fun _ => by omega, fun _ => e ▸ g, fun _ => d⟩
    all_goals simp only [Keygen.answer, en, n₂, if_true, map_pure, implies_true]
  · rw [step_late₀ (h := e)] at hy
    obtain ⟨z, hz, hy⟩ := mem_lawWith_map.1 hy
    have ev := evmap (f := Hybrids.settle st) (h.late r i _ _ _ _ _ z hz).2.2
    rw [← show (st.step _ _ _).run = _ from Hybrids.late st e st.keys _ _ _, show z.1.1.map _ = some x from congrArg (·.1.1) hy] at ev
    obtain ⟨b, s, f⟩ := post_step _ _ _ _ _ _ ev
    obtain ⟨t, g⟩ := late_both e ev
    exact ⟨b, s, fun _ => ⟨(f e).1, (f e).2.1, t, (f e).2.2⟩, fun _ => by omega, fun _ => by omega, fun _ => g, fun _ => by omega⟩

end Nunatak.Engine.Keygen.Wire
