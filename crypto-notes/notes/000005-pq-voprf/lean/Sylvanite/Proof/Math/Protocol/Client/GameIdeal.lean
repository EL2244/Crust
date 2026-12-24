import Sylvanite.Proof.Math.Protocol.Client.GameMid
/-! The hybrid and the ideal clients have the same output law. -/
open PMF ENNReal
namespace Sylvanite.Client
open Sylvanite.Comp hiding pure bind
open Privacy Suite
variable {S : Suite} {α β : Type}

theorem out_bind_congr (c : S.M α) {f g : α → S.M β} (L : S.Logs)
    (h : ∀ a L, ((f a).run S.rom L).map Prod.fst = ((g a).run S.rom L).map Prod.fst) :
    ((c >>= f).run S.rom L).map Prod.fst = ((c >>= g).run S.rom L).map Prod.fst := by
  simp only [run_bind, PMF.map_bind, h]

theorem redundant_forFin {n : ℕ} (q : Fin n → S.HQ) (f : ∀ i, S.HR (q i) → α) (c : S.M β)
    (L : S.Logs) :
    ((forFin (fun i => f i <$> hash (q i)) >>= fun _ => c).run S.rom L).map Prod.fst
      = (c.run S.rom L).map Prod.fst := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [forFin, bind_assoc, bind_map_left, pure_def, pure_bind']
    rw [redundant_hash]
    exact ih (fun i => q i.succ) (fun i => f i.succ) L

variable (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA)

theorem mid_step (q : S.CQ) (s : MidState S) (K : S.CR q × MidState S → S.M β) (L : S.Logs) :
    ((midOracle X Good G true q s >>= K).run S.rom L).map Prod.fst
      = ((midOracle X Good G false q s >>= K).run S.rom L).map Prod.fst := by
  cases q with
  | hash q => rfl
  | finish i r => rfl
  | start pk π tag inputs =>
    simp only [midOracle, bind_assoc]
    refine out_bind_congr _ _ fun ⟨ock, b⟩ L => ?_
    cases ock with
    | none => rfl
    | some ck =>
      simp only [bind_assoc]
      refine out_bind_congr _ _ fun oh L => ?_
      cases oh with
      | none => rfl
      | some h =>
        simp only [bind_assoc, if_true, Bool.false_eq_true, if_false]
        exact redundant_forFin (fun i => .h1 ck.kid tag (inputs i)) (fun _ => S.H.toX) _ L

theorem mid_pre (env : Comp S.CQ S.CR α) (s : MidState S) (L : S.Logs) :
    ((env.sim (midOracle X Good G true) s).run S.rom L).map Prod.fst
      = ((env.sim (midOracle X Good G false) s).run S.rom L).map Prod.fst := by
  induction env generalizing s L with
  | pure a => rfl
  | sample p k ih => simp only [sim_sample, run_sample, PMF.map_bind, ih]
  | query q k ih =>
    rw [sim_query, sim_query, out_bind_congr _ _ fun o L => ih o.1 o.2 L, mid_step]

/-- Draws a selector for each open session. -/
noncomputable def attach : List (Option S.SimState) → PMF (List (Option (S.SimState × Sel S)))
  | [] => PMF.pure []
  | o :: s => S.Dsel.bind fun sel => (attach s).map fun t => o.map (·, sel) :: t

theorem attach_append (s : List (Option S.SimState)) (o : Option S.SimState) :
    attach (s ++ [o]) = (attach s).bind fun t => S.Dsel.map fun sel => t ++ [o.map (·, sel)] := by
  induction s with
  | nil => simp [attach, PMF.map, Function.comp_def]
  | cons a s ih =>
    simp [attach, ih, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

theorem attach_set {s : List (Option S.SimState)} {i st} (h : s[i]? = some (some st)) :
    attach s = S.Dsel.bind fun sel => (attach (s.set i none)).map (·.set i (some (st, sel))) := by
  induction s generalizing i with
  | nil => simp at h
  | cons a s ih =>
    cases i with
    | zero =>
      obtain rfl : a = some st := by simpa using h
      simp [attach, PMF.map_comp, Function.comp_def]
    | succ i =>
      have h' : s[i]? = some (some st) := by simpa using h
      simp only [attach, List.set_cons_succ, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm, ih h']
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem attach_forget {s : List (Option S.SimState)} :
    ∀ t ∈ (attach s).support, t.map (Option.map Prod.fst) = s := by
  induction s with
  | nil => simp [attach]
  | cons a s ih =>
    intro t ht
    simp only [attach, mem_support_bind_iff, mem_support_map_iff] at ht
    obtain ⟨sel, -, u, hu, rfl⟩ := ht
    cases a <;> simp [ih u hu]

/-- The hybrid's state given the ideal state. -/
noncomputable def kern (t : List (Option S.SimState) × S.Logs) : PMF (MidState S × S.Logs) :=
  (attach t.1).map fun u => ((u, t.2.2.1), (t.2.1, [], t.2.2.2))

theorem run_toH_ht (κ : S.H.Kid) (tag : S.H.Tag) (L : S.Logs) :
    (S.H.toH <$> hash (.ht κ tag) : S.M _).run S.rom L
      = (ro (unif S.HR) (.ht κ tag) L.1).map fun o => (S.H.toH o.1, (o.2, L.2)) := by
  rw [run_map, run_hash, PMF.map_comp]; rfl

theorem finish_eq (st : S.SimState) (resp : S.Response) (L : S.Logs) :
    (S.Dsel.bind fun sel => (finishWith Good st sel resp).run S.rom L)
      = ((do
        if ← S.simAccept st.ck.kid st.tag st.ct st.z resp then
          some <$> forFin fun i => do
            let x := S.H.toX (← hash (.h1 st.ck.kid st.tag (st.inputs i)))
            let F := S.P.chi (S.P.tagKey (S.keyOf Good st.ck.K) st.h + x)
            hash (.h2 st.ck.kid st.tag (st.inputs i)
              (if false then F else S.delta st.z resp i * F))
        else pure none : S.M (Option S.Outputs)).run S.rom L) := by
  unfold finishWith acceptWith simAccept outputs
  by_cases h1 : ∃ i, resp.y i ^ S.P.l ≠ 1
  · simp only [if_pos h1, PMF.bind_const]; rfl
  · by_cases h2 : S.P.nChk = 0
    · simp only [if_neg h1, if_pos h2, PMF.bind_const]; rfl
    · simp only [if_neg h1, if_neg h2, bind_assoc, coin_bind]; rfl

theorem kern_step (q : S.CQ) (t : List (Option S.SimState) × S.Logs) :
    (kern t).bind (compose (midOracle X Good G false) S.rom q)
      = (S.idealOracle X Good G false q t).bind fun o => (kern o.2).map fun s => (o.1, s) := by
  obtain ⟨s, L⟩ := t
  cases q with
  | hash q =>
    simp only [kern, compose, midOracle, idealOracle, PMF.bind_map, Function.comp_def, run_map,
      run_inCl, run_ask, PMF.map_comp]
    exact bind_map_comm _ _ _
  | start pk π tag inputs =>
    simp only [kern, compose, midOracle, idealOracle, simStart, PMF.bind_map, Function.comp_def,
      run_bind, run_inCl, PMF.map_comp, PMF.map_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    congr 1; funext ⟨ock, L'⟩
    cases ock with
    | none =>
      simp [attach_append, Function.comp_def, PMF.map]
    | some ck =>
      simp only [run_bind, run_toH_ht, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def]
      rw [PMF.bind_comm]
      congr 1; funext ⟨rt, a⟩
      cases S.H.toH rt with
      | none =>
        simp [attach_append, Function.comp_def, PMF.map]
      | some h =>
        simp only [midBlind, Bool.false_eq_true, if_false, pure_def, pure_bind', coin_bind,
          run_sample, run_pure, PMF.pure_map,
          PMF.map_bind, PMF.bind_map, Function.comp_def, attach_append, PMF.map_comp]
        rw [PMF.bind_comm]
        congr 1; funext o
        congr 1; funext u
        simp only [PMF.map, Function.comp_def]
        congr 1; funext sel
        simp [Option.map_map, Function.comp_def]
  | finish i resp =>
    by_cases h : ∃ st, s[i]? = some (some st)
    · obtain ⟨st, h⟩ := h
      have hi : i < s.length := (List.getElem?_eq_some_iff.1 h).1
      simp only [kern, idealOracle, h, ← finish_eq, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
        Function.comp_def, PMF.map_comp]
      rw [attach_set h, PMF.bind_bind]
      congr 1; funext sel
      rw [PMF.bind_map, ← bind_map_comm]
      refine bind_congr_support _ fun u hu => ?_
      have e := attach_forget u hu
      have hl : i < u.length := by simpa [← List.length_map (Option.map Prod.fst), e] using hi
      have hu' : u.set i none = u := by
        have : (u.map (Option.map Prod.fst))[i]? = some none := by rw [e]; simp [hi]
        refine List.ext_getElem? fun j => ?_
        by_cases hj : i = j
        · subst hj; simp [hl] at this ⊢; exact this.symm
        · simp [List.getElem?_set_ne hj]
      simp [compose, midOracle, hl, run_inCl, PMF.map_comp, Function.comp_def, hu']
    · have e1 : S.idealOracle X Good G false (.finish i resp) (s, L) = PMF.pure (none, (s, L)) := by
        simp only [idealOracle]
        split
        · exact absurd ⟨_, ‹_›⟩ h
        · rfl
      rw [e1, PMF.pure_bind, kern, PMF.bind_map, PMF.map_comp]
      refine bind_congr_support _ fun u hu => ?_
      have e := attach_forget u hu
      simp only [Function.comp_def, compose, midOracle]
      split
      · rename_i st hst
        exact absurd ⟨st.1, by rw [← show _ = s from e, List.getElem?_map, hst]; rfl⟩ h
      · simp [PMF.pure_map]

theorem mid_eq_ideal (env : Comp S.CQ S.CR α) :
    ((midGame X Good G true env).run S.rom S.noLogs).map (fun o => o.1.1)
      = S.idealClients X Good G false env := by
  have h1 := congrArg (PMF.map Prod.fst) (mid_pre X Good G env ([], []) S.noLogs)
  have h2 := run_kernel _ _ kern (kern_step X Good G) env ([], S.noLogs)
  simp only [kern, attach, PMF.pure_map, PMF.pure_bind] at h2
  simp only [PMF.map_comp] at h1
  rw [idealClients, ← h2, run_compose, PMF.map_comp]
  exact h1

end Sylvanite.Client
