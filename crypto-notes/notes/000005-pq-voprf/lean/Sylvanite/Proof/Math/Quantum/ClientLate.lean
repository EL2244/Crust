import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.Basic
/-! Clients without short keys, and coins of a session that may be drawn when it finishes. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R}

theorem serve_kernel {G σ σ' τ : Type} {RG : G → Type} {H : ∀ q, R q}
    (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {h' : ∀ q, σ' → Comp Q R (RG q × σ')} (κ : σ → PMF σ')
    (step : ∀ q s, ((h q s).eval H).bind (fun o => (κ o.2).map (o.1, ·)) =
      (κ s).bind fun s' => (h' q s').eval H) (A : M.Adv G RG α) {s s'} (hs : κ s = PMF.pure s') :
    (M.at H e t₀).run (Prod.fst <$> serve h A s) = (M.at H e t₀).run (Prod.fst <$> serve h' A s') := by
  have := run_kernel (h := exec (M := M.at H e t₀) fun q s => hon (h q s))
    (h' := exec (M := M.at H e t₀) fun q s => hon (h' q s))
    (fun s : σ × τ => (κ s.1).map (·, s.2)) (fun _ => True) (by simp) (by
      rintro (q | q) ⟨s, t⟩ -
      · simp only [exec, PMF.bind_map, PMF.map_comp, Function.comp_def]
        simp only [PMF.map, Function.comp_def]; exact PMF.bind_comm ..
      · have := congrArg (PMF.map fun o : RG q × σ' => (o.1, o.2, t)) (step q s)
        have e1 := fun s => at_hon' H e t₀ (h q s) t
        have e2 := fun s => at_hon' H e t₀ (h' q s) t
        simp only [PMF.bind_map, Function.comp_def, exec]
        simp only [e1, e2]
        simpa only [PMF.bind_map, PMF.map_comp, PMF.map_bind, Function.comp_def] using this) A (s, t₀) trivial
  have := congrArg (PMF.map Prod.fst) this
  simp only [hs, PMF.pure_map, PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def] at this
  rw [run_map' (M := M.at H e t₀), run_map' (M := M.at H e t₀), at_run, at_run, serve_eq_drive,
    serve_eq_drive]
  erw [run_drive (M := M.at H e t₀), run_drive (M := M.at H e t₀)]
  simp only [PMF.map_comp, Function.comp_def]
  refine Eq.trans ?_ this
  exact congrArg _ (funext fun a => (PMF.map_const ..).symm)

/-- Draws `κ` for every session. -/
noncomputable def attachAll {m a b : Type} (κ : a → PMF b) :
    List (Option (m × a)) → PMF (List (Option (m × b)))
  | [] => PMF.pure []
  | none :: l => (attachAll κ l).map (none :: ·)
  | some x :: l => (κ x.2).bind fun y => (attachAll κ l).map (some (x.1, y) :: ·)

section attach
variable {m a b : Type} (κ : a → PMF b)

theorem attachAll_append (l l' : List (Option (m × a))) : attachAll κ (l ++ l') =
    (attachAll κ l).bind fun t => (attachAll κ l').map (t ++ ·) := by
  induction l with
  | nil => simp only [attachAll, List.nil_append, PMF.pure_bind]; exact (PMF.map_id _).symm
  | cons x l ih => cases x <;>
    simp [attachAll, ih, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

theorem attachAll_set {l : List (Option (m × a))} {j} (hj : j < l.length) (x : m × a) :
    attachAll κ (l.set j (some x)) =
      (κ x.2).bind fun y => (attachAll κ l).map (·.set j (some (x.1, y))) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons z l ih =>
    cases j with
    | zero => cases z <;>
      simp [attachAll, PMF.map_bind, PMF.map_comp, Function.comp_def]
    | succ j =>
      have := ih (j := j) (by simpa using hj)
      cases z with
      | none => simp [attachAll, this, PMF.map_bind, PMF.map_comp, Function.comp_def]
      | some z =>
        simp only [List.set_cons_succ, attachAll, this, PMF.map_bind, PMF.map_comp,
          Function.comp_def]
        exact PMF.bind_comm ..

theorem attachAll_length {l : List (Option (m × a))} :
    ∀ t ∈ (attachAll κ l).support, t.map Option.isSome = l.map Option.isSome := by
  induction l with
  | nil => simp [attachAll]
  | cons x l ih =>
    cases x <;> simp only [attachAll, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    · rintro _ ⟨u, hu, rfl⟩; simp [ih u hu]
    · rintro _ ⟨_, -, u, hu, rfl⟩; simp [ih u hu]
end attach

def Clients.withSessions {CK St St' : Type} (s : Clients CK St)
    (l : List (Option ((Bytes × Bytes × List Bytes) × St'))) : Clients CK St' :=
  ⟨s.keys, l, s.valid, s.short, s.pinned, s.accepted, s.rejected⟩

namespace Scheme
variable (S : Scheme Q R Leak)

/-- The clients, with short keys refused. -/
def fullOnly : ∀ q : Cli (List Bytes), S.Clients → Comp Q R (q.Ans Leak × S.Clients)
  | .load (.short ..), s => .pure (([], none), { s with keys := s.keys ++ [none] })
  | q, s => S.clients ⊤ q s

theorem serve_fullOnly {A : Env M Leak α} (h : Calls A Cli.wShort 0) (s) :
    serve (S.clients ⊤) A s = serve S.fullOnly A s := by
  induction A generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b (Cost.of_sample h b) s)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := Cost.of_query h
    have ih' : ∀ r s, serve (S.clients ⊤) (k r) s = serve S.fullOnly (k r) s := fun r s =>
      ih r (Cost.mono (h2 r) (by simp)) s
    unfold serve at ih' ⊢
    rw [sim_query, sim_query]
    simp only [ih']
    rcases q with q | (_ | _) | _ | _ <;> first | rfl | simp [Cli.wShort] at h1

/-- `S` with other sessions. -/
abbrev sessions {St : Type}
    (b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St)))
    (f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)) : Scheme Q R Leak :=
  { S with St := St, blind := b, finalize := f }

variable {St St' : Type} {b b' f f'} (κ : St → PMF St') {H : ∀ q, R q}

theorem late_coins
    (hb : ∀ k t xs, (b' k t xs).eval H = ((b k t xs).eval H).bind fun o =>
      o.2.elim (PMF.pure (o.1, none)) fun r => (κ r.2).map fun y => (o.1, some (r.1, y)))
    (hf : ∀ st r, ((f st r).eval H).bind (fun o => (κ o.2).map (o.1, ·)) =
      (κ st).bind fun y => (f' y r).eval H)
    {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) (A : Env M Leak α) :
    (M.at H e t₀).run (Prod.fst <$> serve (S.sessions (St := St) b f).fullOnly A {}) =
      (M.at H e t₀).run (Prod.fst <$> serve (S.sessions (St := St') b' f').fullOnly A {}) := by
  refine serve_kernel e t₀ (fun s => (attachAll κ s.sessions).map s.withSessions) ?_ A
    (by simp [attachAll, PMF.pure_map, Clients.withSessions])
  rintro ((⟨pk, ref⟩ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩) s
  · simp only [fullOnly, clients, eval_bind, pure_def, eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_comm]; rfl
  · simp only [fullOnly, eval_pure, PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · simp only [fullOnly, clients, PMF.bind_map, Function.comp_def, Clients.withSessions]
    rcases s.keys[k]? with _ | _ | ck
    · simp only [pure_def, eval_pure, PMF.pure_bind, attachAll_append, attachAll, PMF.pure_map,
        PMF.map_bind]; rfl
    · simp only [pure_def, eval_pure, PMF.pure_bind, attachAll_append, attachAll, PMF.pure_map,
        PMF.map_bind]; rfl
    simp only [eval_bind, pure_def, eval_pure, hb, PMF.bind_bind, PMF.pure_bind, attachAll_append]
    rw [PMF.bind_comm]
    congr 1; funext o
    rcases o with ⟨l, _ | o⟩ <;>
      simp [attachAll, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, PMF.map_comp] <;>
      rfl
  · have hr : ∀ n : ℕ, ¬ (⊤ : ℕ∞) ≤ n := by simp
    simp only [fullOnly, clients, PMF.bind_map, Function.comp_def, hr, if_false]
    have hl := fun t ht => congrArg (·[j]?) (attachAll_length κ (l := s.sessions) t ht)
    simp only [List.getElem?_map] at hl
    rcases e : s.sessions[j]? with _ | _ | ⟨a, st⟩
    iterate 2
      simp only [pure_def, eval_pure, PMF.pure_bind, PMF.map_comp]
      refine (bind_congr_support _ fun t ht => ?_).symm
      have := hl t ht
      rw [e] at this
      rcases e' : t[j]? with _ | _ | _ <;> simp [e'] at this <;> simp [Clients.withSessions, e']
    obtain ⟨hj, e'⟩ := List.getElem?_eq_some_iff.1 e
    have hs : attachAll κ s.sessions = _ := (congrArg _ (by rw [← e', List.set_getElem_self])).trans
      (attachAll_set κ hj (a, st))
    have hF : ∀ {γ : Type} (F : (Leak × Option (List Bytes)) × St' → PMF γ),
        ((f st r).eval H).bind (fun o => (κ o.2).bind fun y => F (o.1, y)) =
          (κ st).bind fun y => ((f' y r).eval H).bind F := fun F => by
      simpa [PMF.bind_map, Function.comp_def] using congrArg (·.bind F) (hf st r)
    conv_rhs => rw [hs]
    simp only [eval_bind, pure_def, eval_pure, PMF.bind_bind, PMF.pure_bind, attachAll_set κ hj,
      PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine (hF fun o => (attachAll κ s.sessions).map fun t => (([o.1.1], o.1.2),
      (⟨s.keys, t.set j (some (a, o.2)), s.valid, s.short, s.pinned,
        s.accepted ++ o.1.2.toList.map fun y => ⟨a.1, a.2.1, a.2.2, y⟩,
        s.rejected + if o.1.2.isSome then 0 else 1⟩ : Final.Clients S.CK St'))).trans ?_
    congr 1; funext y
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
    refine bind_congr_support _ fun t ht => ?_
    have : j < t.length := by
      have := congrArg List.length (attachAll_length κ t ht)
      simp only [List.length_map] at this; omega
    simp [Clients.withSessions, this]

end Scheme
end Sylvanite.Final
