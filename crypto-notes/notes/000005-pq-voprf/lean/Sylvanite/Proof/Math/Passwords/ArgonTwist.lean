import Sylvanite.Proof.Math.Passwords.ArgonTwistOwn
/-! Adding the value of the tied point to Argon2id changes nothing until an argument has two ties. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp Privacy
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α β ρ : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} (ω : Fns O (CR O fun _ : ℕ => Block)) (he : IsEmpty ef.E)

def twA (a : Arg) : O := ω (.inr (.inl a))
def twF (t : Triple) : O := ω (.inr (.inr (.inl t)))
def twG (t : Triple) : O := ω (.inl (.inr (.own t.1, t.2)))

noncomputable def entryOf : MQ ef blank → Option (Entry O)
  | .inl (.inr (.inr p)) => match dec (O := O) p with
    | some (.inr (.inl e)) => some (.inl e)
    | _ => none
  | .inr (.inl q) => some (.inr q.1)
  | _ => none

theorem noteC_eq (q l) : noteC ef blank q l = (entryOf q).toList ++ l := by
  rcases q with (e | b | p) | q | e <;> try rfl
  simp only [noteC, entryOf]; rcases dec (O := O) p with _ | _ | _ | _ <;> rfl

variable (ob) in
/-- The answer when a call on Argon2id gives `v`. -/
noncomputable def ansT (v : O) : ∀ q : MQ ef blank, MR ef blank q
  | .inl (.inl e) => he.elim e.1
  | .inl (.inr (.inl s)) => ω (.inl (.inl s))
  | .inl (.inr (.inr p)) => match dec (O := O) p with
    | some (.inl t) => twF ω t
    | some (.inr (.inl _)) => v
    | some (.inr (.inr p)) => ω (.inl (.inr p))
    | none => ω (.inl (.inr p))
  | .inr (.inl (u, _, z)) => ω (.inl (.inl (ins₂ z (ω (.inl (.inl (ins₁ ob (fun _ _ _ => ob v) u.2 (twF ω u.1))))))))
  | .inr (.inr n) => ω (.inr (.inr (.inr n)))

abbrev TQ' (ef : Effect O) (blank : O) := ((ef.model blank).E ⊕ Pw.X) ⊕ TQ O ℕ
abbrev TR' (ef : Effect O) (blank : O) : TQ' ef blank → Type :=
  SumR (SumR (ef.model blank).RE (RX O)) (TR O fun _ : ℕ => Block)

theorem run_cells {k : ∀ q : TQ' ef blank, ρ → PMF (TR' ef blank q × ρ)} (tw : ρ → Arg → O → O × ρ)
    (hx : ∀ x r, k (.inl (.inr x)) r = PMF.pure (ω (.inl x), r))
    (hf : ∀ t r, k (.inr (.inr (.inl t))) r = PMF.pure (twF ω t, r))
    (ht : ∀ a m r, k (.inr (.inl ⟨a, Equiv.addLeft m⟩)) r = PMF.pure (tw r a m))
    (hn : ∀ n r, k (.inr (.inr (.inr n))) r = PMF.pure (ω (.inr (.inr (.inr n))), r)) (q r) :
    (cells ef blank (envReal ef ob blank) q).run k r =
      let o := (entryOf q).elim (0, r) fun e => tw r (e.name ob (twF ω)) (e.mask (twG ω))
      PMF.pure (ansT ob ω he o.1 q, o.2) := by
  rcases q with (e | b | p) | ⟨u, n, z⟩ | e
  · exact he.elim e.1
  · simp [cells, alone, hx, entryOf, ansT]
  · simp only [cells, entryOf, ansT]
    rcases dec (O := O) p with _ | t | ⟨a, l, m⟩ | p <;>
      simp [rdT, alone, hon, Model.call, hx, hf, ht, Entry.name, Entry.mask]
  · simp [cells, envReal, rdT, blk, alone, hon, Model.call, hx, hf, ht, entryOf, ansT, Entry.name, Entry.mask, twG]
  · simp [cells, envReal, Model.call, hn, entryOf, ansT]

abbrev TL (O : Type) := Log Arg fun _ => Equiv.Perm O
noncomputable def twT (L : TL O) (a : Arg) (m : O) : O × TL O :=
  ((L.get a).getD (Equiv.addLeft m) (twA ω a), if (L.get a).isSome then L else ⟨a, Equiv.addLeft m⟩ :: L)

variable (ob) in
/-- A call with the log, under the first or under the given permutation. -/
noncomputable def hdT (q : MQ ef blank) (s : List (Entry O) × TL O) : PMF (MR ef blank q × List (Entry O) × TL O) :=
  let o := (entryOf q).elim (0, s.2) fun e => twT ω s.2 (e.name ob (twF ω)) (e.mask (twG ω))
  PMF.pure (ansT ob ω he o.1 q, noteC ef blank q s.1, o.2)
variable (ob) in
noncomputable def hdA (q : MQ ef blank) (l : List (Entry O)) : PMF (MR ef blank q × List (Entry O)) :=
  PMF.pure (ansT ob ω he ((entryOf q).elim 0 fun e => e.mask (twG ω) + twA ω (e.name ob (twF ω))) q, noteC ef blank q l)

theorem ev_twist (c : MA ef blank β) : ef.ev blank ω (Prod.fst <$> wrap twist (c.subst (cells ef blank (envReal ef ob blank))) []) =
    (c.run (hdT ob ω he) ([], [])).map Prod.fst := by
  simp only [Effect.ev, wrap, run_map, run_sim, run_subst, PMF.map_comp]
  refine run_fst_eq (fun (s : TL O × ef.τ) (s' : List (Entry O) × TL O) => s.1 = s'.2) ?_ c rfl
  rintro q ⟨L, t⟩ ⟨l, _⟩ rfl
  rw [run_cells ω he (fun (r : TL O × ef.τ) a m => ((twT ω r.1 a m).1, (twT ω r.1 a m).2, r.2))]
  · refine .pure ?_; cases entryOf q <;> exact ⟨rfl, rfl⟩
  all_goals
    intros
    simp [compose, alone, twist, Model.call, Effect.stepAt, Effect.lower, PMF.pure_map, twT, twA, twF]

theorem ev_readF (l : List (Entry O)) : ∃ φ, (∀ u, .inr u ∈ l → φ u.1 = twF ω u.1) ∧ ∀ t,
    (readF ef blank l).run (ef.stepAt blank ω) t = PMF.pure (φ, t) := by
  induction l with
  | nil => exact ⟨_, nofun, fun _ => rfl⟩
  | cons e l ih =>
    obtain ⟨φ, h, k⟩ := ih
    rcases e with e | u
    · exact ⟨φ, by simpa using h, k⟩
    · refine ⟨Function.update φ u.1 (twF ω u.1), fun u' m => ?_, fun t => ?_⟩
      · by_cases z : u'.1 = u.1
        · simp [z]
        · rw [Function.update_of_ne z]; exact h _ ((List.mem_cons.1 m).resolve_left fun e => z (by cases e; rfl))
      · simp [readF, Model.call, Effect.stepAt, Effect.lower, PMF.pure_map, twF]
        erw [k]; simp [PMF.pure_map]

theorem Clash.congr {φ φ' : Triple → O} {l : List (Entry O)} (h : ∀ u, .inr u ∈ l → φ u.1 = φ' u.1) :
    Clash ob φ l = Clash ob φ' l := by
  have : ∀ e ∈ l, e.name ob φ = e.name ob φ' := by
    rintro (e | u) m
    exacts [rfl, congrArg (argOf ob u) (h u m)]
  exact propext (exists_congr fun e => and_congr_right fun m => exists_congr fun e' => and_congr_right fun m' => by
    rw [this e m, this e' m'])

theorem ev_always (c : MA ef blank β) : ef.ev blank ω (flagged ef ob blank (envReal ef ob blank) c) =
    (c.run (hdA ob ω he) []).map fun o => (o.1, Clash ob (twF ω) o.2) := by
  have : ((via (always ef blank) ((logC ef blank c).subst (cells ef blank (envReal ef ob blank)))).run
      (ef.stepAt blank ω) ef.t₀).map Prod.fst = c.run (hdA ob ω he) [] := by
    simp only [via, logC, run_subst, run_sim, PMF.map_comp]
    rw [← PMF.map_id (c.run (hdA ob ω he) [])]
    refine close_zero ((run_lift_zero (fun (s : List (Entry O) × ef.τ) l => s.1 = l)
      ?_ c rfl).close fun _ _ e => Prod.ext e.1 e.2)
    rintro q ⟨l, t⟩ _ rfl
    simp only [compose, run_map, run_ask]
    rw [run_cells ω he (fun (r : ef.τ) a m => (m + twA ω a, r))]
    · simp only [PMF.pure_map]; refine .pure ?_; cases entryOf q <;> exact ⟨rfl, rfl⟩
    all_goals
      intros
      simp [alone, always, Model.call, Effect.stepAt, Effect.lower, PMF.pure_map, twA, twF]
  rw [← this]
  simp only [Effect.ev, flagged, run_bind, run_map, PMF.map_bind, PMF.map_comp]
  rw [PMF.map]
  refine congrArg _ (funext fun o => ?_)
  obtain ⟨φ, h, k⟩ := ev_readF (ef := ef) (blank := blank) ω o.1.2
  simp [k, PMF.pure_map, Clash.congr h]

def Mism (l : List (Entry O)) : Prop :=
  ∃ e ∈ l, ∃ e' ∈ l, e.name ob (twF ω) = e'.name ob (twF ω) ∧ e.mask (twG ω) ≠ e'.mask (twG ω)
def Same (s : List (Entry O) × TL O) (l : List (Entry O)) : Prop := s.1 = l ∧
  ∀ a p, s.2.get a = some p → ∃ e ∈ l, e.name ob (twF ω) = a ∧ p = Equiv.addLeft (e.mask (twG ω))

theorem step_same (q : MQ ef blank) (s l) (h : Same (ob := ob) ω s l) : ∃ o o', hdT ob ω he q s = PMF.pure o ∧ hdA ob ω he q l = PMF.pure o' ∧
    ((o.2.1 = o'.2 ∧ Mism (ob := ob) ω o'.2) ∨ (o.1 = o'.1 ∧ Same (ob := ob) ω o.2 o'.2)) := by
  obtain ⟨l, L⟩ := s
  obtain ⟨rfl, h⟩ := h
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [noteC_eq]
  cases entryOf q with
  | none => exact .inr ⟨rfl, rfl, h⟩
  | some e =>
    simp only [Option.elim, twT, Option.toList, List.singleton_append]
    cases z : L.get (e.name ob (twF ω)) with
    | none =>
      refine .inr ⟨rfl, rfl, fun a p k => ?_⟩
      by_cases y : e.name ob (twF ω) = a
      · subst y; exact ⟨e, .head _, rfl, by simpa [Log.get] using k.symm⟩
      · obtain ⟨e', m, k⟩ := h a p (by simpa [Log.get, List.dlookup, y] using k)
        exact ⟨e', .tail _ m, k⟩
    | some p =>
      obtain ⟨e', m, n, rfl⟩ := h _ _ z
      by_cases y : e'.mask (twG ω) = e.mask (twG ω)
      · exact .inr ⟨by simp [y], rfl, fun a p k => (h a p k).imp fun _ k => ⟨.tail _ k.1, k.2⟩⟩
      · exact .inl ⟨trivial, e', .tail _ m, e, .head _, n, y⟩

theorem clash_of {k l l' : List (Entry O)} (m : Mism (ob := ob) ω k) (h : k <:+ l) (h' : k <:+ l') (p : Proper (twG ω) l) :
    Clash ob (twF ω) l' := by
  obtain ⟨e, a, e', b, n, y⟩ := m
  exact ⟨e, h'.subset a, e', h'.subset b, n, fun t => y (by rw [p e (h.subset a), p e' (h.subset b), t])⟩

theorem own_ans (v) (q : MQ ef blank) (l) : Own ef blank (twG ω) q l (ansT ob ω he v q) (noteC ef blank q l) := by
  refine ⟨rfl, ?_⟩
  split
  · simp only [ansT, dec_own]; rfl
  · trivial

theorem twist_step (hp : Plain ef ob) {b} (A : Adv (argM M) Leak Op Op.Ans α)
    (E : α × GS ef ob blank (codedSim ef ob blank X) → Prop) :
    let c := top ef ob blank hard S (codedSim ef ob blank X) ver shape rates π true b A
    Pr (run₂ ef ob blank c) (fun o => E o ∧ ¬ o.2.aux.spent) ≤
      Pr (run₃ ef ob blank c) (fun o => (E o.1 ∧ ¬ o.1.2.aux.spent) ∨ o.2) ∧
    Pr (run₃ ef ob blank c) (fun o => (E o.1 ∧ ¬ o.1.2.aux.spent) ∧ ¬ o.2) ≤
      Pr (run₂ ef ob blank c) fun o => E o ∧ ¬ o.2.aux.spent := by
  intro c
  have he := hp.empty
  have suf : ∀ q (k l : List (Entry O)), k <:+ l → k <:+ noteC ef blank q l := fun q k l h => by
    rw [noteC_eq]; exact h.trans (List.suffix_append ..)
  have bT : ∀ ω k (q : MQ ef blank) (s : List (Entry O) × TL O), Mism (ob := ob) ω k ∧ k <:+ s.1 → ∀ o ∈ (hdT ob ω he q s).support,
      Mism (ob := ob) ω k ∧ k <:+ o.2.1 := fun ω k q s h o ho => by
    cases (PMF.mem_support_pure_iff ..).1 ho; exact ⟨h.1, suf _ _ _ h.2⟩
  have bA : ∀ ω k (q : MQ ef blank) l, k <:+ l → ∀ o ∈ (hdA ob ω he q l).support, k <:+ o.2 := fun ω k q s h o ho => by
    cases (PMF.mem_support_pure_iff ..).1 ho; exact suf _ _ _ h
  have s0 : ∀ ω, Same (ob := ob) ω ([], []) [] := fun ω => ⟨rfl, fun _ _ k => by simp [Log.get] at k⟩
  rw [run₂, ← twist_eq, run₃]
  refine ⟨(transfer₁ fun ω => ?_).trans_eq (add_zero _), (transfer₁ fun ω => ?_).trans_eq (add_zero _)⟩ <;>
    rw [ev_twist ω he, ev_always ω he, Pr_map, Pr_map]
  · refine ((run_until_same (Same ω) _ _ (bT ω) (bA ω) (fun q s l h => ?_) c (s0 ω)).mono_support
      (Ψ := fun o o' => (o.1 = o'.1) ∨ (¬ o.1.2.aux.spent → Clash ob (twF ω) o'.2)) fun o ho o' _ h => ?_).pr_le
      fun o o' h e => h.elim (fun h => .inl (h ▸ e)) fun h => .inr (h e.2)
    · obtain ⟨o, o', e, e', h⟩ := step_same ω he q s l h
      rw [e, e']; refine .pure ?_
      exact h.imp_left fun h => ⟨_, ⟨h.2, h.1 ▸ List.suffix_rfl⟩, List.suffix_rfl⟩
    · refine h.symm.imp And.left fun ⟨k, h, h'⟩ n => clash_of ω h.1 h.2 h' ?_
      exact (top_proper he b A).run (hdT ob ω he) Prod.fst (fun q t o ho => by
        cases (PMF.mem_support_pure_iff ..).1 ho; exact own_ans ..) o ho n
  · refine ((run_until_same (fun l s => Same ω s l) _ _ (bA ω) (bT ω) (fun q l s h => ?_) c (s0 ω)).mono_support
      (Ψ := fun o o' => (o.1 = o'.1) ∨ (¬ o.1.2.aux.spent → Clash ob (twF ω) o.2)) fun o ho o' _ h => ?_).pr_le
      fun o o' h e => h.elim (fun h => h ▸ e.1) fun h => absurd (h e.1.2) e.2
    · obtain ⟨o, o', e, e', h⟩ := step_same ω he q s l h
      rw [e, e']; refine .pure ?_
      rcases h with h | h
      exacts [.inl ⟨_, List.suffix_rfl, h.2, h.1 ▸ List.suffix_rfl⟩, .inr ⟨h.1.symm, h.2⟩]
    · refine h.symm.imp And.left fun ⟨k, h', h⟩ n => clash_of ω h.1 h' h' ?_
      exact (top_proper he b A).run (hdA ob ω he) id (fun q t o ho => by
        cases (PMF.mem_support_pure_iff ..).1 ho; exact own_ans ..) o ho n

end Sylvanite.Pw.Raid.Argon
