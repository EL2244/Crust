import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Passwords.ToolsLazy
import Sylvanite.Proof.Math.Passwords.ToolsRename
import Sylvanite.Proof.Math.Passwords.Hide
import Sylvanite.Proof.Math.Passwords.LawsMore
import Sylvanite.Proof.Math.Passwords.BridgeCost
/-! Two programs under a fixed oracle, equal until the reads of the first one clash. -/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Privacy

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} (ob : O → Bytes) {α β γ δ : Type}

abbrev Lg (O : Type) := List (Σ q : X, RX O q)
def Clash1 (l : Lg O) : Prop :=
  ∃ s b s' b', ⟨.inl s, b⟩ ∈ l ∧ ⟨.inl s', b'⟩ ∈ l ∧ s ≠ s' ∧ first num(digestBytes) b = first num(digestBytes) b'
def Clash2 (l : Lg O) : Prop :=
  ∃ p y p' y', ⟨.inr p, y⟩ ∈ l ∧ ⟨.inr p', y'⟩ ∈ l ∧ p ≠ p' ∧ ob y = ob y'
def Zero (l : Lg O) : Prop := ∃ s b, ⟨.inl s, b⟩ ∈ l ∧ first num(digestBytes) b = List.replicate num(digestBytes) 0
def Bad (l : Lg O) : Prop := Clash1 l ∨ Clash2 ob l ∨ Zero l

omit [Fintype O] [Nonempty O] in
theorem Bad.mono {l l' : Lg O} (h : Bad ob l) (e : l ⊆ l') : Bad ob l' := by
  rcases h with ⟨s, b, s', b', x, y, z⟩ | ⟨s, b, s', b', x, y, z⟩ | ⟨s, b, x, z⟩
  exacts [.inl ⟨s, b, s', b', e x, e y, z⟩, .inr (.inl ⟨s, b, s', b', e x, e y, z⟩), .inr (.inr ⟨s, b, e x, z⟩)]

def add {E : Type} {RE : E → Type} : ∀ q : E ⊕ X, SumR RE (RX O) q → Lg O → Lg O
  | .inl _, _, l => l
  | .inr x, a, l => ⟨x, a⟩ :: l

/-- The program with the list of its classical reads. -/
def trace (c : (ef.model blank).Prog α) (l : Lg O) : (ef.model blank).Prog (α × Lg O) :=
  c.sim (fun q l => (fun a => (a, add q a l)) <$> Comp.ask q) l

theorem trace_fst (c : (ef.model blank).Prog α) (l) : Prod.fst <$> trace c l = c := by
  induction c generalizing l with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext fun r => ih r _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun r => ih r _)

theorem trace_cost {w} {c : (ef.model blank).Prog α} {n} (h : SCost w c n) (l) : SCost w (trace c l) n :=
  (SP.sim (fun _ => True) (fun q _ _ => (SP.ask q).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl) h trivial).mono
    fun _ _ => trivial

abbrev Fn0 (O : Type) := Fns O (P := Empty) fun _ => Unit
variable (ω : Fn0 O)

inductive PR (Φ : α → β → Lg O → Prop) : Lg O → (ef.model blank).Prog α → (ef.model blank).Prog β → Prop
  | pure {l a b} : Φ a b l → PR Φ l (.pure a) (.pure b)
  | eff {l} (e) {k k'} : (∀ r, PR Φ l (k r) (k' r)) → PR Φ l (.query (.inl e) k) (.query (.inl e) k')
  | left {l} (x) {k c'} : PR Φ (⟨x, ω (.inl x)⟩ :: l) (k (ω (.inl x))) c' → PR Φ l (.query (.inr x) k) c'
  | right {l} (x) {c k'} : PR Φ l c (k' (ω (.inl x))) → PR Φ l c (.query (.inr x) k')
  | coin {l} {ι : Type} (p : PMF ι) {k k'} : (∀ r ∈ p.support, PR Φ l (k r) (k' r)) →
      PR Φ l (.sample p k) (.sample p k')
  | coinL {l} {ι : Type} (p : PMF ι) {k c'} : (∀ r ∈ p.support, PR Φ l (k r) c') → PR Φ l (.sample p k) c'
  | bad {l c c'} : Bad ob l → PR Φ l c c'

variable {ob ω}
namespace PR
variable {Φ : α → β → Lg O → Prop} {l : Lg O} {c : (ef.model blank).Prog α} {c' : (ef.model blank).Prog β}

theorem bind {Ψ : γ → δ → Lg O → Prop} {f : α → (ef.model blank).Prog γ} {f' : β → (ef.model blank).Prog δ}
    (h : PR ob ω Φ l c c') (hf : ∀ a b l', l ⊆ l' → Φ a b l' → PR ob ω Ψ l' (f a) (f' b)) :
    PR ob ω Ψ l (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ _ (List.Subset.refl _) h
  | eff e _ ih => exact .eff e fun r => ih r hf
  | left x _ ih => exact .left x (ih fun a b l' e => hf a b l' (List.Subset.trans (List.subset_cons_self ..) e))
  | right x _ ih => exact .right x (ih hf)
  | coin p _ ih => exact .coin p fun r e => ih r e hf
  | coinL p _ ih => exact .coinL p fun r e => ih r e hf
  | bad h => exact .bad h

theorem mono {Ψ} (h : PR ob ω Φ l c c') (hf : ∀ a b l', l ⊆ l' → Φ a b l' → Ψ a b l') : PR ob ω Ψ l c c' := by
  simpa using h.bind (f := Pure.pure) (f' := Pure.pure) fun a b l' e x => .pure (hf a b l' e x)

theorem map {Ψ : γ → δ → Lg O → Prop} {f : α → γ} {f' : β → δ} (h : PR ob ω Φ l c c')
    (hf : ∀ a b l', l ⊆ l' → Φ a b l' → Ψ (f a) (f' b) l') : PR ob ω Ψ l (f <$> c) (f' <$> c') :=
  h.bind fun a b l' e x => .pure (hf a b l' e x)

theorem of_bis {Φ : α → β → Prop} (h : Bis Φ c c') (l) : PR ob ω (fun a b _ => Φ a b) l c c' := by
  induction h generalizing l with
  | pure h => exact .pure h
  | query q _ ih => rcases q with e | x; exacts [.eff e fun r => ih r _, .left x (.right x (ih _ _))]
  | sample p _ ih => exact .coin p fun r _ => ih r _

theorem sim {Q σ τ : Type} {R : Q → Type} {h : ∀ q, σ → (ef.model blank).Prog (R q × σ)}
    {h' : ∀ q, τ → (ef.model blank).Prog (R q × τ)} (I : σ → τ → Lg O → Prop)
    (hI : ∀ q s t l, I s t l → PR ob ω (fun o o' l => o.1 = o'.1 ∧ I o.2 o'.2 l) l (h q s) (h' q t))
    (c : Comp Q R α) {s t l} (h0 : I s t l) :
    PR ob ω (fun o o' l => o.1 = o'.1 ∧ I o.2 o'.2 l) l (c.sim h s) (c.sim h' t) := by
  induction c generalizing s t l with
  | pure a => exact .pure ⟨rfl, h0⟩
  | query q k ih => exact (hI q s t l h0).bind fun o o' l' _ e => e.1 ▸ ih o.1 e.2
  | sample p k ih => exact .coin p fun r _ => ih r h0
end PR

variable (ω) in
noncomputable def base (q : (ef.model blank).E ⊕ X) (t : ef.τ) := ef.stepAt blank ω (.inl q) t

theorem base_inr (x t) : base (ef := ef) (blank := blank) ω (.inr x) t = PMF.pure (ω (.inl x), t) := by
  simp [base, Effect.stepAt, Effect.lower, PMF.pure_map]

theorem ev_alone (c : (ef.model blank).Prog α) :
    ef.ev blank ω (alone c) = (c.run (base ω) ef.t₀).map Prod.fst := by
  rw [Effect.ev, alone, run_subst]; congr 2; funext q t; exact run_ask ..

theorem trace_query (q) (k : _ → (ef.model blank).Prog α) (l) :
    trace (.query q k) l = .query q fun a => trace (k a) (add q a l) := rfl

theorem trace_sub (c : (ef.model blank).Prog α) (l) : (trace c l).All fun o => l ⊆ o.2 := by
  induction c generalizing l with
  | pure a => exact .pure _ (List.Subset.refl _)
  | query q k ih =>
    exact .query _ _ fun r => (ih r _).mono fun _ e => by
      cases q; exacts [e, List.Subset.trans (List.subset_cons_self ..) e]
  | sample p k ih => exact .sample _ _ fun r _ => ih r _

theorem PR.lift {Φ : α → β → Lg O → Prop} {l c c'} (h : PR (ef := ef) (blank := blank) ob ω Φ l c c') (t) :
    Lift (fun o o' => Bad ob o.1.2 ∨ Φ o.1.1 o'.1 o.1.2) 0 ((trace c l).run (base ω) t) (c'.run (base ω) t) := by
  induction h generalizing t with
  | pure h => exact .pure (.inr h)
  | eff e _ ih => exact Lift.bind_same _ fun o _ => ih o.1 o.2
  | left x _ ih => rw [trace_query, run_query, base_inr, PMF.pure_bind]; exact ih t
  | right x _ ih => rw [run_query, base_inr, PMF.pure_bind]; exact ih t
  | coin p _ ih => exact Lift.bind_same _ fun r e => ih r e t
  | coinL p _ ih => exact Lift.bind_left fun r e => ih r e t
  | bad h => exact .of_forall fun o ho _ _ => .inl (h.mono ob ((trace_sub _ _).run _ _ o ho))

/-- The recorded answers are those of the oracle. -/
theorem trace_cons (c : (ef.model blank).Prog α) (l) (hl : ∀ e ∈ l, e.2 = ω (.inl e.1)) (t) :
    ∀ o ∈ ((trace c l).run (base ω) t).support, ∀ e ∈ o.1.2, e.2 = ω (.inl e.1) := by
  induction c generalizing l t with
  | pure a => intro o ho; simp [trace] at ho; subst ho; exact hl
  | query q k ih =>
    intro o ho
    rw [trace_query, run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨r, hr, ho⟩ := ho
    refine ih _ _ ?_ _ o ho
    rcases q with e | x
    · exact hl
    · rw [base_inr] at hr; cases (PMF.mem_support_pure_iff ..).1 hr
      exact List.forall_mem_cons.2 ⟨rfl, hl⟩
  | sample p k ih =>
    intro o ho
    obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih r l hl t o ho

theorem run_le {c : (ef.model blank).Prog α} {c' : (ef.model blank).Prog β} {E E'}
    (h : ∀ ω : Fn0 O, Pr ((c.run (base ω) ef.t₀).map Prod.fst) E ≤ Pr ((c'.run (base ω) ef.t₀).map Prod.fst) E') :
    Pr ((ef.model blank).run c) E ≤ Pr ((ef.model blank).run c') E' := by
  rw [← runP_alone (RP := fun _ : Empty => Unit), ← runP_alone (RP := fun _ : Empty => Unit)]
  simpa using transfer₁ (ε := 0) fun ω => by simpa only [ev_alone, add_zero] using h ω

theorem close_of_pr {c c' : (ef.model blank).Prog α}
    (h : ∀ ω : Fn0 O, PR ob ω (fun a b _ => a = b) [] c c') :
    Close (Pr ((ef.model blank).run (trace c [])) fun o => Bad ob o.2)
      ((ef.model blank).run c) ((ef.model blank).run c') := by
  intro E
  simp only [← runP_alone (RP := fun _ : Empty => Unit)]
  have k := fun ω : Fn0 O => ((h ω).lift ef.t₀).close_bad_left (u := fun o => o.1.1) (v := Prod.fst)
    (bad := fun o => Bad ob o.1.2) (fun _ _ e => e) E
  have e : ∀ ω : Fn0 O, ((trace c []).run (base ω) ef.t₀).map (fun o => o.1.1) = ef.ev blank ω (alone c) := fun ω => by
    conv_rhs => rw [← trace_fst c [], ev_alone, run_map, PMF.map_comp]
    rfl
  constructor
  all_goals
    rw [← add_zero (_ + _)]
    refine transfer₂ fun ω => ?_
    have := k ω
    simp only [e, zero_add, add_zero, ev_alone c', ev_alone (trace c []), Pr_map _ (Prod.fst : (α × Lg O) × _ → _)] at this ⊢
  exacts [this.1, this.2]

/-- A finder reads what the run recorded. -/
theorem find_le {c : (ef.model blank).Prog α} {P : Lg O → Prop} (k : Lg O → (ef.model blank).Prog β) {E}
    (h : ∀ (ω : Fn0 O) l t, (∀ e ∈ l, e.2 = ω (.inl e.1)) → P l → ∀ o ∈ ((k l).run (base ω) t).support, E o.1) :
    Pr ((ef.model blank).run (trace c [])) (fun o => P o.2) ≤
      Pr ((ef.model blank).run (trace c [] >>= fun o => k o.2)) E := by
  classical
  refine run_le fun ω => ?_
  rw [run_bind, Pr_map, Pr_map, pr_eq_ex, pr_bind_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with p
  · rw [pr_eq_ex]
    exact (ex_const ((k o.1.2).run (base ω) o.2) 1).ge.trans
      (ex_mono _ fun x hx => (if_pos (h ω _ _ (trace_cons c [] (by simp) _ o ho) p x hx)).ge)
  · exact zero_le

theorem run_pruned {c : (ef.model blank).Prog α} (g : Lg O → β) (k : β → (ef.model blank).Prog γ) :
    (ef.model blank).run (trace c [] >>= fun o => k (g o.2)) =
      (ef.model blank).run (((fun o => g o.2) <$> (trace c []).prune) >>= k) := by
  simp only [Model.run, map_def, bind_assoc', pure_bind', run_bind, Comp.run_prune]

theorem run_read (x : X) (f : RX O x → β) (t) :
    (hon (f <$> Comp.ask x) : (ef.model blank).Prog β).run (base ω) t = PMF.pure (f (ω (.inl x)), t) := by
  change (base ω (.inr x) t).bind _ = _
  rw [base_inr, PMF.pure_bind]; rfl

theorem pair_le {S : Type} {ι : S → X} {f : ∀ s, RX O (ι s) → Bytes} {loss} (hC : Coll (ef.model blank) ι f loss)
    {P : Lg O → Prop} (g : Lg O → S × S) (hg : ∀ l, P l → (g l).1 ≠ (g l).2 ∧
      ∃ a b, ⟨ι (g l).1, a⟩ ∈ l ∧ ⟨ι (g l).2, b⟩ ∈ l ∧ f _ a = f _ b)
    {c : (ef.model blank).Prog α} {T} (hc : SCost (Sum.elim (ef.model blank).cost fun _ => 1) c T) :
    Pr ((ef.model blank).run (trace c [])) (fun o => P o.2) ≤ loss T := by
  let k (s : S × S) : (ef.model blank).Prog ((S × S) × Bytes × Bytes) := do
    let a ← hon (f s.1 <$> Comp.ask (ι s.1))
    let b ← hon (f s.2 <$> Comp.ask (ι s.2))
    Pure.pure (s, a, b)
  refine (find_le (fun l => k (g l)) (E := fun o => o.1.1 ≠ o.1.2 ∧ o.2.1 = o.2.2) fun ω l t hl p o ho => ?_).trans
    ((congrArg (Pr · _) (run_pruned g k)).trans_le (hC _ T ((trace_cost hc []).prune.map _)))
  obtain ⟨ne, a, b, x, y, e⟩ := hg l p
  dsimp only [k] at ho
  erw [run_bind, run_read, PMF.pure_bind, run_bind, run_read, PMF.pure_bind, run_pure, PMF.mem_support_pure_iff] at ho
  subst ho
  exact ⟨ne, by rw [← hl _ x, ← hl _ y]; exact e⟩

open Classical in
theorem zero_le' {L : Loss} (hL : Laws (ef.model blank) L)
    {c : (ef.model blank).Prog α} {T} (hc : SCost (Sum.elim (ef.model blank).cost fun _ => 1) c T) :
    Pr ((ef.model blank).run (trace c [])) (fun o => Zero o.2) ≤ L.search T (1 / 2 ^ num(digestBits)) := by
  let g (l : Lg O) : Bytes := if h : Zero l then h.choose else default
  let k (s : Bytes) : (ef.model blank).Prog (Bytes × Block) := hon ((s, ·) <$> Comp.ask (R := RX O) (.inl s))
  have := hL.search (P := Empty) (RP := fun _ => Unit) (fun _ b => first num(digestBytes) b = List.replicate num(digestBytes) 0) (1 / 2 ^ num(digestBits))
    (fun _ => pr_first (by decide) _) (alone ((fun o => g o.2) <$> (trace c []).prune)) T
    (Cost.subst (fun q => Cost.ask (R := SumR (SumR (ef.model blank).RE (RX O)) fun _ : Empty => Unit) (.inl q))
      ((trace_cost hc []).prune.map _))
  refine (find_le (fun l => k (g l)) (E := fun o => first num(digestBytes) o.2 = List.replicate num(digestBytes) 0)
    fun ω l t hl p o ho => ?_).trans ((congrArg (Pr · _) ?_).trans_le this)
  · obtain ⟨b, x, e⟩ := p.choose_spec
    simp only [k, g, dif_pos p] at ho
    erw [run_read (.inl p.choose), PMF.mem_support_pure_iff] at ho
    subst ho
    exact (hl _ x) ▸ e
  · rw [run_pruned g k, ← runP_alone (RP := fun _ : Empty => Unit), alone_bind]; rfl

open Classical in
theorem bad_le {L : Loss} (hL : Laws (ef.model blank) L) {lossP} (hP : CollP (ef.model blank) ob lossP)
    {c : (ef.model blank).Prog α} {T} (hc : SCost (Sum.elim (ef.model blank).cost fun _ => 1) c T) :
    Pr ((ef.model blank).run (trace c [])) (fun o => Bad ob o.2) ≤
      L.coll T + lossP T + L.search T (1 / 2 ^ num(digestBits)) := by
  refine (Pr_or ..).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ ((Pr_or ..).trans (add_le_add ?_ (zero_le' hL hc)))
  · refine pair_le hL.collH (P := Clash1) (fun l => if h : Clash1 l then
      (h.choose, h.choose_spec.choose_spec.choose) else default) (fun l p => ?_) hc
    obtain ⟨b', x, y, ne, e⟩ := p.choose_spec.choose_spec.choose_spec
    rw [dif_pos p]; exact ⟨ne, _, _, x, y, e⟩
  · refine pair_le hP (P := Clash2 ob) (fun l => if h : Clash2 ob l then
      (h.choose, h.choose_spec.choose_spec.choose) else ((.own 0, [], []), (.own 0, [], []))) (fun l p => ?_) hc
    obtain ⟨b', x, y, ne, e⟩ := p.choose_spec.choose_spec.choose_spec
    rw [dif_pos p]; exact ⟨ne, _, _, x, y, e⟩

end Sylvanite.Pw.Obl
