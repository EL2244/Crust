import ExactSeeds.Robust.Proof.Join.RunDefs
/-! # The rules of runs and audits on both sides, for one ask and for a list of replies -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Engine (memory)
open ExactSeeds.Proof (leaves_then leaves_map leaves_mono)
open Robust.Proof (challenges_eq act_joined startAt)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {φ : ℕ → ℕ} {reqs : List (BatchReq Γ.N)}
  {i : G.H} {p p' p'' : Local Γ} {st st' st'' : Robust.State Γ (Held ρ)}

theorem RunReady.ruled (h : RunReady H a s φ reqs i p st) : Ruled H a s φ reqs i p st p st :=
  ⟨h, fun u l => ⟨u, l, rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, fun _ => .inl, fun _ => .inl⟩
/-- A party that has started a run on a request keeps this record. -/
theorem Ruled.started (h : RunReady H a s φ reqs i p st) (k : Ruled H a s φ reqs i p st p' st') {j r}
    (t : ∃ x ∈ (st.party j).runs, x.req = r) : ∃ x ∈ (st'.party j).runs, x.req = r := by
  obtain ⟨x, hx, e⟩ := t
  by_cases c : j = i
  · subst c
    rw [h.minds.runs] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u', hu', e', -⟩ := k.keeps u hu
    exact ⟨_, k.ready.minds.runs ▸ List.mem_map_of_mem hu', by rw [← e, e']⟩
  · exact ⟨x, k.others j c ▸ hx, e⟩
theorem Ruled.trans (h : Ruled H a s φ reqs i p st p' st') (k : Ruled H a s φ reqs i p' st' p'' st'') :
    Ruled H a s φ reqs i p st p'' st'' := by
  refine ⟨k.ready, fun u l => ?_, k.joined.trans h.joined, fun j n => (k.others j n).trans (h.others j n),
    ⟨k.rest.1.trans h.rest.1, k.rest.2.1.trans h.rest.2.1, k.rest.2.2.trans h.rest.2.2⟩, fun m l => ?_, fun y l => ?_⟩
  · obtain ⟨u', l', e', d'⟩ := h.keeps u l
    obtain ⟨u'', l'', e'', d''⟩ := k.keeps u' l'
    exact ⟨u'', l'', e''.trans e', fun f => (d'' (d' f ▸ f)).trans (d' f)⟩
  · refine (k.signed m l).elim (fun l => (h.signed m l).imp_right fun ⟨u, lu, e, n, q⟩ => ?_) .inr
    obtain ⟨u', l', e', -⟩ := k.keeps u lu
    refine ⟨u', l', e' ▸ e, n, e' ▸ q.trans (card_le_card fun j hj => ?_)⟩
    exact mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.imp_right (k.started h.ready)⟩
  · refine (k.given y l).elim (fun l => (h.given y l).imp_right fun ⟨u, lu, c, b, e₁, e₂, t, e₃⟩ => ?_) .inr
    obtain ⟨u', l', -, d⟩ := k.keeps u lu
    have f : u.live = false := by
      by_contra f
      rw [challenges_eq (hash := LowerBounds.Exact.fixedHash H) (H := H) (hH := fun _ => rfl)] at e₁
      obtain rfl := Prog.ret.inj e₁
      exact h.ready.quiet u lu (by simpa using f) b e₂
    refine ⟨u, d f ▸ l', c, b, e₁, e₂, fun j o n => ?_, k.rest.1 ▸ e₃⟩
    obtain ⟨x, lx, e, -⟩ := t j o n
    obtain ⟨x', lx', e'⟩ := k.started h.ready ⟨x, lx, e⟩
    exact ⟨x', lx', e', List.nil_prefix⟩
/-- The rules accept only lists that the party may audit. -/
theorem may_audit {Q : Type} {R : Q → Type} {cap : ℕ} {hash : Bytes → Prog Q R Out} {l}
    (e : memory (G := G) ρ cap hash a s (.audit i l) st = pure (.done, st')) : (st.party i).MayAudit l := by
  simp only [memory, Robust.host] at e
  split_ifs at e with c
  · exact c.2
  · cases Prog.ret.inj e
/-- The asks of runs and audits leave the record of joined batches as it is. -/
theorem rules_joined {J : Setup Γ G} {x} (m : OfRun i x) : Leaves (fun y => y.2.joined = p.joined) (rules (J := J) H a s i reqs x p) := by
  cases x <;> simp only [OfRun] at m <;> subst m
  case start r =>
    refine leaves_mono (rules_start r) ?_
    rintro y (⟨-, -, -, e⟩ | ⟨-, e⟩) <;> rw [e]
    rfl
  case audit l =>
    rw [rules_audit]
    split_ifs <;> rfl
  case reply n x =>
    simp only [rules, memory]; split
    · rw [challenges_eq (H := H) (hH := fun _ => rfl), pure_bind]
      refine leaves_map ?_ fun y h => h
      split
      · exact leaves_then fun _ => by simpa only [Leaves, pure, update_self] using act_joined ..
      · simpa only [Leaves, pure, update_self] using act_joined ..
    · rfl
  case closeRun n =>
    simp only [rules, memory, Robust.host]; split
    · split_ifs
      · simp only [Leaves, pure, Functor.map, Prog.bind, comp, Local.closeRun, Local.close, update_self]
      · rfl
    · rfl

variable (J : Setup Γ G) {Q : Type} {R : Q → Type} (cap : ℕ) (hR : RulesRenamed) (V : Γ.Valid)
include hR V
theorem RunReady.one (h : RunReady H a s φ reqs i p st) {x} (m : OfRun i x) (b : Below i reqs.length x) :
    ∃ o p' o' st', rules (J := J) H a s i reqs x p = pure (o, p') ∧
      memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (o', st') ∧
      ((o = .done ∧ o' = .done) ∨ (o = .refused ∧ o' = .refused ∧ p' = p ∧ st' = st)) ∧ Ruled H a s φ reqs i p st p' st' := by
  obtain ⟨o, p', o', st', e, e', d, mi, kp, ot, v, c, bt, sg, gv⟩ := hR Γ G J ρ H cap a s Q R φ reqs i x p st V b h.minds h.stands
    fun _ e => by subst e; exact m.elim
  have bt : st'.batches = st.batches := bt.resolve_right fun ⟨_, _, _, e, _⟩ => by subst e; exact m.elim
  have jn := rules_joined (J := J) (H := H) (a := a) (s := s) (reqs := reqs) (p := p) m
  rw [e] at jn
  have rs : ∀ u ∈ p'.runs, Ceased (hints H a s) u := by
    by_cases k : ∃ r, x = .start i r
    · obtain ⟨r, rfl⟩ := k
      have := rules_start (J := J) (H := H) (a := a) (s := s) (i := i) (reqs := reqs) (p := p) r
      rw [e] at this
      rcases this with ⟨-, -, -, f⟩ | ⟨-, f⟩ <;> obtain rfl : p' = _ := f
      · intro u l
        rcases List.mem_append.1 l with l | l
        · exact h.quiet u l
        · obtain rfl := List.mem_singleton.1 l
          exact fun _ _ => nofun
      · exact h.quiet
    · have : Mild i x := by cases x <;> first | exact m | exact m.elim | exact absurd ⟨_, by rw [show _ = i from m]⟩ k
      have f := rules_fades (J := J) (H := H) (a := a) (s := s) (reqs := reqs) (p := p) this
      rw [e] at f
      intro u' l
      obtain ⟨n, hn⟩ := List.getElem?_of_mem l
      obtain ⟨u, hu, -, -, q⟩ := Fades.runs f n u' hn
      exact q (h.quiet u (List.mem_of_getElem? hu))
  exact ⟨o, p', o', st', e, e', d, ⟨mi, fun b r k => bt ▸ h.stands b r k, rs⟩, kp, jn, ot, ⟨v, c, bt⟩, sg,
    fun y l => (gv y l).imp_right fun ⟨u, l, c, b, e₁, e₂, t, e₃⟩ => ⟨u, l, c, b, e₁, e₂, t, v ▸ e₃⟩⟩
theorem RunReady.replies {τ τ' : Type} (x : τ) (x' : τ') (n : ℕ) (zs : List Reply) : ∀ {p st}, RunReady H a s φ reqs i p st → ∀ o₀ o₀',
    ∃ o p' o' st', zs.foldlM (fun y z => (fun r => (r.1, r.2, y.2.2)) <$> rules (J := J) H a s i reqs (.reply i n z) y.2.1) (o₀, p, x) =
      pure (o, p', x) ∧
    zs.foldlM (fun y z => (fun r => (r.1, r.2, y.2.2)) <$>
      memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s (.reply i n z) y.2.1) (o₀', st, x') = pure (o', st', x') ∧
    Ruled H a s φ reqs i p st p' st' := by
  induction zs with
  | nil => exact fun h o o' => ⟨o, _, o', _, rfl, rfl, h.ruled⟩
  | cons z zs ih =>
    intro p st h _ _
    obtain ⟨o, p', o', st', e, e', -, r⟩ := h.one J (Q := Q) (R := R) cap hR V (x := .reply i n z) rfl rfl
    obtain ⟨o₂, p₂, o₂', st₂, f, f', r₂⟩ := ih r.ready o o'
    refine ⟨o₂, p₂, o₂', st₂, ?_, ?_, r.trans r₂⟩
    · rw [List.foldlM_cons, e, map_pure, pure_bind, f]
    · rw [List.foldlM_cons, show memory ρ cap _ a s (.reply i n z) st = _ from e', map_pure, pure_bind, f']
end ExactSeeds.Robust.Join.Proof.Runs
