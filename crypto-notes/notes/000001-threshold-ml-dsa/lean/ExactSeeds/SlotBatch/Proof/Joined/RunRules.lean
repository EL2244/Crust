import ExactSeeds.SlotBatch.Proof.Joined.UsableFade
/-! The rules of a run on both sides, for one ask and for a list of replies. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory)
open Protocol (Local Started challenges topsIn)
open ExactSeeds.Proof (leaves_all leaves_then leaves_map leaves_settle act_joined act_runs challenges_eq startAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {ρ : Rule} (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
  (φ : ℕ → ℕ) (reqs : List (BatchReq Γ.N)) (i : G.H)

/-- The memory `p` of party `i` stands beside the state `st`. -/
structure RunReady (p : Local Γ.N) (st : Protocol.State Γ.N (Held ρ)) : Prop where
  minds : Minds φ reqs.length p (st.party i)
  holds : Holds φ reqs st
  sizes : ∀ u ∈ p.runs, u.req.S ⊆ u.req.O ∧ #u.req.S = Γ.approvers
  unsent : ∀ u ∈ p.runs, u.sent = false → Γ.approval = true
  quiet : ∀ u ∈ p.runs, Quiet (hints H a s) u
/-- The pair is that of a run of `p` that has sent Release, and all honest online parties have started it. -/
def Released (p : Local Γ.N) (st : Protocol.State Γ.N (Held ρ)) (y : Bytes × Sig) : Prop := ∃ u ∈ p.runs, ∃ c b,
  challenges Γ (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c ∧
  step Γ u.req (fun b => scale (c b).2 (low (image a.2 s))) u.view = .release b ∧
  Started Γ C st u.req.O (onRun φ u.req) ∧ y = (u.req.msg, assemble a.2 (image a.2 s) (topsIn u.view b) (c b).1 (c b).2
    (modq (st.values.nonce ((onRun φ u.req).attempts.getD b default)) + scale (c b).2 (modq s.1)))
/-- Asks of a run led from `p` and `st` to `p'` and `st'`. -/
structure Ruled (p : Local Γ.N) (st : Protocol.State Γ.N (Held ρ)) (p' : Local Γ.N) (st' : Protocol.State Γ.N (Held ρ)) : Prop where
  ready : RunReady H a s φ reqs i p' st'
  keeps : KeepsRuns p p'
  joined : p'.joined = p.joined
  others : ∀ j, j ≠ i → st'.party j = st.party j
  rest : st'.values = st.values ∧ st'.count = st.count ∧ st'.batches = st.batches
  signed : ∀ m ∈ st'.signed, m ∈ st.signed ∨ ∃ r : RunReq Γ.N, r.msg = m ∧ r.S ⊆ r.O ∧ #r.S = Γ.approvers ∧
    Started Γ C st' (if Γ.fixed then r.S else r.O) r ∧ Tested Γ p' r
  given : ∀ y ∈ st'.given, y ∈ st.given ∨ Released H C a s φ p' st' y

variable {H C a s φ reqs i} {p p' p'' : Local Γ.N} {st st' st'' : Protocol.State Γ.N (Held ρ)}
theorem RunReady.ruled (h : RunReady H a s φ reqs i p st) : Ruled H C a s φ reqs i p st p st :=
  ⟨h, fun u l => ⟨u, l, rfl, fun _ => rfl, id⟩, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, fun _ => .inl, fun _ => .inl⟩
theorem Ruled.started (h : RunReady H a s φ reqs i p st) (k : Ruled H C a s φ reqs i p st p' st') {P r} (t : Started Γ C st P r) :
    Started Γ C st' P r := fun j l n => by
  obtain ⟨x, hx, e⟩ := t j l n
  by_cases c : j = i
  · subst c
    rw [h.minds.runs] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u', hu', e', -⟩ := k.keeps u hu
    exact ⟨_, k.ready.minds.runs ▸ List.mem_map_of_mem hu', by rw [← e, e']⟩
  · exact ⟨x, k.others j c ▸ hx, e⟩
theorem Ruled.trans (h : Ruled H C a s φ reqs i p st p' st') (k : Ruled H C a s φ reqs i p' st' p'' st'') :
    Ruled H C a s φ reqs i p st p'' st'' := by
  refine ⟨k.ready, fun u l => ?_, k.joined.trans h.joined, fun j n => (k.others j n).trans (h.others j n),
    ⟨k.rest.1.trans h.rest.1, k.rest.2.1.trans h.rest.2.1, k.rest.2.2.trans h.rest.2.2⟩, fun m l => ?_, fun y l => ?_⟩
  · obtain ⟨u', l', e', d', s'⟩ := h.keeps u l
    obtain ⟨u'', l'', e'', d'', s''⟩ := k.keeps u' l'
    exact ⟨u'', l'', e''.trans e', fun f => (d'' (d' f ▸ f)).trans (d' f), s'' ∘ s'⟩
  · refine (k.signed m l).elim (fun l => (h.signed m l).imp_right fun ⟨r, e₁, e₂, e₃, t, z⟩ =>
      ⟨r, e₁, e₂, e₃, k.started h.ready t, fun g => ?_⟩) .inr
    obtain ⟨u, lu, sent, e⟩ := z g
    obtain ⟨u', l', e', -, s'⟩ := k.keeps u lu
    exact ⟨u', l', s' sent, e' ▸ e⟩
  · refine (k.given y l).elim (fun l => (h.given y l).imp_right fun ⟨u, lu, c, b, e₁, e₂, t, e₃⟩ => ?_) .inr
    obtain ⟨u', l', -, d, -⟩ := k.keeps u lu
    have f : u.live = false := by
      by_contra f
      rw [challenges_eq (hash := LowerBounds.Exact.fixedHash H) (H := H) (hH := fun _ => rfl)] at e₁
      obtain rfl := Prog.ret.inj e₁
      exact h.ready.quiet u lu (by simpa using f) b e₂
    exact ⟨u, d f ▸ l', c, b, e₁, e₂, k.started h.ready t, k.rest.1 ▸ e₃⟩

/-- The asks of a run of party `i`. -/
def OfRun (i : G.H) : Protocol.Ask Γ.N noRule → Prop
  | .start j _ | .approved j _ | .reply j .. | .closeRun j _ => j = i
  | _ => False
theorem unsent_set {l : List (Protocol.Run Γ.N)} {n x} (k : x.sent = false → Γ.approval = true)
    (h : ∀ u ∈ l, u.sent = false → Γ.approval = true) : ∀ u ∈ l.set n x, u.sent = false → Γ.approval = true :=
  fun u m => (List.mem_or_eq_of_mem_set m).elim (h u) fun e => e ▸ k
theorem rules_joined {x} (m : OfRun i x) (h : ∀ u ∈ p.runs, u.sent = false → Γ.approval = true) :
    Leaves (fun y => y.2.joined = p.joined ∧ ∀ u ∈ y.2.runs, u.sent = false → Γ.approval = true)
      (rules (J := J) H C a s i reqs x p) := by
  cases x <;> simp only [OfRun] at m <;> subst m
  case start r =>
    refine ExactSeeds.Proof.leaves_mono (rules_start r) ?_
    rintro y (⟨-, -, -, e⟩ | ⟨-, e⟩) <;> rw [e]
    · refine ⟨rfl, fun u l => (List.mem_append.1 l).elim (h u) fun l => ?_⟩
      obtain rfl := List.mem_singleton.1 l
      simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false]
      exact And.left
    · exact ⟨rfl, h⟩
  case approved n =>
    simp only [rules, memory]; split
    · refine leaves_map ?_ fun y h => h
      refine (Classical.em _).elim (fun d => (congrArg _ (if_pos d)).mpr ?_) fun d => (congrArg _ (if_neg d)).mpr ?_
      · refine leaves_map (leaves_settle Γ _ _ _) ?_
        rintro _ ⟨l, z, -, rfl⟩
        simp only [ExactSeeds.Proof.settleAll, update_self, true_and]
        exact unsent_set nofun h
      · simp only [Leaves, pure, update_self, true_and]
        exact unsent_set nofun h
    · exact ⟨rfl, h⟩
  case reply n x =>
    have k (y : Protocol.Run Γ.N) (e : y.sent = true) (z) : (p.act Γ n y z).joined = p.joined ∧
        ∀ u ∈ (p.act Γ n y z).runs, u.sent = false → Γ.approval = true := by
      obtain ⟨b, -, r⟩ := act_runs (Γ := Γ) p n y z
      exact ⟨act_joined .., r ▸ unsent_set (by simp [e]) h⟩
    simp only [rules, memory]; split
    · rw [challenges_eq (H := H) (hH := fun _ => rfl), pure_bind]
      refine leaves_map ?_ fun y h => h
      split
      · exact leaves_then fun _ => by simpa only [Leaves, pure, update_self] using k _ rfl _
      · simpa only [Leaves, pure, update_self] using k _ rfl _
    · exact ⟨rfl, h⟩
  case closeRun n =>
    simp only [rules, memory, Protocol.host]; split
    · rename_i y hy
      split_ifs
      · simp only [Leaves, pure, Functor.map, Prog.bind, comp, Local.closeRun, Local.close, update_self, true_and]
        exact unsent_set (h y (List.mem_of_getElem? hy)) h
      · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩

variable (J) {Q : Type} {R : Q → Type} (cap : ℕ) (hR : RulesRenamed) (V : Γ.Valid)
include hR V
theorem RunReady.one (h : RunReady H a s φ reqs i p st) {x} (m : OfRun i x) (b : Below i reqs.length x) :
    ∃ o p' o' st', rules (J := J) H C a s i reqs x p = pure (o, p') ∧
      memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (o', st') ∧
      ((o = .done ∧ o' = .done) ∨ (o = .refused ∧ o' = .refused ∧ p' = p ∧ st' = st)) ∧ Ruled H C a s φ reqs i p st p' st' := by
  obtain ⟨o, p', o', st', e, e', d, mi, kp, ot, v, c, bt, sg, gv⟩ := hR Γ G J ρ H C cap a s Q R φ reqs i x p st V b h.minds h.holds
    (fun u l => ⟨(h.sizes u l).1, (h.sizes u l).2, h.unsent u l⟩) fun _ e => by subst e; exact m.elim
  have bt : st'.batches = st.batches := bt.resolve_right fun ⟨_, _, _, e, _⟩ => by subst e; exact m.elim
  have jn := rules_joined (J := J) (H := H) (C := C) (a := a) (s := s) (reqs := reqs) (p := p) m h.unsent
  rw [e] at jn
  have rs : ∀ u ∈ p'.runs, (u.req.S ⊆ u.req.O ∧ #u.req.S = Γ.approvers) ∧ Quiet (hints H a s) u := by
    by_cases k : ∃ r, x = .start i r
    · obtain ⟨r, rfl⟩ := k
      have := rules_start (J := J) (H := H) (C := C) (a := a) (s := s) (i := i) (reqs := reqs) (p := p) r
      rw [e] at this
      rcases this with ⟨-, -, ms, f⟩ | ⟨-, f⟩ <;> obtain rfl : p' = _ := f
      · intro u l
        rcases List.mem_append.1 l with l | l
        · exact ⟨h.sizes u l, h.quiet u l⟩
        · obtain rfl := List.mem_singleton.1 l
          exact ⟨⟨ms.2.2.1, ms.2.2.2.1⟩, fun _ _ => nofun⟩
      · exact fun u l => ⟨h.sizes u l, h.quiet u l⟩
    · have : Mild i x := by cases x <;> first | exact m | exact m.elim | exact absurd ⟨_, by rw [show _ = i from m]⟩ k
      have f := rules_fades (J := J) (H := H) (C := C) (a := a) (s := s) (reqs := reqs) (p := p) this
      rw [e] at f
      intro u' l
      obtain ⟨n, hn⟩ := List.getElem?_of_mem l
      obtain ⟨u, hu, r, -, q⟩ := Fades.runs f n u' hn
      exact ⟨r ▸ h.sizes u (List.mem_of_getElem? hu), q (h.quiet u (List.mem_of_getElem? hu))⟩
  exact ⟨o, p', o', st', e, e', d, ⟨mi, fun b r k => bt ▸ h.holds b r k, fun u l => (rs u l).1, jn.2, fun u l => (rs u l).2⟩, kp, jn.1, ot,
    ⟨v, c, bt⟩, sg, fun y l => (gv y l).imp_right fun ⟨u, l, c, b, e₁, e₂, t, e₃⟩ => ⟨u, l, c, b, e₁, e₂, t, v ▸ e₃⟩⟩
theorem RunReady.replies (n : ℕ) (zs : List Reply) : ∀ {p st}, RunReady H a s φ reqs i p st → ∀ o₀ o₀', ∃ o p' o' st',
    zs.foldlM (fun y z => rules (J := J) H C a s i reqs (.reply i n z) y.2) (o₀, p) = pure (o, p') ∧
    zs.foldlM (fun y z => memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (.reply i n z) y.2) (o₀', st) =
      pure (o', st') ∧ Ruled H C a s φ reqs i p st p' st' := by
  induction zs with
  | nil => exact fun h o o' => ⟨o, _, o', _, rfl, rfl, h.ruled⟩
  | cons z zs ih =>
    intro p st h _ _
    obtain ⟨o, p', o', st', e, e', -, r⟩ := h.one (C := C) J (Q := Q) (R := R) cap hR V (x := .reply i n z) rfl rfl
    obtain ⟨o₂, p₂, o₂', st₂, f, f', r₂⟩ := ih r.ready o o'
    refine ⟨o₂, p₂, o₂', st₂, ?_, ?_, r.trans r₂⟩
    · rw [List.foldlM_cons, e, pure_bind, f]
    · rw [List.foldlM_cons, show memory ρ C cap _ a s (.reply i n z) st = _ from e', pure_bind, f']
end ExactSeeds.SlotBatch.Joined.Proof
