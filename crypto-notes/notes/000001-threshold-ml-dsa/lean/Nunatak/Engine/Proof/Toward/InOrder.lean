import Nunatak.Engine.Proof.Toward.Guarded
import Nunatak.Engine.Proof.Posterior.StageGood
/-! # Calls of the box are in order on live runs: each step of the engine

`Mine` ties the records of the box to the engine's state. A name has a record only once the dealer answered under it. The record
agrees with the stored values and with the exchange of the name's honest signer, whose history is true. And levels come from a
run of the name. Each step of the engine toward a corrupt signer calls the box in order and keeps `Mine` on live results. -/
noncomputable section
namespace Nunatak.Engine.Toward
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Hosts Inputs
open scoped ENNReal

section Mine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {τ : Type} (c : Corruption) (A : Mat) (sv raw : Request → Sid → Piece → Sid → Seed F M)
  (Wt : τ → F.E → Weights F → Prop)
/-- The coins of signer `me`'s own proof, in the seed of the dealer and the other signer. -/
abbrev csOf (rq : Request) (sd : Sid) (me : Signer) : Coins F := (sv rq sd (pieceOf (1 - me)) sd).coins me
/-- A run that faces a corrupt signer and has not failed: it holds a part only once the dealer answered, its history is true,
and the record of its name agrees with its exchange. -/
def RunOk (G : Store F M) (g : Ghost F) (r : Run F M) : Prop :=
  ∀ rq sd, r.request = some rq → r.sid = some sd → ¬ BothHonest c r.plan.roles → r.st.failed = false →
    (r.st.part.isSome → (G sd).isSome) ∧
    Hist (Run.inputs F M A r rq sd (sv rq sd)) (Run.inputs F M A r rq sd (raw rq sd)) (partOfSeeds A rq sd (raw rq sd) r.me)
      (csOf sv rq sd r.me) r.st ∧
    ∀ ρ, g sd = some ρ → Link (Run.inputs F M A r rq sd (sv rq sd)) r.st ρ
/-- The records of the box agree with the engine's state. -/
structure Mine (z : RState F M) (G : Store F M) (t : τ) (g : Ghost F) : Prop where
  empty : ∀ sd, G sd = none → g sd = none
  stored : ∀ sd S, G sd = some S → (S.rq, sd) ∈ z.names ∧ ∀ me, c.At S.rq.plan.roles (roleOf (1 - me)) →
    ∃ ρ, g sd = some ρ ∧ Base Wt ρ S.rq me S (csOf sv S.rq sd me) t
  runs : ∀ (i : ℕ) (r : Run F M), z.runs[i]? = some r → RunOk c A sv raw G g r
  owner : ∀ sd ρ, g sd = some ρ → ρ.sent ≠ [] → ∃ (i : ℕ) (r : Run F M), z.runs[i]? = some r ∧ r.sid = some sd

variable {c A sv raw Wt} {z z' : RState F M} {G : Store F M} {t t' : τ} {g : Ghost F} {i : ℕ} {r r' : Run F M}
theorem request_plan {rq : Request} (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Run.request at h
  rcases ho : r.other with _ | o <;> rw [ho] at h
  · cases h
  · obtain rfl := Option.some.inj h
    split_ifs <;> rfl
theorem faces (hz : z.Good c) (hi : z.runs[i]? = some r) (hb : ¬ BothHonest c r.plan.roles) :
    c.At r.plan.roles (roleOf (1 - r.me)) := by
  have h := (hz.honest r (List.mem_of_getElem? hi)).2.1
  by_contra h'
  generalize r.me = m at h h'
  match m with
  | 0 => exact hb ⟨h, h'⟩
  | 1 => exact hb ⟨h', h⟩
theorem at_unique {roles : Roles} {a b : Signer} (h : c.At roles (roleOf (1 - a))) (h' : c.At roles (roleOf (1 - b))) : a = b := by
  have := h.2.symm.trans h'.2
  revert this
  match a, b with
  | 0, 0 | 1, 1 => exact fun _ => rfl
  | 0, 1 | 1, 0 => exact fun e => absurd e (by decide)
theorem named_of (hz : z.Good c) (hi : z.runs[i]? = some r) {rq : Request} {sd : Sid} (hrq : r.request = some rq)
    (hsd : r.sid = some sd) : (rq, sd) ∈ z.names := by
  obtain ⟨rq', e, n⟩ := hz.names.runs r (List.mem_of_getElem? hi) sd hsd
  rw [hrq] at e; obtain rfl := Option.some.inj e; exact n
/-- A name with a corrupt signer has at most one run. -/
theorem run_unique (hz : z.Good c) {j : ℕ} (hi : z.runs[i]? = some r) (hj : z.runs[j]? = some r') {sd : Sid} (hs : r.sid = some sd)
    (hs' : r'.sid = some sd) (hb : ¬ BothHonest c r.plan.roles) : i = j := by
  obtain ⟨rq, e, n⟩ := hz.names.runs r (List.mem_of_getElem? hi) sd hs
  obtain ⟨rq', e', n'⟩ := hz.names.runs r' (List.mem_of_getElem? hj) sd hs'
  obtain rfl : rq = rq' := hz.names.one _ n _ n' rfl
  have hp : r'.plan = r.plan := (request_plan e').symm.trans (request_plan e)
  have hm : r.me = r'.me := at_unique (faces hz hi hb) (hp ▸ faces hz hj (hp ▸ hb))
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact hz.namesRuns.2.one i j hi' hj' sd hs hs' hm
theorem hist_init (I J : Inputs F M) (P : Part F M) (cs : Coins F) {st : RunState F M} (hm : st.mine = []) (ht : st.theirs = []) :
    Hist I J P cs st := by
  obtain ⟨p, m, t, f⟩ := st
  obtain rfl : m = [] := hm
  obtain rfl : t = [] := ht
  exact ⟨counts_init _ _ _, fun o ho => absurd ho (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩

theorem Mine.frame (h : Mine c A sv raw Wt z G t g) (hr : z'.runs = z.runs) (hn : z.names ⊆ z'.names) (e : Ext Wt t t') :
    Mine c A sv raw Wt z' G t' g :=
  ⟨h.empty, fun sd S hS => ⟨hn (h.stored sd S hS).1, fun me hm => ((h.stored sd S hS).2 me hm).imp fun _ x => ⟨x.1, x.2.mono e⟩⟩,
    hr ▸ h.runs, hr ▸ h.owner⟩
theorem owner_set (hi : z.runs[i]? = some r) (hs : r'.sid = r.sid) {sd : Sid}
    (h : ∃ (j : ℕ) (r₀ : Run F M), z.runs[j]? = some r₀ ∧ r₀.sid = some sd) :
    ∃ (j : ℕ) (r₀ : Run F M), (z.runs.set i r')[j]? = some r₀ ∧ r₀.sid = some sd := by
  obtain ⟨j, r₀, hj, h₀⟩ := h
  by_cases e : i = j
  · subst e
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    exact ⟨i, r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1, hs.trans h₀⟩
  · exact ⟨j, r₀, (List.getElem?_set_ne e).trans hj, h₀⟩
theorem of_set {l : List (Run F M)} {j : ℕ} {r₀ : Run F M} (h : (l.set i r')[j]? = some r₀) :
    (i = j ∧ r₀ = r') ∨ (i ≠ j ∧ l[j]? = some r₀) := by
  by_cases e : i = j
  · subst e
    rw [List.getElem?_set_self'] at h
    rcases hl : l[i]? with _ | x <;> rw [hl] at h
    · cases h
    · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr ⟨e, (List.getElem?_set_ne e).symm.trans h⟩
/-- A run whose signers are both honest, or that has failed, changes. -/
theorem Mine.exempt (h : Mine c A sv raw Wt z G t g) (hi : z.runs[i]? = some r) (hr : z'.runs = z.runs.set i r')
    (hs : r'.sid = r.sid) (hx : BothHonest c r'.plan.roles ∨ r'.st.failed = true) (hn : z.names ⊆ z'.names) (e : Ext Wt t t') :
    Mine c A sv raw Wt z' G t' g := by
  have h' := h.frame (z' := { z with names := z'.names }) rfl hn e
  refine ⟨h'.empty, h'.stored, fun j r₀ hj => ?_, fun sd ρ a b => hr ▸ owner_set hi hs (h.owner sd ρ a b)⟩
  rcases of_set (hr ▸ hj) with ⟨-, rfl⟩ | ⟨-, hj⟩
  · intro rq sd _ _ hb hf
    rcases hx with hx | hx
    · exact absurd hx hb
    · rw [hf] at hx; cases hx
  · exact h.runs j r₀ hj
/-- The run of a name with a corrupt signer changes, and so may the record of the name. -/
theorem Mine.active (h : Mine c A sv raw Wt z G t g) (hz : z.Good c) (hi : z.runs[i]? = some r) {rq : Request} {sd : Sid}
    (hrq : r.request = some rq) (hsd : r.sid = some sd) (hb : ¬ BothHonest c r.plan.roles) {S : Stored F M} (hS : G sd = some S)
    {st : RunState F M} {d : Bool} {gs} (hr : z'.runs = z.runs.set i { r with st := st, done := d, gs := gs })
    (hn : z.names ⊆ z'.names) (e : Ext Wt t t') {ρ : Rec F} (hρ : Base Wt ρ rq r.me S (csOf sv rq sd r.me) t')
    (hst : st.failed = false → Link (Run.inputs F M A r rq sd (sv rq sd)) st ρ ∧
      Hist (Run.inputs F M A r rq sd (sv rq sd)) (Run.inputs F M A r rq sd (raw rq sd)) (partOfSeeds A rq sd (raw rq sd) r.me)
        (csOf sv rq sd r.me) st) : Mine c A sv raw Wt z' G t' (update g sd (some ρ)) := by
  have hSr : S.rq = rq := hz.names.one _ (h.stored sd S hS).1 _ (named_of hz hi hrq hsd) rfl
  refine ⟨fun n hn' => ?_, fun n S' hS' => ⟨hn (h.stored n S' hS').1, fun me hm => ?_⟩, fun j r₀ hj => ?_, fun n ρ' a b => ?_⟩
  · have : n ≠ sd := fun e => by rw [e, hS] at hn'; cases hn'
    rw [update_of_ne this]; exact h.empty n hn'
  · by_cases en : n = sd
    · subst en
      obtain rfl : S = S' := Option.some.inj (hS.symm.trans hS')
      rw [hSr] at hm ⊢
      obtain rfl : me = r.me := at_unique hm (request_plan hrq ▸ faces hz hi hb)
      exact ⟨ρ, update_self _ _ _, hρ⟩
    · rw [update_of_ne en]
      exact ((h.stored n S' hS').2 me hm).imp fun _ x => ⟨x.1, x.2.mono e⟩
  · rcases of_set (hr ▸ hj) with ⟨-, rfl⟩ | ⟨hij, hj⟩
    · intro rq' sd' a b _ hf
      obtain rfl : rq = rq' := Option.some.inj (hrq.symm.trans a)
      obtain rfl : sd = sd' := Option.some.inj (hsd.symm.trans b)
      refine ⟨fun _ => by rw [hS]; rfl, (hst hf).2, fun ρ' hρ' => ?_⟩
      rw [update_self] at hρ'
      exact Option.some.inj hρ' ▸ (hst hf).1
    · intro rq' sd' a b hb' hf
      have : sd' ≠ sd := fun e => hij (run_unique hz hi hj hsd (e ▸ b) hb)
      rw [update_of_ne this]
      exact h.runs j r₀ hj rq' sd' a b hb' hf
  · rw [hr]
    refine owner_set (r' := { r with st := st, done := d, gs := gs }) hi rfl ?_
    by_cases en : n = sd
    · exact ⟨i, r, hi, en ▸ hsd⟩
    · rw [update_of_ne en] at a; exact h.owner n ρ' a b
/-- A run with nothing sent or taken starts, or gets its name. -/
theorem Mine.fresh (h : Mine c A sv raw Wt z G t g) (hz' : z'.Good c) (hi : z'.runs[i]? = some r') (hp : r'.st.part = none)
    (h₁ : ∀ (j : ℕ) (r₀ : Run F M), z'.runs[j]? = some r₀ → j ≠ i → z.runs[j]? = some r₀)
    (h₂ : ∀ (j : ℕ) (r₀ : Run F M), z.runs[j]? = some r₀ → r₀.sid ≠ none → j ≠ i ∧ z'.runs[j]? = some r₀)
    (hn : z.names ⊆ z'.names) (e : Ext Wt t t') : Mine c A sv raw Wt z' G t' g := by
  have h' := h.frame (z' := { z with names := z'.names }) rfl hn e
  refine ⟨h'.empty, h'.stored, fun j r₀ hj => ?_, fun sd ρ a b => ?_⟩
  · by_cases ej : j = i
    · subst ej
      obtain rfl := Option.some.inj (hi.symm.trans hj)
      obtain ⟨hm, ht, -⟩ := hz'.noPart r' (List.mem_of_getElem? hi) hp
      intro rq sd _ hsd hb _
      refine ⟨fun x => by simp [hp] at x, hist_init _ _ _ _ hm ht, fun ρ hρ => ?_⟩
      have : ρ.sent = [] := by
        by_contra h0
        obtain ⟨k, r₁, hk, hs⟩ := h.owner sd ρ hρ h0
        obtain ⟨hki, hk'⟩ := h₂ k r₁ hk (by simp [hs])
        exact hki (run_unique hz' hi hk' hsd hs hb).symm
      exact ⟨by rw [hm, this]; rfl, fun h0 => absurd this h0⟩
    · exact h.runs j r₀ (h₁ j r₀ hj ej)
  · obtain ⟨k, r₁, hk, hs⟩ := h.owner sd ρ a b
    exact ⟨k, r₁, (h₂ k r₁ hk (by simp [hs])).2, hs⟩
theorem Mine.append (h : Mine c A sv raw Wt z G t g) (hz' : z'.Good c) (hr : z'.runs = z.runs ++ [r']) (hp : r'.st.part = none)
    (hn : z.names ⊆ z'.names) (e : Ext Wt t t') : Mine c A sv raw Wt z' G t' g := by
  refine h.fresh (i := z.runs.length) hz' (by rw [hr]; simp) hp (fun j r₀ hj hne => ?_) (fun j r₀ hj _ => ?_) hn e
  · rw [hr] at hj
    have : j < z.runs.length := by have := (List.getElem?_eq_some_iff.1 hj).1; simp at this; omega
    rwa [List.getElem?_append_left this] at hj
  · have := (List.getElem?_eq_some_iff.1 hj).1
    exact ⟨by omega, by rw [hr, List.getElem?_append_left this, hj]⟩
/-- The dealer's first answer under a name. -/
theorem Mine.deal (h : Mine c A sv raw Wt z G t g) (hz : z.Good c) {rq : Request} {sd : Sid} (hG : G sd = none)
    (hr : z'.runs = z.runs) (hn : z.names ⊆ z'.names) (hm : (rq, sd) ∈ z'.names) (e : Ext Wt t t') {S : Stored F M}
    (hS : S.rq = rq) {g' : Ghost F} (hg : (BothHonest c rq.plan.roles ∧ g' = g) ∨ ∃ me ρ, c.At rq.plan.roles (roleOf (1 - me)) ∧
      g' = update g sd (some ρ) ∧ Base Wt ρ rq me S (csOf sv rq sd me) t' ∧ ρ.sent = []) :
    Mine c A sv raw Wt z' (update G sd (some S)) t' g' := by
  have off (n) (hn : n ≠ sd) : g' n = g n := by
    rcases hg with ⟨-, rfl⟩ | ⟨_, _, -, rfl, -⟩
    · rfl
    · exact update_of_ne hn _ _
  have here (ρ) (hρ : g' sd = some ρ) : ρ.sent = [] := by
    rcases hg with ⟨-, rfl⟩ | ⟨_, ρ', -, rfl, -, e⟩
    · rw [h.empty sd hG] at hρ; cases hρ
    · rw [update_self] at hρ; exact Option.some.inj hρ ▸ e
  refine ⟨fun n hn' => ?_, fun n S' hS' => ?_, fun j r₀ hj rq' n a b hb hf => ?_, fun n ρ a b => ?_⟩
  · have : n ≠ sd := fun e => by rw [e, update_self] at hn'; cases hn'
    rw [update_of_ne this] at hn'
    rw [off n this]; exact h.empty n hn'
  · by_cases en : n = sd
    · subst en
      rw [update_self] at hS'
      obtain rfl := Option.some.inj hS'
      rw [hS]
      refine ⟨hm, fun me hc => ?_⟩
      rcases hg with ⟨hb, -⟩ | ⟨me', ρ, hc', rfl, hρ, -⟩
      · exact absurd hc (Fin2.roleOf_other me hb.1 hb.2)
      · obtain rfl := at_unique hc hc'
        exact ⟨ρ, update_self _ _ _, hρ⟩
    · rw [update_of_ne en] at hS'
      rw [off n en]
      exact ⟨hn (h.stored n S' hS').1, fun me hc => ((h.stored n S' hS').2 me hc).imp fun _ x => ⟨x.1, x.2.mono e⟩⟩
  · rw [hr] at hj
    obtain ⟨o₁, o₂, o₃⟩ := h.runs j r₀ hj rq' n a b hb hf
    by_cases en : n = sd
    · subst en
      have hp : r₀.st.part = none := by
        rcases hp : r₀.st.part with _ | P
        · rfl
        · have := o₁ (by simp [hp]); rw [hG] at this; cases this
      refine ⟨fun _ => by rw [update_self]; rfl, o₂, fun ρ hρ => ⟨?_, fun h0 => absurd (here ρ hρ) h0⟩⟩
      rw [(hz.noPart r₀ (List.mem_of_getElem? hj) hp).1, here ρ hρ]; rfl
    · rw [update_of_ne en, off n en]; exact ⟨o₁, o₂, o₃⟩
  · have : n ≠ sd := fun e => b (here ρ (e ▸ a))
    rw [off n this] at a
    exact hr ▸ h.owner n ρ a b
end Mine

section Step
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {σ τ : Type}
/-- At most run `i` (which is `r`) changes, and keeps its name and plan, and no name is lost. -/
def Moves (z : RState F M) (i : ℕ) (r : Run F M) (z' : RState F M) : Prop :=
  z.names ⊆ z'.names ∧ (z'.runs = z.runs ∨ ∃ r', z'.runs = z.runs.set i r' ∧ r'.sid = r.sid ∧ r'.plan = r.plan)
/-- What the proof needs of the base: its steps change runs and names as the engine does, and a read of seeds gives `sv`. -/
structure BaseOk {Q : Type} {R : Q → Type} (base : Ops F M W Q R σ) (sv : Request → Sid → Piece → Sid → Seed F M) : Prop where
  ora : ∀ y z s, Leaves (fun q => q.2.1.runs = z.runs ∧ z.names ⊆ q.2.1.names) (base.ora y (z, s))
  seeds : ∀ rq sd z s, Leaves (fun q => q.1 = sv rq sd ∧ z.Frame q.2.1) (base.seeds rq sd (z, s))
  part : ∀ i r rq sd x mac z s, Leaves (fun q => Moves z i r q.2.1) (base.part i r rq sd x mac (z, s))
  take : ∀ i r b z s, Leaves (fun q => Moves z i r q.2.1) (base.take i r b (z, s))
theorem named_subset (z : RState F M) (rq : Request) (sd : Sid) : z.names ⊆ (z.named rq sd).names := by
  unfold RState.named; split_ifs <;> exact List.subset_append_left _ _
theorem stageClose_leaves {Q : Type} {R : Q → Type} (X : Plug F M Q R σ) (A : Mat) (c : Corruption) (i : ℕ) (r : Run F M)
    (b : Body F) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (S : Stored F M)
    (out : Option (Option (Body F) × Bool)) (st : RunState F M) (z : RState F M) (s : σ) :
    Leaves (fun q => q.2.1.runs = z.runs.set i { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) } ∧
      q.2.1.names = z.names ∧ (q.2.1.Live → ¬ (out.isSome ∧ ¬ ∀ x ∈ b.coin, x.1 = shown ((seed (pieceOf (1 - r.me)) sd).coins r.me)
        ⟨(coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩))) (stageClose X A c i r b rq sd seed S out st z s) := by
  have live {k₁ k₂ : Prop} (h : ((z.slip .coin k₁).slip .signerRel k₂).Live) : ¬ k₁ :=
    (RState.live_of_slip (RState.live_of_slip h).2).1
  unfold stageClose
  rcases out with _ | o
  · refine leaves_pure ?_
    dsimp only
    split_ifs <;> exact ⟨by simp [RState.setRun, RState.drop], by simp [RState.setRun, RState.drop], fun _ h => by simp at h⟩
  · dsimp only
    split_ifs
    · exact leaves_bind_all _ fun q => leaves_pure ⟨by simp [RState.setRun, RState.keep, RState.join],
        by simp [RState.setRun, RState.keep, RState.join], fun h => live h⟩
    · exact leaves_pure ⟨by simp [RState.setRun, RState.keep], by simp [RState.setRun, RState.keep], fun h => live h⟩
    · exact leaves_pure ⟨by simp [RState.setRun], by simp [RState.setRun], fun h => live h⟩

variable {own : Request → Sid → Signer → Tabs} {g₀ : (y : W.Q ⊕ Call F M) → τ → PMF (Two W.R (Call.Reply F M) y × τ)}
  {Wt : τ → F.E → Weights F → Prop} (hT : Tracks g₀ Wt) {X : Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ}
  (hora : ∀ y, X.ora y = call (R := Two W.R (Call.Reply F M)) (Sum.inr y)) (hC : Facts.Causal) {c : Corruption} {A : Mat}
  {sv raw : Request → Sid → Piece → Sid → Seed F M} {base : Ops F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ}
  (hB : BaseOk base sv)
  (hP : ∀ (r : Run F M) rq sd, c.At rq.plan.roles (roleOf (1 - r.me)) → Paired own X (Run.inputs F M A r rq sd (sv rq sd))
    (Run.inputs F M A r rq sd (raw rq sd)) (partOfSeeds A rq sd (raw rq sd) r.me))
  (hm : ∀ rq sd me, rq.plan.Ok → (own rq sd me).1.sum ≤ Facts.maxSlots)
  {z : RState F M} {s : σ} {G : Store F M} {t : τ} {g : Ghost F} (hz : z.Good c) (h : Mine c A sv raw Wt z G t g)
include hT hora hC hB hP hz h
theorem wp_stagePart {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) {rq : Request} {sd : Sid} (hrq : r.request = some rq)
    (hsd : r.sid = some sd) (hp : r.st.part = none) (hf : r.st.failed = false) (hb : ¬ BothHonest c r.plan.roles) (x : Part F M)
    (mac : B32) : Wp own g₀ (fun q => ¬ q.2.1.Live) (fun q u => Mine c A sv raw Wt q.2.1 G u.1 u.2)
      (stagePart (boxed X) A (base.via up) c i r rq sd x mac z s G) (t, g) := by
  unfold stagePart
  refine (wp_up₂ hT (hB.seeds rq sd z s) t g).seq ?_
  rintro ⟨seed, z₁, s₁⟩ ⟨t₁, g⟩ ⟨⟨rfl, fr⟩, e₁, rfl⟩
  dsimp only at fr e₁ ⊢
  refine (wp_ora hT _ t₁ g).seq ?_
  rintro mac' ⟨t₂, g⟩ ⟨e₂, rfl⟩
  have e := e₁.trans e₂
  have failed (k : Prop) : Mine c A sv raw Wt ((z₁.slip .part k).setRun i { r with st := { r.st with failed := true } }) G t₂ g :=
    h.exempt hi (r' := { r with st := { r.st with failed := true } }) (by simp [RState.setRun, fr.1]) rfl (.inr rfl) (by simp [RState.setRun, fr.2.1]) e
  rcases hG : G sd with _ | S
  · exact .ret (failed _)
  have hc := request_plan hrq ▸ faces hz hi hb
  have hSr : S.rq = rq := hz.names.one _ (h.stored sd S hG).1 _ (named_of hz hi hrq hsd) rfl
  obtain ⟨ρ, hρ, hbase⟩ := (h.stored sd S hG).2 r.me (hSr ▸ hc)
  rw [hSr] at hbase
  obtain ⟨-, o₂, o₃⟩ := h.runs i r hi rq sd hrq hsd hb hf
  dsimp only
  split_ifs
  · refine (wp_nextBody hT hora hC (hP r rq sd hc) (st := { r.st with part := some (S.part r.me) }) hρ (hbase.mono e) (o₃ ρ hρ)
      ⟨o₂.1.1, o₂.1.2, o₂.1.3, o₂.1.4, o₂.1.5, o₂.1.6⟩ o₂.2 fun _ => o₂.3).seq ?_
    rintro out ⟨t₃, g₃⟩ ⟨e₃, ρ', eg, b₁, b₂, b₃, b₄⟩
    dsimp only [Run.inputs] at eg
    subst eg
    refine .ret ?_
    dsimp only
    exact h.active hz hi hrq hsd hb hG (st := { r.st with part := some (S.part r.me), mine := r.st.mine ++ [out] }) (d := r.done)
      (gs := some S.gs) (by simp [RState.setRun, fr.1]) (by simp [RState.setRun, fr.2.1])
      (e.trans e₃) b₁ fun _ => ⟨b₂, b₃, (halves_mine_mine { r.st with part := some (S.part r.me) } out).symm ▸ b₄, o₂.3⟩
  · have key (k : Prop) : Mine c A sv raw Wt ((z₁.slip .part k).setRun i
        { r with st := { r.st with part := some (S.part r.me) }, gs := some S.gs }) G t₂ g := by
      have := h.active (z' := (z₁.slip .part k).setRun i
          { r with st := { r.st with part := some (S.part r.me) }, gs := some S.gs }) hz hi hrq hsd hb hG
        (st := { r.st with part := some (S.part r.me) }) (d := r.done) (gs := some S.gs) (by simp [RState.setRun, fr.1])
        (by simp [RState.setRun, fr.2.1]) e (hbase.mono e)
        fun _ => ⟨o₃ ρ hρ, ⟨o₂.1.1, o₂.1.2, o₂.1.3, o₂.1.4, o₂.1.5, o₂.1.6⟩, o₂.2, o₂.3⟩
      rwa [← hρ, update_eq_self] at this
    exact .ret (key _)
  · exact .ret (failed _)
theorem wp_stageTake {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) (hb : ¬ BothHonest c r.plan.roles) (b : Body F) :
    Wp own g₀ (fun q => ¬ q.2.1.Live) (fun q u => Mine c A sv raw Wt q.2.1 G u.1 u.2)
      (stageTake (boxed X) A (base.via up) c i r b z s G) (t, g) := by
  unfold stageTake
  split
  swap
  · exact .ret h
  rename_i rq sd P hrq hsd hP'
  split_ifs with hg
  swap
  · exact .ret h
  refine (wp_up₂ hT (hB.seeds rq sd z s) t g).seq ?_
  rintro ⟨seed, z₁, s₁⟩ ⟨t₁, g⟩ ⟨⟨rfl, fr⟩, e₁, rfl⟩
  dsimp only at fr e₁ ⊢
  rcases hG : G sd with _ | S
  · exact .ret (h.frame fr.1 (fr.2.1 ▸ List.Subset.refl _) e₁)
  have hc := request_plan hrq ▸ faces hz hi hb
  have hSr : S.rq = rq := hz.names.one _ (h.stored sd S hG).1 _ (named_of hz hi hrq hsd) rfl
  obtain ⟨ρ, hρ, hbase⟩ := (h.stored sd S hG).2 r.me (hSr ▸ hc)
  rw [hSr] at hbase
  obtain ⟨-, o₂, o₃⟩ := h.runs i r hi rq sd hrq hsd hb (by simpa using hg.1)
  have close (out st) : stageClose (boxed X) A c i r b rq sd (sv rq sd) S out st z₁ s₁ =
      (stageClose X A c i r b rq sd (sv rq sd) S out st z₁ s₁).via up := (stageClose_via up X A c ..).symm
  refine (wp_take hT hora hC (hP r rq sd hc) hρ (hbase.mono e₁) (o₃ ρ hρ) o₂ b).bind ?_ ?_
  · rintro ⟨out, st⟩ ⟨t₂, g₂⟩ ⟨e₂, ρ', eg, b₁, b₂⟩
    dsimp only [Run.inputs] at eg
    subst eg
    dsimp only at e₂ b₁ b₂ ⊢
    rw [close]
    refine wp_up hT (stageClose_leaves X A c ..) _ _ fun q t₃ hq e₃ => ?_
    dsimp only
    exact h.active hz hi hrq hsd hb hG (gs := r.gs) (fr.1 ▸ hq.1) (by rewrite [hq.2.1, fr.2.1]; exact List.Subset.refl _)
      (e₁.trans (e₂.trans e₃)) (b₁.mono e₃) b₂
  · rintro ⟨out, st⟩ hd
    exact leaves_mono (stageClose_leaves (boxed X) A c ..) fun q hq hl => hq.2.2 hl hd
omit hora hC hP hz in
theorem wp_moves {α : Type} {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) (hb : BothHonest c r.plan.roles)
    {p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (α × RState F M × σ)} (hp : Leaves (fun q => Moves z i r q.2.1) p) :
    Wp own g₀ (fun q => ¬ q.2.1.Live) (fun q u => Mine c A sv raw Wt q.2.1 G u.1 u.2) (p.via up) (t, g) := by
  refine wp_up hT hp t g fun q t' hq e => ?_
  rcases hq.2 with hr | ⟨r', hr, hs, hpl⟩
  · exact h.frame hr hq.1 e
  · exact h.exempt hi hr hs (.inl (hpl ▸ hb)) hq.1 e
include hm in
/-- **Each step of the engine calls the box in order**, and keeps the records in agreement on live and good results. -/
theorem wp_step (pc : Party → ModPair) (x : FCall W F M) :
    Wp own g₀ (fun q => ¬ q.2.1.Live) (fun q u => q.2.1.Good c → Mine c A sv raw Wt q.2.1 q.2.2.2 u.1 u.2)
      (engineWith c (Ops.stage (boxed X) A (base.via up) c pc) x (z, s, G)) (t, g) := by
  have same {α : Type} (a : α) : Wp own g₀ (fun q : α × RState F M × σ => ¬ q.2.1.Live)
      (fun q u => q.2.1.Good c → Mine c A sv raw Wt q.2.1 G u.1 u.2) (pure (a, z, s)) (t, g) := .ret fun _ => h
  have take {i r} (hi : z.runs[i]? = some r) (b : Body F) : Wp own g₀ (fun q => ¬ q.2.1.Live)
      (fun q u => q.2.1.Good c → Mine c A sv raw Wt q.2.1 G u.1 u.2)
      ((Ops.frozen (boxed X) A (base.via up) c G).take i r b (z, s)) (t, g) := by
    show Wp own g₀ _ _ (if _ then _ else _) _
    split_ifs with hb
    · exact (wp_moves hT hB h hi hb (hB.take i r b z s)).mono fun _ _ h _ => h
    · exact (wp_stageTake hT hora hC hB hP hz h hi hb b).mono fun _ _ h _ => h
  have fail {i r} (hi : z.runs[i]? = some r) : Mine c A sv raw Wt (z.failRun i r) G t g := by
    refine h.exempt hi (r' := { r with st := { r.st with failed := true } }) ?_ rfl (.inr rfl) ?_ (Ext.refl t) <;>
      unfold RState.failRun <;> split_ifs <;> first | rfl | exact List.Subset.refl _
  by_cases hx : IsDeal x
  · obtain ⟨rq, t₁, t₂, rfl⟩ := hx.eq
    rw [engineWith_stage_deal]
    split_ifs with hd
    swap
    · exact .ret fun _ => h
    unfold stageDeal
    refine (wp_up' hT (base.sid rq (z, s)) t g).seq ?_
    rintro ⟨sd, s₁⟩ ⟨t₁, g⟩ ⟨e₁, rfl⟩
    refine (wp_up₂ hT (hB.seeds rq sd _ s₁) t₁ g).seq ?_
    rintro ⟨seed, z₂, s₂⟩ ⟨t₂, g⟩ ⟨⟨rfl, fr⟩, e₂, rfl⟩
    dsimp only at fr e₁ e₂ ⊢
    have hr : z₂.runs = z.runs := fr.1.trans (RState.named_runs ..)
    have hn : z.names ⊆ z₂.names := fr.2.1 ▸ named_subset z rq sd
    split_ifs
    · rcases hG : G sd with _ | S
      · refine (wp_dealFirst hT hora A c pc rq sd _ (h.empty sd hG) fun me => hm rq sd me hd.2).seq ?_
        rintro S ⟨t₃, g₃⟩ ⟨e₃, hS, hg⟩
        refine .ret fun _ => ?_
        dsimp only at e₃ hg ⊢
        exact h.deal (z' := { z₂ with dealt := z₂.dealt ++ [(rq, sd, S.out)] }) hz hG hr hn
          (fr.2.1.symm ▸ RState.named_names z rq sd : (rq, sd) ∈ z₂.names) (e₁.trans (e₂.trans e₃)) hS hg
      · exact .ret fun _ => h.frame hr hn (e₁.trans e₂)
    · exact .ret fun _ => h.frame hr hn (e₁.trans e₂)
  rw [engineWith_stage_frozen _ _ _ _ _ x hx]
  refine Wp.map _ ?_
  rcases x with y | x
  · exact wp_up hT (hB.ora y z s) t g fun q t' hq e _ => h.frame hq.1 hq.2 e
  cases x with
  | deal rq t₁ t₂ => exact absurd trivial hx
  | start plan =>
    simp only [engineWith]
    split_ifs
    · exact .sample fun n => .ret fun hz' => h.append hz' (congrArg (· ++ _) (RState.slip_runs z _ _)) rfl
        (by simp [RState.reads, beside]) (Ext.refl t)
    · exact same _
  | join plan n₁ =>
    simp only [engineWith]
    split_ifs
    swap
    · exact same _
    refine .sample fun n => (wp_up' hT (base.sid _ (z, s)) t g).seq ?_
    rintro ⟨sd, s₁⟩ ⟨t₁, g⟩ ⟨e₁, rfl⟩
    refine (wp_up₂ hT (hB.seeds _ sd _ s₁) t₁ g).seq ?_
    rintro ⟨seed, z₂, s₂⟩ ⟨t₂, g⟩ ⟨⟨-, fr⟩, e₂, rfl⟩
    refine .ret fun hz' => h.append hz' (congrArg (· ++ _) (fr.1.trans (by simp))) rfl ?_ (e₁.trans e₂)
    show z.names ⊆ z₂.names
    rw [show z₂.names = _ from fr.2.1]
    exact (RState.slip_names z _ _).symm ▸ named_subset _ _ _
  | adopt i n₂ =>
    simp only [engineWith]
    rcases hi : z.runs[i]? with _ | r
    · exact same _
    dsimp only
    split_ifs with hg
    swap
    · exact same _
    refine (wp_up' hT (base.sid _ (z, s)) t g).seq ?_
    rintro ⟨sd, s₁⟩ ⟨t₁, g⟩ ⟨e₁, rfl⟩
    refine (wp_up₂ hT (hB.seeds _ sd _ s₁) t₁ g).seq ?_
    rintro ⟨seed, z₂, s₂⟩ ⟨t₂, g⟩ ⟨⟨-, fr⟩, e₂, rfl⟩
    have hr : z₂.runs = z.runs := fr.1.trans (RState.named_runs ..)
    have hs := hz.otherName r (List.mem_of_getElem? hi) hg.2
    refine .ret fun hz' => h.fresh (i := i) (r' := { r with other := some n₂, sid := some sd }) hz' ?_
      (hz.noName r (List.mem_of_getElem? hi) hs).1 (fun j r₀ hj hne => ?_) (fun j r₀ hj hne => ?_)
      (fr.2.1 ▸ named_subset z _ sd) (e₁.trans e₂)
    · exact List.getElem?_set_self (l := z₂.runs) (hr ▸ (List.getElem?_eq_some_iff.1 hi).1)
    · exact hr ▸ (List.getElem?_set_ne hne.symm).symm.trans hj
    · have : j ≠ i := fun e => by subst e; exact hne (Option.some.inj (hi.symm.trans hj) ▸ hs)
      exact ⟨this, (List.getElem?_set_ne this.symm).trans (hr ▸ hj)⟩
  | part i x mac =>
    simp only [engineWith]
    rcases hi : z.runs[i]? with _ | r
    · exact same _
    dsimp only
    rcases hrq : r.request with _ | rq <;> rcases hsd : r.sid with _ | sd <;> try exact same _
    dsimp only
    split_ifs with hg
    swap
    · exact same _
    show Wp own g₀ _ _ (if _ then _ else _) _
    split_ifs with hb
    · exact (wp_moves hT hB h hi hb (hB.part i r rq sd x mac z s)).mono fun _ _ h _ => h
    · exact (wp_stagePart hT hora hC hB hP hz h hi hrq hsd hg.1 (by simpa using hg.2.1) hb x mac).mono fun _ _ h _ => h
  | body i b =>
    simp only [engineWith]
    rcases hi : z.runs[i]? with _ | r
    · exact same _
    dsimp only
    rcases r.request with _ | rq
    · exact same _
    dsimp only
    split_ifs
    · exact take hi b
    · exact same _
  | relay i =>
    simp only [engineWith]
    rcases hi : z.runs[i]? with _ | r
    · exact same _
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try exact same _
    dsimp only
    split_ifs
    · exact same _
    rcases z.runs.find? _ with _ | r'
    · exact same _
    dsimp only
    rcases r'.st.mine[r.st.theirs.length]? with _ | b
    · exact same _
    dsimp only
    split_ifs
    · exact take hi b
    · exact .ret fun _ => fail hi
  | sign x =>
    cases x <;> first
      | exact same _
      | exact Wp.map _ (wp_up hT (leaves_true (fun _ => trivial) (base.sign _ (z, s))) t g fun _ _ _ e _ =>
          h.frame rfl (List.Subset.refl _) e)
  | spoil i =>
    simp only [engineWith]
    rcases hi : z.runs[i]? with _ | r
    · exact same _
    dsimp only
    split_ifs
    · exact .ret fun _ => fail hi
    · exact same _
  | view i => exact same _
  | onlineKey i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · exact same _
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try exact same _
    refine (wp_up₂ hT (hB.seeds rq sd z s) t g).seq ?_
    rintro ⟨seed, z₂, s₂⟩ ⟨t₂, g⟩ ⟨⟨-, fr⟩, e₂, rfl⟩
    exact .ret fun _ => h.frame fr.1 (fr.2.1 ▸ List.Subset.refl _) e₂
end Step
end Nunatak.Engine.Toward
