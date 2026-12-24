import Nunatak.Engine.Proof.Posterior.Factor
import Nunatak.Engine.Proof.Posterior.StageGood
import Nunatak.Engine.Proof.Posterior.Late
import Nunatak.Engine.Proof.Toward.RunInv
/-! # The book of the box and the state of the engine

On a live run of the engine over the box, the book of the box follows the state of the engine (`Link`): a name has a view once
the dealer answered it toward a corrupt signer, the view holds the halves of the honest signer's run, the signing fields are given
for the batches that joined signing, signing holds the pieces that were given, and each kept rounding is the one opened in the
view. This file proves how `Link` passes through the engine's changes of state, and that it puts each question in order. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.Toward Inputs
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}
attribute [local instance] sidEq

/-- The count of openings of a plan. -/
def openings (p : Plan) : ℕ := (if 0 < p.fresh then 16 else 0) + 15
/-- The nonce at slot `n` of the name `s` is a fresh nonce of a batch under the roles that has a view and joined signing, and `g` is
the rounding opened there. -/
def OpenedAt (A : Mat) (b : Book F M) (roles : Roles) (s : Sid) (n : ℕ) (g : Vec 5 (ZMod 8)) : Prop :=
  ∃ V, b.view s = some V ∧ b.out s ≠ none ∧ V.D.rq.plan.roles = roles ∧ n < V.D.rq.plan.fresh ∧ g = V.opened A (toCap n)
/-- The view of a name holds the halves of the run `r`. -/
def Follows (V : View F M) (r : Run F M) : Prop :=
  V.m = halvesOf r.st true ∧ (V.m = [] ∨ (V.gOld = r.gOld ∧ V.t <+: halvesOf r.st false))
/-- What holds of the exchange of a run that faces a corrupt signer. -/
def Faces (G : Store F M) (b : Book F M) (sd : Sid) (r : Run F M) : Prop :=
  Counts (openings r.plan) r.st ∧ (r.st.mine.filterMap (·.fin) ≠ [] → 0 < levelsOut r.st) ∧ (r.st.part ≠ none → G sd ≠ none) ∧
    ∀ V, b.view sd = some V → Follows V r

variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (piece : Party → ModPair) (A : Mat)
/-- **The book follows the engine's state.** -/
structure Link (z : RState F M) (st : Protocol.State M) (G : Store F M) (b : Book F M) : Prop where
  live : ¬ b.spoiled
  views : ∀ sd V, b.view sd = some V → ∃ rq i S, (rq, sd) ∈ z.names ∧ rq.plan.Ok ∧ c.At rq.plan.roles (roleOf i) ∧
    V.D = known Fpr keys piece rq sd i ∧ G sd = some S ∧ S.dealt = V.h
  stored : ∀ sd, G sd ≠ none → ∃ rq, (rq, sd) ∈ z.names ∧ (¬ BothHonest c rq.plan.roles → b.view sd ≠ none)
  runs : ∀ r ∈ z.runs, ∀ sd, r.sid = some sd → ¬ BothHonest c r.plan.roles → Faces G b sd r
  sent : ∀ sd V, b.view sd = some V → V.m ≠ [] → ∃ r ∈ z.runs, r.sid = some sd
  outs : ∀ sd, b.out sd ≠ none ↔ sd ∈ z.settled
  settled : ∀ sd ∈ z.settled, ∃ r ∈ z.runs, r.sid = some sd ∧ r.done
  index : ∀ x ∈ z.index, ∃ rq ω n, (rq, x.1.1) ∈ z.names ∧ b.out x.1.1 = some ω ∧ (st.nonces.map (·.X))[x.2]? = some n ∧
    n (hiddenPiece c rq.plan.roles) = ω.nonce (toCap x.1.2)
  kept : ∀ e ∈ z.kept, ¬ BothHonest c e.2.2.2.1 → OpenedAt A b e.2.2.2.1 e.2.1 e.2.2.1 e.2.2.2.2
  gOld : ∀ r ∈ z.runs, ¬ BothHonest c r.plan.roles → ∀ j x, r.plan.oldAt j = some x →
    OpenedAt A b r.plan.roles x.1 x.2.val (r.gOld j)
  olds : ∀ r ∈ z.runs, ¬ BothHonest c r.plan.roles → ∀ x ∈ r.plan.old, ∃ g, OpenedAt A b r.plan.roles x.1 x.2.val g

theorem link_init : Link c Fpr keys piece A (RState.init F M) ⟨[], [], [], []⟩ (fun _ => none) Book.init := by
  refine ⟨id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [RState.init, Book.init]

variable {c Fpr keys piece A} {z z' : RState F M} {st st' : Protocol.State M} {G : Store F M} {b b' : Book F M}

theorem at_other {roles : Roles} {me : Signer} (h : ¬ BothHonest c roles) (hme : ¬ c.At roles (roleOf me)) :
    c.At roles (roleOf (1 - me)) := by
  by_contra h'
  apply h
  fin_cases me
  · exact ⟨hme, h'⟩
  · exact ⟨h', hme⟩
theorem not_bothHonest {roles : Roles} {i : Signer} (h : c.At roles (roleOf i)) : ¬ BothHonest c roles := by
  rintro ⟨h1, h2⟩
  fin_cases i
  · exact h1 h
  · exact h2 h
theorem at_unique {roles : Roles} {i j : Signer} (h : c.At roles (roleOf i)) (h' : c.At roles (roleOf j)) : i = j :=
  Fin.succ_injective _ (h.2.symm.trans h'.2)
theorem toCap_val (n : Fin cap) : toCap n.val = n := Fin.ext (Nat.mod_eq_of_lt n.2)

/-- The request of a run with a name is the one under that name. -/
theorem plan_of_name (hz : z.Good c) {r : Run F M} (hr : r ∈ z.runs) {sd rq} (hs : r.sid = some sd) (hn : (rq, sd) ∈ z.names) :
    r.plan = rq.plan := by
  obtain ⟨rq', e, n⟩ := hz.names.runs r hr sd hs
  have := hz.names.one _ n _ hn rfl
  simp only at this; subst this
  exact (Run.request_some e).1.symm
/-- A name whose roles have a corrupt signer has at most one run. -/
theorem run_unique (hz : z.Good c) {r r' : Run F M} (hr : r ∈ z.runs) (hr' : r' ∈ z.runs) {sd} (hs : r.sid = some sd)
    (hs' : r'.sid = some sd) (hb : ¬ BothHonest c r.plan.roles) : r' = r := by
  obtain ⟨rq, -, n⟩ := hz.names.runs r hr sd hs
  have e : r'.plan = r.plan := (plan_of_name hz hr' hs' n).trans (plan_of_name hz hr hs n).symm
  have h1 := at_other hb (hz.honest r hr).2.1
  have h2 := at_other hb (e ▸ (hz.honest r' hr').2.1)
  refine hz.unique hr' hr ?_ hs' hs
  have := at_unique h1 h2
  revert this
  generalize r.me = a; generalize r'.me = a'
  fin_cases a <;> fin_cases a' <;> simp

/-- Changes that touch no run, kept nonce, joined batch or index, and only add names. -/
theorem Link.congr (L : Link c Fpr keys piece A z st G b) (hr : z'.runs = z.runs) (hn : z.names ⊆ z'.names)
    (hk : z'.kept = z.kept) (hs : z'.settled = z.settled) (hi : z'.index = z.index) (hst : st'.nonces.map (·.X) = st.nonces.map (·.X)) :
    Link c Fpr keys piece A z' st' G b := by
  refine ⟨L.live, fun sd V h => ?_, fun sd h => ?_, hr ▸ L.runs, hr ▸ L.sent, hs ▸ L.outs, hr ▸ hs ▸ L.settled, fun x hx => ?_,
    hk ▸ L.kept, hr ▸ L.gOld, hr ▸ L.olds⟩
  · obtain ⟨rq, i, S, a, rest⟩ := L.views sd V h
    exact ⟨rq, i, S, hn a, rest⟩
  · obtain ⟨rq, a, rest⟩ := L.stored sd h
    exact ⟨rq, hn a, rest⟩
  · obtain ⟨rq, ω, n, a, a', a'', rest⟩ := L.index x (hi ▸ hx)
    exact ⟨rq, ω, n, hn a, a', hst ▸ a'', rest⟩
theorem Link.frame (L : Link c Fpr keys piece A z st G b) (h : z.Frame z') : Link c Fpr keys piece A z' st G b :=
  L.congr h.1 (h.2.1 ▸ fun _ x => x) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 rfl
theorem Link.slip (L : Link c Fpr keys piece A z st G b) (k : SlipKind) (p : Prop) : Link c Fpr keys piece A (z.slip k p) st G b :=
  L.congr (by simp) (by simp) (by simp) (by simp) (by simp) rfl
theorem Link.named (L : Link c Fpr keys piece A z st G b) (rq : Request) (sd : Sid) :
    Link c Fpr keys piece A (z.named rq sd) st G b := by
  refine L.congr (by simp) ?_ (by simp) ?_ ?_ rfl <;> unfold RState.named <;> split_ifs <;> simp [RState.reads]

theorem OpenedAt.mono {roles s n g} (h : OpenedAt A b roles s n g) (hv : b.out s ≠ none → b'.view s = b.view s)
    (ho : b.out s ≠ none → b'.out s ≠ none) : OpenedAt A b' roles s n g := by
  obtain ⟨V, a, a', rest⟩ := h
  exact ⟨V, (hv a').trans a, ho a', rest⟩

/-- A run with no part, and with its name new or not yet formed, takes the place `i` or is added. -/
theorem Link.newRun (L : Link c Fpr keys piece A z st G b) (hz' : z'.Good c) {nr : Run F M}
    (hmem : ∀ y ∈ z'.runs, y ∈ z.runs ∨ y = nr) (hkeep : ∀ y ∈ z.runs, y.sid ≠ none → y ∈ z'.runs ∧ y ≠ nr) (hnr : nr ∈ z'.runs)
    (hn : z'.names = z.names) (hk : z'.kept = z.kept) (hs : z'.settled = z.settled) (hi : z'.index = z.index)
    (hp : nr.st.part = none)
    (hg : ¬ BothHonest c nr.plan.roles → (∀ j x, nr.plan.oldAt j = some x → OpenedAt A b nr.plan.roles x.1 x.2.val (nr.gOld j)) ∧
      ∀ x ∈ nr.plan.old, ∃ g, OpenedAt A b nr.plan.roles x.1 x.2.val g) : Link c Fpr keys piece A z' st G b := by
  obtain ⟨hm, ht, -⟩ := hz'.noPart nr hnr hp
  refine ⟨L.live, hn ▸ L.views, hn ▸ L.stored, fun y hy sd hsd hb => ?_, fun sd V h h' => ?_, hs ▸ L.outs, fun sd h => ?_,
    hn ▸ hi ▸ L.index, hk ▸ L.kept, fun y hy hb => ?_, fun y hy hb => ?_⟩
  · rcases hmem y hy with hy' | rfl
    · exact L.runs y hy' sd hsd hb
    · have e : y.st = ⟨none, [], [], y.st.failed⟩ := by
        generalize y.st = w at hp hm ht
        cases w; simp only at hp hm ht; subst hp hm ht; rfl
      refine ⟨e ▸ counts_init .., by simp [hm], fun h => absurd hp h, fun V hV => ?_⟩
      have : V.m = [] := by
        by_contra h
        obtain ⟨r, hr, hrs⟩ := L.sent sd V hV h
        obtain ⟨a, a'⟩ := hkeep r hr (by simp [hrs])
        exact a' (run_unique hz' hy a hsd hrs hb)
      exact ⟨by simp [this, halvesOf, hm], .inl this⟩
  · obtain ⟨r, hr, hrs⟩ := L.sent sd V h h'
    exact ⟨r, (hkeep r hr (by simp [hrs])).1, hrs⟩
  · obtain ⟨r, hr, hrs, hd⟩ := L.settled sd (hs ▸ h)
    exact ⟨r, (hkeep r hr (by simp [hrs])).1, hrs, hd⟩
  · rcases hmem y hy with hy' | rfl
    · exact L.gOld y hy' hb
    · exact (hg hb).1
  · rcases hmem y hy with hy' | rfl
    · exact L.olds y hy' hb
    · exact (hg hb).2

/-- The roundings that a new run takes from the kept nonces are those opened in the views. -/
theorem Link.takes (L : Link c Fpr keys piece A z st G b) (hz : z.Good c) {p : Party} {plan : Plan} (ht : z.takes p plan)
    (hb : ¬ BothHonest c plan.roles) : (∀ j x, plan.oldAt j = some x → OpenedAt A b plan.roles x.1 x.2.val (z.gOf p plan j)) ∧
      ∀ x ∈ plan.old, ∃ g, OpenedAt A b plan.roles x.1 x.2.val g := by
  refine ⟨fun j x hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨g, hg⟩, -⟩ := ht.2 x (oldAt_mem hj)
    unfold RState.gOf
    rw [hj]
    dsimp only
    generalize he : List.find? _ z.kept = o
    cases o with
    | none => exact absurd (List.find?_eq_none.1 he _ hg) (by simp)
    | some e =>
      have h1 := List.find?_some he
      simp only [decide_eq_true_eq] at h1
      have h2 := List.mem_of_find?_eq_some he
      obtain ⟨rq, n, er, -⟩ := hz.kept e h2
      obtain ⟨rq', n', er', -⟩ := hz.kept _ hg
      rw [h1.2.1] at n
      have := hz.names.one _ n _ n' rfl
      simp only at this er'; subst this
      have := L.kept e h2 (by rw [er, ← er']; exact hb)
      rw [er, ← er', h1.2.1, h1.2.2] at this
      exact this
  · obtain ⟨⟨g, hg⟩, -⟩ := ht.2 x hx
    exact ⟨g, L.kept _ hg hb⟩

/-- One run with the name `sd` changes, and with it the view of that name. -/
theorem Link.setRun (L : Link c Fpr keys piece A z st G b) (hz : z.Good c) {i : ℕ} {r r' : Run F M} {sd : Sid}
    (hi : z.runs[i]? = some r) (hsd : r.sid = some sd) (e₁ : r'.sid = r.sid) (e₂ : r'.plan = r.plan) (e₃ : r'.gOld = r.gOld)
    (hd : r.done → r'.done) (hl : ¬ b'.spoiled) (ho : b'.out = b.out) (hv : ∀ s, s ≠ sd → b'.view s = b.view s)
    (hv' : b.out sd ≠ none → b'.view sd = b.view sd) (hvb : BothHonest c r.plan.roles → b'.view sd = b.view sd)
    (hV : ∀ V', b'.view sd = some V' → ∃ V, b.view sd = some V ∧ V'.D = V.D ∧ V'.h = V.h)
    (hV' : b.view sd ≠ none → b'.view sd ≠ none) (hf : ¬ BothHonest c r.plan.roles → Faces G b' sd r') :
    Link c Fpr keys piece A (z.setRun i r') st G b' := by
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hr' : r' ∈ (z.setRun i r').runs := List.mem_set (List.getElem?_eq_some_iff.1 hi).1 r'
  have mem : ∀ y ∈ (z.setRun i r').runs, y = r' ∨ (y ∈ z.runs ∧ y.own ≠ r.own) := fun y hy => hz.mem_set hi hy
  have fwd : ∀ y ∈ z.runs, ∃ y' ∈ (z.setRun i r').runs, y'.sid = y.sid ∧ (y.done → y'.done) := fun y hy => by
    by_cases e : y = r
    · exact ⟨r', hr', e ▸ e₁, e ▸ hd⟩
    · exact ⟨y, List.mem_set_of_ne' hy hi e, rfl, id⟩
  have op {roles s n g} (h : OpenedAt A b roles s n g) : OpenedAt A b' roles s n g :=
    h.mono (fun h => if e : s = sd then by subst e; exact hv' h else hv s e) (ho ▸ id)
  refine ⟨hl, fun s V h => ?_, fun s h => ?_, fun y hy s hs hb => ?_, fun s V h h' => ?_, ho ▸ L.outs, fun s h => ?_,
    ho ▸ L.index, fun e he hb => op (L.kept e he hb), fun y hy hb j x hj => ?_, fun y hy hb x hx => ?_⟩
  · by_cases e : s = sd
    · subst e
      obtain ⟨V₀, a, a', a''⟩ := hV V h
      rw [a', a'']; exact L.views s V₀ a
    · exact L.views s V (hv s e ▸ h)
  · obtain ⟨rq, a, a'⟩ := L.stored s h
    refine ⟨rq, a, fun hb => ?_⟩
    by_cases e : s = sd
    · subst e; exact hV' (a' hb)
    · rw [hv s e]; exact a' hb
  · rcases mem y hy with rfl | ⟨hy', hne⟩
    · rw [e₁, hsd] at hs; cases hs
      exact hf (e₂ ▸ hb)
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := L.runs y hy' s hs hb
      refine ⟨a₁, a₂, a₃, fun V hV => a₄ V ?_⟩
      by_cases e : s = sd
      · subst e; exact absurd (run_unique hz hy' hr hs hsd hb ▸ rfl) hne
      · exact hv s e ▸ hV
  · by_cases e : s = sd
    · subst e; exact ⟨r', hr', e₁.trans hsd⟩
    · obtain ⟨y, hy, a⟩ := L.sent s V (hv s e ▸ h) h'
      obtain ⟨y', hy', a', -⟩ := fwd y hy
      exact ⟨y', hy', a'.trans a⟩
  · obtain ⟨y, hy, a, a₁⟩ := L.settled s h
    obtain ⟨y', hy', a', a''⟩ := fwd y hy
    exact ⟨y', hy', a'.trans a, a'' a₁⟩
  · rcases mem y hy with rfl | ⟨hy', -⟩
    · rw [e₂] at hb hj ⊢; rw [e₃]; exact op (L.gOld r hr hb j x hj)
    · exact op (L.gOld y hy' hb j x hj)
  · rcases mem y hy with rfl | ⟨hy', -⟩
    · rw [e₂] at hb hx ⊢; exact (L.olds r hr hb x hx).imp fun _ => op
    · exact (L.olds y hy' hb x hx).imp fun _ => op
/-- One run changes, and the book stays. -/
theorem Link.setRun_same (L : Link c Fpr keys piece A z st G b) (hz : z.Good c) {i : ℕ} {r r' : Run F M} {sd : Sid}
    (hi : z.runs[i]? = some r) (hsd : r.sid = some sd) (e₁ : r'.sid = r.sid) (e₂ : r'.plan = r.plan) (e₃ : r'.gOld = r.gOld)
    (hd : r.done → r'.done) (hf : ¬ BothHonest c r.plan.roles → Faces G b sd r') :
    Link c Fpr keys piece A (z.setRun i r') st G b :=
  L.setRun hz hi hsd e₁ e₂ e₃ hd L.live rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun V h => ⟨V, h, rfl, rfl⟩) id hf
theorem Link.failRun (L : Link c Fpr keys piece A z st G b) (hz : z.Good c) {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r)
    (hp : r.sid ≠ none) : Link c Fpr keys piece A (z.failRun i r) st G b := by
  obtain ⟨sd, hsd⟩ := Option.ne_none_iff_exists'.1 hp
  have := L.setRun_same hz (r' := { r with st := { r.st with failed := true } }) hi hsd rfl rfl rfl id fun hb => by
    obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, rest⟩ := L.runs r (List.mem_of_getElem? hi) sd hsd hb
    exact ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, rest⟩
  unfold RState.failRun
  split_ifs
  · exact this
  · exact this.congr rfl (fun _ x => x) rfl rfl rfl rfl

/-- A name that was not stored has no view, no signing fields and no run with a part, if its roles have a corrupt signer. -/
theorem Link.unstored (L : Link c Fpr keys piece A z st G b) (hz : z.Good c) {rq : Request} {sd : Sid} (hn : (rq, sd) ∈ z.names)
    (hG : G sd = none) : b.view sd = none ∧ (¬ BothHonest c rq.plan.roles → b.out sd = none) := by
  refine ⟨?_, fun hb => ?_⟩
  · cases h : b.view sd with
    | none => rfl
    | some V => obtain ⟨-, -, S, -, -, -, -, e, -⟩ := L.views sd V h; rw [hG] at e; cases e
  · by_contra h
    obtain ⟨r, hr, hs, hd⟩ := L.settled sd ((L.outs sd).1 h)
    refine (L.runs r hr sd hs (plan_of_name hz hr hs hn ▸ hb)).2.2.1 (fun hp => ?_) hG
    rw [(hz.noPart r hr hp).2.2] at hd
    cases hd
/-- The first question on a name is in order. -/
theorem Link.first_inOrder (L : Link c Fpr keys piece A z st G b) (hz : z.Good c) {rq : Request} {sd : Sid} {i : Signer}
    (hn : (rq, sd) ∈ z.names) (hok : rq.plan.Ok) (hc : c.At rq.plan.roles (roleOf i)) (hG : G sd = none) :
    InOrder A b (.first (known Fpr keys piece rq sd i)) := by
  obtain ⟨a, a'⟩ := L.unstored hz hn hG
  have key (rq s) (hn : (rq, s) ∈ z.names) (hok : rq.plan.Ok) : ∀ x ∈ rq.plan.old,
      (if x.1 ∈ z.names.map (·.2) then z.firstAt x.1 + 1 else 0) < if s ∈ z.names.map (·.2) then z.firstAt s + 1 else 0 := by
    intro x hx
    rw [if_pos (List.mem_map_of_mem (f := (·.2)) hn)]
    split
    · next h => exact Nat.succ_lt_succ ((hz.names.old _ hn hok x hx).2 h)
    · omega
  refine ⟨a, a' (not_bothHonest hc), hok, fun s => if s ∈ z.names.map (·.2) then z.firstAt s + 1 else 0, fun s V h => ?_,
    key rq sd hn hok⟩
  obtain ⟨rq', i', -, n, ok, -, e, -⟩ := L.views s V h
  rw [e]; exact key rq' s n ok
/-- The dealer's first answer under a name is stored, with a new view if a signer is corrupt. -/
theorem Link.store (L : Link c Fpr keys piece A z st G b) (hz : z.Good c) {rq : Request} {sd : Sid} (hn : (rq, sd) ∈ z.names)
    (hok : rq.plan.Ok) (hG : G sd = none) (S : Stored F M) {G' : Store F M} (hG' : G' sd = some S) (hGo : ∀ s, s ≠ sd → G' s = G s)
    (hb : (BothHonest c rq.plan.roles ∧ b' = b) ∨ ∃ i y, c.At rq.plan.roles (roleOf i) ∧
      b' = b.note A (.first (known Fpr keys piece rq sd i)) y ∧ S.dealt = y.2) : Link c Fpr keys piece A z st G' b' := by
  obtain ⟨hv0, ho0⟩ := L.unstored hz hn hG
  have hv : ∀ s, s ≠ sd → b'.view s = b.view s := fun s hs => by
    rcases hb with ⟨-, rfl⟩ | ⟨i, y, -, rfl, -⟩
    · rfl
    · exact note_view_ne _ (.first _) y hs
  have ho : b'.out = b.out := by rcases hb with ⟨-, rfl⟩ | ⟨i, y, -, rfl, -⟩ <;> rfl
  have hnew : ∀ V, b'.view sd = some V → V.m = [] ∧ ∃ i, c.At rq.plan.roles (roleOf i) ∧ V.D = known Fpr keys piece rq sd i ∧
      S.dealt = V.h := fun V h => by
    rcases hb with ⟨-, rfl⟩ | ⟨i, y, hc, rfl, e⟩
    · rw [hv0] at h; cases h
    · simp only [Book.note, known_sid, update_self, Option.some.injEq] at h
      subst h
      exact ⟨rfl, i, hc, rfl, e⟩
  have op {roles s n g} (h : OpenedAt A b roles s n g) : OpenedAt A b' roles s n g := by
    have : s ≠ sd := fun e => by obtain ⟨V, a, -⟩ := h; rw [e, hv0] at a; cases a
    exact h.mono (fun _ => hv s this) (ho ▸ id)
  refine ⟨?_, fun s V h => ?_, fun s h => ?_, fun y hy s hs hb' => ?_, fun s V h h' => ?_, ho ▸ L.outs, L.settled,
    ho ▸ L.index, fun e he hb => op (L.kept e he hb), fun y hy hb j x hj => op (L.gOld y hy hb j x hj),
    fun y hy hb x hx => (L.olds y hy hb x hx).imp fun _ => op⟩
  · rcases hb with ⟨-, rfl⟩ | ⟨i, y, hc, rfl, -⟩
    · exact L.live
    · rw [note_spoiled]
      exact fun h => h.elim L.live fun h => h (L.first_inOrder hz hn hok hc hG)
  · by_cases e : s = sd
    · subst e
      obtain ⟨-, i, a, a', a''⟩ := hnew V h
      exact ⟨rq, i, S, hn, hok, a, a', hG', a''⟩
    · rw [hGo s e]; exact L.views s V (hv s e ▸ h)
  · by_cases e : s = sd
    · subst e
      refine ⟨rq, hn, fun hb' => ?_⟩
      rcases hb with ⟨h, -⟩ | ⟨i, y, -, rfl, -⟩
      · exact absurd h hb'
      · simp [Book.note, known_sid]
    · rw [hv s e]; exact L.stored s (hGo s e ▸ h)
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := L.runs y hy s hs hb'
    by_cases e : s = sd
    · subst e
      refine ⟨a₁, a₂, fun _ => by simp [hG'], fun V hV => ?_⟩
      have hp : y.st.part = none := by by_contra h; exact a₃ h hG
      exact ⟨by simp [(hnew V hV).1, halvesOf, (hz.noPart y hy hp).1], .inl (hnew V hV).1⟩
    · exact ⟨a₁, a₂, hGo s e ▸ a₃, fun V hV => a₄ V (hv s e ▸ hV)⟩
  · by_cases e : s = sd
    · subst e; exact absurd (hnew V h).1 h'
    · exact L.sent s V (hv s e ▸ h) h'
end Nunatak.Engine.Posterior
