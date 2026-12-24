import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
/-! No double spend (Theorem 1) for any exclusion scheme that satisfies `Good`, and for the scheme with era identifiers and bridges. -/
set_option linter.unusedSectionVars false
namespace ExclusionSafety
variable {Note Node Pay Salt Key : Type}

structure Tile (Node Salt : Type) where
  v : Node
  lo : Nat
  hi : Nat
  salt : Salt
deriving DecidableEq

/-- G is the life of an anchor, ep the epoch of a height, f0 the frontier, low e the least target for an entry filed at e
(the era term of C1), A e the nodes that contain e, pub n e the entry of note n at e, key its tile key, ext the key that a tile
takes from an entry, conf the conflict test. -/
structure Params (Note Node Pay Salt Key : Type) where
  G : Nat
  ep : Nat → Nat
  f0 : Nat → Nat
  low : Nat → Nat
  A : Nat → List Node
  birth : Note → Nat
  pub : Note → Nat → Pay
  key : Note → Tile Node Salt → Key
  ext : Pay × Nat → Tile Node Salt → Key
  conf : Pay × Nat → Pay × Nat → Bool

/-- The target of the basic form of C1. -/
def Params.f (P : Params Note Node Pay Salt Key) (h : Nat) : Nat := max (P.f0 h) (P.low (P.ep h))

/-- The only facts the safety proof uses. -/
structure Good (P : Params Note Node Pay Salt Key) : Prop where
  ep : Monotone P.ep
  f0 : Monotone P.f0
  ext : ∀ n e T, T.v ∈ P.A e → P.ext (P.pub n e, e) T = P.key n T
  conf : ∀ n e e1, P.low e1 ≤ e → P.low e ≤ e1 → P.conf (P.pub n e, e) (P.pub n e1, e1) = true

structure State (Note Node Pay Salt Key : Type) where
  t : Nat
  win : List (Pay × Nat)
  hist : List (Pay × Nat)
  tiles : List (Tile Node Salt × List Key)
  outs : List (Note × Nat)
  cks : List (Note × Nat × Nat)
  spent : List (Note × Nat)

inductive Src where
  | fromLeaf (t0 : Nat)
  | ck (c h0 : Nat)

abbrev Slot (Node Salt Key : Type) := (Tile Node Salt × List Key) × Bool

/-- wait n passes n blocks. cert admits a tile. pad files any entry at epoch e (dummy and checkpoint slots, and all other
notes' entries). out appends a note. ckpt records a checkpoint up to c' under anchor h. spend has anchor h, filing epoch e and
target f. -/
inductive Event (Note Node Pay Salt Key : Type) where
  | wait (n : Nat)
  | cert (T : Tile Node Salt) (ks : List Key)
  | pad (e : Nat) (p : Pay)
  | out (n : Note)
  | ckpt (h : Nat) (n : Note) (s : Src) (cov : List (Slot Node Salt Key)) (c' : Nat)
  | spend (h e f : Nat) (n : Note) (s : Src) (cov : List (Slot Node Salt Key))

section
variable [DecidableEq Note] [DecidableEq Node] [DecidableEq Salt] [DecidableEq Key]
variable (P : Params Note Node Pay Salt Key)

def fresh (st : State Note Node Pay Salt Key) (a : Pay × Nat) : Prop :=
  ∀ b ∈ st.win, P.conf a b = false
instance (st) (a) : Decidable (fresh P st a) := by unfold fresh; infer_instance

/-- Epoch e has begun and is not closed for block t. -/
def filingOK (st : State Note Node Pay Salt Key) (e : Nat) : Prop := P.ep (st.t - P.G) ≤ e ∧ e ≤ P.ep st.t
instance (st) (e) : Decidable (filingOK P st e) := by unfold filingOK; infer_instance

/-- Rule C1 for anchor h, filing epoch e and target f. -/
def timingOK (st : State Note Node Pay Salt Key) (h e f : Nat) : Prop :=
  h < st.t ∧ P.ep h ≤ e ∧ filingOK P st e ∧ P.f0 (st.t - P.G) ≤ f ∧ P.low e ≤ f
instance (st) (h e f) : Decidable (timingOK P st h e f) := by unfold timingOK; infer_instance

def srcC (n : Note) : Src → Nat
  | .fromLeaf _ => P.birth n
  | .ck c _ => c

def srcOK (st : State Note Node Pay Salt Key) (h : Nat) (n : Note) : Src → Prop
  | .fromLeaf t0 => (n, t0) ∈ st.outs ∧ t0 ≤ h
  | .ck c h0 => (n, c, h0) ∈ st.cks ∧ h0 ≤ h
instance (st : State Note Node Pay Salt Key) (h n s) : Decidable (srcOK st h n s) := by
  cases s <;> (unfold srcOK; infer_instance)

/-- Running-pointer rule. z starts at the source epoch (birth or checkpoint). A slot is skipped (z unchanged, nothing
checked), or is a certified tile with lo ≤ z that lacks the note's key, and z becomes max z hi. -/
def coverOK (tiles : List (Tile Node Salt × List Key)) (n : Note) (tgt : Nat) :
    Nat → List (Slot Node Salt Key) → Prop
  | z, [] => tgt ≤ z
  | z, (_, true) :: r => coverOK tiles n tgt z r
  | z, (T, false) :: r =>
      (T ∈ tiles ∧ T.1.lo ≤ z ∧ P.key n T.1 ∉ T.2) ∧ coverOK tiles n tgt (max z T.1.hi) r
instance decCover (tiles) (n : Note) (tgt) : ∀ p r, Decidable (coverOK P tiles n tgt p r)
  | _, [] => by unfold coverOK; infer_instance
  | z, (_, true) :: r => by unfold coverOK; exact decCover tiles n tgt z r
  | z, (T, false) :: r => by
      unfold coverOK
      have := decCover tiles n tgt (max z T.1.hi) r
      infer_instance

def certOK (st : State Note Node Pay Salt Key) (T : Tile Node Salt) (ks : List Key) : Prop :=
  (∀ x < T.hi, T.lo ≤ x → T.v ∈ P.A x) ∧ T.hi ≤ P.ep (st.t - P.G) ∧
  ∀ a ∈ st.hist, T.lo ≤ a.2 → a.2 < T.hi → P.ext a T ∈ ks
instance (st T ks) : Decidable (certOK P st T ks) := by unfold certOK; infer_instance

def push (st : State Note Node Pay Salt Key) (a : Pay × Nat) :
    State Note Node Pay Salt Key := { st with win := a :: st.win, hist := a :: st.hist }

def step (st : State Note Node Pay Salt Key) :
    Event Note Node Pay Salt Key → Option (State Note Node Pay Salt Key)
  | .wait n => some { st with t := st.t + n,
                              win := st.win.filter (fun a => P.f0 (st.t + n - P.G) ≤ a.2) }
  | .cert T ks => if certOK P st T ks then some { st with tiles := (T, ks) :: st.tiles } else none
  | .pad e p => if filingOK P st e ∧ fresh P st (p, e) then some (push st (p, e)) else none
  | .out n => if P.birth n ≤ P.ep st.t then some { st with outs := (n, st.t) :: st.outs } else none
  | .ckpt h n s cov c' =>
      if h < st.t ∧ srcOK st h n s ∧ coverOK P st.tiles n c' (srcC P n s) cov then
        some { st with cks := (n, c', h) :: st.cks }
      else none
  | .spend h e f n s cov =>
      if timingOK P st h e f ∧ srcOK st h n s ∧ coverOK P st.tiles n f (srcC P n s) cov ∧
          fresh P st (P.pub n e, e) then
        some { push st (P.pub n e, e) with spent := (n, e) :: st.spent }
      else none

def init : State Note Node Pay Salt Key := ⟨0, [], [], [], [], [], []⟩

def run (st : State Note Node Pay Salt Key) :
    List (Event Note Node Pay Salt Key) → Option (State Note Node Pay Salt Key)
  | [] => some st
  | ev :: r => (step P st ev).bind (fun s => run s r)

/-- What a passing cover check means. -/
theorem cover_sem (tiles : List (Tile Node Salt × List Key)) (n : Note) (tgt : Nat) :
    ∀ (r : List (Slot Node Salt Key)) (p : Nat), coverOK P tiles n tgt p r →
    ∀ x, p ≤ x → x < tgt → ∃ T ∈ tiles, T.1.lo ≤ x ∧ x < T.1.hi ∧ P.key n T.1 ∉ T.2
  | [], p, h, x, h2, h3 => by unfold coverOK at h; omega
  | (_, true) :: r, p, h, x, h2, h3 => by
      unfold coverOK at h; exact cover_sem tiles n tgt r p h x h2 h3
  | (T, false) :: r, p, h, x, h2, h3 => by
      unfold coverOK at h
      obtain ⟨ha, hb⟩ := h
      by_cases hx : T.1.hi ≤ x
      · exact cover_sem tiles n tgt r _ hb x (max_le h2 hx) h3
      · exact ⟨T, ha.1, ha.2.1.trans h2, by omega, ha.2.2⟩

structure Inv (st : State Note Node Pay Salt Key) : Prop where
  sp : ∀ n e, (n, e) ∈ st.spent → P.birth n ≤ e ∧ (∃ t0, (n, t0) ∈ st.outs) ∧
        (P.pub n e, e) ∈ st.hist ∧ (P.low e ≤ P.birth n ∨ P.low e ≤ P.ep (st.t - P.G))
  win : ∀ a ∈ st.hist, P.f0 (st.t - P.G) ≤ a.2 → a ∈ st.win
  tl : ∀ T ∈ st.tiles, certOK P st T.1 T.2
  ck : ∀ n c h0, (n, c, h0) ∈ st.cks → (∀ e, (n, e) ∈ st.spent → c ≤ e) ∧
        (c ≤ P.birth n ∨ c ≤ P.ep (st.t - P.G)) ∧ (∃ t0, (n, t0) ∈ st.outs) ∧ P.birth n ≤ P.ep h0
  pos : ∀ n t0, (n, t0) ∈ st.outs → P.birth n ≤ P.ep t0
  nd : (st.spent.map Prod.fst).Nodup

variable {P}

/-- Lemma 3: the basic form satisfies C1. -/
theorem basic_form (g : Good P) {st : State Note Node Pay Salt Key} {h} (h1 : h < st.t) (h2 : st.t ≤ h + P.G) :
    timingOK P st h (P.ep h) (P.f h) :=
  ⟨h1, le_rfl, ⟨g.ep (by omega), g.ep h1.le⟩, (g.f0 (by omega)).trans (le_max_left _ _), le_max_right _ _⟩

theorem src_facts (hep : Monotone P.ep) {st} (I : Inv P st) {h n s} (hs : srcOK st h n s) :
    (∀ e, (n, e) ∈ st.spent → srcC P n s ≤ e) ∧
    (srcC P n s ≤ P.birth n ∨ srcC P n s ≤ P.ep (st.t - P.G)) ∧ (∃ t0, (n, t0) ∈ st.outs) ∧
    P.birth n ≤ P.ep h := by
  cases s with
  | fromLeaf t0 =>
    exact ⟨fun e he => (I.sp n e he).1, Or.inl le_rfl, ⟨t0, hs.1⟩,
      (I.pos n t0 hs.1).trans (hep hs.2)⟩
  | ck c h0 =>
    obtain ⟨a, b, c', d⟩ := I.ck n c h0 hs.1
    exact ⟨a, b, c', d.trans (hep hs.2)⟩

/-- A valid source and cover put every earlier spend of the note at or after the target. -/
theorem excl (g : Good P) {st} (I : Inv P st) {h n s cov tgt} (hs : srcOK st h n s)
    (hc : coverOK P st.tiles n tgt (srcC P n s) cov) :
    (∀ e, (n, e) ∈ st.spent → tgt ≤ e) ∧ (tgt ≤ P.birth n ∨ tgt ≤ P.ep (st.t - P.G)) := by
  obtain ⟨h1, h2, -, -⟩ := src_facts g.ep I hs
  refine ⟨fun e he => ?_, ?_⟩
  · by_contra hlt
    obtain ⟨T, hT, hlo, hhi, hk⟩ := cover_sem P _ _ _ _ _ hc e (h1 e he) (by omega)
    obtain ⟨-, -, ha, -⟩ := I.sp n e he
    obtain ⟨w1, -, w3⟩ := I.tl T hT
    have := w3 _ ha hlo hhi
    rw [g.ext n e _ (w1 e hhi hlo)] at this
    exact hk this
  · by_cases hle : tgt ≤ srcC P n s
    · omega
    · obtain ⟨T, hT, -, hhi, -⟩ :=
        cover_sem P _ _ _ _ _ hc (tgt - 1) (by omega) (by omega)
      have := (I.tl T hT).2.1
      omega

theorem inv_push {st} (I : Inv P st) {e} (ha : filingOK P st e)
    (p : Pay) : Inv P (push st (p, e)) := by
  have hm := ha.1
  refine ⟨?_, ?_, ?_, I.ck, I.pos, I.nd⟩
  · intro n e he
    obtain ⟨a, b, hx, c⟩ := I.sp n e he
    exact ⟨a, b, List.mem_cons_of_mem _ hx, c⟩
  · intro a hm hf
    rcases List.mem_cons.1 hm with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (I.win a hm hf)
  · intro T hT
    obtain ⟨w1, w2, w3⟩ := I.tl T hT
    refine ⟨w1, w2, fun a hm' h1 h2 => ?_⟩
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exfalso; simp only at h2; omega
    · exact w3 a hm' h1 h2

theorem inv_step (g : Good P) {st st'} (I : Inv P st) {ev}
    (hs : step P st ev = some st') : Inv P st' := by
  have hep := g.ep
  cases ev with
  | wait k =>
    simp only [step, Option.some.injEq] at hs; subst hs
    have h1 : P.ep (st.t - P.G) ≤ P.ep (st.t + k - P.G) := hep (by omega)
    have h2 : P.f0 (st.t - P.G) ≤ P.f0 (st.t + k - P.G) := g.f0 (by omega)
    refine ⟨?_, ?_, ?_, ?_, I.pos, I.nd⟩
    · intro n e he
      obtain ⟨a, b, c, d⟩ := I.sp n e he
      exact ⟨a, b, c, d.imp id (fun x => x.trans h1)⟩
    · intro a ha hl
      exact List.mem_filter.2 ⟨I.win a ha (h2.trans hl), by simpa using hl⟩
    · intro T hT
      obtain ⟨w1, w2, w3⟩ := I.tl T hT
      exact ⟨w1, w2.trans h1, w3⟩
    · intro n c h0 hm
      obtain ⟨a, b, d⟩ := I.ck n c h0 hm
      exact ⟨a, b.imp id (fun x => x.trans h1), d⟩
  | cert T ks =>
    simp only [step] at hs; split_ifs at hs with hc
    simp only [Option.some.injEq] at hs; subst hs
    refine ⟨I.sp, I.win, ?_, I.ck, I.pos, I.nd⟩
    intro T' hT
    rcases List.mem_cons.1 hT with rfl | hT
    · exact hc
    · exact I.tl T' hT
  | pad e p =>
    simp only [step] at hs; split_ifs at hs with hc
    simp only [Option.some.injEq] at hs; subst hs
    exact inv_push I hc.1 p
  | out n =>
    simp only [step] at hs; split_ifs at hs with hp
    simp only [Option.some.injEq] at hs; subst hs
    refine ⟨?_, I.win, I.tl, ?_, ?_, I.nd⟩
    · intro m e he
      obtain ⟨a, ⟨t0, b⟩, c⟩ := I.sp m e he
      exact ⟨a, ⟨t0, List.mem_cons_of_mem _ b⟩, c⟩
    · intro m c h0 hm
      obtain ⟨a, b, ⟨t0, d⟩, e⟩ := I.ck m c h0 hm
      exact ⟨a, b, ⟨t0, List.mem_cons_of_mem _ d⟩, e⟩
    · intro m t0 hm
      rcases List.mem_cons.1 hm with h | hm
      · cases h; exact hp
      · exact I.pos m t0 hm
  | ckpt h n s cov c' =>
    simp only [step] at hs; split_ifs at hs with hc
    simp only [Option.some.injEq] at hs; subst hs
    refine ⟨I.sp, I.win, I.tl, ?_, I.pos, I.nd⟩
    intro m c h0 hm
    rcases List.mem_cons.1 hm with h | hm
    · cases h
      obtain ⟨a, b⟩ := excl g I hc.2.1 hc.2.2
      obtain ⟨-, -, c, d⟩ := src_facts hep I hc.2.1
      exact ⟨a, b, c, d⟩
    · exact I.ck m c h0 hm
  | spend h e1 f n s cov =>
    simp only [step] at hs; split_ifs at hs with hc
    simp only [Option.some.injEq] at hs; subst hs
    obtain ⟨⟨-, hhe, ha, hf0, hlow⟩, hsrc, hcov, hfr⟩ := hc
    have J := inv_push I ha (P.pub n e1)
    obtain ⟨-, -, ho, hbirth⟩ := src_facts hep I hsrc
    have hop := ha.1
    have hnew : ∀ e, (n, e) ∉ st.spent := by
      intro e he
      have h1 := (excl g I hsrc hcov).1 e he
      obtain ⟨-, -, hah, hk⟩ := I.sp n e he
      have c1 := hfr _ (I.win _ hah (hf0.trans h1))
      rw [g.conf n e1 e (by omega) (hlow.trans h1)] at c1
      cases c1
    refine ⟨?_, J.win, J.tl, ?_, J.pos, ?_⟩
    · intro m e he
      rcases List.mem_cons.1 he with h' | he
      · cases h'
        exact ⟨hbirth.trans hhe, ho, List.mem_cons_self, (excl g I hsrc hcov).2.imp hlow.trans hlow.trans⟩
      · exact J.sp m e he
    · intro m c h0 hm
      obtain ⟨a, b, d⟩ := I.ck m c h0 hm
      refine ⟨fun e he => ?_, b, d⟩
      rcases List.mem_cons.1 he with h' | he
      · cases h'
        omega
      · exact a e he
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, I.nd⟩
      obtain ⟨⟨m, e⟩, he, rfl⟩ := List.mem_map.1 hm
      exact hnew e he

theorem inv_init : Inv P (init : State Note Node Pay Salt Key) := by
  constructor <;> simp [init]

theorem inv_run (g : Good P) :
    ∀ (evs) {st st'}, Inv P st → run P st evs = some st' → Inv P st'
  | [], _, _, I, h => by simp only [run, Option.some.injEq] at h; exact h ▸ I
  | ev :: r, st, _, I, h => by
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨s, h1, h2⟩ := h
      exact inv_run g r (inv_step g I h1) h2

/-- No double spend: on every accepted chain no note is spent twice. -/
theorem no_double_spend (g : Good P) (evs) {st}
    (h : run P init evs = some st) : (st.spent.map Prod.fst).Nodup :=
  (inv_run g evs inv_init h).nd

/-- Spent notes form a sub-multiset of created notes. -/
theorem spent_subperm (g : Good P) (evs) {st}
    (h : run P init evs = some st) :
    (st.spent.map Prod.fst).Subperm (st.outs.map Prod.fst) := by
  have I := inv_run g evs inv_init h
  refine I.nd.subperm (fun n hn => ?_)
  obtain ⟨⟨m, e⟩, he, rfl⟩ := List.mem_map.1 hn
  obtain ⟨-, ⟨t0, h0⟩, -⟩ := I.sp m e he
  exact List.mem_map.2 ⟨_, h0, rfl⟩

/-! Completeness. -/
theorem win_sub_step {st st' : State Note Node Pay Salt Key} {ev} (I : ∀ a ∈ st.win, a ∈ st.hist)
    (hs : step P st ev = some st') : ∀ a ∈ st'.win, a ∈ st'.hist := by
  have hp : ∀ b, ∀ a ∈ (push st b).win, a ∈ (push st b).hist := fun b a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (I a ha)
  cases ev <;> simp only [step] at hs
  · cases hs; exact fun a ha => I a (List.mem_filter.1 ha).1
  all_goals (split_ifs at hs; cases hs; first | exact I | exact hp _)

theorem win_sub_run : ∀ (evs) {st st' : State Note Node Pay Salt Key},
    (∀ a ∈ st.win, a ∈ st.hist) → run P st evs = some st' → ∀ a ∈ st'.win, a ∈ st'.hist
  | [], _, _, I, h => by simp only [run, Option.some.injEq] at h; exact h ▸ I
  | ev :: r, st, _, I, h => by
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨s, h1, h2⟩ := h
      exact win_sub_run r (win_sub_step I h1) h2

variable (P) in
/-- A tile holds nothing but keys of entries filed in it. -/
def exact (st : State Note Node Pay Salt Key) (T : Tile Node Salt × List Key) : Prop :=
  ∀ k ∈ T.2, ∃ a ∈ st.hist, T.1.lo ≤ a.2 ∧ a.2 < T.1.hi ∧ P.ext a T.1 = k

variable (P) in
/-- A public cover: certified exact tiles, each starting no later than the previous end. -/
def chain (st : State Note Node Pay Salt Key) (tgt : Nat) :
    Nat → List (Tile Node Salt × List Key) → Prop
  | p, [] => tgt ≤ p
  | p, T :: r => T ∈ st.tiles ∧ exact P st T ∧ T.1.lo ≤ p ∧ chain st tgt T.1.hi r

/-- The honest wallet skips tiles that end by its checkpoint c or start at or after the target. -/
def honest (c tgt : Nat) (r : List (Tile Node Salt × List Key)) : List (Slot Node Salt Key) :=
  r.map (fun T => (T, decide (T.1.hi ≤ c ∨ tgt ≤ T.1.lo)))

theorem chain_cover {st : State Note Node Pay Salt Key} {n c tgt} :
    ∀ (r) (p z), chain P st tgt p r → c ≤ z → (p ≤ z ∨ tgt ≤ z) →
    (∀ T ∈ r, c < T.1.hi → T.1.lo < tgt → ∀ a ∈ st.hist, T.1.lo ≤ a.2 → a.2 < T.1.hi →
      P.ext a T.1 ≠ P.key n T.1) →
    coverOK P st.tiles n tgt z (honest c tgt r)
  | [], p, z, h, _, h2, _ => by
      simp only [chain] at h; simp only [honest, List.map_nil, coverOK]; omega
  | T :: r, p, z, h, h1, h2, hk => by
      obtain ⟨a, b, d, e⟩ := h
      have hk' := fun T' hT => hk T' (List.mem_cons_of_mem _ hT)
      by_cases hs : T.1.hi ≤ c ∨ tgt ≤ T.1.lo
      · simp only [honest, List.map_cons, hs, decide_true, coverOK]
        exact chain_cover r _ z e h1 (by omega) hk'
      · simp only [honest, List.map_cons, hs, decide_false, coverOK]
        refine ⟨⟨a, by omega, fun hm => ?_⟩,
          chain_cover r _ _ e (h1.trans (le_max_left _ _)) (Or.inl (le_max_right _ _)) hk'⟩
        obtain ⟨x, hx, x1, x2, x3⟩ := b _ hm
        exact hk T List.mem_cons_self (by omega) (by omega) x hx x1 x2 x3

/-- Given a run of admitted tiles that starts by the source epoch and reaches the target, the honest spend is accepted
unless a filed entry matches the note's key in a tile that it reads, or an entry in the window conflicts with its entry. -/
theorem no_block {st : State Note Node Pay Salt Key} {h e f n s r p}
    (ha : timingOK P st h e f) (hs : srcOK st h n s)
    (hp : p ≤ srcC P n s) (hc : chain P st f p r)
    (hk : ∀ T ∈ r, srcC P n s < T.1.hi → T.1.lo < f → ∀ a ∈ st.hist, T.1.lo ≤ a.2 →
      a.2 < T.1.hi → P.ext a T.1 ≠ P.key n T.1)
    (hn : ∀ a ∈ st.win, P.conf (P.pub n e, e) a = false) :
    (step P st (.spend h e f n s (honest (srcC P n s) f r))).isSome = true := by
  simp only [step]
  rw [if_pos ⟨ha, hs, chain_cover r p _ hc le_rfl (Or.inl hp) hk, hn⟩]
  rfl

/-- The same for a checkpoint up to c'; no conflict condition on the note is needed. -/
theorem no_block_ckpt {st : State Note Node Pay Salt Key} {h n s r p c'}
    (ha : h < st.t) (hs : srcOK st h n s) (hp : p ≤ srcC P n s) (hc : chain P st c' p r)
    (hk : ∀ T ∈ r, srcC P n s < T.1.hi → T.1.lo < c' → ∀ a ∈ st.hist, T.1.lo ≤ a.2 →
      a.2 < T.1.hi → P.ext a T.1 ≠ P.key n T.1) :
    step P st (.ckpt h n s (honest (srcC P n s) c' r) c') =
      some { st with cks := (n, c', h) :: st.cks } := by
  simp only [step]
  rw [if_pos ⟨ha, hs, chain_cover r p _ hc le_rfl (Or.inl hp) hk⟩]

/-- A note at or past the frontier needs no tile. -/
theorem young_no_lookup {st : State Note Node Pay Salt Key} {n : Note} {c tgt} (h : tgt ≤ c)
    (r : List (Tile Node Salt × List Key)) :
    coverOK P st.tiles n tgt c (r.map (fun T => (T, true))) := by
  induction r with
  | nil => exact h
  | cons _ _ ih => simpa only [List.map_cons, coverOK] using ih

/-- Liveness floor: a closed epoch still in the window has a valid, exact unit tile computed
from the window alone, under any node of that epoch. -/
theorem unit_from_window (g : Good P) (evs) {st : State Note Node Pay Salt Key} {x u σ}
    (hr : run P init evs = some st) (hu : u ∈ P.A x) (hcl : x < P.ep (st.t - P.G))
    (hw : P.f0 (st.t - P.G) ≤ x) :
    let T : Tile Node Salt := ⟨u, x, x + 1, σ⟩
    let ks := (st.win.filter (fun a => a.2 = x)).map (fun a => P.ext a T)
    certOK P st T ks ∧ exact P st (T, ks) := by
  have I := inv_run g evs inv_init hr
  have W := win_sub_run evs (by simp [init]) hr
  refine ⟨⟨fun y h1 h2 => ?_, hcl, fun a ha h1 h2 => ?_⟩, fun k hk => ?_⟩
  · have : y = x := by simp only at h1 h2; omega
    exact this ▸ hu
  · have e : a.2 = x := by simp only at h1 h2; omega
    exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨I.win a ha (by omega), by simpa using e⟩, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    have e : a.2 = x := by simpa using h2
    exact ⟨a, W a h1, by simp only; omega, by simp only; omega, rfl⟩

end

/-! Era ids. A node is an era (inl j) or an inner node (inr v). A payload is
(id, labels of the inner nodes of its epoch, optional bridge). -/
section era
variable {In Id Lab Br : Type} [DecidableEq In] [DecidableEq Id] [DecidableEq Lab] [DecidableEq Br]

structure Era (Note In Id Lab Br Salt Key : Type) where
  E : Nat
  G : Nat
  Q : Nat
  B : Nat
  f0 : Nat → Nat
  inner : Nat → List In
  eraOf : In → Nat
  birth : Note → Nat
  p : Note → Nat → Id
  r : Note → In → Lab
  tr : Id → Br
  kE : Tile (Nat ⊕ In) Salt → Id → Key
  kI : Tile (Nat ⊕ In) Salt → Option Lab → Id → Key

abbrev EPay (In Id Lab Br : Type) := Id × List (In × Lab) × Option Br

def Era.params (X : Era Note In Id Lab Br Salt Key) :
    Params Note (Nat ⊕ In) (EPay In Id Lab Br) Salt Key where
  G := X.G
  ep := fun h => h / X.E
  f0 := X.f0
  low := fun e => e / X.Q * X.Q - X.B
  A := fun e => .inl (e / X.Q) :: (X.inner e).map .inr
  birth := X.birth
  pub := fun n e => (X.p n (e / X.Q), (X.inner e).map (fun v => (v, X.r n v)),
    if (e / X.Q + 1) * X.Q ≤ e + X.B then some (X.tr (X.p n (e / X.Q + 1))) else none)
  key := fun n T => match T.v with
    | .inl j => X.kE T (X.p n j)
    | .inr v => X.kI T (some (X.r n v)) (X.p n (X.eraOf v))
  ext := fun a T => match T.v with
    | .inl _ => X.kE T a.1.1
    | .inr v => X.kI T (a.1.2.1.lookup v) a.1.1
  conf := fun a b =>
    if a.2 / X.Q = b.2 / X.Q then
      decide (a.1.1 = b.1.1 ∧ ∀ x ∈ a.1.2.1, ∀ y ∈ b.1.2.1, x.1 = y.1 → x.2 = y.2)
    else if a.2 / X.Q + 1 = b.2 / X.Q then decide (a.1.2.2 = some (X.tr b.1.1))
    else if b.2 / X.Q + 1 = a.2 / X.Q then decide (b.1.2.2 = some (X.tr a.1.1))
    else false

theorem lookup_map (g : In → Lab) (v : In) : ∀ l : List In, v ∈ l →
    (l.map (fun v => (v, g v))).lookup v = some (g v)
  | a :: l, h => by
      by_cases e : v = a
      · subst e; simp
      · have : (v == a) = false := by simpa using e
        simp only [List.map_cons, List.lookup_cons, this]
        exact lookup_map g v l ((List.mem_cons.1 h).resolve_left e)

theorem adj {Q B e j : Nat} (hQ : 0 < Q) (hB : B ≤ Q) (h1 : e / Q < j) (h2 : j * Q ≤ e + B) :
    e / Q + 1 = j := by
  by_contra hne
  have a : (e / Q + 2) * Q ≤ j * Q := Nat.mul_le_mul_right _ (by omega)
  have b : e < e / Q * Q + Q := Nat.lt_div_mul_add hQ
  rw [Nat.add_mul] at a; omega

theorem Era.good (X : Era Note In Id Lab Br Salt Key) (hQ : 0 < X.Q)
    (hB : X.B ≤ X.Q) (hf : Monotone X.f0)
    (hin : ∀ e, ∀ v ∈ X.inner e, X.eraOf v = e / X.Q) : Good X.params := by
  refine ⟨fun a b h => Nat.div_le_div_right h, hf, ?_, ?_⟩
  · rintro n e ⟨v, lo, hi, s⟩ hv
    simp only [Era.params, List.mem_cons, List.mem_map] at hv ⊢
    rcases hv with rfl | ⟨w, hw, rfl⟩
    · rfl
    · simp only [lookup_map _ w _ hw, hin e w hw]
  · intro n e e1 hlt hfr
    simp only [Era.params] at hlt hfr ⊢
    have d : e1 / X.Q * X.Q ≤ e + X.B := by omega
    have hlo : e / X.Q * X.Q ≤ e1 + X.B := by omega
    rcases Nat.lt_trichotomy (e / X.Q) (e1 / X.Q) with c | c | c
    · have k := adj hQ hB c d
      rw [if_neg (by omega), if_pos k, k, if_pos d]; simp
    · rw [if_pos c, c]
      simp only [List.mem_map, decide_eq_true_eq, true_and]
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
      simp only at hab ⊢; rw [hab]
    · have k := adj hQ hB c hlo
      rw [if_neg (by omega), if_neg (by omega), if_pos k, k, if_pos hlo]; simp

/-- No double spend with per-era ids and bridges. -/
theorem era_no_double_spend [DecidableEq Note] [DecidableEq Salt] [DecidableEq Key]
    (X : Era Note In Id Lab Br Salt Key) (hQ : 0 < X.Q)
    (hB : X.B ≤ X.Q) (hf : Monotone X.f0)
    (hin : ∀ e, ∀ v ∈ X.inner e, X.eraOf v = e / X.Q) (evs) {st}
    (h : run X.params init evs = some st) :
    (st.spent.map Prod.fst).Nodup ∧ (st.spent.map Prod.fst).Subperm (st.outs.map Prod.fst) :=
  ⟨no_double_spend (X.good hQ hB hf hin) evs h, spent_subperm (X.good hQ hB hf hin) evs h⟩

/-- A note's entry does not conflict with another entry if their identifiers differ and neither one's
bridge matches the other's identifier. (`tr` maps an identifier to the form in which a bridge shows it.) -/
theorem era_no_conf (X : Era Note In Id Lab Br Salt Key) (n e) (a : EPay In Id Lab Br × Nat)
    (h1 : X.p n (e / X.Q) ≠ a.1.1) (h2 : X.tr (X.p n (e / X.Q + 1)) ≠ X.tr a.1.1)
    (h3 : a.1.2.2 ≠ some (X.tr (X.p n (e / X.Q)))) :
    X.params.conf (X.params.pub n e, e) a = false := by
  simp only [Era.params]
  split_ifs <;> simp [h1, h2, h3]

/-- The PRF points whose values an entry filed at e shows: its nodes, and the next era if bridged. -/
def Era.shown (X : Era Note In Id Lab Br Salt Key) (e : Nat) : List (Nat ⊕ In) :=
  X.params.A e ++ (if (e / X.Q + 1) * X.Q ≤ e + X.B then [.inl (e / X.Q + 1)] else [])

/-- An entry depends on the note only through the shown points. -/
theorem pub_congr (X : Era Note In Id Lab Br Salt Key) (n m e)
    (hp : ∀ j, .inl j ∈ X.shown e → X.p n j = X.p m j)
    (hr : ∀ v, .inr v ∈ X.shown e → X.r n v = X.r m v) :
    X.params.pub n e = X.params.pub m e := by
  simp only [Era.params, Prod.mk.injEq]
  refine ⟨hp _ (by simp [Era.shown, Era.params]), List.map_congr_left (fun v hv => ?_), ?_⟩
  · rw [hr v (by simp [Era.shown, Era.params, hv])]
  · split_ifs with hb
    · rw [hp _ (by simp [Era.shown, hb])]
    · rfl

/-- An epoch is open in the model exactly if it is not closed in the sense of section 1: t < cl(e + 1). -/
theorem era_open_iff (X : Era Note In Id Lab Br Salt Key) (hE : 0 < X.E) (t e) :
    X.params.ep (t - X.params.G) ≤ e ↔ t < (e + 1) * X.E + X.G := by
  have : 0 < (e + 1) * X.E := Nat.mul_pos (by omega) hE
  simp only [Era.params]
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hE]; simp only [Nat.succ_eq_add_one]; omega

/-- Lemma 10(a) on one chain. A point (identifier or label) queried at height t, after its node has closed, is not shown
by any entry accepted at t' ≥ t, the bridge included. -/
theorem era_queried_not_published (X : Era Note In Id Lab Br Salt Key) (hQ : 0 < X.Q)
    {t t' e : Nat} {v : Nat ⊕ In} (hcl : ∀ x, v ∈ X.params.A x → x < (t - X.G) / X.E)
    (ht : t ≤ t') (ha : (t' - X.G) / X.E ≤ e) : v ∉ X.shown e := by
  have h2 : (t - X.G) / X.E ≤ e := (Nat.div_le_div_right (by omega)).trans ha
  intro hv
  rcases List.mem_append.1 hv with hv | hv
  · have := hcl _ hv; omega
  · split_ifs at hv
    · have q := List.mem_singleton.1 hv
      have := hcl ((e / X.Q + 1) * X.Q) (by
        simp only [Era.params, Nat.mul_div_cancel _ hQ, q]; exact List.mem_cons_self)
      have b : e < e / X.Q * X.Q + X.Q := Nat.lt_div_mul_add hQ
      rw [Nat.add_mul] at this; omega
    · simp at hv

/-- The bridge term adds nothing once the frontier is within B epochs of the anchor. -/
theorem era_f_eq (X : Era Note In Id Lab Br Salt Key) (h) (hB : h / X.E ≤ X.f0 h + X.B) :
    X.params.f h = X.f0 h := by
  have := Nat.div_mul_le_self (h / X.E) X.Q
  simp only [Era.params, Params.f]; omega
end era

#print axioms no_double_spend
#print axioms era_no_double_spend
#print axioms basic_form
#print axioms no_block
#print axioms no_block_ckpt
#print axioms unit_from_window
#print axioms era_no_conf
#print axioms pub_congr
#print axioms era_queried_not_published
end ExclusionSafety
