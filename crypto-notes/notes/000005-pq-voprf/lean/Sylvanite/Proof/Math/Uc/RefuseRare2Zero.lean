import Sylvanite.Proof.Math.Uc.RefuseRare2Base
import Sylvanite.Proof.Math.Uc.RefuseCostBooks
import Sylvanite.Proof.Math.Uc.SimCost
import Sylvanite.Proof.Math.Final.PwBound
/-! The function of an honest key rarely lacks a value at a fresh input. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak β γ : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A} {free : Q → Prop}

namespace Zero

/-- The operations that change keys or fresh inputs. -/
def loud : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ
  | .inr (.srv (.key _)) => 1
  | .inr (.cli (.load _)) => 1
  | .inr (.start ..) => 1
  | _ => 0

def Same (g g' : Ghost C F) : Prop :=
  g'.servers.keys = g.servers.keys ∧ g'.servers.masters = g.servers.masters ∧
    g'.clients.keys = g.clients.keys ∧ g'.nonces = g.nonces

theorem mono {Q R} {p p' : β → Prop} {c : Comp Q R β} (h : Leaves p c) (e : ∀ a, p a → p' a) :
    Leaves p' c := by simpa using h.map' (k := id) e

theorem quiet_srv (q : Srv) (hq : q.wKey = 0) (s : S.Servers) :
    Leaves (fun o => o.2.keys = s.keys ∧ o.2.masters = s.masters) (S.servers q s) := by
  have ok : ∀ {δ} i (d : δ) c, Leaves (fun o => o.2 = s) (S.onKey s i d c) := by
    intro δ i d c; unfold onKey; split
    exacts [.map _ fun _ => rfl, .pure rfl]
  cases q with
  | key _ => cases hq
  | start i t xs => exact (ok ..).then' fun ⟨_, _⟩ e => .pure (by cases e; exact ⟨rfl, rfl⟩)
  | finish j r => simp only [servers]; split; exacts [.map _ fun _ => ⟨rfl, rfl⟩, .pure ⟨rfl, rfl⟩]
  | _ => simp only [servers]; exact mono (ok ..) fun _ e => by rw [e]; exact ⟨rfl, rfl⟩

theorem quiet_step (q) (hq : loud (A := A) q = 0) (g : Ghost C F) :
    Leaves (fun o => Same g o.2) (ghostStep U bytes q g) := by
  have r : Same g g := ⟨rfl, rfl, rfl, rfl⟩
  rcases q with (e | q) | q
  · exact e.elim
  · exact .map _ fun _ => r
  cases q with
  | srv q =>
    exact ((quiet_srv q (by cases q <;> first | rfl | cases hq) g.servers).of_subst _).map' fun _ e =>
      ⟨e.1, e.2, rfl, rfl⟩
  | cli q =>
    cases q with
    | load _ => cases hq
    | start k t xs => simp only [ghostStep, ghost]; split; exacts [.pure r, .map _ fun _ => r]
    | finish j resp =>
      simp only [ghostStep, ghost]; split
      · exact .pure r
      refine .of_subst (.bind _ fun ⟨⟨l, d⟩, st⟩ => ?_) _
      cases d
      exacts [.pure r, .bind _ fun _ => .pure r]
  | start => cases hq
  | finish j resp => simp only [ghostStep, ghost]; split; exacts [.pure r, .map _ fun _ => r]
  | test => exact .map _ fun _ => r
  | out => exact .bind _ fun _ => .map _ fun _ => r
  | last => exact .map _ fun _ => r

theorem may_leaves {c : Comp Q (fun _ => A) β} {p} (h : Leaves p c) {a} (e : May H c a) : p a := by
  have := h.run (fun q (s : Unit) => PMF.pure (H q, s)) () (a, ())
  exact this (eval_eq_run H c () ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨a, e, rfl⟩)

theorem quiet {c : BProg Q A O F Leak β} (hc : c.Cost loud 0) (s : Ghost C F × Tab Q O F) :
    Leaves (fun o => Same s.1 o.2.1) (c.sim (gi U bytes) s) := by
  induction c generalizing s with
  | pure a => exact .pure ⟨rfl, rfl, rfl, rfl⟩
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    have a : Leaves (fun o => Same s.1 o.2.1) (gi U bytes q s) :=
      (((quiet_step q (Nat.le_zero.1 h1) s.1).of_subst _).of_sim _ _).map' fun _ e => e
    refine a.then' fun o e => ?_
    exact mono (ih o.1 (by simpa using h2 o.1) o.2) fun _ e' =>
      ⟨e'.1.trans e.1, e'.2.1.trans e.2.1, e'.2.2.1.trans e.2.2.1, e'.2.2.2.trans e.2.2.2⟩
  | sample p k ih => exact .sample fun b => ih b (hc.of_sample b) s

/-- No loud operation, and a result in `p`. -/
inductive Calm (p : β → Prop) : BProg Q A O F Leak β → Prop
  | pure {a} : p a → Calm p (.pure a)
  | query {q k} : loud q = 0 → (∀ r, Calm p (k r)) → Calm p (.query q k)
  | sample {δ : Type} {μ : PMF δ} {k} : (∀ r, Calm p (k r)) → Calm p (.sample μ k)

namespace Calm
variable {p : β → Prop} {p' : γ → Prop}
theorem cost {c : BProg Q A O F Leak β} (h : Calm p c) : c.Cost loud 0 := by
  induction h with
  | pure => exact .pure ..
  | query e _ ih => exact .query' ih (by simp [e])
  | sample _ ih => exact .sample _ _ _ ih
theorem leaves {c : BProg Q A O F Leak β} (h : Calm p c) : Leaves p c := by
  induction h with
  | pure a => exact .pure a
  | query _ _ ih => exact .query ih
  | sample _ ih => exact .sample ih
theorem bind {c : BProg Q A O F Leak γ} (h : Calm p' c) {k : γ → BProg Q A O F Leak β}
    (hk : ∀ a, p' a → Calm p (k a)) : Calm p (c >>= k) := by
  induction h with
  | pure a => exact hk _ a
  | query e _ ih => exact .query e ih
  | sample _ ih => exact .sample ih
theorem map {c : BProg Q A O F Leak γ} (h : Calm p' c) {k : γ → β} (hk : ∀ a, p' a → p (k a)) :
    Calm p (k <$> c) := h.bind fun a e => .pure (hk a e)
theorem op (q : Op Q F) (e : loud (A := A) (.inr q) = 0 := by rfl) :
    Calm (fun _ => True) (op (A := A) (O := O) (Leak := Leak) q) := .query e fun _ => .pure trivial
theorem pub (c : Comp Q (fun _ => A) β) : Calm (O := O) (F := F) (Leak := Leak) (fun _ => True) (pub c) := by
  induction c with
  | pure a => exact .pure trivial
  | query q k ih => exact .query rfl ih
  | sample p k ih => exact .sample ih
end Calm

/-- The fields that the invariant reads. -/
def Keep (b b' : Books F) : Prop := b'.own = b.own ∧ b'.loads = b.loads ∧ b'.starts = b.starts

theorem calm_search (p ref g) (l : List F) :
    Calm (fun _ => True) (search (Q := Q) (A := A) (O := O) (Leak := Leak) p ref g l) := by
  induction l with
  | nil => exact .pure trivial
  | cons a l ih => exact (Calm.op _).bind fun b _ => by split; exacts [.pure trivial, ih]

theorem calm_hash (q) (b : Books F) : Calm (fun o => Keep b o.2) (bookHash P q b) := by
  have r : Keep b b := ⟨rfl, rfl, rfl⟩
  unfold bookHash
  dsimp only
  split
  · split
    · refine (Calm.op _).bind fun _ _ => ?_
      split
      · refine (Calm.op _).map fun _ _ => ?_
        dsimp only
        split
        · exact r
        split <;> exact r
      · exact (calm_search ..).bind fun _ _ => (Calm.op _).map fun _ _ => r
    · exact (Calm.pub _).map fun _ _ => r
  · exact (Calm.pub _).map fun _ _ => r

theorem calm_out (n p ref δ) (b : Books F) : Calm (fun o => Keep b o.2) (bookOut P bytes n p ref δ b) := by
  have r : Keep b b := ⟨rfl, rfl, rfl⟩
  unfold bookOut
  dsimp only
  split
  · split
    · exact (Calm.op _).map fun _ _ => r
    · split <;> exact (Calm.op _).map fun _ _ => r
  · split
    · exact (Calm.op _).map fun _ _ => r
    · refine (calm_search ..).bind fun _ _ => ?_
      split <;> exact (Calm.op _).map fun _ _ => r

theorem Keep.trans {a b c : Books F} (h : Keep a b) (h' : Keep b c) : Keep a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem calm_outs (n i ref t l) (b : Books F) :
    Calm (fun o => Keep b o.2) (bookOuts P bytes n i ref t l b) := by
  induction l generalizing b with
  | nil => exact .pure ⟨rfl, rfl, rfl⟩
  | cons a l ih => exact (calm_out ..).bind fun o e => (ih _).map fun _ e' => e.trans e'

theorem calm_value (i ref t x) (b : Books F) :
    Calm (fun o => Keep b o.2) (bookValue P bytes i ref t x b) := by
  refine (Calm.pub _).bind fun ⟨l, ok⟩ _ => ?_
  dsimp only
  split
  exacts [(calm_out ..).map fun _ e => e, .pure ⟨rfl, rfl, rfl⟩]

/-- The calls that make a key, load one or start a session. -/
def big : ((Rom Q A).E ⊕ Q) ⊕ Call free → Bool
  | .inr (.key _) | .inr (.cli (.load _)) | .inr (.cli (.start ..)) => true
  | _ => false

theorem calm_step (lim n m q) (b : Books F) (hq : big q = false ∨ b.over) :
    Calm (fun o => Keep b o.2) (bookStep (free := free) P bytes lim n m q b) := by
  have r : Keep b b := ⟨rfl, rfl, rfl⟩
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [bookStep]; split; exacts [.pure r, calm_hash ..]
  simp only [bookStep]; split
  · exact .pure r
  replace hq := hq.resolve_right ‹_›
  cases q with
  | hash => exact (Calm.pub _).map fun _ _ => r
  | key => cases hq
  | corrupt => simp only [bookCall]; split; exacts [.pure r, (Calm.op _).map fun _ _ => r]
  | upkeep => exact (Calm.op _).map fun _ _ => r
  | eval => exact (Calm.op _).map fun ⟨_, o⟩ _ => by cases o <;> exact r
  | value => simp only [bookCall]; split; exacts [.pure r, (calm_value ..).map fun _ e => e]
  | check =>
    simp only [bookCall]; split
    · exact .pure r
    · exact (calm_value ..).bind fun _ e => (Calm.pub _).map fun _ _ => e
  | cli q =>
    cases q with
    | load => cases hq
    | start => cases hq
    | finish j resp =>
      simp only [bookCall]; split
      · split
        · exact .pure r
        split
        · exact (Calm.op _).map fun _ _ => by dsimp only; split <;> exact r
        refine (Calm.op _).bind fun ⟨l, d⟩ _ => ?_
        cases d
        · exact .pure r
        dsimp only
        split
        · split
          exacts [.pure r, (calm_outs ..).map fun _ e => e]
        · split
          exacts [.pure r, (calm_outs ..).map fun _ e => e]
      · exact .pure r

theorem may_key (hl : Laws U bytes H) {src} {s : S.Servers} {r sv}
    (hm : ∀ e ∈ s.masters, e.2 ∈ S.master.support) (h : May H (S.servers (.key src) s) (r, sv)) :
    (∀ e ∈ sv.masters, e.2 ∈ S.master.support) ∧ ∃ o, sv.keys = s.keys ++ [o] ∧
      r.2 = o.map (fun o => (o.2, S.ref o.1)) ∧ ∀ a, o = some a → Made S H a.1 a.2 := by
  replace h := may_bind.1 h; obtain ⟨⟨seed, s'⟩, h, e⟩ := h
  have : s'.keys = s.keys ∧ (∀ e ∈ s'.masters, e.2 ∈ S.master.support) ∧
      ∀ a, seed = some a → a ∈ S.seed.support := by
    rcases src with _ | ⟨j, l⟩
    · replace h := may_map.1 h; obtain ⟨a, h, e⟩ := h
      cases e; exact ⟨rfl, hm, by simpa [May] using h⟩
    · simp only [Scheme.newSeed] at h
      split at h
      · cases may_pure.1 h; exact ⟨rfl, hm, by simp⟩
      replace h := may_bind.1 h; obtain ⟨⟨m, ms⟩, h, e⟩ := h
      replace e := may_bind.1 e; obtain ⟨a, ha, e⟩ := e
      cases may_pure.1 e
      have : m ∈ S.master.support ∧ ∀ e ∈ ms, e.2 ∈ S.master.support := by
        rcases mem_support_ro (fun _ => S.master) (q := j) (L := s.masters) (o := (m, ms))
          (by simpa [May] using h) with ⟨a, b⟩ | ⟨-, a, b⟩
        · obtain rfl : ms = _ := b; exact ⟨hm _ (Log.mem_of_get a), hm⟩
        · obtain rfl : ms = ⟨j, m⟩ :: s.masters := b; exact ⟨a, by simpa using ⟨a, hm⟩⟩
      obtain ⟨a', b, g⟩ := hl.derive m this.1 l
      cases Gives.eq g ha
      exact ⟨rfl, this.2, by simpa using b⟩
  rcases seed with _ | seed
  · cases may_pure.1 e; exact ⟨this.2.1, none, by simp [this.1], rfl, by simp⟩
  replace e := may_bind.1 e; obtain ⟨⟨l, o⟩, g, e⟩ := e
  cases may_pure.1 e
  exact ⟨this.2.1, o, by simp [this.1], rfl, by rintro a rfl; exact ⟨seed, this.2.2 _ rfl, l, g⟩⟩

theorem may_load {ld} {s : S.Clients} {r cl} (h : May H (S.clients ⊤ (.load ld) s) (r, cl)) :
    ∃ o, cl.keys = s.keys ++ [o] ∧ ∀ pk w, ld = .full pk w → ∃ l, May H (S.validate pk w) (l, o) := by
  cases ld with
  | full pk w =>
    obtain ⟨⟨l, o⟩, a, e⟩ := may_bind.1 h
    cases may_pure.1 e
    exact ⟨o, rfl, by rintro _ _ ⟨⟩; exact ⟨l, a⟩⟩
  | short sh w =>
    simp only [clients] at h
    split at h
    · cases may_pure.1 h; exact ⟨none, rfl, by simp⟩
    obtain ⟨⟨l, o⟩, a, e⟩ := may_bind.1 h
    cases may_pure.1 e
    exact ⟨o, rfl, by simp⟩

theorem draw_length {n : ℕ} {l : List O} (h : l ∈ (draw O n).support) : l.length = n := by
  induction n generalizing l with
  | zero => simpa [draw] using h
  | succ n ih =>
    simp only [draw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨_, -, l, a, rfl⟩ := h
    simp [ih a]

variable (P H) in
structure Inv (b : Books F) (g : Ghost C F) : Prop where
  len : g.servers.keys.length = b.own.length
  loads : g.clients.keys.length = b.loads
  masters : ∀ e ∈ g.servers.masters, e.2 ∈ S.master.support
  made : ∀ sk pk, some (sk, pk) ∈ g.servers.keys → Made S H sk pk
  own : ∀ (i : ℕ) pk k, b.own[i]? = some (some (pk, k)) → k < b.loads ∧ ∃ sk,
    g.servers.keys[i]? = some (some (sk, pk)) ∧ ∀ ck, g.clients.keys[k]? = some (some ck) →
      ∃ l, Gives H (S.validate pk (some (S.ref sk))) (l, some ck)
  nonces : ∀ p ∈ g.nonces, ∃ sk pk l ck l', g.servers.keys[p.1]? = some (some (sk, pk)) ∧
    Gives H (S.validate pk (some (S.ref sk))) (l, some ck) ∧
    Gives H (P.permit (S.cref ck) p.2.1 p.2.2.length) (l', true)
  count : g.nonces.length ≤ b.starts * S.nOut

theorem Inv.same {b b' : Books F} {g g' : Ghost C F} (h : Inv P H b g) (e : Same g g')
    (e₁ : b'.own = b.own) (e₂ : b'.loads = b.loads) (e₃ : b.starts ≤ b'.starts) : Inv P H b' g' := by
  obtain ⟨a, a', c, d⟩ := e
  exact ⟨by rw [a, e₁, h.len], by rw [c, e₂, h.loads], a' ▸ h.masters, a ▸ h.made,
    by rw [a, c, e₁, e₂]; exact h.own, by rw [a, d]; exact h.nonces,
    d ▸ h.count.trans (Nat.mul_le_mul_right _ e₃)⟩

theorem get_app {δ} {l : List δ} {i : ℕ} {a} (x) (h : l[i]? = some a) : (l ++ [x])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem may_op {q : Op Q F} {k : q.Ans A O Leak → BProg Q A O F Leak β} {s o}
    (h : May H ((op q >>= k).sim (gi U bytes) s) o) :
    ∃ a g t, May H (inn P (ghost U bytes q s.1) s.2) ((a, g), t) ∧
      May H ((k a).sim (gi U bytes) (g, t)) o := by
  rw [sim_bind, op, call, sim_ask] at h
  obtain ⟨_, a, e⟩ := may_bind.1 h
  replace a := may_map.1 a
  obtain ⟨⟨⟨x, g⟩, t⟩, a', rfl⟩ := a
  exact ⟨x, g, t, a', e⟩

theorem may_ite {c : Prop} [Decidable c] {x y : BProg Q A O F Leak β} {s o}
    (h : May H ((if c then x else y).sim (gi U bytes) s) o) :
    May H (x.sim (gi U bytes) s) o ∨ May H (y.sim (gi U bytes) s) o := by
  split at h; exacts [.inl h, .inr h]

theorem may_gload {g g' : Ghost C F} {ld r t t'}
    (e : May H (inn P (ghost U bytes (.cli (.load ld)) g) t) ((r, g'), t')) :
    g'.servers = g.servers ∧ g'.nonces = g.nonces ∧ ∃ o, g'.clients.keys = g.clients.keys ++ [o] ∧
      ∀ pk w, ld = .full pk w → ∃ l, May H (S.validate pk w) (l, o) := by
  simp only [ghost, inn_map, inn_gplain, may_map] at e
  obtain ⟨_, ⟨⟨r, cl⟩, a, rfl⟩, e⟩ := e
  cases e
  exact ⟨rfl, rfl, may_load a⟩

variable {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
  (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
include h

theorem Inv.step {lim n m q} {b : Books F} {s : Ghost C F × Tab Q O F} (hi : Inv P H b s.1) {o}
    (e : May H ((bookStep (free := free) P bytes lim n m q b).sim (gi U bytes) s) o) :
    Inv P H o.1.2 o.2.1 := by
  have hl := h.laws H
  by_cases hq : big q = false ∨ b.over
  · have c := calm_step (P := P) (bytes := bytes) lim n m q b hq
    obtain ⟨a, a', a''⟩ := may_leaves (c.leaves.of_sim _ _) e
    exact hi.same (may_leaves (quiet c.cost s) e) a a' a''.ge
  rw [not_or] at hq
  obtain ⟨g, t⟩ := s
  have r : Same g g := ⟨rfl, rfl, rfl, rfl⟩
  rcases q with (q | q) | q
  · exact q.elim
  · cases hq.1 rfl
  simp only [bookStep, if_neg hq.2] at e
  cases q with
  | key src =>
    replace e := may_op e
    obtain ⟨a, g₁, t₁, e₁, e⟩ := e
    simp only [ghost, inn_map, inn_gplain, may_map] at e₁
    obtain ⟨_, ⟨⟨a, sv⟩, e₁, rfl⟩, e₂⟩ := e₁
    cases e₂
    obtain ⟨hm, k, ek, ea, hk⟩ := may_key hl hi.masters e₁
    have made : ∀ sk pk, some (sk, pk) ∈ sv.keys → Made S H sk pk := by
      intro sk pk x
      rw [ek, List.mem_append, List.mem_singleton] at x
      exact x.elim (hi.made _ _) fun x => hk _ x.symm
    have nn : ∀ p ∈ g.nonces, ∃ sk pk l ck l', sv.keys[p.1]? = some (some (sk, pk)) ∧
        Gives H (S.validate pk (some (S.ref sk))) (l, some ck) ∧
        Gives H (P.permit (S.cref ck) p.2.1 p.2.2.length) (l', true) := fun p x =>
      let ⟨sk, pk, l, ck, l', y, z⟩ := hi.nonces p x
      ⟨sk, pk, l, ck, l', ek ▸ get_app _ y, z⟩
    obtain ⟨al, ar⟩ := a
    dsimp only at ea e
    subst ea
    cases k with
    | none =>
      cases may_pure.1 e
      refine ⟨by simp [ek, hi.len], hi.loads, hm, made, fun i pk k x => ?_, nn, hi.count⟩
      have x : b.own[i]? = some (some (pk, k)) := by
        simp only [List.getElem?_append] at x
        split at x
        · exact x
        · cases List.mem_singleton.1 (List.mem_of_getElem? x)
      obtain ⟨y, sk, z, w⟩ := hi.own i pk k x
      exact ⟨y, sk, ek ▸ get_app _ z, w⟩
    | some k =>
      replace e := may_op e
      obtain ⟨a, g₂, t₂, e₂, e⟩ := e
      cases may_pure.1 e
      obtain ⟨s₁, s₂, ck, s₃, s₄⟩ := may_gload e₂
      dsimp only at s₁ s₂ s₃
      refine ⟨by simp [s₁, ek, hi.len], by simp [s₃, hi.loads], s₁ ▸ hm, s₁ ▸ made,
        fun i pk j x => ?_, by rw [s₁, s₂]; exact nn, s₂ ▸ hi.count⟩
      rw [s₁, s₃, ek]
      simp only [List.getElem?_append] at x
      split at x
      · obtain ⟨y, sk, z, w⟩ := hi.own i pk j x
        refine ⟨Nat.lt_succ_of_lt y, sk, get_app _ z, fun c u => w c ?_⟩
        rwa [List.getElem?_append_left (hi.loads ▸ y)] at u
      · have hi' : i = b.own.length := by
          have := (List.getElem?_eq_some_iff.1 x).1; simp at this; omega
        cases List.mem_singleton.1 (List.mem_of_getElem? x)
        refine ⟨Nat.lt_succ_self _, k.1, by simp [hi', ← hi.len], fun c u => ?_⟩
        obtain rfl : ck = some c := by simpa [← hi.loads] using u
        obtain ⟨l, a⟩ := s₄ _ _ rfl
        obtain ⟨v, gv⟩ := hl.key.validate k.2 (some (S.ref k.1))
        exact ⟨l, Gives.eq gv a ▸ gv⟩
  | cli q =>
    cases q with
    | finish => cases hq.1 rfl
    | load ld =>
      simp only [bookCall] at e
      replace e := may_ite e
      rcases e with e | e
      · cases may_pure.1 e; exact hi.same r rfl rfl le_rfl
      replace e := may_op e
      obtain ⟨a, g₂, t₂, e₂, e⟩ := e
      cases may_pure.1 e
      obtain ⟨s₁, s₂, ck, s₃, -⟩ := may_gload e₂
      refine ⟨s₁ ▸ hi.len, by simp [s₃, hi.loads], s₁ ▸ hi.masters, s₁ ▸ hi.made,
        fun i pk j x => ?_, by rw [s₁, s₂]; exact hi.nonces, s₂ ▸ hi.count⟩
      obtain ⟨y, sk, z, w⟩ := hi.own i pk j x
      refine ⟨Nat.lt_succ_of_lt y, sk, s₁ ▸ z, fun c u => w c ?_⟩
      rwa [s₃, List.getElem?_append_left (hi.loads ▸ y)] at u
    | start k tag xs =>
      simp only [bookCall] at e
      split at e
      swap
      · cases may_pure.1 e; exact hi.same r rfl rfl le_rfl
      split at e
      swap
      · replace e := may_op e
        obtain ⟨a, g₂, t₂, e₂, e⟩ := e
        cases may_pure.1 e
        exact hi.same (may_leaves (((quiet_step (U := U) (bytes := bytes) (.inr (.cli (.start ..))) rfl g).of_subst _).of_sim _ _) e₂)
          rfl rfl (Nat.le_succ _)
      rename_i i pk j hx
      replace e := may_op e
      obtain ⟨a, g₂, t₂, e₂, e⟩ := e
      cases may_pure.1 e
      have hx : b.own[i]? = some (some (pk, j)) := by
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.join_eq_some_iff] at hx
        obtain ⟨_, -, _, x, y⟩ := hx
        cases y; exact x
      obtain ⟨-, sk, z, w⟩ := hi.own _ _ _ hx
      simp only [ghost, inn_bind] at e₂
      replace e₂ := may_bind.1 e₂
      obtain ⟨⟨ys, t₃⟩, e₃, e₂⟩ := e₂
      dsimp only at e₂
      split at e₂
      · cases may_pure.1 e₂; exact hi.same r rfl rfl (Nat.le_succ _)
      rename_i ck hck
      simp only [inn_map, inn_gplain, may_map] at e₂
      obtain ⟨_, ⟨⟨l, req⟩, e₂, rfl⟩, e₄⟩ := e₂
      cases e₄
      cases req with
      | none => exact hi.same r rfl rfl (Nat.le_succ _)
      | some req =>
        obtain ⟨-, ok, -⟩ := hl.start _ _ _ _ _ e₂
        simp only [ok, if_true, inn_map, inn_coin, may_map] at e₃
        obtain ⟨_, ⟨zs, hz, rfl⟩, e₃⟩ := e₃
        cases e₃
        have hz := draw_length (by simpa [May] using hz)
        have ok' := h.static.nonce zs hz
        rw [May, hl.relen _ _ _ _ ok ok'] at e₂
        obtain ⟨⟨l', req'⟩, e₂, e₅⟩ := (PMF.mem_support_map_iff _ _ _).1 e₂
        obtain ⟨req', rfl⟩ : ∃ a, req' = some a := by cases req' <;> simp at e₅ ⊢
        obtain ⟨-, -, pm⟩ := hl.start _ _ _ _ _ e₂
        obtain ⟨l₀, gv⟩ := w ck (Option.join_eq_some_iff.1 hck)
        refine ⟨hi.len, hi.loads, hi.masters, hi.made, hi.own, fun p x => ?_, ?_⟩
        · rcases List.mem_append.1 x with x | x
          · simp only [Option.isSome_some, if_true, List.map_map, List.mem_map] at x
            obtain ⟨y, hy, rfl⟩ := x
            obtain ⟨l₁, gp⟩ := pm _ (List.mem_map_of_mem hy)
            exact ⟨sk, pk, l₀, ck, l₁, z, gv, gp⟩
          · exact hi.nonces p x
        · have : g.nonces.length ≤ _ := hi.count
          simp [hz, add_mul]; omega
  | _ => cases hq.1 rfl

theorem Inv.run {lim n m α} (Z : Env (Rom Q A) free Leak α) {b : Books F} {s : Ghost C F × Tab Q O F}
    (hi : Inv P H b s.1) {o}
    (e : May H ((Z.sim (bookStep P bytes lim n m) b).sim (gi U bytes) s) o) : Inv P H o.1.2 o.2.1 := by
  induction Z generalizing b s with
  | pure a => cases may_pure.1 e; exact hi
  | query q k ih =>
    rw [sim_query, sim_bind] at e
    obtain ⟨x, e₁, e₂⟩ := may_bind.1 e
    exact ih _ (hi.step h e₁) e₂
  | sample p k ih =>
    obtain ⟨x, -, e₂⟩ := (PMF.mem_support_bind_iff ..).1 e
    exact ih _ hi e₂

omit h in
theorem step_count (lim n m q) (b : Books F) : Leaves (fun o =>
    o.2.own.length ≤ b.own.length + Sum.elim (fun _ => 0) (fun | .key _ => 1 | _ => 0) q ∧
    o.2.starts ≤ b.starts + Sum.elim (fun _ => 0) (fun | .cli q => q.wStart | _ => 0) q)
    (bookStep (free := free) P bytes lim n m q b) := by
  by_cases hq : big q = false ∨ b.over
  · exact mono (calm_step lim n m q b hq).leaves fun o e => by rw [e.1, e.2.2]; simp
  rw [not_or] at hq
  rcases q with (q | q) | q
  · exact q.elim
  · cases hq.1 rfl
  simp only [bookStep, if_neg hq.2]
  cases q with
  | key src =>
    refine .bind _ fun r => ?_
    dsimp only
    split
    exacts [.bind _ fun _ => .pure (by simp), .pure (by simp)]
  | cli q =>
    cases q with
    | finish => cases hq.1 rfl
    | load ld =>
      simp only [bookCall]
      split_ifs
      exacts [.pure (by simp), .map _ fun _ => by simp]
    | start k t xs =>
      simp only [bookCall]
      split
      · split <;> exact .bind _ fun _ => .pure (by simp [Cli.wStart])
      · exact .pure (by simp)
  | _ => cases hq.1 rfl

variable (S cKey cLoad cBlind cEval cFin cVal) in
omit h in
/-- The hash queries that an operation causes. -/
def wAll : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ
  | .inl _ => 1
  | .inr (.srv q) => wEvery cKey cLoad cBlind cEval cFin cVal q
  | .inr (.cli (.load _)) => cLoad
  | .inr (.cli (.start ..)) | .inr (.start ..) => cBlind
  | .inr (.cli (.finish ..)) => cFin + S.nOut * (cVal + 1)
  | .inr (.finish ..) => cFin
  | .inr (.test ..) => cVal
  | .inr (.out ..) => cVal + 1
  | .inr (.last ..) => 1

theorem cost_symbolAt (sv p) : (symbolAt P sv p).QBound cVal := by
  unfold symbolAt; split
  exacts [(h.more.symbol ..).map _, .pure ..]

theorem cost_gi (q) (s : Ghost C F × Tab Q O F) :
    (gi U bytes q s).QBound (wAll S cKey cLoad cBlind cEval cFin cVal q) := by
  refine Cost.map ?_ _
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [ghostStep]; rw [inn_map]; exact ((Cost.ask q).map _).map _
  rcases q with q | (l | ⟨j, t, xs⟩ | ⟨j, r⟩) | ⟨i, pk, j, t, l⟩ | ⟨j, r⟩ | ⟨p, r, v⟩ | ⟨p, d, n⟩ | ⟨q, n⟩ <;>
    simp only [ghostStep, ghost, wAll]
  · rw [inn_map, inn_gplain]; exact ((cost_servers_all h.costs ..).map _).map _
  · rw [inn_map, inn_gplain]; exact ((h.cost_load ..).map _).map _
  · split
    · exact .pure ..
    · rw [inn_map, inn_gplain]; exact ((h.costs.start ..).map _).map _
  · split
    · exact .pure ..
    rw [inn_gplain]
    refine .map (Cost.bind (h.costs.finish ..) fun o => ?_) _
    split
    · refine Cost.bind' (Cost.mapM (m := cVal + 1) (fun xd => ?_) _) (fun _ => .pure _ 0)
        (Nat.mul_le_mul_right _ (List.length_take_le ..))
      refine Cost.bind (h.more.symbol ..) fun c => ?_
      split
      exacts [(Cost.ask _).map _, .pure ..]
    · exact .pure ..
  · rw [inn_bind]
    refine Cost.bind' (n := 0) (m := cBlind) ?_ (fun _ => ?_) (by simp)
    · split
      · rw [inn_map]; exact ((Cost.coin ..).map _).map _
      · exact .pure ..
    · split
      · exact .pure ..
      · rw [inn_map, inn_gplain]; exact ((h.costs.start ..).map _).map _
  · split
    · exact .pure ..
    · rw [inn_map, inn_gplain]; exact ((h.costs.finish ..).map _).map _
  · rw [inn_map, inn_gplain]; exact ((cost_symbolAt h ..).map _).map _
  · rw [inn_bind, inn_gplain]
    refine Cost.bind ((cost_symbolAt h ..).map _) fun _ => ?_
    rw [inn_map]; exact (cost_inn_named ..).map _
  · rw [inn_map]; exact (cost_inn_named ..).map _

theorem opBound : OpBound P (wAll S cKey cLoad cBlind cEval cFin cVal) 1 cVal (1 + cKey) cKey cEval cLoad
    cBlind (cFin + S.nOut * (cVal + 1)) cVal (cVal + 1) := by
  have pb : ∀ {δ} {c : Comp Q (fun _ => A) δ} {n}, c.QBound n →
      (pub c : BProg Q A O F Leak δ).Cost (wAll S cKey cLoad cBlind cEval cFin cVal) n := fun e =>
    Cost.subst (w := Sum.elim (Rom Q A).cost fun _ => 1) (by
      rintro (q | q); exacts [q.elim, Cost.ask ..]) (cost_hon e)
  constructor
  case permit => exact fun _ _ _ => pb (h.more.permit ..)
  case verdict => exact fun _ _ _ _ _ => pb (h.more.verdict ..)
  all_goals intros; simp [wAll, wEvery, wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession,
    Srv.wValue, Srv.wCheck, Srv.wFinish]

omit h in
/-- The tags and fresh inputs under key `i`. -/
def pts (l : List Triple) (i : ℕ) : List (Bytes × Bytes) := (l.filter (·.1 = i)).map Prod.snd

omit h in
/-- The keys from number `i` on, each with its points. -/
def claims (l : List Triple) : List (Option (S.SK × Bytes)) → ℕ →
    List ((Bytes × Bytes) × List (Bytes × Bytes))
  | [], _ => []
  | none :: ks, i => claims l ks (i + 1)
  | some k :: ks, i => ((k.2, S.ref k.1), pts l i) :: claims l ks (i + 1)

omit h in
theorem claims_size (l : List Triple) (ks : List (Option (S.SK × Bytes))) (i : ℕ) :
    (claims l ks i).length ≤ ks.length ∧
      ((claims l ks i).map (·.2.length)).sum ≤ l.countP (i ≤ ·.1) := by
  have e : ∀ i, l.countP (i ≤ ·.1) = (pts l i).length + l.countP (i + 1 ≤ ·.1) := fun i => by
    rw [pts, List.length_map, ← List.countP_eq_length_filter]
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.countP_cons, ih, decide_eq_true_eq]; split_ifs <;> omega
  induction ks generalizing i with
  | nil => simp [claims]
  | cons k ks ih =>
    have := ih (i + 1); have := e i
    cases k <;> simp only [claims, List.length_cons, List.map_cons, List.sum_cons] <;> omega

omit h in
theorem mem_claims (l : List Triple) {ks : List (Option (S.SK × Bytes))} {j k} (i : ℕ)
    (e : ks[j]? = some (some k)) : ((k.2, S.ref k.1), pts l (i + j)) ∈ claims l ks i := by
  induction ks generalizing i j with
  | nil => simp at e
  | cons a ks ih =>
    cases j with
    | zero => cases e; exact .head _
    | succ j =>
      have := ih (i + 1) (j := j) e
      rw [add_assoc, add_comm 1] at this
      cases a
      exacts [this, .tail _ this]

omit h in
theorem every_false {l : List (Comp Q (fun _ => A) Bool)} {c} (hc : c ∈ l) (e : ∀ b, May H c b → b = false)
    {b} (hb : May H (every l) b) : b = false := by
  induction l generalizing b with
  | nil => cases hc
  | cons a l ih =>
    rw [every_cons] at hb
    obtain ⟨x, hx, hb⟩ := may_bind.1 hb
    obtain ⟨y, hy, hb⟩ := may_bind.1 hb
    cases may_pure.1 hb
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [e x hx]
    · simp [ih hc hy]

omit h in
theorem any_mapM {f : β → Comp Q (fun _ => A) Bool} {l : List β} {r} (hr : May H (l.mapM f) r)
    (e : r.any id) : ∃ a ∈ l, May H (f a) true := by
  induction l generalizing r with
  | nil => cases may_pure.1 hr; cases e
  | cons a l ih =>
    rw [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := may_bind.1 hr
    obtain ⟨y, hy, hr⟩ := may_bind.1 hr
    cases may_pure.1 hr
    cases x
    · obtain ⟨b, hb, e⟩ := ih hy (by simpa using e); exact ⟨b, .tail _ hb, e⟩
    · exact ⟨a, .head _, hx⟩

theorem Inv.undefined {b : Books F} {g : Ghost C F} (hi : Inv P H b g) {x} (hx : May H (audit P g) x)
    (e : x.2 = true) {y}
    (hy : May H (every ((claims g.nonces g.servers.keys 0).map fun c => (!·) <$> S.undefined P.toLast c)) y) :
    y = false := by
  have hl := h.laws H
  obtain ⟨_, -, hx⟩ := may_bind.1 hx
  obtain ⟨z, hz, hx⟩ := may_bind.1 hx
  cases may_pure.1 hx
  obtain ⟨p, hp, hz⟩ := any_mapM hz e
  obtain ⟨sk, pk, l, ck, l', hk, gv, gp⟩ := hi.nonces p hp
  obtain ⟨c, hc, e⟩ := may_map.1 hz
  simp only [symbolAt, hk, Option.join_some] at hc
  replace hc := may_map.1 hc
  obtain ⟨c', hc, rfl⟩ := hc
  obtain ⟨o, gs, -⟩ := hl.symbol (P.key sk) (S.ref sk) p.2.1 p.2.2
  cases Gives.eq gs hc
  obtain rfl : c' = none := by simpa using e
  rw [← hl.keyOf _ _ _ _ (hi.made _ _ (List.mem_of_getElem? hk)) gv, ← hl.pinned _ _ _ _ gv] at gs
  have gf : Gives H (S.fn pk (S.cref ck) p.2.1 p.2.2) none :=
    (hl.honest.names.full _ _ _ _ (Gives.may gv) _ _).symm.trans (hl.fn ck C.one _ _ _ gs)
  refine every_false (List.mem_map_of_mem (mem_claims g.nonces 0 hk)) (fun b hb => ?_) hy
  replace hb := may_map.1 hb; obtain ⟨b, hb, rfl⟩ := hb
  unfold Scheme.undefined at hb
  replace hb := may_bind.1 hb; obtain ⟨v, hv, hb⟩ := hb
  cases Gives.eq gv hv
  replace hb := may_map.1 hb; obtain ⟨b, hb, rfl⟩ := hb
  rw [every_false (List.mem_map_of_mem (a := p.2) (List.mem_map_of_mem (by simpa using hp)))
    (fun b hb => ?_) hb]
  · rfl
  replace hb := may_bind.1 hb; obtain ⟨v, hv, hb⟩ := hb
  cases Gives.eq gp hv
  replace hb := may_map.1 hb; obtain ⟨v, hv, rfl⟩ := hb
  cases Gives.eq gf hv
  rfl

end Zero
open Uc.Zero

theorem zero2_le {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
    (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {lim : ℕ∞} {α : Type}
    {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF m : ℕ} {ε}
    (hz : S.ZeroCore (Rom Q A) P.toLast ε) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (audited U bytes lim qH m Z) (fun x => x.2.2) ≤
      ε (tIn S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF m) u (qS * S.nOut) := by
  have c : (inside U bytes lim qH m Z).QBound
      (tIn S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF m) := by
    rw [inside_eq]
    refine (((opBound h).cost hZ).sim (cost_gi h) _).map _ |>.mono ?_
    have : qF * (max S.nOut 1 * (cVal + 1)) ≤ qF * ((S.nOut + 1) * (cVal + 1)) := by gcongr; omega
    simp only [tBooks, tIn, nTest]
    nlinarith [Nat.zero_le (qH * (2 * m + 1)), Nat.zero_le qV]
  refine le_trans ?_ (hz (alone (hon ((fun o => claims o.2.nonces o.2.servers.keys 0) <$>
    inside U bytes lim qH m Z))) _ u _ (.hon (c.map _)))
  have e : ∀ (x : Comp Q (fun _ => A) Bool) (p : Prop) [Decidable p],
      (if p then hon x else pure true : (Rom Q A).Prog Bool) = hon (if p then x else pure true) := by
    intro x p _; split <;> rfl
  simp only [serve_alone, hon_map, bind_map_left, e, ← hon_bind]
  refine rom_le fun H => ?_
  rw [eval_bind, eval_bind, pr_bind_ex, pr_bind_ex]
  refine ex_mono _ fun o ho => ?_
  rw [inside_eq, books, sim_map, Functor.map_map] at ho
  replace ho := may_map.1 ho
  obtain ⟨o, ho, rfl⟩ := ho
  have hi := Inv.run h Z (b := {}) (s := ({}, [])) ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩ ho
  have k₁ := may_leaves ((Leaves.sim_count (fun k (b : Books F) => b.own.length ≤ k)
    (fun _ _ _ e => e.trans le_self_add) (fun q k b e => mono (step_count lim qH m q b)
      fun _ x => x.1.trans (Nat.add_le_add_right e _)) hZ.key (k := 0) le_rfl).of_sim _ _) ho
  have k₂ := may_leaves ((Leaves.sim_count (fun k (b : Books F) => b.starts ≤ k)
    (fun _ _ _ e => e.trans le_self_add) (fun q k b e => mono (step_count lim qH m q b)
      fun _ x => x.2.trans (Nat.add_le_add_right e _)) hZ.start (k := 0) le_rfl).of_sim _ _) ho
  obtain ⟨s₁, s₂⟩ := claims_size (S := S) o.2.1.nonces o.2.1.servers.keys 0
  rw [if_pos ⟨s₁.trans (hi.len ▸ by simpa using k₁), s₂.trans (List.countP_le_length.trans
    (hi.count.trans (Nat.mul_le_mul_right _ (by simpa using k₂))))⟩]
  by_cases x : ∃ x, May H (audit P o.2.1) x ∧ x.2 = true
  · obtain ⟨x, hx, e⟩ := x
    refine (Privacy.Pr_le_one _ _).trans (le_of_eq ?_)
    exact ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun y hy => hi.undefined h hx e hy).symm
  · refine (pr_eq_zero fun y hy e => ?_).le.trans zero_le
    replace hy := may_map.1 hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact x ⟨y, hy, e⟩

end Sylvanite.Final.Uc
