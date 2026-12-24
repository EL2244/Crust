import Sylvanite.Spec.Uc.QMixAuth
import Sylvanite.Proof.Math.Uc.QMixLocal
import Sylvanite.Proof.Math.Uc.QMixCost
import Sylvanite.Proof.Math.Uc.QAlt
/-! Behind the filter, the wrapper delivers only honest responses to the clients outside. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model Wrap
open Sylvanite.Comp hiding pure
variable {Q G σ τ α β Leak : Type} {R : Q → Type} {RG : G → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q}

section safe
variable (H : ∀ q, R q) (h : ∀ g, σ → Comp Q R (RG g × σ)) (ok : G → σ → Prop)

/-- Every call is `ok` when it is made, and the result satisfies `P`. -/
def Safe (P : α → σ → Prop) : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α → σ → Prop
  | .pure a, s => P a s
  | .query (.inl _) k, s => ∀ r, Safe P (k r) s
  | .query (.inr g) k, s => ok g s ∧ ∀ o, May H (h g s) o → Safe P (k o.1) o.2
  | .sample _ k, s => ∀ b, Safe P (k b) s

variable {H h ok}
theorem Safe.bind {P : β → σ → Prop} {c : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} {k s}
    (e : Safe H h ok (fun a s => Safe H h ok P (k a) s) c s) : Safe H h ok P (c >>= k) s := by
  induction c generalizing s with
  | pure a => exact e
  | sample p f ih => exact fun b => ih b (e b)
  | query x f ih =>
    cases x with
    | inl x => exact fun r => ih r (e r)
    | inr g => exact ⟨e.1, fun o ho => ih _ (e.2 o ho)⟩

theorem Safe.map {P : β → σ → Prop} {c : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} {f s}
    (e : Safe H h ok (fun a s => P (f a) s) c s) : Safe H h ok P (f <$> c) s := Safe.bind e

theorem Safe.mono {P P' : α → σ → Prop} (hp : ∀ a s, P a s → P' a s)
    {c : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} {s} (e : Safe H h ok P c s) :
    Safe H h ok P' c s := by
  induction c generalizing s with
  | pure a => exact hp _ _ e
  | sample p f ih => exact fun b => ih b (e b)
  | query x f ih =>
    cases x with
    | inl x => exact fun r => ih r (e r)
    | inr g => exact ⟨e.1, fun o ho => ih _ (e.2 o ho)⟩

theorem Safe.sim {X : Type} {RX : X → Type}
    {k : ∀ x, τ → Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) (RX x × τ)} {J : τ → σ → Prop}
    (hk : ∀ x t s, J t s → Safe H h ok (fun o s => J o.2 s) (k x t) s) (c : Comp X RX α) {t s}
    (e : J t s) : Safe H h ok (fun o s => J o.2 s) (c.sim k t) s := by
  induction c generalizing t s with
  | pure a => exact e
  | sample p f ih => exact fun b => ih b e
  | query x f ih => exact Safe.bind ((hk x t s e).mono fun o s e => ih _ e)

theorem Safe.alone {P : α → σ → Prop} (c : Comp (Op R M ⊕ Q) (SumR OpR R) α) {s} (e : ∀ a, P a s) :
    Safe H h ok P (c.subst fun q => ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG) (.inl q)) s := by
  induction c with
  | pure a => exact e a
  | sample p f ih => exact ih
  | query x f ih => exact ih

theorem Safe.run {h' : ∀ g, σ → Comp Q R (RG g × σ)} (hh : ∀ g s, ok g s → h' g s = h g s)
    {P : α → σ → Prop} {c : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} {s}
    (e : Safe H h ok P c s) (ψ : Ket M.W) :
    c.run (Local.both H fun g s => (h' g s).eval H) (ψ, s) =
      c.run (Local.both H fun g s => (h g s).eval H) (ψ, s) := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample d k ih => exact congrArg (PMF.bind d) (funext fun b => ih b (e b) ψ)
  | query x k ih =>
    rw [run_query, run_query]
    rcases x with (o | q) | g
    · simp only [Local.both, PMF.bind_map]
      exact congrArg _ (funext fun r => ih _ (e _) _)
    · simp only [Local.both, PMF.pure_bind]
      exact ih _ (e _) _
    · simp only [Local.both, PMF.bind_map, hh g s e.1]
      exact bind_congr_support _ fun o ho => ih _ (e.2 o ho) _
end safe

variable {S : Scheme Q R Leak} (I : Inside S) (made : List (Scheme.Given Leak))
  (p : ∀ q : Call (NoFree Q), σ → Comp Q R (q.Ans R Leak × σ)) (val : σ → List Bytes)

/-- How the parties load keys; `val` lists the references validated. -/
structure Loads (H : ∀ q, R q) : Prop where
  full : ∀ pk r s o, May H (p (.cli (.load (.full pk (some r)))) s) o →
    (∀ r' ∈ o.1.2, r' = r) ∧ ∀ x ∈ val o.2, x ∈ val s ∨ x = r
  short : ∀ sh r s o, May H (p (.cli (.load (.short sh r))) s) o →
    (∀ r' ∈ o.1.2, r' ∈ val s) ∧ val o.2 = val s
  other : ∀ q s o, (∀ l, q ≠ .cli (.load l)) → May H (p q s) o → val o.2 = val s

variable (S) in
/-- The channel that notes every call and drops none. -/
def noting (q : Call (NoFree Q)) (s : Channel × σ) : Comp Q R (q.Ans R Leak × Channel × σ) :=
  (fun o => (o.1, s.1.note S q o.1, o.2)) <$> p q s.2

def Pass (q : Call (NoFree Q)) (s : Channel × σ) : Prop := s.1.drop (R := R) (Leak := Leak) true q = none

structure Sync (c : Channel) (s : I.State) (d : Channel × σ) : Prop where
  refs : d.1.refs = made.map fun g => g.2.map Prod.snd
  live : c.refs = s.live.map (·.map Prod.snd)
  made : ∀ (i : ℕ) k, s.live[i]? = some (some k) → (made[i]?.map Prod.snd) = some (some k)
  nHeld : c.held.length = s.held.length ∧ s.loads = d.1.held.length
  held : ∀ (k k' : ℕ), s.held[k]?.join = some (.inl k') → ∃ r, c.held[k]?.join = some r ∧
    d.1.held[k']?.join = some r ∧ some r ∈ c.refs
  nSess : c.sessions.length = s.sessions.length ∧ s.starts = d.1.sessions.length
  sess : ∀ (j j' : ℕ), s.sessions[j]?.join = some (.inl j') → ∃ e, c.sessions[j]?.join = some e ∧
    d.1.sessions[j']?.join = some e ∧ some e.1 ∈ c.refs
  sent : c.sent ⊆ d.1.sent
  val : ∀ r ∈ val d.2, some r ∈ c.refs

theorem join_snoc {β} {l : List (Option β)} {a : Option β} {k : ℕ} {b} :
    (l ++ [a])[k]?.join = some b ↔ l[k]?.join = some b ∨ (k = l.length ∧ a = some b) := by
  rcases lt_trichotomy k l.length with h | rfl | h
  · simp [List.getElem?_append_left h, h.ne]
  · simp
  · simp [List.getElem?_eq_none (show (l ++ [a]).length ≤ k by simp; omega),
      List.getElem?_eq_none h.le, h.ne']

variable {I made val} {c : Channel} {s : I.State} {d : Channel × σ}

/-- A load that stays inside or fails. -/
theorem Sync.hold (h : Sync I made val c s d) (r : Option Bytes) (e : Option (ℕ ⊕ S.CK))
    (he : ∀ k, e ≠ some (.inl k)) {s' : I.State} (h1 : s'.live = s.live) (h2 : s'.held = s.held ++ [e])
    (h3 : s'.loads = s.loads) (h4 : s'.sessions = s.sessions) (h5 : s'.starts = s.starts) :
    Sync I made val { c with held := c.held ++ [r] } s' d :=
  ⟨h.refs, h1 ▸ h.live, h1 ▸ h.made, by simp [h2, h3, h.nHeld], fun k k' hk => by
    rw [h2, join_snoc] at hk
    obtain ⟨r, a, b⟩ := h.held k k' (hk.resolve_right fun x => he _ x.2)
    exact ⟨r, join_snoc.2 (.inl a), b⟩, h4 ▸ h5 ▸ h.nSess, h4 ▸ h.sess, h.sent, h.val⟩

theorem Sync.start (h : Sync I made val c s d) (r) (e : Option (ℕ ⊕ I.St))
    (he : ∀ k, e ≠ some (.inl k)) {s' : I.State} (h1 : s'.live = s.live) (h2 : s'.held = s.held)
    (h3 : s'.loads = s.loads) (h4 : s'.sessions = s.sessions ++ [e]) (h5 : s'.starts = s.starts) :
    Sync I made val { c with sessions := c.sessions ++ [r] } s' d :=
  ⟨h.refs, h1 ▸ h.live, h1 ▸ h.made, h2 ▸ h3 ▸ h.nHeld, h2 ▸ h.held, by simp [h4, h5, h.nSess],
    fun k k' hk => by
      rw [h4, join_snoc] at hk
      obtain ⟨r, a, b⟩ := h.sess k k' (hk.resolve_right fun x => he _ x.2)
      exact ⟨r, join_snoc.2 (.inl a), b⟩, h.sent, h.val⟩

theorem Sync.passed (h : Sync I made val c s d) (r : Option Bytes) (hr : ∀ x ∈ r, some x ∈ c.refs) {t : σ}
    (ht : ∀ x ∈ val t, some x ∈ c.refs) :
    Sync I made val { c with held := c.held ++ [r] }
      { s with held := s.held ++ [r.map fun _ => .inl s.loads], loads := s.loads + 1 }
      ({ d.1 with held := d.1.held ++ [r] }, t) :=
  ⟨h.refs, h.live, h.made, by simp [h.nHeld], fun k k' hk => by
    rcases join_snoc.1 hk with e | ⟨rfl, e⟩
    · obtain ⟨r, a, b, x⟩ := h.held k k' e
      exact ⟨r, join_snoc.2 (.inl a), join_snoc.2 (.inl b), x⟩
    · obtain ⟨x, rfl, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact ⟨x, join_snoc.2 (.inr ⟨h.nHeld.1.symm, rfl⟩), join_snoc.2 (.inr ⟨h.nHeld.2, rfl⟩), hr _ rfl⟩,
    h.nSess, h.sess, h.sent, ht⟩

theorem Sync.same (h : Sync I made val c s d) {s' : I.State} {t : σ} (h1 : s'.live = s.live)
    (h2 : s'.held = s.held) (h3 : s'.loads = s.loads) (h5 : s'.starts = s.starts)
    (h4 : s'.sessions.length = s.sessions.length)
    (h6 : ∀ j j' : ℕ, s'.sessions[j]?.join = some (.inl j') → s.sessions[j]?.join = some (.inl j'))
    (ht : val t = val d.2) : Sync I made val c s' (d.1, t) :=
  ⟨h.refs, h1 ▸ h.live, h1 ▸ h.made, h2 ▸ h3 ▸ h.nHeld, h2 ▸ h.held, h4 ▸ h5 ▸ h.nSess,
    fun j j' e => h.sess j j' (h6 _ _ e), h.sent, ht ▸ h.val⟩

theorem mem_refs {r : Bytes} : r ∈ Inside.refs made ↔ some r ∈ made.map fun g => g.2.map Prod.snd := by
  simp [Inside.refs]

variable {p} {H : ∀ q, R q}

theorem safe_out (q : Call (NoFree Q)) {P : q.Ans R Leak → Channel × σ → Prop} (h1 : Pass (R := R) (Leak := Leak) q d)
    (h2 : ∀ o, May H (p q d.2) o → P o.1 (d.1.note S q o.1, o.2)) :
    Safe (M := M) H (noting S p) (Pass (R := R) (Leak := Leak)) P (Inside.out (R := R) (Leak := Leak) (M := M) q) d :=
  ⟨h1, fun o ho => by obtain ⟨a, ha, rfl⟩ := may_map.1 ho; exact h2 a ha⟩

theorem safe_run {P : β × I.State → Channel × σ → Prop} (k : Comp Q R β) (h2 : ∀ a T, P (a, { s with table := T }) d) :
    Safe (M := M) H (noting S p) (Pass (R := R) (Leak := Leak)) P
      (I.run (M := M) (free := NoFree Q) made k s) d :=
  Safe.map (Safe.alone _ fun a => h2 a.1 a.2)

theorem safe_answer (hp : Loads p val H) (lim : ℕ∞) (q : Call (NoFree Q)) (h : Sync I made val c s d)
    (hb : c.blocks q = false) :
    Safe (M := M) H (noting S p) (Pass (R := R) (Leak := Leak))
      (fun o d => Sync I made val (c.note S q o.1) o.2 d) (I.answer (M := M) made lim q s) d := by
  have live : ∀ i (q : Call (NoFree Q)) a, (∀ l, q ≠ .cli (.load l)) → (∀ c : Channel, ∀ r, c.note S q r = c) →
      Pass (R := R) (Leak := Leak) q d → Safe (M := M) H (noting S p) (Pass (R := R) (Leak := Leak))
      (fun o d => Sync I made val (c.note S q o.1) o.2 d) (I.onLive (M := M) s i q a) d := by
    intro i q a e1 e2 e3
    unfold Inside.onLive; split_ifs
    · refine Safe.map (safe_out q e3 fun o ho => ?_)
      rw [e2, e2]; exact h.same rfl rfl rfl rfl rfl (fun _ _ => id) (hp.other _ _ _ e1 ho)
    · show Sync I made val (c.note S q a) s d
      rw [e2]; exact h
  rcases q with ⟨q, e⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact e.elim
  · have sub : ∀ x, x ∈ c.refs → ∀ y, x ∈ c.refs ++ [y] := fun x hx _ => List.mem_append_left _ hx
    refine ⟨h.refs, by simp [Channel.note, h.live], fun i k hk => ?_, h.nHeld, fun k k' e => ?_, h.nSess,
      fun k k' e => ?_, h.sent, fun r e => sub _ (h.val r e) _⟩
    · rcases (join_snoc (k := i) (b := k)).1 (by erw [hk]; rfl) with e | ⟨rfl, e⟩
      · exact h.made i k (by revert e; rcases s.live[i]? with _ | _ | _ <;> simp)
      · split_ifs at e
        revert e; rw [List.getD_eq_getElem?_getD]
        rcases made[s.live.length]? with _ | a <;> simp
    · obtain ⟨r, a, b, x⟩ := h.held k k' e; exact ⟨r, a, b, sub _ x _⟩
    · obtain ⟨r, a, b, x⟩ := h.sess k k' e; exact ⟨r, a, b, sub _ x _⟩
  · exact live i (.corrupt i) none (by simp) (fun _ _ => rfl) rfl
  · exact live i (.upkeep i) ([], none) (by simp) (fun _ _ => rfl) rfl
  · simp only [Inside.answer, Inside.onLive]
    split_ifs with e
    · refine Safe.map (safe_out (.eval i t r) rfl fun o ho => ?_)
      have := h.same (s' := s) rfl rfl rfl rfl rfl (fun _ _ => id) (hp.other _ _ _ (by simp) ho)
      have e' : c.refs[i]? = d.1.refs[i]? := by
        rw [List.getD_eq_getElem?_getD] at e
        rcases e2 : s.live[i]? with _ | _ | k <;> simp [e2] at e
        have := h.made i k e2
        rw [h.refs, h.live, List.getElem?_map, List.getElem?_map, e2]
        revert this; rcases made[i]? with _ | a <;> simp +contextual
      refine ⟨h.refs, h.live, h.made, h.nHeld, h.held, h.nSess, h.sess, fun x hx => ?_, this.val⟩
      simp only [Channel.note, e', List.mem_append] at hx ⊢
      exact hx.imp_right fun y => h.sent y
    · simpa [Safe, Channel.note] using h
  · exact live i (.value i t x) ([], none) (by simp) (fun _ _ => rfl) rfl
  · exact live i (.check i t x y) ([], false) (by simp) (fun _ _ => rfl) rfl
  · refine Safe.bind (safe_run _ fun a T => ?_)
    have h' : Sync I made val c { s with table := T } d := h.same rfl rfl rfl rfl rfl (fun _ _ => id) rfl
    simp only [Inside.sort]
    cases a.2 with
    | none => exact h.hold _ none (by simp) rfl rfl rfl rfl rfl
    | some ck =>
      dsimp only
      split_ifs with e1 e2
      · have m : some (S.cref ck) ∈ c.refs := by
          rw [h.live]; simp only [List.any_eq_true] at e2
          obtain ⟨_ | k, hk, e⟩ := e2 <;> simp at e
          exact List.mem_map.2 ⟨_, hk, by simp [e]⟩
        refine Safe.map (safe_out _ (by simp [Pass, Channel.drop, h.refs, ← mem_refs, e1]) fun o ho => ?_)
        obtain ⟨a, b⟩ := hp.full _ _ _ _ ho
        exact h'.passed _ (fun x hx => a x hx ▸ m) fun x hx => (b x hx).elim (h.val x) (· ▸ m)
      · exact h.hold _ none (by simp) rfl rfl rfl rfl rfl
      · exact h.hold _ (some (.inr ck)) (by simp) rfl rfl rfl rfl rfl
  · simp only [Inside.answer]
    split_ifs with e1 e2
    · refine Safe.map (safe_out _ (by simp [Pass, Channel.drop, h.refs, ← mem_refs, e1]) fun o ho => ?_)
      obtain ⟨a, b⟩ := hp.short _ _ _ _ ho
      exact h.passed _ (fun x hx => h.val _ (a x hx)) (b ▸ h.val)
    · exact Safe.bind (safe_run _ fun a T => h.hold _ (a.2.map .inr) (by cases a.2 <;> simp) rfl rfl rfl rfl rfl)
    · exact h.hold _ none (by simp) rfl rfl rfl rfl rfl
  · simp only [Inside.answer]
    rcases e : s.held[k]?.join with _ | k' | ck
    · exact h.start _ none (by simp) rfl rfl rfl rfl rfl
    · refine Safe.map (safe_out _ rfl fun o ho => ?_)
      obtain ⟨r, a, b, x⟩ := h.held k k' e
      refine ⟨h.refs, h.live, h.made, h.nHeld, h.held, by simp [Channel.note, h.nSess], fun j j' e => ?_,
        h.sent, hp.other _ _ _ (by simp) ho ▸ h.val⟩
      simp only [Channel.note, a, b]
      rcases (join_snoc (l := s.sessions)).1 e with e₁ | ⟨rfl, e₁⟩
      · obtain ⟨r, a, b, x⟩ := h.sess j j' e₁
        exact ⟨r, join_snoc.2 (.inl a), join_snoc.2 (.inl b), x⟩
      · obtain ⟨y, e', e₂⟩ := Option.map_eq_some_iff.1 e₁
        cases e₂
        exact ⟨(r, t, S.reqId y), join_snoc.2 (.inr ⟨h.nSess.1.symm, by simp [e']⟩),
          join_snoc.2 (.inr ⟨h.nSess.2, by simp [e']⟩), x⟩
    · exact Safe.map (safe_run _ fun a T => h.start _ (a.1.2.map fun r => .inr r.2)
        (by cases a.1.2 <;> simp) rfl rfl rfl rfl rfl)
  · simp only [Inside.answer]
    rcases e : s.sessions[j]?.join with _ | e'
    · exact h
    dsimp only
    split_ifs
    · exact h
    rcases e' with j' | st
    · obtain ⟨x, a, b, m⟩ := h.sess j j' e
      refine Safe.map (Safe.map (safe_out _ ?_ fun o ho =>
        h.same rfl rfl rfl rfl rfl (fun _ _ => id) (hp.other _ _ _ (by simp) ho)))
      have : (x, r) ∈ c.sent := by simpa [Channel.blocks, a, m] using hb
      simp [Pass, Channel.drop, b, h.sent this]
    · refine Safe.map (Safe.map (safe_run _ fun a T =>
        h.same rfl rfl rfl rfl (by simp) (fun i j' e => ?_) rfl))
      by_cases ij : j = i
      · subst ij
        rw [List.getElem?_set_self'] at e
        revert e; cases s.sessions[j]? <;> simp
      · rwa [List.getElem?_set_ne ij] at e

theorem safe_keys (hp : Loads p val H) (u : ℕ) {t : σ} (ht : val t = []) :
    Safe (M := M) H (noting S p) (Pass (R := R) (Leak := Leak)) (fun made d => Sync I made val {} {} d ∧ d.1.held = [])
      (Inside.keys (R := R) (M := M) (free := NoFree Q) (Leak := Leak) u) ({}, t) := by
  induction u with
  | zero => exact ⟨⟨rfl, rfl, by simp, ⟨rfl, rfl⟩, by simp, ⟨rfl, rfl⟩, by simp, by simp, by simp [ht]⟩, rfl⟩
  | succ u ih =>
    refine Safe.bind (ih.mono fun ks d h => Safe.map (safe_out (.key none) rfl fun o ho => ⟨?_, h.2⟩))
    exact ⟨by simp [Channel.note, h.1.refs], rfl, by simp, h.1.nHeld, by simp, h.1.nSess, by simp, by simp,
      hp.other _ _ _ (by simp) ho ▸ h.1.val⟩

theorem safe_env (hp : Loads p val H) (u : ℕ) (lim : ℕ∞) (Z : Env (qrom R M) (NoFree Q) Leak α) {t : σ}
    (ht : val t = []) : Safe (M := M) H (noting S p) (Pass (R := R) (Leak := Leak)) (fun _ _ => True)
      (I.env u lim (guarded S Z)) ({}, t) := by
  refine Safe.bind ((safe_keys (I := I) hp u ht).mono fun made d h => ?_)
  rw [guarded, wrap_eq]
  erw [sim_map, sim_sim]
  refine Safe.map (Safe.map ((Safe.sim (J := fun (x : Channel × I.State) d => Sync I made val x.1 x.2 d)
    ?_ Z h.1).mono fun _ _ _ => trivial))
  rintro x ⟨c, s⟩ d h
  have st : ∀ T, Sync I made val c { s with table := T } d := fun T =>
    h.same rfl rfl rfl rfl rfl (fun _ _ => id) rfl
  have ans : ∀ q : Call (NoFree Q), c.blocks q = false → Safe (M := M) H (noting S p) (Pass (R := R) (Leak := Leak))
      (fun o d => Sync I made val o.2.1 o.2.2 d) ((fun o => (o.1.1, o.1.2, o.2)) <$> Comp.sim (I.step (M := M) made lim)
        ((fun r => (r, c.note S q r)) <$> call (M := qrom R M) (RG := Call.Ans R Leak) q) s) d := fun q e => by
    erw [sim_map, sim_ask]
    exact Safe.map (Safe.map (safe_answer hp lim q h e))
  rcases x with ((J | q) | q) | q
  · exact fun _ => h
  · exact fun o _ => st _
  · refine Safe.map ?_
    erw [sim_map, sim_ask]
    exact Safe.map (safe_run _ fun _ T => st T)
  · rcases q with ⟨_, x⟩ | a | a | a | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e, f⟩ | (a | ⟨a, b, e⟩ | ⟨j, r⟩)
    · exact x.elim
    · exact ans (.key a) rfl
    · exact ans (.corrupt a) rfl
    · exact ans (.upkeep a) rfl
    · exact ans (.eval a b e) rfl
    · exact ans (.value a b e) rfl
    · exact ans (.check a b e f) rfl
    · exact ans (.cli (.load a)) rfl
    · exact ans (.cli (.start a b e)) rfl
    simp only [wrapH, Channel.guard]
    split_ifs with e
    · exact h
    · exact ans (.cli (.finish j r)) (by simpa using e)

theorem serve_env (hp : ∀ H, Loads p val H) (u : ℕ) (lim : ℕ∞) (Z : Env (qrom R M) (NoFree Q) Leak α) {t : σ}
    (ht : val t = []) : (qrom R M).run (serve p (authentic S true (I.env u lim (guarded S Z))) t) =
      (qrom R M).run (serve p (I.env u lim (guarded S Z)) t) := by
  have e : ∀ A : Env (qrom R M) (NoFree Q) Leak (α × I.State), serve p A t =
      (fun o => (o.1, o.2.2)) <$> serve (noting S p) A ({}, t) := fun A => by
    rw [serve_eq_drive, serve_eq_drive]
    refine Comp.sim_map_state (h := driveH fun q s => hon (p q s))
      (h' := driveH fun q s => hon (noting S p q s)) Prod.snd ?_ A (({} : Channel), t)
    rintro (x | q) s
    · rfl
    · simp [driveH, noting, Functor.map_map]
  rw [serve_authentic, e, run_map', run_map', Local.serve_eq, Local.serve_eq]
  refine congrArg _ (qrom_congr fun H => ?_)
  erw [evalAt_serve, evalAt_serve, (safe_env (hp H) u lim Z ht).run (h' := behind S true p)
    fun g s e => by rw [behind, e]; rfl]

variable {St : Type} {b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St))}
  {f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)} {fgn Ok}

theorem Avoid.loads (h : Avoid S fgn Ok) (lim H) :
    Loads (mixed S (b := b) (f := f) lim) (fun s => s.2.valid.map Prod.fst) H where
  full pk r s o ho := by
    obtain ⟨a, ha, rfl⟩ := may_map.1 ho
    obtain ⟨⟨l, k⟩, g, e⟩ := may_bind.1 ha
    cases may_pure.1 e
    cases k with
    | none => exact ⟨by simp, fun x hx => .inl (by simpa using hx)⟩
    | some k =>
      have : S.cref k = r := h.pinned _ _ _ _ _ g
      exact ⟨fun x hx => (Option.some.inj hx).symm.trans this, fun x hx => by
        rw [List.map_append, List.mem_append] at hx
        exact hx.imp_right fun e => (List.mem_singleton.1 e).trans this⟩
  short sh r s o ho := by
    obtain ⟨a, ha, rfl⟩ := may_map.1 ho
    simp only [Scheme.clients] at ha
    split_ifs at ha with m
    · obtain ⟨⟨l, k⟩, g, e⟩ := may_bind.1 ha
      cases may_pure.1 e
      refine ⟨fun r' e => ?_, rfl⟩
      obtain ⟨k, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (h.pinnedShort _ _ _ _ _ g).symm ▸ m
    · cases may_pure.1 ha; simp
  other q s o e ho := by
    rcases q with ⟨_, x⟩ | _ | _ | _ | _ | _ | _ | (l | ⟨k, t, xs⟩ | ⟨j, r⟩)
    · exact x.elim
    iterate 6 (obtain ⟨a, -, rfl⟩ := may_map.1 ho; rfl)
    · exact (e l rfl).elim
    all_goals
      obtain ⟨a, ha, rfl⟩ := may_map.1 ho
      simp only [Scheme.clients] at ha
      split at ha
    · obtain ⟨_, -, e⟩ := may_bind.1 ha; cases may_pure.1 e; rfl
    · cases may_pure.1 ha; rfl
    · split_ifs at ha
      · cases may_pure.1 ha; rfl
      · obtain ⟨_, -, e⟩ := may_bind.1 ha; cases may_pure.1 e; rfl
    · cases may_pure.1 ha; rfl

/-- **Authenticated responses, any keys.** -/
theorem Inside.altAdv_guarded (h : Avoid S fgn Ok) (C : S.ClientSim) (u : ℕ) (lim lim' : ℕ∞)
    (Z : Env (qrom R M) (NoFree Q) Leak α) : altAdv S C lim' (I.env u lim (guarded S Z)) =
      altAdv S C lim' (authentic S true (I.env u lim (guarded S Z))) := by
  unfold altAdv Scheme.devAdv
  have e := fun A : Env (qrom R M) (NoFree Q) Leak (α × I.State) => (congrArg (qrom R M).run
    (serve_asClientEnv S (b := (S.simulated C.marked false).blind)
      (f := (S.simulated C.marked false).finalize) lim' A)).trans (run_map' ..)
  refine congrArg (Pr · _) ((e _).trans (Eq.trans ?_ (e _).symm))
  exact congrArg _ (serve_env (h.loads lim') u lim Z rfl).symm

theorem guarded_bound {M : Model Q R} {free} {Z : Env M free Leak α} {qH u qU qE qV qL qS qF}
    (hZ : Bound Z qH u qU qE qV qL qS qF) : Bound (guarded S Z) qH u qU qE qV qL qS qF := by
  have c : ∀ {w : (M.E ⊕ Q) ⊕ Call free → ℕ} {n}, Z.Cost w n → (guarded S Z).Cost w n := fun h => by
    refine Cost.map ?_ _
    rw [wrap_eq]
    refine Cost.sim ?_ h _
    rintro (q | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) s
    iterate 10 exact Cost.map (Cost.ask ..) _
    simp only [wrapH, Channel.guard]
    split_ifs
    exacts [.pure .., Cost.map (Cost.ask ..) _]
  exact ⟨c hZ.hash, c hZ.key, c hZ.upkeep, c hZ.eval, c hZ.value, c hZ.load, c hZ.start, c hZ.finish⟩

theorem Inside.altAdv_guarded_le {O : Type} [Fintype O] [Nonempty O] {C : S.ClientSim} {L K reply setLens}
    {cKey cLoad cBlind cEval cFin cVal cL cS cF : ℕ} (h : Avoid S fgn Ok)
    (hs : Wrap.Setting (O := O) C L K reply setLens (qrom R M) cKey cLoad cBlind cEval cFin cVal) {good ε}
    (hk : S.KeyCore (qrom R M) good ε) (hI : I.Costs cL cS cF) {lim lim' : ℕ∞}
    {Z : Env (qrom R M) (NoFree Q) Leak α} {qH u qU qE qV qL qS qF} (hZ : Bound Z qH u qU qE qV qL qS qF) :
    altAdv S C lim' (I.env u lim (guarded S Z)) ≤ ε (tAuth S.nOut cKey cLoad cBlind cEval cFin cVal
      (qH + (qL * cL + qS * cS + qF * cF)) u qU qE qV qL qS qF) (qL + u) :=
  (altAdv_guarded h C u lim lim' Z).trans_le
    (altAdv_authentic hs hk (Inside.env_bound lim hI (guarded_bound hZ)))

end Sylvanite.Final.Uc
