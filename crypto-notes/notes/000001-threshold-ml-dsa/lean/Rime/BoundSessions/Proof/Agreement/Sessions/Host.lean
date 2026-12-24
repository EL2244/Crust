import Rime.BoundSessions.Proof.Agreement.Sessions.Route
import Rime.BoundSessions.Statement.AgreementEvent
open Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Agreement.Sessions
open Classical Shared.Games Shared.GamesRime Common Rime.Tool Rime.BoundSessions.Loosen
open Function (update update_self update_of_ne)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))

abbrev Log (ρ : Row) (W : World ρ.n) := List (Fin ρ.n × Note (Gs ρ W))
abbrev St (ρ : Row) (W : World ρ.n) := Dealt.State (Upper ρ W) × List (X ρ × Key)
def kept (log : Log ρ W) (u : Use) : Prop := ∃ (j : Fin ρ.n) (l : Dig), mark u = some (number (G := Gs ρ W) j, l) ∧ Bound (G := Gs ρ W) log j l
def cell (i j : Fin ρ.n) (c : ℕ) (ct : Dig) : X ρ := (min i j, max i j, headUse c ct)
def unbound (log : Log ρ W) (i : Fin ρ.n) (c : Session ρ W) : Option (Fin ρ.n) :=
  (List.finRange ρ.n).find? fun l => l ∈ c.S.1.erase i ∧ l ∉ W.C ∧ ¬ Bound (G := Gs ρ W) log l c.ssid
theorem unbound_some {log : Log ρ W} {i c j} (h : unbound log i c = some j) :
    j ∈ c.S.1.erase i ∧ j ∉ W.C ∧ ¬ Bound (G := Gs ρ W) log j c.ssid := by
  have := List.find?_some h; simpa using this
theorem unbound_none {log : Log ρ W} {i c} (h : unbound log i c = none) {j} (m : j ∈ c.S.1.erase i) (o : j ∉ W.C) :
    Bound (G := Gs ρ W) log j c.ssid := by
  have := List.find?_eq_none.1 h j (List.mem_finRange j)
  by_contra n; exact this (decide_eq_true ⟨m, o, n⟩)
def guessAt (s : Dealt.State (Upper ρ W)) (i : Fin ρ.n) (l : ℕ × ℕ) (u : Dig) : Option (Session ρ W × Fin ρ.n) :=
  s.group.bind fun _ => (s.shares i).bind fun _ => ((s.links (i, l)).revealed u).bind fun y => (unbound s.log i y.2).map (y.2, ·)
def plain (x : Dealt.Call (Upper ρ W)) (s : St ρ W) : Prog (Z ρ W) (V ρ W) (x.Reply × St ρ W) :=
  (fun r => (r.1, r.2, s.2)) <$> (Dealt.answer C' x s.1).via (route (kept s.1.log))
def shown (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (ct : Dig) (t : Fin ρ.n → B 80) : Prog (Z ρ W) (V ρ W) (Fin ρ.n → B 80) :=
  each ρ.n fun j => if j ∈ S.1.erase i ∧ j ∉ W.C then .ask (head (cell i j (number (G := Gs ρ W) i) ct)) fun k => .ret (put k (t j))
    else pure (t j)
def after (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) :
    (Option (Seed × (Fin ρ.n → B 80)) × List (Note (Gs ρ W))) × St ρ W →
      Prog (Z ρ W) (V ρ W) ((Option (Seed × (Fin ρ.n → B 80)) × List (Note (Gs ρ W))) × St ρ W)
  | ((some (sd, t), [.bind S' ct msg]), s) => (fun t' => ((some (sd, t'), [.bind S' ct msg]), s)) <$> shown i S ct t
  | r => pure r
def host : (x : Dealt.Call (Upper ρ W)) → St ρ W → Prog (Z ρ W) (V ρ W) (x.Reply × St ρ W)
  | .request i l free (.sign u sd t), s => match guessAt s.1 i l u with
    | some (c, j) => pure ((none, []),
        upper s.1 i l { s.1.links (i, l) with revealed := update (s.1.links (i, l)).revealed u none } [],
        (cell i j (number (G := Gs ρ W) j) c.ssid, t j) :: s.2)
    | none => plain C' (.request i l free (.sign u sd t)) s
  | .request i l free (.reveal u S cms sum ctx msg), s => plain C' (.request i l free (.reveal u S cms sum ctx msg)) s >>= after i S
  | x, s => plain C' x s

theorem lazy_leaves {Q β : Type} {R : Q → Type} (μ : (z : Q) → PMF (R z)) {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) :
    ∀ T, ∀ r ∈ (lazyT μ p T).support, P r.1 := by
  induction p with
  | ret a => intro T r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw q k ih => intro T r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hr
  | ask y k ih =>
    intro T r hr
    rcases e : T y with _ | v
    · rw [lazyT_ask_none _ e] at hr
      obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact ih v (h v) _ r hr
    · rw [lazyT_ask_some _ e] at hr; exact ih v (h v) T r hr
theorem leaves_via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} {p : Prog Q R β} (h : Leaves P p)
    (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => exact leaves_bind (p := r y) (leaves_true _) fun v _ => ih v (h v)
theorem request_log (i l free y) (s : Dealt.State (Upper ρ W)) :
    Leaves (fun r => r.2.log = r.1.2.map (i, ·) ++ s.log) (Dealt.answer C' (.request i l free y) s) := by
  rw [Dealt.answer]; split
  · exact leaves_map _ fun _ => rfl
  · exact rfl
theorem answer_log (x) (s : Dealt.State (Upper ρ W)) : Leaves (fun r => ∃ ns, r.2.log = ns ++ s.log) (Dealt.answer C' x s) := by
  have same {β : Type} {a : β} {s' : Dealt.State (Upper ρ W)} (e : s'.log = s.log) :
      ∃ ns, (a, s').2.log = ns ++ s.log := ⟨[], e⟩
  cases x with
  | request i l free y =>
    rw [Dealt.answer]; split
    · exact leaves_map _ fun _ => ⟨_, rfl⟩
    · exact same rfl
  | s x => exact leaves_map _ fun _ => same rfl
  | f y => exact leaves_map _ fun _ => same rfl
  | tries => rw [Dealt.answer]; split_ifs; exacts [leaves_map _ fun _ => same rfl, same rfl]
  | deal img => rw [Dealt.answer]; show ∃ ns, _ = _; split <;> exact same rfl
  | load i E k =>
    rw [Dealt.answer]; show ∃ ns, _ = _
    split
    · refine ⟨[], ?_⟩; dsimp only; split_ifs <;> rfl
    · exact same rfl
  | name gid vs => rw [Dealt.answer]; show ∃ ns, _ = _; refine ⟨[], ?_⟩; dsimp only; split; split_ifs <;> rfl; rfl
theorem kept_more {log : Log ρ W} {u} (h : kept log u) (ns : Log ρ W) : kept (ns ++ log) u :=
  let ⟨j, l, e, S, m, b⟩ := h; ⟨j, l, e, S, m, List.mem_append_right _ b⟩
def Inv (s : St ρ W) (T : Tab (V ρ W)) : Prop := ∀ x : X ρ, T (head x) ≠ none → kept s.1.log x.2.2
theorem plain_inv (x) {s : St ρ W} {T} (h : Inv s T) : ∀ r ∈ (lazyT (ν ρ W) (plain C' x s) T).support, Inv r.1.2 r.2 ∧ r.1.2.2 = s.2 := by
  intro r hr
  rw [plain, lazyT_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨ns, e⟩ := lazy_leaves _ (leaves_via (answer_log C' x s.1) _) T y hy
  refine ⟨fun c hc => ?_, rfl⟩
  show kept y.1.2.log _
  rw [e]; refine kept_more ?_ ns
  by_contra n
  exact n (h c ((lazy_keeps _ (route_keeps (kept s.1.log) _) T y hy (head c) (decide_eq_true ⟨c, rfl, n⟩)) ▸ hc))
theorem after_inv (i S) (y) {T} (h : Inv y.2 T) (log : ∀ n ∈ y.1.2, (i, n) ∈ y.2.1.log) :
    ∀ r ∈ (lazyT (ν ρ W) (after (W := W) i S y) T).support, Inv r.1.2 r.2 ∧ r.1.2.2 = y.2.2 := by
  intro r hr
  unfold after at hr
  split at hr
  · next sd t S' ct msg s =>
    rw [lazyT_map] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨fun c hc => ?_, rfl⟩
    by_cases e : c.2.2 = headUse (number (G := Gs ρ W) i) ct
    · exact ⟨i, ct, e ▸ mark_head .., S', msg, log _ (List.mem_singleton_self _)⟩
    · have none : Law.Calls (fun z => decide (z = head c)) (shown (W := W) i S ct t) (ρ.n * 0) := calls_each fun j => by
        split_ifs
        · exact ⟨by simp [cell]; intro q; exact absurd (congrArg (·.2.2) q).symm e, fun _ => trivial⟩
        · trivial
      exact h c (lazy_keeps _ none T z hz (head c) (by simp) ▸ hc)
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨h, rfl⟩
theorem host_step (x) (s : St ρ W) (T) (h : Inv s T) :
    (∀ r ∈ (lazyT (ν ρ W) (host C' x s) T).support, Inv r.1.2 r.2 ∧ r.1.2.2 = s.2) ∨
    x.isOra = false ∧ ∃ r s' e, host C' x s = pure (r, s') ∧ s'.2 = e :: s.2 ∧ T (head e.1) = none ∧ Inv s' T := by
  rcases x with x | y | _ | _ | _ | _ | ⟨i, l, free, y⟩
  iterate 6 exact .inl (plain_inv C' _ h)
  cases y with
  | offer => exact .inl (plain_inv C' _ h)
  | commit => exact .inl (plain_inv C' _ h)
  | reveal u S cms sum ctx msg =>
    refine .inl fun r hr => ?_
    rw [host, lazyT_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨a, b⟩ := plain_inv C' _ h y hy
    have log : y.1.2.1.log = y.1.1.2.map (i, ·) ++ s.1.log :=
      by
        rw [plain, lazyT_map] at hy
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact lazy_leaves _ (leaves_via (request_log C' i l free _ s.1) _) T z hz
    have := after_inv i S y.1 a (fun n m => log ▸ List.mem_append_left _ (List.mem_map_of_mem m)) r hr
    exact ⟨this.1, this.2.trans b⟩
  | sign u sd t =>
    rw [host]
    rcases e : guessAt s.1 i l u with _ | ⟨c, j⟩
    · exact .inl (plain_inv C' _ h)
    · refine .inr ⟨rfl, _, _, _, rfl, rfl, ?_, h⟩
      simp only [guessAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, -, _, -, y, -, j', f, rfl, rfl⟩ := e
      have f' := unbound_some f
      by_contra n
      obtain ⟨m, lab, q, b⟩ := h _ n
      simp only [cell, mark_head, Option.some.injEq, Prod.mk.injEq, number] at q
      obtain ⟨q, rfl⟩ := q
      exact f'.2.2 (Fin.ext (by omega : j'.val = m.val) ▸ b)
end Rime.BoundSessions.Agreement.Sessions
