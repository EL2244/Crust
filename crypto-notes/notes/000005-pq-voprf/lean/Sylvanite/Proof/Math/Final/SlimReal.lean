import Sylvanite.Proof.Math.Final.SlimDirect
import Sylvanite.Proof.Math.Final.SlimIdeal
/-!
Lemmas for comparing the servers with simulated clients on `A` against the real servers on the slim form of `A`: the
relation `DirRel` and its preservation, query by query, in `dir_step`.
-/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α β : Type}

theorem serve_until_idx {G σ σ' τ : Type} {RG : G → Type} {H : ∀ q, R q}
    (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {h' : ∀ q, σ' → Comp Q R (RG q × σ')} {v : G → ℕ} (Φ : ℕ → σ → σ' → Prop) (bad : σ → Prop)
    (hb : ∀ q s, bad s → ∀ o ∈ ((h q s).eval H).support, bad o.2)
    (step : ∀ q m s s', Φ (v q + m) s s' → Lift (fun o o' => bad o.2 ∨ (o.1 = o'.1 ∧ Φ m o.2 o'.2)) 0
      ((h q s).eval H) ((h' q s').eval H))
    {A : M.Adv G RG α} {n} (hA : Calls A v n) {s s'} (hs : Φ n s s') :
    Lift (fun o o' => bad o.2 ∨ o.1 = o'.1) 0
      ((M.at H e t₀).run (serve (M := M) h A s)) ((M.at H e t₀).run (serve (M := M) h' A s')) := by
  rw [← at_serve H e t₀, ← at_serve H e t₀, serve_eq_drive, serve_eq_drive]
  have := run_lift_bad (h := exec (M := M.at H e t₀) fun q s => hon (h q s))
    (h' := exec (M := M.at H e t₀) fun q s => hon (h' q s)) (w := fun _ => 0) (ε := 0)
    (fun m x y => Φ m x.1 y.1 ∧ x.2 = y.2) (bad ·.1) (fun _ => False) ?_ (by simp) ?_
    (Cost.zero A) hA (s := (s, t₀)) (t := (s', t₀)) ⟨hs, rfl⟩
  · rw [at_run, at_run, run_drive (M := M.at H e t₀), run_drive (M := M.at H e t₀)]
    exact Lift.map_iff (Lift.map_iff (this.mono (fun _ _ x =>
      Or.imp_right (fun y => (Or.resolve_left y id).1) x) (by simp)))
  · rintro (q | q) s z o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    · exact z
    · rw [at_hon'] at ho'
      obtain ⟨o, h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
      exact hb q _ z o h2
  · rintro (q | q) m ⟨s, t⟩ ⟨s', _⟩ ⟨hs, rfl⟩ - -
    · exact Lift.of_map _ _ _ (fun _ _ => .inr (.inr ⟨rfl, by simpa using hs, rfl⟩)) _
    · refine Lift.map_iff ?_
      rw [at_hon', at_hon']
      exact Lift.map_iff ((step q m s s' hs).mono
        (fun _ _ x => x.imp_right fun y => Or.inr ⟨y.1, y.2, rfl⟩) (by simp))

namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {H : ∀ q, R q}
  {exact : Bool}

variable (S X exact) in
noncomputable def marked (ks : List S.Minted) (q : Srv)
    (s : List Triple × (S.capped X exact none).Servers) :
    Comp Q R (q.Ans Leak × (List Triple × (S.capped X exact none).Servers)) :=
  (fun o => (o.1, S.marks q ++ s.1, o.2)) <$> (S.capped X exact none).preset (ks[·]?) q s.2

structure DirRel (E : S.Echo X) (H : ∀ q, R q) (ks : List S.Minted) (m : ℕ)
    (s : (S.capped X exact none).Servers) (t : S.Slim X) : Prop where
  live : t.live = s.keys.map (·.map fun k => (k.2, S.ref k.1))
  all : ∀ i k, s.keys.getD i none = some k → (ks.map Prod.snd).getD i none = some k
  room : s.keys.length + m ≤ ks.length
  labels : ∀ x, x ∈ s.labels ↔ x ∈ t.labels
  sessions : t.sessions = s.sessions.map (·.map Prod.snd)
  replies : ∀ i tg r resp, t.replies.lookup (i, tg, r) = some resp → ∀ k, s.keys.getD i none = some k →
    ∀ req, S.reqId req = r → (S.blindEval k.1 tg req).eval H = (E.again k.2 tg req resp).eval H
  old : ∀ i tg r, (t.replies.lookup (i, tg, r)).isSome → i < s.keys.length

variable {ks : List S.Minted} {m} {s : (S.capped X exact none).Servers} {t : S.Slim X}

theorem DirRel.key (h : DirRel E H ks m s t) (i) :
    t.key i = (s.keys.getD i none).map fun k => (k.2, S.ref k.1) := by
  simp only [Slim.key, h.live, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases s.keys[i]? with _ | _ | k <;> rfl

theorem values_always (hL : S.LastLaws L H) {K : S.KeyList} {i tg k} (hk : K.getD i none = some k) (xs) :
    Always H (S.valuesOf K i tg xs) fun ys => (∃ x ∈ xs, Gives H (L.point k.1 tg x) none) ∨
      (ys.all Option.isSome ∧ List.Forall₂ (Val (L := L) H k.1 tg) xs (ys.map (·.getD []))) := by
  induction xs with
  | nil => exact .pure' (.inr ⟨rfl, .nil⟩)
  | cons x xs ih =>
    obtain ⟨_ | q, h, -, l, -, -, h2, -⟩ := hL.point k.1 tg x
    · exact fun _ _ => .inl ⟨x, by simp, h⟩
    intro o ho
    simp only [valuesOf, valueOf, onAll, hk, Option.elim_some, May, eval_bind, eval_map,
      show Comp.eval H _ = _ from h2, PMF.pure_map, PMF.pure_bind, PMF.mem_support_map_iff] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    rcases ih a ha with ⟨y, hy, e⟩ | e
    exacts [.inl ⟨y, by simp [hy], e⟩, .inr ⟨by simpa using e.1, .cons ⟨_, h, rfl⟩ e.2⟩]

/-- The two requests, and the server's answer to them. -/
theorem request_dir (hE : S.EchoLaw X E H) (h : DirRel E H ks m s t) {i k}
    (hk : s.keys.getD i none = some k) (hh : S.Honest H k.1 k.2) (tg xs) :
    Lift (fun a b => a.1 = b.1.1 ∧ DirRel E H ks m s b.2 ∧ b.2.sessions = t.sessions ∧
        (a.2 = none ∧ b.1.2 = none ∨ ∃ l₀ ck l₁ req st resp, a.2 = some (req, (ck, tg, xs), st) ∧
          b.1.2 = some (req, st, resp) ∧ May H (S.validate k.2 (some (S.ref k.1))) (l₀, some ck) ∧
          May H (X.start ck tg (xs.map List.length)) (l₁, some (req, st)) ∧
          (S.blindEval k.1 tg req).eval H = (E.again k.2 tg req resp).eval H)) 0
      (((S.capped X exact none).request k.1 k.2 tg xs).eval H)
      ((S.slimRequest X E i tg (xs.map List.length) (k.2, S.ref k.1) t).eval H) := by
  simp only [request, slimRequest, eval_bind]
  refine Lift.bind_same _ ?_
  rintro ⟨l₀, _ | ck⟩ h0
  · exact Lift.pure ⟨rfl, h, rfl, .inl ⟨rfl, rfl⟩⟩
  simp only [eval_map, eval_bind, PMF.map_comp]
  refine Lift.bind_same _ ?_
  rintro ⟨l₁, _ | ⟨req, st⟩⟩ h1
  · exact Lift.pure ⟨rfl, h, rfl, .inl ⟨rfl, rfl⟩⟩
  simp only [eval_bind]
  refine Lift.bind_right fun resp h2 => Lift.pure ⟨rfl, ?_, rfl,
    .inr ⟨_, _, _, _, _, _, rfl, rfl, h0, h1, hE _ _ hh _ _ h0 _ _ _ _ _ h1 _ h2 _ rfl⟩⟩
  have hi : i < s.keys.length := by
    by_contra hi; rw [List.getD_eq_default _ _ (by omega)] at hk; cases hk
  refine { h with replies := fun j tg' r resp' e k' hk' req' hr => ?_, old := fun j tg' r e => ?_ }
  · by_cases c : (j, tg', r) = (i, tg, S.reqId req)
    · cases c
      obtain rfl : resp = resp' := by simpa using e
      cases hk.symm.trans hk'
      exact hE _ _ hh _ _ h0 _ _ _ _ _ h1 _ h2 _ hr
    · exact h.replies _ _ _ _ (by simpa [List.lookup_cons, beq_false_of_ne c] using e) _ hk' _ hr
  · by_cases c : (j, tg', r) = (i, tg, S.reqId req)
    · cases c; exact hi
    · exact h.old _ _ _ (by simpa [List.lookup_cons, beq_false_of_ne c] using e)

variable (L E H) in
def DirOk (ks : List S.Minted) (m : ℕ) (q : Srv) (tr : List Triple)
    (s : (S.capped X exact none).Servers) (t : S.Slim X) : Prop :=
  Lift (fun o o' => ZeroL (L := L) H o.2.2.keys o.2.1 ∨ (o.1 = o'.1 ∧ DirRel E H ks m o.2.2 o'.2)) 0
    ((S.marked X exact ks q (tr, s)).eval H)
    ((S.direct L X E (ks.map Prod.snd) (ks.map S.given) q t).eval H)

variable {tr : List Triple}

theorem dir_key (src) (h : DirRel E H ks ((Srv.key src).wKey + m) s t) :
    DirOk L E H ks m (.key src) tr s t := by
  have len : t.live.length = s.keys.length := by simp [h.live]
  rw [DirOk, marked, eval_map]
  refine Lift.map_left ?_
  simp only [preset, direct]
  have hr := h.room
  simp only [Srv.wKey] at hr
  have hlt : s.keys.length < ks.length := by omega
  have grow : ∀ (k : Option (S.SK × Bytes)) (s' : (S.capped X exact none).Servers) r,
      (k = none ∨ k = ks[s.keys.length].2) → s'.keys = s.keys → s'.sessions = s.sessions →
      (∀ x, x ∈ s'.labels ↔ x ∈ src.toList ++ t.labels) → r = k.map (fun k => (k.2, S.ref k.1)) →
      DirRel E H ks m { s' with keys := s'.keys ++ [k] }
        { t with live := t.live ++ [r], labels := src.toList ++ t.labels } := by
    intro k s' r hk e1 e2 e3 e4
    refine ⟨by simp [e1, h.live, e4], fun i k' e => ?_, by simp [e1]; omega, e3,
      by simp [e2, h.sessions], fun i tg r resp e k' hk' => h.replies _ _ _ _ e _ ?_,
      fun i tg r e => by have := h.old _ _ _ e; simp [e1]; omega⟩
    · dsimp only at e
      rw [e1] at e
      rcases lt_trichotomy i s.keys.length with c | rfl | c
      · rw [List.getD_append _ _ _ _ c] at e; exact h.all _ _ e
      · rcases hk with rfl | rfl <;> simp at e
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, e]
      · rw [List.getD_eq_default _ _ (by simp; omega)] at e; cases e
    · dsimp only at hk'
      rwa [e1, List.getD_append _ _ _ _ (h.old i tg r (by rw [show t.replies.lookup _ = _ from e]; rfl))] at hk'
  have g : (ks.map S.given).getD t.live.length ([], none) = S.given ks[s.keys.length] := by
    simp [len, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have kk : ks[s.keys.length]? = some ks[s.keys.length] := List.getElem?_eq_getElem _
  simp only [pure_def, eval_pure, Slim.give, g, kk, eval_bind]
  refine Lift.bind_left ?_
  rintro ⟨o, s'⟩ ho
  rcases src with _ | ⟨j, lb⟩ <;> simp only [newSeed] at ho
  · simp only [eval_map, eval_coin, PMF.mem_support_map_iff, Prod.mk.injEq] at ho
    obtain ⟨_, -, rfl, rfl⟩ := ho
    exact Lift.pure (.inr ⟨rfl, grow _ _ _ (.inr rfl) rfl rfl (by simpa using h.labels) rfl⟩)
  split at ho <;> rename_i c
  · obtain ⟨rfl, rfl⟩ : o = none ∧ s' = s := by simpa using ho
    have c' := (h.labels _).1 c
    simp only [Option.any_some, c', decide_true, if_true]
    exact Lift.pure (.inr ⟨rfl, grow _ _ _ (.inl rfl) rfl rfl
      (fun x => by simp only [h.labels, Option.toList_some, List.singleton_append, List.mem_cons]
                   exact ⟨.inr, fun a => a.elim (· ▸ c') id⟩) rfl⟩)
  · simp only [eval_bind, eval_coin, pure_def, eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ho
    obtain ⟨a, -, b, -, rfl, rfl⟩ := ho
    have c' := mt (h.labels _).2 c
    simp only [Option.any_some, c', decide_false, Bool.false_eq_true, if_false]
    exact Lift.pure (.inr ⟨rfl, grow _ { s with masters := a.2, labels := (j, lb) :: s.labels } _
      (.inr rfl) rfl rfl (by simp [h.labels]) rfl⟩)

section
variable (hL : S.LastLaws L H) (h : DirRel E H ks m s t)
  (hon : ∀ {i k}, s.keys.getD i none = some k → S.Honest H k.1 k.2)
include hL h hon

theorem dir_check (i tg x y) : DirOk L E H ks m (.check i tg x y) tr s t := by
  rw [DirOk, marked, eval_map]
  refine Lift.map_left ?_
  simp only [preset, servers, direct, onKey_elim, h.key]
  rcases hk : s.keys.getD i none with _ | k
  · simp only [Option.elim_none, Option.map_none, pure_def, eval_pure]
    exact Lift.pure (.inr ⟨rfl, h⟩)
  simp only [Option.elim_some, Option.map_some, valueOf, onAll, h.all _ _ hk, eval_map]
  obtain ⟨o, g1, -, l, l', ok, g2, g3, g4, -, g5⟩ := hL.point k.1 tg x
  obtain ⟨l'', g6, g7⟩ := g5 y
  simp only [eval_bind, eval_map, show Comp.eval H _ = _ from g2, show Comp.eval H _ = _ from g6,
    PMF.pure_map, PMF.pure_bind]
  by_cases c : ok = o.isSome
  · rw [show Comp.eval H _ = _ from g7 c, PMF.pure_map]
    exact Lift.pure (.inr ⟨rfl, h⟩)
  · obtain ⟨rfl, rfl⟩ : o = none ∧ ok = true := by cases o <;> cases ok <;> simp_all
    exact Lift.of_forall fun a ha _ _ => by
      obtain rfl : a = _ := by simpa using ha
      exact .inl ⟨(i, tg, x), by simp [marks], k, hk, hon hk, ⟨_, g3⟩, g1⟩

theorem dir_session (hS : S.SessionLaw X exact H) (hE : S.EchoLaw X E H)
    (h1 : S.StartLaw L X H) (h2 : S.Loads H) (i tg xs shown) :
    DirOk L E H ks m (.session i tg xs shown) tr s t := by
  rw [DirOk, marked, eval_map]
  refine Lift.map_left ?_
  simp only [preset, servers, direct, onKey_elim, h.key]
  rcases hk : s.keys.getD i none with _ | k
  · simp only [Option.elim_none, Option.map_none, pure_def, eval_pure]
    exact Lift.pure (.inr ⟨rfl, h⟩)
  simp only [Option.elim_some, Option.map_some, eval_map]
  simp only [session, slimSession, eval_bind, PMF.map_bind, PMF.bind_bind]
  refine lift_bind0 (request_dir hE h hk (hon hk) tg xs) ?_
  rintro ⟨l, a⟩ - ⟨⟨l', b⟩, t'⟩ - ⟨rfl, r, e, ⟨rfl, rfl⟩ |
    ⟨l₀, ck, l₁, req, st, resp, rfl, rfl, v0, v1, v2⟩⟩
  · simp only [pure_def, eval_pure, PMF.pure_map, PMF.pure_bind, ite_self]
    exact Lift.pure (.inr ⟨rfl, r⟩)
  simp only [eval_bind, PMF.map_bind, PMF.bind_bind, ← v2]
  refine Lift.bind_same _ ?_
  rintro ⟨l₂, _ | y⟩ v3
  · simp only [pure_def, eval_pure, PMF.pure_map, PMF.pure_bind, ite_self]
    exact Lift.pure (.inr ⟨rfl, r⟩)
  simp only [eval_bind, PMF.map_bind, PMF.bind_bind, capFin]
  refine Lift.bind_same _ ?_
  rintro ⟨⟨l₃, _ | d⟩, st'⟩ v4
  · simp only [pure_def, eval_pure, PMF.pure_map, PMF.pure_bind, ite_self]
    exact Lift.pure (.inr ⟨rfl, r⟩)
  obtain ⟨d1, d2⟩ := hS _ _ (hon hk) _ _ v0 _ _ _ _ _ v1 _ _ v3 _ _ _ v4
  simp only [eval_bind, PMF.bind_bind, pure_def, eval_pure, PMF.pure_map,
    PMF.pure_bind, Option.isSome_some, Bool.not_true, Bool.false_eq_true, if_false, eval_map]
  refine Lift.bind_left fun out ho => Lift.map_right (Lift.of_forall fun a ha ys hy => ?_)
  obtain rfl : a = _ := by simpa using ha
  cases shown
  · exact .inr ⟨by simp, r⟩
  have o1 := outs_val hL (g := fun x a => X.fn ck (if exact then X.one else a) tg x) xs d
    (by simpa using d1) d2 out ho
  rcases values_always hL (h.all _ _ hk) xs ys hy with ⟨x, hx, z⟩ | ⟨z1, z2⟩
  · obtain ⟨n1, n2⟩ := h1 _ _ _ _ _ v1
    obtain ⟨_, ck', w1, w2⟩ := h2 _ _ (hon hk)
    cases gives_inj w1 v0
    refine .inl ⟨(i, tg, x), ?_, k, hk, hon hk, by rw [w2] at n2; exact n2 _ (List.mem_map_of_mem hx), z⟩
    have : xs.take S.nOut = xs := List.take_of_length_le (by simpa using n1.le)
    simp [marks, this, hx]
  · exact .inr ⟨by simp [z1, val_unique o1 z2], r⟩

end

theorem dir_step (hL : S.LastLaws L H) (hS : S.SessionLaw X exact H) (hE : S.EchoLaw X E H)
    (h1 : S.StartLaw L X H) (h2 : S.Loads H)
    (hks : ∀ k, some k ∈ ks.map Prod.snd → S.Honest H k.1 k.2) (q : Srv)
    (h : DirRel E H ks (q.wKey + m) s t) : DirOk L E H ks m q tr s t := by
  have h' : DirRel E H ks m s t := { h with room := by have := h.room; omega }
  have hon : ∀ {i k}, s.keys.getD i none = some k → S.Honest H k.1 k.2 := fun e =>
    hks _ (mem_of_getD (h.all _ _ e))
  have len : t.live.length = s.keys.length := by simp [h.live]
  cases q
  case key => exact dir_key _ h
  case check => exact dir_check hL h' hon _ _ _ _
  case session => exact dir_session hL h' hon hS hE h1 h2 _ _ _ _
  all_goals
    rw [DirOk, marked, eval_map]
    refine Lift.map_left ?_
    simp only [preset, servers, direct, onKey_elim, h.key]
  case corrupt i =>
    rcases hk : s.keys.getD i none with _ | k
    · split
      · rw [eval_map]; exact Lift.of_forall fun a ha b hb => by
          obtain rfl : a = _ := by simpa using ha
          obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
          exact .inr ⟨rfl, h'⟩
      · exact Lift.pure (.inr ⟨rfl, h'⟩)
    · have hi : i < t.live.length := by
        by_contra hi; rw [List.getD_eq_default _ _ (by omega)] at hk; cases hk
      simp only [hi, if_true, onAll, h.all _ _ hk]
      exact Lift.pure (.inr ⟨rfl, h'⟩)
  case finish j r =>
    simp only [slimFinish, h.sessions, List.getElem?_map]
    rcases s.sessions[j]? with _ | _ | ⟨a, st⟩
    · exact Lift.pure (.inr ⟨rfl, h'⟩)
    · exact Lift.pure (.inr ⟨rfl, h'⟩)
    simp only [Option.map_some, eval_map]
    refine Lift.map_iff ((finalize_always a st r).mono (fun o o' x => .inr ⟨?_,
      { h' with sessions := ?_ }⟩) le_rfl)
    · rw [x.1, x.2.1]
    · simp [List.map_set, x.2.2.1]
  case start i tg xs =>
    simp only [slimStart, h.key]
    rcases hk : s.keys.getD i none with _ | k
    · exact Lift.pure (.inr ⟨rfl, { h' with sessions := by simp [h.sessions] }⟩)
    simp only [Option.elim_some, Option.map_some, eval_bind, eval_map, PMF.bind_map]
    refine Lift.map_iff ((request_dir hE h' hk (hon hk) tg xs).mono ?_ le_rfl)
    rintro ⟨l, a⟩ ⟨⟨l', b⟩, t'⟩ ⟨rfl, r, e, ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, -⟩⟩ <;>
      exact .inr ⟨rfl, { r with sessions := by simp [show t'.sessions = _ from r.sessions] }⟩
  case upkeep i =>
    rcases hk : s.keys.getD i none with _ | k
    · simp only [Option.elim_none, Option.map_none, pure_def, eval_pure]
      exact Lift.pure (.inr ⟨rfl, h'⟩)
    simp only [Option.elim_some, Option.map_some, onAll, h.all _ _ hk, eval_map]
    exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, h'⟩
  case value i tg x =>
    rcases hk : s.keys.getD i none with _ | k
    · simp only [Option.elim_none, Option.map_none, pure_def, eval_pure]
      exact Lift.pure (.inr ⟨rfl, h'⟩)
    simp only [Option.elim_some, Option.map_some, valueOf, onAll, h.all _ _ hk, eval_map]
    exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, h'⟩
  case eval i tg req =>
    rcases hk : s.keys.getD i none with _ | k
    · simp only [Option.elim_none, Option.map_none, pure_def, eval_pure]
      exact Lift.pure (.inr ⟨rfl, h'⟩)
    simp only [Option.elim_some, Option.map_some, onAll, h.all _ _ hk, eval_map]
    rcases hl : t.replies.lookup (i, tg, S.reqId req) with _ | resp <;>
      simp only [Option.elim_some, Option.elim_none, eval_map]
    · exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, h'⟩
    · rw [h.replies _ _ _ _ hl _ hk _ rfl, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, h'⟩

end Scheme
end Sylvanite.Final
