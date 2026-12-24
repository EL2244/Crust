import Gyre.Party.Proof.HonestRun
/-! # An honest batch: a stored key, a message, the sets of attempts and a signature -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}
open Gyre.Engine (byShows spend afterSet)

/-- The members store their shares, and the coordinator counts the certificates. -/
theorem store_step (hK : K.Fine O) {c xs V rho t s1 shown ap} (h : K.Ready O H E Ends c xs V (.store rho t s1) true shown ap)
    (hk : K.x.kind = .keygen) :
    let r := round O H E Ends dec assemble K.me c xs; let s := made O K.B.sid V rho t
    r.1 ≠ .next ∧ if Ends rho then
      (∀ i ∈ K.L, (r.2.2 i).stored.map (·.1) = some ⟨s, K.x.who.name O, i, K.x.wide, pt i ∘ s1, K.link i⟩) ∧
      ((∀ i ∈ K.L, Works O K.x K.me K.link K.fresh i "gyre/certificate"
        (O.digest 6 (K.x.name O ++ (PK.of (rho, E rho) t).encode ++ s.name))) → ∃ rs, r.1 = .key s K.L rs)
    else r.1 = .failed := by
  choose! rep y hs he using h.arrive
  simp only [Plan.map, Cast.Entered] at he
  obtain ⟨d, ys, hd, hy, e⟩ := round_calm (dec := dec) (assemble := assemble) hK h.calm (by have := h.long; omega) h.thin h.clean (by simp [h.mode])
    (by simp [h.plan, Plan.map]) rep y hs fun i hi => by
      obtain ⟨e, a⟩ := he i hi
      split_ifs at a
      · obtain ⟨n, a⟩ := a; exact ⟨7, _, by rw [a]; rfl, ⟨by decide, fun _ => hk⟩, (hK.sound.sig ..).trans_lt (by decide)⟩
      · exact ⟨7, [], by rw [a, e]; rfl, ⟨by decide, fun _ => hk⟩, by decide⟩
  have m : d.mode = .running := by rw [hd.eq]; exact h.mode
  have p : d.plan = .store rho t (Prod.snd ∘ s1) := by rw [hd.eq]; exact h.plan
  have w : d.view = V := by rw [hd.eq]; exact h.view
  simp only [e, dispatch, m, p, Lead.stored, w, hd.calm.batch, hd.calm.task]
  by_cases en : Ends rho
  · simp only [en, if_true, not_true, if_false] at he ⊢
    refine ⟨by split_ifs <;> simp, fun i hi => ?_, fun wk => ?_⟩
    · obtain ⟨-, n, a⟩ := he i hi; rw [hy i hi, a]; rfl
    · rw [List.filter_eq_self.2, if_neg (by have := hK.many; simp; omega)]
      · exact ⟨_, by rw [List.map_map]; congr 1; exact List.map_id _⟩
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        obtain ⟨-, n, a⟩ := he i hi
        simp only [a, Option.elim_some, List.head?_cons, List.tail_cons, true_and, decide_eq_true_eq]
        exact (wk i hi n).1
  · simp [en, Lead.fail]
/-- The coordinator decodes the last vector of the accepted attempt. -/
theorem tell_step (hK : K.Fine O) (hd : Keeps dec) (kind : K.x.kind ≠ .reshare) {c xs V v k shown ap} (h : K.Ready O H E Ends c xs V (.tell v k) true shown ap)
    (low : ∀ a ∈ v, a.1.natDegree ≤ K.B.f) (hv : v.length ≤ 2 ^ 24) {s r f w σ} (hs : K.x.sharing = some s) (hf : c.set.find? Lead.running = some (.ask r f, w))
    (hσ : f (v.map (pt 0)) = .ret (some σ)) : (round O H E Ends dec assemble K.me c xs).1 =
      (assemble (PK.of (s.rho, E s.rho) s.t).encode σ.ct σ.z w).elim .failed (.signature · c.tried) := by
  choose! rep y hy he using h.arrive
  simp only [Plan.map, Cast.Entered, if_neg kind] at he
  have hrep : ∀ i ∈ K.L, (y i).stored.elim (rep i) (·.2) = 10 :: pack (v.map (pt i)) ++ [] := fun i hi => by
    rw [(he i hi).2.stored, (he i hi).1]; simp
  obtain ⟨d, ys, hd', -, e⟩ := round_calm (dec := dec) (assemble := assemble) hK h.calm (by have := h.long; omega) h.thin h.clean (by simp [h.mode])
    (by simp [h.plan, Plan.map]) rep y hy fun i hi => ⟨10, _, hrep i hi, plain (by decide), by
      show (pack _ ++ []).length < _; rw [List.append_nil, pack_length, List.length_map, packedLen]; omega⟩
  rw [List.map_congr_left fun i hi => congrArg (i, ·) (hrep i hi)] at e
  have m : d.mode = .running := by rw [hd'.eq]; exact h.mode
  have p : d.plan = .tell (v.map Prod.snd) (k.map Prod.snd) := by rw [hd'.eq]; exact h.plan
  have z : d.set = c.set ∧ d.tried = c.tried := by rw [hd'.eq]; exact ⟨rfl, rfl⟩
  obtain ⟨d1, d2⟩ := decoded_all hK hd hd'.calm low hv 10 (fun _ => []) 0 fun _ _ => rfl
  simp only [e, dispatch, m, p, hd'.calm.task, if_neg kind, Lead.signature, List.length_map]
  erw [d1]
  simp only [Option.elim_some, hs, z.1, z.2, hf, d2, hσ, Option.bind_eq_bind, Option.bind_some]
  cases assemble (PK.of (s.rho, E s.rho) s.t).encode σ.ct σ.z w <;> rfl

theorem spend_set (x : Task) (s : Sharing) (s1 : Vec 5 Fq) (m : Bytes) (w n : ℕ) {rs : List (x.suite.Ready Fq)} (ne : rs ≠ []) :
    spend x.suite H (.of (s.rho, E s.rho) s.t) s.t s1 w (n + 1) (some m) rs =
      byShows (afterSet (spend x.suite H (.of (s.rho, E s.rho) s.t) s.t s1 w n none (rs.drop (w + 1)))
        (spend x.suite H (.of (s.rho, E s.rho) s.t) s.t s1 w n (some m) (rs.drop (w + 1))))
        (Engine.together false x.suite.joint ((rs.take (w + 1)).map (x.suite.finish H (E s.rho) s.t s1 · (muOf H E s m))))
        ((rs.take (w + 1)).map fun r => (x.suite.pub r, m)) := Engine.spend_some _ _ _ _ _ _ _ _ ne
theorem spend_show (x : Task) (s : Sharing) (s1 : Vec 5 Fq) (m : Bytes) {w : ℕ} (hw : w < 8) (n : ℕ) {rs : List (x.suite.Ready Fq)} (ne : rs ≠ [])
    {M : Plan Two} (e : M.map (pt 0) = spend x.suite H (.of (s.rho, E s.rho) s.t) s.t s1 w (n + 1) (some m) rs) :
    ∃ u g, M = .show u ((rs.take (w + 1)).map fun r => (x.suite.pub r, m)) g := by
  obtain ⟨-, h, -⟩ := set_run H E x s s1 m (rs.take (w + 1)) (by simpa using ne) (by simp; omega)
  rw [spend_set _ _ _ _ _ _ ne] at e
  generalize Engine.together false x.suite.joint ((rs.take (w + 1)).map (x.suite.finish H (E s.rho) s.t s1 · (muOf H E s m))) = T at e h
  cases T
  · simp [Circuit.Circ.run] at h
  · cases M <;> simp only [Plan.map, byShows, reduceCtorEq, Plan.show.injEq] at e
    exact ⟨_, _, by rw [e.2.1]⟩
theorem enter_fresh {c : Lead} {x : Task} (hx : c.task = x) (hl : c.locked = true) {s} (hs : x.sharing = some s) (u : List Two) {note}
    (ne : note ≠ []) (k) : (c.enter H E ((Plan.show u note k).map Prod.snd)).set = freshSet H E x s note := by
  subst hx
  simp only [Plan.map]
  simp only [Lead.enter, hl, not_true, if_false, if_neg ne, hs]; rfl
/-- The sets of a message, up to the first accepted attempt or the end of the batch. -/
theorem sets_run (hK : K.Fine O) (hd : Keeps dec) (kind : K.x.kind ≠ .reshare) {s} (hs : K.x.sharing = some s) (s1 : Vec 5 Fq) (m : Bytes) {w : ℕ} (hw : w < 8) :
    ∀ (n : ℕ) (rs : List (K.x.suite.Ready Fq)) {M V c xs}, rs ≠ [] → rs.length ≤ n → K.Ready O H E Ends c xs V M true 1 none →
    (M.map Prod.fst).Low K.B.f → M.map (pt 0) = spend K.x.suite H (.of (s.rho, E s.rho) s.t) s.t s1 w n (some m) rs →
    c.set = freshSet H E K.x s ((rs.take (w + 1)).map fun r => (K.x.suite.pub r, m)) → c.log.length + 4 * rs.length < 2 ^ 20 →
    ∃ n' ≤ 3 * rs.length + 1, let e := (drive O H E Ends dec assemble K.me n' c xs).1
      match rs.findSome? (signed H E K.x.suite s s1 m) with
      | none => e = .exhausted (c.tried + rs.length)
      | some (σ, w1) => ∃ t ≤ c.tried + rs.length, e = (assemble (PK.of (s.rho, E s.rho) s.t).encode σ.ct σ.z w1).elim .failed (.signature · t) := by
  intro n
  induction n with
  | zero => intro rs _ _ _ _ ne h; exact absurd (List.length_eq_zero_iff.1 (by omega)) ne
  | succ n ih =>
  intro rs M V c xs ne hn h low e set hl
  have pos := List.length_pos_iff.2 ne
  obtain ⟨t1, t2, t3, t4, t5⟩ := set_run H E K.x s s1 m (rs.take (w + 1)) (by simpa using ne) (by simp; omega)
  rw [spend_set _ _ _ _ _ _ ne] at e
  obtain ⟨c', xs', V', u, nt, g, sh, go, h', low', hu, hsh, e', l', tr, fd⟩ := shows_run (assemble := assemble) hK hd _ h low e t1
    (List.length_pos_iff.1 t2) le_rfl (by omega) (by omega)
  rw [set] at fd
  have len : c'.set.length = (rs.take (w + 1)).length := by rw [← t4, ← feed_length, fd]; rfl
  have t5 := t5 (spend K.x.suite H (.of (s.rho, E s.rho) s.t) s.t s1 w n none (rs.drop (w + 1)))
    (spend K.x.suite H (.of (s.rho, E s.rho) s.t) s.t s1 w n (some m) (rs.drop (w + 1)))
  have lowN := low'.2 (u.map (pt 0))
  rw [← List.take_append_drop (w + 1) rs, List.findSome?_append, List.take_append_drop]
  cases hf : (rs.take (w + 1)).findSome? (signed H E K.x.suite s s1 m) with
  | some y =>
    obtain ⟨σ, w1⟩ := y
    rw [hf] at t5
    obtain ⟨v, r, f, a1, a0, a2, a3⟩ := t5
    replace e' := e'.trans a1
    cases hg : g (u.map (pt 0)) <;> simp only [hg, Plan.map, reduceCtorEq, Plan.tell.injEq] at e' lowN
    obtain ⟨c₁, x₁, V₁, rd, h₁, l₁, s₁, r₁⟩ := show_next (assemble := assemble) hK hd h' low' hu hsh (by omega) hg hsh (.inr (.inl ⟨_, _, rfl⟩))
    rw [if_neg (by rintro ⟨_, _, x⟩; cases x), len, tr, List.length_take] at r₁
    have ts := tell_step (assemble := assemble) hK hd kind h₁ (fun a ha => lowN.1 _ (List.mem_map_of_mem ha)) (by rw [← e'.1] at a0; simpa using a0) hs (r := r) (f := f) (w := w1)
      (by rw [s₁]; exact fd ▸ a2) (e'.1 ▸ a3)
    obtain ⟨n', ln, e''⟩ := (go.trans (.one rd l₁)).last rfl (by rw [ts]; cases assemble _ _ _ _ <;> simp)
    exact ⟨n', by omega, c₁.tried, by omega, by rw [e'', ts]⟩
  | none =>
    rw [hf] at t5
    replace e' := e'.trans t5
    simp only [Option.none_or]
    by_cases hr : rs.drop (w + 1) = []
    · rw [hr, Engine.spend_nil] at e'
      have hg : g (u.map (pt 0)) = .stop := by revert e'; cases g (u.map (pt 0)) <;> simp [Plan.map]
      obtain ⟨d, own, ys, o, r⟩ := show_opened (assemble := assemble) hK hd h' low' hu hsh
      simp only [hg, Plan.map, afterOpening, h'.lock, if_true] at r
      obtain ⟨n', ln, e''⟩ := go.last r (by simp)
      refine ⟨n', by omega, ?_⟩
      rw [hr, List.findSome?_nil, e'']
      have := congrArg List.length (List.take_append_drop (w + 1) rs)
      simp only [feed_length, o.set, o.tried, len, tr, hr, List.append_nil] at this ⊢
      rw [this]
    · have dl : (rs.drop (w + 1)).length + (rs.take (w + 1)).length = rs.length ∧ 1 ≤ (rs.take (w + 1)).length ∧
          1 ≤ (rs.drop (w + 1)).length := ⟨by simp; omega, by simp; omega, List.length_pos_iff.2 hr⟩
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      obtain ⟨u', g', hg⟩ := spend_show K.x s s1 m hw n hr e'
      have nn : (((rs.drop (w + 1)).take (w + 1)).map fun r => (K.x.suite.pub r, m)) ≠ [] := by simpa using hr
      obtain ⟨c₁, x₁, V₁, rd, h₁, l₁, s₁, r₁⟩ := show_next (assemble := assemble) hK hd h' low' hu hsh (by omega) hg
        (by simp only [shownOn, if_neg nn]; decide) (.inl ⟨_, _, _, rfl⟩)
      rw [show shownOn _ true sh = 1 by simp only [shownOn, if_neg nn]; rfl] at h₁
      obtain ⟨n', ln, e''⟩ := ih (rs.drop (w + 1)) hr (by omega) h₁ (hg ▸ lowN) (hg ▸ e') (by
        rw [s₁]; exact enter_fresh (by exact h'.calm.task) (by exact h'.lock) hs _ nn _) (by omega)
      obtain ⟨k, lk, hk⟩ := go.trans (.one rd l₁)
      refine ⟨n' + k, by omega, ?_⟩
      rw [hk]
      rw [if_neg (by rintro ⟨_, _, x⟩; exact nn (Plan.show.inj x).2.1), len, tr] at r₁
      rwa [r₁, show c.tried + (rs.take (w + 1)).length + (rs.drop (w + 1)).length = c.tried + rs.length by omega] at e''
/-- The lock of a signing batch, and an approved message. -/
theorem lock_sign (hK : K.Fine O) (hd : Keeps dec) (kind : K.x.kind = .sign) {c xs V u g P}
    (h : K.Ready O H E Ends c xs V (.show u [] g) false 0 none) (low : ((Plan.show u [] g).map Prod.fst).Low K.B.f) (hu : u.length ≤ 2 ^ 24)
    (e : g (u.map (pt 0)) = .lock P) (hl : c.log.length < 2 ^ 19) {ctx m : Bytes} (hc : ctx.length ≤ 255) (hm : m.length < 2 ^ 31) :
    let r := round O H E Ends dec assemble K.me c xs; let y := r.2.1.sign O (formatted ctx m) [] []
    r.1 = .ready ∧ r.2.1.Roomy ∧ (P = .stop → y.1 = false) ∧ ∀ k Q, P = .ask k → k (formatted ctx m) = .echo Q → y.1 = true ∧ y.2.tried = 0 ∧
      y.2.log.length = c.log.length + 2 ∧ ∃ V', K.Ready O H E Ends y.2 (fun i => (r.2.2 i).approve O ctx m) V' (.echo Q) true 0 none := by
  obtain ⟨d, own, ys, o, r⟩ := show_opened (assemble := assemble) hK hd h low hu (by omega)
  simp only [e, Plan.map, afterOpening, h.calm.task, kind, if_true, Lead.enter] at r
  simp only [r]
  refine ⟨trivial, (Thin.send (by exact o.thin.1) _ (by simp) o.thin.2.1 o.thin.2.2).roomy (by simp [Lead.send, o.len]; omega), by rintro rfl; rfl, ?_⟩
  rintro k Q rfl hk
  generalize hM : formatted ctx m = M at *
  let X : Lead := { d with set := Lead.feed (c.shown = 1) d.set (u.map (pt 0)), plan := (Plan.ask k).map Prod.snd, locked := true }
  let Y : Lead := { (X.send [6] own .running).2 with view := O.view X.view 7 M, idle := (X.view, X.plan), tried := 0, plan := (k M).map Prod.snd, set := [] }
  have sg : (X.send [6] own .running).2.sign O M [] [] = (true, (Y.send (7 :: M) [] .running).2) := by
    simp [Lead.sign, Lead.send, X, Y, Plan.map]
  erw [sg]
  dsimp only
  have calm : K.Calm X := { o.calm with }
  have len : (Y.send (7 :: M) [] .running).2.log.length = c.log.length + 1 + 1 := by simp [Lead.send, X, Y, o.len]
  refine ⟨rfl, rfl, len, O.view d.view 7 M, { calm with }, rfl, rfl, congrArg (Plan.map _) hk, rfl, o.count, by have := h.long; omega,
    Thin.send (c := Y) (Thin.send (c := X) (co := [6]) o.thin.1 .running (by simp) o.thin.2.1 o.thin.2.2) _ (by rw [← hM]; simp [formatted]; omega) (by simp) (by simp),
    fun i hi => (o.mem i hi).1.stored, by simp, fun i hi => ?_⟩
  obtain ⟨a, small, -⟩ := o.mem i hi
  rw [delivery_send_two (d := Y) calm o.caught [6] _ own .running _ ⟨rfl, rfl, rfl, rfl⟩ hi, len, show X.log.length = c.log.length from o.len, ← a.seen]
  refine step_two (x := (ys i).approve O ctx m) (kind := 6) (kind' := 7) (by show (ys i).seen < _; rw [a.seen]; omega) small
    (by rw [← hM]; simp [formatted]; omega) fun calls id => ?_
  let z : Member := { (ys i).approve O ctx m with calls, last := false }
  have hz : K.Is O i z := { a.toIs with }
  let z' : Member := z.at' (K.run O i d.view ((Plan.ask k).map (pt i)) true 0)
  refine ⟨[7], z', (handle_run (y := z) a.phase rfl ..).trans ((run_opened o hi hz id).trans (by rw [e, ← o.view]; rfl)), rfl, ?_⟩
  have en := entered (E := E) (Ends := Ends) (id := id) hK (y := { z' with seen := z'.seen + 1, last := true, approved := none }) (ap := none)
    { hz with } rfl a.stored rfl (O.view d.view 7 M) ((Plan.ask k).map (pt i)) ((Plan.echo Q).map (pt i)) true 0 (by simp [shownOn, Plan.map]) ⟨[], []⟩
    (by simp [Plan.map]) (by simp [Plan.map]) (by simp [Plan.map])
  refine ⟨_, _, (handle_run (y := { z' with seen := z'.seen + 1, last := true }) rfl rfl ..).trans ?_, en⟩
  have ap : z'.approved = some (O.digest 20 M) := by simp [z', z, Member.at', Member.approve, hc, ← hM, formatted]
  rw [show ((7 : Fin 256) : ℕ) = 7 from rfl]
  simp only [Member.run, Cast.run, Plan.map]
  rw [if_neg (by simp)]
  erw [if_pos ap, hk]; rfl
end Gyre.Party
