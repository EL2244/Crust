import Potluck.Quantum.SignWorld
/-! With programmed challenges, the signatures may be made from presignatures drawn in advance. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

variable {A : C.QPreForger} {B : Run C d} {q q3 qs qp : Nat} (strong : Bool) (k : C.Key) (pk : PK C.P)

theorem draws_append {m} (H : Fn m) (P : Prog (RO m) α) (a b f) :
    draws H P (a + b) f = draws H P a fun l => draws H P b fun l' => f (l ++ l') := by
  induction a generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.add_right_comm]; simp only [draws, ih, List.cons_append]

theorem ask_pres (ss : List (Session C)) (n) : ∃ v : Vector C.Pub n,
    (vec (ask (S := C.PreSig) .pre) n).simulate (oracles C pk ss) {} = .pure (v, { count := n }) ∧
      v.toList = (List.range n).map fun i => (ss[i]?.map (·.pub)).getD (noPub C) := by
  induction n with
  | zero => exact ⟨_, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨v, e, h⟩ := ih
    refine ⟨v.push ((ss[n]?.map (·.pub)).getD (noPub C)), ?_, by rw [Vector.toList_push, h, List.range_succ, List.map_append]; rfl⟩
    rw [vec, simulate_bind, e]; rfl

/-- The state `s` of the lazy game and the state `t` of the game with `n` presignatures and `j` signatures. -/
structure Along (n j : Nat) (s t : Live C) : Prop where
  count : t.count = n + j
  signed : t.signed = s.signed
  prog : t.prog = s.prog
  used : ∀ i < n, i ∈ t.used ↔ i ∈ s.used
  below : ∀ i ∈ t.used, i < n + j
  tag : ∀ x : Query, x.tag ≠ .H23 → s.prog.lookup x = none

theorem tbl_tag {s : Live C} (h : ∀ x : Query, x.tag ≠ .H23 → s.prog.lookup x = none) (ch2 a mu l) (x : Query) (e : x.tag ≠ .H23) :
    (tbl ch2 a mu 0 l ++ s.prog).lookup x = none := by
  rw [List.lookup_append, h x e, tbl_lookup ch2 a mu fun c b => e (by rw [← b]; rfl)]; rfl

theorem ev_fin (H : Fn C.P.M) {ps : List C.Presig} {j p} {s : Live C} (h : j < s.count ∧ j ∉ s.used) (hp : ps[j]? = some p) (msg f) :
    Prog.ev (α := no_index _) H (oracles C pk (ps.map (session C true)) (.fin j msg) s) f = (C.sampleUntil (2 ^ 32)).ev H fun l =>
      f (some (p.a, Single.sigOf C (tokenOf C p l) (muOf pk H msg)),
        { s with used := j :: s.used, signed := (msg, Single.sigOf C (tokenOf C p l) (muOf pk H msg)) :: s.signed,
                 prog := tbl p.pub.ch2 p.a (muOf pk H msg) 0 l ++ s.prog }) := by
  simp only [oracles, ite_eq_left h, List.getElem?_map, hp, Option.map_some, ev_bind, ev_pure, ev_digest, Setup.ev_session_true _ _ H H]
  rfl

theorem ev_lazy (H : Fn C.P.M) {s : Live C} (h : ∀ x : Query, x.tag ≠ .H23 → s.prog.lookup x = none) (msg ρ f) :
    (through s (lazySigner k pk true msg ρ)).ev H f = (C.freshPresig k pk).ev H fun p => (C.sampleUntil (2 ^ 32)).ev H fun l =>
      f (Single.sigOf C (tokenOf C p l) (muOf pk H msg), tbl p.pub.ch2 p.a (muOf pk H msg) 0 l) := by
  have e : ∀ x, hasTag .H23 x = false → ovr (s.prog.lookup ·) H x = H x := fun x hx => by
    simp only [ovr, h x (by simpa using hx)]; rfl
  rw [ev_lift (ev_askOver _ H)]
  simp only [lazySigner, ev_bind, ev_digest, Setup.ev_session_true _ _ _ H]
  rw [show muOf pk (ovr (s.prog.lookup ·) H) msg = muOf pk H msg from congrArg _ (e _ rfl)]
  exact ev_agree ((Count.fresh_count .H23 k pk).mono (by simp [Count.costPre, tg])) e _

attribute [local irreducible] Ctx.freshPresig in
theorem lazy_run (H : Fn C.P.M) (K : α → C.Signed → Cache C.P.M → QState d → Rat) (ps : List C.Presig)
    (B : QProg C.PreSig C.P.M d α) {n} (hn : B.AtMost Ctx.PreQ.isSign (fun _ => false) n) (done : List C.Presig) (s t : Live C)
    (h : Along ps.length done.length s t) (ψ) :
    (B.simulate (serve pk (lazySigner k pk true) (ps.map (session C true))) (fun s q => s.prog.lookup q) s).runK H ψ
        (fun r => K r.1 r.2.signed r.2.prog) =
      draws H (C.freshPresig k pk) n fun l =>
        ((B.simulate (viaPre C (ps.map (·.pub))) (fun _ _ => none) (s.count, done.length)).simulate
          (oracles C pk ((ps ++ done ++ l).map (session C true))) (fun s q => s.prog.lookup q) t).runK H ψ
          fun r => K r.1.1 r.2.signed r.2.prog := by
  induction B generalizing n s t done ψ with
  | pure a => simp only [← ev_vec_draws, QProg.simulate, QProg.runK, ev_const, h.signed, h.prog]
  | unif j f ih => simp only [QProg.simulate, QProg.runK, ih _ (hn _) done s t h, ← ev_vec_draws, ev_avg]
  | gate U _ f ih => exact ih hn done s t h _
  | measure b f ih => simp only [QProg.simulate, QProg.runK, ih _ (hn _) done s t h, ← ev_vec_draws, ev_add]
  | qquery x put _ f ih =>
    simp only [QProg.atMost_qquery, QProg.touches_false] at hn
    simp only [QProg.simulate, QProg.runK, h.prog]
    exact ih hn.2 done s t h _
  | query q f ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hn
    simp only [QProg.simulate, QProg.simulate_bind, QProg.simulate_ofProg, runK_ofProg_bind]
    cases q with
    | ro x =>
      simp only [serve, viaPre, oracles, simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure, ev_askOver, h.prog]
      exact ih _ (b _) done s t h ψ
    | pre =>
      simp only [serve, viaPre, oracles, simulate_pure, ev_pure, List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_map]
      exact ih _ (b _) done { s with count := s.count + 1 } t ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩ ψ
    | fin j msg =>
      simp only [serve, viaPre, List.length_map]
      by_cases c : (j < s.count ∧ j ∉ s.used) ∧ j < ps.length
      · have hp := List.getElem?_eq_getElem c.2
        have hp' : ∀ l, (ps ++ done ++ l)[j]? = some ps[j] := fun l => by rw [List.append_assoc, List.getElem?_append_left c.2, hp]
        have c' : j < t.count ∧ j ∉ t.used := ⟨by have := h.count; omega, fun e => c.1.2 ((h.used j c.2).1 e)⟩
        simp only [ite_eq_left (And.intro c.1.1 c.2), simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure,
          ev_fin pk H c.1 hp, ev_fin pk H c' (hp' _)]
        rw [← ev_vec_draws, ev_comm]
        refine congrArg _ (funext fun l => (ih _ (n := n) (b _) done _ _ ?_ ψ).trans (ev_vec_draws ..).symm)
        exact ⟨h.1, by simp only [h.signed], by simp only [h.prog], fun i hi => by simp only [List.mem_cons, h.used i hi],
          fun i hi => (List.mem_cons.1 hi).elim (fun e => by have := c.2; omega) (h.below i), tbl_tag h.tag _ _ _ _⟩
      · have e : (if j < s.count ∧ j ∉ s.used then (ps.map (session C true))[j]? else none) = none := by clear ih b; grind
        simp only [oracles, e, ev_pure]
        split
        · rename_i c1
          have e' : ¬ (j < t.count ∧ j ∉ t.used) := fun c' => c ⟨⟨c1.1, fun u => c'.2 ((h.used j c1.2).2 u)⟩, c1.2⟩
          simp only [simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, oracles, ite_eq_right e', ev_bind, ev_pure]
          exact ih none (b _) done s t h ψ
        · exact ih none (b _) done s t h ψ
    | sign msg ρ =>
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := a rfl; omega⟩
      have c' : (ps.map (·.pub)).length + done.length < t.count + 1 ∧ (ps.map (·.pub)).length + done.length ∉ t.used := by
        rw [List.length_map]; exact ⟨by have := h.count; omega, fun e => Nat.lt_irrefl _ (h.below _ e)⟩
      have hp : ∀ p l, (ps ++ done ++ p :: l)[(ps.map (·.pub)).length + done.length]? = some p := fun p l => by
        rw [List.length_map, ← List.length_append]; simp
      have pre : ∀ ss F, Prog.ev (α := no_index _) H (oracles C pk ss .pre t) F =
          F ((ss[t.count]?.map (·.pub)).getD (noPub C), { t with count := t.count + 1 }) := fun _ _ => rfl
      simp only [serve, viaPre, simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure, draws,
        ev_lazy k pk H h.tag, pre, ev_fin pk H (s := { t with count := t.count + 1 }) c' (hp _ _), Option.bind_some]
      refine congrArg _ (funext fun p => ?_)
      rw [← ev_vec_draws, ev_comm]
      refine congrArg _ (funext fun l => (ih _ (n := n) (b _) (done ++ [p]) _ ⟨t.count + 1, (ps.length + done.length) :: t.used,
        (msg, Single.sigOf C (tokenOf C p l) (muOf pk H msg)) :: t.signed, tbl p.pub.ch2 p.a (muOf pk H msg) 0 l ++ t.prog⟩ ?_ ψ).trans ?_)
      · refine ⟨by simp [h.count]; omega, by simp only [h.signed], by simp only [h.prog], fun i hi => ?_,
          fun i hi => (List.mem_cons.1 hi).elim (fun e => by simp; omega) fun e => by have := h.below i e; simp; omega, tbl_tag h.tag _ _ _ _⟩
        simp only [List.mem_cons, show i ≠ ps.length + done.length by omega, false_or, h.used i hi]
      · rw [← ev_vec_draws]
        simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append, List.length_map]

theorem lazy_le_advance (hA : Bnd (A.run pk) q qs qp) : probQROM (world strong k pk (lazySigner k pk true) qp (A.run pk)) ≤
    probQROM (advance C true strong (withoutSign C qp A) (qp + qs) k pk) := by
  refine probQROM_mono (d := A.d) fun H => ?_
  let K (r : Bits × Bits) (s : C.Signed) (c : Cache C.P.M) (χ : QState A.d) := (wins C strong pk (r, ⟨0, [], s, c⟩)).ev H b2r * qnorm χ
  simp only [world, worldOn, advance, play, online, withoutSign, run_bind, runK_ofProg, run_ofProg]
  refine Rat.le_trans ?_ (Std.le_of_eq (ev_vec_draws H _ (qp + qs) fun l => QProg.runK H (QProg.simulate (oracles C pk (l.map (session C true)))
    (fun s q => s.prog.lookup q) ((withoutSign C qp A).run pk) {}) (qinit A.d) fun a χ => ev H (wins C strong pk a) b2r * qnorm χ).symm)
  rw [draws_append, ← ev_vec_draws]
  refine ev_mono _ _ fun v => ?_
  have hl := v.length_toList
  generalize v.toList = ps at hl
  subst hl
  refine Std.le_of_eq ((lazy_run k pk H K ps (A.run pk) hA.2.1 [] {} { count := ps.length }
    ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, nofun, fun _ _ => rfl⟩ _).trans (congrArg _ (funext fun l => ?_)))
  obtain ⟨w, e, hw⟩ := ask_pres pk ((ps ++ l).map (session C true)) ps.length
  have hw' : w.toList = ps.map (·.pub) := hw.trans (List.ext_getElem (by simp) fun i h1 h2 => by
    have : i < ps.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, List.getElem?_map, List.getElem?_append_left this, List.getElem?_eq_getElem this]
    rfl)
  simp only [withoutSign, QProg.simulate_bind, QProg.simulate_ofProg, e, QProg.ofProg, QProg.bind, hw', runK_bind, List.append_nil, QProg.simulate,
    QProg.runK]
  rfl

end Faest.Quantum.Sign
