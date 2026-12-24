import Potluck.Quantum.SignBounds
import Potluck.Quantum.NoKey
import Faest.QProof.HopCollA
/-! Digests that meet, the seed of `H₇`, and fresh coins. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

variable {A : C.QPreForger} {B : Run C d} {q q3 qs qp : Nat} (strong : Bool) (k : C.Key) (pk : PK C.P)

/-- Only `H₂³` is overwritten. -/
def Clean (s : Live C) : Prop := ∀ x : Query, x.tag ≠ .H23 → s.prog.lookup x = none

theorem Clean.seen {s : Live C} (h : Clean s) (H : Fn C.P.M) {x : Query} (hx : x.tag ≠ .H23) : seen s H x = H x := by
  simp only [Quantum.seen, ovr, h x hx, Option.getD_none]

theorem ev_through (s : Live C) (H) (p : Prog C.O α) (f) : (through s p).ev H f = p.ev (seen s H) f := by
  rw [ev_lift (ev_askOver _ H)]; rfl

theorem fin_cases (ss : List (Session C)) (j msg) (s : Live C) : oracles C pk ss (.fin j msg) s = .pure (none, s) ∨
    ∃ x, ss[j]? = some x ∧ j ∉ s.used ∧ oracles C pk ss (.fin j msg) s = (C.digest pk msg).bind fun mu => (x.fin mu).bind fun r =>
      .pure (some (x.a, r.1), { s with used := j :: s.used, signed := (msg, r.1) :: s.signed, prog := r.2 ++ s.prog }) := by
  simp only [oracles]; split
  · exact .inl rfl
  · rename_i x hx
    obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hx
    exact .inr ⟨x, h2, h1.2, rfl⟩

theorem oracles_clean (ps : List C.Presig) (x) {s : Live C} (h : Clean s) :
    All (fun r => Clean r.2) (oracles C pk (ps.map (session C true)) x s) := by
  cases x with
  | ro x => exact all_bind.2 (all_of_forall (fun _ => h) _)
  | sign _ _ => exact h
  | pre => exact h
  | fin j msg =>
    rcases fin_cases pk (ps.map (session C true)) j msg s with e | ⟨x, hx, -, e⟩ <;> rw [e]
    · exact h
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
    refine all_bind.2 (all_of_forall (fun mu => all_bind.2 ((session_avoids (V := fun x => x.tag ≠ .H23) true p mu
      fun _ => by simp [pt]).2.mono fun r hr => all_pure.2 fun y hy => ?_)) _)
    simp only [List.lookup_append, hr y (by simpa using hy), h y hy]; rfl

/-! ### Query counts -/

theorem up_count {V : Query → Bool} {P : Query ⊕ Req C → Bool} (h1 : ∀ x, P (.inl x) = V x) {n} {a : Prog C.O α}
    (h : a.AtMost V n) : (up a).AtMost P n := Prog.AtMost.lift (S := C.O) (fun q => h1 q ▸ atMost_ask (S := KS C) (.inl q)) h

theorem through_count {V : Query → Bool} (ov) {n} {a : Prog C.O α} (h : a.AtMost V n) :
    (a.lift (S := C.O) (askOver C ov)).AtMost V n := Prog.AtMost.lift (S := C.O) (Count.askOver_count V ov) h

theorem fresh_zero {V : Query → Bool} (hV : ∀ q, Other q → V q = false) : (C.freshPresig k pk).AtMost V 0 :=
  Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => det_zero hV (det_preSign ..)

theorem guard_count {V : Query → Bool} (hV : ∀ q, Other q → V q = false) {P : Query ⊕ Req C → Bool} {p : C.PreQ → Bool}
    (h1 : ∀ x, P (.inl x) = V x) (h2 : ∀ x, p (.ro x) = V x) (h3 : ∀ x msg ρ, P (.inr x) = p (.sign msg ρ))
    {n} (h : B.AtMost p V n) : (guarded strong k pk qp B).AtMost P V n := by
  refine (QProg.atMost_ofProg (up_count h1 ((atMost_vec (fresh_zero k pk hV) qp).mono (by omega)))).bind0 fun ps => ?_
  refine QProg.AtMost.bind (n' := 0) (QProg.atMost_simulate (c := 0) (n₂ := 0) (fun x s => ?_) h (QProg.atMost_false _ _) _) fun r => ?_
  · cases x with
    | ro x => rw [h2]; exact (up_count h1 ((Count.askOver_count V _ x).map _)).map _
    | pre => trivial
    | sign msg ρ =>
      refine Ctx.AtMost.bind0 (up_count h1 (det_zero hV (det_digest ..))) fun mu => ?_
      split
      · trivial
      · exact Prog.AtMost.bind (m := 0) (h3 (mu, ρ) msg ρ ▸ atMost_ask (S := KS C) (.inr (mu, ρ))) fun _ =>
          (up_count h1 (through_count _ (det_zero hV (det_body ..)))).map _
    | fin j msg =>
      refine ((up_count h1 (n := 0) ?_).map _).mono (Nat.zero_le _)
      rcases fin_cases pk (ps.toList.map (session C true)) j msg s.live with e | ⟨x, hx, -, e⟩ <;> rw [e]
      · trivial
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
      exact Ctx.AtMost.bind0 (det_zero hV (det_digest ..)) fun mu =>
        (session_avoids true p mu fun _ => hV _ ⟨by simp [pt], by simp [pt]⟩).1.map _
  · split
    · trivial
    · refine QProg.atMost_ofProg (up_count h1 (Prog.AtMost.map (through_count _ ?_) _))
      unfold Ctx.verifyBits'; split
      · trivial
      · exact det_zero hV (det_verify ..)

theorem other_tag {t} (h : t = .H3 ∨ t = .H7) (x) (o : Other x) : hasTag t x = false :=
  decide_eq_false fun e => h.elim (fun a => o.1 (e.trans a)) fun a => o.2 (e.trans a)

theorem guard_tag {t} (ht : t = .H3 ∨ t = .H7) (h : B.AtMost (Ctx.PreQ.isRO t) (hasTag t) q) :
    (guarded strong k pk qp B).AtMost (onRO (hasTag t)) (hasTag t) q :=
  guard_count strong k pk (other_tag ht) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) h

theorem guard_calls (h : B.AtMost Ctx.PreQ.isSign (fun _ => false) qs) :
    (guarded strong k pk qp B).AtMost Sum.isRight (fun _ => false) qs :=
  guard_count strong k pk (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) h

/-! ### The seed of `H₇` -/

theorem seed_hop (hP : Ctx.ParamsOK C.P) (hB : Bnd B q qs qp) : probQROM (given seeded (guarded strong k pk qp B)) ≤
    65 / 64 * probQROM (given uniform (guarded strong k pk qp B)) + ((qs : Rat) + 1) * (260 * q * q + qs + 1) / 2 ^ (2 * C.P.lam) := by
  have l := hP.lam_ge
  have := hop (T := hasTag .H7) (q7 (C := C)) Prod.fst (fun _ _ _ _ e => by
      have := toBits_append_inj (congrArg Query.inp e); exact ⟨this.1, toBits_injective this.2⟩)
    (fun _ _ => rfl) (len := 4 * C.P.lam) (fun _ _ => by simp [q7]; omega)
    (fun (_ : Req C) (b : C.Ans) => (bits C.P.lam).bind fun r => .pure (r, b.setWidth 128)) (fun _ _ => (atMost_bits _ _).map _)
    (g := seeded) (g' := uniform) (fun H x f => by
      simp only [seeded, fromSeed, ev_bind, ev_bits, ev_pure]
      refine ((Reg.extract2 (m := 3 * C.P.lam) 0 C.P.lam C.P.lam (2 * C.P.lam) (by omega) (by omega)).comp
        (Reg.setWidth (m := C.P.M) (by unfold Params.M; omega)) fun z => f (z.1, (H (q7 z.2 x.1)).setWidth 128)).trans ?_
      rw [avg_prod, avg_comm])
    (fun H x f => by
      simp only [uniform, ev_bind, ev_bits, ev_pure]; rw [avg_comm]
      exact (Reg.setWidth (m := C.P.M) (by unfold Params.M; omega) fun iv => avg fun r => f (r, iv)).symm)
    (guard_tag (qp := qp) strong k pk (.inr rfl) (hB.1 _)) (guard_calls strong k pk hB.2.1) (t := 1 / 64) (by decide +kernel)
  rwa [card_bitVec, Rat.natCast_pow, show (1 : Rat) + 1 / 64 = 65 / 64 by decide +kernel,
    show ((1 : Rat) + 1 / (1 / 64)) * 4 = 260 by decide +kernel] at this

/-! ### The values of the games for a fixed oracle -/

section values
variable (ss : List (Session C)) (H : Fn C.P.M)

noncomputable def wv (sg : Signer C) (B : Run C d) (s : Live C) (ψ : QState d) : Rat := (worldOn strong pk sg ss B s).run H ψ b2r
noncomputable def gv (g : Req C → Prog C.O (Coin C)) (B : Run C d) (G : Guard C) (ψ : QState d) : Rat :=
  (given g (guardedOn strong k pk ss B G)).run H ψ b2r

abbrev coinBy (g : Req C → Prog C.O (Coin C)) (x : C.PreQ) (G : Guard C) : Prog C.O (C.PreSig.R x × Guard C) :=
  (coinOr k pk ss x G).lift (S := KS C) (coinsBy g)

theorem wv_query (sg x f s) (ψ : QState d) : wv strong pk ss H sg (.query x f) s ψ =
    (serve pk sg ss x s).ev H fun r => wv strong pk ss H sg (f r.1) r.2 ψ := by
  simp only [wv, worldOn, QProg.simulate, QProg.bind_assoc, QProg.run, runK_ofProg_bind]

theorem gv_query (g x f G) (ψ : QState d) : gv strong k pk ss H g (.query x f) G ψ =
    (coinBy k pk ss g x G).ev H fun r => gv strong k pk ss H g (f r.1) r.2 ψ := by
  simp only [gv, given, guardedOn, QProg.simulate, QProg.bind_assoc, QProg.lift_bind, QProg.lift_ofProg, QProg.run, runK_ofProg_bind]

theorem gv_pure (g a) {G : Guard C} (h : G.bad = false) (ψ : QState d) (sg) :
    gv strong k pk ss H g (.pure a) G ψ = wv strong pk ss H sg (.pure a) G.live ψ := by
  simp only [gv, wv, given, guardedOn, worldOn, QProg.simulate, QProg.pure_bind, h, Bool.false_eq_true, ite_false,
    QProg.lift_ofProg, up_lift]

abbrev Clashes (G : Guard C) (msg : Bits) (mu : C.Mu) : Bool := G.bad || G.seen.any fun e => e.2 == mu && e.1 != msg

theorem coinBy_sign (g msg ρ G) : coinBy k pk ss g (.sign msg ρ) G = (C.digest pk msg).bind fun mu =>
    if Clashes G msg mu then .pure (none, { G with bad := true })
    else (g (mu, ρ)).bind fun c => (through G.live (body k pk mu c.1 c.2)).bind fun σ =>
      .pure (σ, { G with live := { G.live with signed := (msg, σ) :: G.live.signed }, seen := (msg, mu) :: G.seen }) := by
  simp only [coinBy, coinOr, lift_bind, up_lift]
  refine congrArg _ (funext fun mu => ?_)
  split
  · rfl
  · simp only [lift_bind, up_lift, lift_ask (S := KS C), lift_pure, coinsBy]

theorem coinBy_other (g x G) (hx : x.isSign = false) :
    coinBy k pk ss g x G = (oracles C pk ss x G.live).bind fun r => .pure (r.1, { G with live := r.2 }) := by
  cases x <;> simp only [Ctx.PreQ.isSign, Bool.true_eq_false] at hx <;> simp only [coinBy, coinOr, lift_bind, up_lift, lift_pure]

theorem serve_other (sg x s) (hx : x.isSign = false) : serve pk sg ss x s = oracles C pk ss x s := by
  cases x <;> first | rfl | cases hx

theorem gv_bad (g) (B : Run C d) {G : Guard C} (h : G.bad = true) (ψ) : gv strong k pk ss H g B G ψ = 0 := by
  induction B generalizing G ψ with
  | pure a => simp only [gv, given, guardedOn, QProg.simulate, QProg.pure_bind, h, ite_true, QProg.lift, QProg.run, QProg.runK, b2r]; simp
  | unif n f ih => exact (avg_congr fun i => ih i h ψ).trans avg_zero
  | gate U _ f ih => exact ih h _
  | measure b f ih => exact (congr (congrArg _ (ih true h _)) (ih false h _)).trans (Rat.add_zero 0)
  | qquery x put _ f ih => exact ih h _
  | query x f ih =>
    rw [gv_query, ← ev_const H (coinBy k pk ss g x G) 0]
    refine ev_congr_on (P := fun r => r.2.bad = true) ?_ fun r hr => ih _ hr ψ
    cases hx : x.isSign
    · rw [coinBy_other _ _ _ _ _ _ hx]; exact all_bind.2 (all_of_forall (fun _ => h) _)
    · cases x <;> try cases hx
      rw [coinBy_sign]
      refine all_bind.2 (all_of_forall (fun mu => ?_) _)
      rw [ite_eq_left (by simp [Clashes, h])]; rfl

end values

/-! ### Fresh coins -/

theorem uniform_run (ps : List C.Presig) (H) (B : Run C d) {G : Guard C} (h : G.bad = false) (hc : Clean G.live) (ψ) :
    gv strong k pk (ps.map (session C true)) H uniform B G ψ ≤
      wv strong pk (ps.map (session C true)) H (lazySigner k pk false) B G.live ψ := by
  induction B generalizing G ψ with
  | pure a => rw [gv_pure _ _ _ _ _ _ _ h]; exact Rat.le_refl
  | unif n f ih => exact avg_mono fun i => ih i h hc ψ
  | gate U _ f ih => exact ih h hc _
  | measure b f ih => exact Rat.le_trans (Rat.add_le_add_right.2 (ih true h hc _)) (Rat.add_le_add_left.2 (ih false h hc _))
  | qquery x put _ f ih => exact ih h hc _
  | query x f ih =>
    rw [gv_query, wv_query]
    cases hx : x.isSign
    · rw [coinBy_other _ _ _ _ _ _ hx, serve_other _ _ _ _ _ hx, ev_bind]
      exact ev_mono_on (oracles_clean pk ps x hc) fun r hr => ih r.1 (G := { G with live := r.2 }) h hr ψ
    · cases x <;> try cases hx
      rename_i msg ρ
      simp only [coinBy_sign, serve, lazySigner, ev_bind, ev_through, ev_digest, Setup.ev_session_false, ev_pure,
        show muOf pk (seen G.live H) msg = muOf pk H msg by simp only [muOf]; rw [hc.seen H (by simp)]]
      split
      · rw [ev_pure, gv_bad _ _ _ _ _ _ _ rfl]
        exact ev_nonneg _ _ fun _ => ev_nonneg _ _ fun _ => (run_QF H _ b2r_range).nonneg _
      · simp only [uniform, body, Ctx.freshPresig, bind_eq, ev_bind, ev_through, ev_pure, ev_bits]
        exact avg_mono fun r => avg_mono fun iv => ev_mono _ _ fun p => ev_mono _ _ fun σ =>
          ih σ (G := { G with live := { G.live with signed := (msg, σ) :: G.live.signed }, seen := _ }) h hc ψ

theorem guarded_run (g H) (B : Run C d) (ψ) : (given g (guarded strong k pk qp B)).run H ψ b2r =
    (vec (C.freshPresig k pk) qp).ev H fun ps => gv strong k pk (ps.toList.map (session C true)) H g B {} ψ := by
  simp only [gv, given, guarded, QProg.lift_bind, QProg.lift_ofProg, up_lift, QProg.run, runK_ofProg_bind]

theorem world_run (sg H) (B : Run C d) (ψ) : (world strong k pk sg qp B).run H ψ b2r =
    (vec (C.freshPresig k pk) qp).ev H fun ps => wv strong pk (ps.toList.map (session C true)) H sg B {} ψ := by
  simp only [wv, world, QProg.run, runK_ofProg_bind]

theorem uniform_le_lazy (B : Run C d) :
    probQROM (given uniform (guarded strong k pk qp B)) ≤ probQROM (world strong k pk (lazySigner k pk false) qp B) :=
  probQROM_mono fun H => by
    rw [guarded_run, world_run]; exact ev_mono _ _ fun ps => uniform_run strong k pk _ H B rfl (fun _ _ => rfl) _

/-! ### Digests that meet -/

/-- Run the guarded game with the real coins, and accept as soon as two digests meet. -/
def alarm (ss : List (Session C)) : Run C d → Guard C → QProg C.O C.P.M d Bool
  | .pure _, _ => .pure false
  | .unif n f, G => .unif n fun i => alarm ss (f i) G
  | .gate U h f, G => .gate U h (alarm ss f G)
  | .measure b f, G => .measure b fun r => alarm ss (f r) G
  | .query x f, G => (QProg.ofProg (coinBy k pk ss (hashed k pk) x G)).bind fun r =>
    if r.2.bad then .pure true else alarm ss (f r.1) r.2
  | .qquery x put hk f, G => .qquery x (fun y w => put ((G.live.prog.lookup (x w)).getD y) w)
      (fun y w => ⟨(hk _ w).1, by simp only [(hk _ w).1, (hk _ w).2]⟩) (alarm ss f G)

theorem ev_hashed {s : Live C} (hc : Clean s) (H x f) : (hashed k pk x).ev (seen s H) f = (hashed k pk x).ev H f := by
  simp only [hashed, fromSeed, ask, Prog.bind, Prog.ev]
  rw [hc.seen H (x := q3 k pk x) (by simp [Single.Detach.q3]), hc.seen H (x := q7 _ _) (by simp [q7])]

theorem real_run (ps : List C.Presig) (H) (B : Run C d) {G : Guard C} (h : G.bad = false) (hc : Clean G.live) (ψ) :
    wv strong pk (ps.map (session C true)) H (realSigner k pk) B G.live ψ ≤
      gv strong k pk (ps.map (session C true)) H (hashed k pk) B G ψ + (alarm k pk (ps.map (session C true)) B G).run H ψ b2r := by
  have add : ∀ {a b c e f g : Rat}, a ≤ b + c → e ≤ f + g → a + e ≤ b + f + (c + g) := by grind
  induction B generalizing G ψ with
  | pure a =>
    rw [gv_pure _ _ _ _ _ _ _ h _ (realSigner k pk)]
    exact Rat.le_trans (by rw [Rat.add_zero]; exact Rat.le_refl) (Rat.add_le_add_left.2 ((run_QF H _ b2r_range).nonneg _))
  | unif n f ih => exact Rat.le_trans (avg_mono fun i => ih i h hc ψ) (Std.le_of_eq (avg_add ..))
  | gate U _ f ih => exact ih h hc _
  | measure b f ih => exact add (ih true h hc _) (ih false h hc _)
  | qquery x put _ f ih => exact ih h hc _
  | query x f ih =>
    rw [gv_query, wv_query, alarm, run_bind, runK_ofProg, ← ev_add]
    cases hx : x.isSign
    · rw [coinBy_other _ _ _ _ _ _ hx, serve_other _ _ _ _ _ hx, ev_bind]
      refine ev_mono_on (oracles_clean pk ps x hc) fun r hr => ?_
      simp only [ev_pure, h, Bool.false_eq_true, ite_false]
      exact ih r.1 (G := ⟨r.2, G.seen, false⟩) rfl hr ψ
    · cases x <;> try cases hx
      rename_i msg ρ
      simp only [coinBy_sign, serve, realSigner, ev_bind, ev_through, ev_digest, ev_pure, ev_sign, ev_hashed k pk hc,
        show muOf pk (seen G.live H) msg = muOf pk H msg by simp only [muOf]; rw [hc.seen H (by simp)]]
      split
      · rw [ev_pure, gv_bad _ _ _ _ _ _ _ rfl, ite_eq_left rfl, Rat.zero_add]
        exact ev_le _ _ fun _ => ev_le _ _ fun _ => Rat.le_trans ((run_QF H _ b2r_range).le _) (Std.le_of_eq (Rat.one_mul _).symm)
      · simp only [ev_bind, ev_through, ev_pure, h, Bool.false_eq_true, ite_false]
        exact ev_mono _ _ fun c => ev_mono _ _ fun σ =>
          ih σ (G := ⟨{ G.live with signed := (msg, σ) :: G.live.signed }, _, false⟩) rfl hc ψ

theorem alarm_count (ps : List C.Presig) {n j : Nat} (hn : B.AtMost (Ctx.PreQ.isRO .H20) (hasTag .H20) n)
    (hj : B.AtMost Ctx.PreQ.isSign (fun _ => false) j) (G : Guard C) :
    (alarm k pk (ps.map (session C true)) B G).AtMost (hasTag .H20) (hasTag .H20)
      (n + j + (List.range ps.length).countP (· ∉ G.live.used)) := by
  induction B generalizing n j G with
  | pure a => trivial
  | unif _ f ih => exact fun i => ih i (hn i) (hj i) G
  | gate U _ f ih => exact ih hn hj G
  | measure b f ih => exact fun r => ih r (hn r) (hj r) G
  | qquery x put _ f ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hn
    simp only [QProg.atMost_qquery, QProg.touches_false] at hj
    exact QProg.atMost_qquery.2 ⟨fun e => by have := a e; omega, (ih (j := j) b hj.2 G).mono (by
      split <;> rename_i e
      · have := a e; omega
      · omega)⟩
  | query x f ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hn
    obtain ⟨a', b'⟩ := QProg.atMost_query.1 hj
    have go : ∀ {c} U, (coinBy k pk (ps.map (session C true)) (hashed k pk) x G).AtMost (hasTag .H20) c →
        All (fun r => r.2.live.used = U) (coinBy k pk (ps.map (session C true)) (hashed k pk) x G) →
        (alarm k pk (ps.map (session C true)) (.query x f) G).AtMost (hasTag .H20) (hasTag .H20) (c + ((if x.isRO .H20 then n - 1 else n) +
          (if x.isSign then j - 1 else j) + (List.range ps.length).countP (· ∉ U))) := fun U h1 h2 =>
      Count.bind_on h1 h2 fun r e => by
        split
        · trivial
        · rw [← e]; exact ih r.1 (b _) (b' _) r.2
    cases x with
    | ro y =>
      refine (go G.live.used (by rw [coinBy_other _ _ _ _ _ _ rfl]; exact ((Count.askOver_count (hasTag .H20) _ y).map _).map _)
        (by rw [coinBy_other _ _ _ _ _ _ rfl]; exact all_bind.2 (all_bind.2 (all_of_forall (fun _ => rfl) _)))).mono ?_
      simp only [Ctx.PreQ.isRO, Ctx.PreQ.isSign, hasTag] at a ⊢
      by_cases e : y.tag = .H20 <;> simp [e] at a ⊢; omega
    | pre => exact (go (c := 0) G.live.used trivial rfl).mono (by simp [Ctx.PreQ.isRO, Ctx.PreQ.isSign])
    | sign msg ρ =>
      have := a' rfl
      refine (go (c := 1 + 0) G.live.used ?_ ?_).mono (by simp [Ctx.PreQ.isRO, Ctx.PreQ.isSign]; omega) <;> rw [coinBy_sign]
      · refine Prog.AtMost.bind (Ctx.atMost_hash ..) fun mu => ?_
        split
        · trivial
        refine Ctx.AtMost.bind0 (fun _ _ => trivial) fun c => (through_count _ (Ctx.AtMost.bind0 ?_ fun p =>
          finish_avoids p mu fun _ => rfl)).map _
        exact (preSign_count ..).mono (by simp [Count.costPre, tg])
      · refine all_bind.2 (all_of_forall (fun mu => ?_) _)
        split
        · rfl
        · exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _)
    | fin i msg =>
      rcases fin_cases pk (ps.map (session C true)) i msg G.live with e | ⟨x, hx, hu, e⟩
      · exact (go (c := 0) G.live.used (by rw [coinBy_other _ _ _ _ _ _ rfl, e]; trivial)
          (by rw [coinBy_other _ _ _ _ _ _ rfl, e]; rfl)).mono (by simp [Ctx.PreQ.isRO, Ctx.PreQ.isSign])
      have hi := Count.unused_lt hu (List.length_map (session C true) ▸ (List.getElem?_eq_some_iff.1 hx).1)
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
      refine (go (c := 1 + 0) (i :: G.live.used) ?_ ?_).mono (by simp only [Ctx.PreQ.isRO, Ctx.PreQ.isSign]; simp only [Bool.false_eq_true, ite_false]; omega) <;>
        rw [coinBy_other _ _ _ _ _ _ rfl, e]
      · exact (Prog.AtMost.bind (Ctx.atMost_hash ..) fun mu => (session_avoids true p mu fun _ => rfl).1.map _).map _
      · exact all_bind.2 (all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _))

def Logged (c : Cache C.P.M) (G : Guard C) : Prop :=
  ∀ e ∈ G.seen, ∃ a, ((⟨.H20, C.z0 pk e.1⟩ : Query), a) ∈ c ∧ a.setWidth _ = e.2

open HC in
theorem alarm_log (ss) (H) (B : Run C d) {G : Guard C} {c} (h : G.bad = false) (hc : Logged pk c G) :
    (alarm k pk ss B G).AllLog H c fun b c => b = true → C.CollT .H20 (2 * C.P.lam) c := by
  induction B generalizing G c with
  | pure a => exact nofun
  | unif _ f ih | measure _ f ih => exact fun i => ih i h hc
  | gate _ _ f ih | qquery _ _ _ f ih => exact ih h hc
  | query x f ih =>
    have key : ∀ (a : Prog C.O (C.PreSig.R x × Guard C)) c,
        AL H a c (fun r c' => if r.2.bad then C.CollT .H20 (2 * C.P.lam) c' else Logged pk c' r.2) →
        ((QProg.ofProg a).bind fun r => if r.2.bad then .pure true else alarm k pk ss (f r.1) r.2).AllLog H c
          fun b c => b = true → C.CollT .H20 (2 * C.P.lam) c := by
      intro a
      induction a with
      | pure r =>
        intro c hr
        simp only [AL, QProg.ofProg, QProg.bind] at hr ⊢
        split <;> rename_i e
        · rw [ite_eq_left e] at hr; exact fun _ => hr
        · rw [ite_eq_right e] at hr; exact ih _ (by simpa using e) hr
      | unif n k' ih' => exact fun c hc i => ih' i c (hc i)
      | query q k' ih' => exact fun c hc => ih' _ _ hc
    refine key _ c ?_
    have mono : ∀ {c'}, c ⊆ c' → Logged pk c' G := fun s e he => (hc e he).imp fun _ z => ⟨s z.1, z.2⟩
    cases hx : x.isSign
    · rw [coinBy_other _ _ _ _ _ _ hx]
      exact AL.skip _ fun r c' s => by simp only [AL, h, Bool.false_eq_true, ite_false]; exact mono s
    · cases x <;> try cases hx
      rename_i msg ρ
      rw [coinBy_sign]
      show AL H (if Clashes G msg (muOf pk H msg) then _ else _) ((⟨.H20, C.z0 pk msg⟩, H ⟨.H20, C.z0 pk msg⟩) :: c) _
      split <;> rename_i e
      · simp only [Clashes, h, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at e
        obtain ⟨y, hy, e1, e2⟩ := e
        obtain ⟨a, ha, e3⟩ := hc y hy
        exact ⟨_, List.mem_cons_of_mem _ ha, _, List.mem_cons_self, rfl, rfl,
          fun z => e2 (Ctx.z0_inj (congrArg Query.inp z)).2, e3.trans e1⟩
      · refine AL.skip _ fun _ c1 s1 => AL.skip _ fun σ c2 s2 => ?_
        simp only [AL, h, Bool.false_eq_true, ite_false]
        exact List.forall_mem_cons.2 ⟨⟨_, s2 (s1 List.mem_cons_self), rfl⟩, mono fun _ z => s2 (s1 (List.mem_cons_of_mem _ z))⟩

theorem world_le_guarded {y X N N'} (hS : NoKey.Sizes C.P y X N N') (hB : Bnd B q qs qp) (hq : q ≤ X) (hn : qp + qs ≤ 2 ^ 64) :
    probQROM (world strong k pk (realSigner k pk) qp B) ≤ probQROM (given (hashed k pk) (guarded strong k pk qp B)) +
      (41 * ((qp + qs : Nat) : Rat) + 2 * ((q : Rat) + 33) ^ 2) * (y * y) := by
  let P : QProg C.O C.P.M d Bool := (QProg.ofProg (vec (C.freshPresig k pk) qp)).bind fun ps =>
    alarm k pk (ps.toList.map (session C true)) B {}
  have room := hS.room
  have h : probQROM P ≤ _ := record (tags := [.H20]) (by decide) (NoKey.recP_digest C N' hS.h20) (r := fun _ => 9 / 8589934592 * y)
    (fun _ _ => ⟨Rat.mul_pos (by decide +kernel) hS.pos, by have := sq_pos y; clear room hB; grind⟩)
    ⟨hS.pos, Rat.le_trans (div_le_div_right' (Rat.le_of_lt (step_two_pow_pos _)) (Rat.natCast_le_natCast.2 room.2.1)) hS.out⟩
    P (fun _ => q + (qp + qs))
    (fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      refine (QProg.atMost_ofProg ((atMost_vec (Count.fresh_count .H20 k pk) qp).mono (by simp [Count.costPre, tg]))).bind0 fun ps =>
        (alarm_count k pk ps.toList (hB.1 _) hB.2.1 {}).mono ?_
      have := List.countP_le_length (p := fun j => decide (j ∉ ({} : Guard C).live.used)) (l := List.range ps.toList.length)
      simp only [List.length_range, Vector.length_toList] at this ⊢; omega)
    (by simp; omega) fun H => by
      suffices ∀ c, QProg.AllLog H P c _ from this []
      intro c; simp only [P]
      generalize vec (C.freshPresig k pk) qp = a
      induction a generalizing c with
      | pure ps => exact alarm_log k pk _ H B rfl nofun
      | unif _ _ ih => exact fun i => ih i c
      | query _ _ ih => exact ih _ _
  obtain ⟨n, w⟩ := probQROM_large P
  obtain ⟨L, -, hL, w1, w2⟩ := exists_list (world strong k pk (realSigner k pk) qp B) (given (hashed k pk) (guarded strong k pk qp B)) n
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.le_trans h ?_))
  · rw [probQROM_eq w1, probQROM_eq w2, w L hL, E0, E0, E0, ← Es_add]
    refine Es_mono fun H => ?_
    rw [world_run, guarded_run, run_bind, runK_ofProg, ← ev_add]
    exact ev_mono _ _ fun ps => real_run strong k pk _ H B (G := {}) rfl (fun _ _ => rfl) _
  · have q0 : (0 : Rat) ≤ q := Rat.natCast_nonneg
    have p0 : (0 : Rat) ≤ ((qp + qs : Nat) : Rat) := Rat.natCast_nonneg
    have a := NoKey.num_digest (τ := 11) q0 Rat.le_refl p0 (Rat.natCast_le_natCast.2 hn)
    have b := NoKey.sq_mono (a := ((q : Rat) + (qp + qs : Nat)) * (9 / 8589934592) + 1)
      (b := ((q : Rat) + (qp + qs : Nat) + 1) * (9 / 8589934592) + 1) (by clear a h w; grind) (by clear a h w; grind)
    have c := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans b a) (sq_pos y)
    simp only [lsum_cons, lsum_nil, Rat.natCast_add q]
    clear a b h w w1 w2 room; generalize ((qp + qs : Nat) : Rat) = p at *; grind

end Faest.Quantum.Sign
