import Sylvanite.Spec.Math.Leak.QPrfTell
import Sylvanite.Proof.Math.Leak.QPrfDefs
import Sylvanite.Proof.Math.Leak.KeyCalls
import Sylvanite.Proof.Math.Leak.LawsLast
import Sylvanite.Proof.Math.Quantum.PrfExtReal
import Sylvanite.Proof.Math.Quantum.PrfOuter
/-! The real servers with the leakage of the code, against those of `typK` on the told adversary. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy QPrf
open Sylvanite.Comp hiding pure

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {S : Scheme Q R Leak} {M : Model Q R} {α : Type}
  {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {ok : (∀ q, R q) → Prop}
  {cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ}

theorem calls_newKeys' (w : Srv → ℕ) (u) :
    Calls (newKeys u : M.Adv Srv (Srv.Ans Leak) _) w (w (.key none) * u) := by
  induction u with
  | zero => exact .pure ..
  | succ u ih => exact (ih.bind fun _ => (Calls.call w _).map _).mono (by rw [mul_add, mul_one])

theorem slim_thin (u) (B : M.Adv Srv (Srv.Ans Leak) α) : Calls (S.slim L X E u B) wThin 0 :=
  ((calls_newKeys' wThin u).bind (m := 0) fun m => Cost.mono_weight
    (by rintro (x | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [wThin, Srv.wFat])
    (slimRest_slim B m)).mono (by simp [wThin])

theorem slim_srvBound {cReply cAgain cVerdict u} {B : M.Adv Srv (Srv.Ans Leak) α}
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (hP : PublicCosts L E cReply cAgain cVerdict)
    (cap : ∀ ck t lens, lens.length ≠ S.nOut → (X.start ck t lens).Ends (·.2 = none))
    (h : SrvBound B qH qK qU qE qF qV qS qN) :
    SrvBound (S.slim L X E u B) (qH + (cAgain * qE + cVerdict * qV +
      (cLoad + cBlind + cReply + cAgain + cFin) * qS + cFin * qN)) u qU qE (qF + qV + S.nOut * qS) 0 0 0 := by
  have fat : ∀ w : Srv → ℕ, (∀ q, w q ≤ q.wFat) → ∀ m, Calls (S.slimRest L X E B m) w 0 := fun w hw m =>
    Cost.mono_weight (by rintro (x | q); exacts [le_rfl, hw q]) (slimRest_slim B m)
  have k : ∀ {w n}, w (.key none) = 0 → (∀ m, Calls (S.slimRest L X E B m) w n) →
      Calls (S.slim L X E u B) w n := fun e h => ((calls_newKeys' _ u).bind h).mono (by simp [e])
  have hk : ∀ u, Model.Hashes (newKeys u : M.Adv Srv (Srv.Ans Leak) _) 0 := fun u => by
    induction u with
    | zero => exact .pure ..
    | succ u ih => exact ih.bind (m := 0) fun _ => (Model.Hashes.call _).map _
  exact ⟨((hk u).bind (slimRest_hashes hC hP h)).mono (by simp),
    ((calls_newKeys' _ u).bind (fat _ (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Srv.wKey, Srv.wFat]))).mono
      (by simp [Srv.wKey]),
    k rfl (slimRest_upkeep h.upkeep), k rfl (slimRest_eval h.eval),
    k rfl (slimRest_value' cap h.value h.check h.session),
    k rfl (fat _ (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Srv.wCheck, Srv.wFat])),
    k rfl (fat _ (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Srv.wSession, Srv.wFat])),
    k rfl (fat _ (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Srv.wFinish, Srv.wFat]))⟩

/-- Two programs that follow the marked game on `A`, the second until an evaluation fails at a
permitted point. -/
theorem marked_close {ε} {A : M.Adv Srv (Srv.Ans Leak) α} (hM : M.Pointwise ok)
    (hl : ∀ H, ok H → S.LastLaws L H ∧ S.Loads H ∧ S.Consistent H)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (hZ : S.ZeroCore M L ε)
    (h : SrvBound A qH qK qU qE qF qV qS qN) {c c' : M.Prog α}
    (hc : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      (M.at H e t).run c = ((M.at H e t).run
        (serve (M := M) (S.marking X false (some S.nOut)) A ({}, []))).map Prod.fst ∧
      Lift (fun o a => ZeroL (L := L) H o.2.1.keys o.2.2 ∨ o.1 = a) 0
        ((M.at H e t).run (serve (M := M) (S.marking X false (some S.nOut)) A ({}, [])))
        ((M.at H e t).run c')) :
    Close (ε (qH + (cKey * (qK + qU) + cEval * qE + cVal * (qF + qV) +
        (cLoad + cBlind + cEval + cFin + S.nOut * cVal) * qS + (cFin + S.nOut * cVal) * qN))
        qK (qF + qV + S.nOut * qS)) (M.run c) (M.run c') := by
  refine Close.mono ?_ (hZ (alone ((fun o => S.group o.2.1.keys o.2.2) <$>
    serve (S.marking X false (some S.nOut)) A ({}, []))) _ qK (qF + qV + S.nOut * qS)
    (.alone ((cost_serve (cost_marking hC) h.hash (((((h.key.add h.upkeep).smul _).add
      (h.eval.smul _)).add ((h.value.add h.check).smul _)).add (h.session.smul _) |>.add
      (h.finish.smul _)) _).map _)))
  refine hM.close_bad fun H hH τ e t => ?_
  obtain ⟨hL, h2, h3⟩ := hl H hH
  obtain ⟨k0, l⟩ := hc H hH τ e t
  have := l.close_bad_left (u := Prod.fst) (v := id) fun _ _ => id
  rw [zero_add, PMF.map_id] at this
  refine Close.mono (k0 ▸ this) ?_
  have k : (serve (σ := Unit) (fun q => q.elim) (alone ((fun o => S.group o.2.1.keys o.2.2) <$>
      serve (S.marking X false (some S.nOut)) A ({}, [])) : M.Adv Empty Empty.elim _) () >>=
      fun x => match x with
        | (cs, _) => if cs.length ≤ qK ∧ (cs.map (·.2.length)).sum ≤ qF + qV + S.nOut * qS then
          hon (every (cs.map fun c => (!·) <$> S.undefined L c)) else pure true) =
      serve (S.marking X false (some S.nOut)) A ({}, []) >>= fun o => hon
        (if (S.group o.2.1.keys o.2.2).length ≤ qK ∧
          ((S.group o.2.1.keys o.2.2).map (·.2.length)).sum ≤ qF + qV + S.nOut * qS then
          every ((S.group o.2.1.keys o.2.2).map fun c => (!·) <$> S.undefined L c) else pure true) := by
    simp only [serve_alone, Functor.map_map, bind_map_left]
    congr 1; funext o; split <;> rfl
  refine le_trans ?_ (congrArg (fun c => Pr ((M.at H e t).run c) (· = false)) k).ge
  refine le_trans ?_ (congrArg (Pr · (· = false)) (at_run_bind_hon H e t _ _)).ge
  rw [pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with z c
  · rw [gives_of_always (z.undefined hL h2 h3)]
    simp
  · refine absurd ⟨(group_length ..).trans ?_, (group_sum ..).trans ?_⟩ c
    · simpa using serve_measure e t (fun s => s.1.keys.length) (fun q s o ho => by
        obtain ⟨⟨l, a, b⟩, -⟩ := marking_grows (n := some S.nOut) q s o ho
        simp only [a, List.length_append]; omega) h.key _ o ho
    · simpa using serve_measure e t (fun s => s.2.length) (fun q s o ho => by
        have := marks_length (S := S) q
        simp only [(marking_grows (n := some S.nOut) q s o ho).2, List.length_append]; omega)
        ((h.value.add h.check).add (h.session.smul S.nOut)) _ o ho
  all_goals exact zero_le

variable (S) in
/-- The calls of a slim adversary, on the list of keys. -/
noncomputable def onList : ∀ q : Srv, List (Option (S.SK × Bytes)) →
    Comp Q R (q.Ans Leak × List (Option (S.SK × Bytes)))
  | .key _, l => coin S.seed >>= fun s =>
      (fun o => (([o.1], o.2.map fun k => (k.2, S.ref k.1)), l ++ [o.2])) <$> S.keyGen s
  | .corrupt i, l => pure ((l.getD i none).map fun k => S.secret k.1, l)
  | .upkeep i, l => (l.getD i none).elim (pure (([], none), l)) fun k =>
      (fun r => (([r.1], r.2), l)) <$> S.upkeep k.1
  | .eval i t r, l => (l.getD i none).elim (pure (([], none), l)) fun k =>
      (fun r => (([r.1], r.2), l)) <$> S.blindEval k.1 t r
  | .value i t x, l => (l.getD i none).elim (pure (([], none), l)) fun k =>
      (fun r => (([r.1], r.2), l)) <$> S.evaluate k.1 t x
  | q, l => pure (q.idle, l)

theorem servers_onList {q} (hq : wThin q = 0) (s : S.Servers) :
    S.servers q s = (fun o => (o.1, { s with keys := o.2 })) <$> S.onList q s.keys := by
  cases q with
  | key src =>
    cases src
    swap; · cases hq
    simp only [servers, newSeed, onList, bind_map_left, _root_.map_bind, Functor.map_map]
    congr 1
  | corrupt i => simp only [servers, onList, onKey_elim]; cases s.keys.getD i none <;> rfl
  | upkeep i | eval i _ _ | value i _ _ =>
    simp only [servers, onList, onKey_elim]
    cases s.keys.getD i none
    exacts [rfl, by simp only [Option.elim, Functor.map_map]]
  | _ => cases hq

theorem onList_fresh (q l) : S.fresh.onList q l = S.onList q l := by cases q <;> rfl
theorem onList_capped (b n q l) : (S.capped X b n).onList q l = S.onList q l := by cases q <;> rfl

theorem fresh_marking {τ} {H} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)
    {A : M.Adv Srv (Srv.Ans Leak) α} (hA : Calls A wThin 0) (b n) :
    (M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers A {}) =
      ((M.at H e t).run (serve (M := M) (S.marking X b n) A ({}, []))).map Prod.fst := by
  refine (run_map' (M := M.at H e t) ..).trans (close_zero ((serve_until_idx e t (H := H)
    (h := S.fresh.servers) (h' := S.marking X b n) (fun m s s' => m = 0 ∧ s.keys = s'.1.keys)
    (fun _ => False) (by simp) (fun q m s s' h => ?_) hA ⟨rfl, rfl⟩).close fun _ _ x => x.resolve_left id))
  rw [marking, servers_onList (by omega), servers_onList (by omega), onList_fresh, onList_capped,
    Functor.map_map, h.2]
  erw [eval_map, eval_map]
  exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, by omega, rfl⟩

end Scheme

namespace Retell
open Scheme
variable {Q : Type} {R : Q → Type} {Leak Leak' σ α : Type} (ρ : Retell Q R Leak Leak') {M : Model Q R}
  (h : ∀ q : Srv, σ → Comp Q R (q.Ans Leak × σ))

/-- `step` over the oracles `h`. -/
def through : ∀ q : Srv, Keys Leak × σ → Comp Q R (q.Ans Leak' × Keys Leak × σ)
  | .key src, s => (fun r => (ρ.given r.1, s.1 ++ [r.1], r.2)) <$> h (.key src) s.2
  | .corrupt i, s => (fun r => (r.1, s.1, r.2)) <$> h (.corrupt i) s.2
  | .upkeep i, s => (fun r => ((ρ.kept s.1 i r.1.1, r.1.2), s.1, r.2)) <$> h (.upkeep i) s.2
  | .value i t x, s => ρ.looked s.1 i t x.length >>= fun γ =>
      (fun r => ((ρ.valued γ r.1.1 r.1.2.isSome, r.1.2), s.1, r.2)) <$> h (.value i t x) s.2
  | .check i t x y, s => ρ.looked s.1 i t x.length >>= fun _ =>
      (fun r => ((ρ.rest r.1.1, r.1.2), s.1, r.2)) <$> h (.check i t x y) s.2
  | .eval i t req, s => (fun r => ((ρ.rest r.1.1, r.1.2), s.1, r.2)) <$> h (.eval i t req) s.2
  | .session i t xs b, s => (fun r => ((ρ.rest r.1.1, r.1.2), s.1, r.2)) <$> h (.session i t xs b) s.2
  | .start i t xs, s => (fun r => ((ρ.rest r.1.1, r.1.2), s.1, r.2)) <$> h (.start i t xs) s.2
  | .finish j r, s => (fun r => ((ρ.rest r.1.1, r.1.2), s.1, r.2)) <$> h (.finish j r) s.2

theorem serve_tell (A : M.Adv Srv (Srv.Ans Leak') α) (k s) :
    Prod.fst <$> serve h (ρ.tell k A) s = Prod.fst <$> serve (ρ.through h) A (k, s) := by
  rw [tell, serve_map, serve_wrap_of _ _ (ρ.through h), Functor.map_map, Functor.map_map]
  intro q s
  cases q <;> simp only [step, through, srv, serve_map, serve_call, serve_bind, serve_alone, hon_map,
    hon_bind, Functor.map_map, bind_map_left, _root_.map_bind]

theorem through_servers (S : Scheme Q R Leak) {q} (hq : wThin q = 0) (k) (s : S.fresh.Servers) :
    ρ.through S.fresh.servers q (k, s) =
      (fun o => (o.1, o.2.1, { s with keys := o.2.2 })) <$> ρ.through S.onList q (k, s.keys) := by
  have := (servers_onList (S := S.fresh) hq s).trans (congrArg _ (onList_fresh ..))
  cases q <;> first | (cases hq; done) | skip
  all_goals simp only [through, this, Functor.map_map, _root_.map_bind]
  case value => exact congrArg _ (funext fun _ => Functor.map_map ..)
  all_goals exact Functor.map_map ..

end Retell

namespace QPrfL
open Scheme Leak Setting Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {H : ∀ q, TR C N q}

theorem key_evalK {seed g k} (hg : (Leak.keyGen L seed).eval (fun q => H (.inr q)) = PMF.pure (g, k)) :
    ((typK L T).keyGen (encD seed)).eval H = k.elim (PMF.pure (code g [], none)) fun k =>
      ((loadShown k.2.pk).eval (ind H)).map fun ld => (code g ld, some
        ((k.2, C.encSk seed k.1 (H (.inr (.inr (.kid2 k.2.π)))) k.2.kid), T.W.pk (k.2.pk, k.2.π))) := by
  show Comp.eval H (match partialInv encD (encD seed) with | none => _ | some s => _) = _
  rw [partialInv_left encD_injective]
  refine (eval_right ..).trans ((eval_bind ..).trans ?_)
  erw [eval_bind, hg, PMF.pure_bind]
  rcases k with _ | ⟨a, k⟩
  · exact PMF.pure_bind ..
  · erw [eval_map, eval_zlift, PMF.bind_map]; rfl

theorem upkeep_gives {seed g ld a sk d}
    (hg : (Leak.keyGen L seed).eval (fun q => H (.inr q)) = PMF.pure (g, some (a, sk)))
    (hl : (loadShown sk.pk).eval (ind H) = PMF.pure ld) :
    Gives H ((T.SL L).upkeep (sk, C.encSk seed a d sk.kid))
      ((retell T.W).upkeep (code g ld), some (T.W.pk (sk.pk, sk.π))) := by
  have e : (Leak.upkeep L sk (C.encSk seed a d sk.kid)).eval (fun q => H (.inr q)) =
      PMF.pure (g.1, ld ++ g.2 ++ loadEk P) := by
    have e : ((C.encSk seed a d sk.kid).drop 2).take num(digestBytes) = encD seed := by
      simp [Consts.encSk, Consts.header, length_encD]
    unfold Leak.upkeep
    rw [eval_bind, eval_zlift, e, partialInv_left encD_injective]
    erw [hl, PMF.pure_bind, eval_bind, hg, PMF.pure_bind]; rfl
  simp only [retell, decode_code]
  exact gives_map _ (gives_liftR e)

theorem key_code (g ld) : (retell T.W).key (code g ld) = (g.1, g.2 ++ ld) := by
  simp only [retell, decode_code]

variable (L T H) in
/-- What the adversary was told of a key. -/
def Knows (r : Given ℕ) (k : Option ((T.SL L).SK × Bytes)) : Prop :=
  r.2 = k.map (fun k => (k.2, (T.SL L).ref k.1)) ∧ ∀ a, k = some a → (T.SL L).Honest H a.1 a.2 ∧
    ∃ n, r.1 = [n] ∧ Gives H ((T.SL L).upkeep a.1)
      ((retell T.W).upkeep n, some (T.W.pk (a.1.1.pk, a.1.1.π)))

variable (L T H) in
def KnowsAll (m : List (Given ℕ)) (l : List (Option ((T.SL L).SK × Bytes))) : Prop :=
  m.length = l.length ∧ ∀ i, Knows L T H (m.getD i ([], none)) (l.getD i none)

theorem KnowsAll.push {m l r k} (h : KnowsAll L T H m l) (hk : Knows L T H r k) :
    KnowsAll L T H (m ++ [r]) (l ++ [k]) := ⟨by simp [h.1], fun i => by
  rcases lt_trichotomy i l.length with c | rfl | c
  · rw [List.getD_append _ _ _ _ c, List.getD_append _ _ _ _ (h.1 ▸ c)]; exact h.2 i
  · rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ h.1.le, h.1, Nat.sub_self]
    exact hk
  · rw [List.getD_eq_default _ _ (by simp [h.1]; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨rfl, by simp⟩⟩

theorem value_tagged (kid t n) {b} (h : (T.tagged H kid t n [[0], [0]]).2 = b) :
    (retell T.W).value (T.tagged H kid t n []) b = (T.tagged H kid t n [[0], [0]]).1 := by
  subst h
  unfold Setting.tagged
  cases partialInv T.W.tag t with
  | none => rfl
  | some t' => simp only [retell]; split_ifs <;> simp_all

theorem tell_step (hH : T.Ok H) (hd : ∀ s, (Leak.keyGen L s).Det) {q} (hq : wThin q = 0) {m l}
    (h : KnowsAll L T H m l) (tr) :
    Lift (fun o o' => ZeroL (L := T.LL L) H o.2 ((T.SL L).marks q ++ tr) ∨
        (o.1 = o'.1 ∧ o.2 = o'.2.2 ∧ KnowsAll L T H o'.2.1 o.2)) 0
      (((T.SL L).onList q l).eval H)
      (((retell T.W).through (typK L T).onList q (m, l)).eval H) := by
  cases q with
  | key src =>
    simp only [onList, Retell.through, eval_map, eval_bind, eval_coin, PMF.map_bind, PMF.map_comp]
    refine Lift.bind_same _ fun s hs => ?_
    obtain ⟨seed, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    obtain ⟨⟨g, k⟩, hg⟩ := (hd seed).eval_pure (H := fun q => H (.inr q))
    have e := key_evalL (W := T.W) (Good := T.Good) hg
    have e' := key_evalK (T := T) hg
    rcases k with _ | ⟨a, sk⟩
    · refine (congr (congrArg _ ((congrArg _ e).trans (PMF.pure_map ..)))
        ((congrArg _ e').trans (PMF.pure_map ..))).mpr ?_
      exact Lift.pure (.inr ⟨Prod.ext (congrArg ([·]) ((key_code (T := T) g []).trans
        (by simp)).symm) rfl, rfl, h.push ⟨rfl, by simp⟩⟩)
    obtain ⟨ld, hl⟩ := (det_loadShown (N := N) sk.pk).eval_pure (H := ind H)
    replace e := e.trans ((congrArg (PMF.map _) hl).trans (PMF.pure_map ..))
    replace e' := e'.trans ((congrArg (PMF.map _) hl).trans (PMF.pure_map ..))
    refine (congr (congrArg _ ((congrArg _ e).trans (PMF.pure_map ..)))
      ((congrArg _ e').trans (PMF.pure_map ..))).mpr ?_
    refine Lift.pure (.inr ⟨Prod.ext (congrArg ([·]) (key_code (T := T) g ld).symm) rfl, rfl,
      h.push ⟨rfl, ?_⟩⟩)
    rintro _ ⟨⟩
    exact ⟨⟨_, hs, _, Gives.may e⟩, _, rfl, upkeep_gives hg hl⟩
  | corrupt i => exact Lift.pure (.inr ⟨rfl, rfl, h⟩)
  | upkeep i =>
    simp only [onList, Retell.through]
    have k := h.2 i
    rcases hk : l.getD i none with _ | a <;> erw [hk]
    · exact Lift.pure (.inr ⟨by simp [Retell.kept], rfl, h⟩)
    obtain ⟨-, n, e, g⟩ := k.2 a hk
    simp only [Option.elim]
    refine (congrArg (Lift _ _ · _) (gives_map _ g)).mpr ?_
    refine Lift.pure (b := (((retell T.W).kept m i [0], _), m, l)) (Or.inr ⟨?_, rfl, h⟩)
    simp only [Retell.kept, e]; rfl
  | eval i t r =>
    simp only [onList, Retell.through]
    rcases hk : l.getD i none with _ | a <;> erw [hk]
    · exact Lift.pure (.inr ⟨rfl, rfl, h⟩)
    show Lift _ _ (Comp.eval H (_ <$> liftR (_ <$> _))) (Comp.eval H (_ <$> _ <$> liftR (_ <$> _)))
    simp only [eval_map, eval_zf, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, rfl, h⟩
  | value i t x =>
    simp only [onList, Retell.through, Retell.looked]
    have k := h.2 i
    rw [k.1]
    rcases hk : l.getD i none with _ | a <;> erw [hk]
    · exact Lift.pure (.inr ⟨rfl, rfl, h⟩)
    obtain ⟨o, g1, -, l₁, l₂, ok, g2, g3, g4, g5, -⟩ := (lastLaws_leak (L := L) hH).point a.1 t x
    have t₀ := afterTag_gives (T := T) (H := H) a.1.1.kid t x.length []
    have t₁ := eq_of_pure (g3.symm.trans (afterTag_gives a.1.1.kid t x.length _))
    obtain ⟨_, v, -⟩ := evaluate_leak (L := L) (H := H) a.1 t x
    have v₁ := (Prod.mk.inj (eq_of_pure (g2.symm.trans v))).2
    have v₀ : Gives H ((typK L T).evaluate a.1 t x) _ := evaluate₀ (T := T) (H := H) a.1 t x
    simp only [Option.elim, Option.map, eval_bind, eval_map, show Comp.eval H _ = _ from g2,
      PMF.pure_map]
    erw [t₀, PMF.pure_map, PMF.pure_bind, v₀, PMF.pure_map, PMF.pure_map]
    refine Lift.pure ?_
    by_cases c : ok = o.isSome
    · refine .inr ⟨Prod.ext ?_ v₁, rfl, h⟩
      have := value_tagged (T := T) (H := H) a.1.1.kid t x.length (b := (T.valOf H a.1.1 t x).isSome)
        (by rw [← t₁, ← v₁, Option.isSome_map]; exact c)
      exact congrArg ([·]) (((g5 c).symm.trans (congrArg Prod.fst t₁)).trans this.symm)
    · obtain ⟨rfl, rfl⟩ : o = none ∧ ok = true := by cases o <;> cases ok <;> simp_all
      exact .inl ⟨(i, t, x), by simp [marks], a, hk, (k.2 a hk).1, ⟨_, g3⟩, g1⟩
  | _ => cases hq

variable {M : Model (TQ C N) (TR C N)} {α : Type} {ε : ℕ → ℕ → ℕ → ℝ≥0∞}
  {cKey cLoad cBlind cEval cFin cVal qH u qU qE qF : ℕ}

/-- **The told adversary in the real world.** -/
theorem real_tell (hM : M.Pointwise T.Ok) (hL : L.Ok) (hd : ∀ s, (Leak.keyGen L s).Det) (hn : T.Lens)
    (hC : (T.SL L).Costs (T.XL L) cKey cLoad cBlind cEval cFin cVal)
    (hZ : (T.SL L).ZeroCore M (T.LL L) ε) {D : M.Adv Srv (Srv.Ans Shown) α} (hD : Calls D wThin 0)
    (b : SrvBound D qH u qU qE qF 0 0 0) :
    Close (ε (qH + (cKey * (u + qU) + cEval * qE + cVal * qF)) u qF) ((T.SL L).fresh.real D)
      ((typK L T).fresh.real ((retell T.W).tell [] D)) := by
  have := marked_close (X := T.XL L) (c := Prod.fst <$> serve (T.SL L).fresh.servers D {})
    (c' := Prod.fst <$> serve ((retell T.W).through (typK L T).fresh.servers) D ([], {})) hM
    (fun H hH => ⟨lastLaws_leak hH, fun sk pk ⟨s, _, l, h⟩ =>
      let ⟨l', g⟩ := loads (T.plain_leak hL) hn h; ⟨l', _, g, rfl⟩, consistent (T.plain_leak hL) hn⟩)
    hC hZ b fun H hH τ e t => ⟨fresh_marking e t hD .., ?_⟩
  · rw [Scheme.real, Scheme.real, Retell.serve_tell]
    simpa only [mul_zero, add_zero] using this
  refine (run_map' (M := M.at H e t) ..).symm ▸ Lift.map_right ?_
  refine serve_until_idx e t (H := H) (h := (T.SL L).marking (T.XL L) false _)
    (h' := (retell T.W).through (typK L T).fresh.servers)
    (fun m s s' => m = 0 ∧ s.1.keys = s'.2.keys ∧ KnowsAll L T H s'.1 s.1.keys)
    (fun s => ZeroL (L := T.LL L) H s.1.keys s.2) (fun q s z o ho => ?_) (fun q m s s' h => ?_) hD
    ⟨rfl, rfl, rfl, fun _ => ⟨rfl, by simp⟩⟩
  · obtain ⟨⟨l, a, -⟩, b⟩ := marking_grows q s o ho
    exact z.mono ⟨l, a.symm⟩ (b ▸ List.subset_append_right ..)
  have hq : wThin q = 0 := by omega
  have r := (retell T.W).through_servers (typK L T) hq s'.1 s'.2
  erw [r]
  rw [marking, servers_onList hq, onList_capped, Functor.map_map, ← h.2.1]
  erw [eval_map, eval_map]
  exact Lift.map_iff ((tell_step hH hd hq h.2.2 s.2).mono (fun o o' x =>
    x.imp id fun y => ⟨y.1, by omega, y.2.1, y.2.2⟩) le_rfl)

end QPrfL
end Sylvanite.Final
