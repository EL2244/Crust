import Faest.Proof.IdealForgeBase
import Faest.Proof.SimBadQuiet
import Faest.Proof.TreeMu
/-! The tree distinguishers and the adversary for A3, as programs that call the cipher. -/
namespace Faest.Ideal.Forge
open Prog hiding pure bind
open Ctx Calls SimBad

variable {C : Ctx} (E : C.Ciph)

/-- `treeBody` after the two hashes, for given leaves and streams. -/
def treeTail (C : Ctx) (k : C.Key) (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (o : TreeOut C) (iv : Block)
    (x : Rows C × List (List C.Stream)) : Prog C.O (Transcript C) := do
  let com ← C.hashComs (C.openedComs δ o.coms x.1)
  let R := x.2.zipIdx.map fun (l, i) => l.set (C.idx δ i) (o.hid.getD i 0)
  let pre := C.signerPre R o.uhi
  let known := (C.labels pre.Y).zipIdx.map fun (l, e) =>
    if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h ← C.h5 iv le.2 le.1
      let ζ ← bits 10
      pure (if (C.gamma δ).getLsbD le.2 then (ζ, h) else (h, ζ))) known.zipIdx
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V pre.ubar vbar ch2
  pure { ivpre := o.ivpre, iv := iv, com := com, c := pre.c
         cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
         ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar, vt := C.voleHash ch1 V vbar
         d := w ^^^ pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
         coms := o.coms, nodes := o.nodes, labels := known }

def ivUh (C : Ctx) (ivpre : Block) (mu : C.Mu) : Prog C.O (Block × BitVec (3 * C.P.lam)) :=
  (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv => (C.uhash iv).bind fun uh => .pure (iv, uh)

def opening (δ : C.Chal) (o : TreeOut C) (x : Block × BitVec (3 * C.P.lam)) : Rows C × List (List C.Stream) :=
  let lv := (C.withE E).leaves x.2 x.1 ((C.withE E).openedKeys x.1 δ o.nodes)
  (lv, (C.withE E).streams x.1 lv)

/-- Forget the node keys and cut the strings. -/
def cut (x : C.Opened) : Rows C × List (List C.Stream) := (x.2.1, x.2.2.map (·.map (·.setWidth _)))

theorem prg_cut (C : Ctx) (k iv t m) : (C.prg k iv t (128 * nblk m)).setWidth m = C.prg k iv t m := by
  have e : (128 * nblk m + 127) / 128 = (m + 127) / 128 := by unfold nblk; omega
  simp only [prg, joinBlocks, e]
  exact BitVec.setWidth_ofNat_of_le (si_nblk m) _

theorem cut_eq (keys iv) (lv : Rows C) :
    cut (keys, lv, lv.zipIdx.map fun (l, i) => l.map fun sc => (C.withE E).prg sc.1 iv (i + 2 ^ 31) _) =
      (lv, (C.withE E).streams iv lv) := by
  simp only [cut, streams, stream, List.map_map, Function.comp_def]
  exact congrArg _ (List.map_congr_left fun _ _ => List.map_congr_left fun _ _ => prg_cut (C.withE E) ..)

theorem treeBody_maps (k pk mu δ c1 c2 o) : Maps (tr' E)
    ((ivUh C o.ivpre mu).bind fun x => treeTail C k pk δ c1 c2 o x.1 (opening E δ o x))
    ((C.withE E).treeBody k pk mu δ c1 c2 (out' E o)) := by
  simp only [ivUh, treeTail, treeBody, bind_eq, pure_eq, bind_assoc', pure_bind']
  exact Maps.same _ fun _ => Maps.same _ fun _ => Maps.same _ fun _ => Maps.same _ fun _ => rfl

abbrev OpenC (C : Ctx) := C.OpenSig.cipher C.P.lam 128
def roO (q : Query) : Prog (OpenC C) C.Ans := ask (S := OpenC C) (.inl (.ro q))

def treeBodyO (k : C.Key) (pk : PK C.P) : Body C (OpenC C) := fun mu δ c1 c2 st =>
  (ask (S := OpenC C) (.inl (.tree mu δ))).bind fun o =>
    C.run roO ((ivUh C o.1.ivpre mu).bind fun x => treeTail C k pk δ c1 c2 o.1 x.1 (cut o.2)) st

def treeO (fresh : Bool) (F : Forger0 C) : C.Adv C.OpenSig Bool :=
  C.keyGen.bind fun kp => (simRunO C roO cipAsk kp.2 (treeBodyO kp.1 kp.2) F).bind fun r =>
    .pure ((r.1.2.2 && (!fresh || !r.2.signed.contains r.1.1)) || r.2.bad
      || (C.candidates r.2.log (r.2.recs.map (·.masks))).contains kp.1)

/-! ### Equal runs under an invariant -/

theorem wp_simulate_inv {m : Nat} {S : Sig} {α σ : Type} {h₁ h₂ : Handler S (RO m) σ} {I : σ → Prop}
    (hI : ∀ q s, I s → All (fun r => I r.2) (h₁ q s))
    (he : ∀ q s c f, I s → wp (h₁ q s) c f = wp (h₂ q s) c f) (A : Prog S α) {s} (hs : I s) (c f) :
    wp (A.simulate h₁ s) c f = wp (A.simulate h₂ s) c f := by
  induction A generalizing s c with
  | pure a => rfl
  | unif n k ih =>
    simp only [simulate_unif, wp_unif]; exact avg_congr fun i => ih i hs c
  | query q k ih =>
    simp only [simulate_query, wp_bind]
    rw [← he q s c _ hs]
    exact wp_congr_on ((hI q s hs).simulate _ _) fun r hr => ih _ hr _

theorem all_run_prog {S : Sig} {ro : Query → Prog S C.Ans} {α : Type} (p : Prog C.O α) (st : St C) :
    All (fun r => r.2.prog = st.prog) (C.run ro p st) :=
  all_simulate (S := C.O) (h := C.logged ro) (I := fun s : St C => s.prog = st.prog) (fun q s hs => by
    unfold logged; split
    · exact hs
    · exact all_bind.2 (all_of_forall (fun _ => hs) _)) p rfl

theorem simSign_loud {S : Sig} {ro : Query → Prog S C.Ans} {pk} {b : Body C S}
    (hb : ∀ mu δ c1 c2 st, All (fun r => r.2.prog = st.prog) (b mu δ c1 c2 st)) (msg rho) {st} (h : ProgLoud st) :
    All (fun r => ProgLoud r.2) (C.simSign ro pk b msg rho st) := by
  simp only [simSign, bind_eq, pure_eq]
  refine (all_run_prog _ st).bind fun r hr => ?_
  have h1 : ∀ e ∈ r.2.prog, loud e.1 = true := hr ▸ h
  split
  · exact h1
  · refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ =>
      all_bind.2 (all_of_forall (fun _ => ?_) _)) _)) _)
    refine (hb ..).bind fun t ht => ?_
    intro e he
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | rfl | ⟨_, _, rfl⟩ | he
    · rfl
    · rfl
    · rfl
    · exact h1 e (ht ▸ he)

theorem wp_simSign_congr {pk} {b b' : Body C C.O}
    (e : ∀ mu δ c1 c2 st c f, ProgLoud st → wp (b mu δ c1 c2 st) c f = wp (b' mu δ c1 c2 st) c f) (msg rho) {st}
    (h : ProgLoud st) (c f) :
    wp (C.simSign (ask (S := C.O)) pk b msg rho st) c f = wp (C.simSign (ask (S := C.O)) pk b' msg rho st) c f := by
  simp only [simSign, bind_eq, pure_eq, wp_bind]
  refine wp_congr_on ((all_run_prog _ st).simulate _ _) fun r hr => ?_
  have h1 : ∀ e ∈ r.1.2.prog, loud e.1 = true := hr ▸ h
  split
  · rfl
  · simp only [wp_bind]
    refine congrArg (wp _ _) (funext fun _ => congrArg (wp _ _) (funext fun _ => congrArg (wp _ _) (funext fun _ => ?_)))
    exact e _ _ _ _ _ _ _ h1

theorem noCoin_ivUh (p mu) : NoCoin (ivUh C p mu) := by
  refine (noCoin_hash' _ _ _).bind fun iv => NoCoin.bind ?_ fun _ => trivial
  unfold uhash; split; trivial; exact noCoin_hash' _ _ _

theorem quiet_ivUh (p mu) : Quiet (ivUh C p mu) :=
  AtMost.bind0 (SimBad.atMost_hash ..) fun iv => AtMost.map (by unfold uhash; split; trivial; exact SimBad.atMost_hash ..) _

/-- A coin-free program that reads no programmed point returns what it returned before. -/
theorem run_known {α : Type} {p : Prog C.O α} (hp : Quiet p) {st : St C} (h : ProgLoud st) {c a} (he : evalIn c p = some a) :
    All (fun r => r.1.1 = a) (run (C.run (ask (S := C.O)) p st) c) := by
  induction p generalizing st with
  | pure b => exact Option.some.inj he
  | unif n k ih => cases he
  | query q k ih =>
    obtain ⟨hq, hk⟩ := quiet_query hp
    rw [run_query, logged_quiet h hq, all_run_bind, all_run_bind]
    unfold evalIn at he
    refine all_run_ask (fun b hb => ?_) (fun hn _ => ?_)
    · rw [hb] at he; exact ih b (hk b) (st := { st with log := q :: st.log }) h he
    · rw [hn] at he; cases he

theorem wp_twice {α β : Type} {p : Prog C.O α} (hn : NoCoin p) (hp : Quiet p) {st : St C} (h : ProgLoud st)
    (k : α → α → Prog C.O β) (c f) :
    wp p c (fun r => wp (C.run (ask (S := C.O)) (p.bind (k r.1)) st) r.2 f) =
      wp (C.run (ask (S := C.O)) (p.bind fun x => k x x) st) c f := by
  have e : wp p c (fun r => wp (C.run (ask (S := C.O)) (p.bind (k r.1)) st) r.2 f) =
      wp p c (fun r => wp (C.run (ask (S := C.O)) (p.bind fun x => k x x) st) r.2 f) := by
    refine wp_congr_on (run_evalIn hn c) fun r hr => ?_
    unfold Ctx.run; simp only [simulate_bind, wp_bind]
    exact wp_congr_on (run_known hp h hr) fun x hx => by rw [hx]
  rw [e]
  generalize (fun x => k x x) = k'
  clear e k
  -- the first run only fills the cache with what the second one asks
  suffices ∀ (G : α × St C → Cache C.P.M → Rat), wp p c (fun r => wp (C.run (ask (S := C.O)) p st) r.2 fun x => G x.1 x.2) =
      wp (C.run (ask (S := C.O)) p st) c fun x => G x.1 x.2 by
    unfold Ctx.run at *; simp only [simulate_bind, wp_bind]
    exact this fun x c => wp (simulate (S := C.O) (C.logged (ask (S := C.O))) (k' x.1) x.2) c f
  intro G
  have hq : ∃ u : Prog C.O (α × St C), C.run (ask (S := C.O)) p st = u ∧ NoCoin u ∧
      p = u.bind fun x => .pure x.1 := by
    refine ⟨_, rfl, ?_⟩
    clear G k' f c
    induction p generalizing st with
    | pure b => exact ⟨trivial, rfl⟩
    | unif n k ih => cases hn
    | query q k ih =>
      obtain ⟨hq, hk⟩ := quiet_query hp
      rw [run_query, logged_quiet h hq]
      have := fun a => ih a (hn a) (hk a) (st := { st with log := q :: st.log }) h
      exact ⟨fun a => (this a).1, congrArg (Prog.query q) (funext fun a => (this a).2)⟩
  obtain ⟨u, hu, hc, hp'⟩ := hq
  rw [hu, hp', wp_bind]
  exact wp_again hc c fun _ x => G x.1 x.2

/-- The oracle `O` for `C` and `O'` for the scheme over `E` give the same answers. -/
structure Same (O : (q : TreeQ C) → Prog C.O (C.TreeSig.R q))
    (O' : (q : TreeQ (C.withE E)) → Prog C.O ((C.withE E).TreeSig.R q)) : Prop where
  ro : ∀ q, O (.ro q) = ask (S := C.O) q
  ro' : ∀ q, O' (.ro q) = ask (S := C.O) q
  tree : ∀ mu δ, Maps (out' E) (O (.tree mu δ)) (O' (.tree mu δ))

theorem same_real : Same E (C.treeRealE E) (C.withE E).treeReal :=
  ⟨fun _ => rfl, fun _ => rfl, fun mu δ => by
    simp only [treeRealE, Maps, bind_assoc', pure_bind']; exact (bind_pure' _).symm⟩

theorem same_ideal : Same E C.treeIdeal (C.withE E).treeIdeal :=
  ⟨fun _ => rfl, fun _ => rfl, fun mu δ => by
    simp only [treeIdeal, bind_eq, pure_eq]
    exact Maps.same _ fun _ => Maps.same _ fun _ => Maps.same _ fun _ => Maps.same _ fun _ => Maps.same _ fun _ => rfl⟩

def treeGen (C : Ctx) (fresh : Bool) (A : C.Forger) : Prog C.TreeSig Bool :=
  C.keyGen.bind fun kp => (C.simRun (fun q => ask (S := C.TreeSig) (.ro q)) kp.2 (fun mu δ ch1 ch2 st =>
    (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
      C.run (fun q => ask (S := C.TreeSig) (.ro q)) (C.treeBody kp.1 kp.2 mu δ ch1 ch2 o) st) A).bind fun r =>
    .pure ((r.1.2.2 && (!fresh || !r.2.signed.contains r.1.1)) || r.2.bad
      || (C.candidates r.2.log (r.2.recs.map (·.masks))).contains kp.1)

theorem treeGen_true (A : C.Forger) : treeGen C true A = C.treeAdv A := rfl
theorem treeGen_false (A : C.Forger) : treeGen C false (C.guard A) = C.sufTreeAdv A := by
  simp only [treeGen, sufTreeAdv, bind_eq, pure_eq, Bool.not_false, Bool.true_or, Bool.and_true]

theorem treeO_eq {O O'} (h : Same E O O') (fresh F) :
    probROM (((treeO fresh F).given E).lift (C.opened O E)) = probROM ((treeGen _ fresh (atE E F)).lift O') := by
  have r1 : (fun q => (roO (C := C) q).lift (both (C.opened O E) fun c => .pure (E.answer c))) = ask (S := C.O) :=
    funext fun q => (lift_ask (S := OpenC C) _ _).trans (h.ro q)
  have r2 : (fun q => (ask (S := (C.withE E).TreeSig) (.ro q)).lift O') = ask (S := C.O) :=
    funext fun q => (lift_ask (S := (C.withE E).TreeSig) _ _).trans (h.ro' q)
  let mid (k : C.Key) (pk : PK C.P) : Body C C.O := fun mu δ c1 c2 st => (O (.tree mu δ)).bind fun o =>
    C.run (ask (S := C.O)) ((ivUh C o.ivpre mu).bind fun x => treeTail C k pk δ c1 c2 o x.1 (opening E δ o x)) st
  rw [given_lift, treeO, treeGen]
  simp only [lift_bind, keyGen_lift, lift_pure, simRun_lift, run_lift, r2, probROM_eq, wp_bind]
  congr 1; funext kp
  rw [simRunO_lift E _ _ _ _ _ _ fun _ => rfl, r1,
    simRunE_maps E (ask (S := C.O)) kp.1.2 F (b := mid kp.1.1 kp.1.2) fun mu δ c1 c2 s => by
      rw [lift_ask]; exact (h.tree mu δ).bind fun o => run_maps E _ (treeBody_maps E ..) s]
  simp only [wp_bind, wp_pure, simRunE, st', candidates_eq]
  refine Eq.symm (wp_simulate_inv (I := ProgLoud) (fun q s hs => ?_) (fun q s c f hs => ?_) _ (by intro _ h; cases h) _ _)
  · cases q with
    | ro q =>
      have x := all_run_prog (ro := ask (S := C.O)) (ask (S := C.O) q) s
      rw [Ctx.run, simulate_ask (S := C.O)] at x
      exact x.mono fun r hr => by unfold ProgLoud; rwa [hr]
    | sign m r =>
      rw [simOracles]
      exact simSign_loud (b := mid kp.1.1 kp.1.2)
        (fun _ _ _ _ _ => all_bind.2 (all_of_forall (fun _ => all_run_prog _ _) _)) m r hs
  · cases q with
    | ro q => rfl
    | sign m r =>
      rw [simOracles, simOracles]
      apply wp_simSign_congr _ m r hs c f
      intro mu δ c1 c2 st c f hst
      simp only [mid, treeBodyO, lift_bind, run_lift, r1, wp_bind]
      rw [lift_ask]
      simp only [both, opened, bind_eq, pure_eq, wp_bind, wp_pure, cut_eq]
      congr 1; funext o
      rw [← wp_twice (noCoin_ivUh _ _) (quiet_ivUh _ _) hst
        (fun y x => treeTail C kp.1.1 kp.1.2 δ c1 c2 o.1 x.1 (opening E δ o.1 y))]
      simp only [ivUh, wp_bind, wp_pure]; rfl

section counts
variable (hP : ParamsOK C.P) {F : Forger0 C} {qs t : Nat} (hF : Bounded0 F qs t) (fresh : Bool)

theorem run_zero {S : Sig} {p' : S.Q → Bool} {ro : Query → Prog S C.Ans} (hro : ∀ q, AtMost p' (ro q) 0) {α : Type}
    (p : Prog C.O α) (st) : AtMost p' (C.run ro p st) 0 :=
  atMost_run (P := fun _ => false) hro (atMost_false p 0) st

include hP hF in
theorem treeO_calls : (treeO fresh F).Calls (t + C.W) := by
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map ?_ _
  have hro : ∀ q, AtMost (S := OpenC C) Sum.isRight (roO q) 0 := fun _ => atMost_ask (S := OpenC C) _
  simpa using atMost_simRunO hP hro (a := 0) (b := 1) (fun _ => atMost_ask (S := OpenC C) _) (body := treeBodyO kp.1 kp.2)
    (fun _ _ _ _ _ => AtMost.bind0 (atMost_ask (S := OpenC C) _) fun _ => run_zero hro _ _) (hF kp.2).1 (hF kp.2).2

include hP hF in
theorem treeO_trees : (treeO fresh F).Asks C.isTree qs := by
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map ?_ _
  have hro : ∀ q, AtMost (S := OpenC C) (Sum.elim C.isTree fun _ => false) (roO q) 0 := fun _ => atMost_ask (S := OpenC C) _
  simpa using atMost_simRunO hP hro (a := 1) (b := 0) (fun _ => atMost_ask (S := OpenC C) _) (body := treeBodyO kp.1 kp.2)
    (fun _ _ _ _ _ => (atMost_ask (S := OpenC C) _).bind (m := 0) fun _ => run_zero hro _ _) (hF kp.2).1 (hF kp.2).2

include hP in
theorem treeO_narrow (h0 : C.admissible 0 = true) : (treeO fresh F).Asks C.isWideTree 0 := by
  have hro : ∀ q, AtMost (S := OpenC C) (Sum.elim C.isWideTree fun _ => false) (roO q) 0 :=
    fun _ => atMost_ask (S := OpenC C) _
  have hc : ∀ q, AtMost (S := OpenC C) (Sum.elim C.isWideTree fun _ => false) (cipAsk q) 0 :=
    fun _ => atMost_ask (S := OpenC C) _
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map (AtMost.bind0 (atMost_ext0 (S := C.AdvSig) (fun q s => ?_) hc _ _)
    fun _ => AtMost.map (atMost_ext0 (S := C.O) (fun q s => atMost_logged (P := fun _ => false) hro q s) hc _ _) _) _
  cases q with
  | ro q => exact atMost_logged (P := fun _ => false) hro q s
  | sign m rho =>
    unfold simOracles simSign
    simp only [bind_eq, pure_eq]
    refine AtMost.bind0 (run_zero hro _ _) fun r => ?_
    split
    · trivial
    · refine AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
        AtMost.bind0 (atMost_sampleUntil _) fun a3 => AtMost.map (AtMost.bind0 ?_ fun _ => run_zero hro _ _) _
      refine (atMost_ask (S := OpenC C) _).mono ?_
      rw [ite_eq_right]; · exact Nat.le_refl _
      simp only [Sum.elim_inl, isWideTree, decide_eq_true_eq, Nat.not_lt]
      split
      · next h => exact ((admissible_iff hP _).1 h).2
      · simpa using ((admissible_iff hP _).1 h0).2
end counts

/-! ### A3 -/

abbrev OC (C : Ctx) := C.O.cipher C.P.lam 128
def roC (q : Query) : Prog (OC C) C.Ans := ask (S := OC C) (.inl q)

def injOut (σ : Signature C.P) (ok : Bool) (mu : C.Mu) (lv : Rows C) : BitVec 128 × C.Mu × List (Nat × C.Com) :=
  (σ.ivpre, mu, if ok then lv.zipIdx.flatMap fun (l, i) =>
    (l.eraseIdx (C.idx (σ.ch3.setWidth _) i)).map fun sc => (i, sc.2) else [])

def injO (F : Forger0 C) : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com)) :=
  C.keyGen.bind fun kp =>
    (simRunO C roC cipAsk kp.2 (fun mu δ c1 c2 => runO C roC cipAsk (simBodyO C kp.2 mu δ c1 c2)) F).bind fun r =>
      (reopenO C kp.2 r.1.1 r.1.2.1).bind fun o => .pure (injOut r.1.2.1 r.1.2.2 o.1 o.2.2)

theorem given_injO (F) : (injO F).given E = (C.withE E).injAdv (atE E F) := by
  have r1 : (fun q => (roC (C := C) q).lift (both (S := C.O) ask fun c => .pure (E.answer c))) = ask (S := C.O) :=
    funext fun q => lift_ask (S := OC C) _ _
  simp only [injO, injAdv, simGame, bind_eq, pure_eq, given_bind, given_reopenO, given_pure]
  rw [given_eq, keyGen_lift]; congr 1; funext kp
  rw [given_eq, simRunO_lift E _ _ _ _ _ _ fun _ => rfl, r1,
    simRunE_maps E (ask (S := C.O)) kp.2 F (b := fun mu δ c1 c2 st => (runO C roC cipAsk (simBodyO C kp.2 mu δ c1 c2) st).lift
      (both (S := C.O) ask fun c => .pure (E.answer c))) fun mu δ c1 c2 s => by
      rw [runO_lift E _ _ _ _ _ fun _ => rfl, r1]; exact run_maps E _ (simBodyO_maps E ..) s, bind_assoc']
  rfl

theorem injO_calls (hP : ParamsOK C.P) {F : Forger0 C} {qs t} (hF : Bounded0 F qs t) :
    (injO F).Calls (C.work t (qs + 1)) := by
  have hro : ∀ q, AtMost (S := OC C) Sum.isRight (roC q) 0 := fun _ => atMost_ask (S := OC C) _
  have hc : ∀ q, AtMost (S := OC C) Sum.isRight (cipAsk q) 1 := fun _ => atMost_ask (S := OC C) _
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.mono ((atMost_simRunO hP hro hc
    (fun _ _ _ _ _ => atMost_runO hro hc (calls_simBodyO hP _ _ _ _ _) _) (hF kp.2).1 (hF kp.2).2).bind
      fun _ => (calls_reopenO hP _ _ _).map _) ?_
  simp only [work, Nat.one_mul, Nat.add_mul, Nat.mul_comm C.W]; omega

end Faest.Ideal.Forge
