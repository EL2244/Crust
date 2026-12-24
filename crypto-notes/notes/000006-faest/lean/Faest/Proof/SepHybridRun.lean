import Faest.Proof.SepHybridTree
/-! The tree distinguisher, the inverter and the adversary for A3, for a forger with a further oracle. -/
namespace Faest.Sep.Hybrid
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge Ideal.Calls

variable {C : Ctx} {X T : Sig} (det : Bool) (A : C.RForger X)

def adaptX (pk : PK C.P) : C.RAdv X C.AdvSig (Bits × Signature C.P) :=
  ((A pk).simulate (pass (S := C.WSig) fun q (_ : Unit) => up ((C.adaptQuery det q).bind fun r => .pure (r, ()))) ()).bind
    fun r => .pure (r.1.1, Signature.read C.P r.1.2)

/-- The forger in a fixed world. -/
def fixed (E : C.Ciph) (x : X.Fn) : Forger0 C := fun pk => up (C.adapt det (fun pk => (A pk).inWorld E x) pk)

abbrev forger (E : C.Ciph) (x : X.Fn) : (C.withE E).Forger := (C.withE E).adapt det fun pk => (A pk).inWorld E x

theorem inWorld_adaptX (pk E x) : (adaptX det A pk).inWorld E x = (fixed det A E x pk).given E := by
  rw [adaptX, inWorld_bind, inWorld_pass, fixed, given_up, adapt]
  simp only [given_up]
  rw [simulate_forward (S := C.WSig) (C.adaptQuery det), bind_assoc']; rfl

theorem atE_fixed (E x) : atE E (fixed det A E x) = forger det A E x := by
  funext pk
  simp only [atE, fixed, given_up, adapt, forger, lift_bind, lift_lift, lift_pure]
  congr 2; funext q
  cases q with
  | ro q => exact lift_ask _ _
  | sign m => cases det <;> rfl

variable {A} {Q qs t : Nat}

theorem adaptX_signs (h : C.RBounded A Q qs t) (pk) : (adaptX det A pk).Asks (Sum.elim C.isSign fun _ => false) qs :=
  AtMost.map (asks_pass (S := C.WSig) (P := WQ.isSign) (fun q _ => asks_up
    ((atMost_adaptQuery det (p := WQ.isSign) (p' := C.isSign) (fun _ => rfl) (fun _ _ => rfl) q).map _)) (h pk).2.1 _) _

theorem adaptX_uses (h : C.RBounded A Q qs t) (pk) : (adaptX det A pk).Uses t := by
  have := uses_pass (S := C.WSig) (P := fun _ => false) (a := 0)
    (h := fun q (_ : Unit) => up ((C.adaptQuery det q).bind fun r => .pure (r, ()))) (fun q _ => calls_up _)
    (asks_none _) (h pk).2.2 ()
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact this.map _

theorem forger_bounded (h : C.RBounded A Q qs t) (E x) : (C.withE E).Bounded (forger det A E x) (fun _ => Q) qs :=
  adapt_bounded det fun pk => ⟨fun g => atMost_inWorld ((h pk).1 g) E x, atMost_inWorld (h pk).2.1 E x⟩

variable (A)

section
variable (ro : Query → C.Adv T C.Ans) (pk : PK C.P) (body : Body C (T.cipher C.P.lam 128))

def simRunX : C.RAdv X T ((Bits × Signature C.P × Bool) × St C) :=
  ((adaptX det A pk).simulate (pass (S := C.AdvSig) (C.simOracles ro pk body)) {}).bind fun r =>
    wide ((runO C ro cipAsk (verifyO C pk r.1.1 r.1.2) r.2).bind fun v => .pure ((r.1.1, r.1.2, v.1), v.2))

theorem inWorld_simRunX (E x) : (simRunX det A ro pk body).inWorld E x =
    simRunE E (fun q => (ro q).given E) pk (fun mu δ c1 c2 st => (body mu δ c1 c2 st).given E) (fixed det A E x) := by
  simp only [simRunX, simRunE, inWorld_bind, inWorld_pass, inWorld_wide, inWorld_adaptX, given_bind, given_pure]
  congr 1
  · congr 1; funext q s
    cases q with
    | ro q => exact logged_lift _ ro q s
    | sign m r => exact simSign_lift _ ro pk body m r s
  · funext r
    congr 1
    exact (runO_lift E ro cipAsk _ _ _ fun _ => rfl).trans (by rw [given_verifyO]; rfl)

variable {A ro pk body}

theorem simRunX_uses (hP : ParamsOK C.P) (h : C.RBounded A Q qs t) (hro : ∀ q, (ro q).Calls 0) {a}
    (hb : ∀ mu δ c1 c2 st, (body mu δ c1 c2 st).Calls a) : (simRunX det A ro pk body).Uses (a * qs + t + C.W) := by
  refine (uses_pass (S := C.AdvSig) (P := C.isSign) (fun q s => ?_) (adaptX_signs det h pk) (adaptX_uses det h pk) _).bind
    fun _ => uses_wide (AtMost.map ?_ _)
  · cases q with
    | ro q => exact atMost_logged (P := fun _ => false) hro q s
    | sign m r =>
      simpa [isSign, simOracles, Prog.Calls, Prog.Asks] using atMost_simSign (P := fun _ => false) (n20 := 0) hro (fun _ => atMost_false _ _) hb m r s
  · simpa using atMost_runO hro (b := 1) (fun _ => atMost_ask (S := T.cipher _ _) _) (calls_verifyO hP _ _ _) _

theorem simRunX_asks (hP : ParamsOK C.P) (h : C.RBounded A Q qs t) {P : T.Q → Bool} (hro : ∀ q, (ro q).Asks P 0)
    (hb : ∀ mu δ c1 c2 st, (body mu δ c1 c2 st).Asks P 1) :
    (simRunX det A ro pk body).Asks (Sum.elim P fun _ => false) qs := by
  refine (asks_pass (S := C.AdvSig) (P := C.isSign) (fun q s => ?_) (adaptX_signs det h pk) _).bind (m := 0)
    fun _ => asks_wide (AtMost.map ?_ _)
  · cases q with
    | ro q => exact atMost_logged (P := fun _ => false) hro q s
    | sign m r =>
      simpa [isSign, simOracles, Prog.Calls, Prog.Asks] using atMost_simSign (P := fun _ => false) (n20 := 0) hro (fun _ => atMost_false _ _) hb m r s
  · simpa using atMost_runO hro (b := 0) (fun _ => atMost_ask (S := T.cipher _ _) _) (calls_verifyO hP _ _ _) _
end

theorem inWorld_keyGen (E) (x : X.Fn) : (C.keyGen : C.RAdv X T _).inWorld E x = C.keyGen := rfl

/-! ### The simulated game -/

def gameX (pk : PK C.P) : C.RAdv X C.O ((Bits × Signature C.P × Bool) × St C) :=
  simRunX det A roC pk fun mu δ c1 c2 => runO C roC cipAsk (simBodyO C pk mu δ c1 c2)

theorem roC_given (E : C.Ciph) : (fun q => (roC (C := C) q).given E) = ask (S := C.O) :=
  funext fun _ => lift_ask (S := OC C) _ _

theorem gameX_maps (pk E x) : Maps (fun r => (r.1, st' E r.2)) ((gameX det A pk).inWorld E x)
    ((C.withE E).simGame (forger det A E x) pk) := by
  rw [gameX, inWorld_simRunX, roC_given, ← atE_fixed]
  refine simRunE_maps E _ pk _ fun mu δ c1 c2 s => ?_
  rw [show (runO C roC cipAsk (simBodyO C pk mu δ c1 c2) s).given E =
    C.run (fun q => (roC q).given E) ((simBodyO C pk mu δ c1 c2).given E) s from runO_lift E roC cipAsk _ _ _ fun _ => rfl,
    roC_given]
  exact run_maps E _ (simBodyO_maps E ..) s

variable {A} in
theorem gameX_uses (hP : ParamsOK C.P) (h : C.RBounded A Q qs t) (pk) : (gameX det A pk).Uses (C.W * qs + t + C.W) :=
  have hro : ∀ q, (roC (C := C) q).Calls 0 := fun _ => atMost_ask (S := OC C) _
  simRunX_uses det hP h hro fun _ _ _ _ _ => by
    simpa [Prog.Calls] using atMost_runO hro (b := 1) (fun _ => atMost_ask (S := OC C) _) (calls_simBodyO hP _ _ _ _ _) _

def injX : C.RAdv X C.O (BitVec 128 × C.Mu × List (Nat × C.Com)) :=
  C.keyGen.bind fun kp => (gameX det A kp.2).bind fun r =>
    (wide (reopenO C kp.2 r.1.1 r.1.2.1)).bind fun o => .pure (injOut r.1.2.1 r.1.2.2 o.1 o.2.2)

theorem inWorld_injX (E x) : (injX det A).inWorld E x = (C.withE E).injAdv (forger det A E x) := by
  simp only [injX, injAdv, bind_eq, pure_eq, inWorld_bind, inWorld_wide, given_reopenO, inWorld_keyGen]
  congr 1; funext kp
  rw [gameX_maps det A kp.2 E x, bind_assoc']; rfl

variable {A} in
theorem injX_uses (hP : ParamsOK C.P) (h : C.RBounded A Q qs t) : (injX det A).Uses (C.W * qs + t + C.W + C.W) :=
  AtMost.bind0 (atMost_keyGen _ 0) fun kp => (gameX_uses det hP h kp.2).bind fun _ =>
    (uses_wide (calls_reopenO hP _ _ _)).map _

def streamsO (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : C.Adv C.O (Block × List (List C.Stream)) :=
  (up (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu => (up (C.hash .H4 (C.zH4 σ.ivpre mu) 128)).bind fun iv =>
    (up (C.uhash iv)).bind fun uh => (enc iv (openB C uh (σ.ch3.setWidth _) σ.nodes.toList)).bind fun o => .pure (iv, o.2)

theorem given_streamsO (E pk msg σ) : (streamsO pk msg σ).given E =
    ((C.withE E).reopen pk msg σ).bind fun o => .pure (o.2.1, (C.withE E).streams o.2.1 o.2.2) := by
  simp only [streamsO, reopen, bind_eq, pure_eq, given_bind, given_up, given_enc, ev_openB, pure_bind', given_pure, bind_assoc']
  rfl

def testedX (pk : PK C.P) : C.RAdv X C.O (List C.Key) :=
  (gameX det A pk).bind fun r => (wide (streamsO pk r.1.1 r.1.2.1)).bind fun o =>
    let σ := r.1.2.1
    let d : C.Key := σ.d.setWidth _
    .pure (d :: C.candidatesCapped r.2.log
      (⟨o.1, (C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c o.2)).map (· ^^^ d)⟩ :: r.2.recs.map (·.masks)))

theorem capped_eq (E : C.Ciph) (log) (ms : List (Masks C)) :
    (C.withE E).candidatesCapped log (ms.map (mk' E)) = C.candidatesCapped log ms := by
  unfold candidatesCapped candidates
  congr 1; funext q
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  split
  · rfl
  · simp only [List.filter_map, List.map_map, ← List.map_take]; rfl
  · rfl

theorem inWorld_testedX (pk E x) : (testedX det A pk).inWorld E x = (C.withE E).testedCapped (forger det A E x) pk := by
  simp only [testedX, testedCapped, bind_eq, pure_eq, inWorld_bind, inWorld_wide, given_streamsO]
  rw [gameX_maps det A pk E x, bind_assoc']
  simp only [bind_assoc', pure_bind']
  congr 1; funext r; congr 1; funext o
  refine congrArg (fun l => Prog.pure (_ :: l)) ((capped_eq E _ _).symm.trans ?_)
  simp only [st', List.map_cons, List.map_map]; rfl

def owX (pk : PK C.P) : C.RAdv X Sig.empty C.Key :=
  ((testedX det A pk).simulate (pass (S := C.O) fun q c => up (lazyRO q c)) []).bind fun r =>
    .pure ((r.1.find? (C.validKey pk)).getD (.allOnes _))

theorem inWorld_owX (pk E x) : (owX det A pk).inWorld E x = (C.withE E).inverterCapped (forger det A E x) pk := by
  simp only [owX, inverterCapped, inWorld_bind, inWorld_pass, given_up, inWorld_testedX]; rfl

variable {A} in
theorem owX_uses (hP : ParamsOK C.P) (h : C.RBounded A Q qs t) (pk) : (owX det A pk).Uses (C.W * qs + t + C.W + C.W) := by
  have h1 : (testedX det A pk).Uses (C.W * qs + t + C.W + C.W) := (gameX_uses det hP h pk).bind fun _ =>
    (uses_wide (AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ =>
      (calls_enc (openB_count hP ..)).map _)).map _
  have := uses_pass (S := C.O) (S' := Sig.empty) (P := fun _ => false) (a := 0) (h := fun q c => up (lazyRO q c))
    (fun _ _ => calls_up _) (asks_none _) h1 []
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact this.map _

/-! ### The tree distinguisher -/

abbrev TC (C : Ctx) := C.TreeSig.cipher C.P.lam 128
def roT (q : Query) : Prog (TC C) C.Ans := ask (S := TC C) (.inl (.ro q))

def tailO (k : C.Key) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (c1 : C.Ch1) (c2 : C.Ch2) (o : TreeOut C) : C.Adv C.O (Transcript C) :=
  (up (Forge.ivUh C o.ivpre mu)).bind fun x => (enc x.1 (openB C x.2 δ o.nodes)).bind fun y => up (treeTail C k pk δ c1 c2 o x.1 y)

def bodyT (k : C.Key) (pk : PK C.P) : Body C (TC C) := fun mu δ c1 c2 st =>
  (ask (S := TC C) (.inl (.tree mu δ))).bind fun o => runO C roT cipAsk (tailO k pk mu δ c1 c2 o) st

def treeX : C.RAdv X C.TreeSig Bool :=
  C.keyGen.bind fun kp => (simRunX det A roT kp.2 (bodyT kp.1 kp.2)).bind fun r =>
    .pure ((r.1.2.2 && !r.2.signed.contains r.1.1) || r.2.bad
      || (C.candidates r.2.log (r.2.recs.map (·.masks))).contains kp.1)

theorem simRunE_lift {T' : Sig} (E : C.Ciph) (g : (q : T.Q) → Prog T' (T.R q)) (ro pk body F) :
    (simRunE E ro pk body F).lift g =
      simRunE E (fun q => (ro q).lift g) pk (fun mu δ c1 c2 st => (body mu δ c1 c2 st).lift g) F := by
  simp only [simRunE, lift_bind, lift_pure, run_lift, lift_simulate]
  congr 2
  funext q s
  cases q with
  | ro q => exact logged_lift g ro q s
  | sign m r => exact simSign_lift g ro pk body m r s

theorem inWorld_treeX (E x) :
    ((treeX det A).inWorld E x).lift (treeTo C E) = (C.withE E).treeAdv (forger det A E x) := by
  have r1 : (fun q => ((roT (C := C) q).given E).lift (treeTo C E)) = fun q => ask (S := (C.withE E).TreeSig) (.ro q) :=
    funext fun q => by rw [given_lift]; exact lift_ask (S := TC C) _ _
  simp only [treeX, treeAdv, bind_eq, pure_eq, inWorld_bind, inWorld_keyGen, lift_bind, keyGen_lift, inWorld_simRunX,
    simRunE_lift, r1]
  congr 1; funext kp
  rw [← atE_fixed, simRunE_maps E _ kp.2 _ (b := fun mu δ c1 c2 st =>
    ((bodyT kp.1 kp.2 mu δ c1 c2 st).given E).lift (treeTo C E)) fun mu δ c1 c2 s => ?_, bind_assoc']
  · simp only [pure_bind', st', candidates_eq]; rfl
  · rw [given_lift, bodyT, lift_bind, lift_ask]
    simp only [both, treeTo, bind_assoc', pure_bind']
    refine Maps.same _ fun o => ?_
    rw [runO_lift E _ _ _ _ _ fun _ => rfl]
    simp only [← given_lift, r1]
    refine run_maps E _ ?_ s
    simp only [tailO, given_bind, given_up, given_enc, ev_openB, pure_bind']
    exact treeBody_maps E kp.1 kp.2 mu δ c1 c2 (Tree.down E o)

variable {A} (hP : ParamsOK C.P) (h : C.RBounded A Q qs t)
include hP h

theorem treeX_uses : (treeX det A).Uses (C.W * qs + t + C.W) := by
  have hro : ∀ q, (roT (C := C) q).Calls 0 := fun _ => atMost_ask (S := TC C) _
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map (simRunX_uses det hP h hro fun _ _ _ _ _ =>
    AtMost.bind0 (atMost_ask (S := TC C) _) fun _ => ?_) _
  simpa [tailO] using atMost_runO hro (b := 1) (fun _ => atMost_ask (S := TC C) _)
    (AtMost.bind0 (calls_up _) fun _ => (calls_enc (openB_count hP ..)).bind (m := 0) fun _ => calls_up _) _

theorem treeX_trees : (treeX det A).Asks (Sum.elim C.isTree fun _ => false) qs := by
  have hro : ∀ q, (roT (C := C) q).Asks C.isTree 0 := fun _ => atMost_ask (S := TC C) _
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map (simRunX_asks det hP h hro fun mu δ _ _ _ => ?_) _
  refine (atMost_ask (S := TC C) (.inl (.tree mu δ))).bind (m := 0) fun _ => ?_
  exact atMost_ext0 (S := C.O) (fun q s => atMost_logged (P := fun _ => false) hro q s)
    (fun _ => atMost_ask (S := TC C) _) _ _

end Faest.Sep.Hybrid
