import Faest.Proof.IdealForgeTree
/-! The adversaries for A3 and A4 of strong unforgeability, as programs that call the cipher. -/
namespace Faest.Ideal.Forge
open Prog hiding pure bind
open Ctx Calls

variable {C : Ctx} (E : C.Ciph)

def sufBodyO (C : Ctx) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ivpre : BitVec 128) (nodes : List C.Key) :
    C.Adv C.O (Transcript C × C.Ch1 × C.Ch2) := do
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let iv ← up (C.hash .H4 (C.zH4 ivpre mu) 128)
  let uh ← up (C.uhash iv)
  let rc ← reconstructO C iv uh δ coms nodes c cmult
  let ch1 ← up (C.hash .H21 (C.z1 mu rc.com c cmult ivpre) _)
  let vt := C.dTilde ch1 rc (C.delta δ) ut
  let ch2 ← up (C.hash .H22 (C.z2 ch1 ut vt d) _)
  pure ({ ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut, vt := vt, d := d
          a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
          coms := coms, nodes := nodes, labels := rc.labels }, ch1, ch2)

theorem sufBodyO_maps (pk mu δ p nodes) : Maps (fun r => (tr' E r.1, r.2)) ((sufBodyO C pk mu δ p nodes).given E)
    ((C.withE E).sufBody pk mu δ p nodes) := by
  simp only [sufBodyO, sufBody, bind_eq, pure_eq, given_bind, given_up, given_bits, given_vec, given_pure]
  iterate 8 refine Maps.same _ fun _ => ?_
  exact (reconstructO_maps E ..).bind fun _ => Maps.same _ fun _ => Maps.same _ fun _ => rfl

theorem calls_sufBodyO (hP : ParamsOK C.P) (pk mu δ p nodes) : (sufBodyO C pk mu δ p nodes).Calls C.W := by
  simp only [sufBodyO, bind_eq, pure_eq]
  iterate 3 refine AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => ?_
  refine AtMost.bind0 (atMost_bits _ _) fun _ => ?_
  iterate 2 refine AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  exact AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => (calls_reconstructO hP ..).bind (m := 0)
    fun _ => AtMost.bind0 (calls_up _) fun _ => (calls_up _).map _

abbrev SBody (C : Ctx) (T : Sig) := C.Mu → C.Chal → Block → List C.Key → St C → Prog T ((Transcript C × C.Ch1 × C.Ch2) × St C)

section
variable {T T' : Sig} (ro : Query → Prog T C.Ans) (new : C.Mu → C.Chal → Prog T (Block × List C.Key))

/-- `sufSign` over any oracles. -/
def sufSignG (body : SBody C T) (pk : PK C.P) (msg : Bits) (rho : C.Key) (st : St C) :
    Prog T (Option (Signature C.P) × St C) := do
  let (mu, st) ← C.run ro (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st
  match st.recs.find? fun r => r.mu == mu && r.rho == rho with
  | some r => pure (r.sig, st)
  | none =>
    let a3 ← C.sampleUntil (2 ^ 32)
    let ch3 : C.Key := (a3.getLastD 0).setWidth _
    let found := C.admissible ch3
    let δ : C.Chal := if found then ch3.setWidth _ else 0
    let o ← new mu δ
    let ((t, ch1, ch2), st) ← body mu δ o.1 o.2 st
    let q3 := a3.zipIdx.map fun (a, ctr) =>
      ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
    let σ : Option (Signature C.P) := if found then some
      { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
        nodes := Vector.ofFn fun i => t.nodes.getD i 0
        ch3 := ch3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) } else none
    pure (σ, { st with prog := q3 ++ st.prog
                       recs := ⟨mu, rho, σ, ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩, ch1, ch2⟩ :: st.recs })

theorem sufSign_eq (pk msg rho st) : C.sufSign pk msg rho st = sufSignG C.sprRO
    (fun mu δ => ask (S := C.SprSig) (.new mu δ)) (fun mu δ p n => C.run C.sprRO (C.sufBody pk mu δ p n)) pk msg rho st := by
  simp only [sufSign, sufSignG, bind_eq, pure_eq]
  refine congrArg (Prog.bind _) (funext fun r => ?_)
  cases r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho <;> rfl

theorem sufSignG_lift (g : (q : T.Q) → Prog T' (T.R q)) (body pk msg rho st) :
    (sufSignG ro new body pk msg rho st).lift g = sufSignG (fun q => (ro q).lift g) (fun mu δ => (new mu δ).lift g)
      (fun mu δ p n st => (body mu δ p n st).lift g) pk msg rho st := by
  simp only [sufSignG, bind_eq, pure_eq, lift_bind, run_lift]
  refine congrArg (Prog.bind _) (funext fun r => ?_)
  split
  · rfl
  · simp only [lift_bind, sampleUntil_lift, lift_pure]

theorem sufSignG_maps (pk) {b : SBody C T} {b' : SBody (C.withE E) T}
    (h : ∀ mu δ p n s, Maps (fun r => ((tr' E r.1.1, r.1.2), st' E r.2)) (b mu δ p n s) (b' mu δ p n (st' E s))) (msg rho s) :
    Maps (fun r => (r.1, st' E r.2)) (sufSignG ro new b pk msg rho s)
      (sufSignG (C := C.withE E) ro new b' pk msg rho (st' E s)) := by
  simp only [sufSignG, bind_eq, pure_eq]
  refine (run_maps E ro (Maps.refl _) s).bind fun r => ?_
  simp only [st', find_rec]
  cases r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho
  · simp only [Option.map_none, sampleUntil_eq]
    exact Maps.same _ fun a3 => Maps.same _ fun o => (h _ _ _ _ r.2).bind fun t => rfl
  · rfl

theorem atMost_sufSignG {p' : T.Q → Bool} (hro : ∀ q, AtMost p' (ro q) 0) {a b} (hn : ∀ mu δ, AtMost p' (new mu δ) a)
    {body : SBody C T} (hb : ∀ mu δ p n s, AtMost p' (body mu δ p n s) b) (pk msg rho st) :
    AtMost p' (sufSignG ro new body pk msg rho st) (a + b) := by
  simp only [sufSignG, bind_eq, pure_eq]
  refine AtMost.bind0 (run_zero hro _ _) fun r => ?_
  split
  · trivial
  · exact AtMost.bind0 (atMost_sampleUntil _) fun _ => (hn _ _).bind fun _ => (hb _ _ _ _ _).map _

theorem all_logged_recs (q) (s : St C) : All (fun r => r.2.recs = s.recs) (C.logged ro q s) := by
  unfold logged; split
  · rfl
  · exact all_bind.2 (all_of_forall (fun _ => rfl) _)

theorem all_runO_recs {α : Type} (cip) (p : C.Adv C.O α) (st) : All (fun r => r.2.recs = st.recs) (runO C ro cip p st) :=
  all_simulate (S := OC C) (h := ext (S := C.O) cip (C.logged ro)) (I := fun s : St C => s.recs = st.recs) (fun q s hs => by
    cases q
    · exact (all_logged_recs ro _ s).mono fun _ h => h.trans hs
    · exact all_bind.2 (all_of_forall (fun _ => hs) _)) p rfl

theorem all_sufSignG_recs {body : SBody C T} (hb : ∀ mu δ p n s, All (fun r => r.2.recs = s.recs) (body mu δ p n s))
    (pk msg rho st) : All (fun r => r.2.recs.length ≤ st.recs.length + 1) (sufSignG ro new body pk msg rho st) := by
  simp only [sufSignG, bind_eq, pure_eq]
  refine (all_run_log (P := fun _ => false) (atMost_false _ 0) st).bind fun r hr => ?_
  split
  · exact hr.2 ▸ Nat.le_succ _
  · refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => ?_) _)) _)
    refine (hb ..).bind fun t ht => ?_
    show (_ :: t.2.recs).length ≤ _
    rw [ht, hr.2]; exact Nat.le_refl _
end

abbrev SC (C : Ctx) := C.SprSig.cipher C.P.lam 128
def roS (q : Query) : Prog (SC C) C.Ans := ask (S := SC C) (.inl (.ro q))

def sufOraclesO (pk : PK C.P) : Handler C.AdvSig (SC C) (St C)
  | .ro q, st => C.logged roS q st
  | .sign msg rho, st => sufSignG roS (fun mu δ => ask (S := SC C) (.inl (.new mu δ)))
      (fun mu δ p n => runO C roS cipAsk (sufBodyO C pk mu δ p n)) pk msg rho st

def sufRunO (F : Forger0 C) (pk : PK C.P) :
    Prog (SC C) ((Bits × Signature C.P × Bool) × St C × C.Mu × BitVec 128 × Rows C) :=
  ((guardO F pk).simulate (ext (S := C.AdvSig) cipAsk (sufOraclesO pk)) {}).bind fun r =>
    (runO C roS cipAsk (verifyO C pk r.1.1 r.1.2) r.2).bind fun v =>
      ((reopenO C pk r.1.1 r.1.2).lift (both (S := C.O) roS cipAsk)).bind fun o => .pure ((r.1.1, r.1.2, v.1), v.2, o)

theorem lift_both {S T T' : Sig} {κ n} {α : Type} (p : Prog (S.cipher κ n) α) (g : (q : S.Q) → Prog T (S.R q)) (c)
    (G : (q : T.Q) → Prog T' (T.R q)) {E : Cipher κ n} (hc : ∀ q, (c q).lift G = .pure (E.answer q)) :
    (p.lift (both g c)).lift G = (p.given E).lift fun q => (g q).lift G := by
  rw [given_lift, lift_lift]; congr 1; funext q; cases q
  · rfl
  · exact hc _

theorem sufRunO_maps (F pk) : Maps (fun r => (r.1, st' E r.2.1, r.2.2))
    (((sufRunO F pk).given E).lift (C.sprAsk E)) ((C.withE E).sufRun (atE E F) pk) := by
  have r1 : (fun q => (roS (C := C) q).lift (both (C.sprAsk E) fun c => .pure (E.answer c))) = (C.withE E).sprRO :=
    funext fun q => lift_ask (S := SC C) _ _
  have hc : ∀ q, (cipAsk q).lift (both (S := C.SprSig) (C.sprAsk E) fun c => .pure (E.answer c)) = .pure (E.answer q) :=
    fun _ => rfl
  rw [given_lift]
  simp only [sufRunO, sufRun, ← atE_guardO, atE, bind_eq, pure_eq, lift_bind, lift_pure, simulate_lift,
    runO_lift E _ _ _ _ _ hc, lift_both _ _ _ _ hc, r1, given_verifyO, given_reopenO]
  rw [ext_lift, funext hc, ext_pure]
  refine (Maps.simulate (φ := st' E) (fun q s => ?_) _ {}).bind fun r =>
    (run_maps E _ (Maps.refl _) r.2).bind fun _ => Maps.same _ fun _ => rfl
  cases q with
  | ro q =>
    simp only [advTo, sufOraclesO]; rw [simulate_ask, logged_lift, r1]; exact logged_maps E _ q s
  | sign m r =>
    simp only [advTo, sufOraclesO]; rw [simulate_ask, sufSignG_lift, r1, sufOracles, sufSign_eq]
    apply sufSignG_maps E
    intro mu δ p n s
    rw [runO_lift E _ _ _ _ _ fun _ => rfl, r1]; exact run_maps E _ (sufBodyO_maps E ..) s

theorem atMost_lift_both {S T : Sig} {κ n} {α : Type} {p' : T.Q → Bool} {g : (q : S.Q) → Prog T (S.R q)} {c} {P : S.Q → Bool}
    {a b m t} (hg : ∀ q, AtMost p' (g q) (if P q then a else 0)) (hc : ∀ q, AtMost p' (c q) b) {p : Prog (S.cipher κ n) α}
    (h1 : p.Asks P m) (h2 : p.Calls t) : AtMost p' (p.lift (both g c)) (a * m + b * t) := by
  have := (atMost_ext (h := fun q (s : Unit) => (g q).bind fun r => .pure (r, s)) (fun q _ => (hg q).map _) hc h1 h2 ()).map (·.1)
  rwa [show ext c (fun q (s : Unit) => (g q).bind fun r => .pure (r, s)) =
    fun q s => (both g c q).bind fun r => .pure (r, s) by funext q s; cases q <;> rfl,
    simulate_forward, bind_assoc', show (fun a : α => (Prog.pure (a, ())).bind fun x => Prog.pure x.1) =
      fun a => (Prog.pure a : Prog T α) from rfl, bind_pure'] at this

theorem atMost_sufRunO (hP : ParamsOK C.P) {p' : (SC C).Q → Bool} (hro : ∀ q, AtMost p' (roS q) 0) {a b qs t}
    (hn : ∀ mu δ, AtMost p' (ask (S := SC C) (.inl (.new mu δ))) a) (hc : ∀ c, AtMost p' (cipAsk c) b)
    {F : Forger0 C} (hF : Bounded0 F qs t) (pk) :
    AtMost p' (sufRunO F pk) ((a + b * C.W) * qs + b * t + (b * C.W + b * C.W)) := by
  refine (atMost_ext (S := C.AdvSig) (fun q s => ?_) hc (guardO_bounded hF pk).1 (guardO_bounded hF pk).2 _).bind fun _ =>
    (atMost_runO hro hc (calls_verifyO hP _ _ _) _).bind fun _ => AtMost.map ?_ _
  · cases q with
    | ro q => exact atMost_logged (P := fun _ => false) hro q s
    | sign m r =>
      rw [sufOraclesO]
      exact atMost_sufSignG _ _ hro hn (fun _ _ _ _ _ => atMost_runO hro hc (calls_sufBodyO hP _ _ _ _ _) _) _ _ _ _
  · simpa using atMost_lift_both (S := C.O) (P := fun _ => false) (a := 0) hro hc (asks_false _) (calls_reopenO hP pk _ _)

theorem sufRunO_calls (hP : ParamsOK C.P) {F : Forger0 C} {qs t} (hF : Bounded0 F qs t) (pk) :
    Calls (sufRunO F pk) (t + (qs + 2) * C.W) :=
  (atMost_sufRunO hP (a := 0) (b := 1) (fun _ => atMost_ask (S := SC C) _) (fun _ _ => atMost_ask (S := SC C) _)
    (fun _ => atMost_ask (S := SC C) _) hF pk).mono (by
      simp only [Nat.one_mul, Nat.zero_add, Nat.add_mul, Nat.mul_comm C.W]; omega)

theorem sufRunO_new (hP : ParamsOK C.P) {F : Forger0 C} {qs t} (hF : Bounded0 F qs t) (pk) :
    Asks (sufRunO F pk) C.isSprNew qs :=
  (atMost_sufRunO hP (a := 1) (b := 0) (fun _ => atMost_ask (S := SC C) _) (fun _ _ => atMost_ask (S := SC C) _)
    (fun _ => atMost_ask (S := SC C) _) hF pk).mono (by simp)

theorem sufRunO_recs {F : Forger0 C} {qs t} (hF : Bounded0 F qs t) (pk) :
    All (fun r => r.2.1.recs.length ≤ qs) (sufRunO F pk) := by
  have := budget_simulate (S := C.AdvSig.cipher C.P.lam 128) (h := ext (S := C.AdvSig) cipAsk (sufOraclesO pk))
    (fun _ : Unit => Sum.elim C.isSign fun _ => false) (fun st m => st.recs.length + m () ≤ qs)
    (fun q st m hI hm => by
      rcases q with (q | ⟨msg, rho⟩) | c
      · exact (all_logged_recs roS q st).mono fun r hr => by rw [hr]; exact hI
      · rw [ext, sufOraclesO]
        refine (all_sufSignG_recs _ _ (fun _ _ _ _ _ => all_runO_recs _ _ _ _) pk msg rho st).mono fun r hr => ?_
        have := hm () rfl
        show _ + (m () - 1) ≤ _
        omega
      · exact all_bind.2 (all_of_forall (fun _ => hI) _))
    (A := guardO F pk) (n := fun _ => qs) (fun _ => (guardO_bounded hF pk).1) (s := {}) (by simp)
  refine this.bind fun r ⟨m, hr⟩ => (all_runO_recs ..).bind fun v hv => all_bind.2 (all_of_forall (fun _ => ?_) _)
  show v.2.recs.length ≤ _
  rw [hv]; omega

/-! ### A3 -/

def sufInjO (F : Forger0 C) : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com)) :=
  C.keyGen.bind fun kp => ((sufRunO F kp.2).lift (both (S := C.SprSig) (fun q => up (C.sprAnswer q)) cipAsk)).bind fun r =>
    .pure (injOut r.1.2.1 r.1.2.2 r.2.2.1 r.2.2.2.2)

theorem given_sufInjO (F) : (sufInjO F).given E = (C.withE E).sufInjAdv (atE E F) := by
  simp only [sufInjO, sufInjAdv, bind_eq, pure_eq, given_bind, given_pure]
  rw [given_eq, keyGen_lift]
  refine congrArg (Prog.bind _) (funext fun kp => ?_)
  rw [(sufRunO_maps E F kp.2).lift, lift_lift, bind_assoc', given_eq, lift_both (E := E) _ _ _ _ fun _ => rfl]
  congr 2; funext q
  rw [← given_eq, given_up]
  cases q <;> (rw [sprAsk, lift_ask]; rfl)

theorem sufInjO_calls (hP : ParamsOK C.P) {F : Forger0 C} {qs t} (hF : Bounded0 F qs t) :
    (sufInjO F).Calls (C.work t (qs + 1)) := by
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map ?_ _
  simpa [work] using atMost_lift_both (S := C.SprSig) (T := OC C) (p' := Sum.isRight) (P := fun _ => false) (a := 0) (b := 1)
    (g := fun q => up (C.sprAnswer q)) (c := cipAsk) (fun _ => calls_up _) (fun _ => atMost_ask (S := OC C) _)
    (asks_false _) (sufRunO_calls hP hF kp.2)

/-! ### A4 -/

abbrev Hit (C : Ctx) := SprCall C × (Nat × Nat) × C.Key
def hit' (r : Hit C) : Hit (C.withE E) := (⟨r.1.1, r.1.2, r.1.3, r.1.4⟩, r.2)

def secondB (δ : C.Chal) (keys forged : Array C.Key) (n : Nat × Nat) : Prog (Blk C.P.lam) ((Nat × Nat) × Bool) :=
  (prgB (forged.getD n.1 0) n.2 (2 * C.P.lam)).bind fun a => (prgB (keys.getD n.1 0) n.2 (2 * C.P.lam)).bind fun b =>
    .pure (n, !C.hidden δ n.1 && forged.getD n.1 0 != keys.getD n.1 0 && a == b)

def hitB (σ : Signature C.P) (mu : C.Mu) (forged : Array C.Key) (r : Rec C) : Prog (Blk C.P.lam) (Option (Hit C)) :=
  let δ : C.Chal := σ.ch3.setWidth _
  match r.sig with
  | none => .pure none
  | some σ' =>
    if r.mu = mu ∧ { σ' with nodes := σ.nodes } = σ then
      let nodes := σ'.nodes.toList.take (C.revealed δ).length
      (openedB C δ nodes).bind fun keys => (mapList (secondB δ keys forged) C.tweaked).bind fun l =>
        .pure ((l.find? (·.2)).map fun n => (⟨mu, δ, σ.ivpre, nodes⟩, n.1, forged.getD n.1.1 0))
    else .pure none

def searchB (σ : Signature C.P) (mu : C.Mu) (recs : List (Rec C)) : Prog (Blk C.P.lam) (Hit C) :=
  (openedB C (σ.ch3.setWidth _) σ.nodes.toList).bind fun forged => (mapList (hitB σ mu forged) recs).bind fun l =>
    .pure ((l.findSome? id).getD (⟨mu, σ.ch3.setWidth _, 0, []⟩, (0, 0), 0))

def sprO (F : Forger0 C) : C.Adv C.SprSig (Hit C) :=
  C.keyGen.bind fun kp => (sufRunO F kp.2).bind fun r => enc r.2.2.2.1 (searchB r.1.2.1 r.2.2.1 r.2.1.recs)

def hitE (iv : Block) (σ : Signature C.P) (mu : C.Mu) (forged : Array C.Key) (r : Rec C) : Option (Hit C) :=
  let δ : C.Chal := σ.ch3.setWidth _
  r.sig.bind fun σ' =>
    if r.mu = mu ∧ { σ' with nodes := σ.nodes } = σ then
      let nodes := σ'.nodes.toList.take (C.revealed δ).length
      let keys := (C.withE E).openedKeys iv δ nodes
      (C.tweaked.find? fun n => (C.withE E).secondPreimage iv δ keys n (forged.getD n.1 0)).map fun n =>
        (⟨mu, δ, σ.ivpre, nodes⟩, n, forged.getD n.1 0)
    else none

theorem ev_hitB {S : Sig} (iv σ mu forged r) :
    ev (S := S) E.enc iv (hitB σ mu forged r) = .pure (hitE E iv σ mu forged r) := by
  unfold hitB hitE
  cases r.sig with
  | none => rfl
  | some σ' =>
    simp only [Option.bind_some]
    split
    · rw [ev_bind, ev_openedB, pure_bind', ev_bind, ev_mapList (g := fun n => (n, (C.withE E).secondPreimage iv _ _ n
        (forged.getD n.1 0))) fun n _ => by rw [secondB, ev_bind, ev_prgB, pure_bind', ev_bind, ev_prgB]; rfl]
      simp only [pure_bind', List.find?_map, Option.map_map]; rfl
    · rfl

theorem sprO_eq (F) : (((sprO F).given E).lift (C.sprAsk E)).bind (fun r => .pure (hit' E r)) =
    (C.withE E).sprAdv (atE E F) := by
  simp only [sprO, sprAdv, bind_eq, pure_eq, given_bind, lift_bind, bind_assoc']
  rw [given_eq, keyGen_lift, keyGen_lift]
  refine congrArg (Prog.bind _) (funext fun kp => ?_)
  rw [sufRunO_maps E F kp.2, bind_assoc']
  refine congrArg (Prog.bind _) (funext fun r => ?_)
  rw [given_enc, searchB, ev_bind, ev_openedB, pure_bind', ev_bind, ev_mapList fun _ _ => ev_hitB E _ _ _ _ _]
  simp only [pure_bind', ev, lift_pure, st', List.findSome?_map, Function.comp_def, id]
  refine congrArg Prog.pure ?_
  rw [← Option.getD_map (hit' E), List.map_findSome?]
  congr 2; funext x
  simp only [Function.comp_def, hitE, rec', Option.map_bind]
  congr 1; funext σ'
  by_cases h : x.mu = r.2.2.1 ∧ { σ' with nodes := r.1.2.1.nodes } = r.1.2.1
  · rw [ite_eq_left h, Option.map_map]; exact (ite_eq_left h).symm
  · rw [ite_eq_right h]; exact (ite_eq_right h).symm

theorem tweaked_length (hP : ParamsOK C.P) : C.tweaked.length = C.P.L - 1 + C.P.L := by
  rw [tweaked, List.length_append, List.length_map, List.length_range, List.length_flatMap]
  simp only [List.length_map, List.length_range]; rw [Params.sum_N hP]

theorem hitB_count (hP : ParamsOK C.P) (σ mu forged r) :
    (hitB (C := C) σ mu forged r).AtMost (fun _ => true) (2 * C.W) := by
  unfold hitB
  split
  · trivial
  · dsimp only
    split
    · refine ((openedB_count ..).bind fun _ => (atMost_mapList fun _ _ =>
        (prgB_count ..).bind fun _ => (prgB_count ..).map _).map _).mono ?_
      have h1 : nblk (2 * C.P.lam) ≤ nblk ((if C.P.em then 2 else 4) * C.P.lam) := by unfold nblk; split <;> omega
      have h2 : nblk (2 * C.P.lam) ≤ 2 * nblk C.P.lhat := by have := hP.ell_ge; unfold nblk Params.lhat; omega
      have h1 := Nat.mul_le_mul_left C.P.L h1
      have h2 := Nat.mul_le_mul_left C.P.L h2
      have h3 := Nat.mul_le_mul_right (nblk (2 * C.P.lam)) (Nat.sub_le C.P.L 1)
      rw [Nat.mul_left_comm] at h2
      simp only [tweaked_length hP, W, Nat.mul_add, Nat.add_mul]; omega
    · trivial

theorem sprO_calls (hP : ParamsOK C.P) {F : Forger0 C} {qs t} (hF : Bounded0 F qs t) :
    (sprO F).Calls (C.work t (3 * qs + 3)) := by
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.mono ((sufRunO_calls hP hF kp.2).bind_on
    (m := C.W + qs * (2 * C.W)) (sufRunO_recs hF kp.2) fun r hr => calls_enc (((openedB_count ..).bind fun _ =>
      (atMost_mapList fun _ _ => hitB_count hP _ _ _ _).map _).mono
        (Nat.add_le_add (by unfold W; omega) (Nat.mul_le_mul_right _ hr)))) ?_
  simp only [work, Nat.add_mul, Nat.mul_left_comm qs 2, Nat.mul_assoc]; omega

theorem sprO_new (hP : ParamsOK C.P) {F : Forger0 C} {qs t} (hF : Bounded0 F qs t) : (sprO F).Asks C.isSprNew qs :=
  AtMost.bind0 (atMost_keyGen _ 0) fun kp => (sufRunO_new hP hF kp.2).bind (m := 0) fun _ => asks_enc _ _ _

end Faest.Ideal.Forge
