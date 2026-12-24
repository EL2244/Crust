import Faest.Proof.IdealCalls
import Faest.Spec.IdealForgery
import Faest.Proof.G2SimLift
import Faest.Proof.Resources
import Faest.Proof.Wire
/-! The parts of the reductions, as programs that call the cipher. -/
namespace Faest.Ideal.Forge
open Prog hiding pure bind
open Ctx Calls

section generic
variable {S T T' : Sig} {κ n : Nat} {α β γ δ σ τ : Type}

/-- `p'` is `p` with `φ` applied to the output. -/
def Maps (φ : α → β) (p : Prog S α) (p' : Prog S β) : Prop := p' = p.bind fun a => .pure (φ a)

theorem Maps.refl (p : Prog S α) : Maps (fun a => a) p p := (bind_pure' p).symm
theorem Maps.of_eq {p p' : Prog S α} (h : p' = p) : Maps (fun a => a) p p' := h ▸ Maps.refl _
theorem Maps.pure {φ : α → β} {a b} (h : b = φ a) : Maps (S := S) φ (.pure a) (.pure b) := h ▸ rfl
theorem Maps.bind {φ : α → β} {ψ : γ → δ} {p : Prog S α} {p'} {f : α → Prog S γ} {f' : β → Prog S δ}
    (h : Maps φ p p') (hf : ∀ a, Maps ψ (f a) (f' (φ a))) : Maps ψ (p.bind f) (p'.bind f') := by
  rw [h, Maps, bind_assoc', bind_assoc']; congr 1; funext a; exact hf a
theorem Maps.same {ψ : γ → δ} (p : Prog S α) {f : α → Prog S γ} {f' : α → Prog S δ}
    (hf : ∀ a, Maps ψ (f a) (f' a)) : Maps ψ (p.bind f) (p.bind f') := (Maps.refl p).bind hf
theorem Maps.lift {φ : α → β} {p : Prog S α} {p'} (h : Maps φ p p') (g : (q : S.Q) → Prog T (S.R q)) :
    Maps φ (p.lift g) (p'.lift g) := by rw [h, lift_bind]; rfl

theorem Maps.simulate {h : Handler S T σ} {h' : Handler S T τ} {φ : σ → τ}
    (e : ∀ q s, Maps (fun r => (r.1, φ r.2)) (h q s) (h' q (φ s))) (p : Prog S α) (s : σ) :
    Maps (fun r => (r.1, φ r.2)) (p.simulate h s) (p.simulate h' (φ s)) := by
  induction p generalizing s with
  | pure a => rfl
  | unif m k ih => exact congrArg (Prog.unif m) (funext fun i => ih i s)
  | query q k ih => exact (e q s).bind fun r => ih r.1 r.2

def up (p : Prog S α) : Prog (S.cipher κ n) α := p.lift fun q => ask (S := S.cipher κ n) (.inl q)
def cipAsk (c : CipherQ κ n) : Prog (S.cipher κ n) (BitVec n) := ask (S := S.cipher κ n) (.inr c)

theorem given_up (p : Prog S α) (E : Cipher κ n) : (up p).given E = p := by
  unfold up given; rw [lift_lift]
  exact (congrArg (p.lift ·) (funext fun q => lift_ask (S := S.cipher κ n) _ (.inl q))).trans (lift_id p)

theorem calls_up (p : Prog S α) : (up p : Prog (S.cipher κ n) α).Calls 0 :=
  atMost_lift_zero (fun _ => atMost_ask (S := S.cipher κ n) _) p
theorem asks_up {p : Prog S α} {P m} (h : p.AtMost P m) : (up p : Prog (S.cipher κ n) α).Asks P m :=
  AtMost.lift (fun q => atMost_ask (S := S.cipher κ n) (.inl q)) h

/-- `g` for the oracles, `c` for the cipher. -/
def both (g : (q : S.Q) → Prog T (S.R q)) (c : CipherQ κ n → Prog T (BitVec n)) :
    (q : (S.cipher κ n).Q) → Prog T ((S.cipher κ n).R q)
  | .inl q => g q
  | .inr q => c q

theorem given_lift (p : Prog (S.cipher κ n) α) (E) (g : (q : S.Q) → Prog T (S.R q)) :
    (p.given E).lift g = p.lift (both g fun c => .pure (E.answer c)) := by
  unfold given; rw [lift_lift]; congr 1; funext q; cases q
  · exact lift_ask _ _
  · rfl

theorem given_eq (p : Prog (S.cipher κ n) α) (E) : p.given E = p.lift (both ask fun c => .pure (E.answer c)) := by
  rw [← given_lift, lift_id]

def ext (c : CipherQ κ n → Prog T (BitVec n)) (h : Handler S T σ) : Handler (S.cipher κ n) T σ
  | .inl q, s => h q s
  | .inr q, s => (c q).bind fun a => .pure (a, s)

theorem ext_lift (c : CipherQ κ n → Prog T (BitVec n)) (h : Handler S T σ) (g : (q : T.Q) → Prog T' (T.R q))
    (p : Prog (S.cipher κ n) α) (s) : (p.simulate (ext c h) s).lift g =
      p.simulate (ext (fun q => (c q).lift g) fun q s => (h q s).lift g) s := by
  rw [lift_simulate]; congr 1; funext q s; cases q
  · rfl
  · exact lift_bind _ _ _

theorem ext_pure (E : Cipher κ n) (h : Handler S T σ) (p : Prog (S.cipher κ n) α) (s) :
    p.simulate (ext (fun c => .pure (E.answer c)) h) s = (p.given E).simulate h s := by
  unfold given; rw [simulate_lift]; congr 1; funext q s; cases q
  · exact (simulate_ask _ _ _).symm
  · rfl

/-- Counting through `ext`: a query in `P` costs `a`, a cipher call `b`. -/
theorem atMost_ext {p' : T.Q → Bool} {c : CipherQ κ n → Prog T (BitVec n)} {h : Handler S T σ} {P : S.Q → Bool} {a b m t : Nat}
    (hh : ∀ q s, AtMost p' (h q s) (if P q then a else 0)) (hc : ∀ q, AtMost p' (c q) b)
    {p : Prog (S.cipher κ n) α} (h1 : p.Asks P m) (h2 : p.Calls t) (s) :
    AtMost p' (p.simulate (ext c h) s) (a * m + b * t) :=
  atMost_simulate₂ (S := S.cipher κ n) (fun q s => by
    cases q
    · exact hh _ s
    · simpa [ext] using (hc _).map _) h1 h2 s

theorem atMost_ext0 {p' : T.Q → Bool} {c : CipherQ κ n → Prog T (BitVec n)} {h : Handler S T σ}
    (hh : ∀ q s, AtMost p' (h q s) 0) (hc : ∀ q, AtMost p' (c q) 0) (p : Prog (S.cipher κ n) α) (s) :
    AtMost p' (p.simulate (ext c h) s) 0 :=
  atMost_simulate₂ (S := S.cipher κ n) (c₁ := 0) (c₂ := 0) (n₁ := 0) (n₂ := 0) (p₁ := fun _ => false) (p₂ := fun _ => false)
    (fun q s => by
      cases q
      · exact hh _ s
      · exact (hc _).map _) (atMost_false _ 0) (atMost_false _ 0) s

theorem asks_false (p : Prog (S.cipher κ n) α) : p.Asks (fun _ => false) 0 := by
  have : (Sum.elim (fun _ => false) fun _ => false : (S.cipher κ n).Q → Bool) = fun _ => false := by
    funext q; cases q <;> rfl
  unfold Asks; rw [this]; exact atMost_false _ _

theorem atMost_given {p : Prog (S.cipher κ n) α} {P m} (h : p.Asks P m) (E) : (p.given E).AtMost P m :=
  AtMost.lift (S := S.cipher κ n) (fun q => by
    cases q
    · exact atMost_ask _
    · trivial) h
end generic

variable {C : Ctx} (E : C.Ciph)

/-! ### Changing the cipher in the types -/

def mk' (m : Masks C) : Masks (C.withE E) := ⟨m.iv, m.vals⟩
def rec' (r : Rec C) : Rec (C.withE E) := ⟨r.mu, r.rho, r.sig, mk' E r.masks, r.ch1, r.ch2⟩
def st' (s : St C) : St (C.withE E) := ⟨s.prog, s.log, s.recs.map (rec' E), s.signed, s.bad⟩
def tr' (t : Transcript C) : Transcript (C.withE E) :=
  ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9, t.10, t.11, t.12, t.13⟩
def rc' (r : Recon C) : Recon (C.withE E) := ⟨r.1, r.2, r.3, r.4⟩
def out' (o : TreeOut C) : TreeOut (C.withE E) := ⟨o.1, o.2, o.3, o.4, o.5⟩
def advTo : (q : AdvQ C) → Prog (C.withE E).AdvSig (C.AdvSig.R q)
  | .ro q => ask (S := (C.withE E).AdvSig) (.ro q)
  | .sign m r => ask (S := (C.withE E).AdvSig) (.sign m r)

abbrev Forger0 (C : Ctx) := PK C.P → C.Adv C.AdvSig (Bits × Signature C.P)
def atE (F : Forger0 C) : (C.withE E).Forger := fun pk => ((F pk).given E).lift (advTo E)

section
variable {S : Sig} (ro : Query → Prog S C.Ans)

theorem logged_maps (q s) : Maps (fun r => (r.1, st' E r.2)) (C.logged ro q s) ((C.withE E).logged ro q (st' E s)) := by
  unfold logged
  rw [show (st' E s).prog = s.prog from rfl]
  cases s.prog.lookup q
  · exact Maps.same _ fun _ => rfl
  · rfl

theorem run_maps {α β : Type} {φ : α → β} {p : Prog C.O α} {p'} (h : Maps φ p p') (s) :
    Maps (fun r => (φ r.1, st' E r.2)) (C.run ro p s) ((C.withE E).run ro p' (st' E s)) := by
  have := Maps.simulate (S := C.O) (logged_maps E ro) p s
  rw [h]; unfold Ctx.run
  rw [simulate_bind]; erw [this]; rw [bind_assoc']; rfl

theorem sampleUntil_eq (n) : (C.withE E).sampleUntil (S := S) n = C.sampleUntil n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sampleUntil, sampleUntil, ih]; rfl

theorem find_rec (l : List (Rec C)) (mu rho) :
    (l.map (rec' E)).find? (fun r => r.mu == mu && r.rho == rho) =
      (l.find? fun r => r.mu == mu && r.rho == rho).map (rec' E) := List.find?_map ..

theorem simSign_maps (pk) {b : Body C S} {b' : Body (C.withE E) S}
    (h : ∀ mu δ c1 c2 s, Maps (fun r => (tr' E r.1, st' E r.2)) (b mu δ c1 c2 s) (b' mu δ c1 c2 (st' E s))) (msg rho s) :
    Maps (fun r => (r.1, st' E r.2)) (C.simSign ro pk b msg rho s) ((C.withE E).simSign ro pk b' msg rho (st' E s)) := by
  simp only [simSign, bind_eq, pure_eq]
  refine (run_maps E ro (Maps.refl _) s).bind fun r => ?_
  simp only [st', find_rec]
  cases r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho
  · simp only [Option.map_none, sampleUntil_eq]
    refine Maps.same _ fun a1 => Maps.same _ fun a2 => Maps.same _ fun a3 =>
      (h _ _ _ _ { r.2 with signed := msg :: r.2.signed }).bind fun t => Maps.pure ?_
    simp only [st', List.any_map]; rfl
  · rfl

theorem candidates_eq (log) (l : List (Rec C)) :
    (C.withE E).candidates log ((l.map (rec' E)).map (·.masks)) = C.candidates log (l.map (·.masks)) := by
  unfold candidates
  congr 1; funext q; split
  · rfl
  · simp only [List.filter_map, List.map_map]; rfl
  · rfl
end

/-! ### Verification and the simulator -/

variable (C)
abbrev Rows := List (List (C.Key × C.Com))

def recTail (iv : Block) (δ : C.Chal) (coms : Vector C.Com C.P.tau) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (cmult : Vector (BitVec C.P.nmult) 10) (o : Rows C × List (List C.Stream)) : Prog C.O (Recon C) := do
  let com ← C.hashComs (C.openedComs δ coms o.1)
  let Y := C.verifierCols δ c o.2
  let h ← mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) (C.labels Y).zipIdx
  pure ⟨com, C.liftRows Y, C.verifierMasks δ cmult Y h, C.labels Y⟩

def reconstructO (iv : Block) (uh : BitVec (3 * C.P.lam)) (δ : C.Chal) (coms : Vector C.Com C.P.tau) (nodes : List C.Key)
    (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (cmult : Vector (BitVec C.P.nmult) 10) : C.Adv C.O (Recon C) :=
  (enc iv (openB C uh δ nodes)).bind fun o => up (recTail C iv δ coms c cmult o)

def verifyTail (pk : PK C.P) (mu : C.Mu) (σ : Signature C.P) (rc : Recon C) : Prog C.O Bool := do
  let δ : C.Chal := σ.ch3.setWidth _
  let ch1 ← C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta δ) σ.ut) σ.d) _
  let a0 := C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a
  let ch3 ← C.hash .H23 (C.z3 ch2 (a0 :: σ.a.toList) σ.ctr) C.P.lam
  pure (ch3 == σ.ch3)

def verifyO (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : C.Adv C.O Bool :=
  (up (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu => (up (C.hash .H4 (C.zH4 σ.ivpre mu) 128)).bind fun iv =>
    if !C.grindOk σ.ch3 then .pure false else (up (C.uhash iv)).bind fun uh =>
      if !C.openingOk (σ.ch3.setWidth _) σ.nodes.toList then .pure false else
        (reconstructO C iv uh (σ.ch3.setWidth _) σ.coms σ.nodes.toList σ.c σ.cmult).bind fun rc => up (verifyTail C pk mu σ rc)

def reopenO (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : C.Adv C.O (C.Mu × BitVec 128 × Rows C) :=
  (up (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu => (up (C.hash .H4 (C.zH4 σ.ivpre mu) 128)).bind fun iv =>
    (up (C.uhash iv)).bind fun uh => (enc iv (openB C uh (σ.ch3.setWidth _) σ.nodes.toList)).bind fun o => .pure (mu, iv, o.1)

def simBodyO (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) : C.Adv C.O (Transcript C) := do
  let ivpre ← bits 128
  let nodes ← vec (bits C.P.lam) (C.revealed δ).length
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let iv ← up (C.hash .H4 (C.zH4 ivpre mu) 128)
  let uh ← up (C.uhash iv)
  let rc ← reconstructO C iv uh δ coms nodes.toList c cmult
  pure { ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut
         vt := C.dTilde ch1 rc (C.delta δ) ut, d := d
         a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
         coms := coms, nodes := nodes.toList, labels := rc.labels }

variable {C}

theorem given_pure {S : Sig} {κ n} {α : Type} (a : α) (E : Cipher κ n) :
    (Prog.pure a : Prog (S.cipher κ n) α).given E = .pure a := rfl
theorem given_bits {S : Sig} {κ n} (m) (E : Cipher κ n) : (bits m : Prog (S.cipher κ n) _).given E = bits m := rfl
theorem given_vec {S : Sig} {κ n} {α : Type} (p : Prog (S.cipher κ n) α) (m) (E : Cipher κ n) :
    (vec p m).given E = vec (p.given E) m := lift_vec' ..

theorem reconstructO_maps (iv uh δ coms nodes c cmult) : Maps (rc' E) ((reconstructO C iv uh δ coms nodes c cmult).given E)
    ((C.withE E).reconstruct iv uh δ coms nodes c cmult) := by
  rw [reconstructO, given_bind, given_enc, ev_openB]
  simp only [pure_bind', given_up, recTail, reconstruct, bind_eq, pure_eq]
  exact Maps.same _ fun _ => Maps.same _ fun _ => rfl

theorem given_verifyO (pk msg σ) : (verifyO C pk msg σ).given E = (C.withE E).verify pk msg σ := by
  simp only [verifyO, verify, bind_eq, pure_eq, given_bind, given_up]
  congr 1; funext mu; congr 1; funext iv
  show _ = if (!C.grindOk σ.ch3) = true then _ else _
  split
  · rfl
  · rw [given_bind, given_up]; congr 1; funext uh
    show _ = if (!C.openingOk (σ.ch3.setWidth _) σ.nodes.toList) = true then _ else _
    split
    · rfl
    · rw [given_bind, reconstructO_maps E, bind_assoc']
      exact congrArg (Prog.bind _) (funext fun rc => given_up _ E)

theorem given_reopenO (pk msg σ) : (reopenO C pk msg σ).given E = (C.withE E).reopen pk msg σ := by
  simp only [reopenO, reopen, bind_eq, pure_eq, given_bind, given_up, given_enc, ev_openB, pure_bind', given_pure]
  rfl

theorem simBodyO_maps (pk mu δ c1 c2) :
    Maps (tr' E) ((simBodyO C pk mu δ c1 c2).given E) ((C.withE E).simBody pk mu δ c1 c2) := by
  simp only [simBodyO, simBody, bind_eq, pure_eq, given_bind, given_up, given_bits, given_vec, given_pure]
  iterate 10 refine Maps.same _ fun _ => ?_
  exact (reconstructO_maps E ..).bind fun _ => rfl

section counts
variable (hP : ParamsOK C.P)
include hP

theorem calls_reconstructO (iv uh δ coms nodes c cmult) : (reconstructO C iv uh δ coms nodes c cmult).Calls C.W :=
  (calls_enc (openB_count hP ..)).bind (m := 0) fun _ => calls_up _

theorem calls_verifyO (pk msg σ) : (verifyO C pk msg σ).Calls C.W := by
  refine AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => ?_
  split
  · trivial
  · refine AtMost.bind0 (calls_up _) fun _ => ?_
    split
    · trivial
    · exact (calls_reconstructO hP ..).bind (m := 0) fun _ => calls_up _

theorem calls_reopenO (pk msg σ) : (reopenO C pk msg σ).Calls C.W :=
  AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ =>
    (calls_enc (openB_count hP ..)).map _

theorem calls_simBodyO (pk mu δ c1 c2) : (simBodyO C pk mu δ c1 c2).Calls C.W := by
  simp only [simBodyO, bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_bits _ _) fun _ => ?_
  iterate 4 refine AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => ?_
  refine AtMost.bind0 (atMost_bits _ _) fun _ => ?_
  iterate 2 refine AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  exact AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => (calls_reconstructO hP ..).map _
end counts

/-! ### Runs -/

section runs
variable (C) {T T' : Sig} (ro : Query → Prog T C.Ans) (cip : CipherQ C.P.lam 128 → Prog T Block)

def runO {α : Type} (p : C.Adv C.O α) (st : St C) : Prog T (α × St C) :=
  p.simulate (ext (S := C.O) cip (C.logged ro)) st

def simRunO (pk : PK C.P) (body : Body C T) (F : Forger0 C) : Prog T ((Bits × Signature C.P × Bool) × St C) :=
  ((F pk).simulate (ext (S := C.AdvSig) cip (C.simOracles ro pk body)) {}).bind fun r =>
    (runO C ro cip (verifyO C pk r.1.1 r.1.2) r.2).bind fun v => .pure ((r.1.1, r.1.2, v.1), v.2)

variable {C} (g : (q : T.Q) → Prog T' (T.R q))

theorem runO_lift {α : Type} (p : C.Adv C.O α) (st) (hc : ∀ c, (cip c).lift g = .pure (E.answer c)) :
    (runO C ro cip p st).lift g = C.run (fun q => (ro q).lift g) (p.given E) st := by
  rw [runO, ext_lift, funext hc, ext_pure]; congr 1; funext q s; exact logged_lift g ro q s

/-- The forger and `verify` with the cipher fixed, still in the types of `C`. -/
def simRunE (pk : PK C.P) (body : Body C T) (F : Forger0 C) : Prog T ((Bits × Signature C.P × Bool) × St C) :=
  (((F pk).given E).simulate (C.simOracles ro pk body) {}).bind fun r =>
    (C.run ro ((C.withE E).verify pk r.1.1 r.1.2) r.2).bind fun v => .pure ((r.1.1, r.1.2, v.1), v.2)

theorem simRunO_lift (pk body F) (hc : ∀ c, (cip c).lift g = .pure (E.answer c)) :
    (simRunO C ro cip pk body F).lift g =
      simRunE E (fun q => (ro q).lift g) pk (fun mu δ c1 c2 st => (body mu δ c1 c2 st).lift g) F := by
  simp only [simRunO, simRunE, lift_bind, lift_pure, runO_lift E ro cip g _ _ hc, given_verifyO]
  rw [ext_lift, funext hc, ext_pure]
  congr 2
  funext q s
  cases q with
  | ro q => exact logged_lift g ro q s
  | sign m r => exact simSign_lift g ro pk body m r s

theorem simRunE_maps (pk F) {b : Body C T} {b' : Body (C.withE E) T}
    (h : ∀ mu δ c1 c2 s, Maps (fun r => (tr' E r.1, st' E r.2)) (b mu δ c1 c2 s) (b' mu δ c1 c2 (st' E s))) :
    Maps (fun r => (r.1, st' E r.2)) (simRunE E ro pk b F) ((C.withE E).simRun ro pk b' (atE E F)) := by
  simp only [simRunE, simRun, atE, bind_eq, pure_eq, simulate_lift]
  refine (Maps.simulate (φ := st' E) (fun q s => ?_) _ {}).bind fun r =>
    (run_maps E ro (Maps.refl _) r.2).bind fun _ => rfl
  cases q with
  | ro q => simp only [advTo]; rw [simulate_ask]; exact logged_maps E ro q s
  | sign m r => simp only [advTo]; rw [simulate_ask]; exact simSign_maps E ro pk h m r s

variable {ro cip} {p' : T.Q → Bool}

theorem atMost_runO {α : Type} (hro : ∀ q, AtMost p' (ro q) 0) {b t} (hc : ∀ c, AtMost p' (cip c) b)
    {p : C.Adv C.O α} (hp : p.Calls t) (st) : AtMost p' (runO C ro cip p st) (b * t) := by
  have := atMost_ext (S := C.O) (P := fun _ => false) (a := 0) (m := 0) (h := C.logged ro)
    (fun q s => atMost_logged (P := fun _ => false) hro q s) hc
    (asks_false p) hp st
  simpa [runO] using this

theorem atMost_simRunO (hP : ParamsOK C.P) (hro : ∀ q, AtMost p' (ro q) 0) {a b qs t} (hc : ∀ c, AtMost p' (cip c) b)
    {pk body} (hb : ∀ mu δ c1 c2 st, AtMost p' (body mu δ c1 c2 st) a) {F : Forger0 C}
    (h1 : (F pk).Asks C.isSign qs) (h2 : (F pk).Calls t) :
    AtMost p' (simRunO C ro cip pk body F) (a * qs + b * t + b * C.W) := by
  refine (atMost_ext (S := C.AdvSig) (fun q s => ?_) hc h1 h2 _).bind fun _ =>
    (atMost_runO hro hc (calls_verifyO hP _ _ _) _).map _
  cases q with
  | ro q => exact atMost_logged (P := fun _ => false) hro q s
  | sign m r =>
    simpa [isSign, simOracles] using atMost_simSign (P := fun _ => false) (n20 := 0) hro (fun _ => atMost_false _ _) hb m r s
end runs

/-! ### The forgers -/

def adaptO (det : Bool) (A : C.IForger) : Forger0 C := fun pk =>
  ((A pk).lift (both (S := C.WSig) (fun q => up (C.adaptQuery det q)) cipAsk)).bind fun r =>
    .pure (r.1, Signature.read C.P r.2)

def guardO (F : Forger0 C) : Forger0 C := fun pk =>
  ((F pk).simulate (ext (S := C.AdvSig) cipAsk fun q s => up (C.recordSigs q s)) []).bind fun r =>
    .pure (r.1.1, if r.2.contains (r.1.1, some r.1.2) then { r.1.2 with ch3 := BitVec.allOnes _ } else r.1.2)

theorem atE_adaptO (det A) : atE E (adaptO det A) = (C.withE E).adapt det fun pk => (A pk).given E := by
  funext pk
  simp only [atE, adaptO, adapt, given_lift, lift_bind, lift_lift, lift_pure]
  congr 2; funext q
  cases q with
  | inr c => rfl
  | inl q =>
    simp only [both]; rw [← given_lift, given_up]
    cases q with
    | ro q => exact lift_ask _ _
    | sign m => cases det <;> rfl

theorem atE_guardO (F) : atE E (guardO F) = (C.withE E).guard (atE E F) := by
  funext pk
  simp only [atE, guardO, Ctx.guard, bind_eq, pure_eq, given_bind, given_pure, lift_bind, lift_pure, simulate_lift]
  congr 1
  rw [given_lift, ext_lift, ← ext_pure]
  congr 2; funext q s
  rw [← given_lift, given_up]
  cases q <;> rfl

def Bounded0 (F : Forger0 C) (qs t : Nat) : Prop := ∀ pk, (F pk).Asks C.isSign qs ∧ (F pk).Calls t

theorem adaptO_bounded {A : C.IForger} {Q qs t} (h : C.IBounded A Q qs t) (det) : Bounded0 (adaptO det A) qs t := fun pk => by
  refine ⟨AtMost.map (AtMost.lift (S := C.WSig.cipher _ _) (fun q => ?_) (h pk).2.1) _,
    AtMost.map (AtMost.lift (S := C.WSig.cipher _ _) (fun q => ?_) (h pk).2.2) _⟩
  · cases q with
    | inl q => exact asks_up (atMost_adaptQuery det (p := WQ.isSign) (p' := C.isSign) (fun _ => rfl) (fun _ _ => rfl) q)
    | inr c => exact atMost_ask (S := C.AdvSig.cipher _ _) _
  · cases q with
    | inl q => exact calls_up _
    | inr c => exact atMost_ask (S := C.AdvSig.cipher _ _) _

theorem guardO_bounded {F : Forger0 C} {qs t} (h : Bounded0 F qs t) : Bounded0 (guardO F) qs t := fun pk => by
  have a := atMost_ext (S := C.AdvSig) (T := C.AdvSig.cipher _ 128) (p' := Sum.elim C.isSign fun _ => false) (a := 1) (b := 0)
    (c := cipAsk) (h := fun q s => up (C.recordSigs q s))
    (fun q s => asks_up (by cases q <;> exact (atMost_ask (S := C.AdvSig) _).map _))
    (fun _ => atMost_ask (S := C.AdvSig.cipher _ _) _) (h pk).1 (h pk).2 []
  have b := atMost_ext (S := C.AdvSig) (T := C.AdvSig.cipher _ 128) (p' := Sum.isRight) (a := 0) (b := 1)
    (c := cipAsk) (h := fun q s => up (C.recordSigs q s)) (fun q s => by rw [ite_self]; exact calls_up _)
    (fun _ => atMost_ask (S := C.AdvSig.cipher _ _) _) (h pk).1 (h pk).2 []
  exact ⟨AtMost.map (by simpa using a) _, AtMost.map (by simpa using b) _⟩

end Faest.Ideal.Forge
