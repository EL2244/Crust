import Refine.RimeStamped.Abs
import Refine.Rime87.Proof.Eval
/-! # The steps of a session at fixed functions

Each step of the model's session is given as an expression in the values of the hashes and of F. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Common Finset Function Stamped
open MaskedForm.Tie (value_bind value_via value_each value_map value_pure value_ite)
attribute [local irreducible] Streamed.offsetOf Streamed.digitsOf narrow challenge pointAt aim take
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) {δ α β : Type}
variable (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ)

/-- A program of the signer that holds a, on the fresh bytes v. -/
def runS (z : Z ρ (φ.world87 κ) α) : α :=
  value (oracle O) v ((z.via (Streamed.flows ρ (φ.world87 κ)).route).via (a.answer (T := T φ κ)))
theorem step_eq (x : Req ρ (φ.world87 κ)) (s) : step O g a v x s = runS O a v (Stamped.step g a.toShare ⟨true, true, fun _ => true⟩ x s) := rfl
theorem runS_pure (x : α) : runS O a v (pure x) = x := rfl
theorem runS_bind (z : Z ρ (φ.world87 κ) α) (f : α → Z ρ (φ.world87 κ) β) : runS O a v (z >>= f) = runS O a v (f (runS O a v z)) := by
  simp only [runS, value_via, value_bind]
theorem runS_map (f : α → β) (z : Z ρ (φ.world87 κ) α) : runS O a v (f <$> z) = f (runS O a v z) := runS_bind O a v z _
theorem runS_each (n : ℕ) (f : Fin n → Z ρ (φ.world87 κ) α) : runS O a v (each n f) = fun i => runS O a v (f i) := by
  simp only [runS, value_via, value_each]
theorem runS_ite (p : Prop) [Decidable p] (x y : Z ρ (φ.world87 κ) α) :
    runS O a v (if p then x else y) = if p then runS O a v x else runS O a v y := by split <;> rfl
theorem runS_sample (p : PMF δ) : runS O a v (sample p) = v := dif_pos rfl
theorem runS_H (y : Stamped.Point ρ (φ.world87 κ)) : runS O a v (Stamped.H y) = (Streamed.flows ρ (φ.world87 κ)).read y (hs O y) := rfl
theorem runS_own (u : Use) : runS O a v (own u) = Prf.use φ.F a.rootKey u := rfl
theorem runS_fips (y : Bytes) : runS O a v (fips y) = fipsAt O y := rfl
theorem value_hf (y : Bytes) : value (oracle O) v (hf y) = fipsAt O y := rfl

/-! ## Offer, Commit and Bind -/
theorem runS_offer (f : Seed) : runS O a f Stamped.offer = hs O (.handle f) := by
  unfold Stamped.offer; rw [runS_bind, runS_sample]; rfl
theorem step_offer (f : Seed) (s) : step O g a f .offer s = (some (hs O (.handle f)), { s with offer := some (hs O (.handle f)) }, [.offer]) := by
  rw [step_eq]; simp only [Stamped.step, if_true]; rw [runS_bind, runS_offer]; rfl
/-- The token, the draws, and the commitment that they give. -/
def tauAt (u : Dig) (salt : Key) (S : SignerSet (G φ κ)) : Dig := hs O (.token g.gid a.i u salt S)
def drawAt (tau : Dig) (j : Fin ρ.slots) : Option Pair := ρ.draw j (Prf.use φ.F a.rootKey (.nonce (hs O (.nonce tau j))))
def tokenAt (u : Dig) (salt : Key) (S : SignerSet (G φ κ)) (b : Body ρ) : Token ρ (φ.world87 κ) :=
  let tau := tauAt O g a u salt S; let sd : Seed := Prf.use φ.F a.rootKey (.seed tau)
  ⟨u, S, tau, sd, (hs O (.commit g.gid a.i sd)).1, b⟩
theorem step_commit (f : Seed) (u : Dig) (salt : Key) (S : SignerSet (G φ κ)) (hi : a.i ∈ S.1) :
    step O g a f (.commit u salt S) ⟨some u, none⟩ = (Body.of (drawAt O a (tauAt O g a u salt S))).elim (none, ⟨none, none⟩, [.commit]) fun b =>
      (some ((tokenAt O g a u salt S b).cm, shown g.A b, hs O (.handle f)),
        ⟨some (hs O (.handle f)), some (tokenAt O g a u salt S b, none)⟩, [.offer, .commit]) := by
  rw [step_eq]; simp only [Stamped.step]
  rw [if_pos ⟨trivial, hi, trivial, trivial⟩, runS_bind, runS_bind, runS_each]
  erw [show (fun j => runS O a f (Stamped.H (.nonce (runS O a f (Stamped.H (.token g.gid a.i u salt S))) j) >>= fun lab => ρ.draw j <$> own (.nonce lab))) =
    drawAt O a (tauAt O g a u salt S) from funext fun j => by rw [runS_bind, runS_map]; rfl]
  cases Body.of (drawAt O a (tauAt O g a u salt S)) with
  | none => rfl
  | some b => dsimp only; rw [runS_bind, runS_bind, runS_bind, runS_offer]; rfl
theorem step_bind (k : Token ρ (φ.world87 κ)) (cms : Fin ρ.n → Dig) (total : Wh ρ) :
    step O g a v (.bind k.u cms total) ⟨none, some (k, none)⟩ =
      if cms a.i = k.cm then (some k.sd, ⟨none, some (k, some ⟨cms, total⟩)⟩, []) else (none, ⟨none, none⟩, []) := by
  rw [step_eq]; simp only [Stamped.step, runS_pure, if_true]

/-! ## Sign -/
def maskAt (S : Finset (Fin ρ.n)) (lab : Dig) (j : Fin ρ.n) : Vec 7 Fq :=
  if j ∈ S.erase a.i then maskOf (Prf.use φ.F (a.pairKeys j) (.mask (pairNumber (G := G φ κ) a.i j) lab)) else 0
def masksAt (S : Finset (Fin ρ.n)) (lab : Dig) : Vec 7 Fq := ∑ j, if a.i < j then maskAt a S lab j else -maskAt a S lab j
theorem runS_masks (S : SignerSet (G φ κ)) (lab : Dig) : runS O a v (masks a.toShare S lab) = masksAt a S.1 lab := by
  simp only [masks, runS_bind, runS_each, runS_pure, runS_ite, runS_map]; rfl
def acceptsAt (S : SignerSet (G φ κ)) (tk lb : Dig) (k : Fin ρ.K) (ch : Challenge) (y : Pair) : Bool :=
  accept ρ.Z ρ.L ρ.lnMZ ch (shareOf a.E a.i S) y (Prf.use φ.F a.rootKey (.coins (hs O (.coin tk lb k))))
def shareAt (b : Token ρ (φ.world87 κ)) (lb : Dig) (k : Fin ρ.K) (u : Digits ρ) (ch : Challenge) : Option (Vec 7 Fq) :=
  if acceptsAt O a b.S b.tau lb k ch (b.body.x k) then
    some (bare b.body k u ch (shareOf a.E a.i b.S) + masksAt a b.S.1 (hs O (.mask lb k))) else none
theorem runS_share (b : Token ρ (φ.world87 κ)) (lb : Dig) (k : Fin ρ.K) (u : Digits ρ) (ch : Challenge) :
    runS O a v (share a.toShare b lb k u ch) = shareAt O a b lb k u ch := by
  simp only [share, runS_bind, runS_pure, runS_ite, runS_masks]; rfl
/-- The label of the challenges. -/
def labelAt (ssid : Dig) (p : Fin ρ.K → Option Pick) : Dig :=
  hs O (.challenges ssid fun k => (p k).elim (List.replicate 64 0) (·.ctilde))
variable (k : Token ρ (φ.world87 κ)) (c : Batch ρ) (y : Asked ρ)
/-- Each seed opens its commitment. -/
def Opens (S : SignerSet (G φ κ)) : Prop := ∀ j ∈ S.1, (hs O (.commit g.gid j (y.sd j))).1 = c.cms j
/-- The secret coin that ends a session. -/
def quits : Bool := Mldsa87.low (n := 48) ρ.eb (Prf.use φ.F a.rootKey (.abort k.tau))
/-- At these functions the coin ends no session. The witnesses use this at toy functions; KMACXOF256 is not meant. -/
def Stays (φ : Fns) (ρ : Row) : Prop := ∀ K lab, Mldsa87.low ρ.eb (Prf.use φ.F K (.abort lab)) = false
/-- The responses, where the coin does not end the session. -/
def answersAt (j : Fin ρ.K) : Option (Vec 7 Fq) := (pickAt O g k.S c y j).bind fun x =>
  shareAt O a k (labelAt O (sessionOf O g k.S c y) (pickAt O g k.S c y)) j (digitsAt O g k.S c y j) x.c
/-- The notes of such a session. -/
def notesAt : List (Note (G φ κ)) := [.bind k.S (sessionOf O g k.S c y) (format (stamped O g k.S c y) y.msg),
  .answer (sessionOf O g k.S c y) ((List.finRange ρ.K).filterMap fun j =>
    (answersAt O g a k c y j).bind fun _ => (pickAt O g k.S c y j).map (j.val, ·.point))]
theorem runS_pick (p : Bytes) : runS O a v (pick fips ρ.filt p) = value (oracle O) () (pick hf ρ.filt p) := by
  unfold pick
  rw [runS_bind, runS_map, runS_bind, runS_pure, value_bind, value_map, value_bind, value_pure, runS_fips, runS_fips, value_hf, value_hf]
theorem runS_offset (D mu : Dig) (j : Fin ρ.K) : runS O a v (Stamped.H (.offset D mu j)) = Streamed.offsetOf (hs O (.offset D mu j)) := rfl
theorem runS_challenges (ct : Dig) (p : Fin ρ.K → Option Pick) :
    runS O a v (Stamped.H (.challenges ct fun k => (p k).elim (List.replicate 64 0) (·.ctilde))) = labelAt O ct p := rfl
set_option maxRecDepth 20000 in
theorem step_sign (hc : y.ctx.length ≤ 189) (hm : y.msg.length ≤ ρ.most) :
    step O g a v (y.req k.u) ⟨none, some (k, some c)⟩ = if Opens O g c y k.S ∧ Passes O g k.S c y then
      if quits a k then (some fun _ => none, ⟨none, none⟩, []) else (some (answersAt O g a k c y), ⟨none, none⟩, notesAt O g a k c y)
    else (none, ⟨none, none⟩, []) := by
  rw [step_eq]; simp only [Stamped.step]
  rw [if_pos ⟨trivial, hc, hm⟩, runS_bind, runS_each]
  generalize ho : (fun j => runS O a v (if j ∈ k.S.1 then Stamped.H (.commit g.gid j (y.sd j)) else pure (c.cms j, 0))) = o
  have eo (j) : o j = if j ∈ k.S.1 then hs O (.commit g.gid j (y.sd j)) else (c.cms j, 0) := by rw [← ho]; dsimp only; rw [runS_ite]; rfl
  have op : (∀ j, (o j).1 = c.cms j) ↔ Opens O g c y k.S :=
    ⟨fun h j hj => by have := h j; rwa [eo, if_pos hj] at this, fun h j => by rw [eo]; split; exacts [h j ‹_›, rfl]⟩
  rw [runS_ite]
  by_cases h1 : Opens O g c y k.S
  swap
  · rw [if_neg (mt op.1 h1), if_neg fun h => h1 h.1]; rfl
  rw [if_pos (op.2 h1), runS_bind]
  have eD : runS O a v (Stamped.H (.stamp g.gid k.S (c.cms ·) c.total fun j => (o j).2)) = digestOf O g k.S c y := by
    rw [show (fun j : k.S.1 => (o j).2) = fun j : k.S.1 => (hs O (.commit g.gid j (y.sd j))).2 from funext fun j => by rw [eo, if_pos j.2]]; rfl
  rw [eD, runS_bind]
  have eM : runS O a v (muOf fips g.pk (format ((digestOf O g k.S c y).bytes ++ y.ctr.bytes ++ y.ctx) y.msg)) = muAt O g k.S c y := by
    simp only [muAt, muOf, runS_bind, runS_pure, runS_fips, value_bind, value_pure, value_hf]; rfl
  rw [eM, runS_bind, runS_ite]
  erw [show runS O a v (Stamped.H (.session (digestOf O g k.S c y) (muAt O g k.S c y))) = sessionOf O g k.S c y from rfl]
  by_cases h2 : Mldsa87.low ρ.wb (sessionOf O g k.S c y) = true
  swap
  · rw [if_neg h2, if_neg fun h => h2 h.2.1]; rfl
  rw [if_pos h2, runS_bind, runS_each]
  erw [show (fun j => runS O a v (Stamped.H (.digits (digestOf O g k.S c y) (muAt O g k.S c y) j))) = digitsAt O g k.S c y from rfl]
  rw [runS_ite]
  by_cases h3 : narrow (digitsAt O g k.S c y) = true
  swap
  · rw [if_neg fun h => h3 h.1, if_neg fun h => h3 h.2.2]; rfl
  rw [if_pos ⟨h3, trivial⟩, if_pos ⟨h1, h2, h3⟩, runS_bind, runS_ite]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  have eA : runS O a v (answers g a.toShare k c.total (digestOf O g k.S c y) (muAt O g k.S c y) (sessionOf O g k.S c y) (digitsAt O g k.S c y)) =
      (pickAt O g k.S c y, answersAt O g a k c y) := by
    have eP : runS O a v (each ρ.K fun j => do
        pick fips ρ.filt (pointAt g.A ρ.hidden (muAt O g k.S c y) (aim g.A (partsOf c.total) j
          (← Stamped.H (.offset (digestOf O g k.S c y) (muAt O g k.S c y) j)) (digitsAt O g k.S c y j)))) = pickAt O g k.S c y := by
      rw [runS_each]; funext j
      rw [runS_bind, runS_pick, runS_offset, pickAt, aimAt, offsetAt]
    unfold answers
    rw [runS_bind, eP, runS_bind, runS_challenges, runS_bind, runS_each, runS_pure]
    refine Prod.ext rfl (funext fun j => ?_)
    unfold answersAt
    dsimp only
    cases pickAt O g k.S c y j
    · rfl
    · rw [Option.elim_some, runS_share, Option.bind_some]
  rw [runS_bind, eA]; rfl
/-- The digest of a batch reads the seeds of the signers alone. -/
theorem digestOf_congr (S : SignerSet (G φ κ)) {y y' : Asked ρ} (h : ∀ j ∈ S.1, y.sd j = y'.sd j) :
    digestOf O g S c y = digestOf O g S c y' := by
  unfold digestOf; congr 2; funext j; rw [h j j.2]
end Rime.Mldsa87.StampedTie
