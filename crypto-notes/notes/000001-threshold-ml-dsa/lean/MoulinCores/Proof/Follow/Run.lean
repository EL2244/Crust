import MoulinCores.Proof.Follow.Before
import MoulinCores.Proof.Honest.Run

/-! # The run beside corrupt signers, as a whole -/
noncomputable section
namespace MoulinCores.Follow
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
variable {p : Profile} (v : Choices p) (S : Finset p.Party) (z₀ : Vec 5 Fq)

def outputBy (k : Public) (msg : Bytes) (w : High) : Adversary p (Option Sig) := do
  let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
  let some (some z) ← ask (.act 2 (.ask 0)) | pure none
  let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
  let σ := signature k ct c w (z + z₀)
  pure (if ← accepts hash 55 k.pk msg σ then some σ else none)
def restBy (k : Public) (msg : Bytes) (w : High) : Adversary p (Option Sig) := do
  all S 2 (.hear 0 · w)
  (List.range (p.last + 1)).forM fun _ => stage S 2
  all S 2 (.release 0)
  outputBy z₀ k msg w
def secondBy (k : Public) (msg : Bytes) : Adversary p (Option Sig) := do restBy S z₀ k msg ((← topAll S 2 msg).getLastD 0)

/-- The summed noise, the terms and the value `R` of the corrupt signers. -/
def noiseOf (help : List (Pair × Vec 6 Fq)) : Pair := (help.map (·.1)).sum
def termsOf (help : List (Pair × Vec 6 Fq)) : List (Vec 6 Fq) := help.map (·.2)
def offsetOf (A : Mat) (help : List (Pair × Vec 6 Fq)) : Vec 6 Fq := image A (noiseOf help) - (termsOf help).sum

theorem drive_eq (C : Finset p.Party) (help : List (Pair × Vec 6 Fq)) (msg : Bytes) : drive C v help msg = ask .key >>= fun
    | some k => firstBy v (hon v C) (offsetOf k.1.2 help) (termsOf help) >>= fun _ => secondBy (hon v C) (modq (noiseOf help).1) k msg
    | none => pure none := by
  simp only [drive, firstBy, makeKit, makeNonce, tryBy, secondBy, restBy, topAll, batch, LawfulMonad.bind_assoc, pure_bind]
  congr 1; funext k; cases k <;> rfl

variable {v S z₀} {C : Finset p.Party} {H : Bytes → Out} {key : Key} {N : Counts} {k : Public} {msg : Bytes} {ans : Answers p}
theorem keeps_outputBy (w : High) : Keeps H key N C (outputBy (p := p) z₀ k msg w) := by
  refine (Keeps.act 2 (x := .ask 0) trivial).bind fun r => ?_
  rcases r with _ | _ | z
  · exact .pure _
  · exact .pure _
  · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    repeat refine (Keeps.hash _).bind fun _ => ?_
    exact .pure _
theorem keeps_restBy (w : High) : Keeps H key N C (restBy S z₀ k msg w) :=
  .bind (keeps_all 2 fun _ => by trivial) fun _ => .bind (.forM (fun _ => .bind (.mapM (fun _ => .map (.act 2 (by trivial)) _) _) fun _ =>
    keeps_all 2 fun _ => by trivial) _) fun _ => .bind (keeps_all 2 fun _ => by trivial) fun _ => keeps_outputBy w
theorem calm_secondBy : All Calm (secondBy S z₀ k msg) := by
  have st : All Calm (stage S 2) := by
    unfold stage
    refine (All.mapM (fun j => (calm_ask (x := .act 2 (.open 0 j (0, 0))) fun h => h).map _) _).bind fun r => calm_all _ _ fun _ h => ?_
    exact h
  unfold secondBy restBy topAll
  refine (All.mapM (fun j => (calm_ask (x := .act 2 (.top 0 j msg)) fun h => h).map _) _).bind fun o =>
    (calm_all S 2 (x := (.hear 0 · _)) fun _ h => h).bind fun _ => (All.forM (fun _ => st) _).bind fun _ =>
    (calm_all S 2 (x := .release 0) fun _ h => h).bind fun _ => (calm_ask (x := .act 2 (.ask 0)) fun h => h).bind fun r => ?_
  rcases r with _ | _ | z
  · exact .pure _
  · exact .pure _
  · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    repeat refine (calm_hash _).bind fun _ => ?_
    exact .pure _

variable (H key msg) in
/-- The signature of the values in the vault, with the further noise `y`. -/
def sigBy (V : Vault p) (y : Pair) : Sig := signature key.pub (commitment H key.pub.pk msg (V.tries (2, 0)).arc) (chal H key msg V) (V.tries (2, 0)).arc
  (modq (((V.tries (2, 0)).noise + y).1 + scale (chal H key msg V) key.2.1))
variable (H key msg) in
def PassBy (V : Vault p) (y : Pair) : Prop := Admitted (chal H key msg V) ∧ (∀ i, p.Inside i (V.low key (2, 0) (chal H key msg V) i)) ∧
  (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := chal H key msg V, kit := (0, 0) }) ∧ Valid H key.pub.pk msg (sigBy H key msg V y)

theorem det_outputBy {V : Vault p} {y : Pair} {B : Book p} (g1 : B.key = some key.pub) (g2 : B.requests[2]? = some (reqOn v none))
    (g3 : (2, 0) ∉ B.asked) (g4 : B.tests = 0) (g5 : B.agreed (2, 0) = some (lastView 2 key msg V (chal H key msg V))) (hN : 1 ≤ N.tests)
    (hb : (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := chal H key msg V, kit := (0, 0) }))
    (hv : Valid H key.pub.pk msg (sigBy H key msg V y)) :
    ∃ B', Det H key N C V (outputBy (modq y.1) key.pub msg (V.tries (2, 0)).arc) B B' (some (sigBy H key msg V y)) := by
  obtain ⟨c, ec⟩ : ∃ c, chal H key msg V = c := ⟨_, rfl⟩
  rw [ec] at g5 hb
  have ez : modq ((V.tries (2, 0)).noise.1 + scale c key.2.1) + modq y.1 = modq (((V.tries (2, 0)).noise + y).1 + scale c key.2.1) := by
    rw [← modq_add, Prod.fst_add, add_right_comm]
  refine ⟨{ B with asked := insert (2, 0) B.asked, tests := B.tests + 1 },
    Det.bind (a := some (some (modq ((V.tries (2, 0)).noise.1 + scale c key.2.1))))
    (B' := { B with asked := insert (2, 0) B.asked, tests := B.tests + 1 }) (.step ?_) ?_⟩
  · have e : (lastView 2 key msg V c).mask = V.masked key (2, 0) { msg, chal := c, kit := (0, 0) } := masked_congr rfl rfl
    have hb' : (V.kits (lastView 2 key msg V c).kit).Passes p.k (lastView 2 key msg V c).mask := by rw [e]; exact hb
    have ans : Vault.answer key (.verdict (2, 0) (lastView 2 key msg V c)) V = pure (some (modq ((V.tries (2, 0)).noise.1 + scale c key.2.1)), V) := by
      simp only [Vault.answer, if_pos hb']; rfl
    rw [step_act g1 g2, Book.act]
    simp only [g5]
    rw [if_pos ⟨g3, by omega⟩, Functor.map_map, map_eq_pure_bind,
      law_vault (r := some (modq ((V.tries (2, 0)).noise.1 + scale c key.2.1))) ans]
    rfl
  · subst ec
    simp only [digest, challengeOf, LawfulMonad.bind_assoc, pure_bind, ez]
    iterate 4 refine (Det.hash V _ _).bind ?_
    refine (det_accepts hv _).bind ?_
    rw [if_pos trivial]
    exact .pure _ _ _

theorem secondBy_ends (ok : p.Ok) (hC : #C ≤ p.f) (hN : 1 ≤ N.tests) {B : Book p} (h : Ready v 2 C none key.pub B) (V : Vault p) (y : Pair) :
    ∀ x ∈ (lawWith (host H key N C) (secondBy (hon v C) (modq y.1) key.pub msg) (B, V)).support, x.2.2 = V ∧ msg ∈ x.2.1.signed ∧
      (PassBy H key msg V y → x.1 = some (sigBy H key msg V y)) := by
  intro x hx
  obtain ⟨B₂, o, s₂, ho, hs, h₂, fr, l₂⟩ := det_topAll (H := H) (key := key) (N := N) (C := C) (msg := msg) h (hon_nonempty ok hC) V
  rw [secondBy, lawWith_seq, s₂] at hx
  replace hx := PMF.pure_bind _ _ ▸ hx
  simp only [ho] at hx
  have := keeps_restBy _ B₂ V x hx
  refine ⟨this.1, this.2 hs, fun ⟨c1, c2, c3, c4⟩ => ?_⟩
  obtain ⟨B₁, s₁, h₁⟩ := det_hear (N := N) (C := C) h₂ l₂ rfl c1
  obtain ⟨B₃, s₃, h₃⟩ := det_stages (N := N) (C := C) ok hC h₁ c2
  obtain ⟨B₄, s₄, g1, g2, g3, g4, g5⟩ := det_release (N := N) (C := C) ok hC h₃
  obtain ⟨B₅, s₅⟩ := det_outputBy (C := C) g1 g2 g3 g4 g5 hN c3 c4
  have s : Det H key N C V (restBy (hon v C) (modq y.1) key.pub msg (V.tries (2, 0)).arc) B₂ B₅ _ := s₁.bind (s₃.bind (s₄.bind s₅))
  rw [s] at hx
  rw [(PMF.mem_support_pure_iff _ _).1 hx]

variable (v key) in
/-- The calls of the vault before the message. -/
def before (C : Finset p.Party) (help : List (Pair × Vec 6 Fq)) : OnVault p Unit :=
  items v >>= fun _ => roundsBy v (hon v C) (offsetOf key.1.2 help) (termsOf help)

/-- **The form of the run.** -/
theorem drive_law (ok : p.Ok) (al : Alike key ans) (hC : #C ≤ p.f) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests)
    (hu : ∑ j ∈ hon v C, v.points.unit j = 1) (ht : KeyTest key.2.1) (H : Bytes → Out) (help : List (Pair × Vec 6 Fq)) (msg : Bytes) :
    ∃ tail : Vault p → PMF ((Option Sig × Book p) × Vault p),
    fixed H ((around C N (drive C v help msg)).serve (Hash.besideHost ans) {}) =
      (lawWith ans (before v key C help) {}).bind (fun r => tail r.2) ∧
    ∀ V, ∀ r ∈ (tail V).support, r.2 = V ∧ msg ∈ r.1.2.signed ∧
      (PassBy H key msg V (noiseOf help) → r.1.1 = some (sigBy H key msg V (noiseOf help))) := by
  obtain ⟨B₁, h₁, s₁⟩ := seg_firstBy (offsetOf key.1.2 help) (termsOf help) (H := H) (k := key.pub) (N := N) ok al hu (hon_nonempty ok hC) hN
  refine ⟨fun V => (lawWith (host H key N C) (secondBy (hon v C) (modq (noiseOf help).1) key.pub msg) (B₁, V)).map
    fun r => ((r.1, r.2.1), r.2.2), ?_, fun V r hr => ?_⟩
  · rw [fixed_serve, Honest.around_eq, lawWith_serve]
    show (lawWith (hostBy H ans N C) _ _).map _ = _
    rw [drive_eq, lawWith_seq, (calm_ask (x := .key) fun h => h).law (host_eq ok al), det_key ht]
    refine (congrArg _ (PMF.pure_bind _ _)).trans ?_
    dsimp only
    rw [lawWith_seq]
    erw [s₁]
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => congrArg _ (calm_secondBy.law (host_eq ok al) _))
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact secondBy_ends ok hC hN' h₁.ready V _ x hx

end MoulinCores.Follow
