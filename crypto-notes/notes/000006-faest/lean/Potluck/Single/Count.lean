import Potluck.Single.Defer
import Faest.Proof.SimCount
import Faest.Proof.G2SimLift
/-! Query counts of the game and of the simulated signer. -/
namespace Faest.Single
open Prog hiding pure bind
open Ctx (tg hasTag)
variable {C : Ctx} {τ α β ο : Type} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat} {t : Tag} {S S' : Sig}

namespace Count
open Defer

theorem bind0 {p : S.Q → Bool} {a : Prog S α} {f : α → Prog S β} {m : Nat} (h : AtMost p a 0)
    (hf : ∀ x, AtMost p (f x) m) : AtMost p (a.bind f) m := (h.bind hf).mono (by omega)

theorem vec0 {p : S.Q → Bool} {a : Prog S α} (h : AtMost p a 0) (m : Nat) : AtMost p (vec a m) 0 := atMost_vec h m

theorem never (a : Prog S α) : AtMost (fun _ => false) a 0 := by
  induction a with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih => exact ih

theorem orStop {p : S.Q → Bool} {c : Prop} [Decidable c] {x : α} {a : Prog S α} {n} (h : AtMost p a n) :
    AtMost p (if c then .pure x else a) n := by split; trivial; exact h

theorem via {P : Query → Bool} {p' : SignerQ C τ → Bool} (hp' : ∀ q, p' (.ro q) = P q) {p : Prog C.O α} {n}
    (h : AtMost (S := C.O) P p n) : AtMost (S := SignerSig C τ) p' (viaRO C p) n :=
  h.lift fun q => by rw [← hp']; exact atMost_ask (S := SignerSig C τ) (p := p') (.ro q)

theorem countP_set {l : List (Option τ)} {j x} (h : l.getD j none = some x) :
    l.countP Option.isSome = (l.set j none).countP Option.isSome + 1 := by
  induction l generalizing j with
  | nil => simp at h
  | cons y l ih =>
    cases j with
    | zero => rw [List.getD_cons_zero] at h; subst h; simp
    | succ j => rw [List.getD_cons_succ] at h; simp only [List.set_cons_succ, List.countP_cons, ih h]; omega

theorem served {P : Query → Bool} {p' : SignerQ C τ → Bool} (hp' : ∀ q, p' (.ro q) = P q) {pk} {cd cp cf : Nat}
    (hd : ∀ msg, AtMost (S := C.O) P (C.digest pk msg) cd) (hp : AtMost (S := SignerSig C τ) p' (askPre C τ) cp)
    (hf : ∀ t mu, AtMost (S := SignerSig C τ) p' (askFin C t mu) cf)
    {p₁ : C.PreQ → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q) {X : Prog C.PreSig α} {n}
    (h₁ : AtMost (S := C.PreSig) p₁ X n) (h₂ : X.AtMost Ctx.PreQ.isSign qs) (h₃ : X.AtMost Ctx.PreQ.isPre qp)
    (b : Book C τ) : AtMost (S := SignerSig C τ) p' (X.simulate (serve C pk) b)
      (n + (cd + cp + cf) * qs + (cd + cp + cf) * qp + (cd + cf) * b.presigs.countP Option.isSome) := by
  induction X generalizing n qs qp b with
  | pure a => trivial
  | unif m k ih => exact fun i => ih i (h₁ i) (h₂ i) (h₃ i) b
  | query x k ih =>
    obtain ⟨a₁, b₁⟩ := (atMost_query (S := C.PreSig)).1 h₁
    obtain ⟨a₂, b₂⟩ := (atMost_query (S := C.PreSig)).1 h₂
    obtain ⟨a₃, b₃⟩ := (atMost_query (S := C.PreSig)).1 h₃
    have b₁' := fun r => (b₁ r).mono (n' := n) (by split <;> omega)
    have go {c n' qs' qp' l} (hc : AtMost (S := SignerSig C τ) p' (serve C pk x b) c)
        (hl : All (fun r => r.2.presigs.countP Option.isSome = l) (serve C pk x b))
        (e₁ : ∀ r, AtMost (S := C.PreSig) p₁ (k r) n') (e₂ : ∀ r, (k r).AtMost Ctx.PreQ.isSign qs')
        (e₃ : ∀ r, (k r).AtMost Ctx.PreQ.isPre qp') :
        AtMost (S := SignerSig C τ) p' ((Prog.query (S := C.PreSig) x k).simulate (serve C pk) b)
          (c + (n' + (cd + cp + cf) * qs' + (cd + cp + cf) * qp' + (cd + cf) * l)) :=
      hc.bind_on hl fun r hr => hr ▸ ih r.1 (e₁ _) (e₂ _) (e₃ _) r.2
    cases x with
    | ro y =>
      refine (go (qs' := qs) (qp' := qp) (l := b.presigs.countP Option.isSome)
        ((atMost_ask (S := SignerSig C τ) (p := p') (.ro y)).map _) (fun _ => rfl) b₁ b₂ b₃).mono ?_
      rw [hp', ← hp₁]
      split
      · next h => have := a₁ h; omega
      · omega
    | pre =>
      obtain ⟨m, rfl⟩ : ∃ m, qp = m + 1 := ⟨qp - 1, by have := a₃ rfl; omega⟩
      refine (go (qs' := qs) (qp' := m) (l := b.presigs.countP Option.isSome + 1)
        (hp.map _) (fun _ => List.countP_append) b₁' b₂ b₃).mono ?_
      simp only [Nat.mul_succ]; omega
    | sign msg rho =>
      obtain ⟨m, rfl⟩ : ∃ m, qs = m + 1 := ⟨qs - 1, by have := a₂ rfl; omega⟩
      refine (go (c := cd + (cp + cf)) (qs' := m) (qp' := qp) (l := b.presigs.countP Option.isSome)
        ?_ ?_ b₁' b₂ b₃).mono (by simp only [Nat.mul_succ]; omega)
      · rw [serve_sign]
        refine (via hp' (hd msg)).bind fun mu => ?_
        cases b.memo.lookup (mu, rho) with
        | some _ => trivial
        | none => exact hp.bind fun _ => (hf _ _).map _
      · rw [serve_sign]
        refine all_bind.2 (all_of_forall (fun mu => ?_) _)
        cases b.memo.lookup (mu, rho) with
        | some _ => exact rfl
        | none => exact fun _ _ => rfl
    | fin j msg =>
      rw [serve_fin] at go
      unfold finAll at go
      cases e : b.presigs.getD j none with
      | none =>
        rw [e] at go
        exact (go (c := 0) (qs' := qs) (qp' := qp) (l := b.presigs.countP Option.isSome) trivial rfl b₁' b₂ b₃).mono
          (by omega)
      | some y =>
        rw [e] at go
        refine (go (c := cd + cf) (qs' := qs) (qp' := qp) (l := (b.presigs.set j none).countP Option.isSome)
          ((via hp' (hd msg)).bind fun _ => (hf _ _).map _) (fun _ _ => rfl) b₁' b₂ b₃).mono ?_
        rw [countP_set e]; simp only [Nat.mul_succ]; omega

theorem played {P : Query → Bool} {p' : SignerQ C τ → Bool} (hp' : ∀ q, p' (.ro q) = P q) {pk} (cd cp cf : Nat) {cv}
    (hd : ∀ msg, AtMost (S := C.O) P (C.digest pk msg) cd) (hp : (if p' .pre then 1 else 0) = cp)
    (hf : ∀ t mu, (if p' (.fin t mu) then 1 else 0) = cf) (hv : ∀ msg σ, AtMost (S := C.O) P (C.verify' pk msg σ) cv)
    {p₁ : C.PreQ → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q) {n}
    (h₁ : AtMost (S := C.PreSig) p₁ (A pk) n) (hA : C.PreBounded A q qs qp) (strong) :
    AtMost (S := SignerSig C τ) p' (play C τ strong A pk) (n + (cd + cp + cf) * (qs + qp) + cv) := by
  have := served (cp := cp) (cf := cf) hp' hd (hp ▸ atMost_ask (S := SignerSig C τ) (p := p') .pre)
    (fun t mu => hf t mu ▸ atMost_ask (S := SignerSig C τ) (p := p') (.fin t mu)) hp₁ h₁ (hA pk).2.1 (hA pk).2.2 {}
  unfold play
  simp only [bind_eq, pure_eq]
  refine (this.mono ?_).bind fun r => (via hp' (hv _ _)).map _
  simp only [List.countP_nil, Nat.mul_add]; omega

def costDraft (C : Ctx) (t : Tag) : Nat := tg .H4 t + (tg .H0 t + (C.costRec t + (tg .H21 t + tg .H22 t)))
def costVerify (C : Ctx) (t : Tag) : Nat :=
  tg .H20 t + (tg .Hlbl t + (tg .H4 t + (tg .H0 t + (C.costRec t + (tg .H21 t + (tg .H22 t + tg .H23 t))))))
def costPlay (C : Ctx) (q : Tag → Nat) (n : Nat) (t : Tag) : Nat := q t + tg .H20 t * n + costVerify C t
def costSim (C : Ctx) (q : Tag → Nat) (n : Nat) (t : Tag) : Nat := costPlay C q n t + (tg .Hlbl t + costDraft C t) * n

theorem cost_le (C : Ctx) (q n t) : costSim C q n t + (tg .Hlbl t + (tg .H4 t + tg .H0 t)) ≤ counts C q n t := by
  cases t <;> simp [costSim, costPlay, costVerify, costDraft, Ctx.costRec, tg, counts, Ctx.qhatS, Ctx.qhat, Nat.mul_succ] <;>
    omega

theorem verify (pk msg σ) : AtMost (S := C.O) (hasTag t) (C.verify' pk msg σ) (costVerify C t) := by
  unfold Ctx.verify' costVerify Ctx.digest Ctx.label
  simp only [bind_eq, pure_eq]
  exact (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ =>
    orStop <| (Ctx.atMost_uhash _).bind fun _ => orStop <| (Ctx.atMost_reconstruct ..).bind fun _ =>
    (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).map _

theorem reopened (pk σ) : AtMost (S := C.O) (hasTag t) (reopen C pk σ) (tg .Hlbl t + (tg .H4 t + tg .H0 t)) := by
  unfold reopen Ctx.label
  simp only [bind_eq, pure_eq]
  exact (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_uhash _).map _

theorem simDrafted (pk l δ o) : AtMost (S := C.O) (hasTag t) (simDraft C pk l δ o) (costDraft C t) := by
  unfold simDraft costDraft
  simp only [bind_eq, pure_eq]
  iterate 3 refine bind0 (vec0 (atMost_bits _ _) _) fun _ => ?_
  refine (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_uhash _).bind fun _ => (Ctx.atMost_reconstruct ..).bind fun _ =>
    (Ctx.atMost_hash ..).bind fun _ => bind0 (atMost_bits _ _) fun _ => bind0 (vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  exact (Ctx.atMost_hash ..).bind (m := 0) fun _ => (vec0 ((atMost_bits _ _).map _) _).map _

theorem treeDrafted (k pk l δ o) : AtMost (S := C.O) (hasTag t) (treeDraft C k pk l δ o) (costDraft C t) := by
  unfold treeDraft costDraft Ctx.costRec
  simp only [bind_eq, pure_eq]
  refine (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_uhash _).bind fun _ => ?_
  rw [Nat.add_assoc]
  refine AtMost.bind ((Ctx.atMost_hashComs _).mono ?_) fun _ => AtMost.bind
    ((atMost_mapList (n := tg .H5 t) fun _ _ => ?_).mono ?_) fun _ =>
    (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).map _
  · rw [Ctx.length_openedComs', Ctx.length_leaves']; exact Nat.le_refl _
  · exact (Ctx.atMost_hash ..).bind (m := 0) fun _ => (atMost_bits _ _).map _
  · simp only [List.length_zipIdx, List.length_map, Ctx.length_labels', Nat.le_refl]

theorem simSigner_ro (ro : Query → Prog S C.Ans) (src : C.Mu → C.Chal → Prog S ο) (draft pk x s) :
    simSigner C ro src draft pk (.ro x) s = (C.logged ro x s.1).bind fun r => .pure (r.1, r.2, s.2) := rfl

def simPre (fuel : Nat) (ro : Query → Prog S C.Ans) (src : C.Mu → C.Chal → Prog S ο)
    (draft : C.Mu → C.Chal → ο → Prog C.O (Draft C × C.Masks)) (pk : PK C.P) (s : SimSt C) :
    Prog S ((C.Pub × Token C) × SimSt C) :=
  (C.sampleUntil fuel).bind fun ans => (C.run ro (C.label pk) s.1).bind fun l =>
    (src l.1 (openingOf C ans)).bind fun o => (C.run ro (draft l.1 (openingOf C ans) o) l.2).bind fun r =>
    .pure ((r.1.1.pub, r.1.1, ans), r.2, r.1.2 :: s.2)

theorem simSigner_pre (ro : Query → Prog S C.Ans) (src : C.Mu → C.Chal → Prog S ο) (draft pk s) :
    simSigner C ro src draft pk .pre s = simPre (2 ^ 32) ro src draft pk s := rfl

theorem simSigner_lift (g : (q : S.Q) → Prog S' (S.R q)) (ro : Query → Prog S C.Ans) (src : C.Mu → C.Chal → Prog S ο)
    (draft pk) (X : Prog (SignerSig C (Token C)) α) (s) {ro' src'} (h1 : ∀ x, (ro x).lift g = ro' x)
    (h2 : ∀ l δ, (src l δ).lift g = src' l δ) :
    (X.simulate (simSigner C ro src draft pk) s).lift g = X.simulate (simSigner C ro' src' draft pk) s := by
  rw [lift_simulate]; congr 1; funext x s
  cases x with
  | ro x => simp only [simSigner_ro, lift_bind, Ctx.logged_lift, h1]; rfl
  | pre =>
    have this (n) : (simPre n ro src draft pk s).lift g = simPre n ro' src' draft pk s := by
      simp only [simPre, lift_bind, Ctx.run_lift, Ctx.sampleUntil_lift, h1, h2, lift_pure]
    rw [simSigner_pre, simSigner_pre]; exact this _
  | fin t mu => rfl

theorem simulated {ro : Query → Prog S C.Ans} {src : C.Mu → C.Chal → Prog S ο} {draft pk} {p' : S.Q → Bool}
    {P : Query → Bool} (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) {cl cs cd n m : Nat}
    (hl : AtMost (S := C.O) P (C.label pk) cl) (hs : ∀ l ans, AtMost p' (src l (openingOf C ans)) cs)
    (hd : ∀ l δ o, AtMost (S := C.O) P (draft l δ o) cd) {p₁ : SignerQ C (Token C) → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q)
    {X : Prog (SignerSig C (Token C)) α} (h₁ : AtMost (S := SignerSig C (Token C)) p₁ X n)
    (h₂ : X.AtMost SignerQ.isPre m) (s) :
    AtMost p' (X.simulate (simSigner C ro src draft pk) s) (1 * n + (cl + (cs + cd)) * m) := by
  refine atMost_simulate₂ (S := SignerSig C (Token C)) (fun x s => ?_) h₁ h₂ s
  cases x with
  | ro x => rw [hp₁]; exact (Ctx.atMost_logged hro x s.1).map _
  | pre =>
    have this (n) : AtMost p' (simPre n ro src draft pk s) (cl + (cs + cd)) :=
      bind0 (Ctx.atMost_sampleUntil _) fun _ => (Ctx.atMost_run hro hl _).bind fun _ => (hs _ _).bind fun _ =>
        (Ctx.atMost_run hro (hd ..) _).map _
    rw [simSigner_pre]; exact (this _).mono (Nat.le_add_left ..)
  | fin t mu => trivial

end Count
open Count

theorem play_pre (hA : C.PreBounded A q qs qp) (strong pk) : (play C τ strong A pk).AtMost SignerQ.isPre (qs + qp) :=
  (played (P := fun _ => false) (p' := SignerQ.isPre) (p₁ := fun _ => false) (fun _ => rfl) 0 1 0 (fun _ => never _) rfl
    (fun _ _ => rfl) (fun _ _ => never _) (fun _ => rfl) (never _) hA strong).mono (by omega)

theorem play_fin (hA : C.PreBounded A q qs qp) (strong pk) : (play C τ strong A pk).AtMost SignerQ.isFin (qs + qp) :=
  (played (P := fun _ => false) (p' := SignerQ.isFin) (p₁ := fun _ => false) (fun _ => rfl) 0 0 1 (fun _ => never _) rfl
    (fun _ _ => rfl) (fun _ _ => never _) (fun _ => rfl) (never _) hA strong).mono (by omega)

theorem play_ro (hA : C.PreBounded A q qs qp) (strong pk t) :
    (play C τ strong A pk).AtMost (SignerQ.isRO t) (costPlay C q (qs + qp) t) :=
  played (P := hasTag t) (p' := SignerQ.isRO t) (p₁ := Ctx.PreQ.isRO t) (fun _ => rfl) (tg .H20 t) 0 0
    (fun _ => Ctx.atMost_hash ..) rfl (fun _ _ => rfl) (Count.verify pk) (fun _ => rfl) ((hA pk).1 t) hA strong

theorem play_h23 (hA : C.PreBounded A q qs qp) (strong pk) :
    (play C τ strong A pk).AtMost (SignerQ.isRO .H23) (counts C q (qs + qp) .H23) :=
  (play_ro hA strong pk _).mono (by have := cost_le C q (qs + qp) .H23; unfold costSim at this; omega)

theorem simRun_lift (strong) (A : C.PreForger) (pk) : (simRun C strong A pk).lift C.sprAnswer =
    (simPlay C strong A pk).bind fun r => (reopen C pk r.1.σ).bind fun o => .pure (r, o) := by
  have h1 (x) : (C.sprRO x).lift C.sprAnswer = ask (S := C.O) x := rfl
  simp only [simRun, bind_eq, pure_eq, lift_bind, lift_pure, lift_lift]
  congr 1
  · exact simSigner_lift (S := C.SprSig) _ _ _ _ _ _ _ h1 fun l δ => lift_ask (S := C.SprSig) C.sprAnswer (.new l δ)
  · funext r; congr 1; exact lift_id _

theorem simRun_ro (hA : C.PreBounded A q qs qp) (strong pk t) :
    AtMost (S := C.SprSig) (Ctx.sprTag t) (simRun C strong A pk) (counts C q (qs + qp) t) := by
  have hro (x) : AtMost (S := C.SprSig) (Ctx.sprTag t) (C.sprRO x) (if hasTag t x then 1 else 0) :=
    atMost_ask (S := C.SprSig) (p := Ctx.sprTag t) (.ro x)
  simp only [simRun, bind_eq, pure_eq]
  refine AtMost.mono (AtMost.bind ?_ fun r => ((reopened pk _).lift hro).map _) (cost_le C q _ t)
  refine (simulated (cs := 0) (p₁ := SignerQ.isRO t) hro (Ctx.atMost_hash ..)
    (fun l ans => atMost_ask (S := C.SprSig) (p := Ctx.sprTag t) (.new l _)) (simDrafted pk) (fun _ => rfl)
    (play_ro hA strong pk t) (play_pre hA strong pk) _).mono ?_
  simp only [costSim, Nat.one_mul, Nat.zero_add, Nat.le_refl]

theorem simRun_QB (hA : C.PreBounded A q qs qp) (strong pk) :
    C.QB ((simRun C strong A pk).lift C.sprAnswer) (counts C q (qs + qp)) := fun t =>
  (simRun_ro hA strong pk t).lift fun x => by
    cases x with
    | ro x => exact atMost_ask (S := C.O) (p := hasTag t) x
    | new l δ => exact bind0 (atMost_bits _ _) fun _ => (vec0 (atMost_bits _ _) _).map _

end Faest.Single
