import Faest.Proof.Events
import Faest.Proof.ProbAtMost
/-! Query counts of the scheme and of the simulated game. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

/-- 1 if the tags agree. -/
def tg (a t : Tag) : Nat := if a = t then 1 else 0
abbrev hasTag (t : Tag) : Query → Bool := fun q => q.tag = t

theorem atMost_false {S : Sig} {α : Type} (p : Prog S α) (n : Nat) : AtMost (fun _ => false) p n := by
  induction p with
  | pure a => trivial
  | unif m k ih => exact ih
  | query q k ih => simpa [AtMost] using ih

variable {t : Tag}

theorem atMost_hash (a : Tag) (inp : Bits) (n : Nat) :
    AtMost (S := C.O) (hasTag t) (C.hash a inp n) (tg a t) := by
  have := (atMost_ask (S := C.O) (p := hasTag t) ⟨a, inp⟩).map fun x => x.setWidth n
  simpa [hash, tg, hasTag] using this

theorem atMost_uhash (iv) : AtMost (S := C.O) (hasTag t) (C.uhash iv) (tg .H0 t) := by
  unfold uhash; split
  · trivial
  · exact atMost_hash ..

theorem atMost_hashComs (coms : List (List C.Com)) :
    AtMost (S := C.O) (hasTag t) (C.hashComs coms) ((coms.length + 1) * tg .H1 t) := by
  rw [Nat.succ_mul]
  exact (atMost_mapList fun _ _ => atMost_hash ..).bind fun _ => atMost_hash ..

theorem length_leaves' (uh iv k) : (C.leaves uh iv k).length = C.P.tau := by simp [leaves]
theorem length_openedComs' (δ hid lv) : (C.openedComs δ hid lv).length = lv.length := by
  simp [openedComs]
theorem length_labels' (Y) : (C.labels Y).length = C.P.nmult := by simp [labels]

/-- Cost of `reconstruct`. -/
def costRec (C : Ctx) (t : Tag) : Nat := (C.P.tau + 1) * tg .H1 t + C.P.nmult * tg .H5 t
/-- Cost of a signing body. -/
def costBody (C : Ctx) (t : Tag) : Nat := tg .H4 t + tg .H0 t + C.costRec t
def costVerify (C : Ctx) (t : Tag) : Nat :=
  tg .H20 t + C.costBody t + tg .H21 t + tg .H22 t + tg .H23 t
def costReopen (t : Tag) : Nat := tg .H20 t + tg .H4 t + tg .H0 t

theorem atMost_reconstruct (iv uh δ coms nodes c cmult) :
    AtMost (S := C.O) (hasTag t) (C.reconstruct iv uh δ coms nodes c cmult) (C.costRec t) := by
  unfold reconstruct costRec
  simp only [bind_eq, pure_eq]
  refine AtMost.bind ?_ fun _ => AtMost.map ?_ _
  · have := atMost_hashComs (t := t) (C.openedComs δ coms (C.leaves uh iv (C.openedKeys iv δ nodes)))
    rwa [length_openedComs', length_leaves'] at this
  · have := atMost_mapList (S := C.O) (p := hasTag t) (n := tg .H5 t)
      (f := fun (le : C.Key × Nat) => C.h5 iv le.2 le.1)
      (l := (C.labels (C.verifierCols δ c (C.streams iv (C.leaves uh iv (C.openedKeys iv δ nodes))))).zipIdx)
      fun _ _ => atMost_hash ..
    rwa [List.length_zipIdx, length_labels'] at this

theorem atMost_verify (pk msg σ) :
    AtMost (S := C.O) (hasTag t) (C.verify pk msg σ) (C.costVerify t) := by
  unfold verify
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H20 t + (tg .H4 t + (tg .H0 t + (C.costRec t + (tg .H21 t +
    (tg .H22 t + tg .H23 t)))))) ?_ (by unfold costVerify costBody; omega)
  refine (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => ?_
  split
  · trivial
  refine (atMost_uhash _).bind fun _ => ?_
  split
  · trivial
  exact (atMost_reconstruct ..).bind fun _ => (atMost_hash ..).bind fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).map _

theorem atMost_reopen (pk msg σ) :
    AtMost (S := C.O) (hasTag t) (C.reopen pk msg σ) (costReopen t) := by
  unfold reopen costReopen
  simp only [bind_eq, pure_eq]
  rw [Nat.add_assoc]
  exact (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_uhash _).map _

theorem AtMost.bind0 {S : Sig} {α β : Type} {p : S.Q → Bool} {a : Prog S α} {f : α → Prog S β} {m : Nat}
    (h : AtMost p a 0) (hf : ∀ x, AtMost p (f x) m) : AtMost p (a.bind f) m := by
  simpa using h.bind hf

theorem atMost_vec0 {S : Sig} {α : Type} {p : S.Q → Bool} {a : Prog S α} (h : AtMost p a 0) (m : Nat) :
    AtMost p (vec a m) 0 := by simpa using atMost_vec h m

theorem atMost_simBody (pk mu δ ch1 ch2) :
    AtMost (S := C.O) (hasTag t) (C.simBody pk mu δ ch1 ch2) (C.costBody t) := by
  unfold simBody costBody
  simp only [bind_eq, pure_eq]
  rw [Nat.add_assoc]
  refine AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  exact (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ => (atMost_reconstruct ..).map _

theorem atMost_treeBody (k pk mu δ ch1 ch2 o) :
    AtMost (S := C.O) (hasTag t) (C.treeBody k pk mu δ ch1 ch2 o) (C.costBody t) := by
  unfold treeBody costBody costRec
  simp only [bind_eq, pure_eq]
  rw [Nat.add_assoc]
  refine (atMost_hash ..).bind fun iv => (atMost_uhash _).bind fun uh => AtMost.bind ?_ fun _ =>
    AtMost.map ?_ _
  · have := atMost_hashComs (t := t) (C.openedComs δ o.coms (C.leaves uh iv (C.openedKeys iv δ o.nodes)))
    rwa [length_openedComs', length_leaves'] at this
  · refine AtMost.mono (atMost_mapList (n := tg .H5 t) fun _ _ => ?_) ?_
    · exact ((atMost_hash ..).bind fun _ => (atMost_bits _ 0).map _)
    · simp [length_labels']

theorem atMost_keyGen {S : Sig} (p : S.Q → Bool) (n : Nat) : AtMost p (C.keyGen (S := S)) n :=
  fun _ => AtMost.bind0 (atMost_bits _ _) fun _ => (atMost_bits _ _).map _

section generic
variable {S : Sig} {ro : Query → Prog S C.Ans} {p' : S.Q → Bool} {P : Query → Bool}

theorem atMost_logged (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) (q st) :
    AtMost p' (C.logged ro q st) (if P q then 1 else 0) := by
  unfold logged; split
  · trivial
  · exact (hro q).map _

theorem atMost_run (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) {α : Type} {p : Prog C.O α} {n}
    (hp : AtMost (S := C.O) P p n) (st) : AtMost p' (C.run ro p st) n := by
  have := atMost_simulate₂ (S := C.O) (p' := p') (h := C.logged ro) (p₁ := P) (p₂ := fun _ => false)
    (c₁ := 1) (c₂ := 0) (fun q s => by simpa using atMost_logged hro q s) hp (atMost_false p 0) st
  simpa [run] using this

theorem atMost_sampleUntil (n : Nat) : AtMost p' (C.sampleUntil (S := S) n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine AtMost.bind0 (atMost_bits _ _) fun _ => ?_
    split
    · trivial
    · exact ih.map _

theorem atMost_simSign (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) {pk body} {n20 b : Nat}
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hb : ∀ mu δ c1 c2 st, AtMost p' (body mu δ c1 c2 st) b) (msg rho st) :
    AtMost p' (C.simSign ro pk body msg rho st) (n20 + b) := by
  unfold simSign
  simp only [bind_eq, pure_eq]
  refine (atMost_run hro (h20 _) _).bind fun r => ?_
  split
  · trivial
  · exact AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
      AtMost.bind0 (atMost_sampleUntil _) fun _ => (hb ..).map _

theorem atMost_simRun (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) {pk body} {n20 b nv n qs : Nat}
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hb : ∀ mu δ c1 c2 st, AtMost p' (body mu δ c1 c2 st) b)
    (hv : ∀ msg σ, AtMost (S := C.O) P (C.verify pk msg σ) nv)
    {A : C.Forger} {p₁ : AdvQ C → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q)
    (h₁ : AtMost (S := C.AdvSig) p₁ (A pk) n) (h₂ : AtMost (S := C.AdvSig) C.isSign (A pk) qs) :
    AtMost p' (C.simRun ro pk body A) (n + (n20 + b) * qs + nv) := by
  unfold simRun
  simp only [bind_eq, pure_eq]
  refine AtMost.bind ?_ fun r => (atMost_run hro (hv ..) _).map _
  have := atMost_simulate₂ (S := C.AdvSig) (p' := p') (h := C.simOracles ro pk body) (c₁ := 1)
    (c₂ := n20 + b) (fun q s => by
      cases q with
      | ro q => simpa [simOracles, isSign, hp₁] using atMost_logged hro q s
      | sign m r =>
        exact (atMost_simSign hro h20 hb m r s).mono (by simp [isSign])) h₁ h₂ {}
  simpa using this
end generic

theorem atMost_ask_tag (q : Query) :
    AtMost (S := C.O) (hasTag t) (ask (S := C.O) q) (if hasTag t q then 1 else 0) := atMost_ask ..

/-- Total cost of the simulated game. -/
def costGame (C : Ctx) (q : Tag → Nat) (qs : Nat) (t : Tag) : Nat :=
  q t + (tg .H20 t + C.costBody t) * qs + C.costVerify t

theorem costGame_add_le (q qs t) : C.costGame q qs t + costReopen t ≤ C.qhat q qs t := by
  cases t <;> simp [costGame, costReopen, costVerify, costBody, costRec, tg, qhat, Nat.mul_add] <;> omega

theorem costGame_le (q qs t) : C.costGame q qs t ≤ C.qhat q qs t :=
  Nat.le_trans (Nat.le_add_right ..) (costGame_add_le q qs t)

theorem atMost_simGame {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) (t : Tag) :
    AtMost (S := C.O) (hasTag t) (C.simGame A pk) (C.costGame q qs t) := by
  unfold simGame costGame
  exact atMost_simRun (S := C.O) (ro := ask (S := C.O)) (p' := hasTag t) (P := hasTag t) atMost_ask_tag
    (fun inp => atMost_hash .H20 inp _)
    (fun mu δ c1 c2 st => atMost_run (S := C.O) (ro := ask (S := C.O)) (p' := hasTag t) atMost_ask_tag
      (atMost_simBody pk mu δ c1 c2) st) (fun m σ => atMost_verify pk m σ)
    (p₁ := C.isRO t) (fun _ => rfl) ((hA pk).1 t) (hA pk).2

theorem simGame_QB {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    C.QB (C.simGame A pk) (C.qhat q qs) := fun t => (atMost_simGame hA pk t).mono (costGame_le ..)

theorem sim_count {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    C.QB ((C.simGame A pk).bind fun r => (C.reopen pk r.1.1 r.1.2.1).bind fun o => .pure (r, o))
      (C.qhat q qs) := fun t =>
  ((atMost_simGame hA pk t).bind fun _ => (atMost_reopen ..).map _).mono (costGame_add_le ..)

end Ctx
end Faest
