import Gyre.Party.Many.Proof.DeliverLaws
import Gyre.Records.Proof.TypedMoveB
/-! # Moves of a typed process, evaluated -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records.Typed (In Node Code Duty Mark Seen Sent drive Calm tagsOn valid allowed)
open Gyre.Records.Typed (calm_hash calm_ask calm_tagsOn calm_valid calm_vouching calm_sharing calm_allowed)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
/-- The world after process `n` has become `t`. -/
def World.put (w : World p κ K) (n : ℕ) (t : TProc p κ K) : World p κ K := { w with s := { w.s with procs := w.s.procs.set n t } }
variable (w n t B) in
structure InBatch : Prop where
  proc : w.s.procs[n]? = some t
  batch : t.batch = some B
variable (w n t B) in
structure Going (V : Seen p) : Prop extends InBatch w n t B where
  live : t.halted = false
  seen : t.seen = some V
/-- The process after an event. -/
def after (gt : (x : In p (primitives p κ K)) → x.Out) (t : TProc p κ K) (V : Seen p) (e : Event p) : TProc p κ K :=
  { t with seen := some ⟨V.D, V.rest ++ [e], gt (.hash (.next V.V e))⟩ }
def say (t : TProc p κ K) (y : Digest) : TProc p κ K := { t with said := y :: t.said }
theorem InBatch.drive (A : InBatch w n t B) {mv : TMove p (primitives p κ K)} (hm : Records.Typed.inBatch mv) (hn : mv.proc = n) :
    drive enc (mat E) su H E z.public mv w.s = Records.Typed.step enc (mat E) su H E n t B mv w.s := by
  subst hn
  cases mv <;> first | exact hm.elim | simp only [Records.Typed.drive, A.proc, A.batch, Option.elim_some]
theorem Gives.ite {q : Prop} [Decidable q] {m : Tr p κ K α} {a w₁ w₂} (h₁ : q → Gives gt gp z H E sign m w a w₁) (h₂ : ¬ q → Gives gt gp z H E sign m w a w₂) :
    Gives gt gp z H E sign m w a (if q then w₁ else w₂) := by split_ifs with h; exacts [h₁ h, h₂ h]
theorem gives_calm {mv o s'} {c : Code p (primitives p κ K) _} (e : drive enc (mat E) su H E z.public mv w.s = c) (h : Calm false c)
    (v : evC gt z w.b c = (o, s')) : Gives gt gp z H E sign (moveT κ K mv) w o { w with s := s' } := .move (by rw [e, lawC_calm h, v])
theorem gives_status (hp : w.s.procs[n]? = some t) : ∃ o, Gives gt gp z H E sign (statusT κ K n) w o w ∧ o.halted = t.halted ∧
    o.seen = t.seen.map fun V => (V.rest, V.V) := by
  refine ⟨{
    seen := t.seen.map fun V => (V.rest, V.V), halted := t.halted
    names := (w.s.disk.filter (·.1.party = t.party)).map fun k => (k.1.name, k.1.rho, k.1.t) }, gives_calm ?_ (.pure _) rfl, rfl, rfl⟩
  simp only [Records.Typed.drive, Records.Typed.Move.proc, hp]
variable {V : Seen p} (A : Going w n t B V) {l : Bool}
include A
theorem gives_coin {k} (hc : Records.Typed.place su H E t = (.coin k, l)) :
    Gives gt gp z H E sign (moveT κ K (.coin n)) w {} (w.put n (after gt t V (.coin (gt (.coin V.V))))) := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .coin n) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen] at e
  exact gives_calm e ⟨by intros _ _ _ _; simp, fun _ => Calm.map _ (.map _ (calm_hash _))⟩ (by simp only [World.put, after, A.live]; rfl)
theorem gives_sums {v k o} (hc : Records.Typed.place su H E t = (.sum v k, l)) (ho : o.length = v.length) :
    Gives gt gp z H E sign (moveT κ K (.sums n o)) w {} (w.put n (after gt t V (.sums o))) := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .sums n o) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen, ho, if_true] at e
  exact gives_calm e (.map _ (.map _ (calm_hash _))) (by simp only [World.put, after, A.live]; rfl)
theorem gives_vouch {k y} (hc : Records.Typed.place su H E t = (.echo k, l)) (hy : y = gt (.hash (.statement (if l then 3 else 1) B.sid V.V 0))) :
    Gives gt gp z H E sign (moveT κ K (.vouch n)) w { tags := evC gt z w.b (tagsOn t B.sid y) } (w.put n (say t y)) := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .vouch n) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen] at e
  exact gives_calm e ((calm_vouching ..).bind fun _ => .map _ (calm_tagsOn ..)) (by
    simp only [World.put, say, A.live, A.seen, evC_bind, evC_map, hy]; rfl)
theorem gives_pass {k y τ} (hc : Records.Typed.place su H E t = (.echo k, l)) (hy : y = gt (.hash (.statement (if l then 3 else 1) B.sid V.V 0))) :
    Gives gt gp z H E sign (moveT κ K (.pass n τ)) w {} (if y ∈ t.said ∧ t.com.T ≤ #(insert t.party (evC gt z w.b (valid enc t B (fun _ => y) τ))) then
      w.put n (after gt t V .echoed) else w) := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .pass n τ) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen] at e
  have ey : evC gt z w.b (Records.Typed.vouching l B.sid V.V) = y := hy.symm
  refine Gives.ite (fun q => .move ?_) fun q => .move ?_
  · rw [e, lawC_step (o := false) (calm_vouching ..), lawC_step (o := false) (calm_valid ..), ey, if_pos q]
    exact (lawC_calm (o := false) (.map _ (.map _ (calm_hash _))) _).trans (by simp only [World.put, after, A.live]; rfl)
  · rw [e, lawC_step (o := false) (calm_vouching ..), lawC_step (o := false) (calm_valid ..), ey, if_neg q]; rfl
/-- The list of first releases after one more release. -/
def marked (s : TS p κ K) (l : Bool) (d : Duty p (primitives p κ K)) (sid V : Digest) (k : ℕ) : List Mark :=
  if l ∧ ¬ ∃ m ∈ s.first, m.job = d.job ∧ m.sid = sid ∧ m.V = V then ⟨d.job, sid, V, k, d.root, Breaks d⟩ :: s.first else s.first
theorem gives_show {v note k y} (hc : Records.Typed.place su H E t = (.show v note k, l)) (hy : y = gt (.hash (.statement
    (if l then 3 + opens (t.plan su H E B V) V.rest else 2) B.sid V.V (gt (.hash (.body v)))))) :
    Gives gt gp z H E sign (moveT κ K (.release n)) w { values := v, tags := evC gt z w.b (tagsOn t B.sid y) }
      { w with s := { (w.put n (say t y)).s with first := marked w.s l t.duty B.sid V.V note.length } } := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .release n) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen] at e
  refine gives_calm e ((calm_sharing ..).bind fun _ => (calm_tagsOn ..).bind fun _ => .pure _) ?_
  simp only [World.put, say, A.live, A.seen, evC_bind, evC_pure, hy, marked]
  split_ifs <;> rfl
theorem gives_tell {v k y} (job : ∀ a n, t.duty.job ≠ .reshare a n) (hc : Records.Typed.place su H E t = (.tell v k, l)) (hy : y = gt (.hash (.statement
    (if l then 3 + opens (t.plan su H E B V) V.rest else 2) B.sid V.V (gt (.hash (.body v)))))) :
    Gives gt gp z H E sign (moveT κ K (.release n)) w { values := v }
      { w with s := { (w.put n (after gt (say t y) V .told)).s with first := marked w.s l t.duty B.sid V.V 0 } } := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .release n) trivial rfl
  rcases j : t.duty.job with _ | _ | a
  case reshare => exact absurd j (job _ _)
  all_goals
    simp only [Records.Typed.step, hc, A.live, A.seen, j] at e
    refine gives_calm e ((calm_sharing ..).bind fun _ => (Calm.map _ (calm_hash _)).bind fun _ => .pure _) ?_
    simp only [World.put, say, after, A.live, A.seen, evC_bind, evC_pure, evC_map, hy, marked, Breaks, j]
    split_ifs <;> rfl
theorem gives_message {k m σ} (hc : Records.Typed.place su H E t = (.ask k, l)) :
    Gives gt gp z H E sign (moveT κ K (.message n m σ)) w {}
      (if evC gt z w.b (allowed enc t.duty.who t.approved (t.duty.committee, t.duty.key.2.2) m σ) then
        w.put n (after gt { t with approved := σ.bind fun _ => t.approved } V (.message m)) else w) := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .message n m σ) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen] at e
  split_ifs with q
  · exact gives_calm e ((calm_allowed ..).bind fun _ => .ite (.map _ (.map _ (calm_hash _))) (.pure _)) (by
      simp only [evC_bind]; rw [if_pos q]; simp only [World.put, after, A.live]; rfl)
  · exact gives_calm e ((calm_allowed ..).bind fun _ => .ite (.map _ (.map _ (calm_hash _))) (.pure _)) (by
      simp only [evC_bind]; rw [if_neg q]; rfl)
theorem gives_take {v note k} {P : List (Poly p)} {τ y} (hc : Records.Typed.place su H E t = (.show v note k, l)) (hy : y = fun i => gt (.hash (.statement
    (if l then 3 + opens (t.plan su H E B V) V.rest else 2) B.sid V.V (gt (.hash (.body (P.map (t.com.at · i)))))))) :
    Gives gt gp z H E sign (moveT κ K (.take n P τ)) w {} (if P.length = v.length ∧ (∀ c ∈ P, t.com.cut c = c) ∧ y t.party ∈ t.said ∧
        2 * t.com.f + 1 ≤ #(insert t.party (evC gt z w.b (valid enc t B y τ))) then
      { w with s := { (w.put n (after gt t V (.shown (P.map (· 0))))).s with
        disk := w.s.disk ++ storing gt t B.sid (gt (.hash (.next V.V (.shown (P.map (· 0)))))) (k (P.map (· 0))) } } else w) := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .take n P τ) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen] at e
  have ey : evC gt z w.b (each p.N fun i => Records.Typed.sharing l (opens (t.plan su H E B V) V.rest) B.sid V.V (P.map (t.com.at · i))) = y := by
    rw [evC_each, hy]; rfl
  refine Gives.ite (fun q => .move ?_) fun q => .move ?_
  · rw [e, lawC_step (o := false) (.each fun _ => calm_sharing ..), lawC_step (o := false) (calm_valid ..), ey, if_neg (not_not.2 q),
      lawC_step (o := false) (.map _ (calm_hash _))]
    cases k (P.map (· 0))
    case store =>
      exact (lawC_calm (o := false) ((calm_hash _).bind fun _ => (calm_hash _).bind fun _ => .pure _) _).trans (by
        simp only [World.put, after, A.live]; rfl)
    all_goals simp only [World.put, after, A.live, storing, List.append_nil]; rfl
  · rw [e, lawC_step (o := false) (.each fun _ => calm_sharing ..), lawC_step (o := false) (calm_valid ..), ey, if_pos q]; rfl
omit A in
theorem gives_vote (A : InBatch w n t B) (hl : (Records.Typed.place su H E t).2 = false) {y} (hy : y = gt (.hash (.statement 7 B.sid 0 0))) :
    Gives gt gp z H E sign (moveT κ K (.vote n)) w { tags := evC gt z w.b (tagsOn t B.sid y) } (w.put n (say { t with halted := true } y)) := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .vote n) trivial rfl
  simp only [Records.Typed.step, hl, Bool.false_eq_true, if_false] at e
  exact gives_calm e ((calm_hash _).bind fun _ => .map _ (calm_tagsOn ..)) (by simp only [evC_bind, evC_map, hy]; rfl)
omit A in
theorem gives_disclose (A : InBatch w n t B) {y τ} (hy : y = gt (.hash (.statement 7 B.sid 0 0))) :
    Gives gt gp z H E sign (moveT κ K (.disclose n τ)) w (if y ∈ t.said ∧ t.com.T ≤ #(insert t.party (evC gt z w.b (valid enc t B (fun _ => y) τ))) then
      { keys := List.ofFn t.out ++ List.ofFn t.coins } else {}) w := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .disclose n τ) trivial rfl
  simp only [Records.Typed.step] at e
  exact gives_calm e ((calm_hash _).bind fun _ => (calm_valid ..).bind fun _ => .pure _) (by simp only [evC_bind, evC_pure, hy]; rfl)
omit A in
theorem gives_certify {i} (hi : i ∉ p.C) (d) : Gives gt gp z H E sign (moveT κ K (.certify i d)) w
    { sigs := fun _ => some (signWith z w.R w.b i (enc (.certificate, d))) }
    { w with b := { w.b with signed := (i, enc (.certificate, d)) :: w.b.signed } } := by
  refine .move ?_
  have : drive enc (mat E) su H E z.public (.certify i d) w.s = (fun σ => ({ sigs := fun _ => σ }, w.s)) <$>
      Records.Typed.use (.sign i (enc (.certificate, d))) := rfl
  rw [this, lawC, lawWith_map, ← lawC, lawC_sign hi, PMF.pure_map]
end Gyre.Party.Many
