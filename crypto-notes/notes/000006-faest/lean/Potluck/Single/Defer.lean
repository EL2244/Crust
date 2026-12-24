import Potluck.Single.Defs
import Faest.Proof.G2SimW
/-! Each presignature is finished at most once, so coins that only `fin` reads can be drawn in `pre`. -/
namespace Faest.Single
open Prog hiding pure bind
variable {C : Ctx} {τ τ' σ α β : Type}

namespace Defer

def askRO (C : Ctx) (τ : Type) (q : Query) : Prog (SignerSig C τ) C.Ans := ask (S := SignerSig C τ) (.ro q)
def askPre (C : Ctx) (τ : Type) : Prog (SignerSig C τ) (C.Pub × τ) := ask (S := SignerSig C τ) .pre
def askFin (C : Ctx) (t : τ) (mu : C.Mu) : Prog (SignerSig C τ) (Vector C.K 7 × Option (Signature C.P)) :=
  ask (S := SignerSig C τ) (.fin t mu)

def signRest (msg : Bits) (rho : C.Key) (mu : C.Mu) (b : Book C τ) :
    Option (Option (Signature C.P)) → Prog (SignerSig C τ) (Option (Signature C.P) × Book C τ)
  | some σ => .pure (σ, { b with signed := (msg, σ) :: b.signed })
  | none => (askPre C τ).bind fun p => (askFin C p.2 mu).bind fun r =>
    .pure (r.2, { b with memo := ((mu, rho), r.2) :: b.memo, signed := (msg, r.2) :: b.signed })

def finRest (pk : PK C.P) (msg : Bits) (b : Book C τ) (t : τ) :
    Prog (SignerSig C τ) (Option (Vector C.K 7 × Option (Signature C.P)) × Book C τ) :=
  (viaRO C (C.digest pk msg)).bind fun mu => (askFin C t mu).bind fun r =>
    .pure (some r, { b with signed := (msg, r.2) :: b.signed })

def finAll (pk : PK C.P) (j : Nat) (msg : Bits) (b : Book C τ) :
    Prog (SignerSig C τ) (Option (Vector C.K 7 × Option (Signature C.P)) × Book C τ) :=
  (b.presigs.getD j none).elim (.pure (none, b)) (finRest pk msg { b with presigs := b.presigs.set j none })

theorem serve_sign (pk msg rho) (b : Book C τ) : serve C pk (.sign msg rho) b =
    (viaRO C (C.digest pk msg)).bind fun mu => signRest msg rho mu b (b.memo.lookup (mu, rho)) := by
  unfold serve
  refine congrArg (Prog.bind _) (funext fun mu => ?_)
  cases b.memo.lookup (mu, rho) <;> rfl

theorem serve_fin (pk j msg) (b : Book C τ) : serve C pk (.fin j msg) b = finAll pk j msg b := by
  unfold serve finAll
  dsimp only
  cases b.presigs.getD j none <;> rfl

theorem HW_expect {S : Sig} {h : Handler S Sig.empty σ} (p : Prog S α) (s : σ) (q : Prog Sig.empty β)
    (f : α → σ → β → Rat) :
    q.expect (fun b => HW h p s fun a s' => f a s' b) = HW h p s fun a s' => q.expect fun b => f a s' b :=
  (expect_comm (p.simulate h s) q fun r => f r.1 r.2).symm

theorem HW_ask {S : Sig} (h : Handler S Sig.empty σ) (q : S.Q) (s : σ) (f) :
    HW h (ask q) s f = (h q s).expect fun r => f r.1 r.2 := by rw [HW, simulate_ask]

theorem HW_unif {S : Sig} (h : Handler S Sig.empty σ) (n) (k : Fin (n + 1) → Prog S α) (s : σ) (f) :
    HW h (.unif n k) s f = avg fun i => HW h (k i) s f := by simp only [HW, simulate_unif, expect_unif]

variable (D : τ → Prog Sig.empty τ')

def fill : List (Option τ) → Prog Sig.empty (List (Option τ'))
  | [] => .pure []
  | none :: l => (fill l).bind fun l' => .pure (none :: l')
  | some t :: l => (D t).bind fun t' => (fill l).bind fun l' => .pure (some t' :: l')

theorem fill_append (l : List (Option τ)) (t : τ) (F) : (fill D (l ++ [some t])).expect F =
    (fill D l).expect fun l' => (D t).expect fun t' => F (l' ++ [some t']) := by
  induction l generalizing F with
  | nil => simp only [List.nil_append, fill, expect_bind, expect_pure]
  | cons x l ih => cases x <;> simp only [List.cons_append, fill, expect_bind, expect_pure, ih]

theorem fill_get (l : List (Option τ)) (j : Nat) (G : List (Option τ') → Rat) (F : List (Option τ') → τ' → Rat) :
    (fill D l).expect (fun l' => (l'.getD j none).elim (G l') (F (l'.set j none))) =
      (l.getD j none).elim ((fill D l).expect G) fun t => (fill D (l.set j none)).expect fun l' => (D t).expect (F l') := by
  induction l generalizing j G F with
  | nil => rfl
  | cons x l ih =>
    cases j with
    | zero =>
      cases x <;> simp only [fill, expect_bind, expect_pure, List.getD_cons_zero, List.set_cons_zero, Option.elim]
      exact expect_comm ..
    | succ j =>
      have := fun x => ih j (fun l' => G (x :: l')) fun l' => F (x :: l')
      cases x <;> simp only [fill, expect_bind, expect_pure, List.getD_cons_succ, List.set_cons_succ, this]
      cases l.getD j none <;> rfl

def re (b : Book C τ) (l : List (Option τ')) : Book C τ' := ⟨l, b.memo, b.signed, b.guesses⟩

variable (h : Handler (SignerSig C τ) Sig.empty σ) (h' : Handler (SignerSig C τ') Sig.empty σ)

def Rel (p : Book C τ → Prog (SignerSig C τ) (α × Book C τ)) (p' : Book C τ' → Prog (SignerSig C τ') (α × Book C τ')) :
    Prop := ∀ b s F, (fill D b.presigs).expect (fun l => HW h' (p' (re b l)) s F) =
      HW h (p b) s fun r s' => (fill D r.2.presigs).expect fun l => F (r.1, re r.2 l) s'

structure Hyp : Prop where
  ro : ∀ q s f, HW h' (askRO C τ' q) s f = HW h (askRO C τ q) s f
  pre : ∀ s f, HW h' (askPre C τ') s f = HW h (askPre C τ) s fun r s' => (D r.2).expect fun t => f (r.1, t) s'
  fin : ∀ t mu s f, (D t).expect (fun t' => HW h' (askFin C t' mu) s f) = HW h (askFin C t mu) s f

variable {D h h'}

theorem Hyp.via (H : Hyp D h h') (p : Prog C.O α) (s f) : HW h' (viaRO C p) s f = HW h (viaRO C p) s f := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => exact (HW_unif ..).trans ((avg_congr fun i => ih i s).trans (HW_unif ..).symm)
  | query q k ih =>
    show HW h' ((askRO C τ' q).bind fun r => viaRO C (k r)) s f = HW h ((askRO C τ q).bind fun r => viaRO C (k r)) s f
    rw [HW_bind, HW_bind, H.ro]; exact HW_congr _ _ ih

theorem Hyp.step (H : Hyp D h h') (pk) (q : C.PreQ) : Rel D h h' (serve C pk q) (serve C pk q) := by
  cases q with
  | ro q =>
    show Rel (α := C.Ans) D h h'
      (fun b => (askRO C τ q).bind fun a => .pure (a, { b with guesses := guessOf C q ++ b.guesses }))
      (fun b => (askRO C τ' q).bind fun a => .pure (a, { b with guesses := guessOf C q ++ b.guesses }))
    intro b s F
    simp only [HW_bind, HW_pure, H.ro, HW_expect]; rfl
  | pre =>
    show Rel (α := C.Pub) D h h'
      (fun b => (askPre C τ).bind fun p => .pure (p.1, { b with presigs := b.presigs ++ [some p.2] }))
      (fun b => (askPre C τ').bind fun p => .pure (p.1, { b with presigs := b.presigs ++ [some p.2] }))
    intro b s F
    simp only [HW_bind, HW_pure, H.pre, HW_expect, fill_append]; rfl
  | sign msg rho =>
    have : Rel D h h' (fun b => (viaRO C (C.digest pk msg)).bind fun mu => signRest msg rho mu b (b.memo.lookup (mu, rho)))
        (fun b => (viaRO C (C.digest pk msg)).bind fun mu => signRest msg rho mu b (b.memo.lookup (mu, rho))) := by
      intro b s F
      simp only [HW_bind, H.via, HW_expect, re]
      refine HW_congr _ _ fun mu s => ?_
      cases b.memo.lookup (mu, rho) with
      | some x => rfl
      | none => simp only [signRest, HW_bind, HW_pure, H.pre, H.fin, HW_expect]
    rw [funext (serve_sign (τ := τ) pk msg rho), funext (serve_sign (τ := τ') pk msg rho)]
    exact this
  | fin j msg =>
    have : Rel D h h' (finAll pk j msg) (finAll pk j msg) := by
      intro b s F
      refine Eq.trans ?_ ((fill_get D b.presigs j (fun l => F (none, re b l) s)
        fun l t => HW h' (finRest pk msg (re b l) t) s F).trans ?_)
      · congr 1; funext l
        simp only [finAll, re]
        cases l.getD j none <;> rfl
      · unfold finAll
        cases b.presigs.getD j none with
        | none => rfl
        | some t => simp only [Option.elim, finRest, HW_bind, HW_pure, H.via, HW_expect, H.fin, re]
    rw [funext (serve_fin (τ := τ) pk j msg), funext (serve_fin (τ := τ') pk j msg)]
    exact this

theorem Rel.simulate {S : Sig} {g : Handler S (SignerSig C τ) (Book C τ)} {g' : Handler S (SignerSig C τ') (Book C τ')}
    (hg : ∀ q, Rel D h h' (g q) (g' q)) (X : Prog S α) : Rel D h h' (X.simulate g) (X.simulate g') := by
  induction X with
  | pure a => exact fun _ _ _ => rfl
  | unif n k ih =>
    intro b s F
    simp only [simulate_unif, HW_unif]
    rw [expect_avg_comm]
    exact avg_congr fun i => ih i b s F
  | query q k ih =>
    intro b s F
    simp only [simulate_query, HW_bind]
    rw [hg q]
    exact HW_congr _ _ fun r s' => ih r.1 r.2 s' F

theorem Hyp.play (H : Hyp D h h') (strong) (A : C.PreForger) (pk s f) :
    HW h' (play C τ' strong A pk) s f = HW h (play C τ strong A pk) s f := by
  simp only [Single.play, bind_eq, pure_eq, HW_bind, HW_pure]
  have e := Rel.simulate (S := C.PreSig) (H.step pk) (A pk) {} s
  simp only [fill, expect_pure, re] at e
  rw [e]
  simp only [expect_const, H.via]

end Defer
open Defer

theorem defer {h : Handler (SignerSig C τ) Sig.empty σ} {h' : Handler (SignerSig C τ') Sig.empty σ}
    (D : τ → Prog Sig.empty τ')
    (hro : ∀ q s (f : C.Ans × σ → Rat), (h (.ro q) s).expect f = (h' (.ro q) s).expect f)
    (hpre : ∀ s (f : (C.Pub × τ') × σ → Rat), (h' .pre s).expect f =
      (h .pre s).expect fun r => (D r.1.2).expect fun t => f ((r.1.1, t), r.2))
    (hfin : ∀ t mu s (f : (Vector C.K 7 × Option (Signature C.P)) × σ → Rat), (h (.fin t mu) s).expect f =
      (D t).expect fun t' => (h' (.fin t' mu) s).expect f)
    (strong) (A : C.PreForger) (pk s f) :
    ((play C τ strong A pk).simulate h s).expect f = ((play C τ' strong A pk).simulate h' s).expect f := by
  refine (Hyp.play (D := D) (h := h) (h' := h') ⟨fun q s f => ?_, fun s f => ?_, fun t mu s f => ?_⟩
    strong A pk s fun a s => f (a, s)).symm
  · exact (HW_ask h' (.ro q) s f).trans ((hro q s _).symm.trans (HW_ask h (.ro q) s f).symm)
  · exact (HW_ask h' .pre s f).trans ((hpre s _).trans
      (HW_ask h .pre s fun r s' => (D r.2).expect fun t => f (r.1, t) s').symm)
  · refine Eq.trans ?_ ((HW_ask h (.fin t mu) s f).trans (hfin t mu s _)).symm
    exact congrArg _ (funext fun t' => HW_ask h' (.fin t' mu) s f)

theorem defer_wp {h : Handler (SignerSig C τ) C.O σ} {h' : Handler (SignerSig C τ') C.O σ}
    (D : τ → Prog Sig.empty τ')
    (hro : ∀ q s c (f : (C.Ans × σ) × _ → Rat), wp (h (.ro q) s) c f = wp (h' (.ro q) s) c f)
    (hpre : ∀ s c (f : ((C.Pub × τ') × σ) × _ → Rat), wp (h' .pre s) c f =
      wp (h .pre s) c fun r => (D r.1.1.2).expect fun t => f (((r.1.1.1, t), r.1.2), r.2))
    (hfin : ∀ t mu s c (f : ((Vector C.K 7 × Option (Signature C.P)) × σ) × _ → Rat), wp (h (.fin t mu) s) c f =
      (D t).expect fun t' => wp (h' (.fin t' mu) s) c f)
    (strong) (A : C.PreForger) (pk s c f) :
    wp ((play C τ strong A pk).simulate h s) c f = wp ((play C τ' strong A pk).simulate h' s) c f := by
  rw [wp_simulate, wp_simulate]
  refine defer D (fun q s f => ?_) (fun s f => ?_) (fun t mu s f => ?_) strong A pk _ _
  · exact (expect_comp h (.ro q) s.1 s.2 f).trans ((hro ..).trans (expect_comp h' (.ro q) s.1 s.2 f).symm)
  · exact (expect_comp h' .pre s.1 s.2 f).trans ((hpre ..).trans
      (expect_comp h .pre s.1 s.2 fun r => (D r.1.2).expect fun t => f ((r.1.1, t), r.2)).symm)
  · refine (expect_comp h (.fin t mu) s.1 s.2 f).trans ((hfin ..).trans ?_)
    exact congrArg _ (funext fun t' => (expect_comp h' (.fin t' mu) s.1 s.2 f).symm)

end Faest.Single
