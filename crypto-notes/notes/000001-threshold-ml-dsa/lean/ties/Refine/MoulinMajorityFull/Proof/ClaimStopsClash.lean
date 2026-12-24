import Refine.MoulinMajorityFull.Proof.ClaimStopsFits
import Refine.MoulinMajorityFull.Proof.ClaimStopsRare
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def mark : (x : Point) → x.Ans → Dig ⊕ Point
  | .inr (.hash _), y => .inl y
  | x, _ => .inr x
theorem mark_other {x : Point} (hx : ¬ ∃ h, x = .inr (.hash h)) (y : x.Ans) : mark x y = .inr x := by
  rcases x with z | (h | _ | _)
  · rfl
  · exact absurd ⟨h, rfl⟩ hx
  all_goals rfl
theorem spread : Collide.Spread (W := Party G → Dig) Point.dist (fun _ => mark) (1 / 2 ^ 512) := by
  intro _ x x' y' hne
  by_cases hx : ∃ h, x = .inr (.hash h)
  · obtain ⟨h, rfl⟩ := hx
    by_cases hx' : ∃ h', x' = .inr (.hash h')
    · obtain ⟨h', rfl⟩ := hx'
      show (PMF.uniformOfFintype Dig).toOuterMeasure {y : Dig | (Sum.inl y : Dig ⊕ Point) = Sum.inl y'} ≤ _
      have e : {y : Dig | (Sum.inl y : Dig ⊕ Point) = Sum.inl y'} = {y'} := by ext y; simp
      rw [e]
      refine unif_card_le {y'} 512 ?_
      rw [Set.card_singleton, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_mul,
        show (256 : ℕ) ^ 64 = (2 ^ 8) ^ 64 from rfl, ← pow_mul]
    · have e : {y : Point.Ans (.inr (.hash h)) | mark (.inr (.hash h)) y = mark x' y'} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [mark_other hx' y']
        simp [mark]
      rw [e, MeasureTheory.measure_empty]; exact zero_le
  · have e : {y : x.Ans | mark x y = mark x' y'} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [mark_other hx y]
      by_cases hx' : ∃ h', x' = .inr (.hash h')
      · obtain ⟨h', rfl⟩ := hx'; simp [mark]
      · rw [mark_other hx' y']; exact fun e => hne (Sum.inr.inj e)
    rw [e, MeasureTheory.measure_empty]; exact zero_le

abbrev PCall := Probe Point ⊕ Empty
abbrev PReply := Two (fun c : Probe Point => Point.Ans c.point) Nothing
def readP : Bool → Prog Point Point.Ans β → Prog PCall PReply β
  | _, .ret b => .ret b
  | l, .draw p f => .draw p fun c => readP l (f c)
  | true, .ask z f => .ask (.inl (.look z)) fun v => readP true (f v)
  | false, .ask z f => .ask (.inl (.ask z)) fun v => readP false (f v)
def idleP : (x : Move G) → Prog PCall PReply x.Reply
  | .ora z => readP false (call (Q := Point) (R := Point.Ans) (.inl z))
  | .fn f => readP false (call (Q := Point) (R := Point.Ans) (.inr f))
  | .committee .. => pure false
  | .spawn .. => pure false
  | .ask .. => pure (.word false)
def toCollide (k : Kit G) (P : ProgFed G α) (s : Party G → Dig) :
    Common.Relay (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) (α := α)) (fun c : Probe Point => Point.Ans c.point) where
  σ := Option P.σ
  Z := Empty
  V := Nothing
  ν := fun e => e.elim
  start := none
  answer
    | .start, _ => (fun t => (fun j => (k.K.gen (s j)).1, some t)) <$> readP true (P.first s)
    | .call x, some t => if x.isOra then (fun r => (r.1, some r.2)) <$> readP false (P.step x 0 t)
        else .draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readP true (P.step x u t)
    | .call x, none => (·, none) <$> idleP x
    | .finish _, st => pure (false, st)

theorem readP_bind (l : Bool) (p : Prog Point Point.Ans β) (f : β → Prog Point Point.Ans γ) :
    readP l (p.bind f) = (readP l p).bind fun b => readP l (f b) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => cases l <;> exact congrArg _ (funext ih)
theorem readP_map (l : Bool) (f : β → γ) (p : Prog Point Point.Ans β) : readP l (f <$> p) = f <$> readP l p :=
  readP_bind l p _
theorem plain_readP {f : Prog Point Point.Ans β} {k : ℕ} (h : Law.Plain (fun _ => true) f k) :
    Law.Plain (Sum.elim (fun c : Probe Point => c matches .ask _) fun _ => true) (readP false f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw q g ih => exact h.elim
  | ask z g ih => exact ⟨rfl, h.2.1, fun v => ih v (h.2.2 v)⟩

theorem answerC_msg (k : Kit G) (P : ProgFed G α) (s : Party G → Dig) {y : Move G} {t : P.σ} (hy : y.isOra = false) :
    ((toCollide k P s).answer (.call y) (some t) : Prog PCall PReply (y.Reply × Option P.σ)) =
      Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readP true (P.step y u t) := by
  show (if y.isOra = true then (fun r => (r.1, some r.2)) <$> readP false (P.step y 0 t)
      else Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readP true (P.step y u t) :
        Prog PCall PReply (y.Reply × Option P.σ)) = _
  rw [if_neg (by simp [hy])]
theorem answerC_ora (k : Kit G) (P : ProgFed G α) (s : Party G → Dig) {y : Move G} {t : P.σ} (hy : y.isOra = true) :
    ((toCollide k P s).answer (.call y) (some t) : Prog PCall PReply (y.Reply × Option P.σ)) =
      (fun r => (r.1, some r.2)) <$> readP false (P.step y 0 t) := by
  show (if y.isOra = true then (fun r => (r.1, some r.2)) <$> readP false (P.step y 0 t)
      else Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readP true (P.step y u t) :
        Prog PCall PReply (y.Reply × Option P.σ)) = _
  rw [if_pos hy]

theorem pointwise_toCollide (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (s : Party G → Dig) :
    Law.Pointwise (Frame.mark Move.isOra) (Sum.elim (fun c : Probe Point => c matches .ask _) fun _ => true) 2
      (toCollide k P s).answer := by
  intro x st hx
  rcases x with _ | y | a
  · exact absurd hx (by simp [Frame.mark])
  · have hy : y.isOra = true := hx
    rcases st with _ | t
    · rcases y with z | f | _ | _ | _
      · exact ⟨idleP (.ora z), plain_readP (f := call (Q := Point) (R := Point.Ans) (.inl z)) (k := 2) ⟨rfl, by norm_num, fun _ => trivial⟩, rfl⟩
      · exact ⟨idleP (.fn f), plain_readP (f := call (Q := Point) (R := Point.Ans) (.inr f)) (k := 2) ⟨rfl, by norm_num, fun _ => trivial⟩, rfl⟩
      all_goals exact absurd hy (by simp [Move.isOra])
    · obtain ⟨f, hf, e⟩ := hP.ora y t hy
      refine ⟨readP false f, plain_readP hf, ?_⟩
      rw [answerC_ora k P s hy, e 0, readP_map, map_map']
      rfl
  · exact absurd hx (by simp [Frame.mark])

abbrev allCalls : PCall → Bool := Sum.elim (fun _ : Probe Point => true) fun _ => false

theorem spends_readP_of (l : Bool) {P' : β → ℕ → Prop} {Q : β → Prop} :
    ∀ (q : Prog Point Point.Ans β) (c n : ℕ), Law.Spends (fun _ => true) q c (fun b _ => Q b) → c ≤ n →
      (∀ b m, Q b → n - c ≤ m → P' b m) → Law.Spends allCalls (readP l q) n P' := by
  intro q
  induction q with
  | ret b => intro c n hq _ h; exact h b n hq (Nat.sub_le _ _)
  | draw p f ih => intro c n hq hc h b hb; exact ih b c n (hq b hb) hc h
  | ask z f ih =>
    intro c n hq hc h
    have h1 : 1 ≤ c := by simpa using hq.1
    cases l
    all_goals exact ⟨by simp; omega, fun v => ih v (c - 1) (n - 1) (by simpa using hq.2 v) (by omega)
      fun b m hb hm => h b m hb (by omega)⟩

theorem own_servedC (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv) (s : Party G → Dig) :
    ∀ (p : Prog (Move G) Move.Reply α) (M' : ℕ), Law.Calls (fun x => !x.isOra) p M' → ∀ t m, Inv t → 2 ^ 43 * M' ≤ m →
      Law.Own (Frame.mark Move.isOra) allCalls (toCollide k P s).answer
        ((p.serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (Frame.finish a.1) .ret)
        (some t) m := by
  intro p
  induction p with
  | ret a => intro _ _ t m _ _; exact trivial
  | draw q f ih => intro M' hM t m ht hm b hb; exact ih b M' (hM b hb) t m ht hm
  | ask y f ih =>
    intro M' hM t m ht hm
    obtain ⟨h0, hk⟩ := hM
    cases hy : y.isOra with
    | true =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) M' := fun r => by simpa [hy] using hk r
      simp only [Prog.serve, Prog.bind, Law.Own, Frame.mark, hy, if_true]
      exact fun r => ih r M' (hk' r) t m ht hm
    | false =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) (M' - 1) := fun r => by simpa [hy] using hk r
      have h1 : 1 ≤ M' := by simpa [hy] using h0
      simp only [Prog.serve, Prog.bind, Law.Own, Frame.mark, hy, Bool.false_eq_true, if_false]
      rw [answerC_msg k P s hy]
      intro u _
      refine Law.spends_map.2 (spends_readP_of true (P.step y u t) (2 ^ 43) m (hP.step y u t hy ht) (by nlinarith) ?_)
      intro r m' hr hm'
      exact ih r.1 (M' - 1) (hk' r.1) r.2 m' hr (by
        have : 2 ^ 43 * M' = 2 ^ 43 * (M' - 1) + 2 ^ 43 := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega)

theorem fits_toCollide (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (s : Party G → Dig) (A : Attacker G α) (M : ℕ)
    (hM : Sends Move.isOra A M) :
    (toCollide k P s).Fits (Frame.mark Move.isOra) (· matches .ask _) (fun _ => true) (framed A) 2 (calls (sent M)) := by
  obtain ⟨Inv, hI⟩ := hP
  refine fits_of_own _ (pointwise_toCollide k P ⟨Inv, hI⟩ s) ?_
  show Law.Spends allCalls ((fun t => (fun j => (k.K.gen (s j)).1, some t)) <$> readP true (P.first s)) (calls (sent M)) _
  refine Law.spends_map.2 (spends_readP_of true (P.first s) (2 ^ 43) _ (hI.first s) (by unfold calls sent; omega) ?_)
  intro t m ht hm
  exact own_servedC k P Inv hI s _ M (hM _) t m ht (by
    have : 2 ^ 43 * (M + 1) ≤ calls (sent M) := by unfold calls sent; omega
    omega)
end Refine.MoulinMajorityFull
