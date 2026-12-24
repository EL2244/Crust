import Refine.MoulinMajorityFull.Proof.ClaimStopsFits
import Refine.MoulinMajorityFull.Proof.ClaimStopsFresh
open Common.ReprogramMany MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

abbrev fAsk : FCall → Bool := fun c => c matches .ask _

theorem plain_readF {f : Prog Point Point.Ans β} {k : ℕ} (h : Law.Plain (fun _ => true) f k) :
    Law.Plain (Sum.elim fAsk fun _ => true) (readF f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw q g ih => exact h.elim
  | ask z g ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    all_goals first
      | exact ⟨rfl, h.2.1, fun v => ih v (h.2.2 v)⟩
      | (simp only [readF]; split
         · exact ⟨rfl, h.2.1, fun v => ih v (h.2.2 v)⟩
         · exact ⟨rfl, h.2.1, fun v => ih v (h.2.2 v)⟩)

theorem spends_readF_of {P' : β → ℕ → Prop} {Q : β → Prop} :
    ∀ (q : Prog Point Point.Ans β) (c n : ℕ), Law.Spends (fun _ => true) q c (fun b _ => Q b) → c ≤ n →
      (∀ b m, Q b → n - c ≤ m → P' b m) →
      Law.Spends (Sum.elim fAsk fun _ => false) (readF q) n P' := by
  intro q
  induction q with
  | ret b => intro c n hq _ h; exact h b n hq (Nat.sub_le _ _)
  | draw p f ih => intro c n hq hc h b hb; exact ih b c n (hq b hb) hc h
  | ask z f ih =>
    intro c n hq hc h
    have h1 : 1 ≤ c := by simpa using hq.1
    have step : ∀ (e : ℕ), e ≤ 1 → ∀ v, Law.Spends (Sum.elim fAsk fun _ => false) (readF (f v)) (n - e) P' := fun e he v =>
      ih v (c - 1) (n - e) (by simpa using hq.2 v) (by omega) fun b m hb hm => h b m hb (by omega)
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    all_goals first
      | exact ⟨by simp, fun v => by simpa using step 0 (by omega) v⟩
      | (simp only [readF]; split
         · exact ⟨by simp; omega, fun v => by simpa using step 1 le_rfl v⟩
         · exact ⟨by simp, fun v => by simpa using step 0 (by omega) v⟩)

theorem spends_readFlag_of {Q : β → Prop} :
    ∀ (q : Prog Point Point.Ans β) (P' : β × Bool → ℕ → Prop) (c n : ℕ), Law.Spends (fun _ => true) q c (fun b _ => Q b) →
      c ≤ n → (∀ b m, Q b.1 → n - c ≤ m → P' b m) →
      Law.Spends (Sum.elim fAsk fun _ => false) (readFlag q) n P' := by
  intro q
  induction q with
  | ret b => intro P' c n hq _ h; exact h (b, false) n hq (Nat.sub_le _ _)
  | draw p f ih => intro P' c n hq hc h b hb; exact ih b P' c n (hq b hb) hc h
  | ask z f ih =>
    intro P' c n hq hc h
    have h1 : 1 ≤ c := by simpa using hq.1
    have side : ∀ v, Law.Spends (Sum.elim fAsk fun _ => false) (readFlag (f v)) n P' := fun v =>
      ih v P' (c - 1) n (by simpa using hq.2 v) (by omega) fun b m hb hm => h b m hb (by omega)
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact ⟨by simp, fun v => by simpa using side v⟩
    · exact ⟨by simp, fun v => by simpa using side v⟩
    · simp only [readFlag]
      split
      · refine ⟨by simp; omega, fun v => ?_⟩
        exact Law.spends_map.2 (ih v _ (c - 1) (n - 1) (by simpa using hq.2 v) (by omega) fun b m hb hm => h _ m hb (by omega))
      · exact ⟨by simp, fun v => by simpa using side v⟩
    · exact ⟨by simp, fun v => by simpa using side v⟩

theorem readF_bind (p : Prog Point Point.Ans β) (f : β → Prog Point Point.Ans γ) :
    readF (p.bind f) = (readF p).bind fun b => readF (f b) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact congrArg _ (funext ih)
    · exact congrArg _ (funext ih)
    · simp only [Prog.bind, readF]
      split
      · exact congrArg _ (funext ih)
      · exact congrArg _ (funext ih)
    · exact congrArg _ (funext ih)
theorem readF_map (f : β → γ) (p : Prog Point Point.Ans β) : readF (f <$> p) = f <$> readF p := readF_bind p _

theorem pointwise_toFresh (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) :
    Law.Pointwise (Frame.mark Move.isOra) (Sum.elim fAsk fun _ => true) 2 (toFresh k P src).answer := by
  intro x st hx
  rcases x with _ | y | a
  · exact absurd hx (by simp [Frame.mark])
  · have hy : y.isOra = true := hx
    rcases st with ⟨_ | t, b⟩
    · rcases y with z | f | _ | _ | _
      · exact ⟨idleF (.ora z), plain_readF (f := call (Q := Point) (R := Point.Ans) (.inl z)) (k := 2) ⟨rfl, by norm_num, fun _ => trivial⟩, rfl⟩
      · exact ⟨idleF (.fn f), plain_readF (f := call (Q := Point) (R := Point.Ans) (.inr f)) (k := 2) ⟨rfl, by norm_num, fun _ => trivial⟩, rfl⟩
      all_goals exact absurd hy (by simp [Move.isOra])
    · obtain ⟨f, hf, e⟩ := hP.ora y t hy
      refine ⟨readF f, plain_readF hf, ?_⟩
      show (if y.isOra = true then (fun r => (r.1, (some r.2, b))) <$> readF (P.step y 0 t)
          else Prog.ask (Sum.inl (Call.set (setDist src y t))) fun z =>
            (fun r => (r.1.1, (some r.1.2, b || r.2))) <$> readFlag (P.step y z.2 t) :
            Prog FAll FAns (y.Reply × (Option P.σ × Bool))) = ((fun x => (x, (some t, b))) <$> readF f : Prog FAll FAns (y.Reply × (Option P.σ × Bool)))
      rw [if_pos hy, e 0, readF_map, map_map']
      rfl
  · exact absurd hx (by simp [Frame.mark])

abbrev fOwn : FAll → Bool := Sum.elim fAsk fun _ => false

theorem answer_msgF (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) {y : Move G} {t : P.σ}
    (b : Bool) (hy : y.isOra = false) :
    ((toFresh k P src).answer (.call y) (some t, b) : Prog FAll FAns (y.Reply × (Option P.σ × Bool))) =
      Prog.ask (Sum.inl (Call.set (setDist src y t))) fun z =>
        (fun r => (r.1.1, (some r.1.2, b || r.2))) <$> readFlag (P.step y z.2 t) := by
  show (if y.isOra = true then (fun r => (r.1, (some r.2, b))) <$> readF (P.step y 0 t)
      else Prog.ask (Sum.inl (Call.set (setDist src y t))) fun z =>
        (fun r => (r.1.1, (some r.1.2, b || r.2))) <$> readFlag (P.step y z.2 t) :
        Prog FAll FAns (y.Reply × (Option P.σ × Bool))) = _
  rw [if_neg (by simp [hy])]

theorem own_servedF (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv)
    (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) :
    ∀ (p : Prog (Move G) Move.Reply α) (M' : ℕ), Law.Calls (fun x => !x.isOra) p M' → ∀ t b m, Inv t → 2 ^ 43 * M' ≤ m →
      Law.Own (Frame.mark Move.isOra) fOwn (toFresh k P src).answer
        ((p.serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (Frame.finish a.1) .ret)
        (some t, b) m := by
  intro p
  induction p with
  | ret a => intro _ _ t b m _ _; exact trivial
  | draw q f ih => intro M' hM t b m ht hm c hc; exact ih c M' (hM c hc) t b m ht hm
  | ask y f ih =>
    intro M' hM t b m ht hm
    obtain ⟨h0, hk⟩ := hM
    cases hy : y.isOra with
    | true =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) M' := fun r => by simpa [hy] using hk r
      simp only [Prog.serve, Prog.bind, Law.Own, Frame.mark, hy, if_true]
      exact fun r => ih r M' (hk' r) t b m ht hm
    | false =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) (M' - 1) := fun r => by simpa [hy] using hk r
      have h1 : 1 ≤ M' := by simpa [hy] using h0
      simp only [Prog.serve, Prog.bind, Law.Own, Frame.mark, hy, Bool.false_eq_true, if_false]
      rw [answer_msgF k P src b hy]
      refine ⟨by simp [fAsk], fun z => ?_⟩
      simp only [fOwn, Sum.elim_inl, fAsk, Bool.toNat_false, Nat.sub_zero]
      refine Law.spends_map.2 (spends_readFlag_of (P.step y z.2 t) _ (2 ^ 43) m (hP.step y z.2 t hy ht) (by nlinarith) ?_)
      intro r m' hr hm'
      exact ih r.1.1 (M' - 1) (hk' r.1.1) r.1.2 (b || r.2) m' hr (by
        have : 2 ^ 43 * M' = 2 ^ 43 * (M' - 1) + 2 ^ 43 := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega)

theorem own_toFresh (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv)
    (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (A : Attacker G α) (M n : ℕ)
    (hM : Sends Move.isOra A M) (hn : 2 ^ 43 * (M + 1) ≤ n) :
    Law.Own (Frame.mark Move.isOra) fOwn (toFresh k P src).answer (framed A) (toFresh k P src).start n := by
  show Law.Spends fOwn (Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun s =>
    (fun t => (fun j => (k.K.gen (s j)).1, (some t, false))) <$> readF (P.first s)) n _
  intro s _
  refine Law.spends_map.2 (spends_readF_of (P.first s) (2 ^ 43) n (hP.first s) (by nlinarith) ?_)
  intro t m ht hm
  exact own_servedF k P Inv hP src _ M (hM _) t false m ht (by
    have : 2 ^ 43 * (M + 1) = 2 ^ 43 * M + 2 ^ 43 := by ring
    omega)

theorem fits_toFresh (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (A : Attacker G α) (M : ℕ) (hM : Sends Move.isOra A M) :
    (toFresh k P src).Fits (Frame.mark Move.isOra) fAsk fAsk (framed A) 2 (calls (sent M)) :=
  hP.elim fun Inv hI => fits_of_own _ (pointwise_toFresh k P hP src)
    (own_toFresh k P Inv hI src A M _ hM (by unfold calls sent; omega))
end Refine.MoulinMajorityFull
