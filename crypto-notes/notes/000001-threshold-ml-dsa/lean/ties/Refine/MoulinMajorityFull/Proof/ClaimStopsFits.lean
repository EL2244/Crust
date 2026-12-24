import Refine.MoulinMajorityFull.Proof.ClaimStopsGame
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

abbrev SCall := Search.Call Empty Point ⊕ Empty
abbrev SReply := Two (Search.Call.Reply Nothing Point.Ans) Nothing

theorem readAs_bind (l : Bool) (p : Prog Point Point.Ans β) (f : β → Prog Point Point.Ans γ) :
    readAs l (p.bind f) = (readAs l p).bind fun b => readAs l (f b) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => cases l <;> exact congrArg _ (funext ih)
theorem readAs_map (l : Bool) (f : β → γ) (p : Prog Point Point.Ans β) : readAs l (f <$> p) = f <$> readAs l p :=
  readAs_bind l p _
theorem map_map' {Q : Type} {R : Q → Type} (f : β → γ) (g : α → β) (p : Prog Q R α) : f <$> (g <$> p) = (f ∘ g) <$> p := by
  simp only [Law.map_eq, Law.bind_assoc]; rfl

theorem plain_readAs {f : Prog Point Point.Ans β} {k : ℕ} (h : Law.Plain (fun _ => true) f k) :
    Law.Plain (Sum.elim (fun c : Search.Call Empty Point => !c matches .look _) fun _ => true) (readAs false f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw q g ih => exact h.elim
  | ask z g ih => exact ⟨rfl, h.2.1, fun v => ih v (h.2.2 v)⟩

theorem pointwise_toSearch (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (s : Party G → Dig) :
    Law.Pointwise (Frame.mark Move.isOra) (Sum.elim (fun c : Search.Call Empty Point => !c matches .look _) fun _ => true) 2
      (toSearch k P s).answer := by
  intro x st hx
  rcases x with _ | y | a
  · exact absurd hx (by simp [Frame.mark])
  · have hy : y.isOra = true := hx
    rcases st with _ | t
    · rcases y with z | f | _ | _ | _
      · exact ⟨idle (.ora z), plain_readAs (f := call (Q := Point) (R := Point.Ans) (.inl z)) (k := 2) ⟨rfl, by norm_num, fun _ => trivial⟩, rfl⟩
      · exact ⟨idle (.fn f), plain_readAs (f := call (Q := Point) (R := Point.Ans) (.inr f)) (k := 2) ⟨rfl, by norm_num, fun _ => trivial⟩, rfl⟩
      all_goals exact absurd hy (by simp [Move.isOra])
    · obtain ⟨f, hf, e⟩ := hP.ora y t hy
      refine ⟨readAs false f, plain_readAs hf, ?_⟩
      show (if y.isOra = true then (fun r => (r.1, some r.2)) <$> readAs false (P.step y 0 t)
          else Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readAs true (P.step y u t) :
            Prog SCall SReply (y.Reply × Option P.σ)) = ((fun x => (x, some t)) <$> readAs false f : Prog SCall SReply (y.Reply × Option P.σ))
      rw [if_pos hy, e 0, readAs_map, map_map']
      rfl
  · exact absurd hx (by simp [Frame.mark])

theorem spends_readAs_of (l : Bool) {P' : β → ℕ → Prop} {Q : β → Prop} :
    ∀ (q : Prog Point Point.Ans β) (c n : ℕ), Law.Spends (fun _ => true) q c (fun b _ => Q b) → c ≤ n →
      (∀ b m, Q b → n - c ≤ m → P' b m) →
      Law.Spends (Sum.elim (fun c : Search.Call Empty Point => !c matches .other _) fun _ => false) (readAs l q) n P' := by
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

abbrev notOther : SCall → Bool := Sum.elim (fun c : Search.Call Empty Point => !c matches .other _) fun _ => false

theorem answer_msg (k : Kit G) (P : ProgFed G α) (s : Party G → Dig) {y : Move G} {t : P.σ} (hy : y.isOra = false) :
    ((toSearch k P s).answer (.call y) (some t) : Prog SCall SReply (y.Reply × Option P.σ)) =
      Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readAs true (P.step y u t) := by
  show (if y.isOra = true then (fun r => (r.1, some r.2)) <$> readAs false (P.step y 0 t)
      else Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readAs true (P.step y u t) :
        Prog SCall SReply (y.Reply × Option P.σ)) = _
  rw [if_neg (by simp [hy])]

theorem own_served (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv) (s : Party G → Dig) :
    ∀ (p : Prog (Move G) Move.Reply α) (M' : ℕ), Law.Calls (fun x => !x.isOra) p M' → ∀ t m, Inv t → 2 ^ 43 * M' ≤ m →
      Law.Own (Frame.mark Move.isOra) notOther (toSearch k P s).answer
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
      rw [answer_msg k P s hy]
      intro u _
      refine Law.spends_map.2 (spends_readAs_of true (P.step y u t) (2 ^ 43) m (hP.step y u t hy ht) (by nlinarith) ?_)
      intro r m' hr hm'
      exact ih r.1 (M' - 1) (hk' r.1) r.2 m' hr (by
        have : 2 ^ 43 * M' = 2 ^ 43 * (M' - 1) + 2 ^ 43 := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega)

theorem own_toSearch (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv) (s : Party G → Dig) (A : Attacker G α) (M n : ℕ)
    (hM : Sends Move.isOra A M) (hn : 2 ^ 43 * (M + 1) ≤ n) :
    Law.Own (Frame.mark Move.isOra) notOther (toSearch k P s).answer (framed A) (toSearch k P s).start n := by
  show Law.Spends notOther ((fun t => (fun j => (k.K.gen (s j)).1, some t)) <$> readAs false (P.first s)) n _
  refine Law.spends_map.2 (spends_readAs_of false (P.first s) (2 ^ 43) n (hP.first s) (by nlinarith) ?_)
  intro t m ht hm
  exact own_served k P Inv hP s _ M (hM _) t m ht (by
    have : 2 ^ 43 * (M + 1) = 2 ^ 43 * M + 2 ^ 43 := by ring
    omega)

theorem fits_toSearch (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (s : Party G → Dig) (A : Attacker G α) (M : ℕ)
    (hM : Sends Move.isOra A M) :
    (toSearch k P s).Fits (Frame.mark Move.isOra) (fun c => !c matches .look _) (fun c => !c matches .other _) (framed A) 2
      (calls (sent M)) :=
  hP.elim fun Inv hI => fits_of_own _ (pointwise_toSearch k P hP s) (own_toSearch k P Inv hI s A M _ hM (by unfold calls sent; omega))
end Refine.MoulinMajorityFull
