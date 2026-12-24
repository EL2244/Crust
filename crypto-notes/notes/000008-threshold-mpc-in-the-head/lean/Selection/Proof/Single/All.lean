import Selection.Proof.Single.Main
import Selection.Proof.Single.Calls
import Selection.Proof.Single.Digest
import Selection.Proof.Single.ToyWins
import Selection.Proof.Single.ToyHyp
import Selection.Proof.Single.ToyDigest
import Selection.Proof.Single.ToyKeyOnly
import Selection.Proof.Single.ToyBirthday
/-! The statements that combine the others. -/
namespace Selection.Single
open Faest Scheme Toy
open Faest.Prog hiding pure bind

theorem atMost_imp {S : Sig} {α : Type} {P Q : S.Q → Bool} (h : ∀ q, Q q → P q) {a : Prog S α}
    (ha : a.AtMost P 0) : a.AtMost Q 0 := by
  induction a with
  | pure => trivial
  | unif n k ih => exact fun i => ih i (ha i)
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 ha
    refine atMost_query.2 ⟨fun hq => h1 (h q hq), fun r => ?_⟩
    have := h2 r
    simp only [Nat.zero_sub, ite_self] at this ⊢
    exact ih r this

theorem toy_nmaForger {h k d γ : Nat} (hh : h ≤ 128) (A : (scheme 128 h k d γ).PreForger) (q : Nat)
    (hA : (scheme 128 h k d γ).Bounded A q 1) (hO : (A ()).AtMost PreQ.isOther 0) :
    mean (fun f => (scheme 128 h k d γ).probROM f
      ((scheme 128 h k d γ).nmaGame ((scheme 128 h k d γ).nmaForger sim A))) ≤ (q + 1) / 2 ^ h + (q + 2) / 2 ^ 128 := by
  have hn (P) : (A ()).AtMost (PreQ.calls (Query.otherIn P)) 0 :=
    atMost_imp (fun x hx => by rcases x with (_ | _ | _) | _ | _ <;> first | rfl | cases hx) hO
  have hs (P : Q 128 h → Bool) (m) (hP : ∀ ch z, P (.mk ch z) → 1 ≤ m) (ch) :
      (sim (lam := 128) (h := h) (k := k) (d := d) (γ := γ) () ch).AtMost P m := by
    have h0 : (element 128 : Prog (O 128 h) _).AtMost P 0 := (atMost_bits 128 0).map _
    refine AtMost.mono (h0.bind (m := k * 0 + m) fun z => (atMost_vec h0 k).bind (m := m) fun a => ?_) (by omega)
    exact atMost_query.2 ⟨hP (ch.getD 0) z, fun _ => trivial⟩
  exact toyKeyOnly h k d γ hh _ q (hashCalls _ sim A q 1 hA ()).2.1
    ((otherCalls _ sim A () isMk 0 1 (hn _) (hA ()).2).1 0 1 (fun _ => trivial) (hs _ _ fun _ _ _ => Nat.le_refl 1))
    ((otherCalls _ sim A () isSecret 0 1 (hn _) (hA ()).2).1 0 0 (fun _ => trivial) (hs _ _ fun _ _ h => nomatch h))

theorem toyHidden : ToyHidden := by
  intro h hh S A q hA hO
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (toy_nmaForger hh A q hA hO))
  have : ∀ w E, S.probROM (world w E) (S.preGame A) ≤
      S.probROM (world w E) (S.nmaGame (S.nmaForger sim A)) + (q + 1) / 2 ^ 256 := fun w E => by
    have ⟨h1, h2, _⟩ := toyHypotheses 128 h 2 0 0 w E
    have := preFromKeyOnly S (world w E) sim _ rfl h1 A q 1 hA
    rw [h2] at this
    simp only [guessTerm] at this
    grind
  unfold mean
  rw [← expect_const (element 128) ((q + 1 : Rat) / 2 ^ 256), ← expect_add]
  refine expect_mono _ fun w => ?_
  rw [← expect_const (element 128) ((q + 1 : Rat) / 2 ^ 256), ← expect_add]
  refine expect_mono _ fun u => ?_
  rw [← expect_const (element 128) ((q + 1 : Rat) / 2 ^ 256), ← expect_add]
  exact expect_mono _ fun v => this ..

theorem of_viaDigest {S : Scheme} {n : Nat} {α : Type} {P : MsgQ S → Bool} {P' : S.Query → Bool}
    (h : (P = MsgQ.isDigest ∧ P' = Query.isLast) ∨ (P = MsgQ.calls Query.isHash ∧ P' = Query.isHash))
    {p : Prog S.All α} {m : Nat} (H : (p.lift (S.viaDigest n)).AtMost P m) : p.AtMost P' m := by
  induction p generalizing m with
  | pure => trivial
  | unif j k ih => exact fun i => ih i (H i)
  | query q k ih =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases q
    · exact fun r => ih r (H r)
    · exact fun r => ih r (H r)
    · exact ⟨H.1, fun r => ih r (H.2 (0 : BitVec n) r)⟩
    · exact fun r => ih r (H r)
    · exact ⟨H.1, fun r => ih r (H.2 r)⟩
    · exact ⟨(H (0 : BitVec n)).1, fun r => ih r ((H (0 : BitVec n)).2 r)⟩

theorem toyDigestCalls : ToyDigestCalls := by
  intro lam h k d γ n μ B
  refine ⟨fun H => ?_, fun H => signer_needs μ (of_viaDigest (.inr ⟨rfl, rfl⟩) H), fun H => absurd H.1 (by decide)⟩
  have := ((digestCalls (scheme lam h k d γ) n (signer μ) () 0).1 (of_viaDigest (n := n) (p := signer μ ()) (.inl ⟨rfl, rfl⟩) H)).2
  simpa using (signer_strings ..).1 this

theorem toyPublic : ToyPublic := by
  intro k d γ h S
  have hb := birthday_bounded (lam := 128) (h := 16) (k := k) (d := d) (γ := γ) 1024
  exact ⟨hb.1, hb.2, birthday_wins k d γ h,
    Rat.le_trans (toy_nmaForger (by decide) _ 1024 hb.1 hb.2) (by decide +kernel)⟩

end Selection.Single
