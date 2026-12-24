import Rime.Estimates.Repair.Proof.MoveKemCallsP
import Rime.Estimates.Repair.Proof.MoveKemGiveCouple
import Rime.Estimates.Repair.Proof.MoveKemGiveF
import Rime.Estimates.Repair.Proof.MoveKemRelF
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Tool.Hyb
open scoped ENNReal
section
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
  {A : Tab V} {B : Tab V'} {I : α → Tab V → β → Tab V' → Prop}
theorem lazyT_call_none {z : Z} {g : V z → Prog Z V α} (h : A z = none) :
    lazyT ν (call z >>= g) A = (ν z).bind fun v => lazyT ν (g v) (update A z (some v)) := by
  rw [lazyT_bind, show (call z : Prog Z V _) = .ask z .ret from rfl, lazyT_ask_none _ h, PMF.bind_bind]
  simp only [lazyT_ret, PMF.pure_bind]
theorem LC.fresh2 {z₁ z₂ : Z} {z' : Z'} (hne : z₁ ≠ z₂) {f₁ : V' z' → V z₁} {f₂ : V' z' → V z₂}
    {k : V z₁ → V z₂ → Prog Z V α} {k' : V' z' → Prog Z' V' β} (h₁ : A z₁ = none) (h₂ : A z₂ = none) (h' : B z' = none)
    (law : (ν' z').map (fun y => (f₁ y, f₂ y)) = (ν z₁).bind fun a => (ν z₂).map fun b => (a, b))
    (i : ∀ y, LC ν ν' (k (f₁ y) (f₂ y)) (update (update A z₁ (some (f₁ y))) z₂ (some (f₂ y))) (k' y)
      (update B z' (some y)) I) :
    LC ν ν' (call z₁ >>= fun a => call z₂ >>= fun b => k a b) A (call z' >>= k') B I := fun F F' le => by
  rw [lazyT_call_none h₁, lazyT_call_none h', avg_bind', avg_bind']
  have e (v : V z₁) : avg (lazyT ν (call z₂ >>= fun b => k v b) (update A z₁ (some v))) F =
      avg (ν z₂) fun w => avg (lazyT ν (k v w) (update (update A z₁ (some v)) z₂ (some w))) F := by
    rw [lazyT_call_none (by rw [update_of_ne hne.symm]; exact h₂), avg_bind']
  simp only [e]
  calc avg (ν z₁) (fun v => avg (ν z₂) fun w => avg (lazyT ν (k v w) (update (update A z₁ (some v)) z₂ (some w))) F)
      = avg ((ν z₁).bind fun a => (ν z₂).map fun b => (a, b))
          (fun p => avg (lazyT ν (k p.1 p.2) (update (update A z₁ (some p.1)) z₂ (some p.2))) F) := by
        rw [avg_bind']; simp only [Hyb.avg_map]
    _ = avg (ν' z') (fun y => avg (lazyT ν (k (f₁ y) (f₂ y)) (update (update A z₁ (some (f₁ y))) z₂ (some (f₂ y)))) F) := by
        rw [← law, Hyb.avg_map]
    _ ≤ _ := avg_mono _ fun y => i y F F' le
end
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
theorem kem_bind_serveF (x : Last G) (f : Lasting.Reply x → Top T α) (t₁ : Still.State T) (b₁ : Bk G × Unit) :
    (kem x >>= f).serve (downL false c) (t₁, b₁) =
      downL false c (.inl (.inl x)) (t₁, b₁) >>= fun r => (f r.1).serve (downL false c) r.2 := by
  rw [Keygen.serve_bind']; unfold kem; rw [serve_call]
theorem downL_enc_newF (l : Lab G) (d : Gift G) (t₁ : Still.State T) (b : Bk G × Unit) (h : b.1.again l d = none)
    (hc : l ∈ b.1.keys ∧ b.1.count l < M.perKey) : downL false c (.inl (.inl (.enc l d))) (t₁, b) =
      (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) >>= fun x =>
        (call (Sum.inr (Sum.inr (l, d))) : Prog (Z5 T) (V5 T) (Key × Key)) >>= fun mm =>
          pure (some ((G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, mm.2), t₁,
            ({ b.1 with made := b.1.made ++ [(l, d, (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, mm.2)] }, ())) := by
  obtain ⟨bk, ⟨⟩⟩ := b
  rw [downL_last]
  unfold lastHost lastingG lasting
  simp only [Lasting.serve]
  rw [h]; dsimp only; rw [if_pos hc]; rfl
omit M in
theorem sentAfter_corrupt (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (ct : G.W.kem.CT) (hq : ¬ Honest q) :
    sentAfter s₁ n gid i q m k ct = s₁ := by
  unfold sentAfter; rw [if_neg fun h => hq h.1]
omit M in
theorem sentAfter_old (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (ct : G.W.kem.CT) {o : Sent G}
    (ho : s₁.sent.find? (·.m = m) = some o) : sentAfter s₁ n gid i q m k ct = s₁ := by
  unfold sentAfter; rw [if_neg fun h => by simp [ho] at h]
theorem couple_restF (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (cc : G.W.kem.CT × Key) (t₁ : Still.State T)
    (b₁ : Bk G × Unit) (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)) (g₁ : GoodF (sentAfter s₁ n gid i q m k cc.1) b₁.1 A₁ B₁)
    (ag₁ : ∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) :
    LC law3 law5 ((restL s₁ n gid i q m k cc).serve down t₁) A₁
      ((up (restL s₁ n gid i q m k cc)).serve (downL false c) (t₁, b₁)) B₁ PostF := by
  rw [serve_up]
  have hP : ∀ k' (u : Still.Keygen.SeedUse), ((Shaped (.fresh k' u : Spot G)).isSome || isKey (.fresh k' u : Spot G)) = false :=
    fun _ _ => rfl
  have calls : Law.Calls markF ((restL s₁ n gid i q m k cc).serve down t₁) 0 := by
    refine calls_serve_down (fun sp => (Shaped sp).isSome || isKey sp) ?_ t₁
    unfold restL
    exact calls_add (n := 0) (m := 0) (calls_below' _ _) fun _ => calls_add (n := 0) (m := 0)
      (calls_add (n := 0) (m := 0) (calls_textP _ hP _ (calls_stream ..)) fun _ => trivial) fun _ => trivial
  have lv : Leaves (fun y => y.1.2 = sentAfter s₁ n gid i q m k cc.1) ((restL s₁ n gid i q m k cc).serve down t₁) := by
    refine leaves_serve (P := fun y : Option (Parcel G) × Over G => y.2 = sentAfter s₁ n gid i q m k cc.1) ?_ t₁
    unfold restL; dsimp only
    exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
  refine ((LC.left (ν := law3) (μ := Lasting.law) markF _ A₁ B₁ calls fun z hz => ?_).leaves lv).mapR
    fun r A₂ r' B₂ ⟨⟨e, ha, hb, hw⟩, hs⟩ => ?_
  · rcases z with sp | o
    · exact g₁.same sp fun hm => by rw [g₁.moved hm] at hz; cases hz
    · exact ag₁ o
  · subst e
    refine ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun _ => ?_⟩
    rw [hs]; exact g₁.kept (Calm.refl _) rfl ha hb hw
end Rime.Estimates.Repair.Moves.Kem
