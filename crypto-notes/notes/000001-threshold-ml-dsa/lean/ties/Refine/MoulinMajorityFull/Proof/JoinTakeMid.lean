import Refine.MoulinMajorityFull.Proof.JoinTakeRun
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem runP_draw_sixty {Q σ α : Type} {R : Q → Type} (ans : (q : Q) → σ → Feed → R q × σ × Feed)
    (p : PMF Sixty') (kk : Sixty' → Prog Q R α) (s : σ) (f : Feed) (v : Sixty') (u : List Sixty') (hf : f.u = v :: u) :
    runP ch ans (.draw p kk) s f = runP ch ans (kk v) s ⟨u, f.i⟩ := by
  simp only [runP, hf]; rfl

theorem runP_each_ask {ρ : Type} (ans : (q : KemCall G ⊕ Fun) → ρ → Feed → Two KemCall.Reply Fun.Ans q × ρ × Feed)
    (hans : ∀ g r f, ans (.inr g) r f = ((X.fn g : Two KemCall.Reply Fun.Ans (.inr g)), r, f)) (w : String) (n : ℕ)
    (ps : Fin n → List Bytes) (r : ρ) (f : Feed) :
    runP ch ans (each n fun j => (Prog.ask (Sum.inr (Fun.g (label w) (encode (ps j)))) Prog.ret : Sf G MoulinMajority.Stream)) r f =
      (fun j => X.fn (.g (label w) (encode (ps j))), r, f) := runP_each_fn X ch ans hans w n ps r f
def srcW (s : Safe G) (v : Sixty') : MoulinMajority.Stream := X.fn (.g (label "source") (encode [List.ofFn v, s.hedge.1, le 8 s.hedge.2]))
def wideSafe (s : Safe G) (v : Sixty') : Safe G :=
  let hd := (s.hedge.1, s.hedge.2 + 1)
  { s with hedge := hd, u := srcW X s v, pos := 64 }
theorem safeAt_wide (s : Safe G × KemState G) (f : Feed) (v : Sixty') (u : List Sixty') (hf : f.u = v :: u) :
    safeAt k X ch .wideMask s f = (wideOf fun j => X.fn (.g (label "draw") (encode [(srcW X s.1 v).read 0 64, text "wide", le 2 j])),
      (wideSafe X s.1 v, s.2), ⟨u, f.i⟩) := by
  have hdraw : ∀ {σ : Type} (ans : (q : KemCall G ⊕ Fun) → σ → Feed → Two KemCall.Reply Fun.Ans q × σ × Feed) (s' : σ),
      runP ch ans (Prog.draw (unif (Fin 64 → Fin 256)) Prog.ret) s' f = (v, s', ⟨u, f.i⟩) :=
    fun ans s' => runP_draw_sixty ch ans _ _ s' f v u hf
  have hdraw2 : ∀ {σ : Type} (ans : (q : KemCall G ⊕ Fun) → σ → Feed → Two KemCall.Reply Fun.Ans q × σ × Feed) (s' : σ),
      runP ch ans (fresh 64) s' f = (List.ofFn v, s', ⟨u, f.i⟩) := by
    intro σ ans s'; unfold fresh sample; rw [runP_map]; simp only [runP, hf]; rfl
  have hmap : ∀ {σ α β : Type} (ans : (q : KemCall G ⊕ Fun) → σ → Feed → Two KemCall.Reply Fun.Ans q × σ × Feed) (g : α → β)
      (a : α) (s' : σ) (f' : Feed), runP ch ans (g <$> (pure a : Sf G α)) s' f' = (g a, s', f') := fun _ _ _ _ _ => rfl
  unfold safeAt
  simp only [Safe.answer, Safe.source, Safe.next, runP_bind, runP_map, Safe.gAt, runP_ask_ret,
    runP_pure, ↓reduceIte, Nat.reducePow, Nat.reduceAdd, Nat.reduceLT, hmap]
  rw [hdraw2]
  simp only
  rw [hmap]
  simp only
  rw [runP_each_ask X ch _ (fun _ _ _ => rfl)]
  rfl
end Refine.MoulinMajorityFull
