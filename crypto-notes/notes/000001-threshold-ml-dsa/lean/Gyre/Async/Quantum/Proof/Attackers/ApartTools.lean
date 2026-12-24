import Gyre.Async.Quantum.Proof.Attackers.Online
import Gyre.Async.Quantum.Proof.Attackers.TwoTools
import Gyre.Async.Quantum.Statement.BuiltApart
open Common.Coin
noncomputable section
namespace Quantum
open Classical Function Common
variable {I U Q A G Z α α' β γ σ : Type} {R : Q → Type} {RA : A → Type} {RG : G → Type} {V : Z → Type}
section
variable {C : Type*} {K : Keeps R RG} {o : Q → Bool} {a : G → Bool} {k n n' r r' : ℕ} {P P' : C → Prop}
  {view : C → I → Common.Prog Q R α} {F F' : C → Common.Prog G RG β}
theorem BuiltApart.mono (b : BuiltApart K o a k n r P view F) (l : n ≤ n') (l' : r ≤ r') (i : ∀ c, P' c → P c) :
    BuiltApart K o a k n' r' P' view F :=
  let ⟨w, ok, h⟩ := b; ⟨w, ok, fun c => ⟨(h c).1, fun hP =>
    ⟨spends_grow ((h c).2 (i c hP)).1 l fun _ _ _ j u => u.more j,
      spends_grow ((h c).2 (i c hP)).2 l' fun _ _ _ j u => u.more j⟩⟩⟩
theorem BuiltApart.congr {T : Type} {fits : T → Prop} {ans : T → (x : Q) → Common.Prog (G ⊕ K.Z) (Two RG K.V) (R x)}
    (b : BuiltApart K o a k n r P view F) (d : K.T → T) (hd : ∀ t, K.fits t → fits (d t))
    (e : ∀ t x, o x → ans (d t) x = K.ans t x) : BuiltApart ⟨K.Z, K.V, K.ν, T, fits, ans⟩ o a k n r P view F := by
  obtain ⟨w, ok, h⟩ := b
  let w' : Wrap ⟨K.Z, K.V, K.ν, T, fits, ans⟩ I α β := ⟨w.σ, w.first, w.host, w.last, fun s => d (w.data s)⟩
  have own (m) (p : Common.Prog Q R α) : ∀ s j, w.Own o m p s j → w'.Own o m p s j := by
    induction p with
    | ret y => exact fun s j u => ⟨hd _ u.1, u.2⟩
    | draw q f ih => exact fun s j u b hb => ih b s j (u b hb)
    | ask x f ih =>
      intro s j u
      by_cases hx : o x
      · have u := (if_pos hx).mp u; exact (if_pos hx).mpr ⟨hd _ u.1, fun r => ih r s j (u.2 r)⟩
      · exact (if_neg hx).mpr (spends_grow ((if_neg hx).mp u) le_rfl fun _ _ _ l v => ih _ _ _ (v.more l))
  refine ⟨w', fun s x hx => ?_, fun c => ⟨(h c).1, fun hP =>
    ⟨spends_grow ((h c).2 hP).1 le_rfl fun _ _ _ l v => own _ _ _ _ (v.more l),
      spends_grow ((h c).2 hP).2 le_rfl fun _ _ _ l v => own _ _ _ _ (v.more l)⟩⟩⟩
  have := ok s x hx
  rw [← e _ x hx] at this
  exact this
end
theorem up_right (q : Common.Prog G RG γ) (m : ℕ) :
    Law.Spends Sum.isRight (up q : Common.Prog (G ⊕ Z) (Two RG V) γ) m fun _ m' => m' = m := by
  induction q with
  | ret y => rfl
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨Nat.zero_le _, fun v => ih v⟩
theorem spends_right (h : (x : A) → σ → Common.Prog G RG (RA x × σ)) {T : γ → ℕ → Prop} {q : Common.Prog (A ⊕ Z) (Two RA V) γ} {n : ℕ}
    {t : σ} (u : Law.Spends Sum.isRight q n T) : Law.Spends Sum.isRight (q.serve (beside h) t) n fun r m => T r.1 m := by
  induction q generalizing n t with
  | ret y => exact u
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih =>
    rcases x with x | z
    · exact spends_bind.2 (spends_imp (up_right (h x t) n) fun r m e => e ▸ ih r.1 (u.2 r.1))
    · exact ⟨u.1, fun v => ih v (u.2 v)⟩
variable {C : Type} {w : Code' U A RA α' G RG β} {a : A → Bool} {pass : Bool → (x : A) → Common.Prog G RG (RA x)} {f c l l' : ℕ}
  {K : Keeps R RA}
theorem under_right (v : U → Wrap K I α α') {o : Q → Bool} (p : Common.Prog Q R α) {u : U} {s : (v u).σ} {t : w.σ} {n : ℕ}
    (h : (v u).Own o Sum.isRight p s n) : (w.under pass v).Own o Sum.isRight p ⟨u, s, t⟩ n := by
  induction p generalizing s t n with
  | ret y =>
    exact ⟨h.1, calls_of_spends (P := fun _ _ => True) (spends_bind.2 (spends_imp (spends_right w.host
      (spends_of_calls' h.2)) fun r m _ => spends_imp (up_right _ m) fun _ _ _ => trivial))⟩
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    by_cases hx : o x
    · have v₁ := (if_pos hx).mp h
      exact (if_pos hx).mpr ⟨v₁.1, fun r => ih r (v₁.2 r)⟩
    · exact (if_neg hx).mpr (spends_map'.2 (spends_imp (spends_right w.host ((if_neg hx).mp h)) fun r m h₁ => ih _ h₁))
theorem below_apart {o : Q → Bool} {a' : G → Bool} {k n₁ n₂ : ℕ} {P : C → Prop} {view : C → I → Common.Prog Q R α}
    {S : C → U → Coin.Prog A RA α'} {F : (U → Coin.Prog A RA α') → Common.Prog G RG β}
    (hS : ∀ u, Above K o a k n₁ n₂ P view fun c => ofCoins (S c u)) (h : RunsInto a pass f c l l' F)
    (hp : ∀ b x, a x → Law.Plain a' (pass b x) 1) (hc : 1 ≤ c) :
    BuiltApart (K.via pass) o a' k (f + c * n₁ + l + l' * n₁) n₂ P view fun c => F (S c) := by
  obtain ⟨w, ok, hF⟩ := h
  choose v hv hs using hS
  have hp' : ∀ b x, a x → Bills (pass b x) 1 fun _ => True := fun b x hx => pays_of_plain (hp b x hx)
  refine ⟨w.under pass v, fun s x hx => ?_, fun y => ⟨?_, fun hP => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨e, pl⟩ := hv s.1 s.2.1 x hx
    refine ⟨?_, plain_routeBeside (hp _) pl⟩
    change _ <$> ((v s.1).host x s.2.1).serve _ _ = _
    rw [e, serve_map, serve_plain (fun y hy => ok.call y s.2.2 hy) pl, Functor.map_map, Functor.map_map]
  · rw [under_run]
    exact (hF _).trans ((Same.refl _).bind fun u => ((hs u.1 y).1.serve _ _).bind fun _ => .refl _)
  · refine spends_bind.2 (spends_imp (ok.first.up.spends _ (X := c * n₁ + (l + l' * n₁)) (by omega)) fun u m h => ?_)
    exact spends_map'.2 (spends_imp (spends_left ok hp' hc _ ((hs u.1 y).2 hP).1 h.1 (J := n₁) (by omega) h.2)
      fun r m' ⟨_, _, h₁, ht, hj, hm⟩ => under_left ok hp' hc v _ _ h₁ ht hj hm)
  · refine spends_bind.2 (spends_imp (up_right w.first n₂) fun u m e => ?_)
    subst e
    exact spends_map'.2 (spends_imp (spends_right w.host ((hs u.1 y).2 hP).2) fun r m' h₁ => under_right v _ h₁)
end Quantum
