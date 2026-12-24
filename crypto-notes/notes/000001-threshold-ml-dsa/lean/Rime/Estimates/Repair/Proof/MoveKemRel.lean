import Rime.Estimates.Repair.Proof.MoveKemCalls
import Rime.Estimates.Repair.Proof.MoveKemFlat
import Rime.Estimates.Repair.Proof.MoveKemLazy
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type}
def kemCell (l : Lab G) : Spot G := .mend (.inr l.1) l.2.1 (.kem (number l.2.2))
def coinCell (d : Gift G) : Spot G := .mend d.1 d.2.1 (.coin (number d.2.2.1) (number d.2.2.2.1) d.2.2.2.2)
def label (s : Over G) (d : Gift G) : Option (Lab G) :=
  (s.shown.reverse.find? fun y => (y.1, y.2.1, y.2.2.1) = (d.2.1, d.2.2.2.1, d.2.2.2.2)).map fun y => (y.2.2.2, d.2.1, d.2.2.2.1)
def Moved (s : Over G) (z : Spot G) : Prop := (∃ l ∈ s.pairs, z = kemCell l) ∨ ∃ d ∈ s.gifts, z = coinCell d
variable [M : Caps]
structure Good (s : Over G) (bk : Bk G) (A : Tab (V3 T)) (B : Tab (V5 T)) : Prop where
  keys : bk.keys = s.pairs
  same : ∀ z, ¬ Moved s z → A (.inl z) = B (.inl (.inl z))
  seed : ∀ l ∈ s.pairs, A (.inl (kemCell l)) = B (.inr (.inl l))
  coin : ∀ d ∈ s.gifts, ∃ l, label s d = some l ∧ A (.inl (coinCell d)) = (B (.inr (.inr (l, d)))).map Prod.fst
  seedNone : ∀ l, l ∉ s.pairs → B (.inr (.inl l)) = none
  coinMade : ∀ l d, B (.inr (.inr (l, d))) ≠ none → ∃ e ∈ bk.made, e.1 = l ∧ e.2.1 = d
  made : ∀ e ∈ bk.made, e.2.1 ∈ s.gifts ∧ label s e.2.1 = some e.1 ∧ ∃ x m, B (.inr (.inl e.1)) = some x ∧
    B (.inr (.inr (e.1, e.2.1))) = some m ∧ G.W.kem.enc (G.W.kem.gen x).1 m.1 = (e.2.2.1, e.2.2.2)
  nodup : (bk.made.map fun e => (e.1, e.2.1)).Nodup
  fresh : ∀ z g, Shaped z = some g → g ∉ s.far → ¬ Moved s z → B (.inl (.inl z)) = none
  pairs : ∀ l ∈ s.pairs, l.2.1 ∈ s.near.map (·.1) ∧ Honest l.2.2
  gifts : ∀ d ∈ s.gifts, d.2.1 ∈ s.near.map (·.1) ∧ Honest d.2.2.1 ∧ Honest d.2.2.2.1 ∧ label s d ≠ none
  signers : ∀ y ∈ s.signers, Honest y.2.2.2 ∧ y.2.2.1 ∈ s.near.map (·.1)
  shown : ∀ y ∈ s.shown, (y.2.2.2, y.1, y.2.1) ∈ s.pairs ∧ ∃ x, B (.inr (.inl (y.2.2.2, y.1, y.2.1))) = some x ∧
    (G.W.kem.gen x).1 = y.2.2.1
  cap : ∀ d : Gift G, (s.gifts.countP fun y => (y.2.1, y.2.2.2) = (d.2.1, d.2.2.2)) ≤ M.perKey
  giftsNodup : s.gifts.Nodup
  disj : ∀ g ∈ s.near.map (·.1), g ∉ s.far
def Rel (u : (Over G × Still.State T) × Tab (V3 T)) (v : ((Over G × Still.State T) × (Bk G × Unit)) × Tab (V5 T)) : Prop :=
  v.1.1 = u.1 ∧ (∀ o, u.2 (.inr o) = v.2 (.inl (.inr o))) ∧ (u.1.1.lost = false → Good u.1.1 v.1.2.1 u.2 v.2)

section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
omit M in
theorem lazyT_leaves {P : α → Prop} {q : Prog Z V α} (h : Leaves P q) (T₀ : Tab V) :
    ∀ r ∈ (lazyT ν q T₀).support, P r.1 := by
  induction q generalizing T₀ with
  | ret a => intro r hr; simp only [lazyT_ret, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h
  | draw p k ih =>
    intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, _, hr⟩ := hr; exact ih b (h b) T₀ r hr
  | ask z k ih =>
    intro r hr
    cases e : T₀ z with
    | some v => rw [lazyT_ask_some _ e] at hr; exact ih v (h v) T₀ r hr
    | none =>
      rw [lazyT_ask_none _ e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, _, hr⟩ := hr; exact ih v (h v) _ r hr
omit M in
theorem LC.leaves {p : Prog Z V α} {p' : Prog Z' V' β} {A : Tab V} {B : Tab V'} {I : α → Tab V → β → Tab V' → Prop}
    {P : α → Prop} (h : LC ν ν' p A p' B I) (l : Leaves P p) : LC ν ν' p A p' B fun a t a' t' => I a t a' t' ∧ P a :=
  fun F F' le => by
    have e : avg (lazyT ν p A) F = avg (lazyT ν p A) fun r => if P r.1 then F r else 0 := by
      unfold avg; refine tsum_congr fun r => ?_
      by_cases hr : r ∈ (lazyT ν p A).support
      · simp only [if_pos (lazyT_leaves l A r hr)]
      · simp [(PMF.mem_support_iff _ r).not.mp hr |> not_not.mp]
    rw [e]; refine h _ F' fun a t a' t' i => ?_
    split
    · exact le a t a' t' ⟨i, ‹_›⟩
    · exact zero_le
end
omit M in
theorem shaped_kem {l : Lab G} (h : Honest l.2.2) : Shaped (kemCell l) = some l.2.1 := by
  simp only [Shaped, kemCell]; rw [if_pos ⟨l.2.2, h, rfl⟩]
omit M in
theorem shaped_coin {d : Gift G} (hi : Honest d.2.2.1) (hq : Honest d.2.2.2.1) : Shaped (coinCell d) = some d.2.1 := by
  simp only [Shaped, coinCell]; rw [if_pos ⟨⟨d.2.2.1, hi, rfl⟩, d.2.2.2.1, hq, rfl⟩]
theorem Good.moved {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {z : Spot G}
    (h : Moved s z) : ∃ gid, Shaped z = some gid ∧ gid ∈ s.near.map (·.1) := by
  rcases h with ⟨l, hl, rfl⟩ | ⟨d, hd, rfl⟩
  · exact ⟨_, shaped_kem (g.pairs l hl).2, (g.pairs l hl).1⟩
  · exact ⟨_, shaped_coin (g.gifts d hd).2.1 (g.gifts d hd).2.2.1, (g.gifts d hd).1⟩
def Calm (s s' : Over G) : Prop := s'.pairs = s.pairs ∧ s'.gifts = s.gifts ∧ s'.shown = s.shown ∧ (∀ g ∈ s.far, g ∈ s'.far) ∧
  (∀ y ∈ s.near, y ∈ s'.near) ∧ (∀ y ∈ s'.signers, y ∈ s.signers ∨ (Honest y.2.2.2 ∧ y.2.2.1 ∈ s'.near.map (·.1))) ∧
  ∀ g ∈ s'.near.map (·.1), g ∈ s'.far → g ∈ s.near.map (·.1) ∧ g ∈ s.far
omit M in
theorem Calm.refl (s : Over G) : Calm s s := ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h h' => ⟨h, h'⟩⟩
theorem Good.calm {s s' : Over G} {bk : Bk G} {A A' : Tab (V3 T)} {B B' : Tab (V5 T)} (g : Good s bk A B) (k : Calm s s')
    (hs : ∀ z gid, Shaped z = some gid → gid ∉ s'.far → A' (.inl z) = A (.inl z) ∧ B' (.inl (.inl z)) = B (.inl (.inl z)))
    (hm : ∀ z, Moved s z → A' (.inl z) = A (.inl z)) (hu : ∀ z, ¬ Moved s z → A' (.inl z) = B' (.inl (.inl z)))
    (hw : ∀ w, B' (.inr w) = B (.inr w)) : Good s' bk A' B' := by
  obtain ⟨kp, kg, ks, kf, kn, kx, knf⟩ := k
  have ml : ∀ z, Moved s' z ↔ Moved s z := fun z => by simp only [Moved, kp, kg]
  have lb : label s' = label s := by funext d; simp only [label, ks]
  have near : ∀ g₀, g₀ ∈ s.near.map (·.1) → g₀ ∈ s'.near.map (·.1) := fun g₀ h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (kn y hy)
  have moved_same : ∀ z, Moved s z → A' (.inl z) = A (.inl z) := hm
  refine ⟨g.keys.trans kp.symm, fun z hz => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn => ?_,
    fun e he => ?_, g.nodup, fun z gid e hf hm => ?_, fun l hl => ?_, fun d hd => ?_, fun y hy => ?_, fun y hy => ?_,
    fun d => kg ▸ g.cap d, kg ▸ g.giftsNodup, fun g₀ h h' => g.disj g₀ (knf g₀ h h').1 (knf g₀ h h').2⟩
  · rw [ml] at hz; exact hu z hz
  · rw [kp] at hl; rw [moved_same _ (.inl ⟨l, hl, rfl⟩), hw]; exact g.seed l hl
  · rw [kg] at hd; obtain ⟨l, e, h⟩ := g.coin d hd
    refine ⟨l, by rw [lb]; exact e, ?_⟩
    rw [moved_same _ (.inr ⟨d, hd, rfl⟩), hw]; exact h
  · rw [hw]; exact g.seedNone l (by rwa [kp] at hl)
  · rw [hw] at hn; exact g.coinMade l d hn
  · obtain ⟨h1, h2, x, m, h3, h4, h5⟩ := g.made e he
    exact ⟨by rw [kg]; exact h1, by rw [lb]; exact h2, x, m, by rw [hw]; exact h3, by rw [hw]; exact h4, h5⟩
  · rw [(hs z gid e hf).2]; exact g.fresh z gid e (fun h => hf (kf gid h)) (by rwa [ml] at hm)
  · rw [kp] at hl; exact ⟨near _ (g.pairs l hl).1, (g.pairs l hl).2⟩
  · rw [kg] at hd; obtain ⟨h1, h2, h3, h4⟩ := g.gifts d hd; exact ⟨near _ h1, h2, h3, by rw [lb]; exact h4⟩
  · rcases kx y hy with h | h
    · exact ⟨(g.signers y h).1, near _ (g.signers y h).2⟩
    · exact h
  · rw [ks] at hy; obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
    exact ⟨by rw [kp]; exact h1, x, by rw [hw]; exact h2, h3⟩
end Rime.Estimates.Repair.Moves.Kem
