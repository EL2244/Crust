import Rime.Estimates.Repair.Proof.MoveKemRel
import Rime.Estimates.Repair.Proof.MoveKemServe
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type}
def isKey : Spot G → Bool | .key _ => true | _ => false
def MovedF (s : Over G) (z : Spot G) : Prop := Moved s z ∨ ∃ o ∈ s.sent, z = .key o.m
def markF : Z3 T → Bool | .inl sp => (Shaped sp).isSome || isKey sp | .inr _ => false
variable [M : Caps]
structure GoodF (s : Over G) (bk : Bk G) (A : Tab (V3 T)) (B : Tab (V5 T)) : Prop where
  keys : bk.keys = s.pairs
  same : ∀ z, ¬ MovedF s z → A (.inl z) = B (.inl (.inl z))
  seed : ∀ l ∈ s.pairs, A (.inl (kemCell l)) = B (.inr (.inl l))
  coin : ∀ d ∈ s.gifts, ∃ l, label s d = some l ∧ A (.inl (coinCell d)) = (B (.inr (.inr (l, d)))).map Prod.fst
  seedNone : ∀ l, l ∉ s.pairs → B (.inr (.inl l)) = none
  coinMade : ∀ l d, B (.inr (.inr (l, d))) ≠ none → ∃ e ∈ bk.made, e.1 = l ∧ e.2.1 = d
  made : ∀ e ∈ bk.made, e.2.1 ∈ s.gifts ∧ label s e.2.1 = some e.1 ∧ ∃ x m, B (.inr (.inl e.1)) = some x ∧
    B (.inr (.inr (e.1, e.2.1))) = some m ∧ (G.W.kem.enc (G.W.kem.gen x).1 m.1).1 = e.2.2.1 ∧ m.2 = e.2.2.2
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
  sent : List.Forall₂ (fun o e => e.1 = (o.k, o.gid, o.q) ∧ s.gifts[o.m]? = some e.2.1 ∧ e.2.1.2.2.1 = o.i ∧
    e.2.2.1 = o.ct ∧ A (.inl (.key o.m)) = some e.2.2.2) s.sent bk.made
  keyFresh : ∀ m, (∀ o ∈ s.sent, o.m ≠ m) → A (.inl (.key m)) = none
  keyNone : ∀ m, B (.inl (.inl (.key m))) = none
def RelF (u : (Over G × Still.State T) × Tab (V3 T)) (v : ((Over G × Still.State T) × (Bk G × Unit)) × Tab (V5 T)) : Prop :=
  v.1.1 = u.1 ∧ (∀ o, u.2 (.inr o) = v.2 (.inl (.inr o))) ∧ (u.1.1.lost = false → GoodF u.1.1 v.1.2.1 u.2 v.2)
variable (c : Win)
def CoupleF (x : Call T) (u : (Over G × Still.State T) × Tab (V3 T)) (v : ((Over G × Still.State T) × (Bk G × Unit)) × Tab (V5 T)) :
    Prop :=
  LC law3 law5 (Law.nest (moves 2 T).host down x u.1) u.2 (Law.nest (toLasting T c).host (U5 false T c) x v.1) v.2
    fun r A r' B => r.1 = r'.1 ∧ RelF (r.2, A) (r'.2, B)
def PostF (r : (β × Over G) × Still.State T) (A₁ : Tab (V3 T)) (r' : (β × Over G) × Still.State T × (Bk G × Unit))
    (B₁ : Tab (V5 T)) : Prop :=
  r.1 = r'.1 ∧ r.2 = r'.2.1 ∧ (∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) ∧ (r.1.2.lost = false → GoodF r.1.2 r'.2.2.1 A₁ B₁)
theorem couple_specialF {x : Call T} {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (hl : s.lost = false)
    (core : LC law3 law5 ((act 2 x s).serve down t) A ((lastAct x s).serve (downL false c) (t, b)) B PostF) :
    CoupleF c x ((s, t), A) (((s, t), b), B) := by
  unfold CoupleF; dsimp only
  erw [host_live hl, hostL_live false c hl]
  exact core.map fun r A₁ r' B₁ ⟨e1, e2, ho, hg⟩ => by
    obtain ⟨r1, r2⟩ := r; obtain ⟨r1', r2', r3'⟩ := r'
    simp only at e1 e2 ho hg ⊢; subst e1 e2; exact ⟨rfl, rfl, ho, hg⟩
theorem GoodF.moved {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {z : Spot G}
    (h : MovedF s z) : markF (T := T) (.inl z) = true := by
  rcases h with (⟨l, hl, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨o, _, rfl⟩
  · simp [markF, shaped_kem (g.pairs l hl).2]
  · simp [markF, shaped_coin (g.gifts d hd).2.1 (g.gifts d hd).2.2.1]
  · simp [markF, isKey]
theorem GoodF.kept {s s' : Over G} {bk : Bk G} {A A₁ : Tab (V3 T)} {B B₁ : Tab (V5 T)} (g : GoodF s bk A B) (k : Calm s s')
    (hsent : s'.sent = s.sent) (ha : ∀ z, markF z = false → A₁ z = B₁ (.inl z))
    (hb : ∀ z, markF z = true → A₁ z = A z ∧ B₁ (.inl z) = B (.inl z)) (hw : ∀ w, B₁ (.inr w) = B (.inr w)) :
    GoodF s' bk A₁ B₁ := by
  obtain ⟨kp, kg, ks, kf, kn, kx, knf⟩ := k
  have ml : ∀ z, MovedF s' z ↔ MovedF s z := fun z => by simp only [MovedF, Moved, kp, kg, hsent]
  have m1 : ∀ z, Moved s' z ↔ Moved s z := fun z => by simp only [Moved, kp, kg]
  have lb : label s' = label s := by funext d; simp only [label, ks]
  have near : ∀ g₀, g₀ ∈ s.near.map (·.1) → g₀ ∈ s'.near.map (·.1) := fun g₀ h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (kn y hy)
  have keyA : ∀ m, A₁ (.inl (.key m)) = A (.inl (.key m)) := fun m => (hb (.inl (.key m)) (by simp [markF, isKey])).1
  have keyB : ∀ m, B₁ (.inl (.inl (.key m))) = B (.inl (.inl (.key m))) := fun m => (hb (.inl (.key m)) (by simp [markF, isKey])).2
  have mv : ∀ z, Moved s z → A₁ (.inl z) = A (.inl z) := fun z h => (hb _ (g.moved (.inl h))).1
  refine ⟨g.keys.trans kp.symm, fun z hz => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn => ?_,
    fun e he => ?_, g.nodup, fun z gid e hf hm => ?_, fun l hl => ?_, fun d hd => ?_, fun y hy => ?_, fun y hy => ?_,
    fun d => kg ▸ g.cap d, kg ▸ g.giftsNodup, fun g₀ h h' => g.disj g₀ (knf g₀ h h').1 (knf g₀ h h').2, ?_, fun m hm => ?_,
    fun m => (keyB m).trans (g.keyNone m)⟩
  · rw [ml] at hz
    cases e : markF (.inl z : Z3 T) with
    | false => exact ha _ e
    | true => rw [(hb _ e).1, (hb _ e).2]; exact g.same z hz
  · rw [kp] at hl; rw [mv _ (.inl ⟨l, hl, rfl⟩), hw]; exact g.seed l hl
  · rw [kg] at hd; obtain ⟨l, e, h⟩ := g.coin d hd
    refine ⟨l, by rw [lb]; exact e, ?_⟩
    rw [mv _ (.inr ⟨d, hd, rfl⟩), hw]; exact h
  · rw [hw]; exact g.seedNone l (by rwa [kp] at hl)
  · rw [hw] at hn; exact g.coinMade l d hn
  · obtain ⟨h1, h2, x, m, h3, h4, h5, h6⟩ := g.made e he
    exact ⟨by rw [kg]; exact h1, by rw [lb]; exact h2, x, m, by rw [hw]; exact h3, by rw [hw]; exact h4, h5, h6⟩
  · rw [(hb (.inl z) (by simp [markF, e])).2]; exact g.fresh z gid e (fun h => hf (kf gid h)) (by rwa [m1] at hm)
  · rw [kp] at hl; exact ⟨near _ (g.pairs l hl).1, (g.pairs l hl).2⟩
  · rw [kg] at hd; obtain ⟨h1, h2, h3, h4⟩ := g.gifts d hd; exact ⟨near _ h1, h2, h3, by rw [lb]; exact h4⟩
  · rcases kx y hy with h | h
    · exact ⟨(g.signers y h).1, near _ (g.signers y h).2⟩
    · exact h
  · rw [ks] at hy; obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
    exact ⟨by rw [kp]; exact h1, x, by rw [hw]; exact h2, h3⟩
  · rw [hsent]
    exact g.sent.imp fun {o e} ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by rw [kg]; exact h2, h3, h4, by rw [keyA]; exact h5⟩
  · rw [keyA]; exact g.keyFresh m (by rwa [hsent] at hm)
end Rime.Estimates.Repair.Moves.Kem
