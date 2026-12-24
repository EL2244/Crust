import Adaptive.JCorruption
import Adaptive.JEnds
import Adaptive.JUnbox
/-! The games with adaptive corruption on the code are covered by the model, up to collisions. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w w' : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat} {Z : Size}

theorem setupOf_eq {W : Num → Com} (h : ∀ d, (W d).Fit) : setupOf W = setup W h := dif_pos h
theorem relA_init {W : Num → Com} (hW : ∀ d, (W d).Fit) :
    RelA code Rep E pad Ω (start _) { W := W, W0 := W } hW { U := setup W hW } ({}, {}) [] [] ⟨0, 0, 0, 0⟩ 0 :=
  have c : ∀ (d : Num) (i : Fin 128), ((setup W hW).com d.val).cor i = decide (i.val ∈ (W d).bad) := fun d i => by rw [setup_com, comAt_val]; rfl
  ⟨rel_init, kept_init hW, ⟨⟨_, fun d => ((setup W hW).fit d).2.2.2, rfl⟩, c, fun d i => by rw [cor_less, c]; simp,
    fun _ _ => ⟨nofun, fun a => absurd rfl a⟩, Nat.le_refl _, nofun⟩, nofun⟩
/-- A property beside the relation: it passes each static step, the corruption of a party without a key, and the loss of an unread key. -/
structure Beside (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) (E : Env) (pad : Orc.Pad) (Ω : Pt → Big) (L : Lim) {τ : Type}
    (f : World Lang.Store → τ → Cmd XQ → Threshold.Ans × World Lang.Store → τ) (I : (Num → Com) → World Lang.Store → τ → Shadow → RWorld K → Prop) : Prop where
  step : ∀ {W hW w t s r b gs fs u c a w' s' r' b' gs' fs'}, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s r b gs fs u → I W w t s r →
    (u.add c).le L → Gives Ω (stepP code W E pad w c) (a, w') →
    Gives Ω (playR codec L (setup W hW) E (red code room W (setup W hW) E pad s c) r b) (((a, s'), r'), b') →
    Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w' s' r' b' gs' fs' (u.add c) → I W w' (f w t c (a, w')) s' r'
  corruption : ∀ {W w t s r p}, I W w t s r → Honest W p → w.ek p = none → (∀ y ∈ w.files, y.1 ≠ p) → (∀ P ∈ w.procs, P.who ≠ p) →
    I (corruption W p) w t s { r with eks := E2E.upd r.eks (party p) none }
  shed : ∀ {W w t s r p}, I W w t s r → I W (w.shed p) t (s.shed p) r
theorem RelA.more (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) {u' v'} (a : u.le u') (c : v ≤ v') : RelA code Rep E pad Ω w x h0 z b gs fs u' v' :=
  ⟨h.rel.grows (.refl b) h.rel.good a, h.kept, { h.partySlots with rids := Nat.le_trans h.partySlots.rids c }, h.onto⟩
section
variable {C σ τ X A : Type} {G : Over C σ τ} {st : (Num → Com) → World σ → Cmd XQ → Prog X A (Threshold.Ans × World σ)} {W : Num → Com} {y : World σ} {t : τ}
theorem Over.go {c : C} (h : ∀ p ∈ (G.cmd c).bind y.actor, Honest W p) :
    G.adaptive st (W, y, t) (.base c) = (G.step (st W) (y, t) c).map fun r => (.inl r.1, W, r.2) := if_pos h
theorem Over.stop {c : C} (h : ¬ ∀ p ∈ (G.cmd c).bind y.actor, Honest W p) : G.adaptive st (W, y, t) (.base c) = .ret (.inl (.seen []), W, y, t) := if_neg h
theorem Over.corrupted {p : Id} (h : Corruptible W p) : G.adaptive st (W, y, t) (.corrupt p) = .ret (.inr (y.loot p), corruption W p, y.shed p, t) := congrArg _ (if_pos h)
theorem Over.held {p : Id} (h : ¬ Corruptible W p) : G.adaptive st (W, y, t) (.corrupt p) = .ret (.inl (.seen []), W, y, t) := congrArg _ (if_neg h)
end
theorem redA_go {c} (h : ∀ p ∈ x.s.w.actor c, Honest x.W p) :
    redA code room E pad x (.base c) = (redC code room E pad x c).map fun r => (.inl r.1, r.2) := if_pos h
theorem redA_stop {c} (h : ¬ ∀ p ∈ x.s.w.actor c, Honest x.W p) : redA code room E pad x (.base c) = .ret (.inl (.seen []), x) := if_neg h
theorem redF_held {p} (h : ¬ Corruptible x.W p) : redF code E pad x p = .ret (.inl (.seen []), x) := if_neg h
theorem playA_ret {α : Type} (a : α) : playA Z E (.ret a) z b = .ret ((a, z), b) := rfl
theorem playA_coin {α β : Type} (d : Dist β) (k : β → RCA α) : playA Z E (.coin d k) z b = .coin d fun y => playA Z E (k y) z b := rfl
section
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
include hR hE hp
theorem followsC (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) (c : Cmd XQ) (hc : ∀ p ∈ w.actor c, Honest x.W p) (hu : (u.add c).le Z.lim)
    (hv : v + c.isFirst ≤ Z.u) : ∃ a w' s' z' b₁ b' gs' fs', let x' : Shade := { x with s := s', acts := (actOf x.s.w s'.w c).toList ++ x.acts }
      Gives Ω (stepP code x.W E pad w c) (a, w') ∧ Gives Ω (playA Z E (redC code room E pad x c) z b) (((a, x'), z'), b') ∧
      RelA code Rep E pad Ω w' x' h0 z' b' gs' fs' (u.add c) (v + c.isFirst) ∧ Gives Ω (stepP code x.W0 E pad w c) (a, w') ∧
      Gives Ω (playR codec Z.lim (setup x.W0 h0) E (red code room x.W0 (setup x.W0 h0) E pad x.s c) z.s b) (((a, s'), z'.s), b₁) ∧
      Rel (setup x.W0 h0) E x.W0 Ω (Rep x.W0 (setup x.W0 h0) (opsOf Ω E)) w' s' z'.s b₁ gs' fs' (u.add c) := by
  obtain ⟨a, w', s', t', b₁, gs', fs', g1, g2, r⟩ := follows (L := Z.lim) hR hE hp h.rel c hu
  obtain ⟨z', b', rfl, k1, k2, k3, k4⟩ := bridge h c hc hv hu g2 r.good
  have g0 := (stepP_kept (E := E) (pad := pad) h.kept c hc).symm ▸ g1
  refine ⟨a, w', s', z', b₁, b', gs', fs', g0, ?_, ⟨r.grows k2 k3 ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩,
    h.kept.step hc g0 h.rel.shadow.2.2.2 r.shadow.2.2.2, k4 _, play_all (onto_red h.onto c) g2⟩, g1, g2, r⟩
  rw [redC, setupOf_eq h0]
  exact playA_map k1 _

attribute [local irreducible] stepP redC redF playA in
theorem sim_runA (hB : Blind Rep) {α τ : Type} {f I} (hI : Beside code room Rep E pad Ω Z.lim (τ := τ) f I)
    (F : α × State Lang.Store τ → Rat) (F' : ((α × Shade) × ZA K) × BK → Rat) (e : Nat)
    (hf : ∀ a w t x h0 z b gs fs u v, RelA code Rep E pad Ω w x h0 z b gs fs u v → u.le Z.lim → u.n + e ≤ Z.n → v ≤ Z.u → I x.W0 w t x.s z.s →
      F (a, x.W, w, t) ≤ F' (((a, x), z), b))
    (A : AdvA (Cmd XQ) α) : ∀ w t x h0 z b gs fs u v, RelA code Rep E pad Ω w x h0 z b gs fs u v → I x.W0 w t x.s z.s →
    ∀ n k r g m, A.Budget (·.cost Cmd.isCall 1) n → A.Budget (·.cost Cmd.isMake 0) k → A.Budget (·.cost Cmd.isKeyRun 0) r →
    A.Budget (·.cost Cmd.isKeygen 0) g → A.Budget (·.cost Cmd.isFirst 0) m → u.n + n + e ≤ Z.n → u.k + k ≤ Z.k → u.r + r ≤ Z.r → u.g + g ≤ Z.g → v + m ≤ Z.u →
    (under Ω (A.via ((over1 f).adaptive fun W => stepP code W E pad) (x.W, w, t))).E F ≤
      (under Ω (playA Z E (A.via (redA code room E pad) x) z b)).E F' := by
  induction A with
  | ret a =>
    intro w t x h0 z b gs fs u v h i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [via, via, playA_ret, under_ret, under_ret]
    exact hf a w t x h0 z b gs fs u v h (by simp only [Lim.le, Size.lim]; omega) (by omega) (by omega) i
  | coin d G ih =>
    intro w t x h0 z b gs fs u v h i n k r g m h1 h2 h3 h4 h5 l1 l2 l3 l4 l5
    rw [via, via, playA_coin, under_coin, under_coin]
    exact E_mono_supp fun y hy => ih y w t x h0 z b gs fs u v h i n k r g m (h1 y hy) (h2 y hy) (h3 y hy) (h4 y hy) (h5 y hy) l1 l2 l3 l4 l5
  | ask c G ih =>
    intro w t x h0 z b gs fs u v h i n k r g m h1 h2 h3 h4 h5 l1 l2 l3 l4 l5
    have a1 := h1.1; have a2 := h2.1; have a3 := h3.1; have a4 := h4.1; have a5 := h5.1
    have go := fun a w t x h0 z b gs fs u v h i => ih a w t x h0 z b gs fs u v h i _ _ _ _ _ (h1.2 a) (h2.2 a) (h3.2 a) (h4.2 a) (h5.2 a)
    have idle := go (.inl (.seen [])) w t x h0 z b gs fs u v h i (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [via, via, playA_bind, under_bind, under_bind]
    cases c with
    | base c =>
      simp only [Adaptive.cost] at a1 a2 a3 a4 a5 go
      by_cases hc : ∀ p ∈ w.actor c, Honest x.W p
      · obtain ⟨a, w', s', z', b₁, b', gs', fs', g1, g2, h', g3, g4, r'⟩ := followsC (Z := Z) hR hE hp h c hc
          (by simp only [Lim.add, Lim.le, Size.lim]; omega) (by omega)
        have e1 : Gives Ω ((over1 f).adaptive (fun W => stepP code W E pad) (x.W, w, t) (.base c)) (.inl a, x.W, w', f w t c (a, w')) := by
          rw [Over.go (G := over1 f) (c := c) (y := w) hc]; exact (g1.map _).map _
        have e2 := playA_map g2 fun r => (Sum.inl (β := Loot Lang.Store) r.1, r.2)
        rw [redA_go (by rw [actor_shadow h.rel.shadow.2.2.2]; exact hc), gives_under e1, gives_under e2]
        exact go (.inl a) w' (f w t c (a, w')) { x with s := s', acts := (actOf x.s.w s'.w c).toList ++ x.acts } h0 z' b' gs' fs' _ _ h' (hI.step h.rel i (by simp only [Lim.add, Lim.le, Size.lim]; omega) g3 g4 r')
          (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega) (by omega)
      · rw [Over.stop (G := over1 f) (c := c) (y := w) hc, redA_stop (by rw [actor_shadow h.rel.shadow.2.2.2]; exact hc), playA_ret, under_ret, under_ret]
        exact idle
    | corrupt p =>
      by_cases hc : Corruptible x.W p
      · obtain ⟨x', h0', z', b', g, e1, e2, h', o⟩ := followsF (Z := Z) hB h hc
        rw [Over.corrupted hc, under_ret, redA, gives_under g, ← e1]
        refine go _ _ t x' h0' z' b' gs fs u v h' ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        rcases o with ⟨o1, o2⟩ | ⟨o1, o2, o3⟩
        · rw [o1, o2, e2]; exact hI.shed i
        · rw [o1, o3, e2]; exact hI.corruption (hI.shed i) (h.kept.sub p hc.1) o2 (h'.kept.bare p o2).2.1 (h'.kept.bare p o2).2.2
      · rw [Over.held hc, redA, redF_held hc, playA_ret, under_ret, under_ret]
        exact idle
end
end Threshold.Moulin
