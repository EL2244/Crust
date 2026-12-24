import Rime.Estimates.Repair.Proof.KeyGeneration.KemFresh
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfGrow
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
structure Cov (C' : PieceSet G) (ld : Party G) : Prop where
  (hl : Honest ld) (lc : dealer C' = some ld) (hc : C' ∈ cover C')
  (pair : ∀ a j, Honest a → Honest j → ∃ C ∈ cover C', a ∉ C.1 ∧ j ∉ C.1)
  (leads : ∀ C ∈ cover C', ∃ b, dealer C = some b ∧ Honest b)
abbrev Final (s : Box' T) : Prop := (s.seen.isSome ∧ ∃ ms ∈ s.star, ∀ a, Honest a → (s.made (ms a)).isSome) ∧
  ∀ i, Honest i → (s.shares i).isSome
def keyList (s : Box' T) (ms : Party G → ℕ) (sid : Dig) (P : Finset (Party G)) : List (Key ⊕ ℕ) :=
  (Stem.key sid P : Stem G).places.map fun C => if C ∈ cover C' then .inr (((dealer C).map ms).getD 0) else .inl (seedAt s C)
abbrev KeyCanon (s : Box' T) (sid : Dig) (P : Finset (Party G)) (x : List (Key ⊕ ℕ)) : Prop :=
  Final s ∧ (∃ m, .inr m ∈ x) ∧ (∃ y ∈ s.seen, y.2.2.1 = sid) ∧ (∃ a j, Honest a ∧ Honest j ∧ P = {a, j}) ∧
    (∃ ms ∈ s.star, x = keyList C' s ms sid P) ∧ ∀ m, .inr m ∈ x → ∃ ms ∈ s.star, ∃ a, Honest a ∧ ms a = m
abbrev PieceCanon (s : Box' T) (sid : Dig) (x : List (Key ⊕ ℕ)) : Prop :=
  Honest ld ∧ (∃ y ∈ s.seen, y.2.2.1 = sid) ∧ ∃ ms ∈ s.star, x = [.inr (ms ld)]
def spareKey (P : Finset (Party G)) : Cell G := .hid (.key 0 P) []
def sparePiece : Cell G := .hid (.key 0 ∅) []
def spare (s : Box' T) : (z : Ora T ⊕ Cell G) → Low T (Below T z)
  | .inr (.hid (.key sid P) x) => if KeyCanon C' s sid P x then cell (spareKey P) else cell (.hid (.key sid P) x)
  | .inr (.hid (.piece sid C) x) => if C = C' ∧ PieceCanon ld s sid x then do
      let k ← cell (sparePiece (G := G)); let w ← cell (.hid (.piece sid C) x); pure (k, w.2)
    else cell (.hid (.piece sid C) x)
  | z => call z
def spareGame (c : Win) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (lawBelow T) (boxFirst T) (fun x s => (answer C' ld 9 x s).via (spare C' ld s)) (boxLast c)
def Dead (s : Box' T) : Ora T ⊕ Cell G → Prop
  | .inr (.hid st x) => (stemSpecial C' st ∧ ∃ m, .inr m ∈ x ∧ m ∉ s.shown.map (·.1)) ∨ x = []
  | _ => False
def Moved (s : Box' T) : Ora T ⊕ Cell G → Prop
  | .inr (.hid (.key sid P) x) => KeyCanon C' s sid P x
  | .inr (.hid (.piece sid C) x) => C = C' ∧ PieceCanon ld s sid x
  | _ => False
structure TabRel (s : Box' T) (U U' : Tab (Below T)) : Prop where
  (off : Off (Dead C' s) U U')
  (quiet : ∀ z, Dead C' s z → ¬ Moved C' ld s z → (∀ st, z ≠ .inr (.hid st [])) → U z = none ∧ U' z = none)
  (keys : ∀ sid P x, KeyCanon C' s sid P x → U' (.inr (spareKey P)) = U (.inr (.hid (.key sid P) x)) ∧
    U' (.inr (.hid (.key sid P) x)) = none)
  (spares : ∀ P, P ≠ ∅ → (∀ sid x, ¬ KeyCanon C' s sid P x) → U' (.inr (spareKey P)) = none)
  (piece : ∀ sid x, PieceCanon ld s sid x →
    U' (.inr sparePiece) = (U (.inr (.hid (.piece sid C') x))).map (fun v : Key × Dig => v.1) ∧
    (U' (.inr (.hid (.piece sid C') x))).map (fun v : Key × Dig => v.2) = (U (.inr (.hid (.piece sid C') x))).map (fun v : Key × Dig => v.2))
  (nopiece : (∀ sid x, ¬ PieceCanon ld s sid x) → U' (.inr sparePiece) = none)
  (left : ∀ st, U (.inr (.hid st [])) = none)
  (rho : ∀ y ∈ s.seen, ∀ t ∈ s.toss, ∀ g, Agrees U g → g (.inr (.rho t.2.1 (update y.1 G.W.h 0))) = (y.2.1, y.2.2.1))
abbrev wr {Z : Type} {V : Z → Type} (U : Tab V) (z : Z) (v : Option (V z)) : Tab V :=
  @update _ _ (fun _ _ => Classical.propDecidable _) U z v
theorem wr_ne {Z : Type} {V : Z → Type} {U : Tab V} {z w : Z} (h : w ≠ z) (v : Option (V z)) : wr U z v w = U w :=
  @update_of_ne _ _ (fun _ _ => Classical.propDecidable _) _ _ h v U
theorem wr_self {Z : Type} {V : Z → Type} (U : Tab V) (z : Z) (v : Option (V z)) : wr U z v z = v :=
  @update_self _ _ (fun _ _ => Classical.propDecidable _) z v U
theorem ren {ν : (z : Z) → PMF (V z)} {S S₀ : Z → Prop} {R : Tab V → Tab V → Prop} {ρ : (z : Z) → Prog Z V (V z)}
    (idle : ∀ z, ¬ S₀ z → ρ z = call z) (off : ∀ U U', R U U' → Off S U U')
    (upd : ∀ U U' z v, ¬ S z → U z = none → R U U' → R (update U z (some v)) (update U' z (some v)))
    (loc : ∀ z, S₀ z → ∀ U U', R U U' → Cpl (lazyT ν (call z) U) (lazyT ν (ρ z) U') fun a b => a.1 = b.1 ∧ R a.2 b.2)
    (p : Prog Z V α) (av : Avoids (fun z => S z ∧ ¬ S₀ z) p) (U U' : Tab V) (r : R U U') :
    Cpl (lazyT ν p U) (lazyT ν (p.via ρ) U') fun a b => a.1 = b.1 ∧ R a.2 b.2 := by
  induction p generalizing U U' with
  | ret a => exact .pure ⟨rfl, r⟩
  | draw q k ih =>
    exact ((Cpl.refl q).left (P := (· ∈ q.support)) fun _ => id).bind fun a b e => e.1 ▸ ih a (av a e.2) U U' r
  | ask z k ih =>
    have n : ¬ (S z ∧ ¬ S₀ z) := fun c => by have := av.1; simp [c] at this
    have av' (v) : Avoids (fun z => S z ∧ ¬ S₀ z) (k v) := by have := av.2 v; rwa [Nat.zero_sub] at this
    have ev : (Prog.ask z k : Prog Z V α).via ρ = ρ z >>= fun v => (k v).via ρ := rfl
    rw [ev]
    by_cases h0 : S₀ z
    · have e0 : (Prog.ask z k : Prog Z V α) = call z >>= k := rfl
      rw [e0, lazyT_bind, lazyT_bind]
      exact (loc z h0 U U' r).bind fun a b ⟨e, r'⟩ => by rw [← e]; exact ih a.1 (av' a.1) a.2 b.2 r'
    · rw [idle z h0]
      have e1 : (call z >>= fun v => (k v).via ρ : Prog Z V α) = .ask z fun v => (k v).via ρ := rfl
      rw [e1]
      have hs : ¬ S z := fun c => n ⟨c, h0⟩
      have e := off U U' r z hs
      cases hz : U z with
      | some v => rw [lazyT_ask_some k hz, lazyT_ask_some _ (e ▸ hz)]; exact ih v (av' v) U U' r
      | none =>
        rw [lazyT_ask_none k hz, lazyT_ask_none _ (e ▸ hz)]
        exact .same _ fun v => ih v (av' v) _ _ (upd U U' z v hs hz r)
theorem spare_idle (s : Box' T) (z : Ora T ⊕ Cell G) (h : ¬ Moved C' ld s z) : spare C' ld s z = call z := by
  rcases z with z | c
  · rfl
  cases c with
  | hid st x =>
    cases st with
    | key sid P => exact if_neg h
    | piece sid C => exact if_neg h
    | dealt => rfl
  | _ => rfl
theorem dead_key {s : Box' T} (v : Valid s) {sid P x} (kc : KeyCanon C' s sid P x) : Dead C' s (.inr (.hid (.key sid P) x)) := by
  obtain ⟨-, ⟨m, hm⟩, -, -, -, w⟩ := kc
  obtain ⟨ms, hms, a, ha, e⟩ := w m hm
  exact .inl ⟨trivial, m, hm, e ▸ v.1 ms hms a ha⟩
theorem dead_piece {s : Box' T} (v : Valid s) {sid x} (pc : PieceCanon ld s sid x) : Dead C' s (.inr (.hid (.piece sid C') x)) := by
  obtain ⟨hl, -, ms, hms, rfl⟩ := pc
  exact .inl ⟨rfl, ms ld, List.mem_singleton_self _, v.1 ms hms ld hl⟩
theorem dead_moved {s : Box' T} (v : Valid s) {z} (h : Moved C' ld s z) : Dead C' s z := by
  rcases z with z | c
  · exact h.elim
  cases c with
  | hid st x =>
    cases st with
    | key sid P => exact dead_key C' v h
    | piece sid C => obtain ⟨hC, pc⟩ := h; rw [hC]; exact dead_piece C' ld v pc
    | dealt => exact h.elim
  | _ => exact h.elim
theorem TabRel.upd {s : Box' T} (v : Valid s) {U U' : Tab (Below T)} (r : TabRel C' ld s U U') {z} (hz : ¬ Dead C' s z)
    (h0 : U z = none) (val : Below T z) : TabRel C' ld s (wr U z (some val)) (wr U' z (some val)) := by
  have ne {w} (hw : Dead C' s w) : w ≠ z := fun e => hz (e ▸ hw)
  have sp (st : Stem G) : Dead C' s (.inr (.hid st [])) := .inr rfl
  have nk (P : Finset (Party G)) : (.inr (spareKey P) : Ora T ⊕ Cell G) ≠ z := ne (sp _)
  have np : (.inr sparePiece : Ora T ⊕ Cell G) ≠ z := ne (sp _)
  refine ⟨fun w hw => ?_, fun w hw hm hs => ?_, fun sid P x kc => ?_, fun P hP hn => ?_, fun sid x pc => ?_, fun hn => ?_,
    fun st => ?_, fun y hy t ht g hg => ?_⟩
  · by_cases e : w = z
    · subst e; rw [wr_self, wr_self]
    · rw [wr_ne e, wr_ne e]; exact r.off w hw
  · rw [wr_ne (ne hw), wr_ne (ne hw)]; exact r.quiet w hw hm hs
  · have e1 : wr U' z (some val) (.inr (spareKey P)) = U' (.inr (spareKey P)) := wr_ne (nk P) _
    have e2 : wr U z (some val) (.inr (.hid (.key sid P) x)) = U (.inr (.hid (.key sid P) x)) :=
      wr_ne (ne (dead_key C' v kc)) _
    have e3 : wr U' z (some val) (.inr (.hid (.key sid P) x)) = U' (.inr (.hid (.key sid P) x)) :=
      wr_ne (ne (dead_key C' v kc)) _
    exact ⟨e1.trans ((r.keys sid P x kc).1.trans e2.symm), e3.trans (r.keys sid P x kc).2⟩
  · rw [wr_ne (nk P)]; exact r.spares P hP hn
  · have e1 : wr U' z (some val) (.inr sparePiece) = U' (.inr sparePiece) := wr_ne np _
    have e2 : wr U z (some val) (.inr (.hid (.piece sid C') x)) = U (.inr (.hid (.piece sid C') x)) :=
      wr_ne (ne (dead_piece C' ld v pc)) _
    have e3 : wr U' z (some val) (.inr (.hid (.piece sid C') x)) = U' (.inr (.hid (.piece sid C') x)) :=
      wr_ne (ne (dead_piece C' ld v pc)) _
    exact ⟨e1.trans ((r.piece sid x pc).1.trans (by rw [e2])), by rw [e3, e2]; exact (r.piece sid x pc).2⟩
  · rw [wr_ne np]; exact r.nopiece hn
  · rw [wr_ne (ne (sp st))]; exact r.left st
  · exact r.rho y hy t ht g fun w u e => hg w u (by
      by_cases q : w = z
      · subst q; rw [h0] at e; cases e
      · rw [wr_ne q]; exact e)
end Rime.Estimates.Repair.Still.Keygen.Prf
