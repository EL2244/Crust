import Adaptive.JBridgeB
import SpongeJoin.LJBlind
import SpongeJoin.LJUnbox
import SpongeJoin.UStep
/-! What depends on ML-KEM or on the pad in Adaptive/JBridgeB, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable [Kit]
variable {E : Env} {pad : Tbl} {Ω : Pt → Big} {x : Shade} {z : ZA K} {b : BK} {Z : Size}
variable {U : Setup} {α β : Type}

theorem playA_bind (T : RCA α) (f : α → RCA β) (z : ZA K) (b : BK) :
    playA Z E (T.bind f) z b = (playA Z E T z b).bind fun r => playA Z E (f r.1.1) r.1.2 r.2 := by
  unfold playA; rw [via_bind, via_bind]
theorem upA_then {T : RC α} {f : α → RC β} {a z' b' r} (g : Gives Ω (playA Z E (upA T) z b) ((a, z'), b'))
    (k : Gives Ω (playA Z E (upA (f a)) z' b') r) : Gives Ω (playA Z E (upA (T.bind f)) z b) r := by
  rw [upA_bind, playA_bind]; exact g.bind k
theorem _root_.Threshold.Moulin.Passes.askK {q l} (h : Passes Z E U z q l) {k : RAns K → RC α} {a t₁ b₁ r}
    (g : Gives Ω ((rctrl U Z.lim.cap E Z.lim.n false z.s q).via (boxP codec Z.lim.k Z.lim.r) b) ((a, t₁), b₁))
    (g' : Gives Ω (playA Z E (upA (k a)) (moved z t₁ l) b₁) r) : Gives Ω (playA Z E (upA (.ask q k)) z b) r := by
  unfold playA at g' ⊢
  rw [upA, via, h, via_bind, Prog.map, via_bind, up_via]
  refine Gives.bind (x := ((RAnsA.a a, moved z t₁ l), b₁)) (Gives.bind g ?_) g'
  rfl

theorem _root_.Threshold.Moulin.Padded.growsK {b' : BK} (h : Padded b b') : Grows b b' ∧ (Good Ω b → Good Ω b') := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨⟨⟨List.prefix_append .., fun _ _ e => e, fun _ _ e => e⟩, rfl, rfl⟩, fun g => ⟨g.ro, g.keys⟩⟩
theorem tail_playA {L : Lim} {T : RC α} (h : Asks Query T) {t t' : RWorld K} {b₁ b₁' b₂ : BK} {a} (g : Gives Ω (playR codec L U E T t b₁) ((a, t'), b₁'))
    (p : Padded b₁ b₂) : t' = t ∧ ∃ b₂', Gives Ω (playA Z E (upA T) z b₂) ((a, z), b₂') ∧ Padded b₁' b₂' := by
  induction T generalizing b₁ b₂ with
  | ret y => cases g; exact ⟨rfl, b₂, rfl, p⟩
  | coin d k ih => exact g.elim
  | ask q k ih =>
    obtain ⟨y, t₁, b₃, g1, g2⟩ := play_ask g
    obtain ⟨l, rfl⟩ := p
    cases q <;> try exact h.1.elim
    · cases g1
      obtain ⟨e, b₄, g3, p'⟩ := ih _ (h.2 _) g2 ⟨l, rfl⟩
      exact ⟨e, b₄, (pass_hash (U := U) _).askK (t₁ := z.s) rfl g3, p'⟩
    · next c =>
      cases g1
      obtain ⟨e, b₄, g3, p'⟩ := ih _ (h.2 _) g2 ⟨l ++ [[]], rfl⟩
      refine ⟨e, b₄, ?_, p'⟩
      have e1 : rctrlA Z.cap E Z.n false z (.c (.ro c)) =
          .ask (.adv c) fun a => match a with | .adv b _ => .ret (.a (.big b), z) | _ => Prog.fail := by
        unfold rctrlA; dsimp only; rw [if_neg (by rintro ⟨_, ⟨⟩, _⟩)]
        exact congrArg _ (funext fun a => by cases a <;> rfl)
      unfold playA at g3 ⊢
      rw [upA, via, e1]
      rw [← List.append_assoc] at g3
      exact g3
theorem query_askR (p : XQ) : Asks Query (askR E pad p) := by
  unfold askR
  cases answerT E pad p with
  | inl y => trivial
  | inr z =>
    simp only [Sum.elim_inr]
    split
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩
    · exact fun b => b.elim
/-- Queries only. -/
theorem onto_playA {T : Orc α} {a : α} (h : Gives (oracleOf Ω E pad) T a) (g : Good Ω b) :
    ∃ b', Gives Ω (playA Z E (upA (onto (askR E pad) T)) z b) ((a, z), b') ∧ Grows b b' ∧ Good Ω b' := by
  obtain ⟨b₁, g1, g2, g3⟩ := st_onto_box (L := Z.lim) (U := z.U) (t := z.s) h g
  obtain ⟨-, b₂, k1, k2⟩ := tail_playA (Z := Z) (z := z) (Blk.asks_onto _ query_askR T) g1 (.refl b)
  exact ⟨b₂, k1, g2.trans (k2.growsK (Ω := Ω)).1, k2.growsK.2 g3⟩
/-- A program T of queries, mapped by f. -/
theorem tail_map {T : RC α} (h : Asks Query T) {f : α → β} {t' b₁ r} (g : Gives Ω (playR codec Z.lim U E (T.map f) z.s b) ((r, t'), b₁)) :
    t' = z.s ∧ (∃ a, r = f a) ∧ ∃ b', Gives Ω (playA Z E (upA (T.map f)) z b) ((r, z), b') ∧ Padded b₁ b' :=
  have k := tail_playA (Z := Z) (z := z) (T := T.map f) (asks_bind h fun _ => trivial) g (.refl b)
  ⟨k.1, play_all (p := fun r => ∃ a, r = f a) (T := T.map f) (SK.All.bind' _ fun a => ⟨a, rfl⟩) g, k.2⟩
/-- One command at most. -/
theorem give_one {l : List (RCmd K)} {n : Nat} (h : l = [] ∨ ∃ q, l = [q] ∧ Passes Z E U z q [] ∧ Br.isFirst q ≤ n) {a t₁ b₁}
    (g : Gives Ω (playR codec Z.lim U E (give l) z.s b) ((a, t₁), b₁)) :
    Gives Ω (playA Z E (upA (give l)) z b) ((a, moved z t₁ []), b₁) ∧ t₁.rids.length ≤ z.s.rids.length + n := by
  rcases h with rfl | ⟨q, rfl, h, hn⟩
  · cases g; exact ⟨rfl, Nat.le_add_right ..⟩
  · obtain ⟨y, t₂, b₂, g1, g2⟩ := play_ask g
    cases g2
    exact ⟨h.askK g1 rfl, Nat.le_trans (Ty.all_gives (Br.ctrl_rids _ _ _ _) g1) (Nat.add_le_add_left hn _)⟩

end Threshold.Moulin.Ora
