import Adaptive.JBlind
import Adaptive.JBlindC
import Adaptive.JBridgeA
import Adaptive.JUnbox
import Moulin.UStep
/-! One command of the model, and a tail of queries, in the game with adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w w' : World Lang.Store} {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK}
  {u : Lim} {v : Nat} {Z : Size}
variable {U : Setup} {α β : Type}

theorem playA_bind (T : RCA α) (f : α → RCA β) (z : ZA K) (b : BK) :
    playA Z E (T.bind f) z b = (playA Z E T z b).bind fun r => playA Z E (f r.1.1) r.1.2 r.2 := by
  unfold playA; rw [via_bind, via_bind]
theorem upA_bind (T : RC α) (f : α → RC β) : upA (T.bind f) = (upA T).bind fun a => upA (f a) := by
  induction T with
  | ret a => rfl
  | ask q k ih =>
    simp only [Prog.bind, upA]
    refine congrArg _ (funext fun a => ?_)
    cases a
    · exact ih _
    · simp only [Prog.fail, Prog.bind]; exact congrArg _ (funext nofun)
  | coin d k ih => exact congrArg _ (funext ih)
theorem upA_then {T : RC α} {f : α → RC β} {a z' b' r} (g : Gives Ω (playA Z E (upA T) z b) ((a, z'), b'))
    (k : Gives Ω (playA Z E (upA (f a)) z' b') r) : Gives Ω (playA Z E (upA (T.bind f)) z b) r := by
  rw [upA_bind, playA_bind]; exact g.bind k
def moved (z : ZA K) (t : RWorld K) (l : List Party) : ZA K := { z with s := t, met := l ++ z.met }
/-- The game with adaptive corruption runs q as the static game at U, and l have made keys. -/
def Passes (Z : Size) (E : Env) (U : Setup) (z : ZA K) (q : RCmd K) (l : List Party) : Prop :=
  rctrlA Z.cap E Z.n false z (.c q) = (AX.up (rctrl U Z.lim.cap E Z.n false z.s q)).map fun r => (RAnsA.a r.1, moved z r.2 l)
theorem Passes.ask {q l} (h : Passes Z E U z q l) {k : RAns K → RC α} {a t₁ b₁ r}
    (g : Gives Ω ((rctrl U Z.lim.cap E Z.lim.n false z.s q).via (boxP codec Z.lim.k Z.lim.r) b) ((a, t₁), b₁))
    (g' : Gives Ω (playA Z E (upA (k a)) (moved z t₁ l) b₁) r) : Gives Ω (playA Z E (upA (.ask q k)) z b) r := by
  unfold playA at g' ⊢
  rw [upA, via, h, via_bind, Prog.map, via_bind, up_via]
  refine Gives.bind (x := ((RAnsA.a a, moved z t₁ l), b₁)) (Gives.bind g ?_) g'
  rfl

/-- b' is b with more values. -/
def Padded (b b' : BK) : Prop := ∃ l, b' = ({ b.1 with vals := b.1.vals ++ l }, b.2)
theorem Padded.refl (b : BK) : Padded b b := ⟨[], by rw [List.append_nil]⟩
theorem Padded.grows {b' : BK} (h : Padded b b') : Grows b b' ∧ (Good Ω b → Good Ω b') := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨⟨⟨List.prefix_append .., fun _ _ e => e, fun _ _ e => e⟩, rfl, rfl⟩, fun g => ⟨g.ro, g.keys⟩⟩
def Query : RCmd K → Prop | .hash _ | .ro _ => True | _ => False
theorem pass_hash (y : Bytes) : Passes Z E U z (.hash y) [] := by
  unfold Passes rctrlA; dsimp only; rw [if_neg (by rintro ⟨_, ⟨⟩, _⟩)]; simp only [rctrl, rstep]; rfl
theorem pass_ok {p : Party} (c : ¬ Cor z.U p) (a) : Passes Z E U z (.okRun p a) [] := by
  unfold Passes rctrlA; dsimp only; rw [if_neg (by rintro ⟨_, ⟨⟩, k⟩; exact c k)]; simp only [rctrl, rstep]; rfl
theorem pass_ek {p : Party} (c : ¬ Cor z.U p) : Passes Z E U z (.ek p) [p] := by
  unfold Passes rctrlA; dsimp only; rw [if_neg (by rintro ⟨_, ⟨⟩, k⟩; exact c k)]; simp only [rctrl, rstep]; rfl
theorem pass_set {p : Party} (c : Cor (z.U.less z.gone) p) (e) : Passes Z E U z (.setEk p e) [] := by
  unfold Passes rctrlA; dsimp only; rw [if_neg (by rintro ⟨_, ⟨⟩, _⟩), if_pos c]; simp only [rctrl, rstep]; rfl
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
      exact ⟨e, b₄, (pass_hash (U := U) _).ask (t₁ := z.s) rfl g3, p'⟩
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
  cases Orc.answer id E pad p with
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
  exact ⟨b₂, k1, g2.trans (k2.grows (Ω := Ω)).1, k2.grows.2 g3⟩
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
    exact ⟨h.ask g1 rfl, Nat.le_trans (Ty.all_gives (Br.ctrl_rids _ _ _ _) g1) (Nat.add_le_add_left hn _)⟩

section
variable (S : PartySlots x h0 z v)
include S
theorem PartySlots.free (hW : ∀ d, (x.W d).Fit) {p : Id} (hp : Honest x.W p) : ¬ Cor z.U (party p) := fun c => by
  have e := S.cor p.1 (party p).2
  rw [st_party_val hW hp.1, decide_eq_false hp.2] at e
  exact Bool.false_ne_true (e.symm.trans c)
theorem PartySlots.com0 (d : Num) : (z.U.less z.gone).com d.val = (setup x.W0 h0).com d.val := by
  obtain ⟨c, hc, e⟩ := S.typ
  have a := funext (S.cor0 d)
  have k : (z.U.less z.gone).com d.val = { (setup x.W0 h0).com d.val with cor := ((z.U.less z.gone).com d.val).cor } := by rw [e]; rfl
  rw [k, a, st_com_at]; rfl
theorem PartySlots.ctrl {q : RCmd K} (h1 : ∀ p hd n a b, q ≠ .task p hd n a b) (h2 : ∀ p n y, q ≠ .hear p n y) (a : v + Br.isFirst q ≤ Z.u)
    (a' : z.s.rids.length + Br.isFirst q ≤ Z.n) : rctrl z.U Z.cap E Z.n false z.s q = rctrl (setup x.W0 h0) Z.lim.cap E Z.n false z.s q := by
  obtain ⟨c, hc, e⟩ := S.typ
  rw [e, rctrl_recor _ _ _ _ _ _ h1 h2]
  exact Br.ctrl_cap _ _ _ _ (Nat.le_trans (Nat.add_le_add_right S.rids _) a) a'
omit S in
theorem pass_of {q : RCmd K} (hq : match q with | .ro _ | .ek _ | .setEk .. | .task .. => False | _ => True) {p : Party}
    (s : ∀ y, partySlot z.s q = some y → y = p) (c : ¬ Cor z.U p) (e : rctrl z.U Z.cap E Z.n false z.s q = rctrl U Z.lim.cap E Z.n false z.s q) :
    Passes Z E U z q [] := by
  have n : ¬ ∃ p, partySlot z.s q = some p ∧ Cor z.U p := fun ⟨y, a, k⟩ => c (s y a ▸ k)
  unfold Passes
  rw [← e]
  unfold rctrlA; dsimp only; rw [if_neg n]
  cases q <;> first | exact hq.elim | rfl
theorem PartySlots.move {t : RWorld K} {l : List Party} {s' : Shadow} {n : Nat} (r : t.rids.length ≤ z.s.rids.length + n)
    (m : ∀ p, Honest x.W0 p → (party p ∈ l ∨ x.s.w.ek p ≠ none ↔ s'.w.ek p ≠ none)) (y) :
    PartySlots { x with s := s', acts := y } h0 (moved z t l) (v + n) :=
  ⟨S.typ, S.cor, S.cor0, fun p hp => by
    show party p ∈ l ++ z.met ↔ _
    rw [List.mem_append, S.met p hp]; exact m p hp, Nat.le_trans r (Nat.add_le_add_right S.rids _), S.gone⟩
end
end Threshold.Moulin
