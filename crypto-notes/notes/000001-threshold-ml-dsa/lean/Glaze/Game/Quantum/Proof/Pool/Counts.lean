import Glaze.Game.Quantum.Proof.Pool.Plan
import Glaze.Game.Proof.Pool.CountsCaller
import Glaze.Game.Proof.Pool.Moves
import Quantum.Extract.Proof.ExactFront
/-! # The pool against quantum calls: what a world answers and what it spends -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Paid)
open Hybrid.Count
variable {Γ : Setting} {α β σ Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr level a b c n : ℕ}

/-- The calls that the adversary may make in superposition. -/
abbrev isCall : Move (scheme₂ Γ) ⊕ Z → Bool := Sum.elim Move.isOracle fun _ => true
/-- A query weighs a, an extraction b and a call below c. -/
def weighs {X T Q : Type} (a b c : ℕ) : Call X T Q → ℕ | .hash _ => a | .extract _ => b | .other _ => c
/-- All pools have at most 2¹⁶ attempts. -/
def Small (u : Up Γ) (s : CoinSt Γ) : Prop :=
  (∀ i id p, u.seats i id = some p → p.size ≤ 2 ^ 16) ∧ ∀ id p, s.coins id = some p → p.blocks * Γ.ρ.K ≤ 2 ^ 16

theorem slot_ground (x) : Extract.Slot (fun _ => true) 1 (ground (V := V) (Γ := Γ) x) := .inr ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem slot_read (s : Lists Γ) (z : Ora₂ Γ) : Extract.Slot (fun _ => true) 1 (lifted (V := V) (s.read z)) := by
  have val {δ : Type} (v : δ) : Extract.Slot (fun _ => true) 1 (pure v : Work V Γ δ) := .inr ⟨pure v, trivial, rfl⟩
  have com (h x salt) : Extract.Slot (fun _ => true) 1 (lifted (V := V) (s.commitment h x salt)) := by
    unfold Lists.commitment
    dsimp only
    cases (s.opened h).filter (·.1 = salt) with
    | none => exact .inl ⟨_, id, rfl⟩
    | some y => rw [Option.elim_some]; split_ifs; exacts [val _, .inl ⟨_, id, rfl⟩]
  have other (z : Ora₂ Γ) : Extract.Slot (fun _ => true) 1 (lifted (V := V) ((s.written z).elim
      (if ∃ x ∈ seedOf z, x ∈ s.seeds then mine₂ (.inr z) else mine₂ (.inl (.inr z))) pure)) := by
    cases s.written z with
    | none =>
      rw [Option.elim_none]; split_ifs
      exacts [slot_ground (.inr (.inr (.inr z))), slot_ground (.inr (.inr (.inl (.inr z))))]
    | some y => exact val _
  cases z <;> first | exact com .. | exact other _
/-- A world answers an oracle call by one query or one call below, or by a listed value. -/
theorem answers (u : Setup Γ) : (world (V := V) C Qa Qs Qr level u).Answers isCall (fun _ => true) 1 := by
  have one := slot_ground (V := V) (Γ := Γ)
  rintro ((y | _ | _ | _) | z) s hx <;> try cases hx
  · rcases y with y | z | z
    · exact ⟨_, one (.inl (.inl y)), rfl⟩
    · cases z
      case mask key ct n => exact ⟨_, one (.inr (.inr (.inl (.inl (.mask key ct n))))), rfl⟩
      all_goals exact ⟨_, one (.inl (.inr _)), rfl⟩
    · refine ⟨_, slot_read s.2.2.2.toLists z, ?_⟩
      simp only [world, calling, Hybrid.oracles, Hybrid.mid, Common.serve_map, serve_call, middle, Functor.map_map]; rfl
  · exact ⟨_, one _, rfl⟩

namespace Tally
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {k : Q → ℕ} {k' : Q' → ℕ}
/-- The calls cost at most n, and each result meets P. -/
def Both (k : Q → ℕ) (p : Prog Q R α) (n : ℕ) (P : α → Prop) : Prop := Paid k p n ∧ Hybrid.Ends P p
theorem Both.bind {p : Prog Q R α} {f : α → Prog Q R β} {P P'} {m : ℕ} (h : Both k p m P) (hf : ∀ x, P x → Both k (f x) n P') :
    Both k (p >>= f) (m + n) P' := by
  refine ⟨?_, h.2.bind fun x e => (hf x e).2⟩
  induction p generalizing m with
  | ret x => exact (hf x h.2).1.mono (Nat.le_add_left ..)
  | draw l g ih => exact fun y hy => ih y ⟨h.1 y hy, h.2 y hy⟩
  | ask x g ih => have := h.1.1; exact ⟨by omega, fun r => (ih r ⟨h.1.2 r, h.2 r⟩).mono (by omega)⟩
theorem Both.mono {p : Prog Q R α} {P} {m : ℕ} (h : Both k p m P) (l : m ≤ n) : Both k p n P := ⟨h.1.mono l, h.2⟩
theorem Both.map {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : Both k p n fun x => P (f x)) : Both k (f <$> p) n P :=
  h.bind (n := 0) fun _ e => ⟨trivial, e⟩
theorem Both.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {J : σ → Prop} (hh : ∀ x s, J s → Both k' (h x s) (k x) fun r => J r.2)
    {p : Prog Q R α} {P} (hp : Both k p n P) {s : σ} (hs : J s) : Both k' (p.serve h s) n fun r => P r.1 ∧ J r.2 := by
  induction p generalizing n s with
  | ret x => exact ⟨trivial, hp.2, hs⟩
  | draw l g ih => exact ⟨fun y hy => (ih y ⟨hp.1 y hy, hp.2 y hy⟩ hs).1, fun y hy => (ih y ⟨hp.1 y hy, hp.2 y hy⟩ hs).2⟩
  | ask x g ih => exact ((hh x s hs).bind fun r e => ih r.1 ⟨hp.1.2 r.1, hp.2 r.1⟩ e).mono (by have := hp.1.1; omega)
theorem Both.imp {p : Prog Q R α} {P P' : α → Prop} (h : Both k p n P) (i : ∀ x, P x → P' x) : Both k p n P' := by
  have := h.bind (f := pure) (n := 0) fun x e => ⟨trivial, i x e⟩
  rwa [bind_pure] at this
theorem _root_.Glaze.Game.Hybrid.Ends.imp {p : Prog Q R α} {P P' : α → Prop} (h : Hybrid.Ends P p) (i : ∀ x, P x → P' x) : Hybrid.Ends P' p := by
  rw [← bind_pure p]; exact h.bind i
theorem anyway {p : Prog Q R α} (h : Paid k p n) {P : α → Prop} (e : ∀ x, P x) : Both k p n P := ⟨h, .all p e⟩
theorem Both.after {p : Prog Q R α} {f : α → Prog Q R β} {P} (m j : ℕ) (l : m + j ≤ n) (h : Paid k p m) (hf : ∀ x, Both k (f x) j P) :
    Both k (p >>= f) n P := ((anyway h fun _ => trivial).bind fun x _ => hf x).mono l
theorem cheaper {k₂ : Q → ℕ} (l : ∀ x, k x ≤ k₂ x) {p : Prog Q R α} (h : Paid k₂ p n) : Paid k p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q g ih => exact fun x hx => ih x (h x hx)
  | ask x g ih => exact ⟨(l x).trans h.1, fun r => (ih r (h.2 r)).mono (Nat.sub_le_sub_left (l x) _)⟩
theorem folded {l : List β} {f : α → β → Prog Q R α} (hf : ∀ s x, Paid k (f s x) a) (s : α) : Paid k (l.foldlM f s) (l.length * a) := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih => exact seq a (l.length * a) (by simp only [List.length_cons]; ring_nf; rfl) (hf s x) ih
theorem long {m j : ℕ} {f : Fin m → Prog Q R α} (h : c = 0 ∨ m ≤ 2 ^ 16) (hf : ∀ i, Paid k (f i) (j * c)) : Paid k (each m f) (2 ^ 16 * (j * c)) := by
  rcases h with rfl | h
  exacts [loop_free hf, loop_le _ _ h le_rfl hf]
end

/-! ## The bureau -/
def readCost (a c : ℕ) : Ora₂ Γ → ℕ | .tossCommit .. | .checkCommit .. | .shareCommit .. => a | _ => c
def baseCost {X : Type} (x : X → ℕ) (a c : ℕ) : X ⊕ Rest Γ → ℕ
  | .inl y => x y
  | .inr (.inl (.pub z)) | .inr (.inr (.inr (.ask z))) => readCost a c z
  | .inr (.inl (.key ..)) => 0
  | .inr (.inl _) => c
  | .inr (.inr (.inl (.ask _))) | .inr (.inr (.inl (.make ..))) => a
  | _ => 0
theorem paid_lifted {p : Deep₂ Γ α} (h : Paid (weighs a b c) p n) : Paid (weighs a b c) (lifted (V := V) p) n :=
  via (fun x => by cases x <;> exact one _ le_rfl) h
theorem paid_commitment (s : Lists Γ) (h x salt) : Paid (weighs a b c) (lifted (V := V) (s.commitment h x salt)) a :=
  paid_lifted (elim (one _ le_rfl) fun _ => by split; exacts [trivial, one _ le_rfl])
theorem paid_read (s : Lists Γ) (z : Ora₂ Γ) : Paid (weighs a b c) (lifted (V := V) (s.read z)) (readCost a c z) := by
  cases z <;> first | exact paid_commitment .. | exact paid_lifted (elim (by split <;> exact one _ le_rfl) fun _ => trivial)
theorem paid_cell {ι : Type} {Q : Type} {R : Q → Type} {k : Q → ℕ} (t : ι → Option α) (i : ι) (l : PMF α) :
    Paid k (cell t i (sample l : Prog Q R α)) 0 := elim (map (draw _)) fun _ => trivial
theorem paid_session (z : Ora Γ) : Paid (weighs a b c) (Bureau.session (V := V) z) c := by cases z <;> exact one _ le_rfl
theorem paid_bureau (x) (s : Bureau Γ) : Paid (weighs a b c) (Bureau.serve (V := V) C level x s) (baseCost (fun _ => c) a c x) := by
  have pad (i l z) {δ : Type} (e : ∀ k, (z k).Ans = δ) (h : ∀ k, readCost a c (z k) = c) :
      Paid (weighs a b c) (s.pad (V := V) C level i l z e) c := by
    unfold Bureau.pad; split
    exacts [elim (map (draw _)) fun _ => trivial, map ((paid_read ..).mono (h _).le)]
  rcases x with ⟨id, i, l, n⟩ | x | x | x
  · rw [Bureau.serve]; split; exacts [trivial, pad _ _ _ _ fun _ => rfl]
  · cases x <;> rw [Bureau.serve]
    · exact map (paid_session _)
    · exact map (paid_read ..)
    · trivial
    · split_ifs; exacts [trivial, map ((paid_cell ..).mono (Nat.zero_le _)), map (paid_session _)]
    · split; exacts [trivial, pad _ _ _ _ fun _ => rfl]
    · split; exacts [trivial, pad _ _ _ _ fun _ => rfl]
  · cases x <;> rw [Bureau.serve]
    · exact map (paid_commitment ..)
    · unfold Bureau.make; split; exacts [map (draw _), free (paid_cell ..) fun _ => map (paid_commitment ..)]
    · exact map (paid_cell ..)
    · trivial
  · cases x <;> rw [Bureau.serve]
    exacts [map (paid_read ..), trivial, trivial]
theorem paid_hold (hN : Γ.ρ.N ≤ 20) (s : Bureau Γ) (kind id S cms) : Paid (weighs a b c) (s.hold (V := V) level kind id S cms) (20 * b) := by
  unfold Bureau.hold; split
  · refine (folded (a := b) (fun s l => map (paid_lifted ?_)) _).mono (Nat.mul_le_mul_right _ ?_)
    · unfold Lists.find; split; exacts [trivial, map (one _ le_rfl)]
    · rw [length_toList]; exact (card_le_univ S).trans (by simpa using hN)
  · trivial
theorem paid_fill (s : Bureau Γ) (zs) : Paid (weighs a b c) (s.fill (V := V) level zs) 0 := by
  unfold Bureau.fill; split
  exacts [folded (a := 0) (fun s l => by split; exacts [map (draw _), trivial]) _, trivial]
theorem paid_draw (s : Bureau Γ) (z under) : Paid (weighs a b c) (s.draw (V := V) level z under) 0 := by
  unfold Bureau.draw; split
  exacts [free (draw _) fun _ => paid_fill .., trivial]
theorem paid_tosses (s : Bureau Γ) (u tr id) : Paid (weighs a b c) (s.tosses (V := V) level u tr id) 0 :=
  folded (a := 0) (fun _ _ => elim (ret _) fun _ => paid_draw ..) _
theorem paid_checks (s : Bureau Γ) (u id) : Paid (weighs a b c) (s.checks (V := V) level u id) 0 :=
  folded (a := 0) (fun _ _ => elim (ret _) fun _ => free (paid_draw ..) fun _ => paid_fill ..) _

/-! ## Coins and the upper layer -/
def coinCost (c : ℕ) : CoinOp Γ → ℕ | .touch .. => c | .share .. => 20 * c | .link .. => 2 ^ 16 * (20 * c) | _ => 0
def Few (c : ℕ) (s : CoinSt Γ) : Prop := c = 0 ∨ ∀ id p, s.coins id = some p → p.blocks * Γ.ρ.K ≤ 2 ^ 16
/-- A pool that is taken is small. -/
def Taken (c : ℕ) : (x : CoinOp Γ ⊕ Rest Γ) → Two CoinOp.Ans Rest.Ans x → Prop
  | .inl (.take _ _ _ B), r => r ≠ none → c = 0 ∨ B * Γ.ρ.K ≤ 2 ^ 16
  | _, _ => True
theorem both_coins (hN : Γ.ρ.N ≤ 20) (x) (s : CoinSt Γ) (h : Few c s) : Both (baseCost (fun _ => c) a c) (coinLayer (R := Rest.Ans) C false x s)
    (baseCost (coinCost c) a c x) fun r => Taken c x r.1 ∧ Few c r.2 := by
  have part (p id i n) : Paid (baseCost (fun _ => c) a c) (Hybrid.part (R := Rest.Ans (Γ := Γ)) C p id i n) (20 * c) :=
    map (members hN c le_rfl fun _ => one _ le_rfl)
  rcases x with (⟨id, S, B, last, named⟩ | ⟨i, id, S, B⟩ | _ | ⟨i, id, n⟩ | ⟨i, id, n⟩ | _) | x
  · refine .map ⟨draw _, (Hybrid.Ends.sample _).imp fun r hr => ⟨trivial, h.imp_right fun h id' p e => ?_⟩⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only at e
    split_ifs at e with u
    · by_cases d : id' = id
      · subst d; simp only [update_self, Option.some.injEq] at e; subst e; exact u.2.2.2.1.le
      · exact h _ _ (by simpa only [update_of_ne d] using e)
    · exact h _ _ e
  · refine .map ⟨draw _, (Hybrid.Ends.sample _).imp fun r hr => ?_⟩
    simp only [ideal₂] at hr
    rcases e : s.coins id with _ | p <;> simp only [e] at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun u => (u rfl).elim, h⟩
    split_ifs at hr with u
    · obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      refine ⟨fun _ => h.imp_right fun h => u.2.1 ▸ h _ _ e, h.imp_right fun h id' p' e' => ?_⟩
      by_cases d : id' = id
      · subst d; simp only [update_self, Option.some.injEq] at e'; subst e'; exact h _ p e
      · exact h _ _ (by simpa only [update_of_ne d] using e')
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun u => (u rfl).elim, h⟩
  · exact .map (anyway (one _ le_rfl) fun _ => ⟨trivial, h⟩)
  · rw [coinLayer]
    rcases s.coins id with _ | p
    · exact ⟨trivial, trivial, h⟩
    · rw [Option.elim_some]; split
      exacts [.map (anyway (part ..) fun _ => ⟨trivial, h⟩), ⟨trivial, trivial, h⟩]
  · rw [coinLayer]
    rcases e : s.coins id with _ | p
    · exact ⟨trivial, trivial, h⟩
    · rw [Option.elim_some]; split_ifs
      exacts [.map (anyway (long (h.imp_right fun h => h _ _ e) fun _ => part ..) fun _ => ⟨trivial, h⟩), ⟨trivial, trivial, h⟩]
  · exact ⟨trivial, trivial, h⟩
  · refine .map (anyway (one _ ?_) fun _ => ⟨trivial, h⟩)
    rcases x with x | x | x <;> cases x <;> rfl
def askCost (a c : ℕ) : Ask Γ → ℕ
  | .join .. => 2 ^ 16 * (20 * c) | .enter .. => 2 * a | .twist .. | .check .. => c | .share .. => 20 * c | .prove .. => 21 * c | _ => 0
def poolCost (a b c : ℕ) : In₂ Γ → ℕ | .pool7 .. => 20 * a | _ => 21 * a + 40 * b + (2 ^ 16 * 20 + 2) * c
def midCost (a b c : ℕ) : Mid Γ → ℕ
  | .ora _ | .mask .. => c | .ora₂ z => readCost a c z | .ask _ _ x => askCost a c x | .pool _ _ _ x => poolCost a b c x | _ => 0
def Seats (c : ℕ) (u : Up Γ) : Prop := c = 0 ∨ ∀ i id p, u.seats i id = some p → p.size ≤ 2 ^ 16
theorem Seats.sit {u u' : Up Γ} (h : Seats c u) {i id} {p : Seat Γ} (e : u'.seats = (u.sit i id p).seats) (l : c = 0 ∨ p.size ≤ 2 ^ 16) : Seats c u' := by
  rcases h with h | h
  · exact .inl h
  · exact l.imp_right fun l _ _ q hq => (Hybrid.sit_seats (e ▸ hq)).elim (h _ _ _) fun d => d.2.2 ▸ l
abbrev lowCost (a c : ℕ) : CoinOp Γ ⊕ Rest Γ → ℕ := baseCost (coinCost c) a c
theorem paid_oracle (z : Ora₂ Γ) : Paid (lowCost a c) (Hybrid.oracle z) (readCost a c z) := by cases z <;> exact one _ le_rfl
theorem both_completing (tr id p) {u : Up Γ} (h : Seats c u) : Both (lowCost a c) (Hybrid.completing C tr id p u) 0 (Seats c) := by
  refine Both.after 0 0 le_rfl (one _ le_rfl) fun _ => ?_
  split
  · exact ⟨free (one _ le_rfl) fun _ => free (one _ le_rfl) fun _ => trivial, .skip fun _ => .skip fun _ => h⟩
  · exact ⟨trivial, h⟩
theorem both_pooling (hN : Γ.ρ.N ≤ 20) (i tr id x) {p : Seat Γ} {u : Up Γ} (h : Seats c u) (l : c = 0 ∨ p.size ≤ 2 ^ 16) :
    Both (lowCost a c) (Hybrid.pooling C i tr id p u x) (poolCost a 0 c x) fun r => Seats c r.2 := by
  cases x <;> simp only [Hybrid.pooling, poolCost]
  case pool2 lines =>
    split
    · refine Both.after 0 0 (Nat.zero_le _) (one _ le_rfl) fun _ => .map (both_completing _ _ _ ?_)
      exact h.sit rfl l
    · exact .map ((both_completing _ _ _ h).mono (Nat.zero_le _))
  case pool3 =>
    refine ⟨seq (20 * a) (c + (c + 2 ^ 16 * (20 * c))) (by omega) (members hN a le_rfl fun _ => paid_oracle _) fun _ => ?_, .skip fun _ => ?_⟩ <;> split
    · exact seq _ _ le_rfl (paid_oracle _) fun _ => seq _ _ le_rfl (paid_oracle _) fun _ => rest (one _ le_rfl) fun _ => trivial
    · trivial
    · exact .skip fun _ => .skip fun _ => .skip fun _ => h.sit rfl l
    · exact h
  case pool4 =>
    split
    exacts [⟨map (one _ (Nat.zero_le _)), .skip_map fun _ => h.sit rfl l⟩, ⟨trivial, h⟩]
  case pool5 =>
    refine ⟨seq (20 * a) (c + (2 ^ 16 * (1 * c) + (c + (20 * c + a)))) (by omega) (members hN a le_rfl fun _ => paid_oracle _) fun _ => ?_,
      .skip fun _ => ?_⟩ <;> split
    · exact seq _ _ le_rfl (paid_oracle _) fun _ => seq _ _ le_rfl (long l fun _ => (paid_oracle _).mono (one_mul c).ge) fun _ =>
        seq _ _ le_rfl (paid_oracle _) fun _ => seq _ _ le_rfl (members hN c le_rfl fun _ => one _ le_rfl) fun _ => rest (one _ le_rfl) fun _ => trivial
    · trivial
    · exact .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => h.sit rfl l
    · exact h
  case pool6 =>
    split
    exacts [⟨map (one _ (Nat.zero_le _)), .skip_map fun _ => h.sit rfl l⟩, ⟨trivial, h⟩]
  case pool7 =>
    refine ⟨rest (members hN a le_rfl fun _ => paid_oracle _) fun _ => ?_, .skip fun _ => ?_⟩ <;> split_ifs
    exacts [free (one _ le_rfl) fun _ => free (one _ le_rfl) fun _ => trivial, trivial, trivial, .skip fun _ => .skip fun _ => h.sit rfl l, h.sit rfl l, h]
  all_goals exact ⟨trivial, h⟩
theorem both_asking (i sent x) {u : Up Γ} (h : Seats c u) (n : ∀ id S B, x ≠ .join id S B) :
    Both (lowCost a c) (Hybrid.asking C Qa Qr i sent x u) (askCost a c x) fun r => Seats c r.2 := by
  rcases x with ⟨id, S, B⟩ | ⟨id, _⟩ | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, n, l, ct, c, o⟩
  · exact absurd rfl (n _ _ _)
  all_goals
    simp only [Hybrid.asking, Ask.pool, askCost]
    rcases e : u.seats i id with _ | p
    · exact ⟨trivial, h⟩
    try dsimp only
  · split
    · exact ⟨free (draw _) fun _ => seq a a (by omega) (one _ le_rfl) fun _ => rest (one _ le_rfl) fun _ => trivial,
        .skip fun _ => .skip fun _ => .skip fun _ => h.sit rfl (h.imp_right fun h => h _ _ p e)⟩
    · exact ⟨trivial, h⟩
  · exact ⟨trivial, h⟩
  · exact ⟨trivial, h⟩
  · split; exacts [.map (anyway (paid_oracle _) fun _ => h), ⟨trivial, h⟩]
  · split; exacts [.map (anyway (one _ le_rfl) fun _ => h), ⟨trivial, h⟩]
  · split
    · refine ⟨seq c (20 * c) (by omega) (paid_oracle _) fun _ => rest (one _ le_rfl) fun _ => trivial, .skip fun _ => .skip fun _ => ?_⟩
      show Seats _ (ite ..)
      split <;> exact h
    · exact ⟨trivial, h⟩
  · split
    · rcases sent l with _ | _
      exacts [⟨trivial, h⟩, ⟨rest (paid_oracle _) fun _ => trivial, .skip fun _ => h⟩]
    · exact ⟨trivial, h⟩
theorem both_upper (hN : Γ.ρ.N ≤ 20) (x) {u : Up Γ} {s : CoinSt Γ} (h : Seats c u) (f : Few c s) :
    Both (baseCost (fun _ => c) a c) ((upper C Qa Qr x u).serve (coinLayer (R := Rest.Ans) C false) s) (midCost a 0 c x)
      fun r => Seats c r.1.2 ∧ Few c r.2 := by
  have low {δ : Type} {p : Hybrid.Low Γ (δ × Up Γ)} {n s} (e : Both (lowCost a c) p n fun r => Seats c r.2) (f : Few c s) :=
    Both.serve (fun x s f => (both_coins (C := C) (a := a) hN x s f).imp fun _ e => e.2) e f
  by_cases j : ∃ i sent id S B, x = .ask i sent (.join id S B)
  · obtain ⟨i, sent, id, S, B, rfl⟩ := j
    rw [upper, Hybrid.asking]
    split
    case isFalse => exact ⟨trivial, h, f⟩
    split
    · rw [serve_seq, Hybrid.coin, serve_call]
      refine ((both_coins hN _ s f).bind fun r e => low (n := 2 ^ 16 * (20 * c)) ?_ e.2).mono (Nat.zero_add _).le
      obtain ⟨_ | v, _⟩ := r
      · exact ⟨trivial, h⟩
      · refine ⟨rest (long (e.1 nofun) fun _ => members hN c le_rfl fun _ => ?_) fun _ => trivial, .skip fun _ => h.sit rfl (e.1 nofun)⟩
        split; exacts [one _ le_rfl, map (one _ le_rfl)]
    · exact ⟨trivial, h, f⟩
  refine low ?_ f
  cases x with
  | ora z => exact .map (anyway (one _ le_rfl) fun _ => h)
  | key => exact .map (anyway (one _ le_rfl) fun _ => h)
  | mask => exact .map (anyway (one _ le_rfl) fun _ => h)
  | ora₂ z => exact .map (anyway (paid_oracle _) fun _ => h)
  | ask i sent x => rw [upper]; split; exacts [both_asking _ _ _ h fun _ _ _ e => j ⟨_, _, _, _, _, by rw [e]⟩, ⟨trivial, h⟩]
  | pool i tr id x =>
    rw [upper]; split
    · rcases e : u.seats i id with _ | p
      exacts [⟨trivial, h⟩, both_pooling hN _ _ _ _ h (h.imp_right fun h => h _ _ p e)]
    · exact ⟨trivial, h⟩
  | ideal k x =>
    simp only [upper]; split
    · split
      exacts [.map (anyway (one _ le_rfl) fun _ => h), .map (anyway (one _ le_rfl) fun _ => h), .map (anyway (draw _) fun _ => h)]
    · exact ⟨trivial, h⟩
  | _ => exact ⟨trivial, h⟩

/-! ## The caller -/
def Fine (c : ℕ) (s : Under Γ) : Prop := Seats c s.1 ∧ Few c s.2.1
def topCost (a b c : ℕ) : Mid Γ ⊕ Bytes → ℕ := Sum.elim (midCost a b c) fun _ => c
theorem both_through (hN : Γ.ρ.N ≤ 20) (x) {s : Under Γ} (h : Fine c s) :
    Both (weighs a b c) (through (V := V) C Qa Qr level x s) (midCost a 0 c x) fun r => Fine c r.2 :=
  .map ((Both.serve (J := fun _ => True) (fun x s _ => anyway (paid_bureau x s) fun _ => trivial) (both_upper hN x h.1 h.2) trivial).imp fun _ e => e.1)
theorem both_middle (hN : Γ.ρ.N ≤ 20) (x) (s : Under Γ) (h : Fine c s) :
    Both (weighs a b c) (middle (V := V) C Qa Qr level x s) (topCost a b c x) fun r => Fine c r.2 := by
  rcases x with x | y
  swap
  · exact .map (anyway (one _ le_rfl) fun _ => h)
  cases x with
  | ora₂ z => exact .map (anyway (paid_read ..) fun _ => h)
  | pool i tr id x =>
    rw [middle]
    rcases s.1.seats i id with _ | p
    · exact ⟨trivial, h⟩
    rw [Option.elim_some]
    cases x <;> dsimp only <;> try split
    case pool2.isTrue =>
      refine .mono ((anyway (paid_hold hN ..) fun _ => trivial).bind fun _ _ => (anyway (paid_hold hN ..) fun _ => trivial).bind fun t _ =>
        (both_through hN _ (s := (s.1, s.2.1, t)) h).bind (n := 0) fun r e => .map (anyway (paid_tosses ..) fun _ => e)) ?_
      simp only [topCost, Sum.elim_inl, midCost, poolCost]; omega
    case pool4.isTrue =>
      refine .mono ((both_through hN _ h).bind (n := 0) fun r e => .map (anyway (paid_checks ..) fun _ => e)) ?_
      simp only [topCost, Sum.elim_inl, midCost, poolCost]; omega
    case pool6.isTrue =>
      refine .mono ((anyway (paid_hold hN ..) fun _ => trivial).bind fun t _ => both_through hN _ (s := (s.1, s.2.1, t)) h) ?_
      simp only [topCost, Sum.elim_inl, midCost, poolCost]; omega
    case pool3.isTrue | pool5.isTrue | pool7.isTrue =>
      refine (both_through hN _ h).mono ?_
      simp only [topCost, Sum.elim_inl, midCost, poolCost]; omega
    all_goals exact ⟨trivial, h⟩
  | _ => exact both_through hN _ h
def callCost (a c : ℕ) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → ℕ := Sum.elim (fun _ => c) (askCost a c)
abbrev opCost (a c : ℕ) : Op Γ → ℕ := Hybrid.Count.weight c c (20 * c) c (2 * a + 2 ^ 16 * (20 * c))
variable (hN : Γ.ρ.N ≤ 20) (hK : Γ.ρ.K ≤ 375)
include hN hK
theorem paid_operating (k : Public) (i : Party Γ.ρ) (sent x) (s : Vault Γ) : Paid (topCost a b c) (Hybrid.operating k i sent x s) (opCost a c x) := by
  have other : Paid (callCost a c) (operate k i x s) (opCost a c x) := by
    cases x with
    | hash x => exact map (one _ le_rfl)
    | ora z => cases z <;> exact map (one _ le_rfl)
    | join id S B =>
      refine seq (2 ^ 16 * (20 * c)) (2 * a) (Nat.add_comm ..).le (one _ le_rfl) fun _ => ?_
      split
      · refine free (draw _) fun _ => ?_
        dsimp only; split
        · exact rest (one _ le_rfl) fun _ => trivial
        · trivial
      · trivial
    | tag id => exact map (one _ (Nat.zero_le _))
    | commit id S b =>
      refine free (draw _) fun _ => seq c (375 * (c + c)) (by simp only [Hybrid.Count.weight]; omega) (one _ le_rfl) fun _ =>
        rest (loop_le 375 (c + c) hK le_rfl fun _ => ?_) fun _ => trivial
      refine seq c c le_rfl (one _ le_rfl) fun _ => ?_
      split
      · exact free (draw _) fun _ => rest (one _ le_rfl) fun _ => trivial
      · trivial
    | «open» id b v => trivial
    | score id S n c =>
      refine rest (one _ le_rfl) fun _ => ?_
      split
      · exact map (draw _)
      · trivial
    | prove => exact map (one _ (by simp only [callCost, Sum.elim_inr, askCost, Hybrid.Count.weight]; omega))
    | check id x => exact map (one _ le_rfl)
    | respond => exact rest (rest (members hN c (by simp only [Hybrid.Count.weight]; omega) fun _ => one _ le_rfl) fun _ => trivial) fun _ => trivial
  cases x with
  | respond => exact map (rest (members hN c (by simp only [Hybrid.Count.weight]; omega) fun _ => one _ le_rfl) fun _ => trivial)
  | _ =>
    refine via (fun y => ?_) other
    rcases y with (y | z) | a <;> exact one _ le_rfl
theorem paid_stepping (k : Public) (i : Party Γ.ρ) (run x) (s : Hybrid.Own Γ) :
    Paid (topCost a b c) (Hybrid.stepping k i run x s) (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c) := by
  have within (sent x) : Paid (topCost a b c) (Hybrid.within k i run sent x s) (2 * a + 1373763 * c) :=
    map ((serve (paid_operating hN hK k i sent) (controlled hN hK k i run x s.1) _).mono (by omega))
  have plain (sent x) := (within sent x).mono (show _ ≤ 2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c by omega)
  have pool (id : B32) (x : In₂ Γ) : Paid (topCost a b c) (do
      if (← Hybrid.mid (.look i id)) = none then pure (Said₂.inner .refused, s) else
      (·.getD (.inner .refused), s) <$> Hybrid.mid (.pool i (take 64 (← Hybrid.hash k.pk.encode)) id x)) (c + poolCost a b c x) :=
    free (one _ le_rfl) fun _ => by
      split
      · trivial
      · exact seq _ _ le_rfl (one _ le_rfl) fun _ => map (one _ le_rfl)
  rcases x with t | x
  · exact map (plain ..)
  cases x with
  | pool1 id S B => exact rest (plain ..) fun _ => by split; exacts [map (one _ le_rfl), trivial]
  | pool7 id x => exact seq _ _ (by simp only [poolCost]; omega) (pool ..) fun _ => map (within ..)
  | pool2 id x | pool3 id x | pool4 id x | pool5 id x | pool6 id x => exact (pool ..).mono (by simp only [poolCost]; omega)
  | commit | reveal | score => exact map (plain ..)
  | prove id b n os => exact rest (plain ..) fun _ => by split; exacts [trivial, map (one _ le_rfl)]
  | answer id b replies =>
    refine free (free (one _ le_rfl) fun _ => ?_) fun _ => map (plain ..)
    split
    · exact free (one _ le_rfl) fun _ => trivial
    · trivial
theorem paid_calling (k : Public) (x : Move (scheme₂ Γ)) (g) (hx : ¬ x.isOracle) :
    Paid (topCost a b c) (calling C Qa Qs Qr k x g) (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c) := by
  cases x with
  | oracle y => exact absurd rfl hx
  | corrupt i => trivial
  | ideal c x => exact map (one _ (Nat.zero_le _))
  | step i run x => rw [calling]; split; exacts [map (paid_stepping hN hK ..), trivial]
omit hN hK in
theorem paid_verdict (f g) : Paid (topCost a b c) (((model₂ Γ Qa Qs Qr).unapproved 0 f g).via Hybrid.oracles) (4 * c) :=
  via (c := fun | .inr (.inr z) => readCost a c z | _ => c) (fun y => by rcases y with y | z | z <;> exact one _ le_rfl)
    (rest (rest (accepted (fun _ => one _ le_rfl) ..) fun _ => trivial) fun _ => trivial)
end Tally
open Tally
variable (row : Γ.ρ ∈ rows) (u : Setup Γ)
include row

/-- A message costs at most 2⁶ queries, 2⁶ extractions and 2²¹ calls below, and pools stay small. If calls below are free, any state will do. -/
theorem paid_host (x) (s) (hx : ¬ isCall x) (h : c = 0 ∨ Small s.2.1 s.2.2.1) :
    Both (weighs a b c) ((world (V := V) C Qa Qs Qr level u).host x s) (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c)
      fun r => c = 0 ∨ Small r.2.2.1 r.2.2.2.1 := by
  obtain ⟨hN, hK⟩ := rows_le row
  rcases x with x | z
  · refine .map ((Both.serve (both_middle hN) (anyway (paid_calling hN hK _ x _ hx) fun _ => trivial)
      ⟨h.imp_right (·.1), h.imp_right (·.2)⟩).imp fun r e => or_and_left.2 e.2)
  · exact absurd rfl hx
theorem paid_last (f) (s) (h : c = 0 ∨ Small s.2.1 s.2.2.1) : Paid (weighs a b c) ((world (V := V) C Qa Qs Qr level u).last f s) (4 * c) :=
  map (Both.serve (both_middle (rows_le row).1) (anyway (paid_verdict ..) fun _ => trivial) ⟨h.imp_right (·.1), h.imp_right (·.2)⟩).1
theorem spends_hash : (world (V := V) C Qa Qs Qr level u).Spends isCall (· matches .hash _) (2 ^ 6) :=
  ⟨fun x s hx => calls (fun y => by cases y <;> rfl) (paid_host (a := 1) (b := 0) (c := 0) row u x s hx (.inl rfl)).1,
    fun f s => calls (fun y => by cases y <;> rfl) ((paid_last (a := 1) (b := 0) (c := 0) row u f s (.inl rfl)).mono (by norm_num))⟩
theorem spends_extract : (world (V := V) C Qa Qs Qr level u).Spends isCall (· matches .extract _) (2 ^ 6) :=
  ⟨fun x s hx => calls (fun y => by cases y <;> rfl) (paid_host (a := 0) (b := 1) (c := 0) row u x s hx (.inl rfl)).1,
    fun f s => calls (fun y => by cases y <;> rfl) ((paid_last (a := 0) (b := 1) (c := 0) row u f s (.inl rfl)).mono (by norm_num))⟩
/-- The marked calls of a run, for a mark that the weights cover. -/
theorem calls_run {m : Call (Cell₂ Γ) (Label Γ × Dig) _ → Bool} (cover : ∀ y, (m y).toNat ≤ weighs a b c y) {p h M} (hh : Law.Calls isCall p h)
    (hM : Law.Calls (!isCall ·) p M) : Law.Calls m ((world (V := V) C Qa Qs Qr level u).run p) (h + (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c) * (M + 1)) := by
  refine calls (c := fun y => (m y).toNat) (fun _ => rfl) (Both.mono (P := fun _ => True) ((Both.serve (J := fun s => c = 0 ∨ Small s.2.1 s.2.2.1)
    (fun x s hs => ?_) (anyway (two 1 (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c) hh hM) fun _ => trivial) (.inr ⟨fun _ _ _ e => (Option.some_ne_none _ e.symm).elim, fun _ _ e => (Option.some_ne_none _ e.symm).elim⟩)).bind fun r e =>
      anyway (cheaper cover (paid_last row u _ _ e.2)) fun _ => trivial) (by ring_nf; omega)).1
  split_ifs with hx
  · obtain ⟨f, hf, e⟩ := answers (C := C) (Qa := Qa) (Qs := Qs) (Qr := Qr) (level := level) u x s hx
    rw [e]
    refine .map (anyway ?_ fun _ => hs)
    rcases hf with ⟨y, g, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · cases g with
      | ret => trivial
      | draw => exact hg.elim
      | ask y k => exact ⟨Bool.toNat_le _, fun r => by have := hg.2.2 r; cases e : k r <;> simp_all [Law.Plain, Extract.lift, Prog.via, Prog.bind, Paid]⟩
  · exact ⟨cheaper cover (paid_host row u x s hx hs).1, (paid_host (a := a) (b := b) row u x s hx hs).2⟩
/-- The counts of the adversary behind a world. -/
theorem caps_player {m : Call (Cell₂ Γ) (Label Γ × Dig) _ → Bool} (cover : ∀ y, (m y).toNat ≤ weighs a b c y) {𝒜 : Quantal (scheme₂ Γ) V} {q d h M}
    (cnt : 𝒜.Counts q d h M) (i) : ((world C Qa Qs Qr level u).player 𝒜 i).Caps m (Extract.Slot (fun _ => true) 1) q d
      (h + (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c) * (M + 1)) := by
  refine caps_of_skel (caps_serve _ (cnt.1.2 i) (fun f s hf => Extract.slot_front (answers u) hf s) _) ?_
  rw [Extract.Front.player, skel_served]
  exact calls_run row u cover (cnt.1.2 i).skel (cnt.2 i)
/-- The adversary behind a world fits the rules of extraction, with at most h + 2⁶ (M + 1) classical queries and 2⁶ (M + 1) extractions. -/
theorem fits_player {𝒜 : Quantal (scheme₂ Γ) V} {q d h M} (cnt : 𝒜.Counts q d h M) (i) :
    Extract.Fits (fun _ => true) 1 q d (h + 2 ^ 6 * (M + 1)) (2 ^ 6 * (M + 1)) ((world C Qa Qs Qr level u).player 𝒜 i) :=
  (Extract.fronts _ _ _ _ _ _ _ _ _ _ (fun _ => mark₂) (world C Qa Qs Qr level u) 𝒜 isCall _ 1 q d h M cnt.1 cnt.2 (answers u)).1 _ _ i
    (by convert spends_hash row u using 2 with y; cases y <;> rfl) (by convert spends_extract row u using 2 with y; cases y <;> rfl)
theorem caps_below {o : _ → Bool} {𝒜 : Quantal (scheme₂ Γ) V} {q d h M} (cnt : 𝒜.Counts q d h M) (i) : ((world C Qa Qs Qr level u).player 𝒜 i).Caps
    (fun | .other x => o x | _ => false) (Extract.Slot (fun _ => true) 1) q d (h + 2 ^ 21 * (M + 1)) := by
  simpa using caps_player (a := 0) (b := 0) (c := 1) row u (fun y => by cases y; exacts [le_rfl, le_rfl, Bool.toNat_le _]) cnt i

end Glaze.Game.Quantum.Pool
