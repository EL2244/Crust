import Glaze.Game.Quantum.Proof.Pool.TiedCalls
import Glaze.Game.Proof.Pool.LayeredOp
/-! # Calls of a session, which both sides answer alike -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (coin sec toss oracle mid asking)
open Hybrid.Lay (Runs route operating_eq)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
  {c : Clerk Γ} {s : Under Γ} {t : Over Γ} {p p' : Seat Γ} {sent : Party Γ.ρ → Option Four}
theorem Core.boards (B : Core g C K k s c t) (z : Ideal Γ) {b'} (e : Kin s.2.2 b') :
    Core g C K k ({ s.1 with board := z }, s.2.1, b') c ({ t.1 with board := z }, t.2.1, t.2.2) :=
  Core.kin (b := s.2.2) ⟨{ B.toBase with board := rfl }, B.tossed, B.checked⟩ e
theorem Core.block (B : Core g C K k s c t) (z) : Core g C K k s { c with block := z } t :=
  have a : Later c s.2.2.value s.2.1 { c with block := z } s.2.2.value s.2.1 :=
    ⟨fun _ _ e => ⟨e, rfl, rfl⟩, fun _ _ e => e, fun _ _ => rfl, fun _ _ => rfl, .refl _, fun _ q e => ⟨q, e, rfl, rfl, Subset.rfl, fun e => e⟩⟩
  have m : Marks g C (Owner c) { c with block := z } s.2.2.value s.2.2.listed := B.marks.congr rfl rfl rfl rfl rfl
  ⟨B.toBase.still a rfl rfl rfl rfl B.board B.joins B.tr B.tr' B.coins B.lam B.fit B.lists B.keys B.key B.pair m (B.pages.later a B.marks m rfl),
    B.tossed, B.checked⟩
/-- Both sides give the value `v`. -/
abbrev Alike₂ (g : Fix V Γ) (C : Finset (Party Γ.ρ)) (K : Party Γ.ρ → Party Γ.ρ → B32) (D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ) (d : τ) (s : Under Γ) (t : Over Γ) (x : Hybrid.Low Γ α) (v : α)
    (x' : Hybrid.Low Γ α) (v' : α) : Prop :=
  Gives (lowL g C D 0) (NearL s.2.1 s.2.2 d) x v ∧ Gives (lowR g C K) (· = (t.2.1, t.2.2, ())) x' v'
theorem gives_share (B : Core g C K k s c t) (z : Sits g C K c s.2.2.value s.2.1 i id p p') (n) : ∃ E E',
    Alike₂ g C K D d s t (coin (.share i id n)) E (coin (.share i id n)) E' ∧ E' + (p'.known n).1 = E + (p.known n).1 := by
  obtain ⟨q, e, set, size, tk, -, sh⟩ := z.coins
  have e' := B.coins id
  rw [e, Option.map_some] at e'
  by_cases u : n < q.blocks * Γ.ρ.K
  · refine ⟨(partOf g C q id i n).1, (partOf g C (moved g C K id q) id i n).1, ⟨gives_coinL ?_, gives_coinR ?_⟩, ?_⟩
    · rw [coinLayer, e, Option.elim_some, if_pos ⟨z.honest, tk, u⟩, if_neg Bool.false_ne_true]; exact (gives_partL z.honest _ _ _).map _
    · rw [coinLayer, e', Option.elim_some, if_pos ⟨z.honest, tk, u⟩, if_neg Bool.false_ne_true]; exact (gives_partR z.honest _ _ _).map _
    · rw [partOf_moved sh, z.known, set, size, Prod.fst_add, Prod.fst_add]; ring
  · refine ⟨0, 0, ⟨gives_coinL ?_, gives_coinR ?_⟩, ?_⟩
    · rw [coinLayer, e, Option.elim_some, if_neg fun x => u x.2.2]; exact .pure _
    · rw [coinLayer, e', Option.elim_some, if_neg fun x => u x.2.2]; exact .pure _
    · rw [z.known, surplus, if_neg fun x => u (size ▸ x.1), add_zero]
theorem gives_twist (B : Core g C K k s c t) (z : Sits g C K c s.2.2.value s.2.1 i id p p') (st : p.step = 7) {l n} (hl : l ∈ p.set) (hn : n < p.size) :
    ∃ w, Alike₂ g C K D d s t (oracle (.tossOut p.seed l n)) w (oracle (.tossOut p.seed l n)) w := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (z.seeded (by omega) l hl n hn)
  exact ⟨w, gives_writtenL rfl (by rw [← B.lists]; exact e), gives_writtenR rfl ((B.pages.under _ (by simp [seedOf])).trans e)⟩
/-- The calls that a session makes on attempts of its pool. -/
def Mild (seats : Party Γ.ρ → B32 → Option (Seat Γ)) (i : Party Γ.ρ) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop
  | .inl (.inl _) | .inr (.tag _) | .inr (.share ..) => True
  | .inl (.inr z) => ∀ key ct n, z ≠ .mask key ct n
  | .inr (.twist id n) | .inr (.prove id n ..) => ∀ p, seats i id = some p → n < p.size
  | .inr (.check id y) => ∀ p, seats i id = some p → y.1 < p.size ∧ y.2.1 ∈ p.set
  | _ => False
theorem gives_ask (B : Core g C K k s c t) {x : Ask Γ} (ok : Mild s.1.seats i (.inr x)) : ∃ v z,
    Alike₂ g C K D d s t (asking C Qa Qr i sent x s.1) (v, { s.1 with board := z }) (asking C Qa Qr i sent x t.1) (v, { t.1 with board := z }) := by
  have same {v : x.Ans} {y y'} (e : Alike₂ g C K D d s t y (v, s.1) y' (v, t.1)) : ∃ v z,
      Alike₂ g C K D d s t y (v, { s.1 with board := z }) y' (v, { t.1 with board := z }) := ⟨v, s.1.board, e.1, B.board ▸ e.2⟩
  rcases B.seats i x.pool with ⟨e, e', -⟩ | ⟨p, p', e, e', z⟩
  · cases x <;> try exact ok.elim
    all_goals simp only [asking, Ask.pool] at e e' ⊢; rw [e, e']; exact same ⟨.pure _, .pure _⟩
  cases x <;> try exact ok.elim
  case tag id => simp only [asking, Ask.pool] at e e' ⊢; rw [e, e']; dsimp only; rw [z.step, z.seed]; exact same ⟨.pure _, .pure _⟩
  case twist id n =>
    simp only [asking, Ask.pool] at e e' ⊢; rw [e, e']; dsimp only; rw [z.step, z.seed]
    split_ifs with u
    · obtain ⟨w, a, a'⟩ := gives_twist (D := D) (d := d) B z u z.coins.choose_spec.2.2.2.2.1 (ok p e)
      exact same ⟨a.map _, a'.map _⟩
    · exact same ⟨.pure _, .pure _⟩
  case share id n =>
    simp only [asking, Ask.pool] at e e' ⊢; rw [e, e']; dsimp only; rw [z.step]
    split_ifs with u
    · obtain ⟨E, E', ⟨a, a'⟩, y⟩ := gives_share (D := D) (d := d) B z n
      exact same ⟨a.map _, (a'.map _).as (by rw [y])⟩
    · exact same ⟨.pure _, .pure _⟩
  case prove id n ct x o r =>
    simp only [asking, Ask.pool] at e e' ⊢; rw [e, e']; dsimp only; rw [z.step, z.seed]
    split_ifs with u
    · obtain ⟨w, a, a'⟩ := gives_twist (D := D) (d := d) B z u z.coins.choose_spec.2.2.2.2.1 (ok p e)
      obtain ⟨E, E', ⟨b, b'⟩, y⟩ := gives_share (D := D) (d := d) B z n
      by_cases v : (∃ e, s.1.board.bound (id, i, p.own.1) = some (some (some i, e))) ∧ ∃ y ∈ p.entries n, y.Proves Γ.ρ w x r (o - (E + (p.known n).1))
      · exact ⟨_, _, a.seq (b.seq ((Gives.pure _).as (by rw [if_pos v]))), a'.seq (b'.seq ((Gives.pure _).as (by
          rw [y, B.board, z.own, z.entries, z.lam, z.trip, if_pos v])))⟩
      · exact same ⟨a.seq (b.seq ((Gives.pure _).as (by rw [if_neg v]))), a'.seq (b'.seq ((Gives.pure _).as (by
          rw [y, B.board, z.own, z.entries, if_neg v])))⟩
    · exact same ⟨.pure _, .pure _⟩
  case check id y =>
    obtain ⟨n, l, ct, x, o⟩ := y
    simp only [asking, Ask.pool] at e e' ⊢; rw [e, e']; dsimp only; rw [z.step, z.seed]
    split_ifs with u
    · obtain ⟨w, a, a'⟩ := gives_twist (D := D) (d := d) B z u (ok p e).2 (ok p e).1
      cases sent l
      · exact same ⟨.pure _, .pure _⟩
      · exact same ⟨a.seq (.pure _), a'.seq ((Gives.pure _).as (by rw [B.board, z.root, z.lam]))⟩
    · exact same ⟨.pure _, .pure _⟩
variable (g C K k) in
/-- Related states, with the clerk, the left seats and the database fixed. -/
def Calm (c : Clerk Γ) (seats : Party Γ.ρ → B32 → Option (Seat Γ)) (d : τ) (s : Under Γ × τ × Unit) (t : Over Γ × Unit) : Prop :=
  Core g C K k s.1 c t.1 ∧ s.1.1.seats = seats ∧ s.2 = (d, ())
variable {seats : Party Γ.ρ → B32 → Option (Seat Γ)} {u : Under Γ × τ × Unit} {u' : Over Γ × Unit}
theorem sim_mid {x : Mid Γ} (plain : ∀ s, (kit₂ (V := V) C).middle C Qa Qr (.inl x) s = (kit₂ C).through C Qa Qr 0 x s) (h : Calm g C K k c seats d u u')
    {v v' z} (e : Alike₂ g C K D d u.1 u'.1 (upper C Qa Qr x u.1.1) (v, { u.1.1 with board := z }) (upper C Qa Qr x u'.1.1) (v', { u'.1.1 with board := z })) :
    Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr) (mid x) u (mid x) u' fun a s b t => a = v ∧ b = v' ∧ Calm g C K k c seats d s t := by
  obtain ⟨s, _⟩ := u; obtain ⟨t, _⟩ := u'
  obtain ⟨B, st, rfl⟩ := h
  obtain ⟨⟨_, b', _⟩, ⟨rfl, m, rfl⟩, l⟩ := e.1 _ NearL.refl
  refine .of_laws ((law_plainL plain _).trans (by rw [l, PMF.pure_map])) ((law_midR ..).trans (by rw [e.2.law, PMF.pure_map])) (Cp.pure ?_)
  exact ⟨rfl, rfl, B.boards z m, st, rfl⟩
theorem sim_still {x : Mid Γ} (plain : ∀ s, (kit₂ (V := V) C).middle C Qa Qr (.inl x) s = (kit₂ C).through C Qa Qr 0 x s) (h : Calm g C K k c seats d u u')
    {v v'} (e : Alike₂ g C K D d u.1 u'.1 (upper C Qa Qr x u.1.1) (v, u.1.1) (upper C Qa Qr x u'.1.1) (v', u'.1.1)) :
    Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr) (mid x) u (mid x) u' fun a s b t => a = v ∧ b = v' ∧ Calm g C K k c seats d s t :=
  sim_mid plain h (z := u.1.1.board) ⟨e.1, h.1.board ▸ e.2⟩
theorem sim_route (hi : i ∉ C) (x) (u u') (ok : Mild seats i x) (h : Calm g C K k c seats d u u') :
    Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr) (route i sent x) u (route i sent x) u' fun a s b t => a = b ∧ Calm g C K k c seats d s t := by
  rcases x with (y | z) | x
  · obtain ⟨s, _⟩ := u; obtain ⟨t, _⟩ := u'
    obtain ⟨B, st, rfl⟩ := h
    exact .of_laws (law_hashL ..) (law_hashR ..) (Cp.pure ⟨rfl, B, st, rfl⟩)
  · exact (sim_still (x := .ora z) (fun _ => rfl) h ⟨(gives_oraL ok).map _, (gives_oraR ok).map _⟩).mono fun _ _ _ _ e => ⟨e.1.trans e.2.1.symm, e.2.2⟩
  · obtain ⟨v, z, e⟩ := gives_ask (D := D) (d := d) (Qa := Qa) (Qr := Qr) (sent := sent) h.1 (x := x) (h.2.1 ▸ ok)
    exact (sim_mid (x := .ask i sent x) (fun _ => rfl) h (by simpa only [upper, if_pos hi] using e)).mono fun _ _ _ _ e => ⟨e.1.trans e.2.1.symm, e.2.2⟩
/-- The operations of a session but for the response. -/
def Gentle (seats : Party Γ.ρ → B32 → Option (Seat Γ)) (i : Party Γ.ρ) : Op Γ → Prop
  | .join .. | .respond .. => False
  | .ora z => ∀ key ct n, z ≠ .mask key ct n
  | .commit id _ b => ∀ p, seats i id = some p → ∀ n : Fin Γ.ρ.K, number b n < p.size
  | .prove id n .. => ∀ p, seats i id = some p → n < p.size
  | .check id y => ∀ p, seats i id = some p → y.1 < p.size ∧ y.2.1 ∈ p.set
  | _ => True
theorem runs_gentle (x : Op Γ) (ok : Gentle seats i x) (v) : Runs (Mild seats i) (fun _ => True) (operate k i x v) := by
  cases x <;> simp only [operate]
  case join | respond => exact ok.elim
  case hash | tag => exact .map (.call trivial)
  case ora | prove | check => exact .map (.call ok)
  case «open» => trivial
  case commit =>
    refine .seq (.sample _) fun _ => .seq (.call nofun) fun _ => .seq (.each fun n => .seq (.call fun p e => ok p e n) fun _ => ?_) fun _ => trivial
    split
    · exact .seq (.sample _) fun _ => .seq (.call nofun) fun _ => trivial
    · trivial
  case score =>
    refine .seq (.call trivial) fun _ => ?_
    split
    · exact .map (.sample _)
    · trivial
theorem sim_op (hi : i ∉ C) (y) (w : Vault Γ × Under Γ × τ × Unit) (w' : Vault Γ × Over Γ × Unit) (ok : Gentle seats i y)
    (h : w.1 = w'.1 ∧ Calm g C K k c seats d w.2 w'.2) :
    Hybrid.Lay.Sim (under (topL g C D Qa Qr) (Hybrid.operating k i sent)) (under (topR g C K Qa Qr) (Hybrid.operating k i sent)) (call y) w (call y) w'
      fun a s b t => a = b ∧ s.1 = t.1 ∧ Calm g C K k c seats d s.2 t.2 := by
  obtain ⟨v, w⟩ := w; obtain ⟨_, w'⟩ := w'; obtain ⟨rfl, h⟩ := h
  refine .under_left (.under_right ?_)
  rw [operating_eq y (by cases y <;> first | exact not_false | exact ok.elim)]
  exact (Hybrid.Lay.Sim.via (sim_route hi) (runs_gentle y ok v) h).mono fun _ _ _ _ e => e.1 ▸ ⟨rfl, rfl, e.2.2⟩
theorem sim_within {x} {o : Hybrid.Own Γ} {P : Said Γ × Ledger Γ → Said Γ × Ledger Γ → Prop}
    (e : Hybrid.Lay.Sim (under (topL g C D Qa Qr) (Hybrid.operating k i sent)) (under (topR g C K Qa Qr) (Hybrid.operating k i sent))
      (control k i run x o.1) (o.2, u) (control k i run x o.1) (o.2, u') fun a s b t => P a b ∧ s.1 = t.1 ∧ Calm g C K k c seats d s.2 t.2) :
    Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr) (Hybrid.within k i run sent x o) u (Hybrid.within k i run sent x o) u'
      fun a s b t => P (a.1, a.2.1) (b.1, b.2.1) ∧ a.2.2 = b.2.2 ∧ Calm g C K k c seats d s t :=
  .map (.serve_left (.serve_right e))
/-- A step whose operations are all gentle. -/
theorem sim_gentle (hi : i ∉ C) {x} {o : Hybrid.Own Γ} {E : Said Γ × Ledger Γ → Prop} (r : Runs (Gentle seats i) E (control k i run x o.1))
    (h : Calm g C K k c seats d u u') :
    Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr) (Hybrid.within k i run sent x o) u (Hybrid.within k i run sent x o) u'
      fun a s b t => a = b ∧ E (a.1, a.2.1) ∧ Calm g C K k c seats d s t :=
  (sim_within (P := fun a b => a = b ∧ E a) ((Hybrid.Lay.Sim.run (Inv := fun w w' => w.1 = w'.1 ∧ Calm g C K k c seats d w.2 w'.2) (sim_op hi) r ⟨rfl, h⟩).mono
    fun _ _ _ _ e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩)).mono fun _ _ _ _ e =>
      ⟨Prod.ext (Prod.mk.inj e.1.1).1 (Prod.ext (Prod.mk.inj e.1.1).2 e.2.1), e.1.2, e.2.2⟩
end Glaze.Game.Quantum.Pool
