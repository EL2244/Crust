import Graupel.Flat.Proof.Agree.Defs
import Graupel.Proof.CommitTop
/-! # Flat Graupel, from pads to sums: commitments to the coin, and facts that last -/
noncomputable section
namespace Graupel.Flat.Agree
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Commit
variable {E : Evaluator} {G : Ground E} {w w' : World E} {ℓ ℓ' : Commit.State seals} {st st' : Digest × Party} {c c' : Digest}
  {h : Commit.Handle seals} {n n' : ℕ} {j k : Party} {t : Task} {L : ByParty Digest} {S : Story E} {s s' : Record E}

theorem handle_some (u : n < 2 ^ 64) : ∃ h, handle n = some h := ⟨_, dif_pos u⟩
theorem handle_val (e : handle n = some h) : h.2.val = n := by
  unfold handle at e; split_ifs at e; cases e; rfl
theorem handle_inj (e : handle n = some h) (e' : handle n' = some h) : n = n' := (handle_val e).symm.trans (handle_val e')
namespace Ground

/-! ## The record -/
theorem Closing.mono (u : s.Grows s') {x first second m} (a : G.Closing s k x first second m) : G.Closing s' k x first second m :=
  let ⟨v, h, a1, a2, a3, a4, a5, a6, a7, a8, a9, hs, b1, b2⟩ := a
  ⟨v, h, a1, a2, a3.mono u, a4.mono u, a5, a6, a7, a8, a9.mono u, hs, b1.mono u, fun n => (b2 n).mono u⟩
theorem Good.mono (u : s.Grows s') (e : s'.lot S.n = s.lot S.n) (a : G.Good s k S) : G.Good s' k S :=
  ⟨a.pos, e.trans a.lot, u.named a.named, a.born.mono u, fun r => let b := a.first r; ⟨b.1, b.2.1, b.2.2.mono u⟩,
    fun r => let b := a.second r; ⟨b.1, b.2.1.mono u, b.2.2.mono u⟩,
    fun r => let b := a.third r; ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.mono u⟩⟩

/-! ## Pieces under commitments -/
theorem look_opened (a : Commit.Apart ℓ) {y} (e : ℓ.stage h = .opened st (c, y)) : G.look ℓ st c = y := by
  have u : ∃ y h, ℓ.stage h = .opened st (c, y) := ⟨y, h, e⟩
  obtain ⟨h', e'⟩ := u.choose_spec
  obtain rfl := a.2 h h' c (by rw [e]; rfl) (by rw [e']; rfl)
  rw [look, dif_pos u]; exact (congrArg Prod.snd (Stage.opened.inj (e'.symm.trans e)).2 :)
theorem look_same (e : ℓ'.stage = ℓ.stage) : G.look ℓ' st c = G.look ℓ st c := by unfold look; rw [e]
theorem firm_opened (a : Commit.Apart ℓ) {y} (e : ℓ.stage h = .opened st (c, y)) : G.Firm ℓ st c :=
  .inr ⟨fun ⟨h', u⟩ => by obtain rfl := a.2 h h' c (by rw [e]; rfl) (by rw [u]; rfl); simp [e] at u, .inr ⟨h, y, e⟩⟩
structure Keeps (G : Ground E) (ℓ ℓ' : Commit.State seals) : Prop where
  opened : ∀ h st y, ℓ.stage h = .opened st y → ℓ'.stage h = .opened st y
  firm : ∀ st c, G.Firm ℓ st c → G.Firm ℓ' st c ∧ G.look ℓ' st c = G.look ℓ st c
theorem Keeps.refl : G.Keeps ℓ ℓ := ⟨fun _ _ _ e => e, fun _ _ f => ⟨f, rfl⟩⟩
theorem keeps_seal (a : Commit.Apart ℓ) (e : ℓ.stage h = .new) (n : ¬ (ℓ.sealAt h st c).clash) :
    G.Keeps ℓ (ℓ.sealAt h st c) ∧ Commit.Apart (ℓ.sealAt h st c) := by
  have n' : (st, c) ∉ ℓ.named ∧ c ∉ ℓ.drawn := not_or.1 fun u => n (by simp [Commit.State.sealAt, u])
  have o (h' st' y) : (ℓ.sealAt h st c).stage h' = .opened st' y ↔ ℓ.stage h' = .opened st' y := by
    by_cases u : h' = h <;> simp [Commit.State.sealAt, u, e]
  refine ⟨⟨fun h' st' y => (o ..).2, fun st' c' f => ⟨f.imp id fun f => ⟨fun ⟨h', u⟩ => ?_, by simp only [o]; exact f.2⟩,
    by simp only [look, o]⟩⟩, a.sealAt _ _ n'.2⟩
  by_cases v : h' = h
  · obtain ⟨rfl, rfl⟩ : st = st' ∧ c = c' := by simpa [Commit.State.sealAt, v] using u
    rcases f.2 with u | ⟨h₀, y, u⟩
    exacts [n'.1 u, n'.2 (a.1 h₀ _ (by rw [u]; rfl))]
  · exact f.1 ⟨h', by simpa [Commit.State.sealAt, v] using u⟩
theorem keeps_open (e : ℓ.stage h = .sealed st c) (hon : st.2 ∉ G.C) (x n) : G.Keeps ℓ (ℓ.openAt h st (c, x) n) := by
  have o (h' st' y) (u : ℓ.stage h' = .opened st' y) : (ℓ.openAt h st (c, x) n).stage h' = .opened st' y :=
    kept_update (by simp [e]) _ _ _ _ u
  refine ⟨o, fun st' c' f => ?_⟩
  have ne : ¬ (st = st' ∧ c = c') := fun u => f.elim (fun f => hon (u.1 ▸ f)) fun f => f.1 ⟨h, u.1 ▸ u.2 ▸ e⟩
  have o' (h' y) : (ℓ.openAt h st (c, x) n).stage h' = .opened st' (c', y) ↔ ℓ.stage h' = .opened st' (c', y) := by
    by_cases u : h' = h
    · simpa [Commit.State.openAt, u, e] using fun a b => (ne ⟨a, b⟩).elim
    · simp [Commit.State.openAt, u]
  refine ⟨f.imp id fun f => ⟨fun ⟨h', u⟩ => f.1 ⟨h', ?_⟩, by simp only [o']; exact f.2⟩, by simp only [look, o']⟩
  by_cases v : h' = h <;> simp_all [Commit.State.openAt]
structure Tested (G : Ground E) (ℓ : Commit.State seals) (st : Digest × Party) (c : Digest) (y : Option Digest)
    (ℓ' : Commit.State seals) : Prop where
  (stage : ℓ'.stage = ℓ.stage) (named : ℓ'.named = (st, c) :: ℓ.named) (drawn : ℓ'.drawn = ℓ.drawn) (clash : ℓ'.clash = ℓ.clash)
  passed : ∀ x, y = some x → G.Firm ℓ' st c ∧ x = G.look ℓ' st c
theorem Tested.keeps {y} (t : G.Tested ℓ st c y ℓ') : G.Keeps ℓ ℓ' :=
  ⟨fun _ _ _ e => t.stage ▸ e, fun _ _ f => ⟨f.imp id fun f => ⟨by simpa only [Commit.State.Waits, t.stage] using f.1,
    f.2.imp (fun u => t.named ▸ List.mem_cons_of_mem _ u) (by simp only [t.stage]; exact id)⟩, look_same t.stage⟩⟩
theorem tested (a : Commit.Apart ℓ) (n) :
    ∀ r ∈ (fixed G.own (ℓ.test (factored _) true st c n)).support, G.Tested ℓ st c r.1 r.2 := by
  intro r m
  obtain ⟨k1, k2⟩ := (knows _ G.own ℓ).1 st c n r m
  have s : r.2.stage = ℓ.stage ∧ r.2.named = (st, c) :: ℓ.named ∧ r.2.drawn = ℓ.drawn ∧ r.2.clash = ℓ.clash := by
    unfold Commit.State.test at m; split_ifs at m
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [Hop.fixed_map] at m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2, fun x e => ⟨.inr ⟨fun u => ?_, .inl (s.2.1 ▸ List.mem_cons_self)⟩, ?_⟩⟩
  · simp [k1 (by simpa only [Commit.State.Waits, s.1] using u)] at e
  · rw [look_same s.1]
    rcases k2 x e with ⟨h, -, u⟩ | ⟨u, -, v⟩
    · exact (look_opened a u).symm
    · rw [look, dif_neg fun ⟨y, h, o⟩ => v h y o]; exact u
theorem Keeps.coin (g : G.Keeps ℓ ℓ') (f : ∀ k ∈ t.signers, G.Firm ℓ (G.tid t, k) ((L k).getD 0)) : G.coin ℓ' t L = G.coin ℓ t L := by
  unfold Ground.coin
  rw [List.map_congr_left fun k u => (g.firm _ _ (f k ((mem_sort _).1 u))).2]
theorem Sealed.firm_shown (z : G.Sealed w) (m : (t, L, k) ∈ w.shown) : G.Firm w.lots (G.tid t, k) ((L k).getD 0) := by
  obtain ⟨_, _, _, v, o⟩ := z.shown _ _ _ m
  rw [v]; exact firm_opened z.apart o
theorem Sealed.firm (z : G.Sealed w) (a : G.Agreed w t L) : ∀ k ∈ t.signers, G.Firm w.lots (G.tid t, k) ((L k).getD 0) := fun k u => by
  by_cases b : k ∈ G.C
  exacts [.inl b, z.firm_shown (a.2 k (mem_sdiff.2 ⟨u, b⟩))]

/-! ## Facts for the request fix -/
theorem Inv.free (z : G.Inv w) (u : w.log.next ≤ n) : w.log.lot n = .free := by
  have a := z.sound.lots n
  rcases e : w.log.lot n with _ | _ | _ | _ <;> rw [e] at a
  · have := a.below; omega
  · have := a.1.below; omega
  · have := a.1.below; omega
/-- A commitment that was opened on a list is in the state of both games. -/
theorem Inv.opened (z : G.Inv w) (e : w.log.lot n = .shown j t L ∨ ∃ rid, w.log.lot n = .bound j t L rid) :
    (t, L, j) ∈ w.shown ∧ ∃ h c y, handle n = some h ∧ L j = some c ∧ w.lots.stage h = .opened (G.tid t, j) (c, y) := by
  have a := z.sound.lots n
  have cap : n < 2 ^ 64 := by
    rcases e with e | ⟨_, e⟩ <;> rw [e] at a <;> exact lt_of_le_of_lt (Nat.le_add_right ..) a.1.cap
  obtain ⟨h, u⟩ := handle_some cap
  have b := z.sealed.lots n h u
  rcases e with e | ⟨_, e⟩ <;> rw [e] at b <;> exact let ⟨m, c, y, v, o⟩ := b; ⟨m, h, c, y, u, v, o⟩
theorem Inv.one_lot (z : G.Inv w) (e : w.log.lot n = .shown j t L ∨ ∃ rid, w.log.lot n = .bound j t L rid)
    (e' : w.log.lot n' = .shown j t L ∨ ∃ rid, w.log.lot n' = .bound j t L rid) : n = n' := by
  obtain ⟨-, h, c, y, u, v, o⟩ := z.opened e
  obtain ⟨-, h', c', y', u', v', o'⟩ := z.opened e'
  obtain rfl : c = c' := Option.some.inj (v.symm.trans v')
  obtain rfl := z.sealed.apart.2 h h' c (by rw [o]; rfl) (by rw [o']; rfl)
  exact handle_inj u u'
theorem Good.shown (z : G.Inv w) {τ} (e : w.story k τ = some S) : (S.t, S.L, k) ∈ w.shown :=
  (z.opened (.inr ⟨_, (z.padded.good k τ S e).2.lot⟩)).1
theorem Inv.agreed_block (z : G.Inv w) (a : G.Agreed w t L) {x : Place E}
    (b : w.log.Born G.F G.T G.N G.C G.top G.table j t L x) : w.t.blocks[w.base t L + x.name.2 / 7]? = some (x.id, x.streams) := by
  obtain ⟨y, _, _, p, i, -⟩ := b.chain
  have has : x.name.2.val < 7 * (t.extra.val + 1) := b.has
  have lt := t.extra.2
  have v : (Fin.ofNat 8 (x.name.2.val / 7)).val = x.name.2.val / 7 := Nat.mod_eq_of_lt (by omega)
  have e := z.sealed.base t L a (.ofNat 8 (x.name.2.val / 7)) (by rw [Fin.le_def, v]; omega)
  have c : G.coin w.lots t L = G.top (.label (.coin (G.tid t) L (t.signers.sort.map y))) := by
    unfold coin
    rw [List.map_congr_left fun k u => (z.sealed.passed _ _ _ (p k ((mem_sort _).1 u))).2.symm]
  rw [v, c] at e
  rw [e, b.streams, i]; rfl
end Ground
end Graupel.Flat.Agree
