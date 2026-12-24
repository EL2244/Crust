import KeyMoves.Proof.EngineOpen
import KeyMoves.Proof.EngineManyBook
import KeyMoves.Proof.EngineMailNormal
import MoulinTables.Proof.Engine.Rules

/-! # A move under a working key, in the game and in the system with tables -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical SeedEngine.Keyed.Proof
open SeedEngine.Setting (Has asks give engine Answers)
open MoulinTables (KeyTest Book)
open MoulinTables.Run.Frame (turn still)

theorem law_all {Y ι τ : Type} [Fintype ι] {A : Y → Type} {V : ι → Type} {h : (y : Y) → τ → PMF (A y × τ)} {t : τ} (d : (i : ι) → V i) {x : (i : ι) → Prog Y A (V i)}
    {v : (i : ι) → V i} (e : ∀ i, lawWith h (x i) t = .pure (v i, t)) : lawWith h (gather d x univ.toList) t = .pure (v, t) := by
  suffices ∀ l : List ι, lawWith h (gather d x l) t = .pure (fun i => if i ∈ l then v i else d i, t) by simp [this]
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [gather, lawWith_seq, e, PMF.pure_bind, lawWith_map, ih, PMF.pure_map]
    refine congrArg (fun y => PMF.pure (y, t)) (funext fun i => ?_)
    by_cases c : i = a
    · subst c; simp
    · simp [c]

namespace Team
variable {t : Team} (Q : ℕ) (key : KeyOnly.Key) {o : Option t.p.Party} {x : t.Move}
theorem step_keyed (C F : Finset t.p.Party) (y) {B : Book t.p} (h : B.key ≠ none) : Leaves (fun r => r.2.key ≠ none) (Book.step C F Q y B) :=
  leaves_imp (step_core C F Q y B) fun r e => by
    have : r.2.key = B.key := (congrArg Core.key e).trans (by
      cases y <;> simp only [Core.next, Core.make] <;> first | rfl | (split_ifs with c <;> first | rfl | exact (h c.1).elim))
    rwa [this]
theorem still_keyed (C F : Finset t.p.Party) (y) {B : Book t.p} (h : B.key ≠ none) : (still C F Q B y).key ≠ none := by
  have := step_keyed Q C F y h
  unfold still; split
  · rename_i e; rw [e] at this; exact this
  · exact h
/-- The streams are named, and the key stands. -/
def Open (h : t.F.Home) : Prop := h.fixed ∧ h.desk.book.key ≠ none
theorem leaves_first {Y Y' α σ : Type} {A : Y → Type} {A' : Y' → Type} {P : α → Prop} {p : Prog Y A α} (l : Leaves P p) (k : (y : Y) → σ → Prog Y' A' (A y × σ)) (s) :
    Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw d q ih => exact fun b => ih b (l b) s
  | ask y q ih => exact leaves_seq (leaves_any _) fun r _ => ih r.1 (l _) r.2
theorem turn_open (hx : t.By o x) {h} (a : Open h) : Leaves (fun r => Open r.2) (turn Q (t.F.mailPorts t.C t.C') key 0 x h) := by
  rcases hx with ⟨-, ⟨z, rfl⟩ | ⟨z, rfl⟩⟩ | ⟨no, hx⟩
  · exact leaves_fmap (leaves_any _) fun _ _ => a
  · exact leaves_fmap (leaves_any _) fun _ _ => a
  cases x <;> try cases hx
  case inr.draw.refl j => exact leaves_ite a (leaves_fmap (leaves_any _) fun g _ => by dsimp only; split_ifs <;> exact a)
  case inr.start.refl j z => exact leaves_ite (leaves_fmap (leaves_any _) fun g _ => by cases g <;> cases z <;> exact a) a
  case inr.collect.refl j n =>
    refine leaves_elim a fun r => leaves_fmap (leaves_any _) fun out _ => ?_
    cases out
    · exact a
    refine ⟨a.1, ?_⟩
    have := a.2
    dsimp only [Option.elim]
    generalize h.desk.book = B at this
    induction r.2.items r.1 generalizing B with
    | nil => exact this
    | cons y l ih => exact ih _ (still_keyed Q _ _ _ this)
  case inr.commit.refl j n => exact leaves_ite (leaves_seq (leaves_any _) fun _ _ => leaves_seq (leaves_any _) fun _ _ => ⟨a.1, by
    dsimp only; split_ifs <;> exact a.2⟩) a
  case inr.«show».refl =>
    show Open (Prod.snd (ite _ _ _))
    split_ifs
    exacts [⟨a.1, still_keyed Q _ _ _ a.2⟩, a]
  case inr.late.refl z =>
    refine leaves_ite (leaves_seq (leaves_first (step_keyed Q _ _ z a.2) _ _) fun r e => ?_) a
    have : (h.desk.note (fun _ => {}) r.1.2 z r.1.1).1.book.key ≠ none := by
      rwa [show (h.desk.note (fun _ => {}) r.1.2 z r.1.1).1.book = r.1.2 by cases z <;> first | rfl | (cases r.1.1 <;> rfl)]
    dsimp only
    generalize h.desk.note (fun _ => {}) r.1.2 z r.1.1 = m at this
    obtain ⟨W, _ | ⟨j, l, cs⟩⟩ := m
    exacts [⟨a.1, this⟩, leaves_fmap (leaves_any _) fun _ _ => ⟨a.1, this⟩]
  case inr.engine z => exact leaves_fmap (leaves_any _) fun _ _ => a
theorem host_by (hx : t.By o x) (υ h) : t.host Q key (t.F.mailPorts t.C t.C') true υ (.inr x) h = turn Q (t.F.mailPorts t.C t.C') key υ x h := by
  cases x <;> first | rfl | (rcases hx with ⟨-, ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, e⟩ <;> cases e)
end Team

namespace Plan
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} (o : (z : π.Z) → π.ZV z) (Q : ℕ) (key : KeyOnly.Key) (H : Bytes → Out)
  {z z' : State T × Named T} {w : Serving D g} {N N' : π.Names} {S : Set (Serving D g)}
/-- A working key that has served. -/
def ServedAt (N : π.Names) (z : State T × Named T) (w : Serving D g) (a b : π.Held w) : Prop :=
  Team.Open a.1 ∧ ∃ V kn, Team.Served (shares key N z w) V (inner o w).1.table kn a b ∧ Knows o z w kn
def Fresh (w : Serving D g) (a b : π.Held w) : Prop := a = π.first key.pub w ∧ ∃ h, b = ({}, .first h)
theorem ServedAt.hid {a b} (h : ServedAt o key N z w a b) : { b.2 with hid := (inner o w).1.table } = b.2 := by
  obtain ⟨-, V, kn, ⟨-, -, -, so, e, -⟩, -⟩ := h; rw [e]; rfl
theorem fixed_sys (x) (s : π.Mails) : fixed o ((π.sys w x).serve (π.mails Q key H) s) =
    (fixed o (((π.at' w).stepMail Q key H (.inr x) (s w)).via (π.atOwn w))).map fun r => (r.1, update s w r.2) := by
  rw [sys, serve_call, mails, fixed_map]
theorem fixed_opening (kt : KeyTest key.2) {y} (l : π.Loads (π.forms.of key.2) N z w y) {s : π.Mails} (f : Fresh key w (π.first key.pub w) (s w))
    (ok : π.Ok C k most ε) : ∃ b, fixed o ((π.opening key z w y).serve (π.mails Q key H) s) = .pure ((), update s w b) ∧
      ServedAt o key N z w (π.first key.pub w) b := by
  obtain ⟨-, h₀, e⟩ := f
  have d : y.2.elim (fun _ => let d := (z.2.pieces (w.1.kid D g)).getD 0; π.namedBy _ d.1 fun U => d.2 ((π.at' w).lines U)) id = (data key N z w).1 ∧
      y.2.elim (fun _ => let d := (z.2.pieces (w.1.kid D g)).getD 0; π.carry key _ d.1 fun U => d.2 ((π.at' w).lines U)) 0 = (data key N z w).2 := by
    rcases y with ⟨j, d | n⟩
    · simp only [data, if_neg l.2.2.1, Sum.elim_inl, and_self]
    · simp only [data, if_pos l.2.2.1, l.2.2.2, Sum.elim_inr, Option.getD_some, id, Pi.zero_apply, and_self]
  have op : π.opening key z w y = (do
      let _ ← π.sys w (.key (fun _ => (data key N z w).1.1) fun o => o.elim (fun l j => if j = y.1 then (data key N z w).2 l.2 else 0) fun _ => (data key N z w).1.2)
      let k : (π.at' w).G.Answers ← gather (Classical.arbitrary _) (fun u => (fun v => (π.split w (.engine u) v.2).1) <$> π.midPos (π.cell z w (.engine u))) univ.toList
      π.sys w (.fix k.table)) := by rw [← d.1, ← d.2]; rfl
  let kt' := Answers.table fun u => listed o z w (.engine u)
  let s₁ := (π.at' w).keyed key (data key N z w).1 (data key N z w).2 (inner o w).1.table
  refine ⟨({ s₁.1 with fixed := True }, { s₁.2 with known := some fun _ => { kt' with
    src := fun rid => MoulinTables.Run.Frame.withRounds (kt'.src rid) fun U => (inner o w).2 (rid, U) } }), ?_, ⟨trivial, nofun⟩,
    fun l => MoulinTables.Run.Frame.coefficient key l.2 + (π.at' w).high (data key N z w).2 l, _, ?_, knows_first o ok z w⟩
  · rw [op, serve_seq, fixed_bind, fixed_sys, fixed_mail, e]
    erw [Team.law_key _ Q key H _ _ kt]
    rw [PMF.pure_map, PMF.pure_map, PMF.pure_bind, serve_seq, fixed_bind, fixed_serve', law_all _ (v := fun u => listed o z w (.engine u)) fun _ => by
      rw [lawWith_map, midPos, lawWith_call]; exact PMF.pure_map .., PMF.pure_bind, fixed_sys, fixed_mail]
    simp only [update_self, update_idem]
    erw [Team.law_fix]
    rw [PMF.pure_map, PMF.pure_map]
  · exact ⟨rfl, ⟨nofun, nofun, nofun⟩, rfl, _, rfl, fun _ _ _ => rfl⟩
theorem ServedAt.next (hH : Injective D.H) (ok : π.Ok C k most ε) {a b} (h : ServedAt o key N z w a b) (r : Reach D C z.1) (p : π.Opened N z w) (n : Next D C z z')
    (s : Stands N N') : ServedAt o key N' z' w a b := by
  obtain ⟨c, V, kn, d, e⟩ := h
  exact ⟨c, V, kn, by rwa [shares, data_next key p n s], e.next o ok r p n hH⟩
theorem move_served (hH : Injective D.H) (ok : π.Ok C k most ε) (r : Reach D C z.1) (hw : w ∈ S) {x} (y : Option (π.Loaded w)) (hx : (π.at' w).By (y.map (·.1)) x)
    (l : ∀ b ∈ y, π.Loads (π.forms.of key.2) N z w b) {a} {s : π.Mails} (h : ServedAt o key N z w a (s w)) (κ) :
    Coupled (fun p p' => p.1.1 = p'.1 ∧ p.2 = (z, κ) ∧ ∃ b, p'.2 = update s w b ∧ ServedAt o key N z w p.1.2 b) 1 0
      (lawWith (lowAt C o H z S) (π.move Q key ⟨⟨w, x⟩, y⟩ a) (z, κ)) (fixed o ((π.sys w x).serve (π.mails Q key H) s)) := by
  have J := (ok.teams w).1
  have mem (b) (hb : b ∈ y) : b.1 ∉ (π.at' w).C ∧ b.1.val + 1 ∈ w.1.L := by
    obtain ⟨sx, adm⟩ := (l b hb).1
    have := mem_sdiff.1 (admits_of hH r w adm).2.2.2.1
    exact ⟨fun c => this.2 (mem_inter.1 (((ok.teams w).2.2.2.2.2.2.2.1 _).1 c)).1, this.1⟩
  have fm : y.map (formed key w) = (y.map (·.1)).map fun j => (j, shares key N z w j) := by
    cases y
    exacts [rfl, congrArg some (formed_eq key ok (l _ rfl))]
  rw [law_move o Q key H hH ok r y hx (fun b hb => ⟨hw, (l b hb).1, (l b hb).2.1⟩), fixed_sys, fixed_mail, h.hid, Team.host_by Q key hx, PMF.map_comp, fm]
  obtain ⟨op, V, kn, d, e⟩ := h
  refine Coupled.map ((Mail.coupled_support (Team.turn_served Q key H (tables o w)
    (shaped_of_ok (MoulinTables.Run.programGood _ _ _ _ _ J.frame J.rules).1) (hashes o w) hx d _ ?_ ?_ _)
      (lawWith_leaves (Team.turn_open Q key hx ?_) _)).mono (fun p p' c => ⟨c.1.1, rfl, _, rfl, c.2, V, kn, c.1.2, e⟩) le_rfl le_rfl)
  · intro j hj P u hu
    obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.1 hj
    exact e P _ u (mem b rfl).1 (mem b rfl).2 hu
  · intro j hj lb i hi ne
    obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.1 hj
    exact pads_eq o (mem b rfl).1 (mem b rfl).2 lb i hi ne
  · cases y <;> exact op
end Plan

end KeyMoves.OnEngine
