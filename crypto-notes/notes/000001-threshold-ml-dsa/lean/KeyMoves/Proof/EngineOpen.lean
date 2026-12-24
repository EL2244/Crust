import KeyMoves.Proof.EngineMove
import KeyMoves.Proof.EngineShares
import MoulinTables.Proof.Engine.SimSmall

/-! # A working key serves for the first time -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical SeedEngine.Keyed.Proof
open SeedEngine.Setting (Has hiddenKeys asks give engine Answers Quiet)
open MoulinTables (KeyTest)
open MoulinTables.Run (exactDraws Frame)
open MoulinTables.Run.Frame (turn port coefficient withRounds)

namespace Team
variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) (H : Bytes → Out) (ot : (z : MoulinTables.Wire.Table t.F.R) → z.Val) (g : (z : t.G.Hash) → SeedEngine.Setting.Hash.Ans _ z)
def high (c : Frame.Entry → ℤ) (l : t.F.R.Slot × Frame.Entry) : t.F.words.R := 2 ^ l.2.elim (fun _ => 17) (fun _ => 16) * (c l.2 : t.F.words.R)
/-- The points on the key with the upper digits `c`. -/
def lifted (n : t.Named) (c : Frame.Entry → ℤ) (j : t.p.Party) : t.Share :=
  { t.filled key n j with ring := fun l => (t.filled key n j).ring l + t.F.words.pts.fill (t.F.words.slot l.1) t.C'.1 (t.high c l) 0 j }
theorem lifted_zero (n j) : t.lifted key n 0 j = t.filled key n j := by
  simp [lifted, high, SeedEngine.Points.fill]
theorem law_stores (pads) (v : t.F.R.Slot × Frame.Entry → t.F.words.R) (y : t.F.R.Slot × Frame.Entry → t.p.Party → t.F.words.R) (l : List (t.F.R.Slot × Frame.Entry)) (e : t.G.Real) :
    lawWith (under' H ot (fun c e => fixed g (engine t.X.profile c e)) pads) (l.forM fun i => port ((t.F.mailPorts t.C t.C').store i (v i) (y i))) e =
      .pure ((), { e with store := l.foldl (fun s i => s.put (.ring 16) i (v i) (y i)) e.store }) := by
  induction l generalizing e with
  | nil => rfl
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, lawWith_seq, ← List.forM_eq_forM]
    exact (congrArg (PMF.bind · _) (lawWith_call ..)).trans ((PMF.pure_bind ..).trans (ih _))
/-- The memory after the call for the key. -/
def keyed (n : t.Named) (c : Frame.Entry → ℤ) (hid : t.G.Table) : t.F.Home × t.G.Real :=
  (t.norm (t.lifted key n c) { desk := { book := { key := some key.pub, keyed := True, made := Set.univ } } },
    { SeedEngine.Setting.Real.first hid with store := whole (fun l => coefficient key l.2 + t.high c l) (t.lifted key n c) })
theorem law_key (k : KeyTest key.2) (pads υ) (n : t.Named) (c : Frame.Entry → ℤ) (j hid) :
    lawWith (under' H ot (fun c e => fixed g (engine t.X.profile c e)) pads) (t.host Q key (t.F.mailPorts t.C t.C') true υ
      (.inr (.key (fun _ => n.1) fun o => o.elim (fun l i => if i = j then c l.2 else 0) fun _ => n.2)) {}) (.first hid) =
      .pure ((some key.pub, (t.keyed key n c hid).1), (t.keyed key n c hid).2) := by
  simp only [host, turn, if_true, if_pos k, if_false, raise, upper_eq, Option.elim_some, Option.isSome_some, lawWith_seq]
  erw [law_stores]
  rw [PMF.pure_bind, lawWith_pure]
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  have := @MoulinTables.Run.Over.Quiet.fold_put exactDraws _ t.F t.C t.C' (fun l => coefficient key l.2 + t.high c l)
    (fun i => add_mem (intCast_mem _ _) (mul_mem (pow_mem (ofNat_mem _ 2) _) (intCast_mem _ _))) n.2 _ (nodup_toList univ) (fun _ _ => none) fun _ _ => rfl
  have add (i : t.F.R.Slot × Frame.Entry) : t.F.words.pts.fill (t.F.words.slot i.1) t.C'.1 (coefficient key i.2 + t.high c i) (n.2 i) = fun j =>
      t.F.words.pts.fill (t.F.words.slot i.1) t.C'.1 (coefficient key i.2) (n.2 i) j + t.F.words.pts.fill (t.F.words.slot i.1) t.C'.1 (t.high c i) 0 j :=
    funext (fill_add _ _ _ _ _)
  simp only [add] at this
  refine congrArg (fun st => { SeedEngine.Setting.Real.first hid with store := st }) (this.trans (funext fun s => funext fun i => ?_))
  cases s
  case ring m =>
    by_cases h : m = 16
    · subst h; simp [whole, lifted, filled]
    · rw [update_of_ne (by simpa using h), whole, if_neg h]
  all_goals exact i.elim
theorem law_fix (pads υ) (n c hid) (k : t.G.Table) :
    lawWith (under' H ot (fun c e => fixed g (engine t.X.profile c e)) pads) (t.host Q key (t.F.mailPorts t.C t.C') true υ (.inr (.fix k)) (t.keyed key n c hid).1)
      (t.keyed key n c hid).2 = .pure (((), { (t.keyed key n c hid).1 with fixed := True }),
        { (t.keyed key n c hid).2 with known := some fun _ => { k with src := fun rid => withRounds (k.src rid) (υ rid) } }) := by
  simp only [host, turn, show ¬ (t.keyed key n c hid).1.fixed from id, if_false, lawWith_map]
  exact (congrArg (PMF.map _) (lawWith_call ..)).trans (PMF.pure_map ..)
end Team

namespace Plan
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} (o : (z : π.Z) → π.ZV z) (key : KeyOnly.Key)
  {z z' : State T × Named T} {w : Serving D g} {N N' : π.Names}
/-- The named points and the upper digits of a working key. -/
def data (N : π.Names) (z : State T × Named T) (w : Serving D g) : (π.at' w).Named × (Frame.Entry → ℤ) :=
  let d := (z.2.pieces (w.1.kid D g)).getD 0
  if w.1.origin = .first then ((N w).getD ({}, 0), 0) else (π.namedBy _ d.1 fun U => d.2 ((π.at' w).lines U), π.carry key _ d.1 fun U => d.2 ((π.at' w).lines U))
def shares (N : π.Names) (z : State T × Named T) (w : Serving D g) := (π.at' w).lifted key (data key N z w).1 (data key N z w).2
theorem data_next (h : π.Opened N z w) (n : Next D C z z') (s : Stands N N') : data key N' z' w = data key N z w := by
  have := h.2.2
  unfold data
  split_ifs at this ⊢
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this; rw [s _ _ e, e]
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this; rw [n.pieces _ _ e, e]
theorem formed_eq (ok : π.Ok C k most ε) {y} (l : π.Loads (π.forms.of key.2) N z w y) : formed key w y = (y.1, shares key N z w y.1) := by
  rcases y with ⟨j, d | n⟩
  · obtain ⟨-, -, ne, pc, e, f⟩ := l
    obtain ⟨a, b, c⟩ := share_true π _ key d.1 (fun U => pc ((π.at' w).lines U)) (ok.teams w).1 d.2 j f
    simp only [formed, shares, data, if_neg ne, e, Option.getD_some, Sum.elim_inl, Team.lifted, ← a, ← b]
    exact congrArg (fun r => (j, (⟨r, _, _⟩ : (π.at' w).Share))) (funext c)
  · simp only [formed, shares, data, if_pos l.2.2.1, l.2.2.2, Option.getD_some, Sum.elim_inr, Team.lifted_zero]
/-- The tables of the system give each honest member the streams that it reads. -/
def Knows (z : State T × Named T) (w : Serving D g) (k : (π.at' w).G.Program → (π.at' w).G.Table) : Prop :=
  ∀ P j u, j ∉ (π.at' w).C → j.val + 1 ∈ w.1.L → Has j u.key → entries ((inner o w).1.table.mix (k P)) u = streams o z w j u
variable (hH : Injective D.H) (ok : π.Ok C k most ε)
include ok
theorem fetched_next (r : Reach D C z.1) (h : π.Opened N z w) (n : Next D C z z') {j} (hj : j ∉ (π.at' w).C) (hL : j.val + 1 ∈ w.1.L) (hH : Injective D.H) (m) :
    fetched o z' w j m = fetched o z w j m := by
  unfold fetched
  split_ifs with c
  · rfl
  have i := not_not.1 (not_or.1 c).2
  unfold listed cell
  rcases e : m.key with U | a | B <;> rw [e] at i
  · obtain ⟨σ, s⟩ := Option.isSome_iff_exists.1 h.1
    simp only [s, n.seeds _ _ s]
  · obtain ⟨l, rfl, -⟩ := i
    dsimp only
    split_ifs with d
    · obtain ⟨p₁, p₂, p₃⟩ := d.choose_spec
      obtain ⟨x, s⟩ := Option.isSome_iff_exists.1 (accepted_of hH r w h.2.1 (j := j.val + 1)
        (mem_sdiff.2 ⟨hL, fun b => hj (((ok.teams w).2.2.2.2.2.2.2.1 j).2 (mem_inter.2 ⟨b, hL⟩))⟩))
      rcases Sym2.eq_iff.1 p₁ with ⟨q, -⟩ | ⟨q, -⟩
      · rw [← q, s, n.earlier.accepted _ _ _ s]
      · exact (hj (q ▸ p₃)).elim
    · rfl
theorem Knows.next {kn} (a : Knows o z w kn) (r : Reach D C z.1) (h : π.Opened N z w) (n : Next D C z z') (hH : Injective D.H) : Knows o z' w kn :=
  fun P j u hj hL hu => (a P j u hj hL hu).trans (by cases u <;> simp only [streams, fetched_next o ok r h n hj hL hH])
theorem knows_first (z : State T × Named T) (w : Serving D g) : let kt := Answers.table fun u => listed o z w (.engine u)
    Knows o z w fun _ => { kt with src := fun rid => withRounds (kt.src rid) fun U => (inner o w).2 (rid, U) } := by
  intro kt P j u hj hL hu
  have pair {a} (e : u.key = .inr (.inl a)) : fetched o z w j (.engine u) = if Veiled u.key then drawn o w (.engine u) else listed o z w (.engine u) := by
    rw [e] at hu
    obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.1 hu.1
    have ne : l ≠ j := fun c => hu.2 (by simp [c])
    have ins : Inside w j (Team.Mark.engine u).key ↔ l.val + 1 ∈ w.1.L := by
      rw [show (Team.Mark.engine u).key = _ from e]
      exact ⟨fun ⟨i, a, _, b⟩ => Sym2.congr_right.1 a ▸ b, fun b => ⟨l, rfl, ne, b⟩⟩
    refine if_congr ?_ rfl rfl
    rw [ins, veiled_iff (e ▸ hu)]
    refine ⟨fun c => c.elim (·.1) fun c => ?_, fun c => (Classical.em _).imp (fun b => ⟨c, fun a d i hi => ?_⟩) id⟩
    · simp only [e, hiddenKeys, mem_filter, mem_univ, true_and]
      refine ⟨fun i hi => ?_, hu.2⟩
      rcases Sym2.mem_iff.1 hi with rfl | rfl
      exacts [hj, fun b => c (mem_inter.1 (((ok.teams w).2.2.2.2.2.2.2.1 _).1 b)).2]
    · cases e.symm.trans d
      rcases Sym2.mem_iff.1 hi with rfl | rfl
      exacts [hL, b]
  rw [entries_mix, entries_table]
  cases u
  case seed rid U =>
    have rd : fetched o z w j (.round rid U) = drawn o w (.round rid U) := if_pos (.inl trivial)
    by_cases c : U = (π.at' w).C'
    · have : fetched o z w j (.engine (.seed rid U)) = drawn o w _ := if_pos (.inl ⟨by simp [hiddenKeys, SeedEngine.Setting.Use.key, c], nofun⟩)
      rw [if_pos (show Veiled (SeedEngine.Setting.Use.seed rid U).key from c)]
      simp only [streams, rd, this, inner, Team.turned, if_pos c]
    · have : fetched o z w j (.engine (.seed rid U)) = listed o z w _ :=
        if_neg (not_or.2 ⟨fun d => c (by simpa [hiddenKeys, SeedEngine.Setting.Use.key] using d.1), not_not.2 hu⟩)
      rw [if_neg (show ¬ Veiled (SeedEngine.Setting.Use.seed rid U).key from c)]
      simp only [streams, rd, this, inner, Team.turned, if_neg c, entries, withRounds]; rfl
  case cover r d B => exact absurd hu.2 (by rw [show (π.at' w).G.family = ∅ from (ok.teams w).2.2.2.2.1]; simp)
  all_goals exact (pair rfl).symm
omit ok in
theorem pads_eq {j} (hj : j ∉ (π.at' w).C) (hL : j.val + 1 ∈ w.1.L) (l i) (hi : i ∉ (π.at' w).C) (ne : i ≠ j) : pads o z w j l s(j, i) = drawn o w (.pad l s(j, i)) := by
  rw [pads, dif_pos (Sym2.mem_mk_left j i), Sym2.congr_right.1 (Sym2.other_spec (Sym2.mem_mk_left j i)), fetched, if_pos]
  refine (Classical.em (i.val + 1 ∈ w.1.L)).imp (fun b => ⟨by simpa using ne.symm, fun a ha => ?_⟩) fun b ⟨a, e, _, c⟩ => b (Sym2.congr_right.1 e ▸ c)
  rcases Sym2.mem_iff.1 ha with rfl | rfl
  exacts [⟨hj, hL⟩, ⟨hi, b⟩]
end Plan

end KeyMoves.OnEngine
