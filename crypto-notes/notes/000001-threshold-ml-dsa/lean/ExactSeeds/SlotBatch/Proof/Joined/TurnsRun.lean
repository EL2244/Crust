import ExactSeeds.SlotBatch.Proof.Joined.TurnsClerk
import ExactSeeds.SlotBatch.Proof.Joined.BesideRun
import ExactSeeds.SlotBatch.Proof.Joined.PointsResponse
import ExactSeeds.Joined.Proof.PointsResponse
/-! # If their attempts give output, the runs in turn give the first output that the values fix -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Turns
open Classical Finset Function Common Setup TheRun Aside
open SlotRuns (Engine)
open SlotRuns.Proof (signedOnly)
open ExactSeeds.Proof.Runs (challenges_fixed)
open ExactSeeds.Joined.Proof.Turns (outputs)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng t k' : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {points : G.H → G.Wires}
  {x : (J a.2).Session} {g : (J a.2).E.Dg} {u : Left J h a} {v : Right J h a} {pl : ℕ → G.Plan}

theorem inside {n m i : ℕ} (l : n < t) (hi : i ∈ List.range m) : n * m + i < t * m := by
  have := List.mem_range.1 hi
  have : (n + 1) * m ≤ t * m := Nat.mul_le_mul_right m l
  rw [Nat.succ_mul] at this
  omega
theorem apart_blocks {i n m : ℕ} (l : i < n) : ∀ y ∈ (List.range m).map fun j => ((0, n * m + j) : Name),
    y ∉ (List.range m).map fun j => ((0, i * m + j) : Name) := fun y hy hz => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  obtain ⟨j', hj', e⟩ := List.mem_map.1 hz
  have := inside l hj'
  have := (Prod.mk.inj e).2
  omega
theorem asks_turn (F : x.Turns k na ng t pl) {n : ℕ} (l : n < t) :
    Asks k (t * na) x (x.turn na ng n).attempts (x.turn na ng n).gates (pl n) := by
  have z := F.sizes
  have len : x.y.r.attempts.length = k := by simp [F.attempts.1]
  have nodup (m : ℕ) : ((List.range m).map fun j => ((0, n * m + j) : Name)).Nodup :=
    List.nodup_range.map fun _ _ e => Nat.add_left_cancel (Prod.mk.inj e).2
  refine ⟨F.toLays, ⟨by simpa [Session.turn] using z.1.1.ne', nodup _, by simpa [Session.turn] using z.1.2.2, fun y hy => ?_⟩,
    ⟨by simpa [Session.turn] using z.2.1.1.ne', nodup _, by simpa [Session.turn] using z.2.1.2.2, fun y hy => ?_⟩, F.held n l⟩ <;>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy <;> have := inside l hi
  exacts [⟨_, this, by omega, by omega, rfl⟩, ⟨_, by omega, by omega, rfl⟩]
/-- Requests of the session with one name are equal. -/
theorem turn_inj (F : x.Turns k na ng t pl) {ρ : Rule} {m : G.Mem ρ} {i n : ℕ} (li : i < t) (ln : n < t) {l l'}
    (e : m.naming (x.turn na ng i) l = m.naming (x.turn na ng n) l') : i = n := by
  obtain ⟨⟨pos, -⟩, -, -, small, -⟩ := F.sizes
  have zero : 0 ∈ List.range na := List.mem_range.2 pos
  have := congrArg (fun r : G.Named => r.attempts[0]?.map (·.2.val)) e
  simp only [Engine.Mem.naming, Session.turn, List.map_map, List.getElem?_map, List.getElem?_range pos, Option.map_some, comp_def,
    Engine.Mem.tag, Option.some.injEq] at this
  rw [ZMod.val_natCast_of_lt ((inside li zero).trans_le small), ZMod.val_natCast_of_lt ((inside ln zero).trans_le small)] at this
  exact Nat.eq_of_mul_eq_mul_right pos this
/-- At the end, the marks of the game on the engine are those of the ideal game. -/
theorem result_eq (RT : ResponseTrue) (S : Set J C a k') (F : x.Turns k na ng t pl) (R : Rel H C s u v) (some : (x.O \ C).Nonempty)
    (short : ∀ j, (v.1.books j).length ≤ 1 ∧ v.1.number j 0 = 0) {st : Protocol.State Γ.N (Held (rule J h))} {o}
    (done : Done (trial J h H E cap a s hid known points S.runs) (x.turn na ng) t x.msg x.O st o v.2.1.2) :
    result H C a s o u.1 = signedOnly x.msg o := by
  have fixed j (w) (hw : w ∈ (u.1.party j).mind.runs) : onRun (v.1.number j) w.req = w.req := onRun_zero (short j).2 fun y hy =>
    ((R.party j).minds.inside.2.2 w hw y hy).trans_le ((R.party j).books.length_eq.trans_le (short j).1)
  have which j (w) (hw : w ∈ (u.1.party j).mind.runs) :=
    done.runs j w ((R.party j).minds.runs ▸ List.mem_map.2 ⟨w, hw, by rw [fixed j w hw]⟩)
  have naming j (w) (hw : w ∈ (u.1.party j).mind.runs) (l) : (u.1.party j).mem.naming w.req l = v.2.1.1.naming w.req l := by
    obtain ⟨h1, h2, -⟩ := (R.party j).usable.runs w hw
    rw [← naming_true R.tidy R.desks (R.party j) h1 h2, fixed j w hw]
  have one {j y n p} (l : n < t) (c : u.1.Ran j (v.2.1.1.naming (x.turn na ng n) p) y) : y = x.turn na ng n := by
    obtain ⟨⟨w, hw, rfl⟩, e⟩ := c
    obtain ⟨i, li, q, -⟩ := which j w hw
    rw [naming j w hw, q] at e
    rw [q, turn_inj F li l e]
  refine Prod.ext rfl (Prod.ext (Set.ext fun y => ⟨fun c => (done.given y).1 ?_, fun c => R.given y ((done.given y).2 c)⟩)
    (Set.ext fun m => ⟨fun c => ?_, fun c => R.signed m (c ▸ done.signed.2)⟩))
  · obtain ⟨i, -, w, hw, c, b, xs, sl, msg, ch, rel, all, sig⟩ := c
    obtain ⟨n, l, req, marks⟩ := which i w hw
    rw [naming i w hw] at all
    rw [req] at msg ch rel all sig
    obtain rfl : (scene J h H C cap a s).chal (x.turn na ng n) w.view = c :=
      Prog.ret.inj ((challenges_fixed (E := scene J h H C cap a s) _ w.view).symm.trans ch)
    obtain ⟨_, _, _, _, _, _, _, -, -, -, lt, -⟩ := ExactSeeds.Proof.step_tail_release rel
    obtain ⟨started, given⟩ := marks b rel
    obtain ⟨j₀, h₀⟩ := some
    obtain ⟨ran, held⟩ := all j₀ h₀
    obtain ⟨⟨w₀, hw₀, e₀⟩, -⟩ := id ran
    have z₀ : onRun (v.1.number j₀) w₀.req = x.turn na ng n := (fixed j₀ w₀ hw₀).trans (e₀.trans (one l ran))
    have := (RT Γ G J h H E C cap a s hid k' S u v R).2 j₀ sl b ((scene J h H C cap a s).chal (x.turn na ng n) w.view b).2 w₀ hw₀
      (e₀ ▸ held)
    rw [z₀] at this
    obtain ⟨xs', all', sum⟩ := this lt started
    have same : y = (x.msg, (scene J h H C cap a s).sigAt (x.turn na ng n) st.values w.view b) := ?_
    · exact same ▸ given
    refine Prod.ext msg.symm (sig.trans (congrArg _ (funext fun p => ?_)))
    refine (sum_congr rfl fun _ _ => sum_congr rfl fun j hj => ?_).trans ((sum p).trans (by rw [done.values]; rfl))
    rw [one l (all j hj).1, one l (all' j hj).1]
  · obtain ⟨r, rfl, sub, card, all, -⟩ := c
    obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.exists_honest (SlotRuns.Proof.card_le S.runs)
      (show Γ.f < #r.S by have := S.runs.profile.approvers; omega)
    obtain ⟨z, ⟨w, hw, rfl⟩, e⟩ := all j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
    obtain ⟨i, -, q, -⟩ := which j w hw
    exact (congrArg (·.msg) e).symm.trans (congrArg (·.msg) q)

variable (G) in
/-- The price of `t` runs on `m` attempts each. -/
def tolls (t m : ℕ) : ℝ≥0∞ := t * ((7 + m * (G.levels (m == 1) + 7) : ℕ) *
  (15 / (Fintype.card (G.K .two) : ℝ≥0∞) + 15 / (Fintype.card (G.K .short) : ℝ≥0∞)))
theorem turns_good (h₁ : Steps) (h₂ : Stays) (RT : ResponseTrue) (PT : PointsTrue) (S : Set J C a k') (F : x.Turns k na ng t pl)
    {lead book} (R : Rel H C s u v) (P : Aside.Prepared C x u.1) (tape : u.2.1 = fun _ => none) (pass : Aside.Passed C x book u.1)
    (good : AllGive (t * na) u.1) (D : Drawn J h H C cap s x v.2.1.2) :
    mean (lawWith (left J h H C a s hid) (x.turns H C (a, image a.2 s) na ng pl book (last lead book) t 0) u) (fun r => ind
      (¬ Bad C cap r.2 ∧ result H C a s r.1 r.2.1 ≠
        signedOnly x.msg (outputs (scene J h H C cap a s) (x.turn na ng) v.2.1.2.values t 0))) ≤ tolls G t na := by
  obtain ⟨rid, g, mine, p, even⟩ := pass
  obtain ⟨c, ⟨m, st⟩, T, ⟨⟩⟩ := v
  have Z := single S.runs F.toLays R P p D
  have lst : last lead book = (J a.2).digest g := by
    obtain ⟨-, o, ho, rfl⟩ := mine lead
    rw [last, Option.mem_def.1 ho]; rfl
  rw [lst]
  let Y := trial J h H (fun _ => a.2) cap a s hid (streamsOf g m) m.named S.runs
  let Post (o : Option Sig) (z : Y.St) : Prop := o = outputs Y.scene (x.turn na ng) st.values t 0 ∧ Done Y (x.turn na ng) t x.msg x.O st o z
  have couple := coupled_until (fun c u v r b => (h₁ Γ G J h H (fun _ => a.2) C cap a s hid k' S c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H (fun _ => a.2) C cap a s hid k' S)
    (x.turns H C (a, image a.2 s) na ng pl book ((J a.2).digest g) t 0) R
  refine (couple _ (fun r => ind (¬ (r.2.1 = c ∧ Post r.1 r.2.2.1.2))) (fun _ => ind_le_one _) fun r r' rel =>
    ind_mono fun no yes => ?_).trans ?_
  · obtain ⟨e, R'⟩ := rel.resolve_left no.1
    obtain ⟨ec, out, done⟩ := yes
    exact no.2 (e ▸ (result_eq RT S F R' (card_pos.1 ((Nat.zero_le _).trans_lt (honest_online S.runs F.toLays)))
      (ec ▸ Z.short) done).trans (congrArg _ out))
  rw [one_mul, add_zero]
  refine (mean_lawWith_serve (below J h H (fun _ => a.2) C cap a s hid) (clerk (.plain H fun _ => a.2)) _ c ((m, st), T, ())
    fun r => ind (¬ (r.1.2 = c ∧ Post r.1.1 r.2.1.2))).symm.le.trans ?_
  have z := F.sizes
  let X : SlotRuns.Proof.Setup := ⟨H, Γ, G, rule J h, C, 0, k', a, s, S.runs⟩
  have speak : Speaks H C (streamsOf g m) m.named x book (a, image a.2 s) fun w => ∃ n < t, ∃ y,
      Keeping (X := X) (m.first (x.turn na ng n) (pl n) y) w :=
    ⟨fun _ e y ⟨n, l, w, K⟩ => ⟨n, l, w, K.next e y⟩, fun w ⟨n, l, K⟩ => (speaks PT S (asks_turn F l) R P good Z p mine even).same w K⟩
  rw [serve_turns (hid := hid) (cap := cap) S.runs _ speak Z.tag (fun i => by rw [Z.reqs R]; rfl)
    (fun n l y => ⟨n, l, y, keeping_first (X := X) ..⟩) (R.desks.known.2.2 x.streams (R.known.trans (by rw [P.known]; rfl))).2.2.1.symm
    (fun n l j hj => ⟨Z.own (asks_turn F l) hj, (Z.short j).2,
      (admits_local (R.party j) ..).2 (admitted (asks_turn F l) R P p good hj)⟩) t 0 (zero_add t), mean_lawWith_map, mean_below (known := streamsOf g m) (points := m.named) S.runs]
  simp only [true_and]
  refine (likely_turns (Y := Y) (r := x.turn na ng) ⟨fun n l => Z.ready S.runs (asks_turn F l) R P p good D,
    fun n l => Z.within S.runs (asks_turn F l) R D, fun _ => ⟨rfl, rfl, rfl⟩, fun i n l => ⟨apart_blocks l, apart_blocks l⟩, fun o fine no => ?_⟩
    (fun n => le_of_eq ?_) t 0 _ (zero_add t) z.2.2.1 ⟨Z.agree S.runs R, fun j _ => ⟨by rw [(no_runs R P j).2]; rfl,
      by rw [(no_runs R P j).1]; rfl⟩, fun _ _ _ _ e => ?_, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨fun _ _ => id, fun _ _ => id, rfl⟩,
      fun y hy => ?_, ⟨fun y hy => ?_, .inr ⟨rfl, D.rest.2.1⟩⟩, fun j w hw => ?_⟩).mean_le
  · obtain ⟨j, hj, e⟩ := no
    obtain ⟨y, e'⟩ | ⟨y, e'⟩ := fine j hj <;> rw [e'] at e <;> cases e
  · simp only [SlotRuns.Proof.Trial.toll, SlotRuns.Proof.Trial.price, Session.turn, List.length_map, List.length_range]; rfl
  · rw [show T = _ from R.tape.trans tape] at e; cases e
  · rw [D.rest.2.2.2] at hy; cases hy
  · rw [D.rest.2.2.1] at hy; cases hy
  · rw [(no_runs R P j).1] at hw; cases hw
end ExactSeeds.SlotBatch.Joined.Proof.Turns
