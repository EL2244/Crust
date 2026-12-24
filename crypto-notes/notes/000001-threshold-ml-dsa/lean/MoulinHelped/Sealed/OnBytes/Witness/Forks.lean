import MoulinHelped.Sealed.OnBytes.Witness.Met
import MoulinHelped.Sealed.OnBytes.Witness.Control
import MoulinHelped.Proof.BytePack
/-! # A copy of the one honest signer breaks the budget, and a copy of the helper does not -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Fork
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Fast.Witness (sizeD)
open MoulinHelped.Sessions (types)
variable {G : Setup} {N : Setting G Unit} {α β : Type} (o : (z : Octet G) → Octet.Ans G z)

theorem eval_mem {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (p : Prog Z W α) : Hop.eval g p ∈ (fixed g p).support := by
  induction p with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw q k ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, q.support_nonempty.some_mem, ih _⟩
  | ask z k ih => exact ih _
theorem eval_of {Z : Type} {W : Z → Type} {g : (z : Z) → W z} {p : Prog Z W α} {a} (h : fixed g p = .pure a) : Hop.eval g p = a :=
  (PMF.mem_support_pure_iff ..).1 (h ▸ eval_mem g p)
abbrev game (N : Setting G Unit) : Model (onBytes N) := .static fun c => c.T - 1
theorem eval_link (bad i) (p : Prog (Octet G) (Octet.Ans G) α) (z : (onBytes N).Shared) :
    Hop.eval o ((onOracles p).serve ((onBytes N).link bad i) z) = (Hop.eval o p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
/-- The answers to machine i. -/
def asks (N : Setting G Unit) (s : Store G) (i : Party G) (w : Want G) : w.Ans := Hop.eval (fun z => Hop.eval o (N.oracle z)) (Want.real i s.2.1 s.2.2 w)
def stepAt (N : Setting G Unit) (s : Store G) (d : Desk G Unit) (i : Party G) (x : Bid) : Said G × Desk G Unit :=
  Hop.eval (asks o N s i) (d.step i N.form s.1 (.inr (Hop.eval o (N.order (s.1.map (·.2.1)) x))))
def after (i : Party G) (c : Config (onBytes N)) (x : Bid) : Config (onBytes N) := let y := stepAt o N (c.state i).1 (c.state i).2 i x
  ⟨c.log.add (.step i 0 (.inr x) y.1 []), update c.state i ((c.state i).1, y.2), ()⟩
theorem told {c : Config (onBytes N)} {i} (h : ¬ c.log.Corrupt i) (x : Bid) :
    Hop.eval o ((game N).answer (.step i 0 (.inr x)) c) = (some ((stepAt o N (c.state i).1 (c.state i).2 i x).1, []), after o i c x) := by
  rw [Model.answer, if_pos ⟨h, trivial, nofun⟩, eval_bind, eval_bind, eval_link, eval_bind, eval_map, eval_via, eval_via]
  dsimp only [eval_pure, stepAt, after, asks]; congr! <;> exact eval_map ..
theorem ran {i} (l : List Bid) : ∀ c : Config (onBytes N), ¬ c.log.Corrupt i →
    Hop.eval o ((l.forM fun x => (.ask (.step i 0 (.inr x)) fun _ => .ret () : Prog (Threshold.Move (onBytes N)) Threshold.Move.Reply Unit)).serve (game N).answer c) =
      ((), l.foldl (after o i) c) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro c h
    refine (eval_bind ..).trans ?_
    rw [told o h]
    exact ih _ fun u => h (by simpa [after, Log.Corrupt, Log.add] using u)

theorem inner_batch (w : (x : Want G) → x.Ans) (D : Form G Unit) {a : Proc G} {i l} (ad : Admits i l a.t) (new : a.memory = {}) (th) :
    (Hop.eval w (a.inner i D l 0 th th 0 (.inl (.other (.task a.t))))).2.batch.isSome := by
  have same : (Hop.eval w (a.inner i D l 0 th th 0 (.inl (.other (.task a.t))))).2 =
      (Hop.eval w ((Sessions.step D.level i l 0 a.memory 0 (.inl (.other (.task a.t) : Command (types G Unit)))).via (needs i D a.rid th (faceOf a.memory 0)))).2 := by
    unfold Proc.inner
    rw [eval_bind]
    generalize Hop.eval w (Prog.via _ _) = y
    dsimp only; split
    · split <;> rw [eval_bind] <;> rfl
    · rfl
  rw [same, eval_via, new]
  show (Hop.eval _ (Sessions.begin a.t i l {})).2.batch.isSome
  unfold Sessions.begin
  rw [if_pos ⟨rfl, ad⟩, eval_bind, eval_bind, eval_pure]; rfl
/-- A fresh process that passes the tests of round 1 takes a step under its identifier. -/
theorem begins (w : (x : Want G) → x.Ans) (D : Form G Unit) {a : Proc G} {i l} (ad : Admits i l a.t) (new : a.memory = {}) (u : Party G → Dig) (list : Listing G)
    (h : list i = w (.hash (.part 0 0 ⟨none, none, i, []⟩))) (n : u i = a.nonce) :
    ∃ v b, Hop.eval w (a.begin i D l u list) = some (v, b) ∧ b.t = a.t ∧ b.depth ≠ 0 := by
  unfold Proc.begin
  rw [eval_bind, if_neg (by rw [not_or, not_not, not_not]; exact ⟨h, n⟩)]
  rw [eval_bind, eval_bind]
  generalize Hop.eval w (want (.hash (.rid ..))) = rid
  generalize Hop.eval w (want (.hash (.view ..))) = th
  have := inner_batch w D (a := { a with rid := rid, first := th, th := th }) ad new th
  dsimp only at this ⊢
  rw [eval_bind, eval_bind, eval_bind, eval_bind, eval_pure]
  exact ⟨_, _, rfl, rfl, by rw [Proc.depth, if_pos this]; omega⟩
def zeros (n : ℕ) : Bytes := List.replicate n 0
theorem nonces_read (N : Setting duoL Unit) (key : KeyInfo) : N.wire.nonces (.batch (duoL.members 0) key sizeD) (zeros 192) = some 0 := by
  have l : (Task.batch (duoL.members 0) key sizeD : Task duoL).partyList ++ (Task.batch (duoL.members 0) key sizeD : Task duoL).receiverList = List.finRange 3 := by
    simp only [Task.partyList, Task.receiverList, Task.parties, Task.receivers, duoL_on0, sort_empty, List.append_nil]; exact Fin.sort_univ 3
  have c : cutBy [([], 64), ([], 64), ([], 64)] (zeros 192) = some [zeros 64, zeros 64, zeros 64] := by
    have one : ∃ v e, zeros 64 = pack [] v ++ e ∧ e.length = 64 := ⟨0, zeros 64, rfl, List.length_replicate⟩
    have := Byte.cut_complete [([], 64), ([], 64), ([], 64)] [zeros 64, zeros 64, zeros 64] (.cons one (.cons one (.cons one .nil)))
    rwa [show [zeros 64, zeros 64, zeros 64].flatten = zeros 192 by decide +kernel] at this
  show (commonCut _ _ _).map _ = _
  simp only [commonCut, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.common, l]
  rw [show List.finRange 3 = [0, 1, 2] from rfl]
  refine (congrArg (Option.map _ <| Option.map _ ·) c).trans (congrArg some (funext fun j => funext fun k => ?_))
  have (y : Bytes) (h : ∀ x ∈ y, x = 0) : block 64 y 0 k = 0 := by
    rw [block, List.getD_eq_getElem?_getD]; cases e : y[64 * 0 + k.val]? <;> [rfl; exact h _ (List.mem_of_getElem? e)]
  refine this _ fun x m => ?_
  unfold Cut.bytes Cut.listed at m
  cases e : List.find? _ _ <;> rw [e] at m
  · cases m
  · have := (List.of_mem_zip (List.mem_of_find?_eq_some e)).2
    rw [show [zeros 64, zeros 64, zeros 64] = List.replicate 3 (zeros 64) from rfl] at this
    rw [Option.map_some, Option.elim_some, List.eq_of_mem_replicate this] at m
    exact List.eq_of_mem_replicate m
/-- Honest party i takes the reply to round 1 at a process, and then at its copy. -/
theorem forked (i : Party duoL) (hi : i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩) : ∃ (N : Setting duoL Unit) (o : _) (task y : Bytes) (t : Task duoL) (rid : Dig) (w₃ w₄ : _),
    N.home = 0 ∧ Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧ t.signers = {⟨0, by decide⟩, ⟨1, by decide⟩} ∧
    let ends (l : List ℕ) := (fixed o ((game N).play duoL.corrupt fun _ => forking N i task y l)).support
    ∃ c₃ c₄ : Config (onBytes N), ((), c₃) ∈ ends [0] ∧ ((), c₄) ∈ ends [0, 1] ∧
      c₃.log.events = .step i 0 (.inr (.feed 0 (.reply y))) (w₃, some (t, rid, 0)) [] :: .step i 0 (.inr (.copy 0 1)) (.nothing, none) [] ::
        .step i 0 (.inr (.open 0 task 0 0)) (.nonce 0, none) [] :: duoL.corrupt.toList.map (fun j => Event.corrupt (S := onBytes N) j) ∧
      c₄.log.events = .step i 0 (.inr (.feed 1 (.reply y))) (w₄, some (t, rid, 0)) [] :: c₃.log.events := by
  have good : i ∉ duoL.corrupt := by rcases hi with rfl | rfl <;> decide
  obtain ⟨N, home, fits, ap, y, my, key, -, -, -, -, -, -, all, task, parts, named, ord⟩ := met_zero
  let t : Task duoL := .batch (duoL.members 0) key sizeD
  have mi : i ∈ duoL.members N.home := by rw [home, duoL_on0]; exact mem_univ _
  obtain ⟨ad, same, blank'⟩ := all i (mem_sdiff.2 ⟨home ▸ mi, good⟩)
  let o := zeroTable duoL; let s := (y.2.1 i).1; let w := asks o N s i
  let r : Bytes := le 4 192 ++ zeros 192 ++ zeros 192
  have nonce (x : Source) : w (.nonce x) = (0 : Dig) := by
    show Hop.eval o ((N.input (.nonce _ i (x.1 % 2 ^ 64))).elim _ _) = _
    rw [show N.input (.nonce _ i (x.1 % 2 ^ 64)) = some _ from if_pos ⟨⟨by simp [mi], by simp, by simp⟩, Nat.mod_lt _ (by norm_num)⟩]
    funext k; exact dif_pos (k.2.trans (by norm_num))
  have hash : w (.hash (.part 0 0 ⟨none, none, i, []⟩)) = (0 : Dig) := by
    show Hop.eval o ((N.input (.hash (.part []))).elim _ _) = _
    rw [show N.input (.hash (.part [])) = some _ from if_pos ⟨by simp, by simp, by simp⟩]
    funext k; exact dif_pos (k.2.trans (by norm_num))
  let a : Proc duoL := { t := t, source := (2 ^ 65, 0), nonce := 0, parts := parts }
  let d₁ : Desk duoL Unit := { procs := update (fun _ => none) 0 (some a) }
  let d₂ : Desk duoL Unit := { procs := update d₁.procs 1 (some a) }
  have s₁ : stepAt o N s {} i (.open 0 task 0 0) = ((.nonce 0, none), d₁) := by
    rw [stepAt, same, eval_of ord, Desk.step, if_pos ⟨rfl, ad, same ▸ named⟩, eval_map]
    exact congrArg (fun u => ((Word.nonce u, none), ({ procs := update (fun _ => none) 0 (some { a with nonce := u }) } : Desk duoL Unit))) (nonce _)
  have s₂ : stepAt o N s d₁ i (.copy 0 1) = ((.nothing, none), d₂) := rfl
  have reads : ∃ list : Listing duoL, list i = (0 : Dig) ∧ a.reads i N.form s.1 (.reply r) = pure (.first 0 list) := by
    have tg : (taggers a.t 0).sort (· ≤ ·) = List.finRange duoL.n := by
      show (duoL.members 0).sort _ = _; rw [duoL_on0]; exact Fin.sort_univ 3
    have fr : unframe (r.take (r.length - 64 * duoL.n - 0)) = (zeros 192, []) := by decide +kernel
    simp only [Proc.reads, tg, show a.depth = 0 from rfl, show ready a.memory = false from rfl, Bool.false_eq_true, if_false, zero_le, if_true, List.length_finRange, fr]
    rw [if_neg (by decide +kernel), show N.form.wire.nonces a.t (zeros 192) = some 0 from nonces_read N key]
    exact ⟨_, by rcases hi with rfl | rfl <;> decide +kernel, rfl⟩
  obtain ⟨list, li, reads⟩ := reads
  obtain ⟨v, b, eb, bt, bd⟩ := begins w N.form (a := a) ad rfl 0 list (li.trans hash.symm) rfl
  have fed (d : Desk duoL Unit) (p) (h : d.procs p = some a) : (stepAt o N s d i (.feed p (.reply r))).1.2 = some (t, b.rid, 0) ∧
      ∀ q ≠ p, (stepAt o N s d i (.feed p (.reply r))).2.procs q = d.procs q := by
    have tk : Hop.eval w (a.take i N.form s.1 d.armed (.first 0 list)) = some (v, b) := eb
    show (Hop.eval w (d.step i N.form s.1 (.inr (.feed p (.reply r))))).1.2 = _ ∧ ∀ q ≠ p, (Hop.eval w (d.step i N.form s.1 (.inr (.feed p (.reply r))))).2.procs q = _
    simp only [Desk.step, Desk.give, h, Option.elim_some, reads, eval_bind, eval_pure, tk, if_neg bd, bt, Option.any_some, Proc.falls, Bool.false_eq_true, if_false]
    exact ⟨rfl, fun q u => update_of_ne u ..⟩
  let c₀ : Config (onBytes N) := ⟨⟨y.1, duoL.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩
  have hon : ¬ c₀.log.Corrupt i := by simpa [c₀, Log.Corrupt] using good
  have ends (l : List ℕ) : ((), (Bid.open 0 task 0 0 :: .copy 0 1 :: l.map (.feed · (.reply r))).foldl (after o i) c₀) ∈
      (fixed o ((game N).play duoL.corrupt fun _ => forking N i task r l)).support := by
    rw [Model.play, fixed_bind]
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, my, ran o _ c₀ hon ▸ eval_mem o _⟩
  have st₀ : c₀.state i = (s, {}) := Prod.ext rfl blank'
  let c₂ := after o i (after o i c₀ (.open 0 task 0 0)) (.copy 0 1)
  have st₂ : c₂.state i = (s, d₂) := by simp only [c₂, after, update_self, st₀, s₁, s₂]
  have ev₂ : c₂.log.events = .step i 0 (.inr (.copy 0 1)) (.nothing, none) [] :: .step i 0 (.inr (.open 0 task 0 0)) (.nonce 0, none) [] :: c₀.log.events := by
    simp only [c₂, after, update_self, st₀, s₁, s₂, Log.add]
  let c₃ := after o i c₂ (.feed 0 (.reply r))
  obtain ⟨f₁, f₂⟩ := fed d₂ 0 rfl
  obtain ⟨w₃, ev₃⟩ : ∃ u, c₃.log.events = .step i 0 (.inr (.feed 0 (.reply r))) (u, some (t, b.rid, 0)) [] :: c₂.log.events :=
    ⟨_, by simp only [c₃, after, st₂, Log.add, ← f₁]; rfl⟩
  obtain ⟨w₄, ev₄⟩ : ∃ u, (after o i c₃ (.feed 1 (.reply r))).log.events = .step i 0 (.inr (.feed 1 (.reply r))) (u, some (t, b.rid, 0)) [] :: c₃.log.events :=
    ⟨_, by simp only [c₃, after, update_self, st₂, Log.add, ← (fed _ 1 ((f₂ 1 one_ne_zero).trans rfl)).1]; rfl⟩
  exact ⟨N, o, task, r, t, b.rid, w₃, w₄, home, fits, ap, by show filter _ (duoL.members 0) = _; rw [duoL_on0]; decide, c₃, _, ends [0], ends [0, 1], by rw [ev₃, ev₂], ev₄⟩
theorem forks : Forks := by
  let i : Party duoL := ⟨1, by decide⟩
  obtain ⟨N, o, task, r, t, rid, w₃, w₄, home, fits, ap, sg, c₃, c₄, m₃, m₄, ev₃, ev₄⟩ := forked i (.inl rfl)
  have one : ages (asRead c₃).log i rid = [0] := by simp [ages, asRead, ev₃, List.filterMap_map, Function.comp_def]
  refine ⟨duoL, N, _, _, _, o, i, task, r, fits, ap, home ▸ rfl, ⟨_, m₃, fun j run x z t' rid' n notes m => ?_, rid, one⟩, _, m₄, fun B => ?_⟩
  · have : t' = t ∧ rid' = rid := by
      have m : _ ∈ (asRead c₃).log.events := m
      simp [asRead, ev₃] at m
      exact ⟨m.2.2.2.1.2.1, m.2.2.2.1.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨i, by rw [sg]; simp [i], fun u => ?_, by show (ages (asRead c₃).log i rid').Nodup; rw [one]; simp⟩
    have u : Event.corrupt i ∈ (asRead c₃).log.events := u
    simp [asRead, ev₃] at u
    exact absurd u (by decide)
  · have B : Budget (asRead c₄).log := B
    obtain ⟨g, mg, hg, nd⟩ := B i 0 (.inr (.copy 0 0)) w₄ t rid 0 [] (by simp [asRead, ev₄])
    rw [sg, mem_insert, mem_singleton] at mg
    rcases mg with rfl | rfl
    · exact hg (by simp [asRead, ev₄, ev₃, Log.Corrupt]; decide)
    · simp [ages, asRead, ev₄, ev₃, i] at nd
theorem helperForks : HelperForks := by
  let i : Party duoL := ⟨2, by decide⟩; let g : Party duoL := ⟨1, by decide⟩
  have gi : i ≠ g := by decide
  obtain ⟨N, o, task, r, t, rid, w₃, w₄, home, fits, ap, sg, c₃, c₄, -, m₄, ev₃, ev₄⟩ := forked i (.inr rfl)
  have two : ages (asRead c₄).log i rid = [0, 0] := by simp [ages, asRead, ev₄, ev₃, List.filterMap_map, Function.comp_def]
  have none : ages (asRead c₄).log g rid = [] := by simp [ages, asRead, ev₄, ev₃, List.filterMap_map, Function.comp_def, gi]
  refine ⟨duoL, N, _, _, _, o, i, task, r, fits, ap, home ▸ rfl, by rw [home, duoL_on0, univ_inter]; rfl, _, m₄, fun j run x z t' rid' n notes m => ?_,
    t, rid, w₄, by rw [ev₄]; exact List.mem_cons_self .., by rw [sg]; decide, by rw [sg]; decide, two⟩
  have : t' = t ∧ rid' = rid := by
    have m : _ ∈ (asRead c₄).log.events := m
    simp [asRead, ev₄, ev₃] at m
    rcases m with m | m <;> exact ⟨m.2.2.2.1.2.1, m.2.2.2.1.2.2.1⟩
  obtain ⟨rfl, rfl⟩ := this
  refine ⟨g, by rw [sg]; simp [g], fun u => ?_, by show (ages (asRead c₄).log g rid').Nodup; rw [none]; simp⟩
  have u : Event.corrupt g ∈ (asRead c₄).log.events := u
  simp [asRead, ev₄, ev₃] at u
  exact absurd u (by decide)
end MoulinHelped.Sealed.OnBytes.Fork
