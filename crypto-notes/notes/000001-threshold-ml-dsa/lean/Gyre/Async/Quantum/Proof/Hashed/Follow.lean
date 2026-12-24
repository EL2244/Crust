import Gyre.Async.Quantum.Proof.Hashed.FollowFix
import Gyre.Async.Quantum.Proof.Hashed.FollowSee
import Gyre.Async.Quantum.Proof.Hashed.FollowTwin
import Gyre.Async.Quantum.Proof.Hashed.Lift
open Gyre.Async.Base Gyre.Async.Coupling Gyre.Async.Game Gyre.Async.Hashed Gyre.Async.Hashed.Follow
set_option linter.unusedSectionVars false
noncomputable section
namespace Common
namespace Real
namespace Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I} {k : ℕ} {y : Act ℕ (V L) × Way (V L)}
  {m : Rec L} {g : Coupling.ISt}

def _root_.Gyre.Async.Hashed.Follow.simT (Z : Pairing I) (x : Call₂ (V L)) (g : Rec L × Coupling.ISt) : x.Reply × Rec L × Coupling.ISt :=
  let r := evalQ (Coupling.plain Z.E Z.ω') (Fallback.blankOf x, g.1)
    (Z.E.p.answer Z.E.u Z.ω'.H Z.τt Z.ω'.τ' Z.S.υN Z.ω'.ς Z.ω'.π x g.1) g.2
  (r.1.1, r.1.2, r.2)
theorem _root_.Gyre.Async.Hashed.Follow.playT_up (m : Rec L) (σ) : playT Z { m with σ := σ } = playT Z m := by
  funext a σ'
  cases a <;> rfl
section
attribute [local irreducible] Hashed.ahead move play see Hashed.own
theorem _root_.Gyre.Async.Hashed.Follow.answer_act (p : Game.Setup L) (u H h h' τ τ' ς π a way) (m : Rec L) : answer p u H h h' τ τ' ς π (.act a way) m =
    (Hashed.ahead p u H h h' τ τ' ς π m a way).bind fun m => let σ' := move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ
      .ret (σ'.map fun σ' => see p (digs p h h') (Hashed.own p u h τ τ' π σ' (p.circuit u H)) σ', { m with σ := σ'.getD m.σ }) := rfl
end
theorem _root_.Gyre.Async.Hashed.Follow.step_eq (h : Base.Plain (aheadR Z m y.1 y.2)) : let z := evalQ (Coupling.plain Z.E Z.ω') m (aheadR Z m y.1 y.2) g
    Z.step y (m, g) = ((Z.go z.1 z.1.σ y).map fun σ => see Z.S.p Z.dig (Z.own σ (circ₀ Z)) σ,
      { z.1 with σ := (Z.go z.1 z.1.σ y).getD z.1.σ }, z.2) := by
  simp only [Pairing.step, Hashed.Follow.answer_act]
  rw [evalQ_bind _ h _ _ m, evalQ_ret]
theorem _root_.Gyre.Async.Hashed.Follow.at_succ (h : Z.S.l[k]? = some y) : Z.at' (k + 1) = (Z.step y (Z.at' k)).2 := by
  unfold Pairing.at'
  rw [List.take_add_one, h, Option.toList_some, List.foldl_append]
  rfl
theorem _root_.Gyre.Async.Hashed.Follow.passes_send {pid s st v} (e : y.1 = .loc pid (.arith (.mulSend s st v))) :
    Z.S.Passes (Z.σ k) y ∧ Z.S.lift (Z.σ k) y.1 = some y.1 := by
  refine ⟨fun pid' b x e1 _ _ => ?_, by rw [e]; rfl⟩
  rw [e] at e1
  obtain ⟨_, -, e1⟩ := Option.map_eq_some_iff.1 e1
  cases e1
  exact ⟨nofun, nofun, nofun, nofun, nofun⟩
theorem _root_.Gyre.Async.Hashed.Follow.same_tests {c c' : Ctx Fq (V L) ℕ} (h1 : c'.cor = c.cor) (h2 : c'.I = c.I) (h3 : c'.circ = c.circ) :
    c'.committeeOk = c.committeeOk ∧ c'.valid = c.valid := by
  cases c'
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact ⟨rfl, by funext F au w lg e; cases e <;> rfl⟩
theorem _root_.Gyre.Async.Hashed.Follow.step_other {D} {c : Ctx Fq (V L) ℕ} {way a σ} (ha : ∀ pid b, a ≠ .loc pid b) :
    Hashed.step D c way a σ = c.step .none a σ := by
  cases a <;> first | rfl | exact (ha _ _ rfl).elim
theorem _root_.Gyre.Async.Hashed.Follow.params_parts (p : Game.Setup L) (u h τ π z S) : let c := params p u h τ π z S
    c.cor = p.cor ∧ c.I = nodes ∧ c.circ = z := ⟨rfl, rfl, rfl⟩
theorem _root_.Gyre.Async.Hashed.Follow.own_parts (p : Game.Setup L) (u h τ τ' π σ z) : let c := Hashed.own p u h τ τ' π σ z
    c.cor = p.cor ∧ c.I = nodes ∧ c.circ = z := ⟨rfl, rfl, rfl⟩
variable (B : Z.Base)
include B
theorem _root_.Gyre.Async.Hashed.Follow.simT_act {a} (h : Base.Plain (aheadT Z m a)) : let z := evalQ (Coupling.plain Z.E Z.ω') m (aheadT Z m a) g
    (simT Z (.old (.act a)) (m, g)).2 = ({ z.1 with σ := (goT Z z.1 a z.1.σ).getD z.1.σ }, z.2) := by
  simp only [simT, show Z.ω'.H = Z.S.H from B.ok.hash, Coupling.answer_act]
  rw [evalQ_bind _ h _ _ m, evalQ_ret]
theorem _root_.Gyre.Async.Hashed.Follow.sim_eq (n) : simAt Z.E Z.ω' Z.a n = stage (simT Z) Z.a (rec0, ist0) n := by
  refine B.ok.covers.2 Z.ω' Z.τt Z.S.υN (fun x hx => ?_) (fun x hx => ?_) n
  · unfold Pairing.τt
    split_ifs with c
    · exact (B.ok.tabs.1 x hx).symm.trans (B.ok.linked.rest x fun _ _ _ _ _ _ e => by subst e; exact c).symm
    · rfl
  · rw [B.ok.linked.kept.1, B.ok.tabs.2.1 x hx]
theorem _root_.Gyre.Async.Hashed.Follow.accept_other (hk : k ≤ Z.n) (ha : ∀ pid b, y.1 ≠ .loc pid b) :
    (Z.go m (Z.σ' k) y).isSome = (Z.S.go (Z.σ k) y).isSome := by
  simp only [Pairing.go, Scene.go, move, show Hashed.named Z.S.p Z.τ _ _ y.1 = Hashed.named _ _ _ _ _ from named_other B hk ha]
  cases n : Hashed.named Z.S.p Z.S.τ Z.S.ς (Z.σ k) y.1 with
  | none => rw [Option.bind_none, Option.bind_none]
  | some a =>
    have ha' := ((named_kind n).resolve_left fun ⟨_, _, _, e, _⟩ => ha _ _ e).2
    have f {c : Ctx Fq (V L) ℕ} {σ} (hc : Z.S.p.Capped σ) : (c.step .none a σ).filter (fun σ => Z.S.p.Capped σ) = c.step .none a σ := by
      cases e : c.step .none a σ with
      | none => rfl
      | some σ₁ => exact if_pos (decide_eq_true (capped_mono hc fun s st run pub hs q =>
          (Both.step_used_start e hs q).resolve_right fun ⟨_, q⟩ => q.elim (ha' _ _) (ha' _ _)))
    rw [Option.bind_some, Option.bind_some, step_other ha', show play _ _ _ _ _ _ _ _ m y.2 a _ = _ from (Hashed.Follow.play_other ha' m y.2 _).2,
      f (B.capped k), f ((capped_congr (Mir.used_state ..)).2 (B.capped k))]
    obtain ⟨a1, a2, a3⟩ := own_parts Z.S.p Z.S.u Z.g Z.τ Z.ω'.τ' Z.ω'.π (Z.σ' k) (circ₀ Z)
    obtain ⟨b1, b2, b3⟩ : Z.S.c.cor = _ ∧ Z.S.c.I = _ ∧ Z.S.c.circ = circ₀ Z := params_parts ..
    obtain ⟨c1, c2⟩ := same_tests (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm)
    exact other_some (a1.trans b1.symm) c1 c2 _ _ ha'
theorem _root_.Gyre.Async.Hashed.Follow.accept (h : Z.S.l[k]? = some y) (hp : Z.S.Passes (Z.σ k) y)
    (e : (Z.go m (Z.σ' k) y).getD (Z.σ' k) = Z.σ' (k + 1)) (o : ∀ a σ, namedS Z k y.1 = some a → playR Z m y.2 a (Z.σ' k) = some σ →
      playT Z m (Z.O.act (Z.σ' k) a) (Z.O.state (Z.σ' k)) = some (Z.O.state σ)) :
    (Z.go m (Z.σ' k) y).isSome = (Z.S.go (Z.σ k) y).isSome := by
  have hk := (List.getElem?_eq_some_iff.1 h).1
  by_cases ha : ∀ pid b, y.1 ≠ .loc pid b
  · exact accept_other B hk.le ha
  have mb : ∀ x ∈ (Z.σ k).procs, Member x := fun x hx s j sh e => (Z.S.joined B.ok.ok.ok k x hx s j sh e).2.2
  have s1 : Hashed.Follow.size (Z.σ' (k + 1)) = Hashed.Follow.size ((Z.S.go (Z.σ k) y).getD (Z.σ k)) := by rw [size_sh, Pairing.σ, Z.S.at_succ h]
  have loc {p : Game.Setup L} {τ ς σ a} (n : Hashed.named p τ ς σ y.1 = some a) : ∃ pid b, a = .loc pid b :=
    let ⟨pid, _, b, _, e⟩ := (named_kind n).resolve_right fun q => ha q.1; ⟨pid, b, e⟩
  have g1 {σ} (q : Z.go m (Z.σ' k) y = some σ) : Hashed.Follow.size (Z.σ k) < Hashed.Follow.size σ := by
    obtain ⟨a, n, q⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 q).1
    obtain ⟨pid, b, rfl⟩ := loc n
    have := playT_grows (member_open (member_sh mb)) (o _ _ n q)
    rwa [size_open, size_open, size_sh] at this
  have g2 {σ} (q : Z.S.go (Z.σ k) y = some σ) : Hashed.Follow.size (Z.σ k) < Hashed.Follow.size σ := by
    obtain ⟨a, n, q⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 q).1
    obtain ⟨pid, b, rfl⟩ := loc n
    have := step_grows (member_open mb) ((B.lifted.step k y _ h n hp).trans (congrArg (Option.map _) q))
    rwa [size_open, size_open] at this
  rw [← e] at s1
  cases q1 : Z.go m (Z.σ' k) y <;> cases q2 : Z.S.go (Z.σ k) y <;>
    simp only [q1, q2, Option.getD_none, Option.getD_some, size_sh] at s1
  · rfl
  · exact absurd (g2 q2) (s1 ▸ lt_irrefl _)
  · exact absurd (g1 q1) (s1 ▸ lt_irrefl _)
  · rfl
theorem _root_.Gyre.Async.Hashed.Follow.advance (h : Z.S.l[k]? = some y) (hm : m.σ = Z.σ' k)
    (hs : (simAt Z.E Z.ω' Z.a (Z.j k)).st = ({ m with σ := Z.O.state m.σ }, g)) : let r := Z.step y (m, g)
    r.1 = (Z.S.go (Z.σ k) y).map (see Z.S.p Z.S.dig Z.S.c) ∧ r.2.1.σ = Z.σ' (k + 1) ∧
    (simAt Z.E Z.ω' Z.a (Z.j (k + 1))).st = ({ r.2.1 with σ := Z.O.state r.2.1.σ }, r.2.2) ∧
    ∀ pid x b, Z.Acts k y pid x b → ∃ b', namedS Z k y.1 = some (.loc pid b') ∧
      let c' := Z.own (Z.σ' k) (Z.circ m (Z.σ' k) (Z.sh.proc x) b')
      Z.Mirror Z.S.mid c' x (Z.sh.proc x) b b' ∧ (Hashed.guard c' (Z.sh.proc x) y.2 Z.dig b' ↔ Hashed.guard Z.S.c x y.2 Z.S.dig b) ∧
        (Changed b' ↔ Changed b) := by
  have := inj B
  have hk := (List.getElem?_eq_some_iff.1 h).1
  have twinG {pid x b} (q : Z.Acts k y pid x b) : ∃ b', namedS Z k y.1 = some (.loc pid b') ∧ Twin Z y.1 pid x b b' := by
    obtain ⟨_, b₀, _, e, e'⟩ := (named_kind q.2.1).resolve_right fun q => q.2 _ _ rfl
    cases e'
    have n := q.2.1
    rw [e] at n ⊢
    obtain ⟨_, b', n1, n2, t⟩ := (named_loc B q.2.2 b₀).resolve_left fun w => by rw [show namedG Z k _ = _ from n] at w; cases w.1
    cases n.symm.trans n1
    exact ⟨b', n2, t⟩
  have ready (m') (hf : (∃ pid s st v, y.1 = .loc pid (.arith (.mulSend s st v))) → ∃ g, Coupling.Follows Z.E Z.ω Z.ω'
      (Z.S.N (Z.σ (k + 1))) (made Z.E Z.ω Z.a (Z.j (k + 1))) m' g) (hp : Z.S.Passes (Z.σ k) y) pid b' x
      (n : namedS Z k y.1 = some (.loc pid b'))
      (hx : (Z.σ k).running pid = some x) : Hashed.Follow.Ready Z k m' y.2 x b' := by
    obtain ⟨_, b₀, _, e, e'⟩ := (named_kind n).resolve_right fun q => q.2 _ _ rfl
    cases e'
    obtain ⟨b, _, n1, n2, t⟩ := (named_loc B hx b₀).resolve_left fun w => by rw [← e, n] at w; cases w.2
    rw [← e] at n1 n2 t
    cases n.symm.trans n2
    exact (twin_ready B ⟨h, n1, hx⟩ t m' fun e => hf ⟨pid, e⟩).2 (hp pid b x n1 hx)
  by_cases hA : Z.S.Passes (Z.σ k) y ∧ ∃ a, Z.S.lift (Z.σ k) y.1 = some a
  swap
  · have hf (m') : (∃ pid s st v, y.1 = .loc pid (.arith (.mulSend s st v))) → ∃ g, Coupling.Follows Z.E Z.ω Z.ω' (Z.S.N (Z.σ (k + 1)))
        (made Z.E Z.ω Z.a (Z.j (k + 1))) m' g := fun ⟨_, _, _, _, e⟩ => (hA ⟨(passes_send e).1, _, (passes_send e).2⟩).elim
    have q : Z.S.go (Z.σ k) y = none ∧ Z.go m (Z.σ' k) y = none ∧ Z.S.acts (k + 1) = Z.S.acts k := by
      rw [acts_succ h]
      by_cases hp : Z.S.Passes (Z.σ k) y
      · have e : Z.S.lift (Z.σ k) y.1 = none := Option.eq_none_iff_forall_ne_some.2 fun a e => hA ⟨hp, a, e⟩
        have q1 := B.lifted.move k y h hp
        have q2 := (go_open B hk.le m (ready m (hf m) hp)).1
        rw [e] at q1 q2
        exact ⟨Option.map_eq_none_iff.1 q1.symm, Option.map_eq_none_iff.1 q2.symm, by rw [if_pos hp, e]; simp⟩
      · refine ⟨B.lifted.refuse k y h hp, ?_, by rw [if_neg hp]; simp⟩
        simp only [Scene.Passes, not_forall] at hp
        obtain ⟨pid, b, x, n, hx, -, hg⟩ := hp
        obtain ⟨b', n', t⟩ := twinG ⟨h, n, hx⟩
        have r := (twin_ready B ⟨h, n, hx⟩ t m fun e => hf m ⟨pid, e⟩).1.2.1
        rw [Pairing.go, move, show Hashed.named _ _ _ _ y.1 = _ from n', Option.bind_some, show play _ _ _ _ _ _ _ _ m y.2 _ _ = _ from
          playR_loc .., Mir.running_state, hx, Option.map_some, Option.bind_some, Turn.refused (mt r.1 hg)]
        rfl
    have ah : aheadR Z m y.1 y.2 = .ret m := aheadR_refused _ _ _ _ _ _ _ _ _ _ _ (by rw [hm]; exact congrArg Option.isNone q.2.1)
    have st : Z.σ (k + 1) = Z.σ k := by rw [Pairing.σ, Z.S.at_succ h, q.1]; rfl
    simp only [step_eq (m := m) (y := y) (g := g) (by rw [ah]; trivial), ah, evalQ_ret, hm, q.1, q.2.1, Option.map_none, Option.getD_none, Pairing.j, q.2.2,
      Pairing.σ', st, true_and]
    refine ⟨hs.trans (by rw [hm]), fun pid x b w => ?_⟩
    obtain ⟨b', n', t⟩ := twinG w
    exact ⟨b', n', (twin_ready B w t m fun e => hf m ⟨pid, e⟩).1⟩
  obtain ⟨hp, a, ha⟩ := hA
  obtain ⟨W, hW, w1, w2⟩ := ahead_pair B hk.le hm (way := y.2) ha fun hs => by
    have q := (go_open (y := y) B hk.le m fun pid b x n _ => by
      rcases hs with ⟨_, _, e⟩ | ⟨_, _, _, e | e⟩ <;> rw [e] at n <;> cases n <;> exact ⟨nofun, nofun, nofun⟩).1
    rw [hm, ← q]
    rcases hs with ⟨_, _, e⟩ | ⟨_, _, _, e | e⟩ <;> rw [e] <;> rfl
  obtain ⟨j1, j2⟩ := acts_at h hp ha
  have ev := hW.eval (Coupling.plain Z.E Z.ω') m
  have z0 : (evalQ (Coupling.plain Z.E Z.ω') m (W m) g).1.σ = Z.σ' k := (congrArg (·.1.σ) (ev m.σ g)).trans hm
  have nx := script_next (simT Z) Z.f j1 (rec0, ist0)
  rw [← Hashed.Follow.sim_eq B, ← Hashed.Follow.sim_eq B, hs, ← j2, simT_act B (w1 ▸ (hW _).1), w1, ev] at nx
  have R := B.rel _ (j_le hk)
  have r1 := R.state
  have r2 := R.follows
  have own : (∃ pid s st v, y.1 = .loc pid (.arith (.mulSend s st v))) → evalQ (Coupling.plain Z.E Z.ω') m (W m) g = (m, g) :=
    fun ⟨_, _, _, _, e⟩ => by
      rw [← w2, aheadR, aheadR_other _ _ _ _ _ _ _ _ _ _ _ (by rw [e]; nofun) (by rw [e]; nofun)]; rfl
  rw [step_eq (w2 ▸ (hW m).1), w2]
  generalize evalQ (Coupling.plain Z.E Z.ω') m (W m) g = z at z0 nx own
  rw [nx, B.real _ hk] at r1 r2
  have hf : Coupling.Follows Z.E Z.ω Z.ω' (Z.S.N (Z.σ (k + 1))) (made Z.E Z.ω Z.a (Z.j (k + 1))) z.1 z.2 :=
    ⟨r2.idle, r2.pre, r2.unpre, r2.fin, r2.unfin, r2.sent, r2.msgs, r2.keys, r2.known, r2.count, r2.com⟩
  obtain ⟨o1, o2⟩ := go_open B hk.le z.1 (ready z.1 (fun _ => ⟨_, hf⟩) hp)
  simp only [goT, playT_up, hm] at r1 nx
  rw [ha] at o1
  rw [show Z.S.q.move _ _ _ a _ = _ from o1, Option.getD_map] at r1 nx
  have e := state_inj (r1.trans (Hashed.Follow.opened B hk).symm)
  have ac := accept B h hp e o2
  simp only [z0]
  refine ⟨?_, e, nx, fun pid x b w => ?_⟩
  · have st : Z.σ (k + 1) = (Z.S.go (Z.σ k) y).getD (Z.σ k) := by rw [Pairing.σ, Z.S.at_succ h]
    cases q1 : Z.go z.1 (Z.σ' k) y <;> cases q2 : Z.S.go (Z.σ k) y <;> rw [q1, q2] at ac
    · rw [Option.map_none, Option.map_none]
    · cases ac
    · cases ac
    · rw [q1] at e
      rw [q2] at st
      rw [Option.getD_some] at e st
      rw [Option.map_some, Option.map_some, e, ← st]
      exact congrArg some (seen _ Z B (k + 1) hk _)
  · obtain ⟨b', n', t⟩ := twinG w
    exact ⟨b', n', (twin_ready B w t m fun e => ⟨g, by rw [own ⟨pid, e⟩] at hf; exact hf⟩).1⟩
theorem _root_.Gyre.Async.Hashed.Follow.stages : ∀ k ≤ Z.n, (Z.at' k).1.σ = Z.σ' k ∧
    (simAt Z.E Z.ω' Z.a (Z.j k)).st = ({ (Z.at' k).1 with σ := Z.O.state (Z.at' k).1.σ }, (Z.at' k).2)
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    have h := List.getElem?_eq_getElem (show k < Z.S.l.length from hk)
    obtain ⟨a, b⟩ := stages k (by omega)
    rw [at_succ h]
    exact ⟨(advance B h a b).2.1, (advance B h a b).2.2.1⟩
omit B in
theorem _root_.Gyre.Async.Hashed.Follow.based (h : Z.Ok) : Z.Base := base lifts lifting Scene.filled Scene.single h
end Follow
open Gyre.Async.Arith Gyre.Async.Hashed.Follow Common.Real.Follow
variable {L : Type} [Field L] [Algebra Fq L]
theorem _root_.Gyre.Async.Hashed.follows : Gyre.Async.Hashed.Follows L := fun _ Z h =>
  have B := based h
  ⟨fun k _ e => let ⟨a, b⟩ := stages B k (List.getElem?_eq_some_iff.1 e).1.le; (advance B e a b).1,
    (congrArg Prod.snd (stages B Z.n le_rfl).2).symm⟩
theorem _root_.Gyre.Async.Hashed.tracks : Tracks L := fun _ _ h =>
  have B := based h
  ⟨B, fun k hk => (stages B k hk).1, fun k _ pid x b w =>
    let ⟨a, c⟩ := stages B k (Mir.le_n w).le; (advance B w.1 a c).2.2.2 pid x b w⟩
theorem _root_.Gyre.Async.Hashed.fixed : Fixed L := fixed_of tracks
end Real
end Common
