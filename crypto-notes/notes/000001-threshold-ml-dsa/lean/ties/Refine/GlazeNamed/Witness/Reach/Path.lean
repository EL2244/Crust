import Refine.GlazeNamed.Witness.Reach.Table
import Refine.GlazeNamed.Proof.Carried.Plain
import Refine.GlazeNamed.Proof.Carried.Replies
import Refine.GlazeNamed.Proof.Recoded.Top
/-! # Paths of moves -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
namespace Reach
variable {Y : Setup} (K : Calls Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)

/-- Some list of moves with no Answer leads to the state with positive chance. -/
inductive Path : Hosted Y → Prop
  | start : Path {}
  | move {s} (y : Move Y) {r} (p : Path s) (h : r ∈ (host K g dealt (.inr y) s).support) (n : ∀ i a m, y ≠ .send i a (.answer m) := by nofun) : Path r.2
/-- The state is one that the game mirrors and that the rewriting follows. -/
def Followed (pub : Public × Pair) (s : Hosted Y) : Prop := Mirrored K.toFuns g pub dealt s ∧ ∃ w, Watches w s
section
variable {K g dealt} {pub : Public × Pair} {V : Y.Tables → Order Y.G → Input → Bytes → Option Bool} (h : Handles fun _ => True) (hg : Y.Drawn g) (hk : Keys dealt) (hV : ∀ B, Vets g B (V g B))
include h hg hk hV
theorem Followed.keeps {s} (f : Followed K g dealt pub s) {y r} (hr : r ∈ (host (K.toFuns.recode V) g dealt y s).support) : Followed K g dealt pub r.2 := by
  obtain ⟨m, w, ws⟩ := f
  obtain ⟨p, e, -, hp⟩ := recoded_move h hg hk hV y s w m ws
  rw [e] at hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨(hp a ha).1, _, (hp a ha).2⟩
/-- The same moves lead to the same state with proofs in the crate's bytes. -/
theorem Path.player (m : Mirrored K.toFuns g pub dealt {}) {s} (p : Path K g dealt s) : Followed K g dealt pub s ∧
    ∃ A : Prog (Y.Point ⊕ Move Y) (Replies Y) (Bytes × Bytes), (([], []), s) ∈ (lawWith (host (K.toFuns.recode V) g dealt) A {}).support := by
  induction p with
  | start => exact ⟨⟨m, _, .first⟩, pure ([], []), Common.mem_lawWith_pure.2 rfl⟩
  | @move s y r _ hr n ih =>
    obtain ⟨f, A, hA⟩ := ih
    obtain ⟨v, hv⟩ : ∃ v, (v, r.2) ∈ (host (K.toFuns.recode V) g dealt (.inr y) s).support := by
      rcases y with ⟨i, a, x⟩ | _ | _
      swap; · exact ⟨r.1, hr⟩
      swap; · exact ⟨r.1, hr⟩
      by_cases hi : HasSigner i a
      swap; · rw [host, if_pos hi] at hr ⊢; exact ⟨r.1, hr⟩
      obtain ⟨m, w, ws⟩ := f
      obtain ⟨x', y, e⟩ := host_both hg hV m ws hi x
      obtain rfl : x = x' := by
        revert y
        cases w.pool i a <;> cases x <;> first | exact (n _ _ _ rfl).elim | exact id
      rw [e]
      exact ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩⟩
    refine ⟨f.keeps h hg hk hV (r := (v, r.2)) hv, A >>= fun _ => .ask (.inr y) fun _ => pure ([], []), Common.mem_lawWith_seq.2 ⟨_, hA, ?_⟩⟩
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hv, (PMF.mem_support_pure_iff _ _).2 rfl⟩
end
def answers (x : Request) (y : Except Abort Bytes) (l : List (Bytes × ℕ)) : List (Bytes × ℕ) :=
  match x, y with | .answer m, .ok _ => (m.take 32, blockIn m) :: l | _, _ => l
def Tailed (x : Request) : Prop := x matches .commit _
theorem overTail_support {α : Type} {T : Flow → Option α} {v} (h : some v ∈ (overTail T).support) : ∃ f, T f = some v := by
  by_contra n
  by_cases c : HasSum (fun v => flows {f | T f = v}) 1
  · rw [show overTail T = ⟨_, c⟩ from dif_pos c] at h
    refine h ?_
    show flows {f | T f = some v} = 0
    exact measure_mono_null (fun f hf => n ⟨f, hf⟩) measure_empty
  · rw [show overTail T = .pure none from dif_neg c] at h
    cases (PMF.mem_support_pure_iff _ _).1 h
variable (pub : Public × Pair) (i : Party Y.ρ) (a : Seat Y) (file : Bytes)
/-- A state on a path, with no answer yet, where the signer holds the pool p. -/
def Holds (p : Pool) : Prop := ∃ s t c, Path K g dealt s ∧ Sim K g pub dealt s t c ∧ s.answered = [] ∧ (s.signers i a).pool = some p ∧ s.file i a = file
variable {K g dealt pub i a file} (all : ∀ y, Coupled K g pub dealt y) (hi : HasSigner i a)
include all
theorem next {s t c} (h : Sim K g pub dealt s t c) (y : Move Y) :
    ∃ r ∈ (host K g dealt (.inr y) s).support, ∃ t' c', Sim K g pub dealt r.2 t' c' := by
  obtain ⟨p, e, -, w⟩ := all (.inr y) s t c h
  obtain ⟨v, hv⟩ := p.support_nonempty
  exact ⟨(v.1, v.2.1), e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩, _, _, w v hv⟩
omit all in
theorem runs_support {K : Funs Y} {x seed B σ s r} (h : r ∈ (runs K g dealt i a x seed B σ s).support) (ok : r.2.broke = false) :
    ∃ f y σ', (¬ Tailed x → f = fun _ => 0) ∧ σ.step (programsFor (K.X g B) (dealt i) i a.1 B f) (Y.numbers (K.X g B) (dealt i).1 B)
      (keyFor (K.X g B) (dealt i) i a.1 B) (x.call (str seed)) = some (y, σ') ∧ r.2.signers i a = σ' ∧
      r.2.answered = answers x y s.answered ∧ r.2.file i a = match x, y with | .start _, .ok _ => B.file | _, _ => s.file i a := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rcases v with _ | ⟨y, σ'⟩
  · cases ok
  cases x
  case commit =>
    obtain ⟨f, hf⟩ := overTail_support hv
    exact ⟨f, y, σ', fun n => (n rfl).elim, hf, by simp, rfl, rfl⟩
  all_goals exact ⟨_, y, σ', fun _ => rfl, ((PMF.mem_support_pure_iff _ _).1 hv).symm, by simp, rfl, by cases y <;> simp⟩
include hi
/-- A request that starts no pool. -/
theorem send {s t c} (P : Path K g dealt s) (h : Sim K g pub dealt s t c) (e : s.answered = []) (ef : s.file i a = file) (_ : 1 ≤ Y.n.Qs) (x : Request)
    (hx : ¬ (x matches .start _ | .answer _)) : ∃ s' t' c', ∃ (seed : B32) (f : Flow) (y : _), Path K g dealt s' ∧ Sim K g pub dealt s' t' c' ∧ (¬ Tailed x → f = fun _ => 0) ∧
      (s.signers i a).step (programsFor (K.X g (a.order 0 file)) (dealt i) i a.1 (a.order 0 file) f) (Y.numbers (K.X g (a.order 0 file)) (dealt i).1 (a.order 0 file))
        (keyFor (K.X g (a.order 0 file)) (dealt i) i a.1 (a.order 0 file)) (x.call (str seed)) = some (y, s'.signers i a) ∧
      s'.answered = answers x y [] ∧ s'.file i a = file := by
  subst ef
  obtain ⟨r, hr, t', c', w⟩ := next all h (.send i a x)
  have P' := P.move _ hr fun _ _ _ c => hx (by cases c; rfl)
  rw [host, if_neg (not_not.2 hi)] at hr
  obtain ⟨seed, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  have : ∃ s₁ : Hosted Y, (s₁.answered = [] ∧ s₁.file = s.file) ∧
      r ∈ (runs K g dealt i a x seed (a.order 0 (s.file i a)) (s.signers i a) s₁).support := by
    cases x <;> first | exact (hx rfl).elim | exact ⟨_, ⟨e, rfl⟩, hr⟩ | skip
    rename_i M _
    exact ⟨{ s with approved := M :: s.approved }, ⟨e, rfl⟩, hr⟩
  obtain ⟨s₁, e₁, hr⟩ := this
  obtain ⟨f, y, σ', a', b, d, k, l⟩ := runs_support hr w.sound
  exact ⟨r.2, t', c', seed, f, y, P', w, a', d ▸ b, by rw [k, e₁.1], by rw [l, e₁.2]; cases x <;> first | rfl | exact (hx rfl).elim⟩
/-- A request on the pool that is not refused. -/
theorem Holds.step {p} (h : Holds K g dealt pub i a file p) (Q : 1 ≤ Y.n.Qs) (x : Request) (hx : ¬ (x matches .start _ | .answer _))
    (F : Flow → B32 → Pool → Step Pool Bytes) (P : Pool → Prop)
    (e : ∀ f seed σ, Signer.step (programsFor (K.X g (a.order 0 file)) (dealt i) i a.1 (a.order 0 file) f) (Y.numbers (K.X g (a.order 0 file)) (dealt i).1 (a.order 0 file))
      (keyFor (K.X g (a.order 0 file)) (dealt i) i a.1 (a.order 0 file)) σ (x.call (str seed)) = σ.onPool (F f seed))
    (w : ∀ f seed y p', (¬ Tailed x → f = fun _ => 0) → F f seed p = some (y, p') → P p') :
    ∃ p', Holds K g dealt pub i a file p' ∧ P p' := by
  obtain ⟨s, t, c, a₀, b, d, hp, ef⟩ := h
  obtain ⟨s', t', c', seed, f, y, a', b', f0, st, an, ef'⟩ := send all hi a₀ b d ef Q x hx
  rw [e, Signer.onPool, hp] at st
  obtain ⟨⟨y', p'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 st
  refine ⟨p', ⟨s', t', c', a', b', by rw [an]; cases x <;> first | rfl | exact (hx rfl).elim, ?_, ef'⟩, w f seed y' p' f0 h1⟩
  rw [← (Prod.mk.inj h2).2]
omit all in
theorem Holds.live {p} (h : Holds K g dealt pub i a file p) : ∃ t, ∃ s : Y.S.State, ∃ id x r m, s.1.1.1.1.1 = (dealt i).1 ∧
    s.1.1.1.1.2.2.key = (dealt i).2.2.key ∧ x.set = a.1 ∧ r.set = a.1 ∧ m.B = (a.order p.blocks file).shape ∧
    Live g (K.X g (a.order 0 file)).H i a.1 (a.order p.blocks file) t s id x r m p := by
  obtain ⟨s, t, c, -, b, -, hp, rfl⟩ := h
  have := (b.signers i a hi).2
  unfold Pooled at this
  split at this
  · rw [hp] at this; cases this
  obtain ⟨x, r, m, -, -, -, -, a5, a6, -, a8, -, -, -, e, -, -, z⟩ := this
  rw [hp] at z
  rw [← z.named.2.2.2] at e
  exact ⟨t, _, _, x, r, m, (b.keys i).2.1.trans (b.keys i).1.symm, (b.keys i).2.2.1, a5, a6, e ▸ a8, e ▸ z⟩
end Reach

end Refine.Glaze.Play
