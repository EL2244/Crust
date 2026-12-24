import Refine.Glaze.Witness.Reach.Table
import Refine.Glaze.Proof.Carried.Plain
import Refine.Glaze.Proof.Carried.Top.Win
import Refine.Glaze.Proof.Recoded.Top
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Reach
variable {Y : Setup} (K : Calls Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)

/-- Some list of moves with no Answer leads to the state with positive chance. -/
inductive Path : Hosted Y → Prop
  | start : Path {}
  | move {s} (y : Move Y) {r} (p : Path s) (h : r ∈ (host K g dealt (.inr y) s).support) (n : ∀ i a m, y ≠ .send i a (.answer m) := by nofun) : Path r.2
/-- The reply without its reason. -/
def untold : (y : Y.Point ⊕ Move Y) → Tells Y y → Replies Y y
  | .inl _, v => v | .inr (.send ..), v => v.bind Except.toOption | .inr (.coins ..), v => v
theorem host_untold (F : Funs Y) (y s) : host F g dealt y s = (hostTold F g dealt y s).map fun a => (untold y a.1, a.2) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact (PMF.map_id _).symm
  swap; · exact (PMF.map_id _).symm
  have one (x seed B σ s) : runs F g dealt i S x seed B σ s = (runsTold F g dealt i S x seed B σ s).map fun a => (a.1.bind Except.toOption, a.2) := by
    unfold runs runsTold
    dsimp only
    rw [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  rw [host, hostTold]
  split
  · rw [PMF.pure_map]; rfl
  rw [PMF.map_bind]
  refine congrArg _ (funext fun seed => ?_)
  cases x <;> dsimp only <;> try exact one ..
  · rcases opening₁ S _ with _ | ⟨id, B⟩ <;> dsimp only
    · exact one ..
    · split
      · rw [PMF.map_bind]; exact congrArg _ (funext fun _ => one ..)
      · rw [PMF.pure_map]; rfl
  · split
    · exact one ..
    · rw [PMF.pure_map]; rfl
/-- The state is one that the game mirrors and that the rewriting follows. -/
def Followed (pub : Public × Pair) (s : Hosted Y) : Prop := Mirrored g pub dealt s ∧ ∃ w, Watches w s
section
variable {K g dealt} {pub : Public × Pair} {V : Hash → Input → Bytes → Option Bool} (hf : ∀ y, Heeded K g pub dealt y) (hg : Y.Drawn g) (hV : Vets g (V (K.X g 0).H))
include hf hg hV
theorem Followed.keeps {s} (f : Followed g dealt pub s) {y r} (hr : r ∈ (host (K.toFuns.recode V) g dealt y s).support) : Followed g dealt pub r.2 := by
  obtain ⟨m, w, ws⟩ := f
  obtain ⟨p, e, -, hp⟩ := recoded_move hf hg hV y s w m ws
  rw [host_untold, e, PMF.map_comp] at hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨(hp a ha).1, _, (hp a ha).2⟩
/-- The same moves lead to the same state with proofs in the crate's bytes. -/
theorem Path.player (m : Mirrored g pub dealt {}) {s} (p : Path K g dealt s) : Followed g dealt pub s ∧
    ∃ A : Prog (Y.Point ⊕ Move Y) (Replies Y) (Bytes × Bytes), (([], []), s) ∈ (lawWith (host (K.toFuns.recode V) g dealt) A {}).support := by
  induction p with
  | start => exact ⟨⟨m, {}, fun _ _ _ => .none, fun _ => rfl, rfl, rfl⟩, pure ([], []), Common.mem_lawWith_pure.2 rfl⟩
  | @move s y r _ hr n ih =>
    obtain ⟨f, A, hA⟩ := ih
    obtain ⟨v, hv⟩ : ∃ v, (v, r.2) ∈ (host (K.toFuns.recode V) g dealt (.inr y) s).support := by
      rcases y with ⟨i, a, x⟩ | _
      swap; · exact ⟨r.1, hr⟩
      by_cases hi : HasSigner i a
      swap; · rw [host, if_pos hi] at hr ⊢; exact ⟨r.1, hr⟩
      obtain ⟨m, w, ws⟩ := f
      obtain ⟨x', y, e⟩ := told_both hg hV m ws hi x
      obtain rfl : x = x' := by
        revert y
        cases w.pool i a <;> cases x <;> first | exact (n _ _ _ rfl).elim | exact id
      rw [host_untold] at hr
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rw [host_untold, e, PMF.map_comp]
      exact ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩⟩
    refine ⟨f.keeps hf hg hV (r := (v, r.2)) hv, A >>= fun _ => .ask (.inr y) fun _ => pure ([], []), Common.mem_lawWith_seq.2 ⟨_, hA, ?_⟩⟩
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
variable (pub : Public × Pair) (i : Party Y.ρ) (S : Finset (Party Y.ρ))
/-- A state on a path, with no answer yet, where the signer holds the pool p. -/
def Holds (p : Pool) : Prop := ∃ s t c, Path K g dealt s ∧ Sim g pub dealt s t c ∧ s.answered = [] ∧ (s.signers i S).pool = some p
variable {K g dealt pub i S} (all : ∀ y, Coupled K g pub dealt y) (hi : HasSigner i S)
include all
theorem next {s t c} (h : Sim g pub dealt s t c) (y : Move Y) :
    ∃ r ∈ (host K g dealt (.inr y) s).support, ∃ t' c', Sim g pub dealt r.2 t' c' := by
  obtain ⟨p, e, -, w⟩ := all (.inr y) s t c h
  obtain ⟨a, ha⟩ := p.support_nonempty
  exact ⟨(a.1, a.2.1), e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩, _, _, w a ha⟩
omit all in
theorem runs_support {K : Funs Y} {x seed B σ s r} (h : r ∈ (runs K g dealt i S x seed B σ s).support) (ok : r.2.broke = false) :
    ∃ f y σ', (¬ Tailed x → f = fun _ => 0) ∧ σ.step (programsFor (K.X g B) (dealt i) i S f) (Y.numbers (K.X g B) (dealt i).1)
      (keyFor (K.X g B) (dealt i) i S) (x.call (str seed)) = some (y, σ') ∧ r.2.signers i S = σ' ∧
      r.2.answered = answers x y s.answered := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rcases v with _ | ⟨y, σ'⟩
  · cases ok
  cases x
  case commit =>
    obtain ⟨f, hf⟩ := overTail_support hv
    exact ⟨f, y, σ', fun n => (n rfl).elim, hf, by simp, rfl⟩
  all_goals exact ⟨_, y, σ', fun _ => rfl, ((PMF.mem_support_pure_iff _ _).1 hv).symm, by simp, rfl⟩
include hi
/-- A request that starts no pool. -/
theorem send {s t c} (P : Path K g dealt s) (h : Sim g pub dealt s t c) (e : s.answered = []) (_ : 1 ≤ Y.n.Qs) (x : Request)
    (hx : ¬ (x matches .start _ | .answer _)) : ∃ s' t' c', ∃ (seed : B32) (f : Flow) (y : _), Path K g dealt s' ∧ Sim g pub dealt s' t' c' ∧ (¬ Tailed x → f = fun _ => 0) ∧
      (s.signers i S).step (programsFor (K.X g 0) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1)
        (keyFor (K.X g 0) (dealt i) i S) (x.call (str seed)) = some (y, s'.signers i S) ∧
      s'.answered = answers x y [] := by
  obtain ⟨r, hr, t', c', w⟩ := next all h (.send i S x)
  have P' := P.move _ hr fun _ _ _ c => hx (by cases c; rfl)
  rw [host, if_neg (not_not.2 hi)] at hr
  obtain ⟨seed, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  have : ∃ s₁ : Hosted Y, s₁.answered = [] ∧ r ∈ (runs K g dealt i S x seed 0 (s.signers i S) s₁).support := by
    cases x <;> first | exact (hx rfl).elim | exact ⟨_, e, hr⟩ | skip
    rename_i M _
    exact ⟨{ s with approved := M :: s.approved }, e, hr⟩
  obtain ⟨s₁, e₁, hr⟩ := this
  obtain ⟨f, y, σ', a, b, d, k⟩ := runs_support hr w.sound
  exact ⟨r.2, t', c', seed, f, y, P', w, a, d ▸ b, by rw [k, e₁]⟩
/-- A request on the pool that is not refused. -/
theorem Holds.step {p} (h : Holds K g dealt pub i S p) (Q : 1 ≤ Y.n.Qs) (x : Request) (hx : ¬ (x matches .start _ | .answer _))
    (F : Flow → B32 → Pool → Step Pool Bytes) (P : Pool → Prop)
    (e : ∀ f seed σ, Signer.step (programsFor (K.X g 0) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1)
      (keyFor (K.X g 0) (dealt i) i S) σ (x.call (str seed)) = σ.onPool (F f seed))
    (w : ∀ f seed y p', (¬ Tailed x → f = fun _ => 0) → F f seed p = some (y, p') → P p') :
    ∃ p', Holds K g dealt pub i S p' ∧ P p' := by
  obtain ⟨s, t, c, a, b, d, hp⟩ := h
  obtain ⟨s', t', c', seed, f, y, a', b', f0, st, an⟩ := send all hi a b d Q x hx
  rw [e, Signer.onPool, hp] at st
  obtain ⟨⟨y', p'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 st
  refine ⟨p', ⟨s', t', c', a', b', by rw [an]; cases x <;> first | rfl | exact (hx rfl).elim, ?_⟩, w f seed y' p' f0 h1⟩
  rw [← (Prod.mk.inj h2).2]
omit all in
theorem Holds.live {p} (h : Holds K g dealt pub i S p) : ∃ t s id x r m, s.1.1.1.1 = (dealt i).1 ∧ s.1.1.1.2.2.key = (dealt i).2.2.key ∧
    x.set = S ∧ r.set = S ∧ m.B = x.blocks ∧ r.size = x.blocks * Y.ρ.K ∧ Live g i S t s id x r m p := by
  obtain ⟨s, t, c, -, b, -, hp⟩ := h
  have := (b.signers i S hi).2
  unfold Pooled at this
  split at this
  · rw [hp] at this; cases this
  obtain ⟨x, r, m, -, -, -, -, a5, a6, rfl, a8, a9, -, -, z⟩ := this
  rw [hp] at z
  exact ⟨t, _, _, x, r, m, (b.keys i).2.1.trans (b.keys i).1.symm, (b.keys i).2.2.1, a5, a6, a8, a9, z⟩
end Reach

end Refine.Glaze.Play
