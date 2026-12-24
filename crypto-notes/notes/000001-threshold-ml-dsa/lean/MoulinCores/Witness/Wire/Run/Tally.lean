import MoulinCores.Witness.Wire.Run.Steps
import MoulinCores.Witness.Wire.Opens
import MoulinCores.Proof.Wire.Outer
import MoulinCores.Proof.Wire.Matches
import Common.Threshold.Proof.Fixed

/-! # The sums of the clerk, and the hosts under fixed oracles -/
noncomputable section
namespace MoulinCores.Wire.Witness.Run
open Common Common.KeyOnly Finset Function Classical Relay Outer
variable {p : Profile} {R : Rings p} {α : Type}

/-! ## Entries whose senders have all sent -/
section Parts
variable {g : (z : Table R) → z.Val} {C' S : Finset p.Party} {J : Job R} {ε : ℝ}
theorem known_empty (χ : R.Weights) (l : Label) : known ∅ C' J χ l = 0 := by simp [known]
theorem part_top (h : Fits ∅ C' J ε) (hS : S ⊆ p.signers J.setting.crew) (a m) {i : Place} (hi : p.openers J.setting.crew (p.slot i) ⊆ S) :
    topOf J.fixed.lead (∑ j ∈ S, sent g ∅ C' J j (.top a m)) i = J.fixed.arc i := by
  have e := (opens_top (g := g) h a m).1
  rw [known_empty, add_zero, sdiff_empty] at e
  have : ∀ k, (∑ j ∈ S, sent g ∅ C' J j (.top a m)) (i, k) = R.split (J.fixed.arc i - J.fixed.lead i) k := fun k => by
    refine Eq.trans ?_ (congrFun e (i, k))
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_subset hS fun j _ hj => if_neg fun x => hj (hi x)
  simp only [topOf, this]
  rw [leftInverse_invFun h.rings.split, add_sub_cancel]
theorem part_low (h : Fits ∅ C' J ε) (hS : S ⊆ p.signers J.setting.crew) (a s v) {i : Place} (hs : p.stage (p.slot i) = s)
    (hi : p.openers J.setting.crew (p.slot i) ⊆ S) : (∑ j ∈ S, sent g ∅ C' J j (.stage a s v)).1 i = J.low v.chal i := by
  have e := congrArg (·.1 i) (opens_stage (g := g) h a s v)
  simp only [known_empty, add_zero, sdiff_empty, if_pos hs] at e
  refine Eq.trans ?_ e
  rw [Prod.fst_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply]
  exact sum_subset hS fun j _ hj => if_neg fun x => hj (hi x.2)
theorem part_mask (h : Fits ∅ C' J ε) (a v) : (∑ j ∈ p.signers J.setting.crew, sent g ∅ C' J j (.stage a p.last v)).2 = J.masked v.chal := by
  simpa only [known_empty, add_zero, sdiff_empty, if_true] using congrArg (·.2) (opens_stage (g := g) h a p.last v)
theorem part_release (h : Fits ∅ C' J ε) (a) {v} (hv : J.True v) (hb : Passes J v.mask) :
    some (unlocked (fun z => g (.hash z)) J.setting.crew univ a v (∑ j ∈ p.signers J.setting.crew, sent g ∅ C' J j (.release a v))) = J.verdict ∅ v := by
  simpa only [known_empty, add_zero, sdiff_empty, notMem_empty, not_false_eq_true, filter_true] using opens_release (g := g) h a hv hb
end Parts

/-! ## The hosts -/
variable (H : Bytes → Out) (g : (z : Table R) → z.Val) (C' : Finset p.Party) (N : Counts) (key : Key) (c : p.Crew)
  (named : ℕ → R.Holds) (marks : R.Marks)
def signersHost : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step ∅ N x B
/-- The signers on the ideal steps. -/
def onSteps := under (withG H (Vault.answer (p := p) key)) (signersHost N)
def moves : (x : Bytes ⊕ Move R) → State (R := R) → With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × State (R := R))
  | .inl z, s => (·, s) <$> hashWith z
  | .inr x, s => move ∅ C' N key x s
/-- The game on messages. -/
def onWire (x : Bytes ⊕ Move R) (s : State (R := R)) := fixed (oracles H g) (moves C' N key x s)
/-- The clerk beside it. -/
def onClerk := under (onWire H g C' N key) (clerk c named marks)

theorem fixed_serve {Q Z σ : Type} {A : Q → Type} {Y : Z → Type} (G : (z : Z) → Y z) (h : (x : Q) → σ → Prog Z Y (A x × σ)) (m : Prog Q A α) (s : σ) :
    fixed G (m.serve h s) = lawWith (fun x s => fixed G (h x s)) m s := by
  induction m generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (Threshold.Witness.fixed_bind G (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_keeper (m : Code p α) (V : Vault p) : fixed H (m.serve (keeper key) V) = lawWith (withG H (Vault.answer key)) m V := by
  rw [fixed_serve]; congr 1; funext x V
  rcases x with x | x
  · rfl
  · exact PMF.bind_pure _
theorem fixed_early (m : Code p α) (V : Vault p) : fixed (oracles H g) (m.serve (early hashWith key) V) = lawWith (withG H (half key)) m V := by
  rw [fixed_serve]; congr 1; funext x V
  rcases x with x | x
  · rfl
  · simp only [early, withG, half]; split_ifs
    exacts [PMF.bind_pure _, rfl]
theorem honestRun_eq (v : Choices p) (msg : Bytes) : honestRun H key N v msg =
    (lawWith (onSteps H N key) (coordinate v msg) ({}, {})).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [honestRun, fixed_keeper, show around ∅ N (coordinate v msg) = (coordinate v msg).serve (signersHost N) {} by unfold around; congr 1,
    lawWith_serve]; rfl
theorem played_eq (A : Adversary p α) : fixed (oracles H g) (played C' N key (Prod.fst <$> A.serve (clerk c named marks) {})) =
    (lawWith (onClerk H g C' N key c named marks) A ({}, {}, {}, 0)).map fun r => (r.1, r.2.2) := by
  rw [show played C' N key (Prod.fst <$> A.serve (clerk c named marks) {}) =
    (Prod.fst <$> A.serve (clerk c named marks) {}).serve (moves C' N key) ({}, {}, 0) by unfold played; congr 1, fixed_serve, lawWith_map,
    lawWith_serve, PMF.map_comp]; rfl
theorem onSteps_hash (z s) : onSteps (p := p) H N key (.inl z) s = .pure (H z, s) := by
  simp only [onSteps, under, signersHost, lawWith_map, MoulinCores.hash, lawWith_call, withG, PMF.pure_map]
theorem onClerk_hash (z s) : onClerk H g C' N key c named marks (.inl z) s = .pure (H z, s) := by
  simp only [onClerk, under, clerk, lawWith_map, play, lawWith_call]
  rw [show onWire H g C' N key (.inl z) s.2 = .pure (H z, s.2) from rfl, PMF.pure_map, PMF.pure_map]

/-- The job of a label. -/
def jobAt (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (l : Label) : Job R :=
  jobOf key W V y ((W.book.requests[l.attempt.1]?).getD ⟨.kits, c, 0, 0, fun _ _ => none⟩) l
theorem jobAt_eq {W : Desk R} {V y l r} (h : W.book.At l.attempt.1 r) : jobAt key c W V y l = jobOf key W V y r l := by
  rw [jobAt, show W.book.requests[l.attempt.1]? = _ from h]; rfl
/-- The message of a step. -/
def outcome (s : State (R := R)) : Option ((p.Party × Label) × Request p) → Option (Message R)
  | some ((j, l), r) => some ⟨l, sent g ∅ C' (jobOf key s.1 s.2.1 s.2.2 r l) j l⟩ | none => none
theorem fixed_sending {β : Type} (r : β) (s : State (R := R)) (t) :
    fixed (oracles H g) (sending ∅ C' key r s t) = .pure ((r, outcome g C' key s t), s) := by
  rcases t with _ | ⟨⟨j, l⟩, q⟩
  · rfl
  · have : fixed (oracles H g) _ = _ := fixed_send g ∅ C' (jobOf key s.1 s.2.1 s.2.2 q l) H j l
    simp only [sending, Threshold.Witness.fixed_map, ← send_job, this, PMF.pure_map]; rfl
theorem onWire_call {x : Call p} {W : Desk R} (hx : W.Admits N x) (V y) : onWire H g C' N key (.inr (.call x named marks)) (W, V, y) =
    (lawWith (withG H (half key)) (Book.step ∅ N x W.book) V).map fun o =>
      let W' := W.note named marks o.1.2 x o.1.1; let s := (W'.1, o.2, noiseAfter V o.2 y x)
      ((o.1.1, outcome g C' key s (target o.1.2 W'.2)), s) := by
  rw [onWire, moves, move_call, if_pos hx, Threshold.Witness.fixed_bind, fixed_early]
  exact congrArg _ (funext fun o => fixed_sending ..)
theorem onClerk_call {x : Call p} (hx : ¬ Asks x) (T : Tally R) (s) : onClerk H g C' N key c named marks (.inr x) (T, s) =
    (onWire H g C' N key (.inr (.call x named marks)) s).map fun o => ((T.read c x o.1).1, (T.read c x o.1).2, o.2) := by
  have : clerk c named marks (.inr x) T = T.read c x <$> play (.inr (.call x named marks)) := by
    cases x with
    | act n y => cases y <;> first | rfl | exact (hx trivial).elim
    | _ => rfl
  simp only [onClerk, under, this, lawWith_map, play, lawWith_call, PMF.map_comp]; rfl
theorem lawWith_each_pure {Q σ β : Type} {A : Q → Type} (h : (x : Q) → σ → PMF (A x × σ)) (s : σ) {n : ℕ} (f : Fin n → Prog Q A β) (b : Fin n → β)
    (e : ∀ i, lawWith h (f i) s = .pure (b i, s)) : lawWith h (each n f) s = .pure (b, s) := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim b Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih _ (fun i => b i.succ) fun i => e i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail b)
theorem onClerk_ask (n i) (T : Tally R) (s) : onClerk H g C' N key c named marks (.inr (.act n (.ask i))) (T, s) =
    .pure (some (some (unlocked (fun z => g (.hash z)) c univ (n, i) (T.last (n, i)) (T.sum (.release (n, i) (T.last (n, i)))))), T, s) := by
  have look (z : Hash R) (hz : s.1.Answers z) : lawWith (onWire H g C' N key) (play (.inr (.hash z))) s = .pure (some (g (.hash z)), s) := by
    rw [play, lawWith_call, onWire, moves, move, if_pos hz]; rfl
  have wrap (a v j k) : lawWith (onWire H g C' N key) ((fun o : Option (Fin (p.f + 1) → R.Λ .pass) => o.getD 0) <$>
      play (.inr (.hash (wrapAt a v j k)))) s = .pure (g (.hash (wrapAt a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (wrapAt a v j k) trivial)).trans (PMF.pure_map ..))
  have lock (a v j k) : lawWith (onWire H g C' N key) ((fun o : Option (Vec 5 Fq) => o.getD 0) <$>
      play (.inr (.hash (.lock a v j k)))) s = .pure (g (.hash (.lock a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (.lock a v j k) trivial)).trans (PMF.pure_map ..))
  simp only [onClerk, under, clerk, takeOff, lawWith_map, lawWith_seq]
  rw [lawWith_each_pure _ _ _ _ fun _ => wrap .., PMF.pure_bind, lawWith_each_pure _ _ _ _ fun _ => lock .., PMF.pure_bind, lawWith_pure,
    PMF.pure_map, PMF.pure_map]
  rfl

end MoulinCores.Wire.Witness.Run
