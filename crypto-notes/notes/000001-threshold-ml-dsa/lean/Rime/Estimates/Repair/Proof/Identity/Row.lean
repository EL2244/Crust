import Rime.Estimates.Repair.Proof.Bound.RowSide
import Rime.Estimates.Repair.Proof.ExpandA.Row
import Rime.Estimates.Repair.Proof.HashBytes.HalfTop
import Rime.Estimates.Repair.Proof.Identity.Shape
import Rime.Estimates.Repair.Statement.IdentityClaims
import Rime.Proof.Identity.Game.Row
open Common.Hop Rime.Estimates.Bound Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Still.Identity
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Moves Rime.Estimates.Repair.Moves.Count
open Rime.Identity (strip strip_steps)
open Rime.Estimates.Bound (Made Leads Clause made_signer signer_steps sends_on)
open Rime.Estimates.Repair.Still.Identity (toRedraw freshShape served_cases lift_one)
variable {G : Setting} {T : Signer G} [M : Caps] {C' : PieceSet G} {ld : Party G} {w : ℕ} (free : Bool) (lv : ℕ)
theorem redraw_quiet (y : Still.Call T) (hy : (y matches .adopt .. | .spare ..) = true) (t : (toRedraw free T).σ) :
    Law.Calls (onBelow fun _ => true) ((toRedraw free T).host y t) 0 := by
  refine calls_via (k := 1) (n := 0) (c := onBelow fun _ => true) ?_ fun c => Law.calls_mono (lift_one y _ c).2 (Nat.one_mul _).ge
  obtain e | ⟨n, o, q, rfl, e⟩ := served_cases (free := free) y t <;> rw [e]
  exacts [euf_quiet y hy t, trivial]
theorem movedShape (fit : Keygen.Fit T C' ld w) :
    ((moves lv T).comp (toRedraw free T)).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => Shell.refused) (fun _ => 1) ∧
    ((moves lv T).comp (toRedraw free T)).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
    ((moves lv T).comp (toRedraw free T)).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1 := by
  have cnt := Moves.counts G T lv
  obtain ⟨erd, est, esg⟩ := freshShape (free := free) fit
  have R := (tools.solves _ _ _ _ _ _ _ _ _ (moves lv T) _ _ _ _ _ cnt.1).2.1 _ _ _ _ _ (toRedraw free T) _ _ _ _ erd
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  have sw : Still.Keygen.work G w ≤ work G w := by simp only [work]; omega
  have ora (z : Ora T) (t : (toRedraw free T).σ) :
      (toRedraw free T).host (.ora z) t = (·, t) <$> Still.Keygen.Shell.refused (.ora z) := erd.host t (.ora z) rfl
  have wora (z : Ora T) := erd.weigh () (.ora z) 1 rfl
  refine ⟨⟨fun s x h => R.host s x h, fun t x k h => R.weigh ((), ()) x k h⟩, ?_, ?_⟩
  · refine comp_steps (moves lv T) (toRedraw free T) Call.isOra _ (onBelow (!Still.Call.isOra ·)) (fun _ => true)
      (Count.bound G 1 1 1 1 1 1) (Count.bound G 0 0 1 1 1 1) (Still.Keygen.work G w) _ cnt.2.2.2.2.1 cnt.2.2.2.2.2
      (fun x s hx => host_calls marks_all lv s x hx) (fun x s hx => host_calls marks_msgs lv s x hx) ?_ ?_ ?_ ?_ ?_
    · rintro (y | z) t hy
      · exact calls_right' (Law.calls_iff.2 (est.host y t (by simpa using hy) trivial))
      · cases hy
    · rintro (y | z) t hy
      · cases y
        case ora z =>
          show Law.Calls _ (right ((toRedraw free T).host (.ora z) t)) _
          rw [ora]
          exact calls_right' (Law.calls_map.2 (calls_weigh_all (wora z) _))
        all_goals simp [Still.Call.isOra] at hy
      · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun i => calls_right' (Law.calls_mono (Law.calls_iff.2 (est.first i)) sw)
    · exact fun x t => calls_right' (Law.calls_mono (est.last x t trivial) sw)
    · have h2 : Count.bound G 1 1 1 1 1 1 ≤ 6 * G.n + 10 := by simp only [Count.bound]; omega
      have h3 : Count.bound G 0 0 1 1 1 1 ≤ 2 := by simp only [Count.bound]; omega
      have h4 := Nat.mul_le_mul h3 (le_refl (Still.Keygen.work G w))
      have h5 := Still.Keygen.Shell.le_work (G := G) w
      simp only [work]; omega
  · refine comp_steps (moves lv T) (toRedraw free T) Call.isOra _ (onBelow fun y => Light y || Loads y) (fun _ => false)
      0 (Count.bound G 0 0 1 1 0 0) 1 1 cnt.2.2.2.2.1 cnt.2.2.2.2.2 (fun x s _ => calls_false _)
      (fun x s hx => host_calls marks_sign lv s x hx) ?_ ?_ ?_ ?_ (by simp only [Count.bound]; omega)
    · rintro (y | z) t hy
      · have : y.isOra = false := by cases y <;> simp_all [Light, Loads, Still.Call.isOra]
        exact calls_right' (Law.calls_iff.2 (esg.host y t (by simpa using this) trivial))
      · cases hy
    · rintro (y | z) t hy
      · cases y
        case ora z =>
          show Law.Calls _ (right ((toRedraw free T).host (.ora z) t)) _
          rw [ora]
          exact calls_right' (Law.calls_map.2 (calls_weigh_none (wora z) _))
        case adopt r q l => exact calls_right' (redraw_quiet free _ rfl t)
        case spare n o q => exact calls_right' (redraw_quiet free _ rfl t)
        all_goals simp [Light, Loads] at hy
      · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun i => calls_right' (Law.calls_iff.2 (esg.first i))
    · exact fun x t => calls_right' (esg.last x t trivial)
omit M in
theorem made_strip (L : Scheme) (d : L.Sig) (j : ℕ) {ok : Clause} : Made (strip L d) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 j False ok :=
  ⟨fun _ _ => .ret none, fun _ => True, ⟨nofun, nofun⟩, strip_steps L d _ 0 fun _ => le_rfl, fun _ _ => trivial, False.elim⟩
theorem made_moved (fit : Keygen.Fit T C' ld w) (i : HonestParty G) (d : G.W.identity.Sig) {j : ℕ} (hj : 1 ≤ j) {ok : Clause} :
    Made (((moves lv T).comp (toRedraw free T)).comp ((toSigner G.W.identity i).comp (strip G.W.identity d))) Call.isOra (fun _ => false)
      (fun _ => ((), (), ())) (fun _ => True) (fun _ => 1) (work G w) j False ok := by
  obtain ⟨a, b, c⟩ := movedShape free lv fit
  obtain ⟨ans, Inv, r, s, -⟩ := made_signer (ok := ok) G.W.identity i j
  have s' : (toSigner G.W.identity i).Steps (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) 0 := by
    refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
    simp only [toSigner]; split
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  exact (Made.comp tools lasts hj (fits := fun _ => True) ⟨_, _, a, b, c, fun _ _ => trivial, False.elim⟩
    (Made.comp tools lasts hj (fits := fun _ => True) ⟨ans, _, r, s', signer_steps _ i, fun _ _ => trivial, False.elim⟩
      (made_strip G.W.identity d j))).mono (by simp) fun _ _ => trivial
omit M in
theorem asks_tail (L : Scheme) {ι : Type} [Fintype ι] (i : ι) (d : L.Sig) {X n} (s : Sends (fun _ => false) X n) (y) :
    Law.Calls (fun _ => true) ((strip L d).run ((toSigner L i).run X) y) (n + 4) := by
  obtain ⟨_, b⟩ := (made_signer (ok := fun _ _ _ => True) L i 1).reads
  obtain ⟨_, e⟩ := (made_strip (ok := fun _ _ _ => True) L d 1).reads
  exact Law.calls_mono (sends_on tools e (strip_steps _ d _ 1 fun _ => le_rfl) (sends_on tools b (signer_steps _ i) s) y) (by omega)
theorem sends_moved (fit : Keygen.Fit T C' ld w) {A : Attacker T} {N} (s : Sends Call.isOra A N) :
    Sends (fun _ => false) ((toRedraw free T).run ((moves lv T).run A)) (N + 2) := by
  obtain ⟨a, -, c⟩ := movedShape free lv fit
  have := sends_on tools a c s
  rwa [tools.composes, one_mul] at this
omit M in
theorem leads_rec (T : Signer G) (j : ℕ) {ok : Clause} :
    Leads (Whole.toRec T) Call.isOra Call.isOra (fun _ => ()) (fun _ => True) id 0 1 j False ok := by
  have s (c : Call T ⊕ Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) :
      (Whole.toRec T).Steps Call.isOra c (fun _ => True) n := ⟨fun _ => trivial, fun x s o _ => ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  refine ⟨fun _ x => call (Sum.inl x), _, ⟨fun _ x o => ?_, fun _ x k o => weigh_below o le_rfl⟩,
    s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], s _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
  cases x <;> first | rfl | cases o
omit M in
theorem rec_pass {A : Attacker T} {N} (hN : Sends Call.isOra A N) : Sends Call.isOra ((Whole.toRec T).run A) N ∧
    ∀ v : Gains, v.Bounds Call.isOra A → v.Bounds Call.isOra ((Whole.toRec T).run A) := by
  have : Nonempty (Whole.toRec T).σ := ⟨none⟩
  have p := tools.passes _ _ _ _ _ _ _ _ (Whole.toRec T) _ _ _ Whole.Halving.rec_profile
  have o (m) := tools.owns _ _ _ _ _ _ _ _ (Whole.toRec T) _ m A N hN
  refine ⟨p.2.1 A N ((o _).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m n => by
    cases x <;> first | exact (n rfl).elim | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩), fun v hv => ?_⟩
  have := p.1 ‹_› A v 0 ((o _).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m n => ?_, fun _ _ _ => trivial⟩) hv
  · simpa only [Gains.under, id, mul_zero, add_zero] using this
  · cases x <;> first | exact (n rfl).elim | exact ⟨le_rfl, fun _ => le_rfl⟩
attribute [local irreducible] Layer.run in
open Rime.Estimates.Bound (Asks) in
theorem asks (fit : Keygen.Fit T C' ld w) (i : HonestParty G) (d : G.W.identity.Sig) :
    Asks (forger T i d) Call.isOra (· + 6) ∧ Asks (forgerHeads T i d) Call.isOra (· + 6) := by
  refine ⟨fun A N s y => ?_, fun A N s y => ?_⟩
  · have := asks_tail G.W.identity i d (sends_moved false 7 fit s) y
    unfold forger Still.Identity.forger
    generalize (toRedraw false T).run _ = X at this ⊢
    exact this
  · have := asks_tail G.W.identity i d (sends_moved true 0 fit (rec_pass s).1) y
    unfold forgerHeads Still.Identity.forger
    generalize (toRedraw true T).run _ = X at this ⊢
    exact this
open Rime.Estimates.Bound (Solver) in
theorem solvers (fit : Keygen.Fit T C' ld w) (i : HonestParty G) (d : G.W.identity.Sig) :
    let E := (toSigner G.W.identity i).comp (strip G.W.identity d); let D := Wide.toMat T
    let F := ((toStill T).comp (toRedraw false T)).comp E
    let H := (Whole.toRec T).comp (((moves 0 T).comp (toRedraw true T)).comp E)
    Bound.Solver F Call.isOra (fun _ => false) (forger T i d) (fun _ => ((), (), ())) (fun _ => True) 1 (work G w) False ∧
    Bound.Solver H Call.isOra (fun _ => false) (forgerHeads T i d) (fun _ => ((), (), (), ())) (fun _ => True) 1 (2 * work G w) False ∧
    Bound.Solver (D.comp F) Wide.mark (fun _ => false) (fun A => forger T i d (D.run A)) (fun _ => ((), (), (), ())) (fun _ => True) 2
      (2 * work G w + 1) False ∧
    Bound.Solver (D.comp H) Wide.mark (fun _ => false) (fun A => forgerHeads T i d (D.run A)) (fun _ => ((), (), (), (), ()))
      (fun _ => True) 2 (4 * work G w + 1) False := by
  have r {j} (hj : 1 ≤ j) := (Made.comp tools lasts hj (leads_rec (ok := fun _ _ _ => True) T j) (made_moved true 0 fit i d hj)).mono
    (w' := 2 * work G w) (fits' := fun _ => True) (by simp) fun _ _ => trivial
  refine ⟨(made_moved false 7 fit i d le_rfl).solver tools (fun A => ?_) rfl False.elim, (r le_rfl).solver tools (fun A => ?_) rfl False.elim,
    ((Made.comp tools lasts (j := 2) one_le_two (Wide.leads_mat T 2) (made_moved false 7 fit i d one_le_two)).mono (by simp; omega)
      fun _ _ => trivial).solver tools (fun A => ?_) rfl False.elim,
    ((Made.comp tools lasts (j := 2) one_le_two (Wide.leads_mat T 2) (r one_le_two)).mono (by simp; omega)
      fun _ _ => trivial).solver tools (fun A => ?_) rfl False.elim⟩
  all_goals simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _, forger, forgerHeads, Still.Identity.forger]
open Rime.Estimates.Bound (Flat flat_laws flat_none) in
theorem flats (h : Bound.Flat T.law) (i : HonestParty G) (d : G.W.identity.Sig) : let E := (toSigner G.W.identity i).comp (strip G.W.identity d)
    Bound.Flat (((toStill T).comp (toRedraw false T)).comp E).ν ∧ Bound.Flat ((Whole.toRec T).comp (((moves 0 T).comp (toRedraw true T)).comp E)).ν :=
  have o := flat_laws (flat_laws (flat_spot (G := G)) (flat_low h)) (flat_laws (flat_none (toSigner G.W.identity i).ν) (flat_none (strip G.W.identity d).ν))
  ⟨o, flat_laws (flat_none _) o⟩
attribute [local irreducible] Layer.run Bound.Solver Asks Bound.Flat in
theorem forgers : Rows := fun ρ hρ W C' ld _ f _ i d =>
  have fit := fitFlags hρ f
  have a := solvers fit i d
  have b := flats (flat_masked ρ W) i d
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, (asks fit i d).1, (asks fit i d).2, b.1, b.2⟩
end Rime.Estimates.Repair.Identity
