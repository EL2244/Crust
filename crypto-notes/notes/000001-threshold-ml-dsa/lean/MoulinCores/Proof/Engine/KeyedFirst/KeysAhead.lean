import MoulinCores.Proof.Engine.KeyedFirst.KeysLate

/-! # First kind on keys: own keys may be drawn ahead -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table With Desk look cover testing)
open SeedEngine.Keyed.Proof
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts)
open First.Stack (move isAfter Keeps dress unname releases_sender anyDraws)
open Run.Swap (lift serve_quiet aside_serve)
open Run.Stack (Firm Step keysOf derive_eq known_step map_congr_leaves serve_stacked blend)
open Client (Owned)
attribute [local instance] anyDraws
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  {L : Later K} {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} {w : K.Lots Z}
  (ν : Vec 5 Short → PMF Pair) (N : Counts) {o : p.Party → L.Key} (key : Key)
  {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) {pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)}
  {ans : (z : L.Key × Pad p F.Dg) → Prog Q A (z.2.Val F.rings)}
theorem sample_update {ι V : Type} [DecidableEq ι] [Fintype ι] [Fintype V] [Nonempty V] (j : ι) (f : (ι → V) → Prog Q A α) :
    (sample (unif (ι → V)) >>= f).Same (sample (unif V) >>= fun v => sample (unif (ι → V)) >>= fun g => f (update g j v)) := fun σ h s => ext_mean fun φ => by
  simp only [mean_lawWith_sample_seq]
  convert mean_unif_update (Y := fun _ : ι => V) j _
variable (L) in
/-- The host of the run. -/
def live : (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) → Home L → Code B RB L (Reply K RB c × Home L)
  | .inl z, s => (·, s) <$> outer (.inr z)
  | .inr x, s => turn panel L ν N key x s
theorem send_keys (s : Home L) (r j l) : Leaves (fun m => m.2.keys = s.keys) (s.send (B := B) (RB := RB) panel key r j l) := Ends.seq _ fun _ => Ends.seq _ fun _ => rfl
theorem turn_keys (x : Turn F (K.Post B)) (s : Home L) : Leaves (fun r => r.2.keys = s.keys) (turn (RB := RB) panel L ν N key (.inl x) s) := by
  have plain (x : Turn F (K.Post B)) : Leaves (fun r => r.2.keys = s.keys) (plain (RB := RB) panel L ν N key x s) := Ends.map _ fun _ => rfl
  rcases x with z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, reply⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> simp only [turn]
  case collect =>
    refine Ends.bind (plain (.collect j n fun _ => {})) fun r y => ?_
    split
    exacts [Ends.seq _ fun _ => y, y]
  case late =>
    split
    · refine Ends.seq _ fun r => ?_
      split
      exacts [Ends.bind (send_keys panel key _ _ _ _) fun _ y => y, Ends.seq _ fun _ => rfl, rfl]
    · rfl
  case deposit =>
    split
    exacts [Ends.seq _ fun _ => rfl, rfl]
  case answer =>
    split
    · split
      exacts [rfl, Ends.map' (send_keys panel key _ _ _ _) fun _ y => y]
    · rfl
  all_goals exact Ends.map _ fun _ => rfl
/-- A party that holds its keys draws no own key again. -/
theorem ahead_update (x : Caller K B RB α) (j v) {s : Home L} (h : s.keys j ≠ none) :
    x.serve (ahead panel L ν N (update o j v) key) s = x.serve (ahead panel L ν N o key) s := by
  induction x generalizing s with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b h)
  | ask c k ih =>
    have e : ahead (RB := RB) panel L ν N (update o j v) key c s = ahead panel L ν N o key c s ∧
        Leaves (fun r => r.2.keys j ≠ none) (ahead (RB := RB) panel L ν N o key c s) := by
      rcases c with z | x | i
      · exact ⟨rfl, Ends.map _ fun _ => h⟩
      · exact ⟨rfl, Ends.mono (turn_keys panel ν N key x s) fun _ y => y ▸ h⟩
      · simp only [ahead]
        split
        · next y =>
          have : j ≠ i := by rintro rfl; exact h y
          exact ⟨by rw [update_of_ne this.symm], Ends.map _ fun _ => by simpa only [update_of_ne this] using h⟩
        · exact ⟨rfl, h⟩
    rw [ask_eq, serve_seq, serve_seq, serve_call, serve_call, e.1]
    exact Ends.congr e.2 fun r y => ih r.1 y
theorem live_same (x : Caller K B RB α) (s : Home L) :
    (x.serve (live panel L ν N key) s).Same (sample (unif (p.Party → L.Key)) >>= fun o => x.serve (ahead panel L ν N o key) s) := by
  induction x generalizing s with
  | ret => exact (Same.sample_const _ _).symm
  | draw l k ih => exact (Same.right (sample l) fun b => ih b s).trans (Same.sample_swap _ _ _)
  | ask c k ih =>
    simp only [ask_eq, serve_seq, serve_call]
    have quiet (e : ∀ o, ahead (RB := RB) panel L ν N o key c s = live panel L ν N key c s) :
        (live panel L ν N key c s >>= fun r => (k r.1).serve (live panel L ν N key) r.2).Same
          (sample (unif (p.Party → L.Key)) >>= fun o => ahead panel L ν N o key c s >>= fun r => (k r.1).serve (ahead panel L ν N o key) r.2) := by
      simp only [e]
      refine .trans (.right _ fun r => ?_) (Same.sample_comm _ _ _).symm
      exact ih r.1 r.2
    rcases c with z | x | j
    · exact quiet fun _ => rfl
    · exact quiet fun _ => rfl
    by_cases h : s.keys j = none
    swap
    · exact quiet fun _ => (if_neg h).trans (if_neg h).symm
    simp only [live, turn, ahead, if_pos h, bind_map_left, LawfulMonad.bind_assoc, pure_bind]
    refine .trans (.right _ fun d => ?_) (Same.sample_comm _ _ _).symm
    refine (Same.right _ fun v => ih _ _).trans ?_
    rcases d with _ | d <;> simp only [Option.map_none, Option.map_some]
    · exact Same.sample_const _ _
    refine .trans ?_ (sample_update j fun o => (k (some d ≠ none)).serve (ahead panel L ν N o key) { s with keys := update s.keys j (some (d, o j)) }).symm
    refine .right _ fun v => .right _ fun o => .of_eq ?_
    rw [update_self, ahead_update panel ν N key _ j v (by simp)]
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
/-- **The run, with the own keys drawn ahead.** -/
theorem run_ahead : (run panel L ν N show' P).Same (sample (unif (p.Party → L.Key)) >>= fun o =>
    aside (fun _ => unif Out) (aside Table.law (within L show' P (ahead panel L ν N o)))) := by
  have e : run panel L ν N show' P = aside (fun _ => unif Out) (aside Table.law (within L show' P (live panel L ν N))) := by
    unfold run within
    congr! 8
    funext c s; cases c <;> rfl
  rw [e]
  refine Run.Swap.same_aside _ (Run.Swap.same_aside _ (y := sample (unif (p.Party → L.Key)) >>= fun o => within L show' P (ahead panel L ν N o)) ?_)
  refine .trans (.right _ fun key => .trans (.right _ fun y => ?_) (Same.sample_swap _ _ _)) (Same.sample_swap _ _ _)
  exact ((live_same panel ν N key (P y) {}).left _).trans (.of_eq (LawfulMonad.bind_assoc ..))

end MoulinCores.Run.First.Keyed
