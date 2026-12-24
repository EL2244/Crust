import Graupel.Keygen.Quantum.Statement.Tosses
import MoulinUnaided.Proof.EngineWire.Tags
import Common.Tools.OracleTable
/-! # The real tosses with G as an oracle are those with tables in the state -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Channels Classical Function Finset
variable {P : Plan}

/-- The state whose three tables are read from the table T of the oracle. -/
def joined (z : State P) (T : Tab (Hash.Ans P)) : State P :=
  { z with com := fun p => T (.commit p.1 p.2.1 p.2.2), toss := fun p => T (.toss p.1 p.2), crs := fun m => T (.crs m) }
theorem pure_law {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (a : α) (s : σ) (f : α × σ → β) :
    PMF.pure (f (a, s)) = (lawWith h (pure a) s).map f := (PMF.pure_map ..).symm
theorem hash_joined (x : Hash P) (z : State P) (T) : hash x (joined z T) = (ro law x T).map fun r => (r.1, joined z r.2) := by
  have read {X Y : Type} (e : X → Hash P) (inj : Injective e) (c : ∀ p, Option (Hash.Ans P (e p)) → Option Y) (x : X) (y) :
      update (fun p => c p (T (e p))) x (c x y) = fun p => c p (update T (e x) y (e p)) := funext fun p => by
    by_cases w : p = x
    · subst w; rw [update_self, update_self]
    · rw [update_of_ne w, update_of_ne (inj.ne w)]
  rcases h : T x with _ | y
  · rw [ro_none _ h, PMF.map_comp]
    rcases x with ⟨s, j, r⟩ | ⟨s, m⟩ | m <;> rw [hash, value_none_r _ (by exact h), PMF.map_comp] <;>
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_) <;> simp only [Function.comp, joined] <;> congr 1 <;>
      first
        | exact funext fun p => (update_of_ne (by simp) ..).symm
        | exact read (fun p : P.S × P.Id × P.Rnd => .commit p.1 p.2.1 p.2.2) (fun _ _ w => by simp_all [Prod.ext_iff]) (fun _ v => v) _ (some y)
        | exact read (fun p : P.S × P.M => .toss p.1 p.2) (fun _ _ w => by simp_all [Prod.ext_iff]) (fun _ v => v) _ (some y)
        | exact read .crs (fun _ _ => Hash.crs.inj) (fun _ v => v) _ (some y)
  · rw [ro_some _ h, PMF.pure_map]
    rcases x with ⟨s, j, r⟩ | ⟨s, m⟩ | m <;> rw [hash, value_some_r _ (by exact h), PMF.pure_map]
theorem total_joined (s k r) (l : List P.Id) (m) (z : State P) (T) : Tosses.total s k r l m (joined z T) =
    (lawWith (ro law) (total call s k r l m) T).map fun y => (y.1, joined z y.2) := by
  induction l generalizing m T with
  | nil => exact pure_law (ro law) (some m) T fun y => (y.1, joined z y.2)
  | cons j l ih =>
    rw [Tosses.total, total, lawWith_call_seq, hash_joined, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    dsimp only [Function.comp]
    split
    exacts [ih .., pure_law (ro law) none y.2 fun y => (y.1, joined z y.2)]
theorem expand_joined (s m) (z : State P) (T) : Tosses.expand s m (joined z T) =
    (lawWith (ro law) (expand call s m) T).map fun y => (y.1, joined z y.2) := by
  rw [Tosses.expand, expand, lawWith_call_seq, hash_joined, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  dsimp only [Function.comp]
  split
  · rw [hash_joined, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl
  · rw [lawWith_map, lawWith_pure, PMF.pure_map, PMF.pure_map]
/-- No commitment is late, and no toss is settled. -/
def Plain (z : State P) : Prop := (∀ p c, z.vowed p ≠ some (c, none)) ∧ ∀ s, z.done s = none
theorem host_joined (x : Call P) {z : State P} (u : Plain z) (T) :
    host true x (joined z T) = (under (ro law) real x (z, T)).map fun r => (r.1, joined r.2.1 r.2.2) := by
  rw [under, PMF.map_comp]
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · rw [host, real, hash_joined, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · rw [host, real, show (joined z T).vowed = z.vowed from rfl]
    cases z.vowed (s, j) with
    | some c => dsimp only; rw [lawWith_pure, PMF.pure_map]; rfl
    | none =>
      dsimp only
      rw [if_pos (.inl rfl), Tosses.vow, vow, lawWith_sample_seq, PMF.map_bind]
      refine congrArg _ (funext fun x => ?_)
      rw [lawWith_sample_seq, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      rw [lawWith_call_seq, hash_joined, PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun y => ?_)
      dsimp only; rw [lawWith_pure, PMF.pure_map]; rfl
  · rw [host, real, show (joined z T).vowed = z.vowed from rfl, lawWith_pure, PMF.pure_map]
    rcases h : z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [rfl, absurd h (u.1 _ _), rfl]
  · rw [host, real, total_joined, lawWith_seq, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    dsimp only [Function.comp]
    rw [show (joined z y.2).done s = none from u.2 s, lawWith_map, PMF.map_comp]
    rcases y with ⟨_ | m, T'⟩
    · dsimp only [Option.elim]; rw [lawWith_pure, PMF.pure_map]; rfl
    · exact expand_joined ..
theorem leaves_law {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {I : α → Prop} {p : Prog Q R α} (u : Leaves I p) (s) :
    ∀ r ∈ (lawWith h p s).support, I r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (u b) s r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (u _) _ r hb
theorem plain_real (x : Call P) {z : State P} (u : Plain z) (T) : ∀ r ∈ (under (ro law) real x (z, T)).support, Plain r.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · obtain ⟨b, -, rfl⟩ := mem_lawWith_map.1 hy
    exact u
  · refine leaves_law (I := fun y : _ × State P => Plain y.2) (p := real (.commit s j) z) ?_ _ y hy
    rw [real]; split
    · exact u
    · refine fun _ _ _ => ⟨fun p c => ?_, u.2⟩
      by_cases e : p = (s, j)
      · subst e; simp
      · exact (update_of_ne e ..).trans_ne (u.1 p c)
  · rw [mem_lawWith_pure.1 hy]; exact u
  · obtain ⟨a, -, hb⟩ := mem_lawWith_seq.1 hy
    obtain ⟨b, -, rfl⟩ := mem_lawWith_map.1 hb
    exact u
theorem win_joined (A : Prog (Call P) (Call.Ans P) Prop) : ∀ z T, Plain z → win (host true) A (joined z T) = win (under (ro law) real) A (z, T) := by
  induction A with
  | ret a => exact fun _ _ _ => (win_ret ..).trans (win_ret ..).symm
  | draw q k ih => exact fun z T u => (win_draw ..).trans (.trans (mean_congr _ fun b _ => ih b z T u) (win_draw ..).symm)
  | ask x k ih =>
    intro z T u
    rw [win_ask, win_ask, host_joined x u, mean_map]
    exact mean_congr _ fun r hr => ih _ _ _ (plain_real x u T r hr)
theorem ties : Ties := fun P A => by
  rw [realChance, Env.pr_eq_mean, wins_eq_r]
  refine congrArg _ ((mean_pure ..).trans ?_)
  refine (mean_lawWith_map (ro law) _ _ _ _).trans ((mean_lawWith_serve ..).trans ?_)
  exact (win_joined A (.init P) (fun _ => none) ⟨nofun, fun _ => rfl⟩).symm
end MoulinUnaided.EngineWire.Tosses.Lifted
