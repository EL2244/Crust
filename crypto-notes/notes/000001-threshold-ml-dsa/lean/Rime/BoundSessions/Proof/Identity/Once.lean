import Rime.BoundSessions.Proof.Identity.OnceInv
import Rime.Proof.Identity.Once
open Common.Hop Rime.Keygen
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged via_self)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Identity.Once
export Rime.Identity.Once (Spot cost_serve leaves_and logger_grows)
end Rime.BoundSessions.Identity.Once
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Cost Fit HonestParty Shell.leaves_serve calls cost_call cost_map cost_via leaves_fmap leaves_serve serve_fst serve_still serve_via width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (leaves_fixed leaves_serve serve_then)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Identity.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell Rime.Tool
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} {C' : PieceSet G} {ld : Party G} {w : ℕ}
def twice (T : Signer G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (Keygen.Shell.law T) ((fun y => (y.1, y.2, ([] : List Spot))) <$> opening) (Law.nest (host outer marked) note)
    fun f s => (fun _ => decide (¬ s.2.Nodup)) <$> Keygen.Shell.found f s.1.1
theorem outer_note (p : Keygen.Low T α) (l : List Spot) : (p.via outer).serve note l = (·, l) <$> p := by
  rw [Keygen.serve_via, Keygen.serve_still (e := call) (fun _ => rfl), via_self]
theorem twice_eq (i : HonestParty G) (A : Attacker T) : (twice T).chance A =
    (lazy (Keygen.Shell.law T) ((fun r => decide (¬ r.2.Nodup)) <$> (played outer marked i A).serve note []) (fun _ => none) true).toReal := by
  rw [twice, chance_on]
  refine congrArg (fun p => (lazy (Keygen.Shell.law T) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun x => ?_))
  show Prog.serve _ _ _ >>= _ = _ <$> (Prog.serve _ _ _ >>= _).serve note []
  rw [Law.serve_serve, serve_then, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [closing, ← Hop.via_map, outer_note, Functor.map_map, Functor.map_map]
theorem late_le (i : HonestParty G) (A : Attacker T) : (game late i).chance A ≤ (game fresh i).chance A + (twice T).chance A := by
  have e : played call late i A = Prod.fst <$> (played outer marked i A).serve note [] := by
    rw [← played_stored, serve_fst (e := stored) fun y _ => by cases y <;> rfl]
  have u := once_le _ (bare_played i A) [] (fun _ => none) (fun _ => none) (fun _ _ => rfl) fun _ _ => rfl
  rw [played_new] at u
  rw [chance_game, chance_game, twice_eq i, e, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) (le_trans ?_ (add_le_add u le_rfl))
  rw [lazy_map, lazy_map, lazy_map, map_true, map_true, map_true, ← Hyb.avg_add]
  exact avg_le_avg fun r _ => by by_cases n : r.2.Nodup <;> cases r.1 <;> simp [indB, n]

theorem cost_host (fit : Keygen.Fit T C' ld w) (c : Call T) (t : St T) : Cost (host outer marked c t) (work G w) := by
  have rd (c : Call T) : Cost (read outer marked c t) (work G w) := by
    refine (cost_via (k := 1) (cost_map _ (cost_serve (fun y _ => ?_) (cnt_serve fit c t.1).1 _)) fun z => ?_).le (by omega)
    · cases y
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · split_ifs
      · exact cost_call _
      · unfold marked; split <;> exact cost_call _
  by_cases e : ∃ j x, c = .away j x
  · obtain ⟨j, x, rfl⟩ := e
    cases x with
    | ack gid y => rw [host_ack]; exact fun _ _ => rd _
    | round U k n ee y => rw [host_flight]; exact fun _ _ => rd _
    | certify z U pub n sc tl y => rw [host_close]; exact fun _ _ => rd _
    | reopen z U pub n b sg => rw [host_reopen]; exact rd _
    | run z r => rw [host_run]; trivial
  · rw [host_read _ _ _ fun j x k => e ⟨j, x, k⟩]; exact rd c
theorem twice_steps (fit : Keygen.Fit T C' ld w) : (twice T).Steps Call.isOra (onSide watch) (fun _ => True) (work G w) := by
  refine ⟨fun _ => spends_of (fun _ _ => trivial) (leaves_true _), fun x s _ _ => spends_of (calls_lower (cost_map _ (cost_serve
    (fun y _ => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (cost_host fit x s.1) _))) (leaves_true _), fun f s _ => ?_⟩
  have a : Law.Calls (fun _ => true) (Keygen.Shell.found f s.1.1) (G.width + 3) := low_signer (Keygen.Shell.found f s.1.1) ▸ calls_signer (cnt_found f s.1.1).1
  exact calls_lower ((cost_map _ a).le (by unfold work; nlinarith))
theorem twice_profile : (twice T).Profile Call.isOra (fun _ => false) fun _ => 1 := fun x s o => by
  cases x with
  | ora z => exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
  | _ => cases o

theorem read_inv {c : Call T} (o : ¬ c.isOra) (u : ∀ j x, c = .away j x → ∀ z r, x ≠ .run z r) (t : St T) (l g)
    (h : Inv t.1.1.runs (l, g)) :
    Leaves (fun r => Inv r.1.1.2.1.1.runs (r.1.2, r.2)) (((read outer marked c t).serve note l).serve (logger watch) g) := by
  have k := step_inv o u t h
  rw [both, Law.serve_serve] at k
  rw [read, if_neg o, Keygen.serve_via]
  generalize Prog.serve (logger watch) _ g = q at k ⊢
  induction q with
  | ret b => exact k
  | draw q f ih => exact fun b => ih b (k b)
  | ask z f ih => exact fun b => ih b (k b)
theorem host_inv {c : Call T} (o : ¬ c.isOra) (t : St T) (l g) (h : Inv t.1.1.runs (l, g)) :
    Leaves (fun r => Inv r.1.1.2.1.1.runs (r.1.2, r.2)) (((host outer marked c t).serve note l).serve (logger watch) g) := by
  by_cases e : ∃ j x, c = .away j x
  · obtain ⟨j, x, rfl⟩ := e
    have nr (x' : Away G) (u : ∀ z r, x' ≠ .run z r) : ∀ j' x'', Call.away (T := T) j x' = .away j' x'' → ∀ z r, x'' ≠ .run z r :=
      fun _ _ e => by cases e; exact u
    cases x with
    | ack gid y => rw [host_ack]; exact fun y => read_inv (c := .away j (.ack gid y)) o (nr _ fun _ _ u => by cases u) t l g h
    | round U k n ee y => rw [host_flight]; exact fun y => read_inv (c := .away j (.round U k n ee y)) o (nr _ fun _ _ u => by cases u) t l g h
    | certify z U pub n sc tl y =>
      rw [host_close]; exact fun y => read_inv (c := .away j (.certify z U pub n sc tl y)) o (nr _ fun _ _ u => by cases u) t l g h
    | reopen z U pub n b sg => rw [host_reopen]; exact read_inv (c := .away j (.reopen z U pub n b sg)) o (nr _ fun _ _ u => by cases u) t l g h
    | run z r => rw [host_run]; exact h
  · rw [host_read _ _ _ fun j x k => e ⟨j, x, k⟩]; exact read_inv o (fun j x k => (e ⟨j, x, k⟩).elim) t l g h
theorem twice_le (hc : ∀ x, Countable (T.A x)) (A : Attacker T) :
    ((twice T).logged Call.isOra watch fun b _ _ => b).chance A ≤
      ((twice T).logged Call.isOra watch fun _ _ l => ¬ Apart mark l).chance A := by
  have := countable_below hc
  refine on_le (Keygen.Shell.law T) (fun _ s t => s = t ∧ Inv s.1.1.1.1.runs (s.1.2, s.2))
    (fun g F F' h => avg_le_avg fun y hy => h _ _ _ ⟨rfl, leaves_fixed g (P := fun y => Inv y.2.1.1.1.1.runs (y.2.1.2, y.2.2)) ?_ y hy⟩)
    (fun g x s t F F' ⟨e, v⟩ h => ?_) (fun g f s t ⟨e, v⟩ => ?_) A
  · exact fun _ => ⟨nofun, fun _ => List.nodup_nil⟩
  · subst e
    refine avg_le_avg fun y hy => h _ _ _ ⟨rfl, leaves_fixed g (P := fun y => Inv y.2.1.1.1.1.runs (y.2.1.2, y.2.2)) ?_ y hy⟩
    split_ifs with o
    · cases x with
      | ora z => exact fun _ => v
      | _ => cases o
    · refine leaves_fmap ?_
      simp only [twice, Game.on, raise_lower, Law.nest]
      rw [map_eq_pure_bind, serve_then]
      exact leaves_bind (host_inv o s.1.1 s.1.2 s.2 v) fun _ k => k
  · subst e
    refine ((congrArg (· true) (fixed_map g ..)).trans (map_true ..)).trans_le (le_trans (avg_le_avg fun y hy => ?_)
      ((congrArg (· true) (fixed_map g ..)).trans (map_true ..)).ge)
    have u : Leaves (fun y => y.1 = decide (¬ s.1.2.Nodup) ∧ s.2 ⊆ y.2) ((raise ((twice T).last f s.1)).serve (logger watch) s.2) := by
      refine leaves_and (Shell.leaves_serve (P := (· = decide (¬ s.1.2.Nodup))) _ ?_ _) (logger_grows ..)
      simp only [twice, Game.on, raise_lower]
      exact leaves_map _ fun _ => rfl
    obtain ⟨a, b⟩ := leaves_fixed g u y hy
    by_cases n : s.1.2.Nodup
    · simp [indB, a, n]
    · have : ¬ Apart mark y.2 := fun k => n (v.2 fun p hp q hq => k p (b hp) q (b hq))
      exact (Hyb.ind_le _).trans_eq (congrArg indB (@decide_eq_true _ (propDecidable _) this)).symm
theorem _root_.Rime.BoundSessions.Identity.onces (tl : Tools) : Onces := fun G T C' ld w i A v N fit hv hN => by
  obtain ⟨a, b⟩ := tl.collides _ _ _ _ (twice T) Call.isOra watch A
  have c := (b v 1 (calls G w N) twice_profile hv).1 _ mark (1 / 2 ^ 512) (by positivity) (Keygen.Shell.spread .weak fun _ _ => True) |>.1
    ((tl.owns _ _ _ _ _ _ _ _ _ _ _ A N hN).1 _ _ (twice_steps fit))
  exact (late_le i A).trans (add_le_add le_rfl (a.symm.le.trans ((twice_le fit.count A).trans c)))
end Rime.BoundSessions.Identity.Once
