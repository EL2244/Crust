import Rime.BoundSessions.Proof.KeyGeneration.ShellCorr
import Rime.Proof.KeyGeneration.ShellRunGo
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open eo eo_lift eo_map ev ev_bind ev_fixed ev_map)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G)
@[simp] theorem eo_up (p : Low T α) : eo g (up p) = ev g p := eo_lift ..
@[simp] theorem eo_got (o : Option α) : eo g (got (T := T) o) = o := by cases o <;> rfl
theorem eo_must {p : Prop} (h : p) : eo g (must (T := T) p) = some () := by simp [must, h]
@[simp] theorem eo_discard (p : Act T α) : eo g (discard p) = (eo g p).map fun _ => () := by
  rw [show discard p = (fun _ => ()) <$> p from rfl, eo_map]
theorem read_zero (s : Box' T) (x : Point G) : read C' ld 0 s x = base (.h x) := by
  cases x <;> simp only [read, readImage] <;> (try split) <;> first | rfl | simp_all
theorem ask_zero (s : Box' T) (z : Ora T) : ask C' ld 0 s z = base z := by
  cases z <;> simp [ask, read_zero]
def wr (p : W T α) (s : Box' T) : Option (α × Box' T) :=
  (ev g (p.run.serve (answer C' ld 0) s)).bind fun r => r.1.map (·, r.2)
variable {g C' ld}
theorem wr_fixed {p : W T α} {s s' : Box' T} {a : α} (h : wr g C' ld p s = some (a, s')) :
    fixed g (p.run.serve (answer C' ld 0) s) = PMF.pure (some a, s') := by
  unfold wr at h
  rcases e : ev g (p.run.serve (answer C' ld 0) s) with _ | ⟨_ | b, t⟩ <;> rw [e] at h <;> cases h
  exact ev_fixed g e
theorem ev_serve_bind (p : Mid T α) (f : α → Mid T β) (s : Box' T) : ev g ((p >>= f).serve (answer C' ld 0) s) =
    (ev g (p.serve (answer C' ld 0) s)).bind fun r => ev g ((f r.1).serve (answer C' ld 0) r.2) :=
  (congrArg (ev g) (Law.serve_bind ..)).trans (ev_bind g _ _)
theorem wr_bind (p : W T α) (f : α → W T β) (s : Box' T) :
    wr g C' ld (p >>= f) s = (wr g C' ld p s).bind fun r => wr g C' ld (f r.1) r.2 := by
  unfold wr
  rw [show (p >>= f).run = p.run >>= fun | some a => (f a).run | none => pure none from rfl, ev_serve_bind]
  rcases ev g (p.run.serve (answer C' ld 0) s) with _ | ⟨_ | b, t⟩ <;> rfl
theorem wr_then {p : W T α} {f : α → W T β} {s s' : Box' T} {a : α} (h : wr g C' ld p s = some (a, s')) :
    wr g C' ld (p >>= f) s = wr g C' ld (f a) s' := by rw [wr_bind, h]; rfl
@[simp] theorem wr_pure (a : α) (s : Box' T) : wr g C' ld (pure a) s = some (a, s) := rfl
theorem wr_map (f : α → β) (p : W T α) (s : Box' T) : wr g C' ld (f <$> p) s = (wr g C' ld p s).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, wr_bind]; cases wr g C' ld p s <;> rfl
theorem wr_keep {p : Prop} (h : p) (s : Box' T) : wr g C' ld (keep p) s = some ((), s) := by simp [keep, h]
theorem wr_mapM {l : List ι} {f : ι → W T α} {v : ι → α} {s : Box' T} (h : ∀ j ∈ l, wr g C' ld (f j) s = some (v j, s)) :
    wr g C' ld (l.mapM f) s = some (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, wr_then (h a (by simp)), wr_then (ih fun j hj => h j (by simp [hj]))]; rfl
theorem wr_forM {l : List ι} {f : ι → W T Unit} {s : Box' T} (h : ∀ j ∈ l, wr g C' ld (f j) s = some ((), s)) :
    wr g C' ld (l.forM f) s = some ((), s) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [show (a :: l).forM f = f a >>= fun _ => l.forM f from rfl, wr_then (h a (by simp)), ih fun j hj => h j (by simp [hj])]
theorem ev_refuse {s : Box' T} (o : Open s) (x : Op T) {r : x.Value × Box' T} (h : eo g (act C' ld 0 s x) = some r) :
    ev g (refuse C' ld 0 s x) = some (some r.1, r.2) := by
  unfold eo at h
  rw [refuse, if_neg (not_or.2 o), ev_map]
  rcases e : ev g (act C' ld 0 s x).run with _ | _ | b <;> rw [e] at h <;> cases h
  rfl
theorem wr_op {s : Box' T} (o : Open s) (x : Op T) {r : x.Value × Box' T} (h : eo g (act C' ld 0 s x) = some r) {p : W T x.Value}
    (e : p.run.serve (answer C' ld 0) s = refuse C' ld 0 s x >>= pure) : wr g C' ld p s = some r := by
  rw [wr, e, bind_pure, ev_refuse o x h]; rfl
theorem won_stays (p : Mid T α) (s : Box' T) (h : s.won) : ∀ y ∈ (fixed g (p.serve (answer C' ld 0) s)).support, y.2.won := by
  induction p generalizing s with
  | ret a => intro y hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact h
  | draw q k ih => intro y hy; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; exact ih b s h y hb
  | ask x k ih =>
    have : ∃ r, ev g (answer C' ld 0 x s) = some (r, s) := by
      cases x
      case pub z => exact ⟨g (.inl z), by rw [answer, ask_zero, ev_map]; rfl⟩
      all_goals exact ⟨none, by simp only [answer, refuse, h, or_true, if_true]; rfl⟩
    obtain ⟨r, e⟩ := this
    intro y hy
    rw [show (Prog.ask x k).serve (answer C' ld 0) s = answer C' ld 0 x s >>= fun r => (k r.1).serve (answer C' ld 0) r.2 from rfl,
      Hop.fixed_bind, ev_fixed g e, PMF.pure_bind] at hy
    exact ih r s h y hy
end Rime.BoundSessions.Keygen.Shell.On
