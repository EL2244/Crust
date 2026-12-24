-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.AfterTurn`.
import MoulinMajority.Adaptive.Static.Proof.Redraw.AfterPass
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Later
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Check (back back_cons back_lt back_none setBack_cons lookup_setBack)
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {w : World G} {a b : PrepRun G} {c k n n' : ℕ} {κ : PrepResult G}
  {I J : SessionId G} {v : Party G → OutputShares} {ω ω' : Draw G}

def reset (l : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) (v : Party G → OutputShares) : List (SessionId G × (Party G → OutputShares)) :=
  l.map fun y => if y.1 = I then (I, v) else y
theorem reset_keys (l : List (SessionId G × (Party G → OutputShares))) : (reset l I v).map (·.1) = l.map (·.1) := by
  rw [reset, List.map_map]
  exact List.map_congr_left fun y _ => by simp only [Function.comp]; split_ifs with e <;> simp [e]
theorem lookup_reset (l : List (SessionId G × (Party G → OutputShares))) :
    (reset l I v).lookup J = if J = I then (l.lookup J).map fun _ => v else l.lookup J := by
  induction l with
  | nil => simp [reset]
  | cons y l ih =>
    obtain ⟨y₁, y₂⟩ := y
    rw [reset, List.map_cons, ← reset]
    by_cases e : y₁ = I <;> by_cases e' : J = y₁ <;> simp_all [List.lookup_cons, beq_false_of_ne]
theorem reset_append (l : List (SessionId G × (Party G → OutputShares))) (u : Party G → OutputShares) :
    reset (l ++ [(J, u)]) I v = reset l I v ++ [if J = I then (I, v) else (J, u)] := by simp [reset]
theorem reset_none {l : List (SessionId G × (Party G → OutputShares))} (h : l.lookup I = none) : reset l I v = l := by
  refine (List.map_congr_left fun y hy => if_neg ?_).trans (List.map_id l)
  rintro rfl
  simpa using List.lookup_eq_none_iff.1 h y hy
theorem countP_reset (l : List (SessionId G × (Party G → OutputShares))) (m : ℕ) (q : SessionId G → Bool) :
    ((reset l I v).take m).countP (q ·.1) = (l.take m).countP (q ·.1) := by
  have e (l : List (SessionId G × (Party G → OutputShares))) : (l.take m).countP (q ·.1) = ((l.map (·.1)).take m).countP q := by
    rw [← List.map_take, List.countP_map]; rfl
  rw [e, e, reset_keys]
variable (k I v ω) in
def turn (w : World G) : World G := { w.put k ω with committed := reset w.committed I v }
variable (k I v ω) in
def moved {β : Type} (y : β × World G) : β × World G := (y.1, turn k I v ω y.2)
theorem turn_with (l : List (PrepRun G)) (τ : List (Tag G)) : turn k I v ω { w with runs := l, tags := τ } =
    { turn k I v ω w with runs := l.map (w.putRun k ω), tags := τ } :=
  congrArg (fun r => World.mk r τ (w.put k ω).tables (reset w.committed I v)) (put_runs { w with runs := l, tags := τ } k ω)
theorem turn_set (τ : List (Tag G)) : turn k I v ω { w with runs := w.runs.set c b, tags := τ } =
    { turn k I v ω w with runs := (turn k I v ω w).runs.set c (w.putRun k ω b), tags := τ } := by
  rw [turn_with, List.map_set, ← put_runs]; rfl
theorem turn_get (c : ℕ) : (turn k I v ω w).runs[c]? = w.runs[c]?.map (w.putRun k ω) := post_put_get w k ω c
theorem turn_add (ne : J ≠ I) (u : Party G → OutputShares) : turn k I v ω (w.add J u) = (turn k I v ω w).add J u := by
  have e := reset_append (I := I) (J := J) (v := v) w.committed u
  rw [if_neg ne] at e
  exact congrArg (World.mk (w.put k ω).runs w.tags (w.put k ω).tables) e
theorem index_cons (lt : k < w.tables.length) (y : SessionId G × Table G) (d : Transcript G) :
    World.index { w with tables := y :: w.tables } d = some k ↔ w.index d = some k := by
  rw [index_eq, index_eq]
  rcases d.sid with _ | R
  · rfl
  · simp only [Option.bind_some, back_cons]
    rcases back w.tables R with _ | i
    · split_ifs <;> simp [lt.ne']
    · simp
theorem turn_cons (lt : k < w.tables.length) (y : SessionId G × Table G) : turn k I v ω { w with tables := y :: w.tables } =
    { turn k I v ω w with tables := y :: (turn k I v ω w).tables } := by
  have e : (World.put { w with tables := y :: w.tables } k ω).runs = (w.put k ω).runs := by
    rw [put_runs, put_runs]
    refine List.map_congr_left fun a _ => ?_
    exact if_congr (by simp only [World.Drew, index_cons lt]) rfl rfl
  have e' : (World.put { w with tables := y :: w.tables } k ω).tables = y :: (w.put k ω).tables := by
    rw [put_tables, put_tables, setBack_cons, if_neg lt.ne]
  exact congrArg₂ (fun r t => World.mk r w.tags t (reset w.committed I v)) e e'
theorem turn_own (hn : (w.tables.map (·.1)).Nodup) (hd : w.index b.transcript ≠ some k) : (turn k I v ω w).own b = w.own b := by
  have := put_own (ω := ω) w k hn b hd
  rwa [putRun_off hd] at this

variable (ρ U) in
abbrev on (n k : ℕ) (ω : Draw G) : Mode G (Laws U) := (withFirst ρ (firstOf ρ U n)).given k ω
variable (hn : n ∈ ({k, k + 1} : Set ℕ)) (hn' : n' ∈ ({k, k + 1} : Set ℕ)) (nd : (w.tables.map (·.1)).Nodup)
include hn hn' nd
theorem pass_turn (hd : w.index b.transcript ≠ some k) (off : b.transcript.sid ≠ some I) :
    (turn k I v ω' w).commit (on ρ U n' k ω') b κ = moved k I v ω' <$> w.commit (on ρ U n k ω) b κ := by
  rcases hJ : b.transcript.sid with _ | J
  · rw [pass_none _ _ hJ, pass_none _ _ hJ, map_pure]; rfl
  have ne : J ≠ I := fun e => off (e ▸ hJ)
  have entry (z : World G) (nd : (z.tables.map (·.1)).Nodup) (hd : z.index b.transcript ≠ some k) :
      (turn k I v ω' z).entryAt J b κ = z.entryAt J b κ := by
    simp only [World.entryAt, turn_own nd hd]
    simp only [turn, reset_keys, lookup_reset, if_neg ne]
    congr 1
    exact countP_reset z.committed _ (·.1 matches .keygen _)
  have first : (on ρ U n' k ω').firstCommit (turn k I v ω' w) b κ = (on ρ U n k ω).firstCommit w b κ :=
    (mode'_local ρ (redraw_local ρ) true n' w b κ ω' nd hd).trans (firstOf_agree hn' hn w b κ hd)
  rw [pass_eq _ _ hJ, pass_eq _ _ hJ, map_bind, World.firstAt, World.firstAt, first]
  have look : ((turn k I v ω' w).committed.lookup J).isSome = (w.committed.lookup J).isSome := by
    simp only [turn, lookup_reset, if_neg ne]
  rw [look]
  split_ifs
  · rw [pure_bind, pure_bind, entry w nd hd, Functor.map_map]; rfl
  · rw [bind_map_left, bind_map_left]
    refine bind_congr fun u => ?_
    have e := entry (w.add J u) nd hd
    rw [turn_add ne] at e
    rw [Functor.map_map]
    exact congrArg₂ (· <$> ·) (funext fun y => congrArg (y, ·) (turn_add ne u).symm) (congrArg _ e)
theorem settle_turn (hd : w.index b.transcript ≠ some k) (off : b.transcript.sid ≠ some I) (F : PreCommit G (PrepResult G)) :
    (turn k I v ω' w).settle (on ρ U n' k ω') c b F = moved k I v ω' <$> w.settle (on ρ U n k ω) c b F := by
  have set (b' : PrepRun G) (e : b'.transcript = b.transcript) (τ) : turn k I v ω' { w with runs := w.runs.set c b', tags := τ } =
      { turn k I v ω' w with runs := (turn k I v ω' w).runs.set c b', tags := τ } := by
    rw [turn_set, putRun_off (e ▸ hd)]
  cases F with
  | send s f =>
    rw [settle_fly, settle_fly, map_pure, World.flown, World.flown, turn_own nd hd]
    exact congrArg (fun z => pure (_, z)) (set { b with wait := some f, log := (s, s.body (w.own b)) :: b.log } rfl _).symm
  | fail => rw [settle_fail, settle_fail, map_pure]; exact congrArg (fun z => pure (_, z)) (set _ rfl _).symm
  | ask x _ => exact x.elim
  | done κ =>
    rw [settle_done, settle_done, ← pass_turn (w := { w with runs := w.runs.set c { b with result := some κ } })
      (b := { b with result := some κ }) hn hn' nd hd off]
    exact congrArg (World.commit · _ _ _) (set { b with result := some κ } rfl _).symm
theorem rest_turn {r p} (F : PreCommit G (PrepResult G)) (lt : k < w.tables.length)
    (hd : w.index ⟨a.transcript.task, r :: a.transcript.past⟩ ≠ some k) (off : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) :
    ((turn k I v ω' w).drawn (on ρ U n' k ω') ⟨a.transcript.task, r :: a.transcript.past⟩ >>= fun w₁ =>
      (if Draws a then (on ρ U n' k ω').dither w₁ (took a r) else pure a.own.2) >>= fun x =>
        w₁.settle (on ρ U n' k ω') c (heard a r p x) F) =
    moved k I v ω' <$> (w.drawn (on ρ U n k ω) ⟨a.transcript.task, r :: a.transcript.past⟩ >>= fun w₁ =>
      (if Draws a then (on ρ U n k ω).dither w₁ (took a r) else pure a.own.2) >>= fun x =>
        w₁.settle (on ρ U n k ω) c (heard a r p x) F) := by
  have tail (z : World G) (nd : (z.tables.map (·.1)).Nodup) (hd : z.index ⟨a.transcript.task, r :: a.transcript.past⟩ ≠ some k) :
      ((if Draws a then (on ρ U n' k ω').dither (turn k I v ω' z) (took a r) else pure a.own.2) >>= fun x =>
        (turn k I v ω' z).settle (on ρ U n' k ω') c (heard a r p x) F) = moved k I v ω' <$>
      ((if Draws a then (on ρ U n k ω).dither z (took a r) else pure a.own.2) >>= fun x =>
        z.settle (on ρ U n k ω) c (heard a r p x) F) := by
    have e : (on ρ U n' k ω').dither (turn k I v ω' z) (took a r) = (on ρ U n k ω).dither z (took a r) := by
      have i : (turn k I v ω' z).index (took a r).transcript = z.index (took a r).transcript := put_index z k ω' _
      have hd' : z.index (took a r).transcript ≠ some k := hd
      simp only [Mode.given, i, hd', if_false]; rfl
    rw [e, map_bind]
    exact bind_congr fun x => settle_turn hn hn' nd (b := heard a r p x) hd off F
  unfold World.drawn
  rcases e : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | R
  · simp only [pure_bind]; exact tail w nd hd
  have look : (turn k I v ω' w).tables.lookup R = w.tables.lookup R := by
    show (w.put k ω').tables.lookup R = _
    rw [put_tables, lookup_setBack _ nd, if_neg (by rwa [index_eq, e] at hd)]
  simp only [look]
  by_cases h : (w.tables.lookup R).isSome
  · simp only [if_pos h, pure_bind]; exact tail w nd hd
  rw [if_neg h, if_neg h]
  have t : (on ρ U n' k ω').table (turn k I v ω' w) = (on ρ U n k ω).table w := by
    have : (turn k I v ω' w).tables.length = w.tables.length := put_tables_length w k ω'
    simp only [Mode.given, this, lt.ne', if_false]; rfl
  rw [t, bind_map_left, bind_map_left, map_bind]
  refine bind_congr fun T => ?_
  rw [← turn_cons lt]
  refine tail _ (List.nodup_cons.2 ⟨fun m => ?_, nd⟩) (mt (index_cons lt _ _).1 hd)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  simpa using List.lookup_eq_none_iff.1 (Option.not_isSome_iff_eq_none.1 h) y hy
end MoulinMajority.Adaptive.Later
