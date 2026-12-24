import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGame
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnlineFeed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (spentBy)
variable {g : Fix G} {K : Lens G} {t : Task G} {d : Dict G} {z z' : GameState G} {u : Shelf G} {us : Used G} {o o' : Origin G} {H H' : Path G} {i j : Party G}

/-! ## A batch, read through Sealed/Proof -/
/-- The origin of a batch to which its party is admitted. -/
def Batch' (o : Origin G) : Prop := isBatch o.t ∧ Admits o.x.i (mine o.recs o.x.i) o.t
theorem batch_of (b : isBatch o.t) (ok : o.t.Ok) (m : o.x.i ∈ everyone o.t) : Batch' o := ⟨b, admits b ok m⟩
/-- The transcript of a batch follows from the task and the common parts. -/
theorem script_batch (b : Batch' o) (b' : Batch' o') (et : o'.t = o.t) (e : H'.map (·.1) = H.map (·.1))
    (s : Sent W g K o H ∨ ready (runAt W g K o H).2) (s' : Sent W g K o' H' ∨ ready (runAt W g K o' H').2) :
    scriptOf (runAt W g K o' H').2 = scriptOf (runAt W g K o H).2 := by
  have len : H'.length = H.length := by simpa using congrArg List.length e
  have sent {o : Origin G} {H : Path G} (b : Batch' o) (s : Sent W g K o H) :
      scriptOf (runAt W g K o H).2 = some (OnBytes.Core.script o.t (H.map (·.1))) ∧ H.length < lockAt o.t + 2 := by
    rw [sent_batch b.1] at s; rw [run_batch b.1, ← flat_fst, ← flat_length]
    refine ⟨?_, s.short b.2⟩
    rcases s.cases b.2 with ⟨len, p, a, s, k, ba, tr, -⟩ | ⟨-, -, -, c, s, k, p, tr, -⟩
    · simp only [scriptOf, p, ba, tr, OnBytes.Core.script, List.length_map, if_pos len]
    · simp only [scriptOf, p, tr]
  have rdy {o : Origin G} {H : Path G} (b : Batch' o) (s : ready (runAt W g K o H).2) :
      scriptOf (runAt W g K o H).2 = some (OnBytes.Core.script o.t ((H.map (·.1)).drop (H.length - (lockAt o.t + 2)))) ∧ lockAt o.t + 2 ≤ H.length := by
    rw [run_batch b.1] at s ⊢; rw [← flat_fst, ← flat_length]
    obtain ⟨l, -, -, c, pool, p, tr, -⟩ := OnBytes.Core.ready_cases b.2 s
    exact ⟨by simp only [scriptOf, p, tr], l⟩
  rcases s with s | s <;> rcases s' with s' | s'
  · rw [(sent b s).1, (sent b' s').1, e, et]
  · have := (sent b s).2; have := (rdy b' s').2; rw [et] at this; omega
  · have := (sent b' s').2; have := (rdy b s).2; rw [et] at *; omega
  · rw [(rdy b s).1, (rdy b' s').1, e, len, et]

/-! ## Moves after the commit point -/
/-- A move on the run c that stores nothing. -/
structure Went (d : Dict G) (c : ℕ) (z z' : GameState G) : Prop where
  (tidy : Tidy d z') (early : z'.1 = z.1) (stored : z'.2.stored = z.2.stored) (grow : z.2.runs.length ≤ z'.2.runs.length) (tags : z.2.tags ⊆ z'.2.tags)
  late : ∀ e < z.2.runs.length, e ≠ c → z'.2.runs[e]? = z.2.runs[e]?
theorem Went.of {c} (mv : Moved none (some c) z z') (td : Tidy d z') (e : z'.1 = z.1) (st : z'.2.stored = z.2.stored) : Went d c z z' :=
  ⟨td, e, st, mv.grow, mv.tags', fun n l u => mv.late n l fun x => u (Option.some.inj x)⟩
theorem Went.refl (td : Tidy d z) (c) : Went d c z z := ⟨td, rfl, rfl, le_rfl, List.Subset.refl _, fun _ _ _ => rfl⟩
theorem on_sign (hG : G.Ok) (gd : Tidy d z) {a : Phase G} {a' c spent ts msg r₁} (ld : Loaded t i a) (rooted' : Sessions.Rooted a.transcript.past)
    (at' : z.2.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ (spend spent a) a') (w : a.wait = none) (ne : ts ≠ []) (up : ts.Pairwise (· < ·))
    (free : ∀ n ∈ ts, ¬ spent n ∧ ∀ pool ∈ a.result.join, pool.image n ≠ none)
    (bare : ∀ r ∈ (rooted r₁ a.transcript).past, r.request.1 = []) :
    ∃ L z' b b', rights g (deed (.sign c ts msg)) (d, z, u, us) = .pure (z.2.runs.length, { d with later := L }, z', u, us) ∧
    Went { d with later := L } c z z' ∧ z'.2.runs.length = z.2.runs.length + 1 ∧ z'.2.runs[c]? = some b ∧ OnBytes.Core.Late r₁ (spend (fun n => spent n ∨ n ∈ ts) a) b ∧
    z'.2.runs[z.2.runs.length]? = some b' ∧ OnBytes.Core.Late r₁ (phaseAt (formOf W) (ora g) t a ts msg []).2 b' ∧
    z'.2.tags = (i, rooted r₁ (phaseAt (formOf W) (ora g) t a ts msg []).2.transcript, 0) :: z.2.tags ∧
    ∀ F, spentBy F z'.2 ≤ spentBy F z.2 + if @Task.IsLeader (Bad.of F) G a.transcript.task i then ts.length else 0 := by
  obtain ⟨L, z', b, b', e, mv, td, e₁, st, r⟩ := game_sign (W := W) (g := g) (u := u) (used := us) (msg := msg) hG gd ld rooted' at' lt w ne up free bare
  exact ⟨L, z', b, b', e, .of mv td e₁ st, r⟩
theorem on_next (hG : G.Ok) (gd : Tidy d z) {a : Phase G} {a' c ts msg r₁ X e s} (ld : Loaded t i a) (rooted' : Sessions.Rooted a.transcript.past)
    (at' : z.2.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ (phaseAt (formOf W) (ora g) t a ts msg X).2 a') (hd : (phaseAt (formOf W) (ora g) t a ts msg X).2.log.head? = some s)
    (sd' : OnBytes.Core.Said (phaseAt (formOf W) (ora g) t a ts msg (e :: X)))
    (heard : let l := if s.1.spread then (shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).2 false else (shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).1.list
      (s.1.lists → l i = s.2.entry i) ∧ ∀ j ∈ s.1.echo.erase i, j ∉ G.corrupt →
        ∃ f, (j, rooted r₁ (phaseAt (formOf W) (ora g) t a ts msg X).2.transcript, f) ∈ z.2.tags ∧ f i = l j) :
    let y := phaseAt (formOf W) (ora g) t a ts msg (e :: X)
    ∃ z' b, rights g (deed (.next c (shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).1 (shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).2)) (d, z, u, us) = .pure (y.1.1, d, z', u, us) ∧
      Went d c z z' ∧ Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.runs[c]? = some b ∧ OnBytes.Core.Late r₁ y.2 b ∧
      ∀ s' ∈ y.2.log.head?, i ∈ s'.1.echo → (i, rooted r₁ y.2.transcript, (bodyOf y.1.1).entry) ∈ z'.2.tags := by
  obtain ⟨z', b, e, mv, td, e₁, st, r⟩ := game_next (g := g) (u := u) (used := us) hG gd ld rooted' at' lt hd sd' heard
  exact ⟨z', b, e, .of mv td e₁ st, r⟩
theorem on_ready (hG : G.Ok) (gd : Tidy d z) (b : Batch' o) (hi : o.x.i ∉ G.corrupt) {p : Base G} {c r th root} (ld : p.load = some c)
    (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2) (s : Sent W g K o H) (rd : ready (runAt W g K o ((r, 0, th) :: H)).2)
    (q : r.request.1 = []) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r 0) : ∃ y z',
    rights g (deed (.next c r 0)) (d, z, u, us) = .pure (y, d, z', u, us) ∧ Went d c z z' ∧ Plain z z' ∧
    z'.2.runs.length = z.2.runs.length ∧ Mirror z' (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o ((r, 0, th) :: H)).2 := by
  obtain ⟨y, z', e, mv, td, e₁, pl, len, st, mi'⟩ := game_ready (u := u) (used := us) hG gd ⟨b.2.1, mem_union_left _ b.2.2.2.1, hi⟩ b.1 ld mi s rd q hd
  exact ⟨y, z', e, .of mv td e₁ st, pl, len, mi'⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
