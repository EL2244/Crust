import Graupel.Proof.TwoWholeWideJoinMore
import Graupel.Proof.UpJoinOpen
open Common
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Pads Ready hashOf steerOf streamsOf)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide.Ground
export Graupel.Proof.Whole.Wide.Ground (Firm firm_opened)
end Graupel.Proof.Two.Whole.Wide.Ground
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up
open Graupel.Proof.Sign (Caps)
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Ground (same_place)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w : World C S} {W : Content S} {a : At S}
  {m : Bytes} {body : Rounded} {α : Streams} {i i' : Fin 56}

variable (z : G.Inv s w) (hold : s.Holds a.run a.party W.toFixed) (l : w.Last G.R (.w W.toFixed a.i) a.party)
include z hold l
theorem moment_holds : ∀ k ∈ W.hon G.R, s.Holds ((G.moment w a W m body).who k) k W.toFixed ∧ (k ≠ a.party → ∃ u v,
    w.sent (.w W.toFixed a.i) k = some ((G.moment w a W m body).who k, u) ∧ w.memo (.w W.toFixed a.i) k =
      some (u - v) ∧ G.Formed w k ((G.moment w a W m body).who k) (w.share W.task k) v (.w W.toFixed a.i)) := by
  intro k u
  by_cases t : k = a.party
  · exact ⟨by simpa [moment, t] using hold, fun n => (n t).elim⟩
  obtain ⟨⟨r, y⟩, e⟩ := Option.isSome_iff_exists.1 (l k (mem_erase.2 ⟨t, u⟩))
  obtain ⟨-, -, h0, -, v, h1, x, h2, h3⟩ := z.padded.sent _ _ _ _ e
  have : (G.moment w a W m body).who k = r := by simp [moment, t, e]
  exact this ▸ ⟨h0, fun _ => ⟨y, v, e, h1, (share_eq h2).symm ▸ h3⟩⟩
theorem moment_agreed : G.Agreed w W.task W.seals :=
  ⟨⟨_, (z.ran.coined hold).1.1⟩, fun k u => (z.ran.coined (moment_holds (m := []) (body := 0) z hold l k u).1).1.2.2.1⟩
theorem moment_value (blk : W.block a.i = some a.b) (e : a.b = S.eval G.T α) :
    ((G.shown W.task.target (w.share W.task) (G.moment w a W m body) α).1, 0) + w.rest G.R (.w W.toFixed a.i) a.party =
      w.last G.R (.w W.toFixed a.i) a.party (G.onW a W.task.set (w.share W.task a.party)) := by
  rw [(shown_eq _ _ _ α rfl).1, ← e]
  have me (x) : G.onW (member (G.moment w a W m body) a.b a.party) W.task.set x = G.onW a W.task.set x := by
    simp only [member, moment, if_true]; rfl
  refine (last_value (x := .w W.toFixed a.i) (fun j => G.onW (member (G.moment w a W m body) a.b j) W.task.set (w.share W.task j))
    (z.ran.coined hold).1.1 fun k u => ?_).trans (by rw [me])
  obtain ⟨y, v, h1, h2, b, h3, rfl⟩ := (moment_holds (m := m) (body := body) z hold l k (mem_of_mem_erase u)).2 (ne_of_mem_erase u)
  cases blk.symm.trans h3
  exact ⟨_, y, h1, h2⟩
theorem moment_all : s.All G.R W.toFixed a.i 0 :=
  fun k u => ⟨_, (moment_holds (m := []) (body := 0) z hold l k u).1, Nat.zero_le _⟩
theorem moment_uncounted (low : (s.tries a.run a.i).rank < 3) (clear : Up.Pad.Clear (pads G.R G.N) (.w W.toFixed a.i :: w.asked)) :
    ¬ G.Counted s w (W.sid G.N, a.i) := fun ⟨_, _, h1, h2, h3⟩ => z.not_all hold low (z.one_sid ⟨_, (z.ran.coined hold).1.1⟩
  (clear _ List.mem_cons_self _ (List.mem_cons_of_mem _ h2)) h1 (moment_all z hold l) h3 ▸ h3)
theorem moment_ready (nm : Names) (low : (s.tries a.run a.i).rank < 3)
    (clear : Up.Pad.Clear (pads G.R G.N) (.w W.toFixed a.i :: w.asked))
    (log : (a.party, W) ∈ s.log) (mem : a.i ∈ W.tries) (lt : a.i.val / 7 < W.task.nb + 1) :
    Ready C (G.R.at W.task.target) G.T (G.moment w a W m body) w.t (streamsOf G.top W.tau W.task.nb ⟨a.i / 7, lt⟩) := by
  obtain ⟨co, ev⟩ := z.ran.coined hold
  have ag := moment_agreed z hold l
  have new : w.t.stage (W.rid G.N, a.i) = .new := by_contra fun n => by
    obtain ⟨B, h1, h2, h3⟩ := z.boxed.begun _ n
    rcases nm E S G.N (.w W.toFixed a.i) (.w B a.i) (by simp only [Input.name]; exact congrArg (fun d => (_, d, _)) h1) with t | t
    · exact z.not_all hold low ((Input.w.inj t).1 ▸ h3)
    · exact clear _ List.mem_cons_self _ (List.mem_cons_of_mem _ h2) t
  refine ⟨ev.2.1 ▸ z.based.base _ _ ag ⟨_, lt⟩, new, fun u => ?_, ?_, co.2.1.1, ev.2.2.1 _⟩
  · obtain ⟨B, i', h1, h2, h3, h4⟩ := z.boxed.used _ u
    obtain ⟨h5, h6⟩ := Prod.mk.inj h3
    obtain ⟨h7, h8⟩ := z.based.apart _ _ _ _ _ _ ag h1 (Nat.lt_succ_iff.1 lt) h2 h5
    obtain rfl := same_place (i := a.i) (i' := i') (by rw [← h7, ← h8] at h5; exact Nat.add_left_cancel h5) h6
    exact z.not_all hold low (z.one_set ⟨_, co.1⟩ h7 h8 (moment_all z hold l) h4 ▸ h4)
  · refine z.boxed.count.trans_lt (lt_of_lt_of_le ?_ z.alive.2.2)
    refine Set.ncard_lt_ncard ⟨fun τ t => t.1, fun sub => ?_⟩ (Set.toFinite _)
    exact moment_uncounted z hold l low clear (sub (a := (W.sid G.N, a.i)) ⟨_, log, rfl, mem⟩)
omit l hold in
theorem moment_steers {h c n} {v : Pads} {x : Dig × Rounded}
    (hx : x.2 = (w.body h).2 - roundTo 14 (v + a.toward ((Input.w W.toFixed a.i).name G.N)).1)
    (e : w.lots.stage h = .sealed (.w (W.rid G.N) a.i a.party) c) (own : (W.reply a.i).2 a.party = some c) (mem : a.party ∈ W.hon G.R)
    (clean : ∀ k ∈ G.R.bad W.task.target, ∀ h y, w.lots.stage h ≠ .opened (.w (W.rid G.N) a.i k) y)
    (mu : W.mu = Hops.Core.muOf (hashOf G.top) G.T.pk m)
    (one : ∀ k ∈ ((Input.w W.toFixed a.i).hon G.R).erase a.party, w.content W.toFixed a.i k = some W) {y : Vec 6 Fq}
    (hv : v = (y, 0) + w.rest G.R (.w W.toFixed a.i) a.party) :
    G.Steers (w.lots.openAt h (.w (W.rid G.N) a.i a.party) (c, x) n) W a.i
      ((G.moment w a W m (w.body h).2).pick G.top G.T y) := by
  have k := keeps_open (G := G) e x n
  have ap := z.sealed.apart.openAt e x n
  have mine : (w.lots.openAt h (.w (W.rid G.N) a.i a.party) (c, x) n).stage h =
    .opened (.w (W.rid G.N) a.i a.party) (c, x) := by simp [Commit.State.openAt]
  have old (j) (u : j ∈ W.task.set.erase a.party) (b : j ∉ G.R.bad W.task.target) :
      Firm w.lots (.w (W.rid G.N) a.i j) (((W.reply a.i).2 j).getD 0) := by
    obtain ⟨-, -, -, _, _, _, h1, h2⟩ := z.padded.content _ _ _ _ (one j (mem_erase.2 ⟨ne_of_mem_erase u,
      mem_sdiff.2 ⟨mem_of_mem_erase u, b⟩⟩))
    rw [h1]; exact firm_opened z.sealed.apart h2
  refine ⟨fun j u => ?_, ?_⟩
  · by_cases t : j = a.party
    · rw [t, own]; exact firm_opened ap mine
    · exact (k.firm _ _ (old j (mem_erase.2 ⟨t, (mem_sdiff.1 u).1⟩) (mem_sdiff.1 u).2)).1
  · simp only [Up.Moment.pick, moment, if_pos one, Option.bind_some, mu]
    refine congrArg (steerOf G.top G.T.A _) ?_
    have turn {A : Type} [AddCommGroup A] (s b e t : A) : s - (b - e + t) = e + (s - t - b) := by abel
    have first : (v + a.toward ((Input.w W.toFixed a.i).name G.N)).1 =
      y + (w.rest G.R (.w W.toFixed a.i) a.party + a.toward ((Input.w W.toFixed a.i).name G.N)).1 := by rw [hv, add_assoc, Prod.fst_add]
    rw [← add_sum_erase _ _ (mem_sdiff.1 mem).1, seen, if_neg (mem_sdiff.1 mem).2, own, Option.getD_some, ← first, ← turn, ← hx]
    refine congrArg₂ (fun (s : Dig × Rounded) t => _ - (s.2 + t)) (look_opened ap mine) (sum_congr rfl fun j u => ?_)
    rw [k.seen (old j u), seen_eq (clean j), if_pos u]
end Graupel.Proof.Two.Whole.Wide.Ground
