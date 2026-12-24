import MoulinHelped.Sealed.Proof.Eight
import Moulin.Proof.Chain.WitLive
import MoulinHelped.Sealed.Witness.Quick
import MoulinHelped.Sealed.Witness.Drive
import MoulinHelped.Witness.Correct.Fast
/-! # A fork of all machines breaks the budget -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Sessions (types pairOf share holding mine drive drive_calls startsBatch)
open MoulinHelped.Witness hiding honest Keys Ready Signs
open MoulinHelped.Fast.Witness (duo0 duo0_ok duo0_duo duo0_on0 duo0_tb_ok batchRepliesC)
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

theorem spread_of {q : Party G → PostCommit G (Option ReadyBatch)} {sp e ks} (j₀ : Party G) (f : ∀ j, ∃ s k, q j = .send s k) (h : ∀ j, Kinds ((e, sp) :: ks) (q j)) :
    sp = decide (lateSpread univ q) := by
  have (j s k) (u : q j = .send s k) : s.spread = sp := by
    have := h j; rw [u] at this
    obtain ⟨_, _, _, e, -, v, -⟩ := this; cases e; exact v
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨fun v => let ⟨s, k, u⟩ := f j₀; ⟨j₀, mem_univ _, s, k, u, (this _ _ _ u).trans v⟩, fun ⟨j, _, s, k, u, v⟩ => (this _ _ _ u).symm.trans v⟩

/-- A set-up that makes the key, with all keys of pairs and hedges 0. -/
def form (xs : List (Move G)) (key : KeyInfo) (W : Wire G) : Form G Unit :=
  ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 2, W⟩
def stores (s : State G) (key : KeyInfo) (i : Party G) : Store G := (mine (s.stored.filter fun y => decide (y.2.1 = key)) i, fun _ => 0, 0)
def pubOf (s : State G) (key : KeyInfo) : (types G Unit).Pub := ((s.stored.filter fun y => decide (y.2.1 = key)).map (·.2.1), ())
theorem play_mem {xs key W} (o : Tables G) (hC : G.corrupt = ∅) {z : GameState G}
    (m : ((), z) ∈ (fixed (ora o) ((drive xs).serve Sessions.core GameState.init)).support) (p : Net (form xs key W) α) :
    ran o p ⟨⟨pubOf z.2 key, []⟩, fun i => (stores z.2 key i, {}), ()⟩ ∈ (fixed o ((model (form xs key W)).play G.corrupt fun _ => p)).support := by
  rw [Model.play, fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf z.2 key, fun i => (stores z.2 key i, {}), ()), ?_, by rw [hC, toList_empty]; exact Seen.eval_mem o _⟩
  show _ ∈ (fixed o (_ >>= _)).support
  rw [fixed_bind, Sessions.fixed_through _ (ora o) o fun _ => rfl, form, Sessions.serve_mapped, fixed_map]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem share_stores (s : State G) (key S n i) : share (stores s key i).1 (.batch S key n) i = s.share (.batch S key n) i := by
  rw [stores, Sessions.share_own]
  simp only [share, State.share, List.find?_filter]
  congr 3; funext y
  by_cases u : y.1 = i <;> by_cases v : y.2.1 = key <;> simp [u, v]
abbrev task (key : KeyInfo) : Task duo0 := whole duo0 key (4, {1, 2})
theorem task_ok {key : KeyInfo} (h : key.committee = 0) : (task key).Ok := by have := duo0_tb_ok key h; rwa [duo0_on0] at this
theorem admits {key : KeyInfo} (h : key.committee = 0) {s : State duo0} {i} (e : ∃ v, (i, key, v) ∈ s.stored) : Admits i (stores s key i).1 (task key) := by
  obtain ⟨v, e⟩ := e
  refine ⟨task_ok h, rfl, mem_univ _, ?_⟩
  rw [share_stores]
  simp only [State.share, Task.parties, mem_univ, if_true, Option.isSome_map]
  exact List.find?_isSome.2 ⟨_, e, by simp⟩
/-- H and ExpandA from g, the streams T for each run key, dithers 0, and some answer at each other point. -/
def table (g : Oracles) (T : Table G) : Tables G
  | .inl z => g z
  | .inr (.streams _ a b) => T a b
  | .inr (.dither _ _ _ i _) => (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose
  | .inr x => x.law.support_nonempty.some

theorem _root_.MoulinHelped.Sealed.forks : Forks := by
  obtain ⟨key, l, ⟨w, s⟩, c, home, -, -, -, -, m, sh', -⟩ := Sessions.keys duo0_duo (by decide) ⟨⟨0, by decide⟩, by decide⟩
  have sh (i) := sh' i (notMem_empty i)
  obtain ⟨W, -, -⟩ := undoes (G := duo0) (by decide)
  let o : Tables duo0 := table Chain.table 0
  let F := form l key W
  refine ⟨duo0, F, o, task key, duo0_ok, rfl, _, play_mem o rfl (z := (w, s)) m _, ?_⟩
  obtain ⟨c₀, e₀, -, a₀, p₁, g₀⟩ := greet_ran (D := F) (o := o) (pub := pubOf s key) fun i => admits home (sh i)
  choose k ek using fun j => after_one (task key) 0 none' (fun _ => {}) j rfl
  choose u v eb using fun j => eval_begin (D := F) (o := o) (T := 0) rfl (admits home (sh j)) (fun _ _ _ => rfl) rfl (ek j)
  obtain ⟨c₁, e₁, -, v₁, s₁, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.copy 0 1)) id c₀ a₀.clean nofun
  have d₁ (i) : (c₁.state i).1 = stores s key i ∧ ∀ p < 2, (c₁.state i).2.procs p = some (fresh o (stores s key) (task key) i) := by
    rw [show c₁.state i = _ from s₁ i]
    refine ⟨(a₀.state i).1, fun p hp => ?_⟩
    simp only [stepAt, Desk.step, eval_pure, id, p₁ i, if_true, (a₀.state i).2.2]
    interval_cases p
    · rw [update_of_ne (by decide)]; exact (a₀.state i).2.2
    · exact update_self ..
  have g₁ (j rid) : ages c₁.log j rid = [] := by rw [ages_round c₀.log c₁.log 0 _ _ v₁, g₀]; rfl
  have cl {c c' : Config (layered F)} {f : Party duo0 → Event (layered F)} (ev : c'.log.events = (List.ofFn f).reverse ++ c.log.events)
      (hf : ∀ j i, f j ≠ .corrupt i) (h : ∀ i, ¬ c.log.Corrupt i) (i) : ¬ c'.log.Corrupt i := fun m => by
    rw [Log.Corrupt, ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    exact m.elim (fun ⟨j, e⟩ => hf j i e) (h i)
  let rid : Dig := o (.inr (.hash (.rid (task key) fun i => (fresh o (stores s key) (task key) i).nonce)))
  have first {c : Config (layered F)} {i p} (h : (c.state i).1 = stores s key i) (h' : (c.state i).2.procs p = some (fresh o (stores s key) (task key) i)) :
      (stepAt o c i (.inr (.give p (.first (fun i => (fresh o (stores s key) (task key) i).nonce) fun _ => o (.inr (.hash (.part 0 0 none))))))).1.2 = some (task key, rid, 0) ∧
      ∀ p' ≠ p, (stepAt o c i (.inr (.give p (.first (fun i => (fresh o (stores s key) (task key) i).nonce) fun _ => o (.inr (.hash (.part 0 0 none))))))).2.procs p' =
        (c.state i).2.procs p' := by
    simp only [stepAt, Desk.step, h, h', eval_bind]
    rw [(take_first (by rfl) (by rfl)).trans (eb i)]
    exact ⟨rfl, fun _ u => update_of_ne u ..⟩
  obtain ⟨c₂, e₂, -, v₂, s₂, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.give 0 (.first (fun i => (fresh o (stores s key) (task key) i).nonce)
    fun _ => o (.inr (.hash (.part 0 0 none)))))) id c₁ (cl v₁ nofun a₀.clean) nofun
  obtain ⟨c₃, e₃, -, v₃, -, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.give 1 (.first (fun i => (fresh o (stores s key) (task key) i).nonce)
    fun _ => o (.inr (.hash (.part 0 0 none)))))) id c₂ (cl v₂ nofun (cl v₁ nofun a₀.clean)) nofun
  simp only [id, id_map] at e₁ e₂ e₃ v₂ v₃ s₂
  have f₂ (i) := first (d₁ i).1 ((d₁ i).2 0 (by decide))
  have f₃ (i) := (first (c := c₂) (i := i) (p := 1) (by rw [s₂]; exact (d₁ i).1) (by rw [s₂]; exact ((f₂ i).2 1 (by decide)).trans ((d₁ i).2 1 (by decide)))).1
  rw [show ran o (forking F (task key)) _ = ((), c₃) from (ran_then o e₀).trans ((ran_then o e₁).trans ((ran_then o e₂).trans ((ran_then o e₃).trans rfl)))]
  intro B
  obtain ⟨g, -, -, nd⟩ := B ⟨0, by decide⟩ 0 _ _ (task key) rid 0 [] (by
    rw [v₃]; exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_ofFn.2 ⟨⟨0, by decide⟩, by rw [← f₃ ⟨0, by decide⟩]⟩)))
  rw [ages_round c₂.log c₃.log 0 _ _ v₃, ages_round c₁.log c₂.log 0 _ _ v₂, f₃, (f₂ g).1] at nd
  simp [Option.filter] at nd
end MoulinHelped.Sealed.Seen
