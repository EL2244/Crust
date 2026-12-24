import MoulinMajority.Sealed.Proof.Eight
import Moulin.Proof.Chain.WitLive
import MoulinMajority.Sealed.Witness.Late
import MoulinMajority.Sessions.Witness
import MoulinMajority.Witness.Correct.Full
/-! # The network signs, and a fork of all machines breaks the budget -/
noncomputable section
namespace MoulinMajority.Sealed.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf share holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- The steps list entries in the rounds that ks marks, and are tidy. -/
def Lists : List Bool → PostCommit G β → Prop
  | ks, .done _ => ks = []
  | _, .fail => True
  | ks, .send m k => ∃ b ks', ks = b :: ks' ∧ m.lists = b ∧ Tidy m ∧ ∀ r l, Lists ks' (k r l)
  | ks, .ask _ k => ∀ y, Lists ks (k y)
theorem Lists.bind : ∀ {ks ks' : List Bool} {p : PostCommit G α} {f : α → PostCommit G β}, Lists ks p → (∀ a, Lists ks' (f a)) → Lists (ks ++ ks') (p >>= f)
  | _, _, .done a, _, hp, hf => by obtain rfl : _ = [] := hp; exact hf a
  | _, _, .fail, _, _, _ => trivial
  | _, ks', .send .., _, ⟨b, ks₀, rfl, e, t, h⟩, hf => ⟨b, ks₀ ++ ks', rfl, e, t, fun r l => Lists.bind (h r l) hf⟩
  | _, _, .ask .., _, hp, hf => fun y => Lists.bind (hp y) hf
theorem lists_fitted (s f l) : Lists [] (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l; exacts [trivial, rfl]
theorem lists_require (p : Prop) : Lists [] (require p : PostCommit G _) := by unfold require; split; exacts [rfl, trivial]
theorem lists_listing {i : Party G} {s} (h : i ∈ s) (e x z) : Lists [true] (listing i s e x z : PostCommit G _) :=
  ⟨true, [], rfl, decide_eq_true h, fun _ => ⟨rfl, fun _ u => nomatch (decide_eq_true h).symm.trans u⟩, fun _ _ => rfl⟩
theorem lists_signing (t : Task G) {i} (h : i ∈ t.parties) (p ts m) : Lists [false, true, true, true, true, false] (signing t i p ts m) := by
  have opened (x z) : Lists [true] (openChecked t i x z) := (lists_listing h ..).bind (ks' := []) fun _ => (lists_fitted ..).bind (ks' := []) fun _ => rfl
  unfold signing
  refine Lists.bind (ks := []) (fun _ => rfl) fun mu => Lists.bind (ks := [false]) ⟨false, [], rfl, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun _ =>
    Lists.bind (ks := [true, true]) (ks' := [true, true, false]) ?_ fun ⟨w, _⟩ => Lists.bind (ks := []) (fun _ => rfl) fun pick => ?_
  · exact Lists.bind (ks := [true]) ⟨true, [], rfl, rfl, fun _ => ⟨rfl, nofun⟩, fun _ _ => rfl⟩ fun ⟨_, _⟩ => (lists_fitted ..).bind (ks' := [true]) fun _ =>
      (lists_listing h ..).bind (ks' := []) fun _ => (lists_fitted ..).bind (ks' := []) fun _ => rfl
  · exact (lists_require _).bind (ks' := [true, true, false]) fun _ => (opened ..).bind (ks' := [true, false]) fun _ => (opened ..).bind (ks' := [false]) fun _ =>
      (lists_require _).bind (ks' := [false]) fun _ => ⟨false, [], rfl, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ => trivial⟩
theorem Lists.served (g) {ks} {p : PostCommit G β} (h : Lists ks p) : Lists ks (servedW g p).2 := by
  induction p with
  | ask x k ih => exact ih _ (h _)
  | _ => exact h
theorem lists_lqW (g t S u) {q₀ : Party G → PostCommit G (Option ReadyBatch)} {ks} (h : ∀ j, Lists ks (q₀ j)) (j) :
    ∀ n, (∀ m < n, ∃ s k, lqW g t S u q₀ m j = .send s k) → Lists (ks.drop n) (lqW g t S u q₀ n j)
  | 0, _ => (h j).served g
  | n + 1, f => by
    obtain ⟨s, k, e⟩ := f n (Nat.lt_succ_self _)
    have ih := lists_lqW g t S u h j n fun m v => f m (v.trans (Nat.lt_succ_self _))
    rw [e] at ih
    obtain ⟨b, ks', e', -, -, ih⟩ := ih
    rw [← List.drop_drop, e']
    simp only [lqW] at e ⊢; simp only [lateAtW, e]
    exact (ih _ _).served g
theorem spread_of {q : Party G → PostCommit G (Option ReadyBatch)} {sp e ks} (j₀ : Party G) (f : ∀ j, ∃ s k, q j = .send s k) (h : ∀ j, Kinds ((e, sp) :: ks) (q j)) :
    sp = decide (lateSpread univ q) := by
  have (j s k) (u : q j = .send s k) : s.spread = sp := by
    have := h j; rw [u] at this
    obtain ⟨_, _, _, e, -, v, -⟩ := this; cases e; exact v
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨fun v => let ⟨s, k, u⟩ := f j₀; ⟨j₀, mem_univ _, s, k, u, (this _ _ _ u).trans v⟩, fun ⟨j, _, s, k, u, v⟩ => (this _ _ _ u).symm.trans v⟩

/-- A set-up that makes the key, with all keys of pairs and hedges 0. -/
def form (xs : List (Move G)) (key : KeyInfo) (W : Wire G) : Form G Unit :=
  ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 3, W⟩
def stores (s : State G) (key : KeyInfo) (i : Party G) : Store G := (mine (s.stored.filter fun y => decide (y.2.1 = key)) i, fun _ => 0, 0)
def pubOf (s : State G) (key : KeyInfo) : (types G Unit).Pub := ((s.stored.filter fun y => decide (y.2.1 = key)).map (·.2.1), ())
theorem play_mem {xs key W} (o : Tables G) (hC : G.corrupt = ∅) {z : GameState G}
    (m : ((), z) ∈ (fixed (ora o) ((drive xs).serve Sessions.core GameState.init)).support) (p : Net (form xs key W) α) :
    ran o p ⟨⟨pubOf z.2 key, []⟩, fun i => (stores z.2 key i, {}), ()⟩ ∈ (fixed o ((model (form xs key W)).play G.corrupt fun _ => p)).support := by
  rw [Model.play, fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf z.2 key, fun i => (stores z.2 key i, {}), ()), ?_, by rw [hC, toList_empty]; exact Seen.eval_mem o _⟩
  show _ ∈ (fixed o (_ >>= _)).support
  rw [fixed_bind, fixed_via _ (ora o) o fun _ => rfl, form, Threshold.serve_map', fixed_map]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem share_stores (s : State G) (key S n i) : share (stores s key i).1 (.batch S key n) i = s.share (.batch S key n) i := by
  rw [stores, Sessions.share_mine]
  simp only [share, State.share, List.find?_filter]
  congr 3; funext y
  by_cases u : y.1 = i <;> by_cases v : y.2.1 = key <;> simp [u, v]
/-- The key of Witness/Correct, with the moves that make it. -/
theorem keyed (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ (key : KeyInfo) (xs l : List (Move (trio 1))) (w : World (trio 1)) (s : State (trio 1)) (c : ℕ → Vals),
    key.committee = 0 ∧ key.t = 0 ∧ Path Task.plan g Play.init xs (w, (s, false)) ∧ BatchBase (w, (s, false)) key ∧ l.countP startsBatch = 0 ∧
    ((), w, s) ∈ (fixed g ((drive l).serve Sessions.core GameState.init)).support ∧ c 0 = 0 ∧
    ∀ j, s.share (tb key) j = some (curve 1 c ((trio 1).point j)) := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT0, c, c0, hc⟩ := key_zero_at g hA
  obtain ⟨xs, w, s, hp, -, hruns, hst, -, hfit, hfrom⟩ := key_fits_from he hl
  obtain ⟨-, l, no, -, m⟩ := Sessions.driven_path (trio_ok 1) hp.1 Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact ⟨_, (hruns b mb).1⟩
  refine ⟨key, xs, l, w, s, c, hl.home, hT0, hp.1, hfit, no, m, c0, fun j => ?_⟩
  obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hv, by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
  have e : x.1 = j := by have := List.find?_some hx; exact (of_decide_eq_true this).1
  simp only [State.share, Task.parties, mem_univ, if_true, hx, Option.map_some]
  rw [hfrom x (List.mem_of_find?_eq_some hx), e, hc]
theorem admits {key : KeyInfo} (h : key.committee = 0) {s : State (trio 1)} {i v} (e : s.share (tb key) i = some v) : Admits i (stores s key i).1 (tb key) :=
  ⟨tb_ok key h, rfl, mem_univ _, by rw [share_stores, e]; rfl⟩
/-- H and ExpandA from g, the streams T for each run key, dithers 0, and some answer at each other point. -/
def table (g : Oracles) (T : Table G) : Tables G
  | .inl z => g z
  | .inr (.streams _ a b) => T a b
  | .inr (.dither _ _ _ i _) => (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose
  | .inr x => x.law.support_nonempty.some

theorem _root_.MoulinMajority.Sealed.forks : Forks := by
  obtain ⟨key, -, l, w, s, c, home, -, -, -, -, m, -, sh⟩ := keyed fineTable fun _ _ _ _ => rfl
  obtain ⟨W, -, -⟩ := undoes (G := trio 1) (by decide)
  let o : Tables (trio 1) := table fineTable 0
  let F := form l key W
  refine ⟨trio 1, F, o, tb key, trio_ok 1, rfl, _, play_mem o rfl (z := (w, s)) m _, ?_⟩
  obtain ⟨c₀, e₀, -, a₀, p₁, g₀⟩ := greet_ran (D := F) (o := o) (pub := pubOf s key) fun i => admits home (sh i)
  choose k ek using fun j => after_one (tb key) 0 none' batchReplies j rfl
  choose u v eb using fun j => eval_begin (D := F) (o := o) (T := 0) rfl (admits home (sh j)) (fun _ _ _ => rfl) rfl (ek j)
  obtain ⟨c₁, e₁, -, v₁, s₁, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.copy 0 1)) id c₀ a₀.clean nofun
  have d₁ (i) : (c₁.state i).1 = stores s key i ∧ ∀ p < 2, (c₁.state i).2.procs p = some (fresh o (stores s key) (tb key) i) := by
    rw [show c₁.state i = _ from s₁ i]
    refine ⟨(a₀.state i).1, fun p hp => ?_⟩
    simp only [stepAt, Desk.step, eval_pure, id, p₁ i, if_true, (a₀.state i).2.2]
    interval_cases p
    · rw [update_of_ne (by decide)]; exact (a₀.state i).2.2
    · exact update_self ..
  have g₁ (j rid) : ages c₁.log j rid = [] := by rw [ages_round c₀.log c₁.log 0 _ _ v₁, g₀]; rfl
  have cl {c c' : Config (layered F)} {f : Party (trio 1) → Event (layered F)} (ev : c'.log.events = (List.ofFn f).reverse ++ c.log.events)
      (hf : ∀ j i, f j ≠ .corrupt i) (h : ∀ i, ¬ c.log.Corrupt i) (i) : ¬ c'.log.Corrupt i := fun m => by
    rw [Log.Corrupt, ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    exact m.elim (fun ⟨j, e⟩ => hf j i e) (h i)
  let rid : Dig := o (.inr (.hash (.rid (tb key) fun i => (fresh o (stores s key) (tb key) i).nonce)))
  have first {c : Config (layered F)} {i p} (h : (c.state i).1 = stores s key i) (h' : (c.state i).2.procs p = some (fresh o (stores s key) (tb key) i)) :
      (stepAt o c i (.inr (.give p (.first (fun i => (fresh o (stores s key) (tb key) i).nonce) fun _ => o (.inr (.hash (.part 0 0 none))))))).1.2 = some (tb key, rid, 0) ∧
      ∀ p' ≠ p, (stepAt o c i (.inr (.give p (.first (fun i => (fresh o (stores s key) (tb key) i).nonce) fun _ => o (.inr (.hash (.part 0 0 none))))))).2.procs p' =
        (c.state i).2.procs p' := by
    simp only [stepAt, Desk.step, h, h', eval_bind]
    rw [(take_first (by rfl) (by rfl)).trans (eb i)]
    exact ⟨rfl, fun _ u => update_of_ne u ..⟩
  obtain ⟨c₂, e₂, -, v₂, s₂, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.give 0 (.first (fun i => (fresh o (stores s key) (tb key) i).nonce)
    fun _ => o (.inr (.hash (.part 0 0 none)))))) id c₁ (cl v₁ nofun a₀.clean) nofun
  obtain ⟨c₃, e₃, -, v₃, -, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.give 1 (.first (fun i => (fresh o (stores s key) (tb key) i).nonce)
    fun _ => o (.inr (.hash (.part 0 0 none)))))) id c₂ (cl v₂ nofun (cl v₁ nofun a₀.clean)) nofun
  simp only [id, id_map] at e₁ e₂ e₃ v₂ v₃ s₂
  have f₂ (i) := first (d₁ i).1 ((d₁ i).2 0 (by decide))
  have f₃ (i) := (first (c := c₂) (i := i) (p := 1) (by rw [s₂]; exact (d₁ i).1) (by rw [s₂]; exact ((f₂ i).2 1 (by decide)).trans ((d₁ i).2 1 (by decide)))).1
  rw [show ran o (forking F (tb key)) _ = ((), c₃) from (ran_then o e₀).trans ((ran_then o e₁).trans ((ran_then o e₂).trans ((ran_then o e₃).trans rfl)))]
  intro B
  obtain ⟨g, -, -, nd⟩ := B ⟨0, by decide⟩ 0 _ _ (tb key) rid 0 [] (by
    rw [v₃]; exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_ofFn.2 ⟨⟨0, by decide⟩, by rw [← f₃ ⟨0, by decide⟩]⟩)))
  rw [ages_round c₂.log c₃.log 0 _ _ v₃, ages_round c₁.log c₂.log 0 _ _ v₂, f₃, (f₂ g).1] at nd
  simp [Option.filter] at nd
end MoulinMajority.Sealed.Seen
