import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Met
import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Acting
import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.RunStatic
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Main
/-! # The run signs across a fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Witness (Path path_of_still calm_start)
open MoulinMajority.Adaptive.Sealed.Witness (script_none mem_mine)
open MoulinMajority.Sealed.OnBytes.Run (Turns.input Turns.deskAt Turns.saidAt Turns.ageOf Turns.Runs Turns.course)
open MoulinMajority.ByteMove.Run (Tri Sit)
open MoulinMajority.Witness (tb)
open MoulinMajority.Witness.More (fineTable)
variable {G : Setup} {C : Finset (Party G)} {α β : Type}

/-! ## The set-up, the tables and the steps, carried from the static side -/
theorem still_drive {g} : ∀ (l : List (MoulinMajority.Move (G.static C))) {z z'}, ((), z') ∈ (fixed g ((MoulinMajority.Sessions.drive l).serve MoulinMajority.Sessions.core z)).support →
    @Adaptive.Witness.Still G (Bad.of C) g (upGame z) (l.map (·.up)) (upGame z')
  | [], _, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; exact @Adaptive.Witness.Still.nil _ (Bad.of C) _ _
  | x :: l, z, z', m => by
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind ..) ▸ m)
    exact @Adaptive.Witness.Still.cons _ (Bad.of C) _ x.up _ (upReply x y.1) (upGame y.2) _ _ (by rw [tie_host]; exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩) (still_drive l m)
theorem single_three : Single three := ⟨(tie_ok (G := three) (C := ∅)).2 (MoulinMajority.Witness.trio_ok 1), by decide, by decide, by decide, by decide⟩
/-- The table on the static side. -/
def down (o : Tables G) (z : MoulinMajority.Sealed.OnBytes.Octet (G.static C)) : MoulinMajority.Sealed.OnBytes.Octet.Ans _ z := downOctet z (o (upOctet z))
/-- A table with the values of a static table at all places that `Alike` reads. -/
def lifted (o : (z : MoulinMajority.Sealed.OnBytes.Octet (G.static C)) → MoulinMajority.Sealed.OnBytes.Octet.Ans _ z) : Tables G
  | .inl z => o (.inl z) | .inr (.inl f) => o (.inr (.inl f)) | .inr (.inr (.hash x)) => o (.inr (.inr (.hash x.down)))
  | .inr (.inr (.audit r w)) => o (.inr (.inr (.audit r w))) | .inr (.inr (.streams k a b)) => fun u => o (.inr (.inr (.streams k a b))) u.down
  | .inr (.inr x) => x.cut 0
theorem alike_down {o₀} {o : Tables three} (h : Alike (lifted (G := three) (C := ∅) o₀) o) : MoulinMajority.Sealed.OnBytes.Alike o₀ (down (C := ∅) o) := by
  refine ⟨h.1, h.2.1, fun x => (h.2.2.1 x.up).trans (by cases x <;> rfl), h.2.2.2.1, fun k a b u n => ?_⟩
  have := h.2.2.2.2 k a b u.up n
  erw [up_streamIn (G := three) (C := ∅), up_streamIn (G := three) (C := ∅)] at this
  cases u <;> exact this
theorem step_up (N : Setting three Unit) (drv) (o : Tables three) (l j d x) :
    stepOf N o j (upStore (C := ∅) (l j, fun _ => 0, 0), d.up) (upBidden (C := ∅) x) =
      let y := MoulinMajority.Sealed.OnBytes.Run.Turns.stepOf (N.static ∅ drv) (down (C := ∅) o) l j d x; (upWord y.1, upStore (C := ∅) (l j, fun _ => 0, 0), y.2.up) := by
  have low {Z Z' γ : Type} {W : Z → Type} {W' : Z' → Type} (e : (z : Z ⊕ Z') → Two W W' z) (p : Prog Z W γ) :
      fixed e (onOracles p) = fixed (fun z => e (.inl z)) p ∧ eval e (onOracles p) = eval (fun z => e (.inl z)) p := by
    induction p with
    | ret a => exact ⟨rfl, rfl⟩
    | draw q k ih => exact ⟨congrArg q.bind (funext fun b => (ih b).1), (ih _).2⟩
    | ask z k ih => exact ih _
  have h := ((Same.sameBytes three ∅ Unit N drv).2.2.1 j 0 x ((l j, fun _ => 0, 0), d)).1 fun | .inl z => o z | .inr e => e.elim
  rw [step_on, (low ..).1, fixed_map, fixed_machine, PMF.pure_map] at h
  have m := (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_map_iff ..).2 ⟨_, MoulinMajority.Sealed.Seen.eval_mem _ _, rfl⟩)
  rw [(low ..).2, eval_bind, eval_map, eval_via, eval_via] at m
  exact Prod.ext (congrArg (·.1.1) m).symm (congrArg (·.2) m).symm
theorem kept_up {z : Stand three} {s : MoulinMajority.State Tri} (e : z.s.stored = (MoulinMajority.State.up (G := three) (C := ∅) s).stored) (key : MoulinMajority.KeyInfo) :
    kept z key.up = upKept (C := ∅) (MoulinMajority.Sealed.OnBytes.Run.Turns.kept s key) := by
  rw [kept, e, up_stored (G := three) (C := ∅) s, List.filter_map]
  exact congrArg (List.map _) (List.filter_congr fun y _ => by simp only [comp, key_up_inj]; rfl)
theorem mine_up (l : MoulinMajority.Sessions.Shares (G.static C)) (i) : mine (upKept l) i = upKept (MoulinMajority.Sessions.mine l i) := by
  simp only [mine, MoulinMajority.Sessions.mine, upKept, List.map_map]
  exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
theorem rising {f : ℕ → Option ℕ} {a : ℕ → ℕ} : ∀ m, (∀ k < m, a k ≤ a (k + 1) ∧ ∀ v ∈ f k, v = a k ∧ a k < a (k + 1)) →
    ((List.range m).filterMap f).Nodup ∧ ∀ v ∈ (List.range m).filterMap f, v < a m
  | 0, _ => ⟨.nil, nofun⟩
  | m + 1, h => by
    obtain ⟨nd, lt⟩ := rising m fun k u => h k (by omega)
    obtain ⟨le, now⟩ := h m (by omega)
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    rcases e : f m with _ | v
    · exact ⟨by rwa [List.append_nil], fun v u => (lt v (by rwa [List.append_nil] at u)).trans_le le⟩
    obtain ⟨rfl, up⟩ := now v e
    exact ⟨List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun v u _ w => List.mem_singleton.1 w ▸ (lt v u).ne⟩,
      fun v u => (List.mem_append.1 u).elim (fun u => (lt v u).trans up) fun u => List.mem_singleton.1 u ▸ up⟩

/-! ## The run -/
theorem signs_at (numbered : Bytes) (apart : ∀ N : Setting three Unit, N.home = 0 → N.committee = numbered → N.Apart) :
    ∃ (N : Setting three Unit) (o : _) (c : Course), (Shaped N numbered ∧ c.key.committee = 0 ∧ c.task.length < 2 ^ 10 ∧ c.r.msg = []) ∧ N.Apart ∧
      Law.Calls startsBatch N.driver 0 ∧ ∀ o', Alike o o' → ∀ i, ∀ n < 27, Signs c N o' i n := by
  obtain ⟨key, xs, w, s, task, B, W, o₀, home, short, no, m, has, run⟩ := Turns.course numbered fun N₀ a b =>
    apart ⟨.ret ((), fun _ => false), fun _ _ => 0, N₀.home, N₀.committee, fun _ => []⟩ a b
  obtain ⟨ys, z, sub, hp, hf, hz, -⟩ := path_of_still (Sealed.Witness.Single.alone single_three) (calm_start []) (g := fineTable) (still_drive (G := three) (C := ∅) xs m)
  have kp := kept_up (s := s) (congrArg (·.2.stored) hz) key
  let l₀ := MoulinMajority.Sealed.OnBytes.Run.Turns.kept s key
  let N := keeps (ys.map .move) key.up numbered
  let N₀ := MoulinMajority.Sealed.OnBytes.Run.Turns.setting xs key numbered
  let r₀ : Request (MoulinMajority.Sessions.types Tri Unit) := ⟨MoulinMajority.Sessions.holding Tri Unit (fun _ _ => 3) (l₀.map (·.2.1)) key, univ, [], .attempts [0]⟩
  let c : Course := ⟨key, task, B, W, upRequest (C := ∅) r₀⟩
  refine ⟨N, lifted (C := ∅) o₀, c, ⟨keeps_shaped .., home, short, rfl⟩, apart _ rfl rfl, script_none _ _ fun x u => ?_, fun o al i n hn => ?_⟩
  · obtain ⟨y', u', rfl⟩ := List.mem_map.1 u
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 (sub.subset u')
    have := List.countP_eq_zero.1 no y my
    rcases y with ⟨_, _ | _ | _⟩ | _ | _ | _ | _
    all_goals first | rfl | exact absurd rfl this
  obtain ⟨ora, R⟩ := run _ (alike_down al)
  have low : (fun y => o (.inl y)) = fineTable := funext ora
  let w₀ := begun N () z (kept z key.up) 0 0
  let dk := Turns.deskAt N₀ (down (C := ∅) o) key task B W r₀ (MoulinMajority.Sessions.mine l₀)
  let sd := Turns.saidAt N₀ (down (C := ∅) o) key task B W r₀ (MoulinMajority.Sessions.mine l₀)
  have st (j : Party three) : w₀.state j = ((mine (kept z key.up) j, fun _ => 0, 0), {}) := by simp only [w₀, begun, hf, List.not_mem_nil, if_false]; rfl
  have inp (k) (j : Party three) : c.input k j = upBidden (C := ∅) (Turns.input key task B W r₀ k j) := by
    unfold Course.input Turns.input; split_ifs <;> rfl
  have tr (j : Party three) (k) : trail N o c.input w₀ j k = (upStore (C := ∅) (MoulinMajority.Sessions.mine l₀ j, fun _ => 0, 0), (dk j k).up) := by
    induction k with
    | zero => rw [trail, st, kp, mine_up (G := three) (C := ∅) l₀]; rfl
    | succ k ih => rw [trail, ih, inp]; exact congrArg (·.2) (step_up N N₀.driver o ..)
  have hd (j : Party three) (k) : heard N o c.input w₀ j k = upWord (sd j k) := by rw [heard, tr, inp]; exact congrArg (·.1) (step_up N N₀.driver o ..)
  have cmd {j k t} (e : c.input k j = .inl t) : k = 20 ∧ t = .sign c.r := by
    unfold Course.input at e
    split_ifs at e
    cases e; exact ⟨‹_›, rfl⟩
  obtain ⟨y, ry, h⟩ := along_turns (o := o) (x := c.input) (w₀ := w₀) (i := i) (n := n) (fun j k k' a b => by
    obtain ⟨_, a⟩ := Sum.isLeft_iff.1 a; obtain ⟨_, b⟩ := Sum.isLeft_iff.1 b; exact (cmd a).1.trans (cmd b).1.symm) (by simp only [w₀, begun, hf, List.map_nil]) 27
  obtain ⟨σ, fin, acc⟩ := R.signed
  let ws : List (Party three → Word three) := (List.range 27).map fun k j => (heard N o c.input w₀ j k).1
  have word (k) (u : k < 27) (j : Party three) : ws.getD k (fun _ => .nothing) j = (sd j k).1.up := by
    rw [List.getD_eq_getElem _ _ (by simpa [ws] using u), List.getElem_map, List.getElem_range, hd]; rfl
  have all : ran o (network c N i n) w₀ = ((ws, some σ), y.w) := by
    have e := (runs_then o ry (f := fun w => (w, ·) <$> (MoulinMajority.Sealed.OnBytes.finish c.t c.key c.r.msg (fun j => .octets (said (w.getD 22 (fun _ => .nothing) j)))
      fun j => .octets (said (w.getD 26 (fun _ => .nothing) j))).via fun z => .ask (.oracle (.inl z)) .ret)).trans ((runs_bind o _ _ y).trans (by rw [runs_low, low]))
    have bytes (k) (u : k < 27) : (fun j : Sit => MoulinMajority.Sealed.OnBytes.Word.bytes (.octets (said (ws.getD k (fun _ => .nothing) j)))) = fun j => (sd j k).1.bytes :=
      funext fun j => by erw [word k u]; cases (sd j k).1 <;> rfl
    have : MoulinMajority.Sealed.OnBytes.finish c.t c.key c.r.msg (fun j => .octets (said (ws.getD 22 (fun _ => .nothing) j))) (fun j => .octets (said (ws.getD 26 (fun _ => .nothing) j))) =
        MoulinMajority.Sealed.OnBytes.finish (tb key) key [] (fun j => (sd j 22).1) fun j => (sd j 26).1 := by
      simp only [MoulinMajority.Sealed.OnBytes.finish, congrFun (bytes 22 (by decide)), congrFun (bytes 26 (by decide))]; rfl
    rw [this, fin] at e
    rw [network, ran_map]
    exact Prod.ext (congrArg (·.1) e) (congrArg (·.2.w) e)
  have bad (j) : y.w.log.Corrupt j ↔ j = i := (h.bad j).trans (and_iff_left hn)
  have fl : fallen y.w = {i} := by ext j; rw [mem_fallen, bad, mem_singleton]
  have source {j : Party three} {run x u m} (e : .step j run x u m ∈ y.w.log.events) : ∃ k < 27, x = c.input k j ∧ u = upWord (sd j k) := by
    have := mem_steps.2 ⟨_, _, e⟩
    rw [h.steps, List.mem_reverse, List.mem_map] at this
    obtain ⟨k, lt, e⟩ := this
    exact ⟨k, (List.mem_range.1 lt).trans_le (by split_ifs <;> omega), (Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm.trans (hd j k)⟩
  have told {j run t} (e : y.w.log.Started j run t) : t = .sign c.r := let ⟨_, _, e⟩ := e; let ⟨_, _, a, _⟩ := source e; (cmd a.symm).2
  obtain ⟨g, hg⟩ : ∃ g : Party three, g ≠ i := exists_ne i
  have up := (asRead_bad y.w g).not.2 ((bad g).not.2 hg)
  have pub : y.w.log.pub.1 = (kept z key.up).map (·.2.1) := congrArg (·.1) h.pub
  obtain ⟨v, hv⟩ := has g
  have mv : (g, key.up, v) ∈ kept z key.up := (mem_kept home).2 ((congrArg (·.2.stored) hz : z.s.stored = _) ▸ List.mem_map.2 ⟨_, hv, rfl⟩)
  have mk : key.up ∈ y.w.log.pub.1 := pub ▸ List.mem_map.2 ⟨_, mv, rfl⟩
  have one (k) (u : k ∈ y.w.log.pub.1) : k = key.up := by
    obtain ⟨_, u', rfl⟩ := List.mem_map.1 (pub ▸ u); exact kept_one u'
  have sh : c.r.share = holding three Unit N.level y.w.log.pub.1 key.up := by
    rw [pub, kp, up_pub (G := three) (C := ∅) l₀]; exact (up_holding (G := three) (C := ∅) (level := fun _ _ => 3) (level' := N.level) (fun _ => rfl) _ key).symm
  refine ⟨((ws, some σ), y.w), play_mem (low ▸ hp) 0 0 (all ▸ ran_mem o _ w₀), fl, fun j => ?_, fun u => ?_, fun k u j => ?_, fun k u j => ?_, ⟨?_, ?_⟩,
    ⟨key.up, mk, sh, rfl, rfl, g, up, (g, key.up, v), ?_, rfl, rfl⟩, σ, rfl, ?_, fun msg => ⟨?_, ?_⟩⟩
  · rw [inputs_steps, h.steps]; simp [hn]
  · obtain ⟨a, ma, lv, p₁, p₂, p₃⟩ := R.inside n u hn i
    refine ⟨MoulinMajority.Sealed.OnBytes.Proc.up (G := three) (C := ∅) a, by rw [h.frozen hn, tr]; exact congrArg (Option.map _) ma, lv, by rwa [up_depth (G := three) (C := ∅) a, up_waits (G := three) (C := ∅) a], fun a b => (up_ready _).trans (p₂ a b), fun u => ?_⟩
    obtain ⟨b, mb, wt, ec⟩ := p₃ u
    exact ⟨upPhase (G := three) (C := ∅) b, congrArg (Option.map _) mb, (Option.isSome_map ..).trans wt,
      fun v => ec ((congrArg (·.echo) (up_faceAt (G := three) (C := ∅) b)).symm.trans v)⟩
  · obtain ⟨y, e⟩ := R.batch k u j
    exact ⟨y, (word _ (by omega) j).trans (congrArg _ e)⟩
  · exact (word _ (by omega) j).trans (congrArg _ (R.phase k u j))
  · rw [read_fallen, fl]; exact fun ρ => (card_le_card inter_subset_right).trans (by simp [Setup.f])
  · intro j _ _ _ t rid _ _ e
    obtain ⟨_ | _, e, u⟩ := List.mem_map.1 e <;> cases u
    obtain ⟨k, lt, -, e⟩ := source e
    obtain ⟨a, ma, e⟩ := Option.map_eq_some_iff.1 (congrArg (·.2) e).symm
    refine ⟨g, by rw [← (Prod.mk.inj e).1, ((R.marks k lt j).2 a ma).1]; exact mem_univ _, up, ?_⟩
    rw [ages_steps, h.steps, if_neg fun u => hg u.1, List.filterMap_reverse, List.nodup_reverse, List.filterMap_map]
    refine (rising (a := fun k => Turns.ageOf (dk g k)) 27 fun k u => ⟨(R.marks k u g).1, fun v e => ?_⟩).1
    obtain ⟨b, e₁, rfl⟩ := Option.map_eq_some_iff.1 e
    have e₂ := (Option.filter_eq_some_iff.1 e₁).1
    dsimp only at e₂
    rw [hd] at e₂
    obtain ⟨b', e₃, rfl⟩ := Option.map_eq_some_iff.1 e₂
    exact ((R.marks k u g).2 b' e₃).2
  · have e := h.held g
    rw [Option.not_isSome_iff_eq_none.1 ((h.taken g).not.2 fun u => hg u.1), Option.getD_none] at e
    rw [show (asRead y.w).state g = _ from e, trail_store, st]
    exact mem_mine.2 mv
  · rw [Model.valid, Hop.via_bind, fixed_bind, show fixed o (((layered N.form).verify _ c.r.share.key c.r.msg σ).via N.oracle) = .pure True from
      (fixed_low _).trans (low ▸ acc), PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, sh ▸ protects mk one home (fun _ _ => rfl) (fun _ _ _ _ _ e => nomatch told e) (by rw [fl, card_singleton]; decide) _⟩)
  · rintro ⟨k, mk', -, S, ts, -, many, did⟩
    obtain rfl : S = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) many)
    obtain ⟨_, _, _, e⟩ := did g (mem_univ _) up
    exact congrArg (·.msg) (Command.sign.inj (told ((asRead_started ..).1 e)))
  · rintro rfl
    refine ⟨key.up, mk, rfl, univ, [0], by rw [show key.up.committee = 0 from home, single_three.2.1], (card_fin 3).ge, fun j _ u => ?_⟩
    obtain ⟨run, _, e⟩ := mem_steps.1 (show (c.input 20 j, heard N o c.input w₀ j 20) ∈ stepsOf y.w j by
      rw [h.steps, if_neg fun v => u ((asRead_bad ..).2 ((bad j).2 v.1))]
      exact List.mem_reverse.2 (List.mem_map.2 ⟨20, by decide, rfl⟩))
    exact ⟨j, rfl, run, (asRead_started ..).2 ⟨_, _, e⟩⟩
theorem signsAcrossFall : SignsAcrossFall :=
  let ⟨y, apart⟩ := apart_bytes; let ⟨N, o, c, _, h⟩ := signs_at y fun N _ => apart _ N single_three.1; ⟨N, o, c, h⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
