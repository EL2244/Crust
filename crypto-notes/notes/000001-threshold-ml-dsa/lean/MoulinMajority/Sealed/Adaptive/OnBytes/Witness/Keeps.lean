import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Falls
import MoulinMajority.Sealed.Adaptive.Witness.Met
import MoulinMajority.Sealed.Adaptive.Witness.Falls
import MoulinMajority.Proof.ByteEncode
/-! # Logs with falls, a set-up that keeps one key, and the bytes of a task -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Witness (Path script large afterAll afterAll_falls afterAll_stored path_falls large_bears large_fit)
open MoulinMajority.Adaptive.Witness.Won (script_calls script_falls script_moves)
open MoulinMajority.Adaptive.Sealed.Witness (key_path script_none script_mem share_of calls_any mem_mine one_call joined_curve share_own place_of)
open MoulinMajority.Witness.Keyed (s₁)
open Moulin.Proof.Box (Finds)
variable {G : Setup} {V α β : Type} {N : Setting G V} {o : Tables G}
set_option exponentiation.threshold 2100

/-! ## Logs with falls -/
section
variable {z : Config (onBytes N)}
theorem honest_iff {h c} : (model N.form).Honest (asRead z).log h c ↔ c ∉ fallen z := by
  rw [mem_fallen, ← asRead_bad]
  exact ⟨fun u v => u.2 ⟨c, rfl, v, fun x => x.1⟩, fun u => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => u (e ▸ v)⟩⟩
theorem dishonest_le (h : Holding (types G V)) : #{c ∈ h.com.parties | ¬ (model N.form).Honest (asRead z).log h c} ≤ #(fallen z) :=
  card_le_card fun _ m => not_not.1 (honest_iff.not.1 (mem_filter.1 m).2)
theorem not_enough {h : Holding (types G V)} {P} (few : #(fallen z) < h.com.T) (no : ∀ c, ¬ P c) : ¬ (model N.form).Enough (asRead z).log h P := fun u =>
  absurd (le_trans u (card_le_card fun _ m => not_not.1 (honest_iff.not.1 ((mem_filter.1 m).2.resolve_left (no _))))) (not_le.2 few)
theorem not_agreed {h : Holding (types G V)} (few : #(fallen z) < h.com.T) (mute : ∀ i run h c x, ¬ z.log.Started i run (.reshare h c x)) (strict new) :
    ¬ (model N.form).Agreed (asRead z).log strict h new := fun ⟨x, a⟩ => by
  cases strict
  · obtain ⟨_, -, i, -, run, u⟩ := a; exact mute _ _ _ _ _ ((asRead_started ..).1 u)
  · exact not_enough few (fun _ ⟨_, _, _, u⟩ => mute _ _ _ _ _ ((asRead_started ..).1 u)) a
theorem given {pub : (types G V).Pub} {key} (mk : key ∈ pub.1) (one : ∀ k ∈ pub.1, k = key) (home : key.committee = 0) (lv : ∀ l no, N.level l no = G.threshold 0) :
    Given N.level pub (holding G V N.level pub.1 key) := ⟨key, mk, rfl, fun k v _ => by rw [one k v, home]; exact ⟨rfl, (lv ..).le⟩⟩
/-- A key that all kept shares carry is protected while fewer machines than the threshold have fallen. -/
theorem protects {key} (mk : key ∈ z.log.pub.1) (one : ∀ k ∈ z.log.pub.1, k = key) (home : key.committee = 0) (lv : ∀ l no, N.level l no = G.threshold 0)
    (mute : ∀ i run h c x, ¬ z.log.Started i run (.reshare h c x)) (few : #(fallen z) < G.threshold 0) (strict) :
    (model N.form).Protects (asRead z).log strict (holding G V N.level z.log.pub.1 key) := by
  have few' : #(fallen z) < (holding G V N.level z.log.pub.1 key).com.T := few.trans_eq (lv ..).symm
  refine ⟨.inl (given mk one home lv), fun h v => ?_⟩
  obtain rfl : h = holding G V N.level z.log.pub.1 key := by
    induction v with
    | first => rfl
    | next _ a ih => subst ih; exact (not_agreed few' mute _ _ a).elim
  exact ⟨(dishonest_le _).trans_lt few', (dishonest_le _).trans (Nat.le_sub_one_of_lt few')⟩
/-- With no command each message is new. -/
theorem new_of {f : Forgery (types G V)} (few : #(fallen z) < f.origin.com.T) (mute : ∀ i run x, ¬ z.log.Started i run x) (level) :
    (model N.form).New (asRead z).log (asRead z).log.Approved false level f := fun h v u => by
  obtain rfl : h = f.origin := by
    clear u
    induction v with
    | first => rfl
    | next _ a _ _ ih => subst ih; exact (not_agreed few (fun _ _ _ _ _ => mute _ _ _) _ _ a).elim
  have no {c r} : ¬ (asRead z).log.Approved c r := fun ⟨_, _, _, u⟩ => mute _ _ _ ((asRead_started ..).1 u)
  fin_cases level
  · obtain ⟨r, -, c, -, a⟩ := u; exact no a
  · exact not_enough few (fun _ ⟨_, _, a⟩ => no a) u
  · obtain ⟨r, -, a⟩ := u; exact not_enough few (fun _ => no) a
  · obtain ⟨r, -, a, -⟩ := u; exact not_enough few (fun _ => no) a
  · obtain ⟨r, -, a, -⟩ := u; exact not_enough few (fun _ => no) a
theorem read_fallen : ({j | (asRead z).log.Corrupt j} : Finset (Party G)) = fallen z := by ext j; simp only [mem_filter, mem_univ, true_and, asRead_bad, mem_fallen]
/-- With no step the budget asks for few falls alone. -/
theorem budget_quiet (quiet : ∀ i run x y n, .step i run x y n ∉ z.log.events) : Budget (asRead z).log ↔ G.Bears (fallen z) := by
  refine ⟨fun b => read_fallen ▸ b.1, fun b => ⟨read_fallen ▸ b, fun _ _ _ _ _ _ _ _ u => ?_⟩⟩
  obtain ⟨_ | _, m, e⟩ := List.mem_map.1 u
  exacts [(quiet _ _ _ _ _ m).elim, nomatch e]
end
/-- The machines of l fall. -/
theorem serve_list : ∀ (l : List (Party G)) (c : Config (onBytes N)), ∃ r c', (l.mapM (fall N)).serve (modelOnBytes N).answer c = pure (r, c') ∧
    c'.state = c.state ∧ c'.shared = c.shared ∧ c'.log.pub = c.log.pub ∧ ∀ e, e ∈ c'.log.events ↔ e ∈ c.log.events ∨ ∃ i ∈ l, e = .corrupt i
  | [], c => ⟨[], c, rfl, rfl, rfl, rfl, by simp⟩
  | j :: l, c => by
    have e (c : Config (onBytes N)) : ((j :: l).mapM (fall N)).serve (modelOnBytes N).answer c =
        (modelOnBytes N).answer (.corrupt j) c >>= fun r => (List.cons r.1 <$> l.mapM (fall N)).serve (modelOnBytes N).answer r.2 := by
      rw [List.mapM_cons]; rfl
    rw [e, Model.answer]
    split_ifs with u
    · obtain ⟨r, c', a, b, d, p, q⟩ := serve_list l { c with log := c.log.add (.corrupt j) }
      refine ⟨_, c', by rw [pure_bind, MoulinMajority.Threshold.serve_map', a]; rfl, b, d, p, fun e => (q e).trans ?_⟩
      simp only [Log.add, List.mem_cons, exists_eq_or_imp]; tauto
    · obtain ⟨r, c', a, b, d, p, q⟩ := serve_list l c
      have : Event.corrupt j ∈ c.log.events := by_contra fun v => u ⟨trivial, v⟩
      refine ⟨_, c', by rw [pure_bind, MoulinMajority.Threshold.serve_map', a]; rfl, b, d, p, fun e => (q e).trans ?_⟩
      simp only [List.mem_cons, exists_eq_or_imp]
      exact ⟨Or.imp_right .inr, fun v => v.elim .inl fun v => v.elim (fun v => .inl (v ▸ this)) .inr⟩
theorem serve_falls (l : List (Party G)) (c : Config (onBytes N)) : ∃ c',
    (∀ (α : Type) (a : α) x, (afterFalls N l a x).serve (modelOnBytes N).answer c = pure (a, c')) ∧
    c'.state = c.state ∧ c'.shared = c.shared ∧ c'.log.pub = c.log.pub ∧ ∀ e, e ∈ c'.log.events ↔ e ∈ c.log.events ∨ ∃ i ∈ l, e = .corrupt i :=
  let ⟨_, c', a, b⟩ := serve_list l c
  ⟨c', fun _ _ _ => by rw [afterFalls, MoulinMajority.Threshold.serve_map', a]; rfl, b⟩
/-- A path on which the goal is reached gives a chance above 0. -/
theorem reach_pos {P} {win : Goal (layered N.form) α} {A} (o : Tables G) {y} (m : y ∈ (fixed o (play N A)).support)
    (u : fixed o ((win y.1 (asRead y.2)).via N.oracle) = .pure True) (v : P (asRead y.2).log) : 0 < reachIf N P win A := by
  rw [reachIf, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o)
    (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [play, fixed_bind] at m
  obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [fixed_map, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨x, mx, ?_⟩, by simp⟩
  dsimp only at m ⊢
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨y, m, ?_⟩
  rw [fixed_bind, u, PMF.pure_bind]
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, v⟩).symm

/-! ## A set-up that keeps one key, and the bytes of a task -/
/-- Committee 0 keeps shares, with the given bytes, and names have 64 bytes. -/
def Shaped (N : Setting G V) (numbered : Bytes) : Prop := N.home = 0 ∧ N.committee = numbered ∧ ∀ key, (N.name key).length = 64
/-- The set-up that makes the acts xs and keeps the shares of one key. -/
def keeps (xs : List (Act G)) (key : KeyInfo) (numbered : Bytes) : Setting G Unit :=
  ⟨script ((), fun k => decide (k = key)) xs, fun _ _ => G.threshold 0, 0, numbered, fun _ => List.ofFn (0 : Common.Dig)⟩
theorem keeps_shaped (xs : List (Act G)) (key numbered) : Shaped (keeps xs key numbered) numbered := ⟨rfl, rfl, fun _ => List.length_ofFn⟩
/-- The kept shares. -/
def kept (z : Stand G) (key : KeyInfo) : Shares G := z.s.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
theorem kept_one {z : Stand G} {key y} (m : y ∈ kept z key) : y.2.1 = key := of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 m).2).1
theorem mem_kept {z : Stand G} {key : KeyInfo} (home : key.committee = 0) {j u} : (j, key, u) ∈ kept z key ↔ (j, key, u) ∈ z.s.stored := by
  simp [kept, home]
theorem play_mem {xs key numbered} {o : Tables G} {z} (hp : Path (fun y => o (.inl y)) .init xs z) (K h) {p : Net (keeps xs key numbered) α} {y}
    (m : y ∈ outcomes o p (begun _ () z (kept z key) K h)) : y ∈ (fixed o (play (keeps xs key numbered) fun _ => p)).support :=
  mem_play.2 ⟨_, script_mem _ hp, K, h, m⟩
/-- Bytes in which each place of a key holds its own number. -/
theorem apart_bytes : ∃ y : Bytes, ∀ (G : Setup) (N : Setting G Unit), G.Fit → N.committee = y → N.Apart := by
  obtain ⟨n, hn⟩ : ∃ n, 3 + 1568 * 128 ≤ n := ⟨_, le_rfl⟩
  refine ⟨(List.range n).map fun k => .ofNat 256 ((k - 3) / 1568), fun G N hG e i hi j hj u => ?_⟩
  have at' (j : Party G) : (N.key j)[0]? = some (.ofNat 256 (G.point j - 1)) := by
    have := hG.1 j
    rw [Setting.key, e, List.getElem?_take_of_lt (by norm_num), List.getElem?_drop, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
    congr 2; omega
  have a := congrArg Fin.val (Option.some.inj ((at' i).symm.trans ((congrArg (·[0]?) u).trans (at' j))))
  have := hG.1 i; have := hG.1 j
  simp only [Fin.val_ofNat] at a
  exact (hG.2 N.home).1.injOn hi hj (by omega)
theorem encode_le : ∀ l : List Bytes, (∀ p ∈ l, p.length < 2 ^ 13) → (encode l).length ≤ (l.map (·.length + 3)).sum
  | [], _ => le_rfl
  | p :: l, h => by
    have := encode_le l fun q m => h q (.tail _ m)
    have lt := h p (.head _)
    have : (8 * p.length).log2 < 16 := by
      rcases Nat.eq_zero_or_pos (8 * p.length) with e | e
      · rw [e]; decide
      · exact (Nat.log2_lt e.ne').2 (by omega)
    simp only [encode_form, List.flatMap_cons, List.length_append, List.length_cons, List.length_reverse, le, List.length_map, List.length_range, List.map_cons,
      List.sum_cons] at *
    omega
/-- At each table some bytes name the batch of all machines and pass both tests. -/
theorem task_bytes (all : G.members 0 = univ) (few : G.n ≤ 128) {xs key numbered} {pub : List KeyInfo} (mk : key ∈ pub) (one : ∀ k ∈ pub, k = key) (o : Tables G) :
    ∃ task parts, task.length < 2 ^ 10 ∧ (keeps xs key numbered).task pub parts = some (.batch univ key 4) ∧
      fixed o ((keeps xs key numbered).order pub (.open 0 task 0 0)) = .pure (.start 0 (.batch univ key 4) (2 ^ 65, 0) parts) := by
  let N := keeps xs key numbered
  let zero : Bytes := List.ofFn (0 : Common.Dig)
  let cohort : Common.Dig := o (.inr (.inl (hashIn "cohort" [numbered])))
  obtain ⟨named, hn, ln⟩ : ∃ y : Bytes, eval o (keyHash key) = y ∧ y.length = 64 := ⟨_, rfl, List.length_ofFn⟩
  let parts : List Bytes := [text "moulin-m-1", [2], [4], List.ofFn cohort, counted (((univ : Finset (Party G)).sort (· ≤ ·)).map G.point), zero, named, text "sealed"]
  have one' (n : ℕ) : le 1 n = [.ofNat 256 n] := by simp [le]
  have e : N.task pub parts = some (.batch univ key 4) := by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, decide_eq_true rfl⟩ : (pub.find? (N.name · = zero)).isSome)
    cases one k (List.mem_of_find?_eq_some e)
    have S : ((G.members 0).filter fun i => (counted (((univ : Finset (Party G)).sort (· ≤ ·)).map G.point)).tail.contains (.ofNat 256 (G.point i))) = univ := by
      rw [all]
      refine filter_true_of_mem fun i _ => List.contains_iff_mem.2 ?_
      rw [counted, one', List.singleton_append, List.tail_cons]
      exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem ((mem_sort _).2 (mem_univ i)), by rw [one']; exact .head _⟩
    simp only [Setting.task, parts, e, show N.home = 0 from rfl, S, Option.bind_some]
    rw [if_pos ⟨trivial, trivial⟩]
    rfl
  have cl : (counted (((univ : Finset (Party G)).sort (· ≤ ·)).map G.point)).length = 1 + G.n := by
    simp [counted, one', comp_def, add_comm]
  have short : (encode parts).length < 2 ^ 10 := by
    have a : (text "moulin-m-1").length = 10 := by decide
    have b : (text "sealed").length = 6 := by decide
    refine (encode_le _ ?_).trans_lt ?_ <;> simp only [parts, zero, List.forall_mem_cons, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, a, b, cl, ln,
      List.length_ofFn, List.length_singleton] <;> simp <;> omega
  refine ⟨encode parts, parts, short, e, ?_⟩
  have : decodeParts (encode parts) = some parts := Byte.decode_encode _ (short.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
  rw [fixed_eval o (by rw [Setting.order]; split; exacts [fun _ _ _ _ => trivial, trivial])]
  simp only [Setting.order, this, Option.bind_some, show (keeps xs key numbered).task pub parts = _ from e, Option.map_some, eval_bind, eval_pure, hn]
  rw [if_pos ⟨rfl, rfl⟩, if_pos (show Task.slots _ = 0 from rfl), show ((0 : Fin (2 ^ 64)) : ℕ) + 2 ^ 64 * 2 = 2 ^ 65 by simp]
/-- A standing machine with no process starts one on bytes that pass the tests. -/
theorem starts {z : Config (onBytes N)} {j task parts t s} (hj : j ∉ fallen z) (fresh : (z.state j).2.procs 0 = none) (adm : Admits j (z.state j).1.1 t)
    (named : N.task ((z.state j).1.1.map (·.2.1)) parts = some t) (e : fixed o (N.order ((z.state j).1.1.map (·.2.1)) (.open 0 task 0 0)) = .pure (.start 0 t s parts)) :
    ∃ u z', (.nonce u, z') ∈ outcomes o (tell N j 0 (.inr (.open 0 task 0 0))) z ∧ ∃ a ∈ (z'.state j).2.procs 0, a.t = t := by
  have st : stepOf N o j (z.state j) (.inr (.open 0 task 0 0)) = ((.nonce (asks N o j (z.state j).1 (.nonce s)), none), (z.state j).1, ⟨(z.state j).2.armed,
      update (z.state j).2.procs 0 (some { t := t, source := s, nonce := asks N o j (z.state j).1 (.nonce s), parts := parts })⟩) := by
    rw [stepOf_eq, show eval o (ordered N (z.state j).1.1 (.inr (.open 0 task 0 0))) = .inr (.start 0 t s parts) from (eval_map ..).trans (congrArg _ (eval_of e)),
      Desk.step, if_pos ⟨fresh, adm, named⟩]
    rfl
  refine ⟨asks N o j (z.state j).1 (.nonce s), stepped o z j 0 (.inr (.open 0 task 0 0)), ?_,
    { t := t, source := s, nonce := asks N o j (z.state j).1 (.nonce s), parts := parts }, ?_, rfl⟩
  · show _ ∈ (fixed o ((modelOnBytes N).answer _ z >>= _)).support
    rw [fixed_bind, fixed_step, if_pos ⟨mem_fallen.not.1 hj, nofun⟩, PMF.pure_bind, st]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  · rw [stepped]; dsimp only; rw [update_self, st]; simp
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
