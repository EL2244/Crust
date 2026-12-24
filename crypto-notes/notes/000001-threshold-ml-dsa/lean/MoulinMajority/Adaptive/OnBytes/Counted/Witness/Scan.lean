import Cost.Proof.Paths
import MoulinMajority.Adaptive.Counted.Witness.Walk
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Codes
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Met
/-! # Programs that pass over all earlier moves do not fit the count -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Met
open Cost.Data (code)
open MoulinMajority.Adaptive.Counted (Instance)
open MoulinMajority.Adaptive.Counted.Witness (ends_both fst_pair snd_pair trios least least_mem least_inj out_small nat_size)
open MoulinMajority.Adaptive.OnBytes.Witness
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup}

/-! ## What a pass costs -/
section
variable {I' Q' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ z, Data (R' z)] {E : Library} {ρ b : ℕ} {α' : Type} [Data α'] {M : Reduction}
  {ok : Val → Prop} {o : Win} {q : Call G → Bool} (some : ∀ z, ∃ r : R' z, (code r).size ≤ ρ)
include some
theorem last_state {P} : ∀ (xs : List (Call G)) n s T, (∀ u ∈ xs, ¬ q u) → Along R' E ρ M P n xs s →
    M.Own α' R' E q ρ b ok (script o xs) s T → ∃ s', ok s' ∧ P (n + xs.length) [] s'
  | [], _, s, _, _, w, h => ⟨s, h.1, w⟩
  | x :: xs, n, s, T, hx, w, h => by
    have := h.2
    rw [if_neg (hx x List.mem_cons_self)] at this
    obtain ⟨r, _, _, ⟨-, -, h₂⟩, h₃⟩ := ends_both some this w.2
    simpa [add_assoc, add_comm] using last_state xs _ _ _ (fun u m => hx u (List.mem_cons_of_mem _ m)) h₃ h₂
theorem pay_walk : ∀ (xs : List (Call G)) n s T, (∀ u ∈ xs, ¬ q u) →
    Along R' E ρ M (fun n l s => ∀ x ∈ l.head?, Cost.Ends R' E ρ (fun r _ => n ≤ r.2) (run E M.host ((code x).pair s)) 0) n xs s →
    M.Own α' R' E q ρ b ok (script o xs) s T → xs.length * (2 * n + xs.length) ≤ 2 * T + xs.length
  | [], _, _, _, _, _, _ => by simp
  | x :: xs, n, s, T, hx, w, h => by
    have := h.2
    rw [if_neg (hx x List.mem_cons_self)] at this
    obtain ⟨r, u, _, ⟨h₁, -, h₂⟩, h₃, h₄⟩ := ends_both some this (ends_and (w.1 x rfl) w.2)
    have := pay_walk xs _ _ _ (fun u m => hx u (List.mem_cons_of_mem _ m)) h₄ h₂
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁
    rw [Nat.add_sub_cancel_left] at this
    rw [List.length_cons]; nlinarith
theorem from_first {P T xs ι} {i : I'} (hi : (code i).size ≤ ι) (w : From R' E ρ M i xs P)
    (h : M.Costs I' α' R' E q ρ b (fun _ => script o xs : Adversary G Win) ι T ok) :
    ∃ s, ∃ T' ≤ T, Along R' E ρ M P 0 xs s ∧ M.Own α' R' E q ρ b ok (script o xs) s T' :=
  let ⟨_, _, _, ⟨_, _, h₂⟩, h₃⟩ := ends_both some (h i hi) w
  ⟨_, _, Nat.sub_le .., h₃, h₂⟩
theorem walk_costs {T xs ι} {i : I'} (hi : (code i).size ≤ ι) (hx : ∀ u ∈ xs, ¬ q u) (w : Walks R' E ρ M i xs)
    (h : M.Costs I' α' R' E q ρ b (fun _ => script o xs : Adversary G Win) ι T ok) : xs.length * (xs.length - 1) / 2 ≤ T := by
  obtain ⟨s, T, le, a, own⟩ := from_first some hi w h
  have := pay_walk some _ _ _ _ hx a own
  rw [mul_zero, zero_add] at this
  rw [Nat.mul_sub_one]; omega
end

/-! ## Short programs that keep the list of moves -/
/-- One more empty key. -/
def more : Code := .pair (.num 1) (.pair (.num 1) .id)
/-- One item less. -/
def less : Code := .pair (.num 1) .snd
/-- A pass along the list in the second part of the input. -/
def along : Code := .comp (.loop less) (.pair .snd .snd)
/-- The host keys are empty, and the state is the list of moves. A query passes along it, and so does the code h. -/
def keeper (n : ℕ) (h : Code) : Reduction :=
  ⟨.pair (.comp (.loop more) (.pair (.num n) (.num 0))) (.num 0), along, .pair (.num 0) (.comp .fst (.pair .id h)), .num 0⟩
variable (E : Library)
theorem passes {b : Code} {f : Val → Val} {c : ℕ} (h : ∀ s, run E b s = pure ((num 1).pair (f s), c)) : ∀ n s, ∃ k,
    Cost.again (run E b) n s = pure (f^[n] s, k) ∧ n ≤ k ∧ (n < 2 ^ 256 → k ≤ (c + 256) * n + 1)
  | 0, _ => ⟨1, rfl, by omega, by omega⟩
  | n + 1, s => by
    obtain ⟨k, e, h₁, h₂⟩ := passes h n (f s)
    have : 0 < (n + 1).size := Nat.size_pos.2 n.succ_pos
    refine ⟨c + k + (n + 1).size, by simp [Cost.again, h, e, fst_pair, snd_pair], by omega, fun l => ?_⟩
    have := Nat.size_le.2 l; have := h₂ (by omega)
    rw [mul_add]; omega
theorem run_along (v s : Val) : ∃ w k, run E along (v.pair s) = pure (w, k) ∧ s.rounds ≤ k ∧ (s.rounds < 2 ^ 256 → k ≤ 260 * s.rounds + 5) := by
  obtain ⟨k, e, h, h'⟩ := passes E (b := less) (f := Val.snd) (c := 4) (fun _ => by simp [less, run]) s.rounds s
  exact ⟨_, _, by simp [along, run, fst_pair, snd_pair, e]; rfl, by omega, fun l => by have := h' l; omega⟩
theorem empty_keys : ∀ n, (Val.pair (num 1))^[n] (num 0) = code (fun _ : Fin n => ([] : Bytes))
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', empty_keys n]; exact (congrArg (code (α := List Bytes)) (List.ofFn_succ (f := fun _ => []))).symm
variable {h : Code} {n ρ : ℕ} {I' Q' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ z, Data (R' z)]
theorem run_first (hn : n < 2 ^ 256) (v : Val) : ∃ k ≤ 263 * n + 263,
    run E (keeper n h).first v = pure ((code fun _ : Fin n => ([] : Bytes)).pair (num 0), k) := by
  obtain ⟨k, e, -, u⟩ := passes E (b := more) (f := Val.pair (num 1)) (c := 7) (fun _ => by simp [more, run]) n (num 0)
  have := Nat.size_le.2 hn; have := u hn
  exact ⟨n.size + 1 + 1 + 1 + k + 1 + 1 + 1, by omega, by simp [keeper, run, fst_pair, snd_pair, Val.rounds, e, empty_keys]⟩
theorem run_host {v w k} (e : run E h v = pure (w, k)) : run E (keeper n h).host v = pure ((num 0).pair v, k + 6) := by
  simp [keeper, run, fst_pair, e]; congr 2; omega
theorem keeper_from (hn : n < 2 ^ 256) (hh : ∀ v s : Val, ∃ w k, run E h (v.pair s) = pure (w, k)) {P : ℕ → List (Call G) → Val → Prop}
    (hP : ∀ m l s, m ≤ s.rounds → P m l s) (i : I') (xs) : From R' E ρ (keeper n h) i xs P := by
  have go : ∀ (xs : List (Call G)) m s, m ≤ s.rounds → Along R' E ρ (keeper n h) P m xs s := fun xs => by
    induction xs with
    | nil => exact fun m => hP m _
    | cons x xs ih =>
      refine fun m s u => ⟨hP _ _ _ u, ?_⟩
      obtain ⟨_, _, e⟩ := hh (code x) s
      rw [run_host E e]; exact ih _ _ (Nat.succ_le_succ u)
  obtain ⟨k, -, e⟩ := run_first E (h := h) hn (code i)
  rw [From, e]; exact go _ _ _ (Nat.zero_le _)
theorem keeper_walks (hn : n < 2 ^ 256) (i : I') (xs : List (Call G)) : Walks R' E ρ (keeper n along) i xs :=
  keeper_from E hn (fun v s => (run_along E v s).imp fun _ => .imp fun _ u => u.1) (fun m _ s u x _ => by
    obtain ⟨_, _, e, u', -⟩ := run_along E (code x) s
    rw [run_host E e]; exact (u.trans u').trans (Nat.le_add_right ..)) i xs
theorem keeper_costs (hn : G.n < 2 ^ 256) {C B T b : ℕ} {o : Win} {xs : List (Call G)} (hb : 3 * G.n < b) (ho : (code o).size ≤ B)
    (hx : ∀ x ∈ xs, ¬ x.isOra ∧ (code x).size ≤ B) (hh : ∀ v s : Val, s.rounds ≤ xs.length → ∃ w, ∃ k ≤ C, run E h (v.pair s) = pure (w, k))
    (hT : 2 ^ 20 + 263 * G.n + 263 + (xs.length * (B + C + 6) + B + 2) ≤ T) :
    (keeper G.n h).Costs Instance Prop Hash E Call.isOra (2 ^ 14) b (fun _ => script o xs : Adversary G Win) (2 ^ 20) T fun _ => True := fun i hi => by
  have go : ∀ (l : List (Call G)) s T, (∀ x ∈ l, x ∈ xs) → s.rounds + l.length ≤ xs.length → l.length * (B + C + 6) + B + 2 ≤ T →
      (keeper G.n h).Own Prop Hash E Call.isOra (2 ^ 14) b (fun _ => True) (script o l) s T := fun l => by
    induction l with
    | nil => exact fun s T _ _ u => ⟨trivial, show 1 + _ ≤ T by omega, ⟨False, by simp [code]⟩, show 1 ≤ T - (1 + _) by omega⟩
    | cons x l ih =>
      intro s T m hs u
      obtain ⟨_, k, hk, e⟩ := hh (code x) s (by omega)
      obtain ⟨move, short⟩ := hx x (m x List.mem_cons_self)
      rw [List.length_cons] at hs u
      rw [add_mul] at u
      refine ⟨trivial, (if_neg move).mpr ?_⟩
      rw [Pays, run_host E e]
      exact ⟨show k + 6 + _ ≤ T by omega, ⟨by cases x <;> first | exact (move rfl).elim | exact ⟨none, rfl⟩ | exact ⟨_, rfl⟩, show 1 ≤ b by omega⟩,
        ih _ _ (fun y u => m y (List.mem_cons_of_mem _ u)) (show s.rounds + 1 + _ ≤ _ by omega) (show _ ≤ T - (k + 6 + _) by omega)⟩
  obtain ⟨k, hk, e⟩ := run_first E (h := h) hn (code i)
  rw [Pays, e]
  exact ⟨show k + _ ≤ T by omega, ⟨⟨_, rfl⟩, (fun_size' (b := 2) _ fun _ => le_rfl).trans (by omega)⟩,
    go _ _ _ (fun _ => id) (zero_add _).le (show _ ≤ T - (k + _) by omega)⟩
theorem keeper_size (hn : n < 2 ^ 256) (u : h.size ≤ 16) : (keeper n h).size ≤ 2 ^ 9 := by
  have := Nat.size_le.2 hn
  simp [keeper, along, more, less, Reduction.size, Code.size]; omega

theorem scan_fails : ScanFails := fun G k x xs o z hn hM hx ho hz => by
  refine ⟨brief_script hM (fun u m => (hx u m).2) ho, fun y η E c M i Q' R' α' _ _ _ ρ some w lt h => ?_,
    keeper G.n .id, keeper_size hn (by decide), fun E b hb => ⟨fun i => keeper_from E hn (fun _ _ => ⟨_, _, rfl⟩) (fun m _ s u => ?_) i xs,
      keeper_costs E hn (C := 1) hb ho hx (fun _ _ _ => ⟨_, _, le_rfl, rfl⟩) (by nlinarith)⟩⟩
  · obtain ⟨s, T, -, a, own⟩ := from_first some (Adaptive.Counted.Witness.sizes.1 i) w h.2
    obtain ⟨s', ok, p⟩ := last_state some xs _ _ _ (fun u m => (hx u m).1) a own
    obtain ⟨r, u, _, ⟨h₁, -⟩, h₂⟩ := ends_both some (ok.1 z hz) p
    dsimp only at h₁; omega
  · obtain ⟨_, _, e, u', -⟩ := run_along E (code z) s
    exact (congrArg (Cost.Ends _ _ _ _ · 0) e).mpr (u.trans u')
theorem log_fails : LogFails := fun G k x o n hn ho => by
  have all {p : Call G → Bool} (h : p (.prf [] (label "pair") [] 0) = false) (i : Party G → Bytes) := script_calls p o (.replicate n (.prf [] (label "pair") [] 0)) 0
    (by rw [List.countP_replicate, h]; rfl)
  refine ⟨⟨⟨fun i => Law.calls_mono (all rfl i) (Nat.zero_le _), fun i => ⟨all rfl i, script_spends ho _⟩⟩, by omega, by norm_num, fun i =>
    ⟨script_calls _ _ _ _ (List.countP_le_length.trans List.length_replicate.le), all (decide_eq_false fun u => u.2.2.not_ge
      (show (code (13, ([] : Bytes), label "pair", ([] : Bytes), (0 : Fin (2 ^ 14)))).size ≤ 2 ^ 8 by decide +kernel)) i⟩⟩,
    fun y E c T M p i hi w lt h => lt.not_ge ?_, keeper 0 along, keeper_size (by norm_num) (by decide), fun E i => keeper_walks E (by norm_num) i _⟩
  simpa using walk_costs (by rintro (_ | _) <;> exact ⟨none, show 1 ≤ _ by decide⟩) (sizes.2.1 i hi) (by simp [Kem.Call.passes]) w h.2.1

/-! ## The game serves all falls -/
theorem all_fall {k : Kit G} (hk : k.host = id) (o : Win) : ∀ (l : List (Party G)) (s : OnBytes.Witness.St k), Agree s → s.safe.sources = [] → l.Nodup →
    (∀ h ∈ l, h ∉ s.wire.fallen) → G.Bears (s.wire.fallen ∪ l.toFinset) →
    Leaves (fun r => (St.steps r.2).fallen = s.wire.fallen ∪ l.toFinset) (((script o (l.map .fall)).via Call.read).serve (Γ k).host s)
  | [], s, a, _, _, _, _ => a.1.trans (by simp)
  | j :: l, s, a, z, nd, out, b => by
    have p : k.places j = {j} := by ext i; simp [mem_places, hk]
    have e : s.wire.fallen ∪ (j :: l).toFinset = s.wire.fallen ∪ k.places j ∪ l.toFinset := by rw [p, List.toFinset_cons, insert_eq, union_assoc]
    rw [e] at b ⊢
    show Leaves _ (((Γ k).host (.fall j) s).bind _)
    rw [host_fall k s j a (by rw [z]; rfl) (by rw [hk]; rfl) (out j List.mem_cons_self) (Adaptive.Witness.bears_mono b subset_union_left)]
    exact all_fall hk o l (fellAll s j) (agree_fell a (by rw [hk]; rfl)) z nd.of_cons (fun i m c => (mem_union.1 c).elim (out i (List.mem_cons_of_mem _ m))
      fun c => (List.nodup_cons.1 nd).1 (mem_singleton.1 (show i ∈ {j} from p ▸ c) ▸ m)) b
theorem trios_width (m : ℕ) : width (triosKit m) ≤ 1 :=
  Finset.sup_le fun _ _ => card_le_one.2 fun _ ha _ hb => (mem_places.1 ha).trans (mem_places.1 hb).symm
theorem walk_fails : WalkFails := ⟨MoulinMajority.Counted.Witness.sampler, fun m hm B hB => by
  obtain ⟨lo, hi⟩ := mem_Icc.1 hB
  have fit := Adaptive.Counted.Witness.trios_fit (m := m)
  have hn : (trios m).n < 2 ^ 256 := show 3 * m < _ by omega
  have one := trios_width m
  have len : (sweeping m).length = m := by simp [sweeping]
  have all : ∀ x ∈ sweeping m, ¬ x.isOra ∧ (code x).size ≤ 2567 := fun x h => by
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 h
    have := nat_size ((least ρ).2.trans hn); have := nat_size (n := 15) (k := 4) (by decide)
    exact ⟨nofun, show (code 15).size + (code (least ρ).val).size + 1 ≤ _ by omega⟩
  refine ⟨⟨given_plain ⟨fit, le_rfl, MoulinMajority.Counted.Witness.samples, by simp only [trios]; omega, fun j => (Nat.div_le_self ..).trans_lt (j.2.trans hn),
    fun _ => show 3 < _ by norm_num, Nat.zero_le _⟩ ⟨fit, fun j => ?_, fun _ => rfl, twice_ok.2.2.2⟩ rfl (show 1 < _ by norm_num) (by omega),
    fun h => ⟨fit, le_rfl, le_rfl, le_rfl, (Nat.mul_le_mul_right _ (Nat.add_le_add_left one _)).trans (by omega)⟩,
    brief_script len.le (fun x h => (all x h).2.trans (by dsimp only; omega)) (out_small.trans (by dsimp only; omega)), fun g pk s h => ?_⟩,
    fun y η E c M i Q' R' α' _ _ _ ρ some w lt h => lt.not_ge (by
      simpa only [len] using walk_costs some (Adaptive.Counted.Witness.sizes.1 i) (fun x h => (all x h).1) w h.2),
    keeper _ along, keeper_size hn (by decide), fun E b hb => ⟨fun i => keeper_walks E hn i _,
      keeper_costs E hn (C := 260 * m + 5) (show 3 * (3 * m) < b by omega) out_small all (fun v s u => ?_) (by rw [len]; show _ + 263 * (3 * m) + _ + _ ≤ _; nlinarith)⟩⟩
  · exact (show j.val % 3 + 1 ≤ 3 by omega).trans ((fit.2 _).2.2.resolve_left (ne_empty_of_mem (mem_filter.2 ⟨mem_univ j, rfl⟩))).2.1
  · obtain ⟨h1, h2, h3⟩ := first_state h
    have nd : ((List.finRange m).map fun ρ => (least ρ : Party (trios m))).Nodup := (List.nodup_finRange m).map least_inj
    have := all_fall (k := triosKit m) rfl (.shareModQ 0 0) _ s ⟨by rw [h1, h2]; rfl, by simp [h1]⟩ h3 nd (by simp [h1]) fun ρ => (card_le_one.2 fun a ha b hb => by
      simp only [h1, empty_union, mem_inter, Setup.members, mem_filter, List.mem_toFinset, List.mem_map] at ha hb
      obtain ⟨⟨-, ha⟩, i, -, rfl⟩ := ha
      obtain ⟨⟨-, hb⟩, j, -, rfl⟩ := hb
      exact congrArg Adaptive.Counted.Witness.least (Fin.ext (((mem_filter.1 (least_mem i)).2.symm.trans ha).trans (hb.symm.trans (mem_filter.1 (least_mem j)).2)))).trans_eq (by simp [Setup.f, trios])
    rw [List.map_map] at this
    exact Adaptive.Witness.Won.leaves_mono (fun r e => by rw [e, h1, empty_union, List.toFinset_card_of_nodup nd]; simp) _ this
  · obtain ⟨w, k, e, -, u'⟩ := run_along E v s
    rw [len] at u
    exact ⟨w, k, (u' (by omega)).trans (by omega), e⟩⟩
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
