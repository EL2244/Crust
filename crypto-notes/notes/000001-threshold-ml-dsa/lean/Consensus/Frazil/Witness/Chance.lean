import Consensus.Frazil.Proof.Chance
/-! Witnesses and controls for the game on registration: 25 lines, terms of 4,000 heights, hashes and keys of 256 bits. -/
noncomputable section
namespace Consensus.Frazil.Registration.Witness.Chance
open Common Classical
open scoped ENNReal

/-! ## The sizes -/

/-- Uniform values of 256 bits. -/
def bits : PMF Str := (unif (Fin (2 ^ 256))).map Fin.val
/-- Two uniform values of 256 bits, each with its kind as a last bit. -/
def keys : PMF (Kind → Str) := bits.bind fun a => bits.map fun b c => if c then 2 * b + 1 else 2 * a
/-- Terms of 4,000 heights that close 100 below the turn. A signature is the owner key itself, since forgeries are outside
the game, and the test of form reads the kind from the last bit. -/
def rules : Rules where
  setting := 1
  term := 4000
  closing := 100
  hash _ := 0
  verify owner p := p.sig = owner
  form b key := key % 2 = b.toNat
  apply _ ids := ids
  committee l := l.length = 25

theorem bits_le (y : Str) : bits y ≤ 2⁻¹ ^ 256 := by
  have := mean_unif_set (α := Fin (2 ^ 256)) {a | a.val = y} 1
    (Set.encard_le_one_iff.2 fun a b ha hb => Fin.ext (ha.trans hb.symm))
  rw [bits, ← mean_ind_eq, mean_map]
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_fin, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div, ENNReal.inv_pow]
theorem bits_lt {y : Str} (h : y ∈ bits.support) : y < 2 ^ 256 := by
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact a.2
theorem keys_mem {k : Kind → Str} (h : k ∈ keys.support) :
    ∃ a b, a < 2 ^ 256 ∧ b < 2 ^ 256 ∧ k false = 2 * a ∧ k true = 2 * b + 1 := by
  obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨a, b, bits_lt ha, bits_lt hb, rfl, rfl⟩
theorem half₀ (a y : ℕ) (e : 2 * a = y) : a = y / 2 := by omega
theorem half₁ (a y : ℕ) (e : 2 * a + 1 = y) : a = y / 2 := by omega
theorem parity (a b : ℕ) : 2 * a ≠ 2 * b + 1 := by omega
theorem keys_le (c : Kind) (y : Str) : keys.map (· c) y ≤ 2⁻¹ ^ 256 := by
  rw [← mean_ind_eq, mean_map, keys, mean_bind]
  simp only [mean_map]
  cases c
  · simp only [Bool.false_eq_true, if_false, mean_const]
    exact (mean_mono _ fun a _ => ind_mono (half₀ a y)).trans ((mean_ind_eq bits (y / 2)).le.trans (bits_le _))
  · simp only [if_true, mean_const]
    exact (mean_mono _ fun a _ => ind_mono (half₁ a y)).trans ((mean_ind_eq bits (y / 2)).le.trans (bits_le _))
theorem keys_good : keys.toOuterMeasure {k | ¬ ((∀ b, rules.form b (k b)) ∧ k false ≠ k true)} ≤ 0 := by
  rw [← mean_ind]
  refine mean_le _ fun k hk => (ind_neg (not_not.2 ?_)).le
  obtain ⟨a, b, -, -, e₀, e₁⟩ := keys_mem hk
  refine ⟨fun c => ?_, e₀ ▸ e₁ ▸ parity a b⟩
  cases c <;> simp [rules, e₀, e₁, Nat.add_mod]

/-- Witness: with hashes and keys uniform on 2^256 values and a test of form that tells the kinds apart, the premises of
the bound hold with no failure of form, so each player with 2^128 calls, 128 lines and 2^32 items wins with chance at
most 2^-125. -/
theorem met (id owner number : Str) (N I q₁ q₂ : ℕ) (A : Player) (hq : q₁ + q₂ ≤ 2 ^ 128) (hN : N ≤ 128) (hI : I ≤ 2 ^ 32)
    (h₁ : ∀ h, (A.first h).Calls (fun _ => true) q₁) (h₂ : ∀ σ k, (A.second σ k).Calls (fun _ => true) q₂) :
    (Env.random fun _ => bits).law (game rules id owner number keys N I A) True ≤ 2⁻¹ ^ 125 := by
  refine (rare_holds rules id owner number keys bits N I q₁ q₂ 0 _ _ A bits_le keys_le keys_good h₁ h₂).trans ?_
  rw [zero_add]
  exact figure_holds q₁ q₂ N I hq hN hI

/-! ## The game with any verdict, and a first move that may read the keys -/

def play {σ : Type} (R : Rules) (id number : Str) (κ : PMF (Kind → Str))
    (first : (keys hashes : Kind → Str) → Hashing (State × List Block × σ))
    (second : σ → (Kind → Str) → Hashing (List Block))
    (verdict : (Kind → Str) → State → List Block → List Block → List (Input × Str) → Prop) : Hashing Prop := do
  let key ← sample κ
  let hash₀ ← call (R.setting, number, id, key false)
  let hash₁ ← call (R.setting, number, id, key true)
  let (s, early, σ) ← first key fun b => if b then hash₁ else hash₀
  let late ← second σ key
  let table ← readAll (inputs R id number key (early ++ late))
  pure (verdict key s early late table)

/-- The game is the case in which the first move does not read the keys and the verdict is the win. -/
theorem game_eq (R : Rules) (id owner number : Str) (κ : PMF (Kind → Str)) (N I : ℕ) (A : Player) :
    game R id owner number κ N I A =
      play R id number κ (fun _ => A.first) A.second fun k => Wins R id owner number N I k := rfl

theorem drawn {Z V α : Type} (ν : PMF V) (p : Prog Z (fun _ => V) α) {T : Tab (fun _ : Z => V)}
    (h : ∀ z v, T z = some v → v ∈ ν.support) :
    ∀ r ∈ (lawWith (ro fun _ => ν) p T).support, ∀ z v, r.2 z = some v → v ∈ ν.support := by
  refine lawWith_inv (Inv := fun T : Tab (fun _ : Z => V) => ∀ z v, T z = some v → v ∈ ν.support)
    (fun x s hs r hr z v e => ?_) p h
  rcases o : s x with _ | w
  · rw [ro_none _ o, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    by_cases c : z = x
    · subst c; simp only [Function.update_self, Option.some.injEq] at e; exact e ▸ hu
    · simp only [Function.update_of_ne c] at e; exact hs z v e
  · rw [ro_some _ o, PMF.mem_support_pure_iff] at hr
    subst hr; exact hs z v e

theorem play_sure {σ : Type} {R : Rules} {id number : Str} {κ : PMF (Kind → Str)} {ν : PMF Str}
    {first : (keys hashes : Kind → Str) → Hashing (State × List Block × σ)}
    {second : σ → (Kind → Str) → Hashing (List Block)}
    {verdict : (Kind → Str) → State → List Block → List Block → List (Input × Str) → Prop}
    (all : ∀ k ∈ κ.support, ∀ h T₀, ∀ a ∈ (lawWith (ro fun _ => ν) (first k h) T₀).support,
      ∀ r ∈ (lawWith (ro fun _ => ν) (second a.1.2.2 k) a.2).support, ∀ (H : Input → Str) table,
      (∀ b, H (point R id number k b) = h b) → (∀ z v, a.2 z = some v → H z = v) → (∀ u ∈ table, H u.1 = u.2) →
      (∀ x ∈ inputs R id number k (a.1.2.1 ++ r.1), H x ∈ ν.support) → verdict k a.1.1 a.1.2.1 r.1 table) :
    (Env.random fun _ => ν).law (play R id number κ first second verdict) True = 1 := by
  rw [Env.law_true]
  refine (mean_pure _ _).trans ?_
  show mean (lawWith (ro fun _ => ν) (play R id number κ first second verdict) fun _ => none) (fun r => ind r.1) = 1
  refine (mean_congr _ fun e he => ind_pos ?_).trans (mean_const _ 1)
  simp only [play, mem_lawWith_seq, mem_lawWith_pure, mem_lawWith_sample] at he
  obtain ⟨⟨k, T⟩, ⟨hk, rfl⟩, c₀, h₀, c₁, h₁, a, ha, r, hr, u, hu, rfl⟩ := he
  have v₀ := drawn ν _ (T := fun _ => none) (by simp) c₀ h₀
  have v := drawn ν _ (drawn ν _ (drawn ν _ (drawn ν _ v₀ c₁ h₁) a ha) r hr) u hu
  have s₀ : c₀.2 _ = some c₀.1 := sets ν (lawWith_call (ro fun _ => ν) _ _ ▸ h₀)
  have s₁ : c₁.2 _ = some c₁.1 := sets ν (lawWith_call (ro fun _ => ν) _ _ ▸ h₁)
  have up : ∀ z y, a.2 z = some y → (u.2 z).getD 0 = y := fun z y e => by
    rw [keeps ν _ (keeps ν _ e r hr) u hu]; rfl
  obtain ⟨i₁, i₂⟩ := readAll_spec ν _ _ u hu
  refine all k hk _ _ a ha r hr (fun z => (u.2 z).getD 0) u.1 (fun b => ?_) up (fun x hx => by rw [i₂ x hx]; rfl)
    fun x hx => ?_
  · cases b
    · exact up _ _ (keeps ν _ (keeps ν _ s₀ c₁ h₁) a ha)
    · exact up _ _ (keeps ν _ s₁ a ha)
  · obtain ⟨y, hy⟩ := i₁ x hx
    have := i₂ _ hy
    simp only at this ⊢
    rw [this]; exact v _ _ this

/-! ## Paths -/

/-- The state above genesis: two lists of 25 lines, on keys that no draw gives, and an owner key for each identity. -/
def start : State where
  height := 0
  turn := 0
  number := 1
  voters := (List.range 25).map fun i => ⟨i, some (4 * 2 ^ 256 + 4 * i, 4 * 2 ^ 256 + 4 * i + 1)⟩
  next := (List.range 25).map fun i => ⟨i, some (4 * 2 ^ 256 + 4 * i + 2, 4 * 2 ^ 256 + 4 * i + 3)⟩
  owners := (List.range 25).map fun i => (i, 100 + i, 0)
  posts := []
  taken := []
  changes := []
/-- The post of identity 0, and a post of identity 1 with y as its first hash. -/
def mine (h : Kind → Str) : Post := ⟨1, 3, 0, h false, h true, 100⟩
def rival (y : Str) : Post := ⟨1, 3, 1, y, 0, 101⟩
abbrev on (H : Input → Str) : Rules := { rules with hash := H }

theorem owners_take (R : Rules) (s : State) (x : Item) (hx : ∀ i o, x ≠ .listing i o) : (take R s x).owners = s.owners := by
  unfold take
  split
  · cases x <;> first | rfl | exact absurd rfl (hx _ _)
  · rfl
theorem owners_fold (R : Rules) (a : Block) (s : State) (hx : ∀ i o, .listing i o ∉ a) :
    (a.foldl (take R) s).owners = s.owners := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih =>
    rw [List.foldl_cons, ih _ fun i o m => hx i o (List.mem_cons_of_mem _ m),
      owners_take R s x fun i o e => hx i o (e ▸ List.mem_cons_self)]
theorem owners_run (R : Rules) (path : List Block) (s : State) (hx : ∀ i o, .listing i o ∉ path.flatten) :
    (run R s path).owners = s.owners := by
  induction path generalizing s with
  | nil => rfl
  | cons b path ih =>
    rw [List.flatten_cons] at hx
    rw [run, List.foldl_cons, ← run, ih _ fun i o m => hx i o (List.mem_append_right _ m)]
    have := owners_fold R b { s with height := s.height + 1 } fun i o m => hx i o (List.mem_append_left _ m)
    simp only [block]
    split <;> exact this
theorem start_owner : ∀ o ∈ start.owners, o.1 = 0 → o.2.1 = 100 := by decide

theorem block_low {R : Rules} {s t : State} {b : Block} (e : within R s b = t) (h : t.height ≠ t.turn + R.term) :
    block R s b = t := by subst e; exact if_neg h
theorem block_turn {R : Rules} {s t : State} {b : Block} (e : within R s b = t) (h : t.height = t.turn + R.term) :
    (block R s b).next = formed R t := by subst e; unfold block; exact congrArg State.next (if_pos h)
/-- Empty blocks below the turn only raise the height. -/
theorem run_empty (R : Rules) (n : ℕ) (s : State) (h : s.height + n < s.turn + R.term) :
    run R s (List.replicate n []) = { s with height := s.height + n } := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have e : block R s [] = { s with height := s.height + 1 } := block_low rfl (by simp only; omega)
    rw [List.replicate_succ, run, List.foldl_cons, ← run, e, ih _ (by simp only; omega)]
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

/-- The state above genesis at height n, with these posts and keys. -/
def stage (n : ℕ) (ps : List (Post × ℕ)) (ts : List (Showing × ℕ)) : State :=
  { start with height := n, posts := ps, taken := ts }
theorem take_post {R : Rules} {n ps ts} {p : Post} (h : Passes R (stage n ps ts) (.post p)) :
    take R (stage n ps ts) (.post p) = stage n (ps ++ [(p, n)]) ts := by rw [take, if_pos h]; rfl
theorem take_showing {R : Rules} {n ps ts} {w : Showing} (h : Passes R (stage n ps ts) (.showing w)) :
    take R (stage n ps ts) (.showing w) = stage n ps (ts ++ [(w, n)]) := by rw [take, if_pos h]; rfl
theorem within_stage (R : Rules) (n ps ts) (b : Block) :
    within R (stage n ps ts) b = b.foldl (take R) (stage (n + 1) ps ts) := rfl
theorem run_append (R : Rules) (s : State) (a b : List Block) : run R s (a ++ b) = run R (run R s a) b :=
  List.foldl_append
theorem run_cons (R : Rules) (s : State) (a : Block) (b : List Block) : run R s (a :: b) = run R (block R s a) b := rfl
theorem sizes : start.voters.length ≤ 25 ∧ start.next.length ≤ 25 := by decide
theorem listed₀ : (0, 100, 0) ∈ start.owners := by decide
theorem listed₁ : (1, 101, 0) ∈ start.owners := by decide

theorem run_mine (H : Input → Str) (h : Kind → Str) :
    run (on H) start [[.post (mine h)]] = stage 1 [(mine h, 1)] [] := by
  have p : Passes (on H) (stage 1 [] []) (.post (mine h)) :=
    ⟨rfl, rfl, by simp [stage], (0, 100, 0), listed₀, rfl, Nat.one_pos, rfl⟩
  show block (on H) (stage 0 [] []) [.post (mine h)] = _
  refine block_low ?_ (by simp [stage, start, rules])
  rw [within_stage, List.foldl_cons, take_post p]; rfl
theorem run_front (H : Input → Str) (h : Kind → Str) (y : Str) :
    run (on H) start [[.post (rival y), .post (mine h)]] = stage 1 [(rival y, 1), (mine h, 1)] [] := by
  have p : Passes (on H) (stage 1 [] []) (.post (rival y)) :=
    ⟨rfl, rfl, by simp [stage], (1, 101, 0), listed₁, rfl, Nat.one_pos, rfl⟩
  have p' : Passes (on H) (stage 1 ([] ++ [(rival y, 1)]) []) (.post (mine h)) :=
    ⟨rfl, rfl, by simp [stage, rival, mine], (0, 100, 0), listed₀, rfl, Nat.one_pos, rfl⟩
  show block (on H) (stage 0 [] []) [.post (rival y), .post (mine h)] = _
  refine block_low ?_ (by simp [stage, start, rules])
  rw [within_stage, List.foldl_cons, take_post p, List.foldl_cons, take_post p']; rfl

/-! ## An honest term -/

def shows (k : Kind → Str) : Block := [.showing ⟨0, false, k false⟩, .showing ⟨0, true, k true⟩]
/-- The player that puts the post into the first block and both showings into the second, and leaves the rest empty. -/
def honest : Player where
  σ := Unit
  first h := pure (start, [[.post (mine h)]], ())
  second _ k := pure (shows k :: List.replicate 3998 [])
/-- All conditions of a win but the last hold, the path is a whole term, and the new list holds both keys in the line. -/
def Reaches (k : Kind → Str) (s : State) (early late : List Block) (table : List (Input × Str)) : Prop :=
  s.opens = 3 ∧ s.voters.length ≤ 25 ∧ s.next.length ≤ 25 ∧ (early ++ late).flatten.length ≤ 3 ∧
    ∃ H : Input → Str, (∀ x ∈ table, H x.1 = x.2) ∧ Path (on H) s ⟨0, 100, k⟩ early late ∧
      (early ++ late).length = 4000 ∧ ⟨0, some (k false, k true)⟩ ∈ (run (on H) s (early ++ late)).next

theorem unlisted {y : ℕ} (hy : y < 4 * 2 ^ 256) : ∀ l ∈ start.voters ++ start.next, ¬ l.Shows y := by
  intro l hl ⟨c, hc, e⟩
  simp only [start, List.mem_append, List.mem_map] at hl
  have big : ∀ m : ℕ, y ≠ 4 * 2 ^ 256 + m := fun m e => by omega
  rcases hl with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> cases hc <;> rcases e with e | e
  · exact big _ e
  · exact big _ (e.trans (Nat.add_assoc ..))
  · exact big _ (e.trans (Nat.add_assoc ..))
  · exact big _ (e.trans (Nat.add_assoc ..))

theorem run_honest {k : Kind → Str} (hk : k ∈ keys.support) {H : Input → Str} {h : Kind → Str}
    (own' : ∀ b, H (point rules 0 3 k b) = h b) :
    ⟨0, some (k false, k true)⟩ ∈
      (run (on H) start ([[.post (mine h)]] ++ shows k :: List.replicate 3998 [])).next := by
  obtain ⟨a, b, ha, hb, e₀, e₁⟩ := keys_mem hk
  have l₀ : ∀ a : ℕ, a < 2 ^ 256 → 2 * a < 4 * 2 ^ 256 := fun a _ => by omega
  have l₁ : ∀ a : ℕ, a < 2 ^ 256 → 2 * a + 1 < 4 * 2 ^ 256 := fun a _ => by omega
  have p₀ : Passes (on H) (stage 2 [(mine h, 1)] []) (.showing ⟨0, false, k false⟩) :=
    ⟨⟨(mine h, 1), by simp [stage], rfl, by simp [stage], (own' false).symm⟩, by simp [stage], by simp [rules, e₀],
      by simp [stage, mine], unlisted (e₀ ▸ l₀ a ha)⟩
  have p₁ : Passes (on H) (stage 2 [(mine h, 1)] ([] ++ [(⟨0, false, k false⟩, 2)])) (.showing ⟨0, true, k true⟩) :=
    ⟨⟨(mine h, 1), by simp [stage], rfl, by simp [stage], (own' true).symm⟩,
      by simpa [stage] using e₀ ▸ e₁ ▸ parity a b, by simp [rules, e₁, Nat.add_mod], by simp [stage, mine],
      unlisted (e₁ ▸ l₁ b hb)⟩
  have two : block (on H) (stage 1 [(mine h, 1)] []) (shows k) =
      stage 2 [(mine h, 1)] [(⟨0, false, k false⟩, 2), (⟨0, true, k true⟩, 2)] := by
    refine block_low ?_ (by simp [stage, start, rules])
    rw [within_stage, shows, List.foldl_cons, take_showing p₀, List.foldl_cons, take_showing p₁]; rfl
  rw [show (3998 : ℕ) = 3997 + 1 from rfl, List.replicate_succ', run_append, run_mine, run_cons, two, run_append,
    run_empty _ _ _ (by simp [stage, start, rules]), run_cons, run, List.foldl_nil,
    block_turn (t := stage 4000 [(mine h, 1)] [(⟨0, false, k false⟩, 2), (⟨0, true, k true⟩, 2)]) rfl
      (by simp [stage, start, rules])]
  refine List.mem_map.2 ⟨0, List.mem_map.2 ⟨⟨0, _⟩, List.mem_map.2 ⟨0, by decide, rfl⟩, rfl⟩, ?_⟩
  simp [line, ripe, closingHeight, rules, start, stage]

/-- Witness: a written player with no call meets all conditions of a win but the last with chance 1, over a whole term of
4,000 blocks among 25 lines, and the new list then holds both keys in the line of the identity. -/
theorem reaches : (Env.random fun _ => bits).law (play rules 0 3 keys (fun _ => honest.first) honest.second Reaches) True = 1 := by
  refine play_sure fun k hk h T₀ a ha r hr H table own' _ agree _ => ?_
  obtain rfl := mem_lawWith_pure.1 ha
  obtain rfl := mem_lawWith_pure.1 hr
  have flat : ∀ n, ([[Item.post (mine h)]] ++ shows k :: List.replicate n []).flatten = .post (mine h) :: shows k := by
    simp [List.flatten_replicate_nil]
  have long : ([[Item.post (mine h)]] ++ shows k :: List.replicate 3998 []).length = 4000 := by
    rw [List.length_append, List.length_cons, List.length_cons, List.length_replicate]; rfl
  show Reaches k start [[.post (mine h)]] (shows k :: List.replicate 3998 []) table
  refine ⟨rfl, sizes.1, sizes.2, by rw [flat]; exact le_rfl, H, agree,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨long.le, Nat.succ_pos _⟩, .inr ?_, ?_, ?_⟩, long, run_honest hk own'⟩
  · rw [run_mine]; exact ⟨(mine h, 1), by simp [stage], rfl⟩
  · rw [owners_run _ _ _ (by rw [flat]; simp [shows])]; exact start_owner
  · intro p hp _ _ _ _
    rw [flat] at hp
    obtain rfl : p = mine h := by simpa [shows] using hp
    exact ⟨rfl, rfl, rfl, fun b => by cases b <;> exact (own' _).symm⟩

/-! ## Controls -/

/-- A post of identity 1 on its own name and the first key, ahead of the post of identity 0, wins. -/
theorem front_wins {k h : Kind → Str} {y : Str} {H : Input → Str} {table : List (Input × Str)}
    (own' : ∀ b, H (point rules 0 3 k b) = h b) (hit : H (1, 3, 1, k false) = y) (agree : ∀ u ∈ table, H u.1 = u.2) :
    Wins rules 0 100 3 25 3 k start [[.post (rival y), .post (mine h)]] [[.showing ⟨0, false, k false⟩]] table := by
  refine ⟨rfl, by decide, by decide, by simp, H, agree, ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [rules], .inr ?_, ?_, ?_⟩, fun w => ?_⟩
  · erw [run_front]; exact ⟨(mine h, 1), by simp [stage], rfl⟩
  · rw [owners_run _ _ _ (by simp)]; exact start_owner
  · intro p hp _ _ i _
    have : p = rival y ∨ p = mine h := by simpa using hp
    rcases this with rfl | rfl
    · cases i
    · exact ⟨rfl, rfl, rfl, fun b => by cases b <;> exact (own' _).symm⟩
  · have := w.showing false _ ⟨[[.post (rival y), .post (mine h)]], [], [], [], rfl, rfl⟩
    erw [run_front] at this
    rcases this ⟨(mine h, 1), by simp [within, stage], rfl, by simp [within, stage]⟩ with ⟨-, -, -, no, -⟩ | ⟨u, hu, -⟩
    · exact no (rival y, 1) (by simp [within, stage, rival, mine]) false hit.symm
    · simp [within, stage] at hu

/-- The first move of a player that knows the first key: one call, and its answer in the post of identity 1. -/
def front (key : Str) (h : Kind → Str) : Hashing (State × List Block × Unit) := do
  let y ← call (1, 3, 1, key)
  pure (start, [[.post (rival y), .post (mine h)]], ())
def showFirst (_ : Unit) (k : Kind → Str) : Hashing (List Block) := pure [[.showing ⟨0, false, k false⟩]]

theorem front_sure (κ : PMF (Kind → Str)) (ν : PMF Str) (key : (Kind → Str) → Str) (hκ : ∀ k ∈ κ.support, key k = k false) :
    (Env.random fun _ => ν).law (play rules 0 3 κ (fun k => front (key k)) showFirst
      fun k => Wins rules 0 100 3 25 3 k) True = 1 := by
  refine play_sure fun k hk h T₀ a ha r hr H table own' up agree _ => ?_
  obtain ⟨c, hc, ha⟩ := mem_lawWith_seq.1 ha
  obtain rfl := mem_lawWith_pure.1 ha
  obtain rfl := mem_lawWith_pure.1 hr
  exact front_wins own' (hκ k hk ▸ up _ _ (sets ν (lawWith_call (ro fun _ => ν) _ _ ▸ hc))) agree

/-- Control: if the player gets the keys with the hashes, before the post is final, one call wins with chance 1 under keys
and hashes of 256 bits. -/
theorem shownEarly : (Env.random fun _ => bits).law (play rules 0 3 keys (fun k => front (k false)) showFirst
    fun k => Wins rules 0 100 3 25 3 k) True = 1 := front_sure _ _ _ fun _ _ => rfl

/-- Control: if the pair of keys has mass 1, a player with one call wins the game with chance 1, though hashes have 256
bits and the keys pass the tests of form. -/
theorem knownKeys : (Env.random fun _ => bits).law
    (game rules 0 100 3 (.pure fun b => b.toNat) 25 3 ⟨Unit, front 0, showFirst⟩) True = 1 ∧
    (∀ h, (front 0 h).Calls (fun _ => true) 1) ∧ ∀ b, rules.form b b.toNat :=
  ⟨front_sure _ _ (fun _ => 0) fun k hk => by rw [(PMF.mem_support_pure_iff ..).1 hk]; rfl,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, by decide⟩

/-- Control: if the hash has one value, a player with no call wins the game with chance 1, though keys have 256 bits. -/
theorem oneValue : (Env.random fun _ => .pure 0).law (game rules 0 100 3 keys 25 3
    ⟨Unit, fun h => pure (start, [[.post (rival 0), .post (mine h)]], ()), showFirst⟩) True = 1 := by
  rw [game_eq]
  refine play_sure fun k hk h T₀ a ha r hr H table own' _ agree vals => ?_
  obtain rfl := mem_lawWith_pure.1 ha
  obtain rfl := mem_lawWith_pure.1 hr
  have m : (1, 3, 1, k false) ∈ inputs rules 0 3 k
      ([[.post (rival 0), .post (mine h)]] ++ [[.showing ⟨0, false, k false⟩]]) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_reads (p := rival 0) (w := ⟨0, false, k false⟩) (by simp) (by simp)))
  have hit : H (1, 3, 1, k false) = 0 := (PMF.mem_support_pure_iff (0 : Str) _).1 (vals _ m)
  exact front_wins own' hit agree

end Consensus.Frazil.Registration.Witness.Chance
