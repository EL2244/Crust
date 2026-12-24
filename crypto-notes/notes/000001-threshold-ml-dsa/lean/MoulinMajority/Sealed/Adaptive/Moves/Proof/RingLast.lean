import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingLike
/-! # The KEM below draws the coins of ciphertexts between standing parties -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Many (runOut Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (Single pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
open MoulinMajority.Adaptive.OnBytes (RingCall PairPoint Capsule)
open MoulinMajority.Sealed (via_twice)
open MoulinMajority.Sessions (both_ask avg_swap)
attribute [local irreducible] pairOf

/-- The sender, its draw, the task and the receiver of a ciphertext. -/
abbrev Slot (G : Setup) := Party G × Source × Deal G × Party G
abbrev Sends (G : Setup) := List (Slot G × Ct × Option ℕ)
abbrev cz (x : Slot G) : At G ⊕ PairPoint := .inl (.inl (.inr (.coins x.1 x.2.1 x.2.2.1 x.2.2.2)))
theorem cz_ne {x y : Slot G} (h : x ≠ y) : cz x ≠ cz y := fun e => h (by
  obtain ⟨_, _, _, _⟩ := x; obtain ⟨_, _, _, _⟩ := y; cases e; rfl)
def serial (l : Sends G) (x : Slot G) : Option ℕ := (l.lookup x).bind (·.2)
def coinsOf (made : List (Capsule G)) (n : ℕ) : Short := fun k => (made[n]?.elim [] (·.coins)).getD k 0
theorem serial_cons (l : Sends G) (x y : Slot G) (c o) : serial ((x, c, o) :: l) y = if y = x then o else serial l y := by
  rw [serial, lookup_head]; split_ifs <;> rfl
theorem coinsOf_of {made made' : List (Capsule G)} {n} (h : made'[n]? = made[n]?) : coinsOf made' n = coinsOf made n := by unfold coinsOf; rw [h]
/-- The tables agree beside the coins that the KEM drew. The left one holds these coins, and no coins of a standing party that were not used. -/
structure Tabs (fallen : List (Party G)) (l : Sends G) (made : List (Capsule G)) (T T' : Tab (Far G)) : Prop where
  same : ∀ z, (∀ x, z = cz x → serial l x = none) → T z = T' z
  old : ∀ x n, serial l x = some n → T (cz x) = some (coinsOf made n)
  new : ∀ x, x.1 ∉ fallen → l.lookup x = none → T (cz x) = none
section
variable {fallen fallen' : List (Party G)} {l : Sends G} {made : List (Capsule G)} {T T' : Tab (Far G)}
theorem Tabs.put (h : Tabs fallen l made T T') {z} (v) (u : ∀ x, z = cz x → serial l x = none ∧ (x.1 ∈ fallen ∨ l.lookup x ≠ none)) :
    Tabs fallen l made (put T z v) (put T' z v) := by
  refine ⟨fun y w => ?_, fun x n w => ?_, fun x a w => ?_⟩
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y w
  · rw [put_ne _ _ fun e => by rw [(u x e.symm).1] at w; cases w]; exact h.old x n w
  · rw [put_ne _ _ fun e => (u x e.symm).2.elim a (· w)]; exact h.new x a w
theorem Tabs.mono (h : Tabs fallen l made T T') (u : fallen ⊆ fallen') : Tabs fallen' l made T T' := ⟨h.same, h.old, fun x a => h.new x fun v => a (u v)⟩
theorem Tabs.opened (h : Tabs fallen l made T T') {x} (n : l.lookup x = none) (c) : Tabs fallen ((x, c, none) :: l) made T T' := by
  have e (y) : serial ((x, c, none) :: l) y = serial l y := by
    rw [serial_cons]; split_ifs with w
    exacts [by rw [w, serial, n]; rfl, rfl]
  refine ⟨fun z w => h.same z fun y v => e y ▸ w y v, fun y m w => h.old y m (e y ▸ w), fun y a w => h.new y a ?_⟩
  rw [lookup_head] at w; split_ifs at w; exact w
theorem Tabs.drew (h : Tabs fallen l made T T') {x} (small : ∀ y n, serial l y = some n → n < made.length) (c) (m : Short) (y : Capsule G)
    (e : y.coins = List.ofFn m) : Tabs fallen ((x, c, some made.length) :: l) (made ++ [y]) (Linking.Guess.put T (cz x) m) T' := by
  refine ⟨fun z w => ?_, fun x' n w => ?_, fun x' a w => ?_⟩
  · rw [put_ne _ _ fun v => by have := w x v; rw [serial_cons, if_pos rfl] at this; cases this]
    refine h.same z fun x' v => ?_
    have := w x' v; rw [serial_cons] at this; split_ifs at this; exact this
  · rw [serial_cons] at w; split_ifs at w with v
    · cases v; cases w; rw [put_self]
      exact congrArg some (funext fun k => by simp [coinsOf, e, -List.ofFn_succ])
    · rw [put_ne _ _ (cz_ne v), h.old x' n w, coinsOf_of (List.getElem?_append_left (small _ _ w))]
  · rw [lookup_head] at w; split_ifs at w with v
    rw [put_ne _ _ (cz_ne v)]; exact h.new x' a w
theorem lookup_coins (i : Party G) (φ : ℕ → Short) (nd : (l.map (·.1)).Nodup) (x : Slot G) :
    (l.filterMap fun z => (z.2.2.filter fun _ => z.1.1 = i).map fun n => (z.1, φ n)).lookup x = if x.1 = i then (serial l x).map φ else none := by
  induction l with
  | nil => simp [serial]
  | cons z l ih =>
    obtain ⟨y, c, o⟩ := z
    obtain ⟨a, nd'⟩ := List.nodup_cons.1 nd
    have n : serial l y = none := by rw [serial, List.lookup_eq_none_iff.2 fun p u => bne_iff_ne.2 fun e => a (List.mem_map.2 ⟨p, u, e.symm⟩)]; rfl
    rw [serial_cons]
    by_cases e : y.1 = i ∧ o.isSome
    · obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 e.2
      rw [List.filterMap_cons_some (b := (y, φ m)) (by simp [e.1]), lookup_head, ih nd']
      by_cases w : x = y <;> simp [w, e.1]
    · rw [List.filterMap_cons_none (by cases o <;> simp_all), ih nd']
      by_cases w : x = y
      · cases o <;> simp_all
      · rw [if_neg w]
end

variable (W : Gear G) (P : Finset (Party G × Party G)) (r₀ : ℕ)
/-- The states of both games, where the caller may still send b i j ciphertexts from i to j. -/
structure Tied (b : Party G → Party G → ℕ) (F : Hand G) (K : Vault G) (s : Rung G) (r : Adaptive.OnBytes.Ring G) : Prop where
  (noted : Noted F K) (vault : s.vault = K) (pk : s.pk = publicKeys W F.seeds) (seeds : r.seeds = F.seeds) (down : r.down = K.fallen)
  (shown : ∀ i ∈ K.fallen, s.seeds.lookup i = some (F.seeds i)) (keys : s.keys = F.keys)
  sends : ∀ x, F.sends.lookup x = (s.sends.lookup x).map (·.1)
  kept : ∀ z, F.kept.lookup z = (s.kept.lookup z).map (secretAt r)
  small : ∀ z n, s.kept.lookup z = some (.inl n) → n < r.made.length
  once : (s.sends.map (·.1)).Nodup
  sender : ∀ x n, serial s.sends x = some n → ∃ c, r.made[n]? = some c ∧ c.sender = x.1
  coins : ∀ x, s.coins.lookup x = if x.1 ∈ K.fallen then (serial s.sends x).map (coinsOf r.made) else none
  drawn : ∀ z ∈ K.draws, z.i ∈ K.fallen
  room : ∀ i j, r.made.countP (fun c => c.sender = i ∧ c.host = j) + b i j ≤ if (i, j) ∈ P then r₀ else 0
variable {W P r₀} {b b' : Party G → Party G → ℕ} {F : Hand G} {K : Vault G} {s : Rung G} {r r' : Adaptive.OnBytes.Ring G} {i : Party G}
theorem Tied.kin (t : Tied W P r₀ b F K s r) (u : Kin r r') : Tied W P r₀ b F K s r' ∧ r'.made = r.made := by
  obtain ⟨_, _, rfl⟩ := u; exact ⟨{ t with }, rfl⟩
theorem Tied.less (t : Tied W P r₀ b F K s r) (u : ∀ i j, b' i j ≤ b i j) : Tied W P r₀ b' F K s r :=
  { t with room := fun i j => (Nat.add_le_add_left (u i j) _).trans (t.room i j) }
theorem Tied.form (t : Tied W P r₀ b F K s r) (x) :
    Like (kit W P r₀) K r (fun F' s' => Tied W P r₀ b F' K s' r ∧ s'.sends = s.sends) (F.form W i x) (s.form i x) := by
  obtain ⟨j, _ | h⟩ := x
  · exact .pure ⟨t, rfl⟩
  simp only [Hand.form, Rung.form, Option.elim_some, t.keys]
  split_ifs
  · exact .pure ⟨t, rfl⟩
  have e : (F.kept.lookup (i, j, h.from i j)).getD (List.ofFn (0 : Short)) = secretAt r ((s.kept.lookup (i, j, h.from i j)).getD (.inr (List.ofFn (0 : Short)))) := by
    rw [t.kept]; cases s.kept.lookup (i, j, h.from i j) <;> rfl
  rw [e, ← t.seeds]
  exact (like_mine ..).then fun u => (like_theirs i (List.ofFn (h.from j i)) _).then fun v => .pure ⟨{ t with
    noted := { t.noted with }, pk := t.seeds ▸ t.pk, seeds := rfl, shown := t.seeds ▸ t.shown, keys := rfl }, rfl⟩
theorem Tied.forms (l : List (Party G × Option (Handle G))) : ∀ {F s}, Tied W P r₀ b F K s r →
    Like (kit W P r₀) K r (fun F' s' => Tied W P r₀ b F' K s' r ∧ s'.sends = s.sends) (l.foldlM (Hand.form W i) F) (l.foldlM (Rung.form i) s) := by
  induction l with
  | nil => exact fun t => .pure ⟨t, rfl⟩
  | cons x l ih => exact fun t => by rw [List.foldlM_cons, List.foldlM_cons]; exact (t.form x).bind fun _ _ u => u.2 ▸ ih u.1
theorem Tied.under (t : Tied W P r₀ b F K s r) (j o R u) : Like (kit W P r₀) K r Eq (F.under i j o R u) (s.under i j o R u) := by
  cases o
  · exact like_eval R u
  · rw [Hand.under, Rung.under, t.keys]; cases u
    exacts [like_ask t.vault (.keyed _ (.run ..)), like_ask t.vault (.keyed _ (.echo ..)), like_ask t.vault (.keyed _ (.mark ..))]
theorem Tied.padded (t : Tied W P r₀ b F K s r) (j o R rid x) : Like (kit W P r₀) K r Eq (F.padded i j o R rid x) (s.padded i j o R rid x) := by
  cases o
  · exact like_late ..
  · rw [Hand.padded, Rung.padded, t.keys]; exact like_pad t.vault ..
theorem Tied.wish (t : Tied W P r₀ b F K s r) (x : Wish G) (n : ∀ u t j, x ≠ .send u t j) : Like (kit W P r₀) K r
    (fun y y' => y.1 = y'.1 ∧ Tied W P r₀ b y.2 (after K i x) y'.2 r ∧ y'.2.sends = s.sends) (F.wish W i x) (s.wish W i x) := by
  cases x with
  | send => exact (n _ _ _ rfl).elim
  | cts c => exact (like_ask t.vault (.hash _)).map fun _ _ e => ⟨e, t, rfl⟩
  | context => exact (like_context ..).map fun _ _ e => ⟨e, t, rfl⟩
  | wide u th => exact (like_seeds ..).then fun _ => (like_source _).then fun _ => (like_wide _).map fun _ _ e => ⟨congrArg wideOf e, t, rfl⟩
  | flow j o rid out R =>
    exact (t.form _).bind fun F' s' u => (u.1.under ..).then fun _ => (like_ask u.1.vault _).then fun _ => (u.1.padded ..).then fun _ => .pure ⟨rfl, u⟩
  | old κ x =>
    refine (Tied.forms _ t).bind fun F' s' u => (like_answering x like_side (like_ask u.1.vault) (like_nonce i) (like_seeds i) fun j => u.1.under j (κ j) κ.new).bind fun _ _ e => .pure ⟨e, ?_⟩
    cases x <;> first | exact u | exact ⟨{ u.1 with
      noted := ⟨u.1.noted.fallen, congrArg (_ :: ·) u.1.noted.sources, u.1.noted.rings⟩, vault := by rw [← u.1.vault]; rfl }, u.2⟩
theorem Tied.sent (t : Tied W P r₀ b F K s r) {u τ j} (n : s.sends.lookup (i, u, τ, j) = none) (st : i ∉ K.fallen) (c : Short) (o : Option ℕ) (e : ℕ ⊕ Bytes)
    (l : List (Capsule G)) (key : secretAt { r with made := r.made ++ l } e = List.ofFn (encaps W (publicKeys W F.seeds j) c).2)
    (small : ∀ n, e = .inl n → n < (r.made ++ l).length) (sender : ∀ n, o = some n → ∃ c, (r.made ++ l)[n]? = some c ∧ c.sender = i)
    (room : ∀ i j, l.countP (fun c => c.sender = i ∧ c.host = j) + b' i j ≤ b i j) : let y := (encaps W (publicKeys W F.seeds j) c).1
    Tied W P r₀ b' (F.sent W (i, u, τ, j) c).2 K { s with sends := ((i, u, τ, j), y, o) :: s.sends, kept := s.kept ++ [((i, j, y), e)] }
      { r with made := r.made ++ l } := by
  intro y
  have old {x n} (v : serial s.sends x = some n) : (r.made ++ l)[n]? = r.made[n]? :=
    List.getElem?_append_left (let ⟨_, a, _⟩ := t.sender x n v; (List.getElem?_eq_some_iff.1 a).1)
  refine { t with
    noted := { t.noted with }, sends := fun x => ?_, kept := fun z => ?_, small := fun z m v => ?_, sender := fun x m v => ?_, coins := fun x => ?_, room := fun a d => ?_
    once := List.nodup_cons.2 ⟨fun v => ?_, t.once⟩ }
  · show (((i, u, τ, j), y) :: F.sends).lookup x = _
    rw [lookup_head, lookup_head, t.sends]; split_ifs <;> rfl
  · show (F.kept ++ [((i, j, y), List.ofFn (encaps W (publicKeys W F.seeds j) c).2)]).lookup z = _
    rw [lookup_snoc, lookup_snoc, t.kept, ← key]
    rcases v : s.kept.lookup z with _ | m | _
    · split_ifs <;> rfl
    · simp only [secretAt, Option.map_some, Option.some_or, Sum.elim_inl, List.getElem?_append_left (t.small z m v)]
    · rfl
  · rw [lookup_snoc, Option.or_eq_some_iff] at v
    rcases v with v | ⟨-, v⟩
    · exact (t.small z m v).trans_le (by simp)
    · split_ifs at v; exact small m (Option.some.inj v)
  · obtain ⟨p, v, w⟩ := List.mem_map.1 v
    exact bne_iff_ne.1 (List.lookup_eq_none_iff.1 n p v) w.symm
  · rw [serial_cons] at v; split_ifs at v with w
    · cases w; exact sender m v
    · rw [old v]; exact t.sender x m v
  · rw [t.coins, serial_cons]
    split_ifs with v w
    · cases w; exact (st v).elim
    · rcases a : serial s.sends x with _ | m
      exacts [rfl, congrArg some (coinsOf_of (old a)).symm]
    · rfl
  · have := t.room a d; have := room a d
    rw [List.countP_append]; omega
theorem sim_opened (k κ) (j : Party G) (L : List (Party G × Source)) : Sim NoCoin (fun (a : List (Drawn G)) (y : List (Drawn G) × Adaptive.OnBytes.Ring G) => (a = y.1 ∧ ∀ z ∈ a, z.i = j) ∧ y.2 = r)
    ((L.mapM fun x : Party G × Source => (open₃ G).opened κ j x.2).via route)
    ((L.mapM fun x : Party G × Source => do pure (⟨j, x.2, ← Rung.rd (.drawn j x.2), ← Rung.rd (.secret j x.2)⟩ : Drawn G)).serve (below k) r) := by
  induction L with
  | nil => exact .ret ⟨⟨rfl, nofun⟩, rfl⟩
  | cons x L ih =>
    simp only [List.mapM_cons, Hop.via_bind, serve_bind']
    exact .ask trivial fun _ => .ask trivial fun _ => ih.bind fun a y u => .ret ⟨⟨congrArg _ u.1.1, List.forall_mem_cons.2 ⟨rfl, u.1.2⟩⟩, u.2⟩
theorem Tied.fell (t : Tied W P r₀ b F K s r) (st : i ∉ K.fallen) {d : List (Drawn G)} (hd : ∀ z ∈ d, z.i = i) (sh) :
    let K' : Vault G := { K with fallen := K.fallen ++ [i], draws := K.draws ++ d }
    Tied W P r₀ b (F.fell i (K.ring i)) K' { s with
      vault := K', seeds := (i, r.seeds i) :: s.seeds
      coins := s.coins ++ s.sends.filterMap fun z => (z.2.2.filter fun _ => z.1.1 = i).map fun n =>
        (z.1, fun k : Fin 32 => ((r.made[n]?.filter (·.sender = i)).elim [] (·.coins)).getD k 0) } { r with down := r.down ++ [i], shown := sh } := by
  intro K'
  refine { t with
    noted := t.noted.fell i d, vault := rfl, down := congrArg (· ++ [i]) t.down, shown := fun j u => ?_, coins := fun x => ?_
    drawn := List.forall_mem_append.2 ⟨fun z u => List.mem_append_left _ (t.drawn z u), fun z u => by simp [K', hd z u]⟩ }
  · rw [lookup_head]; split_ifs with e
    exacts [by rw [e, t.seeds]; rfl, t.shown j (by simpa [K', e] using u)]
  · rw [List.lookup_append, t.coins, lookup_coins i _ t.once]
    by_cases e : x.1 = i
    · rw [if_neg (e ▸ st), if_pos e, if_pos (by simp [K', e]), Option.none_or]
      rcases a : serial s.sends x with _ | n
      · rfl
      · obtain ⟨c, v, w⟩ := t.sender x n a
        refine congrArg some (funext fun k => ?_)
        dsimp only
        rw [coinsOf, v, Option.filter_some, if_pos (decide_eq_true (w.trans e))]
    · rw [if_neg e, Option.or_none]; simp [K', e]

variable (W P r₀)
def leftHost (x : Svc G) (t : Hand G × Vault G) : Fars G (x.Ans × Hand G × Vault G) := (Law.nest (thinning W) (open₃ G).host x t).via route
abbrev rightHost := Law.nest (Rung.answer W) (below (kit W P r₀))
def Both (b : Party G → Party G → ℕ) (t : Hand G × Vault G) (T : Tab (Far G)) (u : Rung G × Adaptive.OnBytes.Ring G) (T' : Tab (Far G)) : Prop :=
  Tied W P r₀ b t.1 t.2 u.1 u.2 ∧ Tabs t.2.fallen u.1.sends u.2.made T T'
variable {W P r₀}
/-- The falls and draws after a call. -/
def moved (K : Vault G) : Svc G → Vault G
  | .fall i => if i ∈ K.fallen then K else { K with fallen := K.fallen ++ [i] } | .wish i x => if Refused K i x then K else after K i x | _ => K
theorem moved_fallen (K : Vault G) (x) : K.fallen ⊆ (moved K x).fallen := by
  rcases x with _ | _ | _ | _ | _ | i | ⟨i, x⟩
  case fall => rw [moved]; split_ifs; exacts [fun _ => id, List.subset_append_left ..]
  case wish =>
    rw [moved]; split_ifs; · exact fun _ => id
    rcases x with ⟨κ, x⟩ | _ | _ | _ | _ | _ <;> first | exact fun _ => id | (cases x <;> exact fun _ => id)
  all_goals exact fun _ => id
/-- The call reads no coins of a ciphertext, and makes none. -/
def Plain (K : Vault G) (s : Rung G) : Svc G → Prop
  | .more (.coins y _ i _) => ∀ z ∈ K.draws.find? (·.secret = y), i ≠ z.i
  | .wish i (.send u τ j) => Refused K i (.send u τ j) ∨ (s.sends.lookup (i, u, τ, j)).isSome
  | _ => True
theorem left_one (F : Hand G) (y : Prim G) (e : (open₃ G).host y K = (·, K) <$> (open₃ G).plain K y) :
    ((fun r : (y.Ans × Hand G) × Vault G => (r.1.1, r.1.2, r.2)) <$> (Prog.ask y fun v => .ret (v, F) : Prims G _).serve (open₃ G).host K).via route =
      (·, F, K) <$> (prim y).via (left K) := by
  show (_ <$> ((open₃ G).host y K >>= _)).via route = _ <$> (left K y >>= _)
  rw [e, bind_map_left, Hop.via_map, Hop.via_bind, _root_.map_bind, _root_.map_bind]; rfl
theorem Tied.left_wish (t : Tied W P r₀ b F K s r) {x} (c : ¬ Refused K i x) :
    leftHost W (.wish i x) (F, K) = (fun y => (y.1, y.2, after K i x)) <$> (F.wish W i x).via (left K) := by
  rw [leftHost, nest_wish _ W t.noted, if_neg c, Hop.via_map, via_twice]; rfl
theorem Tied.plain (t : Tied W P r₀ b F K s r) (x : Svc G) (n : Plain K s x) : Sim NoCoin (fun y y' => y.1 = y'.1 ∧ Tied W P r₀ b y.2.1 y.2.2 y'.2.1 y'.2.2 ∧
    y'.2.1.sends = s.sends ∧ y'.2.2.made = r.made ∧ y'.2.2.seeds = r.seeds ∧ Thin.bare y.2.2 = Thin.bare (moved K x)) (leftHost W x (F, K)) (rightHost W P r₀ x (s, r)) := by
  have seeds {r'} (v : Kin r r') : r'.seeds = r.seeds := by obtain ⟨_, _, rfl⟩ := v; rfl
  have same {p : Prims G x.Ans} {q : Rings G x.Ans} (a : Like (kit W P r₀) K r Eq p q) (l : leftHost W x (F, K) = (·, F, K) <$> p.via (left K))
      (e : Rung.answer W x s = (·, s) <$> q) (m : moved K x = K) : Sim NoCoin (fun y y' => y.1 = y'.1 ∧ Tied W P r₀ b y.2.1 y.2.2 y'.2.1 y'.2.2 ∧
      y'.2.1.sends = s.sends ∧ y'.2.2.made = r.made ∧ y'.2.2.seeds = r.seeds ∧ Thin.bare y.2.2 = Thin.bare (moved K x)) (leftHost W x (F, K)) (rightHost W P r₀ x (s, r)) := by
    rw [l, rightHost, Law.nest, e, serve_map', Functor.map_map, m]
    exact (a.out r ⟨_, _, rfl⟩).bind fun _ _ v => .ret ⟨v.1, (t.kin v.2).1, rfl, (t.kin v.2).2, seeds v.2, rfl⟩
  cases x with
  | ora z => exact same (like_ora z) rfl rfl rfl
  | side z => exact same (like_side z) rfl rfl rfl
  | ask x => exact same (like_ask t.vault x) (left_one F (.ask x) rfl) rfl rfl
  | pk j => exact same (p := pure (publicKeys W F.seeds j)) (.pure (congrFun t.pk j).symm) rfl rfl rfl
  | more x =>
    cases x with
    | source c => exact same (like_source c) rfl rfl rfl
    | context => exact same (like_context ..) rfl rfl rfl
    | pad y rid m => exact same (like_pad t.vault y rid m) (left_one F (.more (.pad y rid m)) rfl) rfl rfl
    | wide c => exact same (like_wide c) rfl rfl rfl
    | half key y => exact same (like_half key y) rfl rfl rfl
    | coins y τ i j =>
      have e : Rung.answer W (.more (.coins y τ i j)) s = (·, s) <$> s.more (.coins y τ i j) := rfl
      rw [Rung.more, t.vault] at e
      have l : left K (.more (.coins y τ i j)) = ((K.draws.find? (·.secret = y)).elim (peek (.base (.coins y τ i j))) fun z =>
        if i = z.i then peek (.coins z.i z.s τ j) else peek (.beside z.i z.s (.coins y τ i j))).via route := rfl
      cases f : K.draws.find? (·.secret = y) with
      | none =>
        rw [f] at e l
        exact same (like_of (x := .more (.coins y τ i j)) fun _ u => by rw [l]; exact sim_one u (.inl (.inl (.inr (.base (.coins y τ i j))))) trivial)
          (left_one F (.more (.coins y τ i j)) rfl) e rfl
      | some z =>
        rw [f, Option.elim_some, if_neg (n z f)] at e l
        exact same (like_of (x := .more (.coins y τ i j)) fun _ u => by rw [l]; exact sim_one u (.inl (.inl (.inr (.beside z.i z.s (.coins y τ i j))))) trivial)
          (left_one F (.more (.coins y τ i j)) rfl) e rfl
  | fall i =>
    by_cases c : i ∈ K.fallen
    · refine same (p := pure (F.store W i (K.ring i))) (q := pure (s.store i)) (.pure ?_) (congrArg (Prog.via route) ((nest_fall _ W t.noted i).trans (if_pos c)))
        (if_pos (t.vault ▸ c)) (if_pos c)
      rw [Rung.store, t.vault, t.shown i c, t.pk]; rfl
    rw [leftHost, nest_fall _ W t.noted, if_neg c, rightHost, Law.nest, Rung.answer, if_neg (t.vault ▸ c), Vault.fell, moved, if_neg c]
    show Sim _ _ (Prog.via route (_ <$> _)) (_ <$> Prog.serve _ ((_ >>= _) >>= _) _)
    rw [Hop.via_map, LawfulMonad.bind_assoc, serve_bind', _root_.map_bind, t.vault]
    refine (sim_opened _ K.keys i _).bind fun d y v => ?_
    obtain ⟨_, _⟩ := y
    obtain ⟨⟨rfl, v⟩, rfl⟩ := v
    refine .ret ⟨?_, t.fell c v _, rfl, rfl, rfl, rfl⟩
    simp only [Rung.store, Hand.store, lookup_head, if_true, t.pk, t.seeds]; rfl
  | wish i x =>
    by_cases c : Refused K i x
    · exact same (p := pure x.junk) (.pure rfl) (congrArg (Prog.via route) ((nest_wish _ W t.noted i x).trans (if_pos c))) (if_pos (t.vault ▸ c)) (if_pos c)
    have l := t.left_wish c
    have e : Rung.answer W (.wish i x) s = s.wish W i x := if_neg (t.vault ▸ c)
    by_cases o : ∀ u τ j, x ≠ .send u τ j
    · rw [l, rightHost, Law.nest, e, moved, if_neg c]
      exact ((t.wish x o).out r ⟨_, _, rfl⟩).bind fun _ _ v => .ret ⟨v.1.1, (v.1.2.1.kin v.2).1, v.1.2.2, (v.1.2.1.kin v.2).2, seeds v.2, rfl⟩
    simp only [not_forall, not_not] at o
    obtain ⟨u, τ, j, rfl⟩ := o
    obtain ⟨y, n⟩ := Option.isSome_iff_exists.1 (n.resolve_left c)
    rw [Hand.wish, t.sends, n] at l; rw [Rung.wish, n] at e
    exact same (p := pure y.1) (.pure rfl) l e (if_neg c)
/-- The other calls: a read of the coins of a fallen sender, and a new ciphertext. -/
theorem not_plain {x : Svc G} (n : ¬ Plain K s x) : (∃ y τ j z, x = .more (.coins y τ z.i j) ∧ K.draws.find? (·.secret = y) = some z) ∨
    ∃ i u τ j, x = .wish i (.send u τ j) ∧ ¬ Refused K i (.send u τ j) ∧ s.sends.lookup (i, u, τ, j) = none := by
  rcases x with _ | _ | (_ | ⟨y, τ, i, j⟩ | _ | _ | _ | _) | _ | _ | _ | ⟨i, _ | _ | ⟨u, τ, j⟩ | _ | _ | _⟩
  case more.coins =>
    obtain ⟨z, f, rfl⟩ : ∃ z ∈ K.draws.find? (·.secret = y), i = z.i := by simpa only [Plain, not_forall, not_not, exists_prop] using n
    exact .inl ⟨y, τ, j, z, rfl, f⟩
  case wish.send => exact .inr ⟨i, u, τ, j, rfl, fun c => n (.inl c), Option.not_isSome_iff_eq_none.1 fun c => n (.inr c)⟩
  all_goals exact (n trivial).elim
theorem Tied.coined (t : Tied W P r₀ b F K s r) {y τ j z} (f : K.draws.find? (·.secret = y) = some z) : z.i ∈ K.fallen ∧
    leftHost W (.more (.coins y τ z.i j)) (F, K) = .ask (cz (z.i, z.s, τ, j)) (fun v => .ret (v, F, K)) ∧ rightHost W P r₀ (.more (.coins y τ z.i j)) (s, r) =
      (serial s.sends (z.i, z.s, τ, j)).elim (.ask (cz (z.i, z.s, τ, j)) fun v => .ret (v, s, r)) fun n => .ret (coinsOf r.made n, s, r) := by
  have a := t.drawn z (List.mem_of_find?_eq_some f)
  refine ⟨a, (left_one F (.more (.coins y τ z.i j)) rfl).trans ?_, ?_⟩
  · show _ <$> (Prog.via route ((K.draws.find? (·.secret = y)).elim _ _) >>= _) = _
    rw [f, Option.elim_some, if_pos rfl]; rfl
  · show _ <$> Prog.serve _ (_ <$> s.more (.coins y τ z.i j)) _ = _
    rw [Rung.more, t.vault, f, Option.elim_some, if_pos rfl, t.coins, if_pos a]
    cases serial s.sends (z.i, z.s, τ, j) <;> rfl
theorem Tied.new (t : Tied W P r₀ b F K s r) {u τ j} (c : ¬ Refused K i (.send u τ j)) (n : s.sends.lookup (i, u, τ, j) = none) (less : ∀ i j, b' i j ≤ b i j)
    (pay : b' i j < b i j) : let y v := F.sent W (i, u, τ, j) v
    leftHost W (.wish i (.send u τ j)) (F, K) = .ask (cz (i, u, τ, j)) (fun v => .ret ((y v).1, (y v).2, K)) ∧ (i, j) ∈ P ∧
    ∃ (o : Option ℕ) (s' : Short → Rung G) (r' : Short → Adaptive.OnBytes.Ring G),
      (∀ v, Tied W P r₀ b' (y v).2 K (s' v) (r' v) ∧ (s' v).sends = ((i, u, τ, j), (y v).1, o) :: s.sends ∧ (r' v).seeds = r.seeds) ∧
      (o = none ∧ (∀ v, r' v = r) ∧ rightHost W P r₀ (.wish i (.send u τ j)) (s, r) = .ask (cz (i, u, τ, j)) (fun v => .ret ((y v).1, s' v, r' v)) ∨
        o = some r.made.length ∧ (∀ v, ∃ z, (r' v).made = r.made ++ [z] ∧ z.coins = List.ofFn v) ∧
          rightHost W P r₀ (.wish i (.send u τ j)) (s, r) = .draw (unif Short) fun v => .ret ((y v).1, s' v, r' v)) := by
  intro y
  have st : i ∉ K.fallen := fun v => c (.inl v)
  have l := t.left_wish c
  have e : Rung.answer W (.wish i (.send u τ j)) s = s.wish W i (.send u τ j) := if_neg (t.vault ▸ c)
  rw [Hand.wish, t.sends, n] at l; rw [Rung.wish, n, Option.elim_none] at e
  have room := t.room i j
  have pair : (i, j) ∈ P := by split_ifs at room with v; exacts [v, by omega]
  refine ⟨l, pair, ?_⟩
  by_cases a : j ∈ K.fallen
  · have := fun v => t.sent (b' := b') n st v none (.inr _) [] rfl nofun nofun fun i j => by simpa using less i j
    rw [List.append_nil] at this
    refine ⟨none, _, fun _ => r, fun v => ⟨this v, rfl, rfl⟩, .inl ⟨rfl, fun _ => rfl, ?_⟩⟩
    rw [rightHost, Law.nest, e, if_pos (t.vault ▸ a), t.pk]; rfl
  have may : r.May (kit W P r₀) i j := ⟨pair, rfl, t.down ▸ st, t.down ▸ a, by rw [if_pos pair] at room; show _ < r₀; omega⟩
  refine ⟨_, _, _, fun v => ⟨t.sent (b' := b') n st v (some r.made.length) (.inl r.made.length) [⟨i, j, (W.K.enc (publicKeys W F.seeds j) v).1,
    List.ofFn (W.K.enc (publicKeys W F.seeds j) v).2, List.ofFn v⟩] (by simp [secretAt, encaps]) (by rintro _ ⟨⟩; simp) (by rintro _ ⟨⟩; simp) fun i' j' => ?_, rfl, rfl⟩,
    .inr ⟨rfl, fun v => ⟨_, rfl, rfl⟩, ?_⟩⟩
  · by_cases w : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := w; simp; omega
    · simpa [w] using less i' j'
  · rw [rightHost, Law.nest, e, if_neg (t.vault ▸ a)]
    show _ <$> (second (Adaptive.OnBytes.Ring.answer _ false (.enc i j none) r) >>= _) = _
    rw [Adaptive.OnBytes.Ring.answer, Adaptive.OnBytes.Ring.step, if_pos may, t.seeds]; rfl
theorem last_step (x : Svc G) (less : ∀ i j, b' i j ≤ b i j) (pay : ∀ i u τ j, x = .wish i (.send u τ j) → b' i j < b i j) (t T u T')
    (Φ : x.Ans × Hand G × Vault G → Fars G Bool) (Φ' : x.Ans × Rung G × Adaptive.OnBytes.Ring G → Fars G Bool) (both : Both W P r₀ b t T u T')
    (h : ∀ y t T u T', Both W P r₀ b' t T u T' → lazy (farLaw G) (Φ (y, t)) T true ≤ lazy (farLaw G) (Φ' (y, u)) T' true) :
    lazy (farLaw G) (leftHost W x t >>= Φ) T true ≤ lazy (farLaw G) (rightHost W P r₀ x u >>= Φ') T' true := by
  obtain ⟨F, K⟩ := t; obtain ⟨s, r⟩ := u
  obtain ⟨t, tb⟩ : Tied W P r₀ b F K s r ∧ Tabs K.fallen s.sends r.made T T' := both
  have t' := t.less less
  have cz_eq {x y : Slot G} (v : cz x = cz y) : x = y := of_not_not fun o => cz_ne o v
  by_cases n : Plain K s x
  · refine (t'.plain x n).lazy (I := Tabs K.fallen s.sends r.made) (fun T T' z n v => v.same z fun x e => (e ▸ n : NoCoin (cz x)).elim)
      (fun T T' z y n v => v.put y fun x e => (e ▸ n : NoCoin (cz x)).elim) (fun y y' T T' v w => ?_) T T' tb
    obtain ⟨e₁, v, e₂, e₃, -, e₄⟩ := v
    obtain ⟨y, _⟩ := y; obtain ⟨_, _⟩ := y'; cases e₁
    exact h _ _ _ _ _ ⟨v, e₂ ▸ e₃ ▸ w.mono ((congrArg (·.fallen) e₄).symm ▸ moved_fallen K x)⟩
  obtain ⟨y, τ, j, z, rfl, f⟩ | ⟨i, u, τ, j, rfl, c, n⟩ := not_plain n
  · obtain ⟨a, l, e⟩ := t.coined f
    rw [l, e]
    rcases n : serial s.sends (z.i, z.s, τ, j) with _ | n
    · exact (both_ask (d := 0) (z := cz (z.i, z.s, τ, j)) (z' := cz (z.i, z.s, τ, j)) (fun v => v) (PMF.map_id _)
        (Option.map_id'.trans (tb.same _ fun x v => cz_eq v ▸ n)) fun v => (h v (F, K) _ (s, r) _
          ⟨t', tb.put v fun x w => cz_eq w ▸ ⟨n, .inl a⟩⟩).trans le_self_add).trans_eq (add_zero _)
    · exact (congrArg (· true) (lazy_ask_some (z := cz (z.i, z.s, τ, j)) (fun v : Short => Φ (v, F, K)) (tb.old _ _ n))).trans_le (h _ (F, K) T (s, r) T' ⟨t', tb⟩)
  obtain ⟨l, -, o, s', r', a, ⟨rfl, w, e⟩ | ⟨rfl, w, e⟩⟩ := t.new c n less (pay i u τ j rfl) <;> rw [l, e]
  · refine (both_ask (d := 0) (z := cz (i, u, τ, j)) (z' := cz (i, u, τ, j)) (fun v => v) (PMF.map_id _)
      (Option.map_id'.trans (tb.same _ fun x v => by rw [← cz_eq v, serial, n]; rfl)) fun v => (h _ (_, K) _ (_, _) _ ⟨(a v).1, ?_⟩).trans le_self_add).trans_eq (add_zero _)
    show Tabs _ (s' v).sends (r' v).made _ _
    rw [(a v).2.1, w v]
    refine (tb.opened n _).put v fun x w => ?_
    rw [← cz_eq w, serial_cons, if_pos rfl, lookup_head, if_pos rfl]; exact ⟨rfl, .inr nofun⟩
  · refine (lazy_new (z := cz (i, u, τ, j)) (fun v : Short => Φ ((F.sent W (i, u, τ, j) v).1, (F.sent W (i, u, τ, j) v).2, K)) (tb.new _ (fun v => c (.inl v)) n)).trans_le
      (le_of_le_of_eq (avg_le_avg fun v _ => h _ (_, K) _ (_, _) T' ⟨(a v).1, ?_⟩) (lazy_drawn ..).symm)
    obtain ⟨z, e₁, e₂⟩ := w v
    show Tabs _ (s' v).sends (r' v).made _ _
    rw [(a v).2.1, e₁]
    exact tb.drew (fun y m w => let ⟨_, a, _⟩ := t.sender y m w; (List.getElem?_eq_some_iff.1 a).1) _ v _ e₂
theorem ring_eq (B : Caller (Svc.Ans (G := G))) : (Adaptive.OnBytes.ring (kit W P r₀) false).chance ((ringing W).run B) = (avg (unif (Party G → Dig)) fun x =>
    avg (unif (Keys G)) fun κ => lazy (farLaw G) (runOut (B ()) (rightHost W P r₀) ({ vault := { keys := κ }, pk := publicKeys W x }, { seeds := x })) (fun _ => none) true).toReal := by
  rw [Adaptive.OnBytes.ring, comp_on, chance_on]
  refine congrArg _ ((lazy_drawn ..).trans (congrArg _ (funext fun x => (lazy_drawn ..).trans (congrArg _ (funext fun κ => ?_)))))
  exact congrArg (fun p => lazy (farLaw G) p (fun _ => none) true) (congrArg (Prog.bind _) (funext fun y : Bool × _ => congrArg Prog.ret (Bool.and_true y.1)))
theorem Tied.start (x κ) : Tied W P r₀ (fun i j => if (i, j) ∈ P then r₀ else 0) { seeds := x } { keys := κ } { vault := { keys := κ }, pk := publicKeys W x } { seeds := x } :=
  ⟨⟨rfl, rfl, nofun⟩, rfl, rfl, rfl, rfl, nofun, rfl, fun _ => rfl, fun _ => rfl, nofun, .nil, nofun, fun _ => rfl, nofun, fun _ _ => (Nat.zero_add _).le⟩
theorem paired_by {B : Caller (Svc.Ans (G := G))} (h : Paired B P r₀) : ∃ c : Party G → Party G → Svc G → Bool, (∀ i u τ j, c i j (.wish i (.send u τ j)) = true) ∧
    ∀ i j, Law.Calls (c i j) (B ()) (if (i, j) ∈ P then r₀ else 0) := ⟨_, fun _ _ _ _ => by simp, h⟩
theorem last_le (B : Caller (Svc.Ans (G := G))) (h : Paired B P r₀) :
    worth (open₃ G) ((thin W).run B) ≤ (Adaptive.OnBytes.ring (kit W P r₀) false).chance ((ringing W).run B) := by
  rw [worth_thin, avg_swap, ring_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => (avg_le_avg fun _ _ => PMF.coe_le_one _ _).trans_eq (avg_const ..)).trans_eq
    (avg_const ..))) (avg_le_avg fun x _ => avg_le_avg fun κ _ => ?_)
  obtain ⟨c, hc, h⟩ := paired_by h
  rw [← lazy_route, runOut, Hop.via_bind, Hop.via_serve]
  refine lazy_path (h := leftHost W) (h' := rightHost W P r₀) (fun p (b : Party G → Party G → ℕ) => ∀ i j, Law.Calls (c i j) p (b i j)) (fun x b => ∀ i j, (c i j x).toNat ≤ b i j)
    (fun x b i j => b i j - (c i j x).toNat) (fun _ _ _ _ u y v i j => u i j y v) (fun _ _ _ u => ⟨fun i j => (u i j).1, fun y i j => (u i j).2 y⟩) (Both W P r₀)
    (fun x b t T u T' Φ Φ' ok => last_step x (fun _ _ => Nat.sub_le ..) (fun i u τ j e => ?_) t T u T' Φ Φ') (B ()) _ ({ seeds := x }, { keys := κ }) _
    _ (fun _ => none) h ⟨.start x κ, fun _ _ => rfl, nofun, fun _ _ _ => rfl⟩
  have := ok i j
  rw [e, hc] at this ⊢; exact Nat.sub_lt this Nat.one_pos
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
