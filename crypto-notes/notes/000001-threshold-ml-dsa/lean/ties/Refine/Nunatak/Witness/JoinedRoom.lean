import Refine.Nunatak.Witness.JoinedWins
/-!
# The bound of Deals is below 1 at one point

At a point that also meets the claim of Dealt, no sampler runs past the bytes that the model reads. So on each table with no node as a point, some run
of the model's game with the corrupt dealer ends with no win and no forged MAC, and no run ends with both. The right side of
Deals, which is that of Carried in the ordinary game, is then below 1, by a gap for which no figure is given. ML-KEM and KMAC
are stand-ins.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function MeasureTheory
open _root_.Nunatak.Engine (B32 PairKey Plan)
open _root_.Nunatak.Engine.Labels (Within streamsOf Label)
open _root_.Nunatak.Whole (Agree rawOf corrupt)
open _root_.Nunatak.Whole.Bytes (joint)
open Refine.Nunatak.Keygen (kem expandA str32)
open Refine.Nunatak.Keygen.Game (padName linkMac)
open Refine.Nunatak.Keygen.Witness (Correct)
open Refine.Nunatak.Engine (IsPlan b32Bytes)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Whole (Some')

/-- **The premises of Deals hold at a point where its right side is below 1**, and where the batch is kept as in Dealt. -/
def Room : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (ρ : Roles), ∃ (B : Keygen.Hashes)
  (C : Keygen.Game.Outside B) (D : Whole.Outside) (e : B32 ≃ gfField.E) (K kg : _) (n : _) (cs : Party → (kem B).Coins) (plan : nunatak.engine.Plan) (m : Plan),
  Reads (B := B) D e e K kg ∧ Correct B ∧ IsPlan plan m ∧ m.Ok ∧ m.old = [] ∧
  (∀ T, Keygen.Game.Points B T.1 → 0 < world.Pr ((fun r => Holding plan m.roles r ∧ ∃ y ∈ r, Code.Alive y.1) <$>
    ending (m.roles 0) C D T (dealer (m.roles 0) ρ n cs D plan m.roles))) ∧
  let (c, F) := (m.roles 0, joint padLen K kg)
  let A := dealer c ρ n cs D plan m.roles
  @Nunatak.Whole.Bytes.chance _ _ _ _ _ _ c e e D.Fw (Keygen.Game.code g) (padName B) (linkMac B) F expandA
    EarlyRule.specified H (crateCode h) false Set.univ (toJoined c D.O.mac A) + forgery D F c e e h g A < 1

section Exact
variable {α β : Type}
theorem leaves_false {p : world.Prog α} (h : Leaves (fun _ => False) p) : False := by
  induction p with
  | ret => exact h
  | draw l k ih => exact ih _ (h l.support_nonempty.choose)
  | ask x => exact x.elim
theorem near_ret {R : α → β → Prop} {Bad a} {q : world.Prog β} (h : Leaves (R a) q) : Near R Bad (pure a) q := by
  induction q with
  | ret => exact .ret h
  | draw l k ih => exact .right l fun x => ih x (h x)
  | ask x => exact x.elim
theorem odds_ge {R : α → β → Prop} {p q} (h : Near R (fun _ => False) p q) {E : α → Prop} {F : β → Prop}
    (i : ∀ a b, R a b → F b → E a) : Code.odds (F <$> q) ≤ Code.odds (E <$> p) := by
  induction h with
  | @ret a b r =>
    rw [Code.odds_ret, Code.odds_ret]
    by_cases e : F b
    · rw [eq_true e, eq_true (i a b r e)]
    · rw [eq_false e]; simp
  | draw l _ ih => rw [Code.odds_draw, Code.odds_draw]; exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | @right γ l p k' _ ih =>
    rw [Code.odds_draw, ← one_mul (Code.odds (E <$> p)), ← l.tsum_coe, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | bad b => exact (leaves_false b).elim
theorem some_right {R : α → β → Prop} {p q} (h : Near R (fun _ => False) p q) {E : α → Prop} (s : Some' E p) :
    Some' (fun b => ∃ a, R a b ∧ E a) q := by
  induction h with
  | ret r => exact ⟨_, r, s⟩
  | draw l _ ih => exact s.imp fun b x => ⟨x.1, ih b x.2⟩
  | right l _ ih => exact ⟨_, l.support_nonempty.choose_spec, ih _ s⟩
  | bad b => exact (leaves_false b).elim
theorem some_mono {E F : α → Prop} {p : world.Prog α} (s : Some' E p) (i : ∀ a, E a → F a) : Some' F p := by
  induction p with
  | ret a => exact i a s
  | draw l k ih => exact s.imp fun b x => ⟨x.1, ih b x.2⟩
  | ask x => exact x.elim
theorem odds_three {p : world.Prog (Prop × Prop)} (h : Leaves (fun r => ¬ (r.1 ∧ r.2)) p) :
    Code.odds (Prod.fst <$> p) + Code.odds (Prod.snd <$> p) + Code.odds ((fun r => ¬ r.1 ∧ ¬ r.2) <$> p) ≤ 1 := by
  induction p with
  | ret a =>
    obtain ⟨a, b⟩ := a
    rw [Code.odds_ret, Code.odds_ret, Code.odds_ret]
    have h : ¬ (a ∧ b) := h
    by_cases x : a <;> by_cases y : b <;> simp_all
  | draw l k ih =>
    rw [Code.odds_draw, Code.odds_draw, Code.odds_draw, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← l.tsum_coe]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← mul_add, ← mul_add]
    exact (mul_le_mul_right (ih x (h x)) _).trans_eq (mul_one _)
  | ask x => exact x.elim
theorem odds_two {p : world.Prog (Prop × Prop)} (h : Leaves (fun r => ¬ (r.1 ∧ r.2)) p) (s : Some' (fun r => ¬ r.1 ∧ ¬ r.2) p) :
    Code.odds (Prod.fst <$> p) + Code.odds (Prod.snd <$> p) < 1 := by
  have three := odds_three h
  refine lt_of_lt_of_le (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans three)) fun z => ?_) three
  exact (Whole.pr_pos s).ne' (congrArg ENNReal.toReal z)
end Exact

variable {B : Keygen.Hashes} {D : Whole.Outside} (T : Keygen.Game.Tables B × Whole.Tables) {K : PairKey → Bytes × ℕ → Fin 256} (kg) (c : Party)
  {e : B32 ≃ gfField.E} {e' : B32 ≃ etaMac.F} (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
  (W : D.Fw = Nunatak.Engine.Labels.wireDesign e e' padLen K) (fits : ∀ k s, Within e (streamsOf (rawOf padLen K k s).1))
include W fits
theorem read_exact {rs : Held B} {k u v} (ku : keptAt rs k (c + 1) = some u) (kv : keptAt rs k (c + 2) = some v)
    (same : copyAt rs k (c + 1) c = copyAt rs k (c + 2) c) (x) (s : Held B) (t : Prop × Held B) (i : s = t.2 ∧ Stand rs s ∧ ¬ t.1) :
    Near (fun a b => a.1 = b.1 ∧ a.2 = b.2.2 ∧ Stand rs a.2 ∧ ¬ b.2.1) (fun _ => False)
      (plain D T c g (joint padLen K kg) (copyAt rs k (c + 1) c) x s) (Joined.reading T c e e' g (joint padLen K kg) k x t) := by
  obtain ⟨f, s'⟩ := t
  obtain ⟨rfl, i, z⟩ := i
  have X := (Nunatak.Whole.exact gfField etaMac e e' padLen).2 K (copyAt rs k (c + 1) c)
  rcases x with ((y | n | ⟨n, a, j⟩) | y) | y
  · rw [reading_run, ← bind_pure_comp, ← bind_pure (plain ..)]
    exact (Near.of_sim (Code.Sim.refl (Bad := fun _ => False) (stand_model T c g _ y i.1))).bind
      (fun a b r => .ret ⟨congrArg Prod.fst r.1, congrArg Prod.snd r.1, i.trans r.2, z⟩) fun _ x => x.elim
  · rw [reading_seed, rec_kept K kg c i ku (one_ne c), rec_kept K kg c i kv (two_ne c), ← same]
    exact .ret ⟨by rw [W]; exact ((X n).1 (fits ..)).symm, rfl, i, fun y => y.elim z fun y => y.elim (· rfl) (· (fits ..))⟩
  · rw [reading_pad, rec_kept K kg c i ku (one_ne c), rec_kept K kg c i kv (two_ne c), ← same]
    exact .ret ⟨by rw [W]; exact (congrFun (congrFun (X n).2 a) j).symm, rfl, i, fun y => y.elim z (· rfl)⟩
  · exact .ret ⟨rfl, rfl, i, z⟩
  · exact .ret ⟨rfl, rfl, i, z⟩
/-- Where no sampler runs past its bytes, a win or a forgery of the model's run is one of the clean run. -/
theorem clean_exact (one : Injective fun k => (rawOf padLen K k 0).1) (strong) (A : Adversary B) :
    Near (fun a b => (b.1 → a.1) ∧ (b.2 → a.2)) (fun _ => False) (clean D T (joint padLen K kg) c h g strong A)
      ((flat D (joint padLen K kg) c e e' h g strong A).via (onT T)) := by
  unfold clean flat
  rw [via_bind, up_via, via_serve]
  refine (Near.of_sim (Code.Sim.refl (P := fun r => Done r.2) (Bad := fun _ => False) (Code.leaves_serve_inv (I := Done)
    (fun x s d => Code.leaves_mono (stand_model T c g _ x d) fun _ y => y.1) _ (fun _ _ e => by simp at e)))).bind (fun a b r => ?_)
    fun _ x => x.elim
  obtain ⟨rfl, d⟩ := r
  obtain ⟨⟨⟨k, x⟩, opened⟩, rs⟩ := a
  dsimp only at d ⊢
  split
  · exact .ret ⟨id, id⟩
  unfold tail
  rcases ku : keptAt rs k (c + 1) with _ | u <;> rcases kv : keptAt rs k (c + 2) with _ | v <;> dsimp only
  · exact .ret ⟨id, id⟩
  rotate_left 2
  · by_cases a : Agree c expandA u v
    swap
    · rw [if_neg fun y => a y.1, if_neg a]; exact .ret ⟨id, id⟩
    have same : Stand rs rs := ⟨d, fun _ _ _ => rfl⟩
    rw [if_pos a, via_map, below_via, Functor.map_map]
    split
    · rename_i z
      rw [← bind_pure_comp]
      have n := near_serve (Bad := fun _ => False) (read_exact T kg c g W fits ku kv z.2) (fun _ _ x => x.elim)
        (inner D c h rs k u v (staged D c A k x u.key true)) (s := rs) (t := (probe (joint padLen K kg) c rs k, rs)) ⟨rfl, same, by
          unfold probe
          rw [rec_kept K kg c same ku (one_ne c), rec_kept K kg c same kv (two_ne c), z.2]; exact (· rfl)⟩
      rw [inner_plain T c h g D _ d ku kv] at n
      refine Near.bind (near_of_map n) (fun a b r => .ret ?_) fun _ y => y.elim
      obtain ⟨r, -, -, f⟩ := r
      obtain ⟨b, f', _⟩ := b
      obtain rfl : _ = b := r
      exact ⟨Or.imp (And.imp_left (verdict_eq ..).mp) (·.resolve_right f), fun y => ⟨y.1, y.2.1⟩⟩
    · refine near_ret (Code.leaves_map (Code.leaves_mono (Code.leaves_serve_inv (I := (·.1)) (fault_stays T c e e' g _ k) _ ?_)
        fun _ y => ⟨fun _ => trivial, fun z => z.2.2 y⟩))
      unfold probe
      rw [rec_kept K kg c same ku (one_ne c), rec_kept K kg c same kv (two_ne c)]
      rename_i n
      exact fun y => n ⟨a, one (Option.some.inj y)⟩
  all_goals
    rw [via_map, alone_via, ← bind_pure_comp]
    refine (Near.of_sim (Code.Sim.refl (Bad := fun _ => False) (Code.leaves_true _))).bind (fun a b r => ?_) fun _ x => x.elim
    obtain ⟨rfl, -⟩ := r
    exact .ret ⟨(verdict_eq ..).mp, id⟩
omit W fits
theorem snd_ge (F : Prf B) (strong) (A : Adversary B) :
    at' (flat' D F c e e' h g A) T ≤ at' (Prod.snd <$> flat D F c e e' h g strong A) T := by
  unfold at' flat flat'
  rw [_root_.map_bind]
  refine fixed_bind_le _ (fun r => ?_) _
  have never (x : ENNReal) : fixed (Whole.onEither (Whole.onEither T.1 T.2.1) T.2.2) (pure False : Low B Prop) True ≤ x := by
    show PMF.pure False True ≤ x; simp
  unfold tail tail'
  rcases keptAt r.2 r.1.1.1 (c + 1) with _ | u <;> rcases keptAt r.2 r.1.1.1 (c + 2) with _ | v <;> dsimp only
  · exact never _
  · exact never _
  · exact never _
  · split
    · rename_i z
      rw [if_neg z.1, if_pos z.2, Functor.map_map]
    · exact never _
theorem fits_of {R : Nunatak.Engine.Labels.Rule} {f i n} (k : ∀ j < n, R.keeps f (i + R.width * j)) :
    R.Fits f i n ∧ R.place f i n = i + R.width * n := by
  have at' (j) (hj : j ≤ n) : R.place f i j = i + R.width * j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have x := k j (by omega)
      have F : R.Finds f (i + R.width * j) := ⟨0, x⟩
      rw [Nunatak.Engine.Labels.Rule.place, Function.iterate_succ_apply', ← Nunatak.Engine.Labels.Rule.place, ih (by omega),
        Nunatak.Engine.Labels.Rule.refused, dif_pos F, (Nat.find_eq_zero F).2 x]
      ring
  refine ⟨⟨fun j hj => ⟨0, by rw [at' j hj.le]; exact k j hj⟩, ?_⟩, at' n le_rfl⟩
  rw [at' n le_rfl, Nunatak.Engine.Labels.tries]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
theorem raw_at (K : PairKey → Bytes × ℕ → Fin 256) (k s l n i) : streamsOf (rawOf padLen K k s).1 l n i =
    if n < l.items ∧ i < l.len then K k (Nunatak.Engine.Labels.input s l n, i) else 0 := by
  unfold streamsOf
  split <;> rfl
theorem telling_fits {e : B32 ≃ GF} (bits : Engine.IsBits e) (k s) : Within (F := gfField) e (streamsOf (rawOf padLen telling k s).1) := by
  have zero (l : Label) (hl : l ∈ [Label.nonce, .attempt, .eta, .chi, .keyMasks, .etaKey, .tagMasks]) (n) :
      streamsOf (rawOf padLen telling k s).1 l n = fun _ => 0 := funext fun i => by
    rw [raw_at, telling_at, byteAt_eq, if_pos hl, if_neg (show l ≠ .onlineMac by rintro rfl; simp at hl), ite_self]
  have q' (i n) : Nunatak.Engine.Labels.belowQ.Fits (fun _ => 0) i n := (fits_of fun _ _ => by
    show Nunatak.Engine.Labels.low23 _ _ < q; simp [Nunatak.Engine.Labels.low23, q]).1
  have b' (x y i n) (hx : 0 < x) : (Nunatak.Engine.Labels.below x y).Fits (fun _ => 0) i n := (fits_of fun _ _ => by
    show Nunatak.Engine.Labels.masked _ _ _ < x; simpa [Nunatak.Engine.Labels.masked] using hx).1
  refine ⟨fun n _ => ?_, ?_, ?_, fun i => (fits_of fun j hj => ?_).1⟩
  · rw [zero _ (by simp), zero _ (by simp), zero _ (by simp)]
    exact ⟨q' .., b' _ _ _ _ (by norm_num), b' _ _ _ _ (by norm_num), q' ..⟩
  · rw [zero _ (by simp)]; exact q' ..
  · rw [zero _ (by simp)]; exact q' ..
  · generalize hf : streamsOf (rawOf padLen telling k s).1 (.coins i) 0 = f
    have keeps (a : ℕ) : (Nunatak.Engine.Labels.coin (F := gfField) e).keeps f a ↔ 2 ^ 16 ≤ number (Mldsa.read f a 32) := by
      rw [← Engine.elem_node, ← bits.elem]; rfl
    have ones (a) (ha : a < 1000) : f a = 255 := by
      rw [← hf, raw_at, if_pos ⟨Nat.one_pos, ha.trans (by show 1000 < 32 + 32 * (4 * 5 + 320); norm_num)⟩, telling_at, if_neg nofun,
        byteAt_eq, if_neg (by simp)]
      fin_cases i <;> rfl
    rw [keeps, show Mldsa.read f (32 + (Nunatak.Engine.Labels.coin (F := gfField) e).width * j) 32 = List.replicate 32 255 from
      List.ext_getElem (by simp [Mldsa.read]) fun n a b => by
        have : n < 32 := by simpa using b
        simp only [Mldsa.read, List.getElem_ofFn, List.getElem_replicate]
        exact ones _ (by show 32 + 32 * j + n < 1000; omega)]
    decide +kernel
theorem agree_of {H H' y y'} {st : Keygen.State H} {st' : Keygen.State H'} {u v K₀} (S : Keygen.IsShare H y st u)
    (S' : Keygen.IsShare H' y' st' v) (me : st.me = c + 1) (me' : st'.me = c + 2) (o : OneKey c y y' K₀) :
    Agree c expandA u v ∧ st.keys c = st'.keys c := by
  have a : u.key = (K₀.a, image K₀.a.2 K₀.s) := (names_one S.key o.1.1).symm
  have b : v.key = (K₀.a, image K₀.a.2 K₀.s) := (names_one S'.key o.2.1.1).symm
  have p (J) (z : J ≠ c + 1) : u.pieces J = K₀.piece J := pair_one (o.1.2 J z).1 (S.pieces J (me ▸ z)).1
  have p' (J) (z : J ≠ c + 2) : v.pieces J = K₀.piece J := pair_one (o.2.1.2 J z).1 (S'.pieces J (me' ▸ z)).1
  have all : Nunatak.Whole.piecesOf c u v = K₀.piece := funext fun J => by
    unfold Nunatak.Whole.piecesOf
    split
    · exact p' J (‹J = _› ▸ (by decide : ∀ c : Party, c + 1 ≠ c + 2) c)
    · exact p J ‹_›
  refine ⟨?_, Keygen.str32_injective ((S.keys c).symm.trans (((o.1.2 c (one_ne c).symm).2.trans
    (o.2.1.2 c (two_ne c).symm).2.symm).trans (S'.keys c)))⟩
  unfold Agree
  rw [all, ← o.2.2.1]
  exact ⟨a.trans b.symm, S.key.1, (p c (one_ne c).symm).trans (p' c (two_ne c).symm).symm, o.2.2.2.1, o.2.2.2.2, by rw [a]⟩
theorem empty_refused (a t) : ¬ Accepts a t (bytes (Slice.new U8).val) (Code.sigOf (bytes (Slice.new U8).val)) := fun x => by
  have e := Prog.ret.inj (accepts_eq a t (bytes (Slice.new U8).val) (Code.sigOf (bytes (Slice.new U8).val)))
  rw [← e] at x
  have := congrArg List.length x.1.2
  rw [take_length] at this
  simp [Code.sigOf, Fips204.sigDecode, Fips204.toSig, Fips204.part] at this
/-- No run of the dealer, which names no signature, is both a win and a forgery. -/
theorem not_both (F : Prf B) (ρ n cs plan roles) :
    Leaves (fun r => ¬ (r.1 ∧ r.2)) (clean D T F c h g false (dealer c ρ n cs D plan roles)) := by
  unfold clean
  refine Code.leaves_bind (Code.leaves_true _) ?_
  rintro ⟨⟨⟨k, x⟩, opened⟩, rs⟩ -
  dsimp only
  split
  · exact fun y => y.1
  rcases keptAt rs k (c + 1) with _ | u <;> rcases keptAt rs k (c + 2) with _ | v <;> dsimp only
  · exact fun y => y.1
  · exact Code.leaves_bind (Code.leaves_true _) fun _ _ y => y.2
  · exact Code.leaves_bind (Code.leaves_true _) fun _ _ y => y.2
  split
  swap
  · exact fun y => y.2
  dsimp only [dealer, follower]
  unfold second
  erw [via_map, serve_map, shut_map, serve_map, bind_map_left]
  exact Code.leaves_bind (Code.leaves_true _) fun _ _ y => y.1.elim (empty_refused _ _ ·.1) y.2.2
theorem some_clean (W : Words64) {ρ n cs plan} {m : Plan} (C : Keygen.Game.Outside B) (P : Keygen.Game.Points B T.1)
    (t : Keygen.Game.Takes B) (k : Correct B) {F : Prf B} (E : Keygen.Game.Expands B F) (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = [])
    (hc : m.roles 0 = c) (fresh coins) (alive : Code.Alive (keyAt B (session c ρ n cs C T fresh coins)))
    (apart : ∀ Y : Whole.Scene, Y.C = D → Y.key = (session c ρ n cs C T fresh coins).key → ∀ n₁ n₂, (Whole.keysAt Y ⟨m, n₁, n₂⟩).Nodup) :
    Some' (fun r => ¬ r.1 ∧ ¬ r.2) (clean D T F c h g false (dealer c ρ n cs D plan m.roles)) := by
  obtain ⟨st, w, e₁, d⟩ := first_eq (c := c) (ρ := ρ) (n := n) (cs := cs) (C := C) W P t k
    fun st key => (fun _ => ⟨.new U8, .new U8⟩) <$> Whole.dealing D.Fw key st.keys ((st.kept.map (·.pieces)).getD 0) plan m.roles
  have near := first_near (g := g) Keygen.generates W P t E (dealer c ρ n cs D plan m.roles).first (C := C) (c := c) (w := ⟨[], false⟩)
    (N := []) (rs := []) (o := []) ⟨⟨rfl, rfl, fun _ _ _ _ a => by cases a⟩, rfl, by simp⟩ (Bad := fun _ => False)
  have s := some_right near (E := fun a => a = ((0, st fresh coins), w fresh coins, [])) (by
    erw [e₁]; exact ⟨fresh, PMF.mem_support_uniformOfFintype _, coins, PMF.mem_support_uniformOfFintype _, rfl⟩)
  unfold clean Nunatak.Whole.Forger.one
  simp only [toJoined, serve_map, bind_map_left]
  refine Whole.some_bind (some_mono s ?_)
  rintro ⟨⟨⟨_, N⟩, _⟩, rs⟩ ⟨_, ⟨rfl, rfl, I⟩, rfl⟩
  obtain ⟨-, y₀, hy, y₁, hy', one, own, -⟩ := d fresh coins
  generalize session c ρ n cs C T fresh coins = S at one own alive apart
  dsimp only at I ⊢
  rw [if_neg List.not_mem_nil]
  obtain ⟨a, -⟩ | ⟨y, u, R, r, n₁, cs₁, a, b, me, S₁⟩ := kept_cases I 0 (one_ne c)
  · exact nomatch a.symm.trans hy
  obtain ⟨a', -⟩ | ⟨y', v, R', r', n₂, cs₂, a', b', me', S₂⟩ := kept_cases I 0 (two_ne c)
  · exact nomatch a'.symm.trans hy'
  obtain rfl : y = y₀ := Option.some.inj (a.symm.trans hy)
  obtain rfl : y' = y₁ := Option.some.inj (a'.symm.trans hy')
  obtain rfl : R' = R := Option.some.inj (r'.symm.trans r)
  obtain ⟨z₁, z₂⟩ := agree_of c S₁ S₂ me me' one
  replace z₂ : copyAt rs 0 (c + 1) c = copyAt rs 0 (c + 2) c := by simp only [copyAt, Option.mem_def.1 r, Option.elim_some]; exact z₂
  have Fa := fair_of (D := D) (h := h) r me me' S₁ S₂ z₁ z₂
  have key : u.key = ((scene D T c h rs 0 u v).K.a, image (scene D T c h rs 0 u v).K.a.2 (scene D T c h rs 0 u v).K.s) :=
    Prod.ext rfl z₁.2.2.2.2.2
  have same : keyAt B S = (scene D T c h rs 0 u v).K :=
    Option.some.inj ((the_key one).symm.trans (common_of (D := D) (h := h) r me me' S₁ S₂ z₁ z₂))
  rw [b, b']
  dsimp only
  rw [if_pos ⟨z₁, z₂⟩]
  generalize hY : scene D T c h rs 0 u v = Y at *
  have e : Y.c = corrupt c ∧ Y.C = D := hY ▸ ⟨rfl, rfl⟩
  have keys : Y.key = S.key := funext fun p => Engine.b32Bytes_inj ((Fa.1 p).symm.trans (congrFun (congrArg Keys.pair same) p).symm)
  have cor : Y.c = ⟨m.roles 0, true⟩ := e.1.trans (by rw [hc]; rfl)
  obtain ⟨ec, rfl⟩ := e
  rw [key]
  dsimp only [dealer, follower]
  unfold second
  erw [on_parties ec, bind_map_left, serve_map, serve_map, bind_map_left]
  subst hc
  refine Whole.some_bind (some_mono (Whole.some_dealing (Y := Y) (same ▸ alive) hp ok old cor (fun p hp =>
    ⟨(own p hp).1.trans (congrFun keys p).symm, (own p hp).2.trans (congrFun (congrArg Keys.piece same) p)⟩) (apart Y rfl keys)) ?_)
  exact fun r f => ⟨fun y => y.elim (empty_refused _ _ ·.1) fun y => f.2 (.inr y), fun y => f.2 (.inl y.1)⟩
include W fits in
theorem room_of (one : Injective fun k => (rawOf padLen K k 0).1) (A : Adversary B)
    (s : ∀ T, Keygen.Game.Points B T.1 → Code.odds (Prod.fst <$> clean D T (joint padLen K kg) c h g false A) +
      Code.odds (Prod.snd <$> clean D T (joint padLen K kg) c h g false A) < 1) :
    @Nunatak.Whole.Bytes.chance _ _ _ _ _ _ c e e' D.Fw (Keygen.Game.code g) (padName B) (linkMac B) (joint padLen K kg) expandA
      EarlyRule.specified H (crateCode h) false Set.univ (toJoined c D.O.mac A) + forgery D (joint padLen K kg) c e e' h g A < 1 := by
  unfold forgery Nunatak.Whole.Bytes.chance Nunatak.Whole.Bytes.realPr
  erw [outer_eq, forged_eq, pr_twice, pr_twice]
  rw [← ENNReal.toReal_add (mean_ne_top _) (mean_ne_top _), ← lintegral_add_left (measurable_at _)]
  refine ENNReal.toReal_lt_of_lt_ofReal (lt_of_lt_of_eq (lintegral_strict_mono (g := fun _ => 1) (IsProbabilityMeasure.ne_zero _)
    aemeasurable_const ?_ ?_) (by simp))
  · rw [lintegral_add_left (measurable_at _)]; exact ENNReal.add_ne_top.2 ⟨mean_ne_top _, mean_ne_top _⟩
  refine (Measure.quasiMeasurePreserving_fst.ae (Keygen.Game.points (B := B))).mono fun T P => ?_
  have n := clean_exact T kg c h g W fits one false A
  refine lt_of_le_of_lt (add_le_add ?_ ((snd_ge T c h g _ false _).trans ?_)) (s T P)
  · rw [← odds_onT, via_map]; exact odds_ge n fun _ _ r => r.1
  · rw [← odds_onT, via_map]; exact odds_ge n fun _ _ r => r.2
theorem room : Room := fun W h g ρ => by
  obtain ⟨e, bits⟩ := Engine.isBits
  obtain ⟨D, x⟩ := Whole.flat_outside_at bits (told e)
  have R := marked_reads (x.trans (told_eq e).symm) telling_one
  have C := Keygen.Witness.outside _ (marked_runs D.sign)
  refine ⟨marked, C, D, e, telling, _, 0, fun _ => (0, 0), _, _, R, marked_correct, Whole.once_plan, Whole.once_ok, rfl,
    fun T P => dealt_at W x C ρ T P, room_of _ _ h g R.2.2.1 (telling_fits bits) telling_one _ fun T P => odds_two (not_both T _ h g _ _ _ _ _ _) ?_⟩
  obtain ⟨k₁, k₂, alive⟩ := parted_keys C T ρ
  refine some_clean T 0 h g W C P marked_takes marked_correct R.2.1 Whole.once_plan Whole.once_ok rfl rfl 0 parted alive fun Y e k _ _ => ?_
  simp only [Whole.keysAt, Whole.Scene.seed, k]
  rw [e, x]
  exact flat_apart _ _ _ k₂ k₁ _

end Refine.Nunatak.Joined.Witness
