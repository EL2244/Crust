import MoulinMajority.Sealed.OnBytes.Moves.Witness.LimitsStatement
import MoulinMajority.Sealed.OnBytes.Moves.Witness.Main
import MoulinMajority.Sealed.OnBytes.Moves.Witness.Stores
import MoulinMajority.StandardKem.Main
/-! # What the limits cost: the proofs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Limits
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
open MoulinMajority.Sessions (holding types)
open MoulinMajority.Byte
variable {G : Setup}
set_option exponentiation.threshold 2100
/-- If no committee of the set-up has the hash that the task names, an old party reads its own committee as the target. -/
theorem outside (pk : Party G → Bytes) (cx : ℕ → Bytes) (i : Party G) (l : List (Bytes × KeyInfo)) (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) (key : KeyInfo)
    (h3 : ((((decodeParts task).getD []).getD 1 []).headD 0).val = 3)
    (hk : l.lookup (((decodeParts task).getD []).getD 5 []) = some key)
    (out : ∀ j, cx (G.committee j) ≠ ((decodeParts task).getD []).getD 6 []) :
    order pk cx i l (.open p task period seed none) =
      startOn pk i p ((decodeParts task).getD []) (period + 2 ^ 64 * 3, seed) (some key) false key.committee key.committee := by
  have e : (univ.filter fun j => cx (G.committee j) = ((decodeParts task).getD []).getD 6 []) = ∅ := filter_eq_empty_iff.2 fun j _ => out j
  simp only [order, h3, hk, e, Option.none_or]
  rfl
/-- Such a start changes nothing and says nothing. -/
theorem refused (W : Wire G) (i : Party G) (d : Desk G) (p S key s parts) :
    d.step i W (.inr (.start p (.reshare S key key.committee) s parts)) = pure ({}, d) := by
  simp only [Desk.step]
  split
  · rw [if_neg fun h => h.2.1.2.2.2.1 rfl]
  · rfl

/-- A committee with T = 128 and 63 corrupt members, and one with T = 3 and one corrupt member. -/
def mixed : Setup := ⟨131, 2 ^ 70, 1, 2 ^ 64, 1, 2 ^ 64, {j | j.val < 63 ∨ j.val = 128}, fun j => if j.val < 128 then 0 else 1,
  fun j => if j.val < 128 then j.val + 1 else j.val - 127, fun ρ => if ρ = 0 then 128 else 3, fun _ => .c32⟩
theorem mixed_ok : mixed.Ok := by
  refine ⟨by decide +kernel, fun ρ => ?_⟩
  by_cases h0 : ρ = 0
  · subst h0
    refine ⟨fun a ha b hb h => ?_, by decide +kernel, .inr ⟨by decide, by decide +kernel, rfl⟩⟩
    have ha : (if a.val < 128 then 0 else 1) = 0 := (mem_filter.1 ha).2
    have hb : (if b.val < 128 then 0 else 1) = 0 := (mem_filter.1 hb).2
    have h : a.val < b.val := h
    show (if a.val < 128 then a.val + 1 else a.val - 127) < (if b.val < 128 then b.val + 1 else b.val - 127)
    split_ifs at * <;> omega
  by_cases h1 : ρ = 1
  · subst h1
    refine ⟨fun a ha b hb h => ?_, by decide +kernel, .inr ⟨by decide, by decide +kernel, rfl⟩⟩
    have ha : (if a.val < 128 then 0 else 1) = 1 := (mem_filter.1 ha).2
    have hb : (if b.val < 128 then 0 else 1) = 1 := (mem_filter.1 hb).2
    have h : a.val < b.val := h
    show (if a.val < 128 then a.val + 1 else a.val - 127) < (if b.val < 128 then b.val + 1 else b.val - 127)
    split_ifs at * <;> omega
  have e : mixed.members ρ = ∅ := eq_empty_of_forall_notMem fun j hj => by
    have hj : (if j.val < 128 then 0 else 1) = ρ := (mem_filter.1 hj).2
    split_ifs at hj <;> omega
  rw [e]; exact ⟨fun a ha => by simp at ha, by simp, .inl rfl⟩
/-- The move from T = 128 to T = 3 is a fit task. -/
theorem move_ok (key : KeyInfo) (h : key.committee = 0) : (Task.reshare (G := mixed) (mixed.members 0) key 1).Ok := by
  obtain ⟨a, b, c, r, t⟩ := key; cases h
  exact ⟨Subset.rfl, (by decide +kernel : (mixed.members 0).Nonempty), (by decide +kernel : mixed.threshold 0 ≤ #(mixed.members 0)), one_ne_zero, rfl, (by decide +kernel : (mixed.members 1).Nonempty)⟩
/-- After one honest member of the small committee has stored, two approvals excuse a message under the key of the large one, in the stricter goal too. -/
theorem two_excuse (W : Wire mixed) (w : Log (layered W)) (key : KeyInfo) (no : ℕ) (msg : Bytes) (ts : List ℕ)
    (st : Stored w { key with runNo := no, committee := 1 }) :
    let key' : KeyInfo := { key with runNo := no, committee := 1 }
    let r : Request (types mixed Unit) := ⟨holding mixed Unit (formOf W).level [key'] key', mixed.members 1, msg, .attempts ts⟩
    w.Approved ⟨129, by decide⟩ r → w.Approved ⟨130, by decide⟩ r → ExcusedHere w key msg ∧ Excused w key msg := by
  intro key' r a b
  have all : ∀ j ∈ mixed.members 1 \ mixed.corrupt, w.Approved j r := fun j hj => by
    have : j = ⟨129, by decide⟩ ∨ j = ⟨130, by decide⟩ := by revert j; decide +kernel
    rcases this with rfl | rfl <;> assumption
  have c : mixed.threshold 1 ≤ #(mixed.members 1) := by decide +kernel
  exact ⟨⟨key', mixed.members 1, ts, st, rfl, rfl, Subset.rfl, c, all⟩, ⟨key', mixed.members 1, ts, st, rfl, Subset.rfl, c, all⟩⟩
/-- 256 committees of 128 members. -/
def full : Setup := ⟨2 ^ 15, 2 ^ 67, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, ∅, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 3, fun _ => .c32⟩
theorem full_mem {ρ} {j : Party full} : j ∈ full.members ρ ↔ j.val / 128 = ρ := ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
theorem full_ok : full.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by norm_num)⟩, fun ρ => ⟨fun a ha b hb h => ?_, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  · have := full_mem.1 ha; have := full_mem.1 hb; have h : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1; omega
  by_cases h : ρ < 256
  · refine .inr ⟨le_rfl, ?_, rfl⟩
    have b (k : ℕ) (hk : k < 3) : 128 * ρ + k < full.n := by show _ < 2 ^ 15; omega
    refine two_lt_card_iff.2 ⟨⟨_, b 0 (by omega)⟩, ⟨_, b 1 (by omega)⟩, ⟨_, b 2 (by omega)⟩, full_mem.2 (by show (128 * ρ + 0) / 128 = ρ; omega),
      full_mem.2 (by show (128 * ρ + 1) / 128 = ρ; omega), full_mem.2 (by show (128 * ρ + 2) / 128 = ρ; omega), ?_, ?_, ?_⟩ <;>
    exact fun e => by have := congrArg Fin.val e; simp at this
  · exact .inl (eq_empty_of_forall_notMem fun j hj => by have := full_mem.1 hj; have : j.val < 2 ^ 15 := j.2; omega)
theorem full_codes : (⟨fun _ => List.replicate 96 0, .ofNat 256⟩ : Site).Codes full :=
  ⟨fun _ => List.length_replicate, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => by
    have := full_mem.1 hi; have := full_mem.1 hj; have : i.val < 2 ^ 15 := i.2; have : j.val < 2 ^ 15 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega⟩
theorem full_fits : Fits full (3 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * (2 ^ 59 - 2 ^ 15) + full.n) ((2 ^ 59 - 2 ^ 15) + full.n) :=
  ⟨⟨full_ok, by norm_num [full], by norm_num [full], by norm_num [full]⟩, ⟨by norm_num [full], by norm_num [full], by norm_num [full], by norm_num [moves, full]⟩, by norm_num [own, full]⟩
/-- For each KEM the term of the KEM is then at least 2^-84 with a start at each step, and 2^-112 at 2^31 starts. -/
theorem kem_floor (K : MoulinMajority.Kem) {α} (win : Goal (layered (wire full)) α) (B) :
    1 / 2 ^ 84 ≤ RealKem.kemTerm K (wire full) win ((2 ^ 59 - 2 ^ 15) + full.n) (2 ^ 59 - 2 ^ 15) B ∧
    1 / 2 ^ 112 ≤ RealKem.kemTerm K (wire full) win ((2 ^ 59 - 2 ^ 15) + full.n) (2 ^ 31) B := by
  have s : (1 : ℝ) / 2 ^ 256 ≤ RealKem.spread K := (StandardKem.Main.spread_floor K).1
  have f : 0 ≤ K.fail := ENNReal.toReal_nonneg
  have a (b m) : 0 ≤ RealKem.advantage K (wire full) b win m B := abs_nonneg _
  constructor
  all_goals
    simp only [RealKem.kemTerm]
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (a _ _) (a _ _)))
    norm_num [secrets, full] at s ⊢
    nlinarith
/-- A new party reads nothing that it holds: each named public part passes this test. -/
theorem holds_new (W : Wire G) (i : Party G) (d : Desk G) (S key ρ parts name) (h : W.shape parts key.committee ρ = some (bare (.reshare S key ρ), name)) (n : i ∉ S) :
    d.holds i W (.reshare S key ρ) parts = some (0, ⟨fun _ => none, G.members ρ⟩) := by
  unfold Desk.holds
  erw [h]
  simp [keyIn, Task.parties, Task.receivers, n]
/-- One such start on a public part that no honest party had stored ends each goal, whatever follows. -/
theorem void {W : Wire G} (w : Log (layered W)) (l l' i run x) (y : Said G) (notes) (z : Bytes × KeyInfo) (e : w.events = l ++ .step i run x y notes :: l') (hz : y.trusts = some z)
    (no : ∀ j run' x' (y' : Said G) n', Event.step j run' x' y' n' ∈ l' → y'.stored ≠ some z.2) : ¬ Capped w := fun c =>
  let ⟨j, r, x', y', n', m, s, _⟩ := c.2.2 l i run x y notes l' e z hz
  no j r x' y' n' m s
/-- The bytes of a fit plain batch give the order to start at a party that holds the sharing. -/
theorem opens_batch (pk : Party G → Bytes) (cx : ℕ → Bytes) (o : (z : Octet G) → Octet.Ans G z) (S key) (K : ℕ) (name keyed : Bytes) (i l p period seed) (hG : G.Ok) :
    let t : Task G := Task.batch S key ⟨K, 0, 0⟩; let parts := written cx name keyed t
    t.Ok → Injective pk → name.length = 64 → Brief parts → Brief [encode parts] → fixed o (keyHash key) = .pure keyed → l.lookup name = some key →
    fixed o (order pk cx i l (.open p (encode parts) period seed none)) = .pure (.start p t (period + 2 ^ 64 * 2, seed) parts) := by
  intro t parts ok inj hn br br' hk held
  have sh : shape parts key.committee key.committee = some (bare t, name) := reads G t cx name keyed hG ok hn
  have back : decodeParts (encode parts) = some parts := decode_encode _ (encode_short br.1.le br.2)
  have go (s) : fixed o (startOn pk i p parts s (some key) false key.committee key.committee) = .pure (.start p t s parts) := by
    unfold startOn
    rw [if_pos ⟨inj.injOn, fun h => by simp at h, br, br'⟩, sh]
    refine (fixed_bind ..).trans ?_
    rw [hk, PMF.pure_bind]
    exact congrArg PMF.pure (if_pos rfl)
  simp only [order, back, Option.getD_some, Option.none_or]
  erw [held]
  exact go (period + 2 ^ 64 * 2, seed)
theorem exposed_met : ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (key : KeyInfo) (ρ : ℕ) (rid : Dig), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧
    ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧
    ∃ y ∈ (fixed (tableAt g f 0) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => sending T K l)).support, let c := RealKem.plain (asRead y.2)
    ¬ RealKem.Twice K (wire G) (asRead y.2) ∧ ¬ Split y.2 ∧
    (∀ i ∈ G.members key.committee ∪ G.members ρ, ∀ k < 5, ∃ run x y l, .step i run x y l ∈ c.log.events ∧ y.mark = some (.reshare (G.members key.committee) key ρ, rid, k)) ∧
    ∀ i ∈ G.members ρ, ¬ c.log.Corrupt i → ∃ v, RealKem.exposed (wire G) (.modQ i { key with runNo := code rid, committee := ρ } v) c = pure True := by
  obtain ⟨G, T, K, g, f, l, key, ρ, no, rid, ok, sz, -, ev, cd, q, n, u₁, u₂, h⟩ := stores_on_bytes
  obtain ⟨y, hy, b, c, -, -, ran, tw, sp, -, h₂⟩ := h 0
  refine ⟨G, T, K, g, f, l, key, ρ, rid, ok, sz, ev, cd, n, u₁, u₂, y, hy, tw, sp, ran, fun i u nc => ?_⟩
  obtain ⟨r, hr, e⟩ := h₂ i u
  rw [q] at e
  refine ⟨fun c => (r.2.1 c).2, ?_⟩
  simp only [RealKem.exposed, found, pure_bind]
  congr 1
  exact eq_true ⟨⟨nc, r, hr, e, fun _ => rfl⟩, b, c⟩
theorem shape_three {parts : List Bytes} {ρ ρ' : ℕ} {x} (h3 : ((parts.getD 1 []).headD 0).val = 3) (h : shape (G := G) parts ρ ρ' = some x) : ∃ S key, x.1 = .reshare S key ρ' := by
  unfold shape at h
  split at h
  · rename_i version kind K _ listed name more
    have k : kind.val = 3 := h3
    dsimp only at h
    split_ifs at h
    all_goals
      split at h
      all_goals first | omega | (split_ifs at h; cases h; exact ⟨_, _, rfl⟩) | cases h
  · cases h
theorem joined (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) (W : Wire G) (i p parts s) (key : KeyInfo) (d : Desk G) (h3 : ((parts.getD 1 []).headD 0).val = 3) :
    d.step i W (.inr (eval o (startOn pk i p parts s (some key) false key.committee key.committee))) = pure ({}, d) := by
  have c : d.step i W (.inr (.copy p p)) = pure ({}, d) := by
    simp only [Desk.step]; congr 2; split_ifs <;> simp
  unfold startOn
  by_cases q : Set.InjOn pk (G.members key.committee ∪ G.members key.committee : Finset _) ∧ (false → parts.getD 1 [] = [3]) ∧ Brief parts ∧ Brief [encode parts]
  · rw [if_pos q]
    cases e : shape (G := G) parts key.committee key.committee with
    | none => exact c
    | some x =>
      obtain ⟨S, k, u⟩ := shape_three h3 e
      obtain ⟨t, nm⟩ := x
      cases u
      simp only [eval_map]
      split_ifs <;> first | exact c | exact refused W i d p S key s parts
  · rw [if_neg q]; exact c

theorem takes_any (W : Wire G) (i : Party G) (S key ρ) (p s parts name) (o : (x : Wish G) → x.Ans)
    (ok : (Task.reshare S key ρ : Task G).Ok) (hi : i ∈ G.members ρ)
    (sh : W.shape parts key.committee ρ = some (bare (.reshare S key ρ), name))
    (ad : Common.Hop.eval o (admits (.reshare S key ρ) ⟨fun _ => none, G.members ρ⟩ parts) = true) :
    (Common.Hop.eval o (Desk.step i W {} (.inr (.start p (.reshare S key ρ) s parts)))).1.trusts = some (name, key) := by
  have ni : i ∉ S := fun c => by
    have a := (mem_filter.1 (ok.1 c)).2; have b := (mem_filter.1 hi).2
    exact ok.2.2.2.1 (b.symm.trans a)
  have hold : Desk.holds i W ({} : Desk G) (.reshare S key ρ) parts = some (0, ⟨fun _ => none, G.members ρ⟩) := by
    simp [Desk.holds, Task.committee, target, sh, keyIn, Task.parties, ni, Task.receivers]
  simp only [Desk.step, hold]
  rw [if_pos ⟨trivial, ok, by simp [everyone, Task.receivers, hi]⟩]
  simp only [eval_bind, ad, not_true, if_false, eval_pure]
  simp [Task.parties, ni, Task.committee, target, sh, keyIn]
def big : Setup := ⟨256, 2 ^ 67, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, univ.filter (fun j => j.val % 128 < 63), fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 128, fun _ => .c32⟩
theorem big_card : #(big.members 0) = 128 ∧ #(big.members 1) = 128 ∧ #(big.members 0 ∩ big.corrupt) = 63 ∧ #(big.members 1 ∩ big.corrupt) = 63 := by decide +kernel
theorem big_mem {ρ} {j : Party big} (h : j ∈ big.members ρ) : j.val / 128 = ρ := (mem_filter.1 h).2
theorem big_ok : big.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by norm_num)⟩, fun ρ => ⟨fun a ha b hb h => ?_, ?_⟩⟩
  · have := big_mem ha; have := big_mem hb; have h : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1; omega
  by_cases h : ρ = 0 ∨ ρ = 1
  · rcases h with rfl | rfl
    · exact ⟨big_card.2.2.1 ▸ (by decide : 63 ≤ (128 - 1) / 2), .inr ⟨(by decide : 3 ≤ 128), big_card.1 ▸ le_rfl, rfl⟩⟩
    · exact ⟨big_card.2.2.2 ▸ (by decide : 63 ≤ (128 - 1) / 2), .inr ⟨(by decide : 3 ≤ 128), big_card.2.1 ▸ le_rfl, rfl⟩⟩
  · have e : big.members ρ = ∅ := eq_empty_of_forall_notMem fun j hj => by have := big_mem hj; have : j.val < 256 := j.2; omega
    exact ⟨by simp [e], .inl e⟩
theorem big_fits : Fits big (3 * (2 ^ 160 + 2 ^ 64 + 2 ^ 160) + 4 * (2 ^ 59 - 256) + big.n) (2 ^ 59 - 256 + big.n) :=
  ⟨⟨big_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, big]⟩, by norm_num [own, big]⟩
theorem keys_agree (T : Site) (K : MoulinMajority.Kem) (pk cx top) (o : (z : Octet G) → Octet.Ans G z) (i j : Party G) (ne : j ≠ i) (h : Handle G) (b b' : RealKem.Purse G) (s s')
    (u : (b.made.lookup (j, h.from i j)).getD 0 = RealKem.decaps K b'.seed (h.from i j)) (v : (b'.made.lookup (i, h.from j i)).getD 0 = RealKem.decaps K b.seed (h.from j i)) :
    (Common.Hop.eval o (((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b).via (T.oracle pk cx top))).1 =
    (Common.Hop.eval o (((keyOf j s' i (some h)).serve (RealKem.Purse.use K j) b').via (T.oracle pk cx top))).1 := by
  let w (x : More G) : x.Ans := Common.Hop.eval o (T.oracle pk cx top (.inr x))
  have e (i j : Party G) (ne : j ≠ i) (b : RealKem.Purse G) (s) : (Common.Hop.eval o (((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b).via (T.oracle pk cx top))).1 =
      fun k => (w (.half ((b.made.lookup (j, h.from i j)).getD 0) i j h) : Dig) k ^^^ (w (.half (RealKem.decaps K b.seed (h.from j i)) j i h) : Dig) k := by
    rw [eval_via]
    show (fun k => (w (.half (if j = i then RealKem.decaps K b.seed (h.from i j) else (b.made.lookup (j, h.from i j)).getD 0) i j h) : Dig) k ^^^
      (w (.half (if i = i then RealKem.decaps K b.seed (h.from j i) else (b.made.lookup (i, h.from j i)).getD 0) j i h) : Dig) k) = _
    rw [if_neg ne, if_pos rfl]
  rw [e i j ne, e j i ne.symm, u, v]
  funext k
  exact Fin.ext (by simp [Fin.xor_val, Nat.xor_comm])
theorem files : Files := fun G pk cx o i l p k rid count msg report br => by
  have d₄ : decodeParts (encode [rid, count, msg, report]) = some [rid, count, msg, report] := decode_encode _ (encode_short (by simp) br.2)
  have d₃ : decodeParts (encode [rid, count, msg]) = some [rid, count, msg] := decode_encode _ (encode_short (by simp) fun x m => br.2 x (by simp at m ⊢; tauto))
  refine ⟨by simp only [order, d₃, eval_map]; exact if_congr (by simp) rfl rfl, by simp only [order, d₄]; simp, fun u W a => ?_, fun W a foreign => ?_, fun W a S key K x e r c => ?_⟩
  · simp only [Seat.reads, Proc.reads, filed, d₃]
    generalize a.proc.t.afterCommit = z
    rcases z with _ | _ | _ <;> simp only [u, ne_eq, not_true_eq_false, and_false, if_false] <;> split <;> rfl
  · simp only [Seat.reads, Proc.reads, filed, d₄]
    generalize a.proc.t.afterCommit = z at foreign
    rcases z with _ | ⟨S, key, K⟩ | _
    · split <;> rfl
    · simp only [show ¬ ∃ old, report = _ from fun ⟨o, h⟩ => foreign S key K rfl o h, and_false, if_false]
      split <;> rfl
    · split <;> rfl
  simp only [filed, d₄, e]
  exact if_congr ⟨fun u => u.2.2, fun u => ⟨r, c, u⟩⟩ rfl rfl
end MoulinMajority.Sealed.OnBytes.Moves.Making.Limits
