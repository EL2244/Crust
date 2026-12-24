import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.LimitsStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Main
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside
import MoulinHelped.StandardKem.Main
/-! # What the limits cost: the proofs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Limits
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
open MoulinHelped.Sessions (holding types)
open MoulinHelped.Byte
variable {G : Setup}
set_option exponentiation.threshold 2100
/-- If no committee of the set-up has the hash that the task names, an old party reads its own committee as the target. -/
theorem outside : Outside := fun G K pk o i l p task period seed old new h3 out => by
  have e : (univ.filter fun j => Lists pk new (G.committee j)) = ∅ := filter_eq_empty_iff.2 fun j _ => out j
  simp only [order, h3, e, Option.none_or]
  exact three_refused h3 fun _ _ _ _ ne => (ne rfl).elim

/-- A committee with T = 128 and 63 corrupt members, and one with T = 2, three members and one corrupt member. -/
def mixed : Setup := ⟨131, 2 ^ 70, 1, 2 ^ 64, 1, 2 ^ 64, {j | j.val < 63 ∨ j.val = 128}, fun j => if j.val < 128 then 0 else 1,
  fun j => if j.val < 128 then j.val + 1 else j.val - 127, fun ρ => if ρ = 0 then 128 else 2, fun _ => .c32, fun ρ => if ρ = 0 then 63 else 1⟩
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
/-- The move from T = 128 to T = 2 is a fit task. -/
theorem move_ok (key : KeyInfo) (h : key.committee = 0) : (Task.reshare (G := mixed) (mixed.members 0) key 1).Ok := by
  obtain ⟨a, b, c, r, t⟩ := key; cases h
  exact ⟨Subset.rfl, (by decide +kernel : (mixed.members 0).Nonempty), (by decide +kernel : mixed.threshold 0 ≤ #(mixed.members 0)), one_ne_zero, rfl, (by decide +kernel : (mixed.members 1).Nonempty)⟩
def pairOfTwo : Finset (Party mixed) := {⟨128, by decide⟩, ⟨129, by decide⟩}
/-- After one honest member of the small committee has stored, one approval excuses a message under the key of the large one. -/
theorem one_excuses (W : Wire mixed) (w : Log (layered W)) (key : KeyInfo) (no : ℕ) (msg : Bytes) (ts : List ℕ) :
    let key' : KeyInfo := { key with runNo := no, committee := 1 }
    Stored w key' → w.Approved ⟨129, by decide⟩ ⟨holding mixed Unit (formOf W).level [key'] key', pairOfTwo, msg, .attempts ts⟩ → Excused w key msg := by
  intro key' st a
  refine ⟨key', pairOfTwo, ts, st, rfl, rfl, rfl, (by decide +kernel : pairOfTwo ⊆ mixed.members 1), (by decide +kernel : #pairOfTwo = mixed.threshold 1), fun j hj => ?_⟩
  have : j = ⟨129, by decide⟩ := by revert j; decide +kernel
  exact this ▸ a
/-- 256 committees of 128 members. -/
def full : Setup := ⟨2 ^ 15, 2 ^ 67, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, ∅, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem full_mem {ρ} {j : Party full} : j ∈ full.members ρ ↔ j.val / 128 = ρ := ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
theorem full_ok : full.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by norm_num)⟩, fun ρ => ⟨fun a ha b hb h => ?_, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  · have := full_mem.1 ha; have := full_mem.1 hb; have h : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1; omega
  by_cases h : ρ < 256
  · refine .inr ⟨⟨le_rfl, (by decide : 1 < 3)⟩, (show 2 < _ from ?_), rfl⟩
    have b (k : ℕ) (hk : k < 3) : 128 * ρ + k < full.n := by show _ < 2 ^ 15; omega
    refine two_lt_card_iff.2 ⟨⟨_, b 0 (by omega)⟩, ⟨_, b 1 (by omega)⟩, ⟨_, b 2 (by omega)⟩, full_mem.2 (by show (128 * ρ + 0) / 128 = ρ; omega),
      full_mem.2 (by show (128 * ρ + 1) / 128 = ρ; omega), full_mem.2 (by show (128 * ρ + 2) / 128 = ρ; omega), ?_, ?_, ?_⟩ <;>
    exact fun e => by have := congrArg Fin.val e; simp at this
  · exact .inl (eq_empty_of_forall_notMem fun j hj => by have := full_mem.1 hj; have : j.val < 2 ^ 15 := j.2; omega)
theorem full_codes : (⟨.ofNat 256⟩ : Site).Codes full :=
  fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => by
    have := full_mem.1 hi; have := full_mem.1 hj; have : i.val < 2 ^ 15 := i.2; have : j.val < 2 ^ 15 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
theorem full_fits : Fits full (4 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 5 * (2 ^ 59 - 2 ^ 15)) ((2 ^ 59 - 2 ^ 15) + full.n) :=
  ⟨⟨full_ok, by norm_num [full], by norm_num [full], by norm_num [full]⟩, ⟨by norm_num [full], by norm_num [full], by norm_num [full], by norm_num [moves, full]⟩, by norm_num [own, full]⟩
/-- For each KEM the term of the KEM is then at least 2^-84 with a start at each step, and 2^-112 at 2^31 starts. -/
theorem kem_floor (K : MoulinHelped.Kem) {α} (win : Goal (layered (wire K full)) α) (B) :
    1 / 2 ^ 84 ≤ RealKem.kemTerm K (wire K full) win ((2 ^ 59 - 2 ^ 15) + full.n) (2 ^ 59 - 2 ^ 15) B ∧
    1 / 2 ^ 112 ≤ RealKem.kemTerm K (wire K full) win ((2 ^ 59 - 2 ^ 15) + full.n) (2 ^ 31) B := by
  have s : (1 : ℝ) / 2 ^ 256 ≤ RealKem.spread K := (StandardKem.Main.spread_floor K).1
  have f : 0 ≤ K.fail := ENNReal.toReal_nonneg
  have a (b m) : 0 ≤ RealKem.advantage K (wire K full) b win m B := abs_nonneg _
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
theorem opens_batch : OpensBatch := by
  intro G K pk o S key n Z name keyed y old new i l p period seed hG t parts ok tk hn br br' hk held
  have sh : shape parts key.committee key.committee = some (bare t, name) := reads G t _ name keyed hG ok hn
  have back : decodeParts (encode parts) = some parts := decode_encode _ (encode_short br.1.le br.2)
  have go (s) : eval o (startOn pk K i p parts s (some key) false key.committee key.committee (y, y)) = .start p t s parts (y, y) := by
    unfold startOn
    rw [eval_bind, eval_bind]
    dsimp only
    rw [if_pos ⟨rfl, fun h => by simp at h, br, br'⟩, sh]
    refine (eval_map ..).trans ?_
    rw [hk]
    exact if_pos ⟨rfl, tk⟩
  simp only [order, back, Option.getD_some, Option.none_or]
  erw [held]
  exact go (period + 2 ^ 64 * 2, seed)
theorem exposed_met : Exposed := by
  obtain ⟨G, T, K, g, f, l, key, ρ, no, rid, -, j, ok, sz, -, ev, cd, -, -, three, hj, bad, -, -, -, h⟩ := moves_beside_chosen_key
  obtain ⟨y, hy, b, c, -, -, ran, tw, sp, -, h₂, n₁, n₂⟩ := h 0
  have out {i} {s : Finset (Party G)} (u : i ∈ s \ G.corrupt) : i ≠ j := fun e => (mem_sdiff.1 u).2 (by rw [bad, e]; exact mem_singleton_self j)
  refine ⟨G, T, K, g, f, l, key, ρ, no, rid, ok, sz, ev, cd, y, hy, tw, sp, ran, n₁, ⟨j, mem_inter.2 ⟨hj, bad ▸ mem_singleton_self j⟩⟩, ?_, fun i u => n₂ i (out u), fun i u nc => ?_⟩
  · rw [bad, sdiff_singleton_eq_erase, ← card_pos, card_erase_of_mem hj, three]; decide
  obtain ⟨r, hr, e⟩ := h₂ i (mem_erase.2 ⟨out u, (mem_sdiff.1 u).1⟩)
  refine ⟨fun c => (r.2.1 c).2, ?_⟩
  simp only [RealKem.exposed, found, pure_bind]
  congr 1
  exact eq_true ⟨⟨nc, r, hr, e, fun _ => rfl⟩, b, c⟩
theorem takes_any (W : Wire G) (i : Party G) (S key ρ) (p s parts about name) (o : (x : Wish G) → x.Ans)
    (ok : (Task.reshare S key ρ : Task G).Ok) (hi : i ∈ G.members ρ)
    (sh : W.shape parts key.committee ρ = some (bare (.reshare S key ρ), name))
    (ad : Common.Hop.eval o (admits (.reshare S key ρ) about parts) = true) :
    (Common.Hop.eval o (Desk.step i W {} (.inr (.start p (.reshare S key ρ) s parts about)))).1.trusts = some (name, key) := by
  have ni : i ∉ S := fun c => by
    have a := (mem_filter.1 (ok.1 c)).2; have b := (mem_filter.1 hi).2
    exact ok.2.2.2.1 (b.symm.trans a)
  have hold : Desk.holds i W ({} : Desk G) (.reshare S key ρ) parts = some (0, ⟨fun _ => none, G.members ρ⟩) := by
    simp [Desk.holds, Task.committee, target, sh, keyIn, Task.parties, ni, Task.receivers]
  simp only [Desk.step, hold]
  rw [if_pos ⟨trivial, ok, by simp [everyone, Task.receivers, hi]⟩]
  simp only [eval_bind, ad, not_true, if_false, eval_pure]
  simp [Task.parties, ni, Task.committee, target, sh, keyIn]
def big : Setup := ⟨256, 2 ^ 67, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, univ.filter (fun j => j.val % 128 < 63), fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 128, fun _ => .c32, fun _ => 63⟩
theorem big_card : #(big.members 0) = 128 ∧ #(big.members 1) = 128 ∧ #(big.members 0 ∩ big.corrupt) = 63 ∧ #(big.members 1 ∩ big.corrupt) = 63 := by decide +kernel
theorem big_mem {ρ} {j : Party big} (h : j ∈ big.members ρ) : j.val / 128 = ρ := (mem_filter.1 h).2
theorem big_ok : big.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by norm_num)⟩, fun ρ => ⟨fun a ha b hb h => ?_, ?_⟩⟩
  · have := big_mem ha; have := big_mem hb; have h : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1; omega
  by_cases h : ρ = 0 ∨ ρ = 1
  · rcases h with rfl | rfl
    · exact ⟨big_card.2.2.1 ▸ le_rfl, .inr ⟨⟨(by decide : 1 ≤ 63), (by decide : 63 < 128)⟩, big_card.1 ▸ (by decide : max 128 127 ≤ 128), rfl⟩⟩
    · exact ⟨big_card.2.2.2 ▸ le_rfl, .inr ⟨⟨(by decide : 1 ≤ 63), (by decide : 63 < 128)⟩, big_card.2.1 ▸ (by decide : max 128 127 ≤ 128), rfl⟩⟩
  · have e : big.members ρ = ∅ := eq_empty_of_forall_notMem fun j hj => by have := big_mem hj; have : j.val < 256 := j.2; omega
    exact ⟨by simp [e], .inl e⟩
theorem big_fits : Fits big (4 * (2 ^ 160 + 2 ^ 64 + 2 ^ 160) + 5 * (2 ^ 59 - 256)) (2 ^ 59 - 256 + big.n) :=
  ⟨⟨big_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, big]⟩, by norm_num [own, big]⟩
theorem keys_agree (K : MoulinHelped.Kem) (pk top) (o : (z : Octet G) → Octet.Ans G z) (i j : Party G) (ne : j ≠ i) (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) (h : Handle G) (b b' : RealKem.Purse G) (s s')
    (u : (b.made.lookup (j, h.from i j)).getD 0 = RealKem.decaps K b'.seed (h.from i j)) (v : (b'.made.lookup (i, h.from j i)).getD 0 = RealKem.decaps K b.seed (h.from j i)) :
    (Common.Hop.eval o (((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b).via (oracle pk top))).1 =
    (Common.Hop.eval o (((keyOf j s' i (some h)).serve (RealKem.Purse.use K j) b').via (oracle pk top))).1 := by
  let w (x : More G) : x.Ans := Common.Hop.eval o (oracle pk top (.inr x))
  have e (i j : Party G) (ne : j ≠ i) (hj : j ∉ G.corrupt) (b : RealKem.Purse G) (s) : (Common.Hop.eval o (((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b).via (oracle pk top))).1 =
      fun k => (w (.half ((b.made.lookup (j, h.from i j)).getD 0) i j h) : Dig) k ^^^ (w (.half (RealKem.decaps K b.seed (h.from j i)) j i h) : Dig) k := by
    rw [eval_via, keyOf, if_neg hj]
    show (fun k => (w (.half (if j = i then RealKem.decaps K b.seed (h.from i j) else (b.made.lookup (j, h.from i j)).getD 0) i j h) : Dig) k ^^^
      (w (.half (if i = i then RealKem.decaps K b.seed (h.from j i) else (b.made.lookup (i, h.from j i)).getD 0) j i h) : Dig) k) = _
    rw [if_neg ne, if_pos rfl]
  rw [e i j ne hj, e j i ne.symm hi, u, v]
  funext k
  exact Fin.ext (by simp [Fin.xor_val, Nat.xor_comm])
theorem files : Files := fun G pk cx o i l p k rid numbers msg report kind br => by
  have d₄ : decodeParts (encode [rid, numbers, msg, kind]) = some [rid, numbers, msg, kind] := decode_encode _ (encode_short (by simp) fun x m => br.2 x (by simp at m ⊢; tauto))
  have d₃ : decodeParts (encode [numbers, msg, report]) = some [numbers, msg, report] := decode_encode _ (encode_short (by simp) fun x m => br.2 x (by simp at m ⊢; tauto))
  refine ⟨by simp only [order, eval_map]; rfl, by simp only [order, d₃]; simp, fun u W a => ?_, fun W a foreign => ?_, fun W a S key K x e => by simp only [filed, d₃, e]⟩
  · simp only [Seat.reads, Proc.reads, filed, d₄]
    generalize a.proc.t.afterCommit = z
    rcases z with _ | _ | _ <;> rcases kind with _ | ⟨_, _ | _⟩ <;> simp only [u, ne_eq, not_true_eq_false, and_false, if_false] <;> split <;> rfl
  · simp only [Seat.reads, Proc.reads, filed, d₃]
    generalize a.proc.t.afterCommit = z at foreign
    rcases z with _ | ⟨S, key, K⟩ | _
    · split <;> rfl
    · simp only [show ¬ ∃ old, report = _ from fun ⟨o, h⟩ => foreign S key K rfl o h, if_false]
      split <;> rfl
    · split <;> rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Limits
