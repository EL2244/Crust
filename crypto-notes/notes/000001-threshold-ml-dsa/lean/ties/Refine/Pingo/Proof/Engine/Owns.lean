import Refine.Pingo.Proof.Engine.Owns.Lists
/-! # The map to the setting of the design's game -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (att)
open Engine (entry)
open Engine.Setting (last keep reply coins replies points batch claim weight element term termOf padOf message toward blinded delta send
  shownCoins advance IsLevel group pair)
namespace Ow
variable {Γ : Family} {R : Rig Γ} (le : Γ.row.active ≤ Γ.row.T) {P : Pingo.Layout Γ} {L : R.G.Lay}

def upHom (R : Rig Γ) (le) (P : Pingo.Layout Γ) : R.G.Msg →+ (R.arith le).Msg where
  toFun := R.msgUp le P
  map_zero' := Prod.ext (funext fun _ => funext fun _ => ite_self _) rfl
  map_add' a b := Prod.ext (funext fun p => funext fun x => by
    simp only [Rig.msgUp, Prod.fst_add, Pi.add_apply]; split_ifs <;> simp) rfl
def seenUp (L : R.G.Lay) (s : R.G.Seen) : (R.arith le).own.Seen := s.map fun x => (R.msgUp le P x.1, R.coinsUp le P L x.2)
theorem seen_up (v : R.G.View) : (R.viewUp le P L v).seen = seenUp le (P := P) L v.seen := by
  simp only [Engine.Setting.View.seen, Rig.viewUp, seenUp, List.map_map, Function.comp_def]
theorem len_up (v : R.G.View) : (R.viewUp le P L v).len = v.len := List.length_map ..
theorem now_up (v : R.G.View) : (R.viewUp le P L v).now = v.now := by
  unfold Engine.Setting.View.now
  rw [len_up]
  cases v.len with
  | zero => rfl
  | succ r => simp only [Engine.Setting.View.digest, Rig.viewUp, List.getElem?_map, Option.map_map, Function.comp_def]
theorem reply_up (s : R.G.Seen) (r) : reply (seenUp le (P := P) L s) r = R.msgUp le P (reply s r) := by
  simp only [reply, seenUp, List.getElem?_map]
  cases s[r - 1]? with
  | none => exact (upHom R le P).map_zero.symm
  | some _ => rfl
theorem coins_up (s : R.G.Seen) (r) : coins (seenUp le (P := P) L s) r = R.coinsUp le P L (coins s r) := by
  simp only [coins, seenUp, List.getElem?_map]
  cases s[r - 1]? with
  | none => funext x; rcases x with _ | ⟨_, _⟩ <;> rfl
  | some _ => rfl
theorem replies_up (s : R.G.Seen) {a} (h : In P a) : replies (seenUp le (P := P) L s) a = replies s (att P a) := funext fun p => by
  rw [replies, reply_up]; exact if_pos h
theorem weight_up (s : R.G.Seen) (p a) : weight (G := (R.arith le).own) ((R.arith le).lay P) (seenUp le (P := P) L s) p a = weight L s p (att P a) := by
  rw [weight, coins_up]; rfl

theorem entry_entry {β : Type} [Zero β] {a : ℕ} (b : ℕ) (f : Fin a → β) (i : ℕ) (h : a ≤ b) : entry (fun k : Fin b => entry f k.val) i = entry f i := by
  by_cases q : i < b
  · exact dif_pos q
  · rw [entry, dif_neg q, entry, dif_neg (show ¬ i < a by omega)]
theorem level_up (t : R.G.Table) (g A) : ((R.tableUp le P t).draw g A).level = fun k => entry (t.draw g A).level k.val := by
  unfold Rig.tableUp; dsimp only
theorem triple_ext {F : Type} {x y : Triple F} (h1 : x.X = y.X) (h2 : x.Y = y.Y) (h3 : x.Z = y.Z) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; rfl
theorem batch_at {G : Engine.Setting} {L : G.Lay} (v : G.Seen) (I : G.Inputs) {l} (e : Engine.Setting.pairs L = l) :
    (∀ i, (batch L v I).X i = l[i]?.elim (if i = l.length then I.last else 0) fun y =>
      weight L v y.1.1 y.2 * G.circ.wire (I.x y.2) (I.μ y.2) (replies v y.2) y.1.2.1) ∧
    (∀ i, (batch L v I).Y i = l[i]?.elim 0 fun y => G.circ.wire (I.x y.2) (I.μ y.2) (replies v y.2) y.1.2.2) ∧
    (batch L v I).Z = ∑ p, ∑ a ∈ L.atts.toFinset, weight L v p a *
      (G.circ.linear (I.x a) (I.μ a) (replies v a) p + G.circ.mask (I.μ a) p + up G.F (replies v a p)) := by
  subst e
  refine ⟨fun i => ?_, fun i => ?_, rfl⟩ <;> simp only [Engine.Setting.batch] <;> cases (Engine.Setting.pairs L)[i]? <;> rfl
/-- The inputs of the two settings agree on the pool. -/
structure Same (P : Pingo.Layout Γ) (L : R.G.Lay) (J : (R.arith le).own.Inputs) (I : R.G.Inputs) : Prop where
  x : ∀ a, In P a → J.x a = I.x (att P a)
  μ : ∀ a, J.μ a = I.μ (att P a)
  level : ∀ i m, i ≤ Engine.levels (Engine.Setting.count L) → J.level i m = I.level i m
  last : J.last = I.last
variable (c : Cx R P L)
include c
theorem Cx.S : ((R.arith le).lay P).S = L.S := (c.lays.1.trans c.set).symm
theorem Cx.group (U) : group (G := (R.arith le).own) ((R.arith le).lay P) U = group L U := by unfold Engine.Setting.group; rw [c.S]
theorem Cx.pair (j l) : pair (G := (R.arith le).own) ((R.arith le).lay P) j l = pair L j l := by unfold Engine.Setting.pair; rw [c.S]
theorem Cx.same (j t pid) : Same le P L (points (G := (R.arith le).own) ((R.arith le).lay P) j (R.tableUp le P t) pid) (points L j t pid) := by
  refine ⟨fun a h => funext fun i => ?_, fun a => funext fun p => ?_, fun i m h => ?_, ?_⟩
  · rcases i with i | ⟨s, l⟩
    · simp only [points, Engine.Setting.inputs, c.group]; rfl
    · have e : ((R.arith le).lay P).act a s = L.act (att P a) s := by
        rw [c.lays.2.2 _ (c.mem h), c.size, (c.div h).1]; rfl
      simp only [points, Engine.Setting.inputs, c.group, e]; rfl
  · simp only [points, Engine.Setting.inputs, c.group]; rfl
  · have t1 := (c.tops (le := le)).1; have t2 := (c.tops (le := le)).2
    simp only [points, Engine.Setting.inputs, c.group]
    refine congrArg (R.π.point · j) (funext fun U => congrArg (entry · (m - 1)) ?_)
    rw [level_up]
    generalize (t.draw pid (Engine.Setting.group L U)).level = f
    revert f t2
    generalize R.G.top = a, (R.arith le).own.top = b
    exact fun t2 f => entry_entry b f (i - 1) t2
  · simp only [points, Engine.Setting.inputs, c.group]; rfl
variable {J I} (h : Same le P L J I) (s : R.G.Seen)
include h
theorem Cx.batch : batch (G := (R.arith le).own) ((R.arith le).lay P) (seenUp le (P := P) L s) J = batch L s I := by
  obtain ⟨l, hl⟩ : ∃ l, Engine.Setting.pairs (G := (R.arith le).own) ((R.arith le).lay P) = l := ⟨_, rfl⟩
  have m (i : ℕ) (y : _ × (R.arith le).own.Att) (e : l[i]? = some y) : In P y.2 := by
    rw [← hl] at e
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    exact (mem_iff a).1 ha
  obtain ⟨x, y, z⟩ := batch_at (seenUp le (P := P) L s) J hl
  obtain ⟨x', y', z'⟩ := batch_at s I ((c.pairs_eq (le := le)).trans (congrArg _ hl))
  refine triple_ext (funext fun i => (x i).trans (.trans ?_ (x' i).symm)) (funext fun i => (y i).trans (.trans ?_ (y' i).symm))
    (z.trans (.trans ?_ z'.symm))
  · rw [List.getElem?_map, List.length_map]
    rcases e : l[i]? with _ | ⟨q, a⟩
    · simp only [Option.map_none, Option.elim_none, h.last]
    · simp only [Option.map_some, Option.elim_some, weight_up, h.x a (m i _ e), h.μ, replies_up le s (m i _ e)]
  · rw [List.getElem?_map]
    rcases e : l[i]? with _ | ⟨q, a⟩
    · rfl
    · simp only [Option.map_some, Option.elim_some, h.x a (m i _ e), h.μ, replies_up le s (m i _ e)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    refine (@List.sum_toFinset _ _ (_) _ _ _ ((R.arith le).lay P).nodup).trans (Eq.trans ?_ (@List.sum_toFinset _ _ (_) _ _ _ L.nodup).symm)
    rw [← c.atts (le := le), List.map_map]
    refine congrArg _ (List.map_congr_left fun a ha => ?_)
    have q := (mem_iff a).1 ha
    simp only [Function.comp, weight_up, h.x a q, h.μ, replies_up le s q]
theorem Cx.claim (i) (hi : i ≤ Engine.levels (Engine.Setting.count L)) :
    claim (G := (R.arith le).own) ((R.arith le).lay P) (seenUp le (P := P) L s) J i = claim L s I i := by
  induction i with
  | zero => exact c.batch le h s
  | succ i ih => simp only [Engine.Setting.claim, ih (by omega), c.count, reply_up, coins_up, h.level _ _ hi]; rfl
omit h
theorem Cx.level (r) : IsLevel (G := (R.arith le).own) ((R.arith le).lay P) r ↔ IsLevel L r := by unfold Engine.Setting.IsLevel; rw [c.last]
theorem Cx.keep (r) (y : (R.arith le).Msg) (m : R.G.Msg) (h1 : ∀ p a, In P a → y.1 p a = m.1 p (att P a)) (h2 : y.2 = m.2) :
    keep (G := (R.arith le).own) ((R.arith le).lay P) r y = R.msgUp le P (keep L r m) := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_)
  · simp only [Engine.Setting.keep, Rig.msgUp]
    by_cases q : In P a
    · rw [if_pos (show a.1 < P.blocks ∧ a.2 < P.size from q), h1 p a q]
      by_cases e : (Rig.circuit Γ).round p = r
      · rw [if_pos ⟨e, (mem_iff a).2 q⟩, if_pos ⟨e, c.mem q⟩]
      · rw [if_neg fun x => e x.1, if_neg fun x => e x.1]
    · rw [if_neg (show ¬ (a.1 < P.blocks ∧ a.2 < P.size) from q), if_neg fun x => q ((mem_iff a).1 x.2)]
  · simp only [Engine.Setting.keep, Rig.msgUp, c.level, c.count, c.last, h2]
theorem Cx.keep_up (r) (m : R.G.Msg) : Engine.Setting.keep (G := (R.arith le).own) ((R.arith le).lay P) r (R.msgUp le P m) = R.msgUp le P (Engine.Setting.keep L r m) :=
  c.keep le r _ m (fun _ _ q => if_pos q) rfl
theorem Cx.message (v : R.G.View) (hv : v.len < Engine.Setting.last L) (t j) :
    message (G := (R.arith le).own) ((R.arith le).lay P) (R.viewUp le P L v) (R.tableUp le P t) j = R.msgUp le P (message L v t j) := by
  have h := c.same le j t v.pid
  have t1 := (c.tops (le := le)).1; have t2 := (c.tops (le := le)).2
  have ll : Engine.Setting.last L = R.G.circ.depth + Engine.levels (Engine.Setting.count L) + 1 := rfl
  unfold Engine.Setting.message
  refine Eq.trans ?_ ((upHom R le P).map_add ..).symm
  rw [map_sum]
  congr 1
  · unfold termOf term
    rw [len_up, seen_up]
    refine c.keep le _ _ _ (fun p a q => ?_) (funext fun k => ?_)
    · exact congrArg (fun u => R.τ.bit (R.π.weight j * u)) (by rw [replies_up le _ q]; exact congrArg₂ (fun x y => (Rig.circuit Γ).opened x y _ p) (h.x a q) (h.μ a))
    · refine congrArg (R.π.weight j * ·) ?_
      unfold Engine.Setting.element
      rw [c.last, c.count]
      by_cases e : v.len + 1 = Engine.Setting.last L
      · rw [if_pos e, if_pos e]; exact congrArg (·.X 0) (c.claim le h _ _ le_rfl)
      · rw [if_neg e, if_neg e]
        exact congrArg₂ (· + ·) (congrArg (fun u => Triple.psi R.τ.byte _ _ u _) (c.claim le h _ _ (by show v.len + 1 - R.G.circ.depth - 1 ≤ _; omega)))
          (h.level _ _ (by show v.len + 1 - R.G.circ.depth ≤ _; omega))
  · refine Finset.sum_congr rfl fun l _ => ?_
    unfold padOf
    rw [len_up, now_up, c.pair, entry, dif_pos (show v.len + 1 < R.G.circ.depth + (R.arith le).own.top + 2 by omega)]
    exact c.keep_up le _ _
theorem Cx.toward (v : R.G.View) (t w j) :
    toward (G := (R.arith le).own) ((R.arith le).lay P) (R.viewUp le P L v) (R.tableUp le P t) w j = toward L v t w j := by
  unfold Engine.Setting.toward blinded delta
  rw [seen_up, now_up, c.count, c.last, reply_up, coins_up, show (R.viewUp le P L v).pid = v.pid from rfl, c.claim le (c.same le j t v.pid) _ _ le_rfl]
  simp only [c.group, c.pair]; rfl
theorem Cx.down (r) (m : R.G.Msg) : Engine.Setting.keep L r (R.msgDown le P (R.msgUp le P m)) = Engine.Setting.keep L r m := by
  refine Prod.ext (funext fun p => funext fun n => ?_) rfl
  simp only [Engine.Setting.keep]
  split_ifs with q
  · obtain ⟨a, ha, rfl⟩ := c.onto q.2
    have e : ((Fin.ofNat _ ((att P a).val / P.size.val), Fin.ofNat _ ((att P a).val % P.size.val)) : Serial × Serial) = a := by
      rw [(c.div ha).1, (c.div ha).2]; exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt a.1.2)) (Fin.ext (Nat.mod_eq_of_lt a.2.2))
    show (R.msgUp le P m).1 p (_, _) = _
    rw [e]; exact if_pos ha
  · rfl
end Ow
open Ow

theorem owns : Owns := by
  rintro Γ R le P L ⟨hr, hS, hb, hs, hl, h0⟩ κ M j
  have c : Cx R P L := ⟨hr, hS, hb, hs, hl, h0⟩
  have pos : 0 < L.atts.length := by rw [c.len, ← hb, ← hs]; exact h0
  have one := (engineApart Γ R L hr hl pos).2.2.2.2.2.1
  have kk (r) (m : R.G.Msg) : keep L r (keep L r m) = keep L r m := by
    refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_) <;> simp only [keep] <;> split_ifs <;> rfl
  /- The bytes of a message depend on its kept part alone. -/
  have enc (r) (r1 : 1 ≤ r) (r2 : r ≤ last L) (e m) (hm : m ∈ R.G.read L r e) (y) (hy : keep L r y = keep L r m) : R.encode L.atts.length r y = e := by
    have cnt : Engine.Setting.count L = Rig.batch Γ L.atts.length := by
      rw [Engine.Setting.count, Engine.Setting.pairs, flat_length _ _ L.atts.length fun _ => List.length_map ..]; rfl
    have ll : last L = 25 + Engine.levels (Rig.batch Γ L.atts.length) + 1 := by rw [last, cnt]; rfl
    have key (y : R.G.Msg) : R.encode L.atts.length r (keep L r y) = R.encode L.atts.length r y := by
      unfold Rig.encode
      split_ifs with h
      · refine congrArg _ (List.flatMap_congr fun p hp => List.map_congr_left fun k hk => congrArg _ (if_pos ⟨of_decide_eq_true (List.mem_filter.1 hp).2, ?_⟩))
        have e : R.K.blocks * R.K.size = L.atts.length := by rw [c.len, hb, hs]
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hl.2.1 ▸ e ▸ hk : k ∈ L.atts.map (·.val))
        rwa [show Fin.ofNat (2 ^ 16) a.val = a from Fin.ext (Nat.mod_eq_of_lt a.2)]
      · refine List.flatMap_congr fun k hk => congrArg _ ?_
        rw [List.mem_range, Rig.width, if_neg h] at hk
        unfold entry
        split_ifs with q
        · refine if_pos ?_
          split_ifs at hk with u
          · rw [Nat.mul_div_cancel_left _ (by norm_num), Rig.shown, ← cnt] at hk
            exact .inl ⟨⟨by show 25 < r; omega, by omega⟩, hk⟩
          · exact .inr ⟨by omega, Fin.ext (by show k = 0; omega)⟩
        · rfl
    rw [← key y, hy, key m]; exact (one r r1 r2).1 e m hm
  refine ⟨⟨?_, ?_, fun a ha b hb e => byte_inj R.τ (ha.trans (by norm_num)) (hb.trans (by norm_num)) e⟩, c.last, fun v t => ⟨?_, fun w => c.toward le v t w j, ?_⟩,
    fun v e hv m hm => ?_, fun r r1 r2 => ⟨fun y hy => ?_, fun e m hm => enc r r1 r2 e m hm _ ((c.down le r _).trans (kk _ _))⟩⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_univ, ← Nat.card_congr R.τ.basis.equiv]
    exact (Nat.card_congr (Fin.equivSubtype (n := 2 ^ 256)).symm).trans (Nat.card_fin _)
  · show R.τ.bit 1 = 1
    rw [← byte_one, bit_byte]; rfl
  · unfold send
    rw [len_up, c.last]
    split_ifs with q
    · exact congrArg _ (c.message le v q t j)
    · exact congrArg _ (funext fun w => by rw [c.toward])
  · rw [← c.atts (le := le), List.map_map, seen_up]
    exact List.map_congr_left fun a ha => by simp only [Function.comp, shownCoins, replies_up le _ ((mem_iff a).1 ha)]
  · have rd : κ.own.read M ((R.viewUp le P L v).len + 1) (R.msgUp le P (keep L (v.len + 1) m)) = some (R.msgUp le P (keep L (v.len + 1) m)) := by
      rw [len_up]; exact if_pos ((c.keep_up le _ _).trans (congrArg _ (kk _ _)))
    have e1 := enc _ (by omega) hv e m hm _ ((c.down le (v.len + 1) (keep L (v.len + 1) m)).trans (kk _ _))
    unfold advance
    rw [rd, show R.G.read L (v.len + 1) e = some m from hm, len_up, now_up]
    refine Eq.trans ?_ (PMF.pure_map ..).symm
    refine congrArg PMF.pure ?_
    have ch : R.chainUp le P L (.chain (v.len + 1) v.now (R.msgUp le P (keep L (v.len + 1) m))) =
        ((R.chain (.chain (v.len + 1) v.now e)).1, R.coinsUp le P L (R.chain (.chain (v.len + 1) v.now e)).2) := by rw [← e1]; rfl
    rw [ch, c.keep_up, kk]
    by_cases q : IsLevel L (v.len + 1) ∧ Engine.IsNode R.G.node ((R.chain (.chain (v.len + 1) v.now e)).2 R.G.first)
    · rw [if_pos q]; exact if_pos ⟨(c.level le _).2 q.1, q.2⟩
    · rw [if_neg q]
      refine (if_neg fun x => q ⟨(c.level le _).1 x.1, x.2⟩).trans ?_
      simp only [Option.map_some, Rig.viewUp, Engine.Setting.View.snoc, List.map_append, List.map_cons, List.map_nil]
  · obtain ⟨m, hm, e⟩ := (one r r1 r2).2 (R.msgDown le P y)
    refine ⟨_, m, hm, ?_⟩
    rw [e]
    refine (c.keep le r y (R.msgDown le P y) (fun p a ha => ?_) rfl).symm.trans hy
    simp only [Rig.msgDown, (c.div ha).1, (c.div ha).2]
    exact congrArg _ (Prod.ext (Fin.ext (Nat.mod_eq_of_lt a.1.2).symm) (Fin.ext (Nat.mod_eq_of_lt a.2.2).symm))

end Refine.Pingo.Eng
