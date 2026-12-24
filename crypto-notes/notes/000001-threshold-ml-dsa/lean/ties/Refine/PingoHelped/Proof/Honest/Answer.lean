import Refine.PingoHelped.Proof.Honest.Base
import Refine.Pingo.Proof.Reloads
/-! # Masks and locks cancel -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

namespace Ho
variable {β δ ι : Type}

theorem filter_flat (l : List ι) (Q : ι → Prop) [DecidablePred Q] (f : ι → Bytes) : (l.filter (Q ·)).flatMap f = l.flatMap fun a => if Q a then f a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : Q a <;> simp [h, ih]
theorem eats_list [Inhabited β] {p : P β} (l : List β) (enc : β → Bytes) (h : ∀ x ∈ l, Eats p (enc x) x) {n} (hn : l.length = n) :
    Eats (many n p) (l.flatMap enc) l := by
  subst hn
  have e : (range l.length).map (l[·]!) = l := List.ext_getElem (by simp) fun i h1 h2 => by simp [h2]
  have := Eats.mapM (f := fun _ => p) (range l.length) (fun i => enc l[i]!) (l[·]!) fun i hi => h _ (by
    rw [getElem!_pos l i (List.mem_range.1 hi)]; exact List.getElem_mem _)
  rwa [← List.flatMap_map (f := (l[·]!)) (g := enc), e] at this
theorem each_at {f : ι → P β} (l : List ι) (v : ι → β) (h : ∀ i, (f i []).run = some (.ok (v i, []))) :
    (l.mapM f []).run = some (.ok (l.map v, [])) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, run_bind, h]; show ((l.mapM f >>= fun x => pure (v a :: x)) []).run = _; rw [run_bind, ih]; rfl
theorem then_at {p : P β} {f : β → P δ} {v w} (h : (p []).run = some (.ok (v, []))) (h' : Ends (f v) [] w) : Ends (p >>= f) [] w := by
  obtain ⟨s, e⟩ := h'
  exact ⟨s, by rw [run_bind, h]; exact e⟩
theorem kept : ((finRange Γ.row.active).filter fun a : Slot Γ => Keeps a) = (finRange _).take (Γ.row.f + 1) := by
  rw [← List.take_append_drop (Γ.row.f + 1) (finRange Γ.row.active), List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
    List.append_nil, List.take_append_drop]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    simp [Keeps]; omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    simp at hi
    simp [Keeps]; omega
theorem map_fin {n : ℕ} (f : Fin n → β) : (finRange n).map f = ofFn f := (List.ofFn_eq_map).symm
theorem blocking_at {f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)} {x : Pool} {tr r b m y} (hb : b < 2 ^ 16) (hx : b < x.blocks.length)
    (h : Ends (f x tr r b x.blocks[b]!) m y) : blocking f (two b ++ m) (.ready x tr r) = some (.ok y.1, .ready { x with blocks := x.blocks.set b y.2 } tr r) := by
  obtain ⟨s, e⟩ := h
  have n : number ((two b ++ m).take 2) = b := by rw [List.take_left' (two_length b), two, number_le, Nat.mod_eq_of_lt (by omega)]
  simp only [Refine.Pingo.blocking, n]
  rw [if_neg (by rw [List.length_append, two_length]; omega), if_neg (by omega), List.drop_left' (two_length b), e]; rfl
/-- A sum over the active places is one over the slots. -/
theorem sum_actives {M : Type} [AddCommMonoid M] (K : Signer Γ) (h : Γ.row ∈ rows) (b : ℕ) (g : Place Γ → M) :
    ∑ p ∈ Γ.actives (K.turn b), g p = ∑ a, g (K.seat b a) := by
  have : Γ.actives (K.turn b) = Finset.univ.image (K.seat b) := Finset.ext fun p => by
    simp only [Family.actives, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; rfl
  rw [this, Finset.sum_image fun a _ a' _ e => seat_inj K h b e]
/-- Each end of a pair reads the value of the pair. -/
theorem pads_across {M : Type} [AddCommGroup M] (A : Finset (Place Γ)) (v : Place Γ → Place Γ → M) (hv : ∀ p q, v p q = v q p) (p : Place Γ) :
    Seeds.pads A (across p (v p)) p = Seeds.pads A v p := Seeds.Proof.pads_congr A fun l _ => by
  unfold across
  refine ⟨if_pos rfl, ?_⟩
  split
  · rename_i e; rw [e]
  · exact hv _ _

variable (C : Crew Γ) (b : ℕ) (vw : Bytes) (γ : Slot Γ → F) (Δ : Place Γ → Slot Γ → F) (y : Slot Γ → Common.Vec 5 Fq)
def key (a : Slot Γ) (U : Sets Γ.row.T Γ.row.f) : F := drawF (C.K.ofSet "pingo/key" vw U) (32 * a)
def part (p : Place Γ) (a : Slot Γ) : F := Seeds.part Γ.places (C.K.seat b a) (key C vw a) (fun U => drawF (C.K.ofSet "pingo/blind" vw U) (32 * a))
  (across p fun q => drawF ((C.at p).ofPair "pingo/pad" vw q) (32 * a)) p (Folding.total γ (Δ p))
def lock (p : Place Γ) : Common.Vec 5 Fq := ((C.at p).slot b).elim 0 fun s => vector (lockOf vw (C.K.party p) (value (without p (key C vw s)))) 0
def sent (p : Place Γ) : Common.Vec 5 Fq := ((C.at p).slot b).elim 0 fun a => Seeds.response (Γ.actives (C.K.turn b)) (Γ.keepers (C.K.turn b))
  (across p fun l => vector ((C.at p).ofPair "pingo/mask" vw l) 0) (lock C b vw p) (y a) p
def keys (p : Place Γ) : List F := ((finRange _).filter fun a => Keeps a).map (part C b vw γ Δ p)
def reply (p : Place Γ) : Bytes := (keys C b vw γ Δ p).flatMap putF ++
  if C.K.Active b p then putBits (.replicate 1280 23) (ofFn fun i => (sent C b vw y p i).val) else []

theorem parts_sum (h : Γ.row ∈ rows) (hΔ : ∀ a, Γ.places.Shares Finset.univ Γ.row.f (Δ · a) 0) (a : Slot Γ) :
    ∑ p, part C b vw γ Δ p a = value (without (C.K.seat b a) (key C vw a)) := by
  have sh := (Seeds.affine _ F (Slot Γ) Γ.places Finset.univ γ).1 Finset.univ Γ.row.f 0 (fun a p => Δ p a) (fun _ => 0) fun a _ => hΔ a
  simp only [zero_add, mul_zero, Finset.sum_const_zero] at sh
  have := Seeds.partsSum _ _ F Γ.places (C.K.seat b a) (key C vw a) (fun U => drawF (C.K.ofSet "pingo/blind" vw U) (32 * a))
    (fun p q => drawF ((C.at p).ofPair "pingo/pad" vw q) (32 * a)) _ 0 (facts h).2.2.1 sh
  rw [mul_zero, add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold part Seeds.part
  rw [pads_across _ (fun p q => drawF ((C.at p).ofPair "pingo/pad" vw q) (32 * a)) fun p q => by rw [ofPair]]
  rfl
theorem sent_sum (h : Γ.row ∈ rows) : ∑ p, sent C b vw y p =
    ∑ a, y a + ∑ a with Keeps a, vector (lockOf vw (C.K.party (C.K.seat b a)) (value (without (C.K.seat b a) (key C vw a)))) 0 := by
  let v (p q : Place Γ) := vector ((C.at p).ofPair "pingo/mask" vw q) 0
  have z := Seeds.Proof.sum_pads (Γ.actives (C.K.turn b)) v
  rw [sum_actives C.K h] at z
  rw [← Finset.sum_subset (Finset.subset_univ (Γ.actives (C.K.turn b))) fun p _ hp => by
    rw [sent, slot_idle C b p fun q => hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)]; rfl, sum_actives C.K h, Finset.sum_filter,
    show ∑ a, y a = ∑ a, y a + ∑ a, Seeds.pads (Γ.actives (C.K.turn b)) v (C.K.seat b a) by rw [z, add_zero], ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have k : C.K.seat b a ∈ Γ.keepers (C.K.turn b) ↔ Keeps a := by
    simp only [Family.keepers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a', q, e⟩ => seat_inj C.K h b (show C.K.seat b a' = C.K.seat b a from e) ▸ q, fun q => ⟨a, q, rfl⟩⟩
  rw [sent, slot_seat C h, Option.elim_some, Seeds.response, lock, slot_seat C h, Option.elim_some, pads_across _ v fun p q => by simp only [v]; rw [ofPair]]
  simp only [k]
theorem keys_get (h : Γ.row ∈ rows) (p) : (keys C b vw γ Δ p).length = Γ.row.f + 1 ∧ ∀ a, Keeps a → (keys C b vw γ Δ p)[a.val]! = part C b vw γ Δ p a := by
  have := facts h
  have l : (keys C b vw γ Δ p).length = Γ.row.f + 1 := by rw [keys, kept]; simp; omega
  refine ⟨l, fun a ha => ?_⟩
  rw [getElem!_pos _ _ (by rw [l]; exact Nat.lt_succ_of_le ha)]
  simp [keys, kept]

theorem unlocked_sum (h : Γ.row ∈ rows) (hΔ : ∀ a, Γ.places.Shares Finset.univ Γ.row.f (Δ · a) 0) :
    (C.K.unlocked (ofFn (reply C b vw γ Δ y)) b vw []).run = some (.ok (∑ a, y a, [])) := by
  have q : Common.q < 2 ^ 23 := by norm_num [Common.q]
  have e := ((Eats.need (e := .Malformed) (c := (ofFn (reply C b vw γ Δ y)).length = Γ.row.T) List.length_ofFn).bind0
    (f := fun _ => ((finRange Γ.row.T).mapM fun p => within (ofFn (reply C b vw γ Δ y))[p.val]! do
      let keys ← many (Γ.row.f + 1) element'
      let z ← if C.K.Active b p then do
          let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
          need (∀ x ∈ v, x < Common.q) .Malformed
          pure fun i : Fin (5 * 256) => (v[i.val]! : Fq)
        else pure 0
      pure (keys, z)) >>= fun r => pure ((r.map (·.2)).sum -
        ∑ a : Slot Γ with Keeps a, vector (lockOf vw (C.K.party (C.K.seat b a)) (r.map (·.1[a.val]!)).sum) 0))
    (Eats.mapM0 (finRange Γ.row.T) (fun p => (keys C b vw γ Δ p, sent C b vw y p)) (fun p _ => by
      rw [ofFn_get, reply]
      refine Eats.within ((eats_list _ putF (fun x _ => .element x) (keys_get C b vw γ Δ h p).1).bind ?_)
      by_cases g : C.K.Active b p
      · generalize sent C b vw y p = z
        have lt : ∀ x ∈ ofFn fun i => (z i).val, x < Common.q := fun x hx => by
          obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx; exact ZMod.val_lt _
        have back : (fun i : Fin (5 * 256) => (((ofFn fun i => (z i).val)[i.val]! : ℕ) : Fq)) = z := funext fun i => by
          rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]; exact ZMod.natCast_zmod_val _
        simp only [if_pos g]
        have len : (ofFn fun i => (z i).val).length = 1280 := List.length_ofFn.trans (by norm_num)
        generalize (ofFn fun i => (z i).val) = u at lt back len ⊢
        have bl : (putBits (.replicate 1280 23) u).length = 3680 := (Rl.bits_length ..).trans (by norm_num)
        have bb := Rl.bits_back 1280 23 u len fun x hx => (lt x hx).trans q
        generalize putBits (.replicate 1280 23) u = w at bl bb ⊢
        generalize List.replicate 1280 23 = ws at bb ⊢
        refine (Eats.take bl).bind1 ((Eats.orElse bb).bind0 ((Eats.need lt).bind0 ?_))
        rw [← back]; exact .pure _
      · have : sent C b vw y p = 0 := by rw [sent, slot_idle C b p g]; rfl
        simp only [if_neg g, this]
        exact .pure _)).last) []
  rw [List.nil_append, List.map_map, ← Fin.sum_univ_def] at e
  refine e.trans ?_
  have s : ∑ a : Slot Γ with Keeps a, vector (lockOf vw (C.K.party (C.K.seat b a))
      (((finRange Γ.row.T).map fun p => (keys C b vw γ Δ p, sent C b vw y p)).map (·.1[a.val]!)).sum) 0 =
      ∑ a with Keeps a, vector (lockOf vw (C.K.party (C.K.seat b a)) (value (without (C.K.seat b a) (key C vw a)))) 0 :=
    Finset.sum_congr rfl fun a ha => by
      rw [List.map_map, ← Fin.sum_univ_def, ← parts_sum C b vw γ Δ h hΔ a]
      simp only [Function.comp_def, fun p => (keys_get C b vw γ Δ h p).2 a (Finset.mem_filter.1 ha).2]
  rw [s]
  exact congrArg (fun v => some (Except.ok (v, ([] : Bytes)))) (sub_eq_of_eq_add (sent_sum C b vw y h))

theorem answer_ends (h : Γ.row ∈ rows) (O : Outside) (x : Pool) (tr m ct hash) {k : ℕ} (o : Slot Γ → ℕ) (π : Slot Γ → Proved)
    (share : Slot Γ → Common.Vec 5 Fq × (Fin 128 → ℤ)) (p : Place Γ) (hk : k < C.K.size) (hs : C.K.size < 2 ^ 16) (hh : hash.length = 48)
    (hπ : ∀ a, o a < 2 ^ 13 ∧ (π a).ct = ct ∧ (π a).k = k ∧ (π a).hash = hash ∧ (π a).sent = o a ∧ C.part (C.K.seat b a) (C.K.turn b) = some (share a))
    (hl : ∀ a, (π a).proof.length = C.K.proofLength) (hw : C.K.Window x b k (ofFn o))
    (hc : ∀ a, ((C.at p).check O x tr m b (((C.at p).slot b).map π) ct k hash (o a) a (π a).proof []).run = some (.ok (Δ p a, []))) :
    let head := two k ++ hash ++ (ofFn o).flatMap two
    let view := folds Γ.row.active (.view (ct :: head :: ofFn fun a => (π a).proof))
    Ends ((C.at p).answer O x tr m b ((((C.at p).slot b).map π).elim (.approved ct) .proved))
      (head ++ ((finRange _).filter (C.K.seat b · ≠ p)).flatMap fun a => (π a).proof)
      (reply C b (ofFn view.1) view.2 Δ (fun a => (π a).nonce +
        Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) (share a).1) p, .used) := by
  intro head view
  have lh : head.length = 50 + 2 * Γ.row.active := by
    simp only [head, List.length_append, two_length, hh, List.length_flatMap, List.map_const', List.sum_replicate, List.length_ofFn, smul_eq_mul]
    omega
  have atk : Eats (C.at p).attempt (two k) k :=
    (Eats.num (by omega)).bind1 (Eats.bind0 (f := fun _ => Pure.pure k) (Eats.need hk) (.pure k))
  have tot : (fun a : Slot Γ => ((finRange Γ.row.active).map (Δ p))[a.val]!) = Δ p := funext fun a => by rw [map_fin, ofFn_get]
  have hin : head ++ ((finRange _).filter (C.K.seat b · ≠ p)).flatMap (fun a => (π a).proof) = two k ++ (hash ++ ((ofFn o).flatMap two ++
      (finRange _).flatMap fun a => if C.K.seat b a ≠ p then (π a).proof else [])) := by
    rw [filter_flat]; simp only [head, List.append_assoc]
  unfold Signer.answer
  rcases e : (C.at p).slot b with _ | a₀ <;> rw [e] at hc
  on_goal 2 => obtain rfl := (hπ a₀).2.1
  all_goals
    refine (Eats.pure _).then0 (.get ?_)
    rw [List.take_left' lh, hin]
    refine atk.then ((Eats.take hh).then ((eats_list (ofFn o) two (fun v hv => ?_) List.length_ofFn).then ?_))
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hv; exact .score (hπ a).1
    refine Eats.done (v := (finRange _).map fun a => (π a).proof) (.mapM _ _ _ fun a _ => ?_) ((Eats.need hw).then0 ?_)
    · by_cases g : C.K.seat b a = p
      · subst g
        rw [if_pos (show (C.at (C.K.seat b a)).seat b a = (C.at (C.K.seat b a)).j from rfl), if_neg (by simp)]
        have q : k = (π a).k ∧ hash = (π a).hash ∧ (ofFn o)[a.val]! = (π a).sent :=
          ⟨(hπ a).2.2.1.symm, (hπ a).2.2.2.1.symm, by rw [ofFn_get, (hπ a).2.2.2.2.1]⟩
        cases e.symm.trans (slot_seat C h b a) <;> exact (Eats.need q).bind0 (.pure _)
      · rw [if_neg (show ¬ (C.at p).seat b a = (C.at p).j from g), if_pos g]
        exact .take (hl a)
    rw [map_fin]
    refine then_at (each_at _ (Δ p) fun a => by rw [ofFn_get, ofFn_get]; exact hc a) ?_
    rw [tot, reply, keys, List.flatMap_map]
  · have g : ¬ C.K.Active b p := fun ⟨a, g⟩ => by cases e.symm.trans ((slot_iff (C.at p) h b a).2 g)
    rw [if_neg g, List.append_nil]
    exact .pure _ _
  · obtain rfl : C.K.seat b a₀ = p := (slot_iff (C.at p) h b a₀).1 e
    rw [if_pos ⟨a₀, rfl⟩, sent, lock, e]
    exact (Eats.orElse (hπ a₀).2.2.2.2.2).then0 (.pure _ _)
end Ho

theorem unlocks : Unlocks := by
  intro Γ C O D s s' c k hash o π q x m Δ share K b own h hb hk hs hh hcall run hπ hx hΔ
  unfold Signer.proved at run
  rw [Q.get_bind, Q.must_bind, Q.must_bind, Q.orFail_bind, hcall] at run
  split_ifs at run with c1 c2 <;> try cases run
  have hl (a) : (π a).proof.length = C.K.proofLength := c2.2 _ (List.mem_ofFn.2 ⟨a, rfl⟩)
  refine ⟨Ho.reply C b _ (folds Γ.row.active (.view (s.ct :: (two k ++ hash ++ (ofFn o).flatMap two) :: ofFn fun a => (π a).proof))).2 Δ _,
    fun p => ?_, Ho.unlocked_sum C b _ _ Δ _ h hΔ⟩
  obtain ⟨x1, x2, x3, x4⟩ := hx p
  have := Ho.answer_ends C b Δ h (O p) (x p) D.tr (m p) s.ct hash o π share p hk hs hh hπ hl x3 x4
  rw [Ho.ofFn_get, List.append_assoc]
  simp only [Ho.ofFn_get]
  exact Ho.blocking_at (f := fun y tr u b => (C.at p).answer (O p) y tr u b) (c1.2.trans hb) (x1 ▸ c1.2) (x2 ▸ this)

end Refine.PingoHelped
