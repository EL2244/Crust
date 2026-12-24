import Pingo.Engine.Proof.ShowsOrder
import Pingo.Engine.Proof.ShowsLaw
/-! What the sums show. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


/-- A list of messages by round, from round 1 on. -/
def byRound {N : ℕ} (m : Fin N → G.Msg) : ℕ → G.Msg := fun r => entry m (r - 1)

theorem byRound_succ {N : ℕ} (m : Fin N → G.Msg) (r : Fin N) : byRound m (r + 1) = m r := by simp [byRound, entry]

/-- `keep` for each round. -/
def keepAll (L : G.Lay) (N : ℕ) : (Fin N → G.Msg) →+ (Fin N → G.Msg) where
  toFun m r := keep L (r + 1) (m r)
  map_zero' := funext fun _ => keep_zero ..
  map_add' _ _ := funext fun _ => keep_add ..

/-- The message with zeros at the open places. -/
def blank (m : G.Msg) : G.Msg := (fun p a => if G.circ.Open p then 0 else m.1 p a, m.2)

theorem blank_keep (L : G.Lay) (r : ℕ) (m : G.Msg) : keep L r (blank m) = blank (keep L r m) := by
  refine Prod.ext (funext fun p => funext fun a => ?_) rfl
  simp only [keep, blank]; split_ifs <;> rfl
theorem blank_blank (m : G.Msg) : blank (blank m) = blank m := by
  refine Prod.ext (funext fun p => funext fun a => ?_) rfl
  simp only [blank]; split_ifs <;> rfl

/-- `keep` for each round, with zeros at the open places. -/
def blankAll (L : G.Lay) (N : ℕ) : (Fin N → G.Msg) →+ (Fin N → G.Msg) where
  toFun m r := blank (keep L (r + 1) (m r))
  map_zero' := funext fun _ => by
    rw [Pi.zero_apply, keep_zero]
    exact Prod.ext (funext fun p => funext fun a => by simp [blank]) rfl
  map_add' m m' := funext fun r => by
    rw [Pi.add_apply, keep_add]
    refine Prod.ext (funext fun p => funext fun a => ?_) rfl
    simp only [blank, Pi.add_apply, Prod.fst_add]; split_ifs <;> simp

theorem upto {L : G.Lay} {N : ℕ} {m : Fin N → G.Msg} (h : ∀ r : Fin N, keep L (r + 1) (m r) = m r) : Upto L N (byRound m) := by
  refine ⟨fun r r1 => ?_, fun r hr => dif_neg (by omega)⟩
  unfold byRound entry
  split_ifs with k
  · have := h ⟨r - 1, k⟩
    rwa [show r - 1 + 1 = r by omega] at this
  · exact keep_zero ..

theorem fair_unif (pid : G.Dg) :
    (unif G.Table).map (fun hid => (hid.bits pid, hid.fair pid)) = unif ((G.Group → G.Bits) × G.Fairs) := by
  refine unif_of_shift (D := (G.Group → G.Bits) × G.Fairs) _ (fun δ t => { t with
    draw := fun n A => if n = pid then { t.draw n A with fair := (t.draw n A).fair + δ.2 A } else t.draw n A
    bits := fun n A a s l => if n = pid then xor (t.bits n A a s l) (δ.1 A a s l) else t.bits n A a s l }) (fun δ t => ?_) _
    fun t => ?_
  · obtain ⟨d, b, x, y, z⟩ := t
    have two : ∀ f : G.Att → G.circ.Fair → Bit, f + f = 0 := fun f => by funext _ _; exact CharTwo.add_self_eq_zero _
    simp only
    congr 1
    · funext n A; split_ifs <;> simp [add_assoc, two]
    · funext n A a s l; split_ifs <;> simp
  · have inv : Involutive fun δ : (G.Group → G.Bits) × G.Fairs =>
        ((fun A a s l => xor (t.bits pid A a s l) (δ.1 A a s l), t.fair pid + δ.2) : (G.Group → G.Bits) × G.Fairs) := fun δ => by
      refine Prod.ext (funext fun A => funext fun a => funext fun s => funext fun l => by simp) ?_
      funext A a i
      simp [← add_assoc, CharTwo.add_self_eq_zero]
    refine Eq.trans ?_ (unif_map_equiv inv.toPerm)
    congr 1
    funext δ
    refine Prod.ext (funext fun A => funext fun a => funext fun s => funext fun l => by simp) (funext fun A => ?_)
    simp [Table.fair]

theorem unif_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β :=
  ext_mean fun g => by simp only [mean_map, mean_unif_prod, mean_const]

theorem shows : Shows := fun G ok good L v pid known lt hc => by
  obtain ⟨m⟩ := exists_match ok L
  have f : (unif G.Table).map (fun hid => hid.fair pid) = unif G.Fairs := by
    rw [← unif_snd (α := G.Group → G.Bits) (β := G.Fairs), ← fair_unif pid, PMF.map_comp]; rfl
  have := unif_joint (D := Fin (v.length + 1) → G.Msg) (fun hid : G.Table => hid.fair pid)
    (fun hid (r : Fin (v.length + 1)) => truth L (r + 1) v (values L (hid.mix known) pid))
    (fun δ => m.shift pid (byRound (keepAll L _ δ))) (fun δ => m.shift_shift pid _)
    (fun δ t => funext fun A => m.shift_fair pid _ t A) _ fun t =>
      unif_proj (keepAll L _) (fun x => funext fun _ => keep_keep ..) _ (fun x => funext fun _ => keep_term ..)
        fun x y e => funext fun r => by
          have := m.fixes (N := v.length + 1) ok good lt (fun e r hr => hc r (by have := hr.2; omega) hr)
            (upto (m := keepAll L _ x) fun _ => keep_keep ..) (upto (m := keepAll L _ y) fun _ => keep_keep ..)
            (fun r r1 r2 => by
              have := congrFun e ⟨r - 1, by omega⟩
              simpa only [show r - 1 + 1 = r by omega] using this) (r + 1) (by omega)
          rwa [byRound_succ, byRound_succ] at this
  rw [this, f]
  simp only [PMF.map_comp]
  rfl

theorem masked_eq (L : G.Lay) (t : G.Table) (pid : G.Dg) {a : G.Att} (ha : a ∈ L.atts) :
    Pool.masked ⟨L, coinsOf L (t.fair pid), ∅, none⟩ (t.bits pid) a = G.circ.target (xb L t pid a) := by
  simp only [Pool.masked, if_pos ha, Coin.masked, Circuit.target, coinsOf, Int.cast_natCast]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun s _ => ?_)
  simp only [Coin.mask, number, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine sum_congr rfl fun l _ => congrArg (_ * ·) (congrArg Nat.cast ?_)
  have : xb L t pid a (.inr (s, l)) = (Coin.bitSum (L.act a s) fun U => t.bits pid (group L U) a s l : ℕ) := by
    simp only [xb, Coin.bitSum, value, without, Nat.cast_sum]
    refine sum_congr rfl fun U _ => ?_
    split_ifs <;> simp
  rw [this, ZMod.val_natCast]; rfl

/-- A view up to Open is true exactly if it is true off the open places and shows the masked coins. -/
theorem isTrue_iff (ok : G.Ok) (good : G.circ.Good) {L : G.Lay} {v : G.Seen} (e : v.length = last L) (hk : Kept L v)
    (t : G.Table) (pid : G.Dg) : IsTrue L v (values L t pid) ↔
      (fun r : Fin (last L) => blank (truth L (r + 1) v (values L t pid))) = (fun r : Fin (last L) => blank (reply v (r + 1))) ∧
        Pool.masked ⟨L, coinsOf L (t.fair pid), ∅, none⟩ (t.bits pid) = shownCoins v := by
  have rd : ∀ p, 1 ≤ G.circ.round p ∧ G.circ.round p ≤ v.length := fun p =>
    ⟨(good.1.2.2.2.1 p).1, by have := (good.1.2.2.2.1 p).2; rw [e, last]; omega⟩
  have off : ∀ a, a ∉ L.atts → Pool.masked ⟨L, coinsOf L (t.fair pid), ∅, none⟩ (t.bits pid) a = shownCoins v a := fun a ha => by
    have : ∀ p, replies v a p = 0 := fun p => by
      unfold replies; rw [← hk _ (rd p).1 (rd p).2]; simp [keep, ha]
    simp [Pool.masked, ha, shownCoins, this, number]
  constructor
  · intro h
    have at' : ∀ a ∈ L.atts, ∀ p, replies v a p = G.circ.opened (xb L t pid a) (mb L t pid a) (replies v a) p := fun a ha p => by
      have := congrFun (congrFun (congrArg Prod.fst (h _ (rd p).1 (rd p).2)) p) a
      simp only [truth_on_bits ok, ha, and_self, if_true] at this
      exact this
    refine ⟨funext fun r => by rw [h (r + 1) (by omega) (by have := r.2; omega)], funext fun a => ?_⟩
    by_cases ha : a ∈ L.atts
    · rw [masked_eq L t pid ha, shownCoins,
        funext ((good.2.2 _ _ _ fun p _ => at' a ha p).1 fun l => at' a ha _), number_digit]
    · exact off a ha
  · rintro ⟨h, h'⟩ r r1 r2
    have bl : ∀ r, 1 ≤ r → r ≤ v.length → blank (truth L r v (values L t pid)) = blank (reply v r) := fun r r1 r2 => by
      have := congrFun h ⟨r - 1, by omega⟩
      simpa only [show r - 1 + 1 = r by omega] using this
    refine Prod.ext (funext fun p => funext fun a => ?_) (congrArg Prod.snd (bl r r1 r2) :).symm
    rw [truth_on_bits ok, ← hk r r1 r2]
    simp only [keep]
    split_ifs with u
    · obtain ⟨rfl, ha⟩ := u
      have masked : ∀ q, ¬ G.circ.Open q → replies v a q = G.circ.opened (xb L t pid a) (mb L t pid a) (replies v a) q :=
        fun q o => by
          have := congrFun (congrFun (congrArg Prod.fst (bl _ (rd q).1 (rd q).2)) q) a
          simp only [blank, if_neg o, truth_on_bits ok, ha, and_self, if_true] at this
          exact this.symm
      by_cases o : G.circ.Open p
      · obtain ⟨l, rfl⟩ := o
        refine (good.2.2 _ _ _ masked).2 (fun l => ?_) l
        rw [← masked_eq L t pid ha, h', shownCoins, digit_number]
      · exact masked p o
    · rfl

theorem posterior : Posterior := fun G ok good L v pid known e hk hc => by
  obtain ⟨m⟩ := exists_match ok L
  have z : ∀ (x : Fin (last L) → G.Msg) r l a, (byRound (blankAll L _ x) r).1 (G.circ.out l) a = 0 := fun x r l a => by
    unfold byRound entry
    split_ifs
    · exact if_pos ⟨l, rfl⟩
    · rfl
  have up' : ∀ x : Fin (last L) → G.Msg, Upto L (last L) (byRound (blankAll L _ x)) := fun x =>
    upto fun r => (blank_keep ..).trans (congrArg blank (keep_keep ..))
  have joint := unif_joint (D := Fin (last L) → G.Msg) (fun hid : G.Table => (hid.bits pid, hid.fair pid))
    (fun hid (r : Fin (last L)) => blank (truth L (r + 1) v (values L (hid.mix known) pid)))
    (fun δ => m.shift pid (byRound (blankAll L _ δ))) (fun δ => m.shift_shift pid _)
    (fun δ t => Prod.ext (congrFun (m.shift_bits pid _ t (z δ)) pid) (funext fun A => m.shift_fair pid _ t A)) _ fun t =>
      unif_proj (blankAll L _) (fun x => funext fun _ => (congrArg blank ((blank_keep ..).trans
          (congrArg blank (keep_keep ..)))).trans (blank_blank _)) _
        (fun x => funext fun _ => (congrArg blank ((blank_keep ..).trans (congrArg blank (keep_term ..)))).trans (blank_blank _))
        fun x y h => funext fun r => by
          have := m.fixes_masks ok good.1 (fun r hr => hc r (by have := hr.2; omega) hr) (up' x) (up' y) (z x) (z y)
            (fun r r1 r2 => by
              have := congrFun h ⟨r - 1, by omega⟩
              simp only [show r - 1 + 1 = r by omega] at this
              refine ⟨fun p a o => ?_, (congrArg Prod.snd this :)⟩
              simpa only [blank, if_neg o] using congrFun (congrFun (congrArg Prod.fst this) p) a) (r + 1) (by omega)
          rwa [byRound_succ, byRound_succ] at this
  rw [fair_unif] at joint
  have hy : (unif (Fin (last L) → G.Msg)).map (blankAll L (last L)) (fun r => blank (reply v (r + 1))) ≠ 0 :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun r => reply v (r + 1), PMF.mem_support_uniformOfFintype _,
      funext fun r => congrArg blank (hk _ (by omega) (by have := r.2; omega))⟩
  rw [← given_prod (unif ((G.Group → G.Bits) × G.Fairs)) _ hy, ← joint, Nunatak.Engine.Tools.givenMap, PMF.map_comp]
  congr 1
  refine on_congr fun hid => (isTrue_iff ok good e hk _ pid).trans (and_congr_right fun _ => ?_)
  have : (hid.mix known).fair pid = pick (hid.fair pid) (known.fair pid) := by
    funext A; simp only [Table.fair, Table.mix, pick]; split_ifs <;> rfl
  rw [this]; rfl

/-- The true replies alone. -/
theorem shows_replies (ok : G.Ok) (good : G.circ.Good) (L : G.Lay) (v : G.Seen) (pid : G.Dg) (known : G.Table)
    (lt : v.length < last L) (hc : Clear L v) :
    (unif G.Table).map (fun hid (r : Fin (v.length + 1)) => truth L (r + 1) v (values L (hid.mix known) pid)) =
      (unif (Fin (v.length + 1) → G.Msg)).map fun m (r : Fin (v.length + 1)) => keep L (r + 1) (m r) := by
  have := congrArg (PMF.map Prod.snd) (shows G ok good L v pid known lt hc)
  simpa only [PMF.map_comp, PMF.map_bind, comp_def, PMF.bind_const] using this

/-- The bits alone, against fair bits that are drawn as values. -/
theorem posterior_bits (ok : G.Ok) (good : G.circ.Good) (L : G.Lay) (v : G.Seen) (pid : G.Dg) (known : G.Table)
    (e : v.length = last L) (hk : Kept L v) (hc : Clear L v) :
    (given (unif G.Table) fun hid => IsTrue L v (values L (hid.mix known) pid)).map (fun hid => hid.bits pid) =
      (given (unif ((G.Group → G.Bits) × (G.Att → G.circ.Fair → Bit))) fun y =>
        Pool.masked ⟨L, fun a => (G.circ.coin (y.2 a) : ℤ), ∅, none⟩ (pick y.1 (known.bits pid)) = shownCoins v).map
          Prod.fst := by
  obtain ⟨m⟩ := exists_match ok L
  let val : G.Fairs → G.Att → G.circ.Fair → Bit := fun x a i => value fun U => pick x (known.fair pid) (group L U) a i
  have two : ∀ f : G.Att → G.circ.Fair → Bit, f + f = 0 := fun f => by funext _ _; exact CharTwo.add_self_eq_zero _
  have one : (unif G.Fairs).map val = unif _ := by
    refine unif_of_shift (D := G.Att → G.circ.Fair → Bit) _ (fun δ x A => if A = group L m.U then x A + δ else x A)
      (fun δ x => funext fun A => by simp only; split_ifs <;> simp [add_assoc, two]) _ fun x => ?_
    refine Eq.trans ?_ (unif_map_add (val x))
    congr 1
    funext δ a i
    refine value_at m.U _ ?_ fun V h => ?_
    · simp [pick, m.hU]
    · simp [pick, (group_injective L).eq_iff, h]
  have both : (unif ((G.Group → G.Bits) × G.Fairs)).map (fun y => (y.1, val y.2)) = unif _ := ext_mean fun g => by
    simp only [mean_map, mean_unif_prod]
    exact mean_congr _ fun b _ => by rw [← one, mean_map]
  have := congrArg (PMF.map Prod.fst) (posterior G ok good L v pid known e hk hc)
  rw [PMF.map_comp] at this
  rw [← both, Nunatak.Engine.Tools.givenMap, PMF.map_comp]
  exact this

end Pingo.Engine.Proof
