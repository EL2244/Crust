import Pingo.Engine.Proof.MiddleTruths
import Pingo.Coin.Proof.Masks
/-! The simulator's rules make the lazy draws: each bit of a masked coin is uniform given those shown before. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {s : Mid G} {i : G.Party} {ν : G.Nonce} {h : Entry G} {L : G.Lay} {v : G.View} {τ : G.Msg}

/-- Scores for the attempts of the pool, and zero elsewhere. -/
def inPool (L : G.Lay) (d : G.Att → Coin.Score) : G.Att → Coin.Score := fun a => if a ∈ L.atts then d a else 0

/-- The masked coins are uniform. -/
theorem masked_law (ok : G.Ok) (k : G.Table) (L : G.Lay) (pid : G.Dg) :
    (unif (Spare G)).map (fun ω => ω.masked k L pid) = (unif (G.Att → Coin.Score)).map (inPool L) := ext_mean fun g => by
  choose sl hsl using exists_honest_slot ok L
  choose U hU hU' using fun a => exists_secret_without ok L (hsl a)
  let set : Spare G → (G.Att → Fin 13 → Bool) → Spare G := fun ω x =>
    (fun n A a s l => if n = pid ∧ A = group L (U a) ∧ s = sl a then x a l else ω.1 n A a s l, ω.2)
  rw [mean_map, mean_map, mean_swap set (fun ω _ a l => ω.1 pid (group L (U a)) a (sl a) l) ?_ ?_]
  · refine Eq.trans (mean_congr _ fun ω _ => ?_) (mean_const _ _)
    let b : G.Att → Fin G.T' → Fin 13 → Sets G.T G.f → Bool := fun a s l V => pick (ω.1 pid) (k.bits pid) (group L V) a s l
    let e : (G.Att → Fin 13 → Bool) ≃ (G.Att → Coin.Score) := Equiv.piCongrRight fun a =>
      Equiv.ofBijective _ (Coin.Proof.kept_bijective (b a (sl a)) (kept := fun _ => U a) fun _ => hU' a)
    let c : G.Att → Coin.Score := fun a =>
      ((G.circ.coin (ω.2 pid a) : ℤ) : Coin.Score) + ∑ s ∈ univ.erase (sl a), ((Coin.mask (L.act a s) (b a s) : ℕ) : Coin.Score)
    have : ∀ x, (set ω x).masked k L pid = inPool L (c + e x) := fun x => funext fun a => by
      have h1 : ∀ s ∈ univ.erase (sl a), ((Coin.mask (L.act a s) fun l V =>
          pick ((set ω x).1 pid) (k.bits pid) (group L V) a s l : ℕ) : Coin.Score) = (Coin.mask (L.act a s) (b a s) : ℕ) :=
        fun s hs => congrArg (fun y => ((Coin.mask (L.act a s) y : ℕ) : Coin.Score)) (funext fun l => funext fun V => by
          simp only [b, set, pick]
          split_ifs with k1 <;> simp [ne_of_mem_erase hs])
      have h2 : (fun l V => pick ((set ω x).1 pid) (k.bits pid) (group L V) a (sl a) l) =
          fun l => update (b a (sl a) l) (U a) (x a l) := funext fun l => funext fun V => by
        by_cases k1 : V = U a
        · subst k1; simp [set, pick, hU]
        · simp only [b, set, pick, update_of_ne k1]
          split_ifs <;> simp [(group_injective L).ne k1]
      simp only [Spare.masked, Pool.masked, inPool, Coin.masked]
      split_ifs
      · rw [← add_sum_erase _ _ (mem_univ (sl a)), sum_congr rfl h1, h2, add_comm (Nat.cast _), ← add_assoc]
        rfl
      · rfl
    simp only [this]
    rw [mean_unif_congr e fun y => g (inPool L (c + y)), ← mean_map (f := fun y => inPool L (c + y)), unif_add', mean_map]
  · intro ω x
    refine Prod.ext (funext fun n => funext fun A => funext fun a => funext fun s => funext fun l => ?_) rfl
    simp only [set]
    split_ifs with k1
    · obtain ⟨rfl, rfl, rfl⟩ := k1; rfl
    · rfl
  · intro ω x; funext a l; simp [set]

/-- The open places from the first message, and all else from the second. -/
def glue (u w : G.Msg) : G.Msg := (fun p a => if G.circ.Open p then u.1 p a else w.1 p a, w.2)

theorem glue_glue (u w : G.Msg) : glue (glue u w) (glue w u) = u := by
  refine Prod.ext (funext fun p => funext fun a => ?_) rfl
  simp only [glue]; split_ifs <;> rfl
theorem keep_glue (L : G.Lay) (r : ℕ) (u u' w : G.Msg) : keep L r (glue (keep L r (glue u u')) w) = keep L r (glue u w) := by
  refine Prod.ext (funext fun p => funext fun a => ?_) rfl
  simp only [glue, keep]; split_ifs <;> rfl
theorem fill_eq (d : G.Att → Coin.Score) (u w : G.Msg) : fill d u = glue (fill d w) u := by
  refine Prod.ext (funext fun p => funext fun a => ?_) rfl
  simp only [glue, fill]; split_ifs <;> rfl
theorem holds_iff (hR : G.circ.Reads) (r : ℕ) (d : G.Att → Coin.Score) (u w : G.Msg) :
    OpenHolds L r d (keep L r (glue u w)) ↔ keep L r (glue (fill d 0) 0) = keep L r (glue u 0) := by
  constructor
  · intro k
    refine Prod.ext (funext fun p => funext fun a => ?_) rfl
    simp only [glue, keep, fill]
    split_ifs with k1 k2
    · have := k k2.choose a (k2.choose_spec.symm ▸ k1.1) k1.2
      rw [k2.choose_spec] at this
      simpa only [keep, glue, if_pos k1, if_pos k2] using this.symm
    · rfl
    · rfl
  · intro k l a k1 k2
    have op : G.circ.Open (G.circ.out l) := ⟨l, rfl⟩
    have := congrFun (congrFun (congrArg Prod.fst k) (G.circ.out l)) a
    simp only [keep, glue, fill, if_pos (And.intro k1 k2), if_pos op, dif_pos op, hR.2.2.1 op.choose_spec] at this ⊢
    exact this.symm

/-- `ω` with the values under one name taken from `u`. -/
def putS (pid : G.Dg) (u w : Spare G) : Spare G := (update w.1 pid (u.1 pid), update w.2 pid (u.2 pid))

theorem digits_marginal (hs : Inv s) (hl : Line s L v) {M : Type} (f : Spare G → M) (hf : ∀ u w, f (putS v.pid u w) = f u)
    (ne : ∃ ω, Digits s ω) :
    let test := fun d => ∀ r < v.len, ∀ τ, Done s L (cut v r) τ → s.log.Agrees (cut v r) → OpenHolds L ((cut v r).len + 1) d τ
    (∃ ω : Spare G, test (ω.masked s.table L v.pid)) ∧
      (given (unif (Spare G)) (Digits s)).map f = (given (unif (Spare G)) fun ω => test (ω.masked s.table L v.pid)).map f :=
  hl.marginal (digits_iff hs) (putS v.pid) (fun u w => by simp [putS])
    (fun L v' τ u w e => by simp [putS, Spare.masked, e]) (fun L v' τ u w e => by simp [putS, Spare.masked, e])
    (fun pid u w e => by simp [putS, e]) f hf ne

/-- The bits of the masked coins at the open places of a round that completes are uniform given the past. -/
theorem digit_law (ok : G.Ok) (hs : Inv s) (hl : Line s L v) (ne : ∃ ω, Digits s ω) :
    (given (unif (Spare G)) (Digits s)).map (fun ω => keep L (v.len + 1) (glue (fill (ω.masked s.table L v.pid) 0) 0)) =
      (unif G.Msg).map fun u => keep L (v.len + 1) (glue u 0) := by
  obtain ⟨⟨ω, n⟩, e⟩ := digits_marginal hs hl (fun ω => keep L (v.len + 1) (glue (fill (ω.masked s.table L v.pid) 0) 0))
    (fun u w => by simp [putS, Spare.masked]) ne
  rw [e]
  set test := fun d => ∀ r < v.len, ∀ τ, Done s L (cut v r) τ → s.log.Agrees (cut v r) → OpenHolds L ((cut v r).len + 1) d τ
  have b := congrArg (PMF.map fun d => keep L (v.len + 1) (glue (fill d 0) 0))
    (Nunatak.Engine.Tools.givenMap (unif (Spare G)) (fun ω => ω.masked s.table L v.pid) test)
  rw [masked_law ok, Nunatak.Engine.Tools.givenMap, PMF.map_comp, PMF.map_comp] at b
  refine b.symm.trans (on_shift ⟨ω.masked s.table L v.pid, fun r lt τ d ag l a k1 k2 => ?_⟩ _
    (fun (δ : G.Msg) d a => number fun l => digit (d a) l + if G.circ.round (G.circ.out l) = v.len + 1 then δ.1 (G.circ.out l) a else 0)
    (fun δ d => funext fun a => ?_) (fun δ d k r lt τ dn ag l a k1 k2 => ?_) _ fun d _ => ?_)
  · rw [inPool, if_pos k2]; exact n r lt τ d ag l a k1 k2
  · simp only [digit_number, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact number_digit _
  · have := k r lt τ dn ag l a k1 k2
    rw [cut_len lt.le] at k1
    simp only [inPool, if_pos k2, digit_number] at this ⊢
    rw [if_neg (by omega), add_zero, this]
  · rw [← unif_add' (fill d 0) fun u => keep L (v.len + 1) (glue u 0)]
    congr 1; funext δ
    refine Prod.ext (funext fun p => funext fun a => ?_) rfl
    simp only [comp, keep, glue, fill, inPool, Prod.fst_add, Pi.add_apply]
    split_ifs with k1 k2 k3
    · rw [digit_number, k2.choose_spec, if_pos k1.1]
    · exact absurd k1.2 k3
    · rfl
    · rfl

theorem agrees_round (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < last h.L)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) (τ₀ : G.Msg) {x : G.Name} (c : Chain s.tab x L v)
    (le : v.pid = h.v.pid → v.len ≤ h.v.len) : (s.log.round s.table h.L h.j h.v τ₀ 0).2.Agrees v ↔ s.log.Agrees v :=
  hr.agrees_after hs (ρ := ⟨fun _ _ _ _ => .pure τ₀, fun _ _ _ _ _ _ => false⟩) (by
    rw [Rules.send, if_pos lt, if_pos ho]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨τ₀, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩) c le

theorem digits_round (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < last h.L)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) (τ : G.Msg) (ω : Spare G) :
    Digits (s.after i ν h (s.log.round s.table h.L h.j h.v τ 0).2) ω ↔
      Digits s ω ∧ (s.log.Agrees h.v → OpenHolds h.L (h.v.len + 1) (ω.masked s.table h.L h.v.pid) τ) := by
  rw [digits_iff (inv_round hs hr lt ho τ), digits_iff hs, and_right_comm]
  simp only [done_round hs hr lt ho]
  have a : ∀ L v τ', Done s L v τ' → ((s.log.round s.table h.L h.j h.v τ 0).2.Agrees v ↔ s.log.Agrees v) := fun L v τ' d =>
    d.1.elim fun x c => agrees_round hs hr lt ho τ c fun e => (hr.only_done hs d e).2.1.le
  have b := agrees_round hs hr lt ho τ hr.chain fun _ => le_rfl
  refine and_congr_left' ⟨fun k => ⟨fun _ _ _ d ag => k _ _ _ (.inl d) ((a _ _ _ d).2 ag),
    fun ag => k _ _ _ (.inr ⟨rfl, rfl, rfl⟩) (b.2 ag)⟩, ?_⟩
  rintro ⟨k, k'⟩ L v τ' (d | ⟨rfl, rfl, rfl⟩) ag
  · exact k _ _ _ d ((a _ _ _ d).1 ag)
  · exact k' (b.1 ag)

theorem defers_digits (ok : G.Ok) (good : G.circ.Good) : Defers (simRules (G := G)) Digits where
  static s s' a b c d := by unfold Digits Mid.table; rw [a, b, c, d]
  empty s a b ω := ⟨fun _ _ _ k => absurd k (a _ _ _), fun _ _ k => absurd k (b _ _)⟩
  step s ω c o a b d e := b.step good.1 a d e
  send s i ν h b hs hr ne := send_defer hs hr b
    (fun l e i1 ω => by
      rw [digits_iff i1, digits_iff hs]
      simp only [Done, Mid.after, Log.Agrees, e]; rfl)
    fun lt ho F => by
      simp only [simRules, mean_map, Log.sum]
      have cg : ∀ τ, given (unif (Spare G)) (Digits (s.after i ν h (s.log.round s.table h.L h.j h.v τ 0).2)) =
          given (unif (Spare G)) fun ω => Digits s ω ∧
            (s.log.Agrees h.v → OpenHolds h.L (h.v.len + 1) (ω.masked s.table h.L h.v.pid) τ) :=
        fun τ => on_congr (digits_round hs hr lt ho τ)
      simp only [cg]
      by_cases ag : s.log.Agrees h.v
      · simp only [ag, if_true, forall_const]
        rw [mean_swap glue (fun u w => glue w u) glue_glue fun u w => glue_glue w u]
        have := mean_on_split ne (fun ω => keep h.L (h.v.len + 1) (glue (fill (ω.masked s.table h.L h.v.pid) 0) 0))
          fun y ω => mean (unif G.Msg) fun u => F (keep h.L (h.v.len + 1) (glue y u)) ω
        refine Eq.trans (mean_congr _ fun ω _ => mean_congr _ fun u _ => by rw [keep_glue, ← fill_eq]) (this.trans ?_)
        rw [digit_law ok hs (hr.line hs (by rw [Mid.Rest, if_pos lt]; exact ho)) ne, mean_map]
        refine mean_congr _ fun u _ => ?_
        rw [mean_comm]
        simp only [keep_glue, holds_iff good.1]
      · simp only [ag, if_false, IsEmpty.forall_iff, and_true]
        exact mean_comm ..
  pass s i ν L j v y hs hl lt hp ne F := by
    refine pass_defer (b := fun pid ω => pick (ω.1 pid) (s.table.bits pid)) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) ne _
      (fun n => ?_) F
    obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
    obtain ⟨-, -, -, c, cl, -⟩ := hs.entry _ _ _ hx
    have e : v.len = last L := le_antisymm c.len_le (not_lt.1 lt)
    have line : Line s L v := hs.line hx e hp.1 n
    obtain ⟨-, k⟩ := digits_marginal hs line (fun ω => ω.1 v.pid) (fun u w => by simp [putS]) ne
    have rp : ∀ r < v.len, ∀ τ, Done s L (cut v r) τ → τ = reply v.seen (r + 1) := fun r a τ d => by
      have := d.2.2
      rw [cut_len a.le, cut_now a.le] at this
      exact Option.some.inj (this.symm.trans (hp.2.1 (r + 1) (by omega) a))
    have ag : ∀ r < v.len, s.log.Agrees (cut v r) := fun r a r' h1 h2 => by
      rw [cut_len a.le] at h2
      rw [digest_cut (by omega), hp.2.1 r' h1 (by omega), cut_seen]
      conv_lhs => rw [← List.take_append_drop r v.seen]
      rw [reply_append _ _ h1 (by rw [List.length_take, seen_length]; omega)]
    have rd := fun l => good.1.2.2.2.1 (G.circ.out l)
    have iff : ∀ ω : Spare G, (∀ r < v.len, ∀ τ, Done s L (cut v r) τ → s.log.Agrees (cut v r) →
        OpenHolds L ((cut v r).len + 1) (ω.masked s.table L v.pid) τ) ↔ ω.masked s.table L v.pid = shownCoins v.seen := fun ω => by
      constructor
      · intro k
        funext a
        have lt : ∀ l, G.circ.round (G.circ.out l) - 1 < v.len := fun l => by have := rd l; rw [e, last]; omega
        by_cases ha : a ∈ L.atts
        · rw [← number_digit (ω.masked s.table L v.pid a)]
          refine congrArg number (funext fun l => ?_)
          obtain ⟨τ, d⟩ := line.all _ (lt l)
          have := k _ (lt l) τ d (ag _ (lt l)) l a (by rw [cut_len (lt l).le]; have := rd l; omega) ha
          rw [rp _ (lt l) τ d, Nat.sub_add_cancel (rd l).1] at this
          exact this.symm
        · have z : (fun l => replies v.seen a (G.circ.out l)) = fun _ => 0 := funext fun l => by
            rw [replies, ← c.kept _ (rd l).1 (by rw [seen_length]; have := lt l; have := rd l; show _ ≤ v.len; omega)]
            exact if_neg fun k => ha k.2
          simp only [Spare.masked, Pool.masked, if_neg ha, shownCoins, z]
          simp [number]
      · intro k r a τ d _ l b k1 _
        rw [cut_len a.le] at k1
        rw [k, rp r a τ d, shownCoins, digit_number, replies, k1]
    have law : (unif (Spare G)).map (fun ω => (ω.1 v.pid, ω.2 v.pid)) = unif _ := ext_mean fun g => by
      rw [mean_map, mean_swap (fun (ω : Spare G) (y : (G.Group → G.Bits) × (G.Att → G.circ.Fair → Bit)) =>
        (update ω.1 v.pid y.1, update ω.2 v.pid y.2)) (fun ω _ => (ω.1 v.pid, ω.2 v.pid)) (by simp) (by simp)]
      simp only [update_self, mean_const]
    rw [bitsLaw, ← on_map _ law, PMF.map_comp (g := Prod.fst)]
    refine Eq.trans ?_ (congrArg (PMF.map fun b => pick b (s.table.bits v.pid)) (k.trans (by rw [on_congr iff]; rfl)))
    rw [PMF.map_comp]; rfl

end Pingo.Engine.Proof
