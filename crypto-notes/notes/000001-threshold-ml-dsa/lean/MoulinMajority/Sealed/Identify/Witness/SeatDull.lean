import MoulinMajority.Sealed.Identify.Witness.EndsHub
/-! # A phase that finds no challenge -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each)
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready
open MoulinMajority.Sessions (types Mac Batch Phase Memory)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Witness.Beside MoulinMajority.Packed.CoordinatorWitness
open Shared.Games Shared.Gauss Moulin Moulin.Proof
variable {V β : Type}

def dullTable : Oracles := fun | .h _ => 0 | .a _ => 0 | .tie .. => 0
def dullBall : Chal := fun k => if k.val = 0 ∨ 208 ≤ k.val then 1 else 0
theorem dull_ball : sampleInBall 0 = dullBall := by
  have : ∀ k : Fin 256, sampleInBall 0 k = dullBall k := by decide +kernel
  exact funext this
theorem first_dull : Proof.first (fun _ => dullBall) = none := by
  have e : 1250 < ((List.finRange 256).map fun m => if 1 ≤ m.val ∧ m.val ≤ 127 then Live.timesL dullBall (conj dullBall) m ^ 2 else 0).sum := by decide +kernel
  have fil : ¬ Proof.Filter dullBall := by
    rw [Proof.Filter, sides, sum_filter, Fin.sum_univ_def, Live.times_eq]; exact not_le.2 e
  simp [Proof.first, fil]
attribute [local irreducible] least sampleInBall Proof.first points each in
theorem steer_dull (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) : eval dullTable (pickOffset r hash A mu wt) = none := by
  have b (ct : Fin 16 → Bytes) : eval dullTable (each 16 fun j => sampleInBall <$> hash (ct j)) = fun _ => dullBall := by
    rw [eval_each]; funext j; rw [eval_map]; exact dull_ball
  rw [pickOffset, eval_bind, eval_bind, b, eval_pure, first_dull]; rfl
attribute [local irreducible] pickOffset in
theorem pick_dull (r A mu W τ) : (Ask.offsets r A mu W).at dullTable τ = none := by
  unfold Ask.at Ask.code
  rw [eval_map, eval_each]
  dsimp only
  split_ifs
  · cases W τ
    exacts [rfl, steer_dull ..]
  · rfl
section
variable {G : Setup} {F : Form G V} {o : Tables G} {K : Party G × Party G → Common.Dig} {st : Party G → Store G} {key : KeyInfo} {n₀ n N : ℕ} {c c' : Config (layered F)}
  {pub : (types G V).Pub} {u : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)}
theorem eval_quiet {a : Proc G} {i} {x l : Party G → Vals} {E : Party G → Finset (Party G)} {b : Party G → Message G} (hK : Seen.Keyed K st) (hs : a.t.signers = univ) {a₀ : Batch G} {y : Phase G} {s k} (hb : a.memory.batch = some a₀)
    (hp : a.memory.phases 1 = some y) (hi : y.party = i) (h : On y s k) (own : b i = s.body y.own)
    (e : l = if s.spread then (Sealed.formed s x).2 false else (Sealed.formed s x).1.list) (own' : l i = (b i).entry i) (ok : ∀ j ∈ s.echo, j ∈ E j ∧ l j = (b j).entry i)
    (e' : (servedW (ora o) (k (Sealed.formed s x).1 l)).2 = .fail) : ∃ a' : Proc G,
    eval (wants o i (st i)) (a.online i F (st i).1 0 x fun j => tagsAt o K (a.phase 0).2 E b j i) = some (.nothing, a') ∧ a'.t = a.t ∧ a'.live = a.live ∧ a'.memory.batch = some a₀ := by
  have hr : (Sealed.formed s x).1.request.1 = [] := by unfold Sealed.formed; split_ifs <;> rfl
  have inner := Seen.late_step (V := V) (o := o) (level := F.level) (sh := (st i).1) (c := 0) (rid := a.rid) (th := (a.phase 0).2)
    (th' := o (.inr (.hash (.next (a.phase 0).2 (Sealed.formed s x).1)))) hK hb hp hi h hr e own own' ok
  dsimp only at inner
  rw [e'] at inner
  unfold Proc.online
  rw [hs, only_univ]
  simp only [zero_add, hp, h.1, h.2, eval_bind, ev_hash, wants_hash, eval_pure]
  rw [eval_inner]
  generalize hz : Hop.eval (needsAt _ _ _ _ _ _) (Sessions.step _ _ _ _ _ _ _) = z
  obtain rfl : z = _ := hz.symm.trans inner
  exact ⟨_, rfl, rfl, rfl, hb⟩
theorem pass_quiet (hK : Seen.Keyed K st) (calm : LCalmW (ora o) (Seen.whole G key n₀) univ u q₀ N) (hn : n < N) {z w}
    (tidy : ∀ j s k, lqW (ora o) (Seen.whole G key n₀) univ u q₀ n j = .send s k → Seen.Tidy s ∧ ∀ j' s' k', lqW (ora o) (Seen.whole G key n₀) univ u q₀ n j' = .send s' k' → s'.lists = s.lists)
    (hsp : false = decide (lateSpread univ (lqW (ora o) (Seen.whole G key n₀) univ u q₀ n))) (stop : ∀ j, lqW (ora o) (Seen.whole G key n₀) univ u q₀ (n + 1) j = .fail)
    (b : Wave o K st key n₀ u q₀ z n pub c w) : ∃ c' a, ran o (pass F (Seen.whole G key n₀) false w) c = (fun _ => .nothing, c') ∧ c'.log.pub = pub ∧
      At c' st [z] (Seen.whole G key n₀) a ∧ ∀ j, (a j).t = Seen.whole G key n₀ ∧ (a j).live = true := by
  obtain ⟨pb, a, v, at', sa⟩ := b
  choose hw ht lv hv a₀ y s k hb hp hi ow e hon using sa
  let b₀ (j) := Seen.bodyOf (lqW (ora o) (Seen.whole G key n₀) univ u q₀ n j) (u j)
  have body (j) : b₀ j = (s j).body (u j) := by simp only [b₀, e, Seen.bodyOf]
  have spr (i) : (s i).spread = false := by
    obtain ⟨_, _, e', -, v⟩ := calm.fly n hn i (mem_univ _)
    cases (e i).symm.trans e'; rw [hsp, Bool.eq_iff_iff, decide_eq_true_eq]; exact v
  let X (_ i : Party G) : Vals := (b₀ i).entry i
  have sum0 : ∑ j ∈ (Seen.whole G key n₀).dealers.toFinset, (b₀ j).sum = 0 := sum_eq_zero fun j _ => by rw [body]; exact ((tidy j _ _ (e j)).1 _).1
  have fm (i) : (Sealed.formed (s i) (X i)).1 = common (Seen.whole G key n₀) false b₀ {} ∧ lateGot (Seen.whole G key n₀) univ u (lqW (ora o) (Seen.whole G key n₀) univ u q₀ n) i =
      if (s i).spread then (Sealed.formed (s i) (X i)).2 false else (Sealed.formed (s i) (X i)).1.list := by
    rw [(view_eq _ rfl _ hsp i).2]
    have : (Sealed.formed (s i) (X i)).1 = common (Seen.whole G key n₀) false b₀ {} := by
      unfold Sealed.formed common; rw [sum0, spr]
      cases hl : (s i).lists
      · refine congrArg (fun l => ({ list := l } : Broadcast G)) (funext fun j => ?_)
        rw [if_pos ⟨mem_univ _, nofun⟩, body, ((tidy j _ _ (e j)).1 _).2 (spr j) (((tidy i _ _ (e i)).2 _ _ _ (e j)).trans hl)]
      · exact congrArg (fun l => ({ list := l } : Broadcast G)) (funext fun j => (if_pos ⟨mem_univ _, nofun⟩).symm)
    exact ⟨this, by rw [this, spr]; rfl⟩
  have nx (i) : (servedW (ora o) (k i (Sealed.formed (s i) (X i)).1 (lateGot (Seen.whole G key n₀) univ u (lqW (ora o) (Seen.whole G key n₀) univ u q₀ n) i))).2 = .fail := by
    rw [(fm i).1, ← (view_eq _ rfl _ hsp i).1, ← stop i]
    have := e i
    simp only [lqW] at this ⊢; simp only [Witness.lateAtW, this]; rfl
  choose a' ev t' l' mb using fun i => eval_quiet (F := F) (a := a i) (x := X i) (E := fun j => Seen.echoOf (lqW (ora o) (Seen.whole G key n₀) univ u q₀ n j)) (b := b₀)
    hK (by rw [ht]; rfl) (hb i) (hp i) (hi i) (hon i) (by rw [body, ow]) (fm i).2
    (by rw [body]; exact (calm.entry n hn i (mem_univ _) _ _ (e i) i (mem_univ _)).symm) (fun j m => ⟨by
      simp only [e, Seen.echoOf]; exact calm.echo n hn i (mem_univ _) j (mem_univ _) _ _ _ _ (e i) (e j) ▸ m, by
      rw [body]; exact (calm.entry n hn j (mem_univ _) _ _ (e j) i (mem_univ _)).symm⟩) (nx i)
  obtain ⟨c', r', p', at''⟩ := at'.toAll o (fun i => .online 0 (X i) fun j => tagsAt o K ((a i).phase 0).2 (fun j => Seen.echoOf (lqW (ora o) (Seen.whole G key n₀) univ u q₀ n j)) b₀ j i) _ _
    (fun i => (take_online (lv i)).trans (ev i)) fun i => ⟨(t' i).trans (ht i), depth_pos (mb i)⟩
  refine ⟨c', _, Eq.trans ?_ r', p'.trans pb, at'', fun j => ⟨(t' j).trans (ht j), (l' j).trans (lv j)⟩⟩
  simp only [pass, hw, hv, Word.body, Word.tags]; rfl
attribute [local irreducible] Goes in
theorem kept_stop {a : Answer G} {z H σ h x i rd due} {φ : β → Option ReadyBatch} {p : PostCommit G β} (hC : G.corrupt = ∅) (hm : a.mute = ∅)
    (e : ran o (toAll F 0 x) c = (fun _ => .nothing, c')) (hp : φ <$> (servedW (ora o) p).2 = .fail) :
    Ends o a z (lateKept rd (Seen.whole G key n₀) i (fun _ => 0) (some 0) p h x false due) H σ c (.inr (none, h), []) σ c' := by
  refine kept_served p ?_
  generalize (servedW (ora o) p).2 = p' at hp
  cases p' <;> cases hp
  rw [lateKept, late, _root_.map_bind]
  · refine (ends_give hC hm i false e).bind fun _ _ => ?_
    dsimp only
    rw [if_neg (by simp [sorted])]; exact .pure _
  all_goals nofun
end
/-- What a phase on attempt 0 needs of the points and pools, and what it gives: the end state, and lists that meet R. -/
def Phased (g : Oracles) (R : List Vals → Prop) : Prop := ∀ (key : KeyInfo) (u : Party T3 → OutputShares) (p : Party T3 → ReadyBatch) (K : ℕ → OutputShares),
  (∀ j, ∀ x ∈ read4, u j x = curve 1 (K · x) (T3.point j)) → (∀ j, (p j).A = 0) → (∀ i j, (p i).maskedKey = (p j).maskedKey) →
  (∀ d, (gvPoints (tb key) d (fun _ => some Live.fineBall) [0] (K 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp)) → (∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j) →
  (∀ j k, (u j (.nonce 0) k).2 = 0) → K 0 .key = 0 → ∀ (F : Form T3 Unit) (o : Tables T3) st (a : Answer T3) z rd i pub x c₀ c w, ora o = g → Seen.Keyed (fun _ => 0) st → a.mute = ∅ →
    ran o (toAll F 0 x) c₀ = (w, c) → Wave o (fun _ => 0) st key 4 u (waveQ₀ g p ⟨tb key, []⟩ [0] []) z 0 pub c w →
    ∃ c' b, c'.log.pub = pub ∧ At c' st [z] (tb key) b ∧ (∀ j, (b j).t = tb key ∧ (b j).live = true) ∧
      (∀ P : Config (layered F) → Prop, (∀ {γ : Type} (q : Net F γ) c y c', ran o q c = (y, c') → P c → P c') → P c → P c') ∧
      ∀ h H σ, ∃ got, R got ∧ Ends o a z (lateKept rd (tb key) i (fun _ => 0) (some 0) (signing (tb key) i (p i) [0] []) h x true none) H σ c₀ (.inr (none, h), got) σ c'
theorem wave_tidy (g : Oracles) (key : KeyInfo) (u : Party T3 → OutputShares) (p : Party T3 → ReadyBatch) {n}
    (hfly : ∀ m < n, ∀ j, ∃ s k, lqW g (tb key) univ u (waveQ₀ g p ⟨tb key, []⟩ [0] []) m j = .send s k) (j s k)
    (e : lqW g (tb key) univ u (waveQ₀ g p ⟨tb key, []⟩ [0] []) n j = .send s k) :
    Seen.Tidy s ∧ ([false, true, true, true, true, false].drop n).head? = some s.lists := by
  have ls (j) : Seen.Lists [false, true, true, true, true, false] (waveQ₀ g p ⟨tb key, []⟩ [0] [] j) := by
    have := (lists_signing (tb key) (mem_univ j) (p j) [0] []).bind (ks' := []) (f := fun _ => .done (none : Option ReadyBatch)) fun _ => rfl
    obtain ⟨k, e', -⟩ := signing_start (tb key) j (p j) [0] []
    rw [show (signing (tb key) j (p j) [0] [] >>= fun _ => .done (none : Option ReadyBatch)) = _ from e'] at this
    simp only [waveQ₀, waveQ, e']; exact this _
  have := lists_lqW g (tb key) univ u ls j n fun m v => hfly m v j
  rw [e] at this
  obtain ⟨b, ks, e₁, e₂, t, -⟩ := this
  exact ⟨t, by rw [e₁, e₂]; rfl⟩
attribute [local irreducible] Goes pickOffset in
theorem phased_none {g : Oracles} (hp : ∀ r A mu W τ, (Ask.offsets r A mu W).at g τ = none) : Phased g fun _ => True := by
  intro key u p K _ hA0 _ _ _ hnx _ F o st a z rd i pub x c₀ c w ho hK hm e b
  subst ho
  set g := ora o
  let t := tb key
  have hf : t.f = 1 := tb_f key
  set q₀ := waveQ₀ g p ⟨tb key, []⟩ [0] []
  have hq : ∀ j, EveryL (Calm1L t) AnyAsk (q₀ j) := fun j => (waveQ_facts t j (p j) [0] [] _).1
  have hk : ∀ j, Kinds (waveKinds t) (q₀ j) := fun j => (waveQ_facts t j (p j) [0] [] _).2
  let γ (n j) := heardAtW g t univ u q₀ n j
  have three : t.f + 1 ≤ #(univ : Finset (Party T3)) := by rw [hf]; show _ ≤ #(univ : Finset (Fin 3)); decide
  have zero (e) : codeword t.f (0 : Vals) e = 0 := by funext k; simp [codeword, curve]
  choose f₀ k₀ e₀ n₀ s₀ using fun j => open_lists g t j (p j) [0] [] (muAt g (p j) [])
  choose f₁ k₁ e₁ s₁ b₁ using fun j => wave_sends_two g t j (p j) [0] [] (muAt g (p j) []) (γ0 := γ 0 j)
  replace e₀ (j) : lqW g t univ u q₀ 0 j = _ := (lqW_walk ..).trans (e₀ j)
  replace e₁ (j) : lqW g t univ u q₀ 1 j = _ := (lqW_walk ..).trans (e₁ j)
  have t1 (j) : ((f₁ j).body (u j)).toCoordinator = 0 := by rw [b₁, hA0, signW_zero (hnx j)]; funext k; simp [cut]
  obtain ⟨c1, h1⟩ := fit_zero_some T3.point univ t.f
  have z1 : c1 0 = 0 := fit_zero_at _ _ trio_point_inj (fun a _ => trio_point_le a) _ three (fun _ _ => rfl) h1
  have g1 (j) : (γ 1 j).2 = fun _ => 0 := funext fun l => by rw [heardW_spread g t univ u q₀ (mem_univ l) (e₁ l) (s₁ l) j, t1, zero]
  choose f₂ k₂ e₂ s₂ b₂ using fun j => wave_sends_three g t j (p j) [0] [] (muAt g (p j) []) (γ0 := γ 0 j) (γ1 := γ 1 j) (c1 := c1) (by rw [g1]; exact h1)
  replace e₂ (j) : lqW g t univ u q₀ 2 j = _ := (lqW_walk ..).trans (e₂ j)
  have t2 (j l) : ((f₂ j).body (u j)).entry l = 0 := by rw [b₂, if_pos (show j ∈ t.parties from mem_univ j), z1]; funext k; simp [cat]
  have g2 (j) : (γ 2 j).2 = fun _ => 0 := funext fun l =>
    heardW_list g t univ u q₀ (E := fun _ => 0) (fun i => ⟨_, _, e₂ i, s₂ i, fun j => by rw [t2, ite_self]⟩) j (mem_univ l)
  have stop (j) : lqW g t univ u q₀ 3 j = .fail := by
    have a₁ : fit T3.point t.parties t.f (γ 1 j).2 = some c1 := by rw [g1]; exact h1
    have a₂ : fit T3.point t.parties t.f (γ 2 j).2 = some c1 := by rw [g2]; exact h1
    refine (lqW_walk ..).trans ?_
    show (walkLogW g (waveQ t j (p j) [0] [] _) [γ 0 j, γ 1 j, γ 2 j]).2 = _
    simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map,
      Function.comp_apply, a₁, a₂, Option.elim, waveLate_pure, require, hp]
    simp [PartySteps.bind, servedW]
  have hfly : ∀ n < 3, ∀ j, ∃ f k, lqW g t univ u q₀ n j = .send f k := fun n v j => by
    interval_cases n; exacts [⟨_, _, e₀ j⟩, ⟨_, _, e₁ j⟩, ⟨_, _, e₂ j⟩]
  have calm : LCalmW g t univ u q₀ 3 := lcalm_ofW t g u q₀ 3 hq (fun n hn j _ => hfly n hn j) fun n _ i _ j _ _ _ _ _ hi hj => align_ofW t g _ _ _ hq hk _ n i j hi hj
  have tidy (n) (hn : n < 3) (j s k) (e : lqW g t univ u q₀ n j = .send s k) : Seen.Tidy s ∧ ∀ j' s' k', lqW g t univ u q₀ n j' = .send s' k' → s'.lists = s.lists :=
    have w (j s k e) := wave_tidy g key u p (n := n) (fun m v => hfly m (by omega)) j s k e
    ⟨(w j s k e).1, fun j' s' k' e' => Option.some.inj ((w j' s' k' e').2.symm.trans (w j s k e).2)⟩
  have kd (n j) := kinds_lqW t g univ u q₀ _ hq hk n j
  have echo (n j f k) (v : n < 3) (e : lqW g t univ u q₀ n j = .send f k) : f.echo ≠ ∅ := by
    have := kd n j
    rw [e] at this
    obtain ⟨_, _, _, a, b, -⟩ := this
    interval_cases n <;> cases a <;> exact b ▸ (univ_nonempty_iff.2 ⟨i⟩).ne_empty
  obtain ⟨w₁, c₁, r₁, v₁⟩ := pass_round (o := o) hK calm (by decide) (tidy 0 (by decide)) (spread_of i (hfly 0 (by decide)) (kd 0)) (hfly 1 (by decide)) b
  obtain ⟨w₂, c₂, r₂, v₂⟩ := pass_round (o := o) hK calm (by decide) (tidy 1 (by decide)) (spread_of i (hfly 1 (by decide)) (kd 1)) (hfly 2 (by decide)) v₁
  obtain ⟨c₃, b₃, r₃, p₃, a₃, l₃⟩ := pass_quiet (o := o) hK calm (by decide) (tidy 2 (by decide)) (spread_of i (hfly 2 (by decide)) (kd 2)) stop v₂
  have said {n c w} (b : Wave (F := F) o (fun _ => 0) st key 4 u q₀ z n pub c w) : ∃ y : Party T3 → Party T3 → Mac,
      ∀ j, w j = .clear (Seen.bodyOf (lqW (ora o) t univ u q₀ n j) (u j)) (y j) := let ⟨_, _, _, _, v⟩ := b; ⟨_, fun j => (v j).1⟩
  obtain ⟨y₀, d₀⟩ := said b; obtain ⟨y₁, d₁⟩ := said v₁; obtain ⟨y₂, d₂⟩ := said v₂
  have sp (n f k) (v : n < 3) (e : lqW (ora o) t univ u q₀ n i = .send f k) : f.spread = true ↔ lateSpread univ (lqW (ora o) t univ u q₀ n) := by
    obtain ⟨f', k', a, -, b⟩ := calm.fly n v i (mem_univ i)
    cases e.symm.trans a; exact b
  obtain ⟨G₁, hG₁, y1⟩ : ∃ F, (if (f₁ i).lists then fit T3.point univ t.f fun _ => (0 : Vals) else some 0) = some F ∧ F 0 = 0 := by split_ifs; exacts [⟨_, h1, z1⟩, ⟨0, rfl, rfl⟩]
  obtain ⟨G₂, hG₂⟩ : ∃ F, (if (f₂ i).lists then fit T3.point univ t.f fun _ => (0 : Vals) else some 0) = some F := by split_ifs; exacts [⟨_, h1⟩, ⟨0, rfl⟩]
  refine ⟨c₃, b₃, p₃, a₃, l₃, fun P h v => h _ _ _ _ r₃ (h _ _ _ _ r₂ (h _ _ _ _ r₁ v)), fun h H σ => ⟨[(0 : ℕ → Vals) 0, G₁ 0, G₂ 0], trivial, ?_⟩⟩
  obtain ⟨kw, hkw, -⟩ := signing_start t i (p i) [0] []
  refine kept_step (φ := fun _ => none) (due := none) rfl hm e (s := f₀ i) (k := k₀ i) ((congrArg Prod.snd (served_map _ _)).symm.trans (Eq.trans (by
      simp only [lqW, lateAtW, q₀, waveQ₀, waveQ, t, hkw]; rfl) (e₀ i))) d₀ (echo 0 i _ _ (by decide) (e₀ i)) (fun _ => rfl) nofun
    (if_neg (by simp [n₀])) (s₀ i ▸ r₁) fun H₁ x₁ p₁ _ u₁ m₁ => ?_
  rw [if_neg (by simp [s₀])]
  refine kept_step (due := none) rfl hm u₁ (m₁.trans ((next_eq rfl (e₀ i) (sp 0 _ _ (by decide) (e₀ i))).trans (e₁ i))) d₁ (echo 1 i _ _ (by decide) (e₁ i))
    (pts := fun _ => 0) (fun j => by rw [if_pos (s₁ i), e₁]; exact (t1 j).symm) nofun hG₁ (s₁ i ▸ r₂) fun H₂ x₂ p₂ _ u₂ m₂ => ?_
  rw [if_pos (s₁ i), y1]
  refine kept_step rfl hm u₂ (m₂.trans ((next_eq rfl (e₁ i) (sp 1 _ _ (by decide) (e₁ i))).trans (e₂ i))) d₂ (echo 2 i _ _ (by decide) (e₂ i))
    (pts := fun _ => 0) (fun j => by rw [if_neg (by simp [s₂]), e₂]; exact (t2 j j).symm) (fun d hd j => by cases hd; exact (zero _).symm) hG₂ (s₂ i ▸ r₃)
    fun H₃ x₃ p₃ _ u₃ m₃ => ?_
  exact kept_stop rfl hm u₃ (m₃.trans ((next_eq rfl (e₂ i) (sp 2 _ _ (by decide) (e₂ i))).trans (stop i)))
attribute [local irreducible] Goes pickOffset least in
theorem phased_fine : Phased fineTable fun got => ∃ v₂ v₃ v₄ v₅ : Vals, (v₄ 0).1 = 1 ∧ v₅ = 0 ∧ got = [0, 0, v₂, v₃, v₄, v₅] := by
  intro key u p K onc hA hd hv hj hq c0 F o st a z rd i pub x c₀ c₇ w₇ ho hK hm e₇ b₇
  obtain ⟨hfly, calm, -⟩ := wave_data (key := key) u p onc hA hd hv hj hq c0
  let qW := waveQ₀ fineTable p ⟨tb key, []⟩ [0] []
  have kd (n j) := kinds_lqW (tb key) fineTable univ u qW _ (fun j => (waveQ_facts (tb key) j (p j) [0] [] _).1) (fun j => (waveQ_facts (tb key) j (p j) [0] [] _).2) n j
  have tidy (n) (hn : n ≤ 5) (j s k) (e : lqW fineTable (tb key) univ u qW n j = .send s k) :
      Seen.Tidy s ∧ ∀ j' s' k', lqW fineTable (tb key) univ u qW n j' = .send s' k' → s'.lists = s.lists :=
    have w (j s k e) := wave_tidy fineTable key u p (n := n) (fun m v => hfly m (by omega)) j s k e
    ⟨(w j s k e).1, fun j' s' k' e' => Option.some.inj ((w j' s' k' e').2.symm.trans (w j s k e).2)⟩
  have round (n) (hn : n < 5) {sp e ks} (hs : (waveKinds (tb key)).drop n = (e, sp) :: ks) {pub c w} (b : Wave (F := F) o (fun _ => 0) st key 4 u qW z n pub c w) :=
    pass_round (o := o) hK (ho ▸ calm) hn (ho ▸ tidy n hn.le) (ho ▸ spread_of (q := lqW fineTable (tb key) univ u qW n) i (hfly n hn.le) fun j => hs ▸ kd n j) (ho ▸ hfly (n + 1) hn) b
  obtain ⟨w₈, c₈, e₈, b₈⟩ := round 0 (by decide) rfl b₇
  obtain ⟨w₉, c₉, e₉, b₉⟩ := round 1 (by decide) rfl b₈
  obtain ⟨wa, ca, ea, ba⟩ := round 2 (by decide) rfl b₉
  obtain ⟨wb, cb, eb, bb⟩ := round 3 (by decide) rfl ba
  obtain ⟨wc, cc, ec, bc⟩ := round 4 (by decide) rfl bb
  have said {n pub c w} (b : Wave (F := F) o (fun _ => 0) st key 4 u qW z n pub c w) : ∃ y : Party T3 → Party T3 → Mac,
      ∀ j, w j = .clear (Seen.bodyOf (lqW fineTable (tb key) univ u qW n j) (u j)) (y j) := let ⟨_, _, _, _, v⟩ := b; ⟨_, fun j => ho ▸ (v j).1⟩
  obtain ⟨y₇, v₇⟩ := said b₇; obtain ⟨y₈, v₈⟩ := said b₈; obtain ⟨y₉, v₉⟩ := said b₉; obtain ⟨ya, va⟩ := said ba; obtain ⟨yb, vb⟩ := said bb; obtain ⟨yc, vc⟩ := said bc
  obtain ⟨pc, ac, vv, atc, sc⟩ := bc
  have three : 1 + 1 ≤ #(univ : Finset (Party T3)) := by show _ ≤ #(univ : Finset (Fin 3)); decide
  have hgo (j) : WaveGo fineTable (fun j => (0, u j)) p ⟨tb key, []⟩ [0] [] j :=
    wave_fits_fine (tb key) univ u p (fun j => muAt fineTable (p j) []) [] (fun _ => rfl) (subset_univ _) trio_point_inj (fun a _ => trio_point_le a)
      (by rw [tb_f]; exact three) hA (X := (K · (.nonce 0))) (C := (K · (.noise 0))) (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4])) (fun j => hd j i)
      (fun j _ => by rw [tb_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) (hv _) hj _ (fun _ => rfl) j
  have zl (j) (_ : j ∈ univ) : zPoints (u j) = curve 1 (fun m => zPoints (K m)) (T3.point j) := lin_keep lin_zPoints z_reads (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have z0 : cz 0 = 0 := by
    rw [fit_unique trio_point_inj (fun a _ => trio_point_le a) three hcz zl 0 (Nat.zero_le _)]
    refine z_at _ (fun k => ?_) c0
    have e := fit_unique (x := T3.point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) (f := 1) three (l := fun _ => (0 : Vals))
      (c' := fun m => ofQ fun k => (K m (.nonce 0) k).2) (fit_zero_some _ _ _).choose_spec (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
        have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
        rw [vals_curve_snd] at this ⊢
        exact (hq j k).symm.trans this)) 0 (Nat.zero_le _)
    exact congrArg (fun v => (v k).2) (e.symm.trans (fit_zero_at T3.point univ trio_point_inj (fun a _ => trio_point_le a) 1 three
      (fun _ _ => rfl) (fit_zero_some _ _ _).choose_spec))
  have hub (h H σ) := kept_hub (a := a) (z := z) (H := H) (σ := σ) (i := i) (h := h) (rd := rd) hm ho (fun j => (0, u j)) p hA hq hgo hcz
    (c := fun n => [c₇, c₈, c₉, ca, cb, cc].getD n cc) (w := fun n => [w₇, w₈, w₉, wa, wb, wc].getD n wc)
    (y := fun n => [y₇, y₈, y₉, ya, yb, yc].getD n yc) e₇ (fun n v => by interval_cases n; exacts [v₇, v₈, v₉, va, vb, vc]) fun n v => by
      interval_cases n; exacts [e₈, e₉, ea, eb, ec]
  refine ⟨cc, ac, pc, atc, fun j => ⟨(sc j).2.1, (sc j).2.2.1⟩, fun P h v => h _ _ _ _ ec (h _ _ _ _ eb (h _ _ _ _ ea (h _ _ _ _ e₉ (h _ _ _ _ e₈ v)))), fun h H σ => ?_⟩
  obtain ⟨v₂, v₃, v₄, acc, g⟩ := hub h H σ
  exact ⟨_, ⟨v₂, v₃, v₄, _, acc, z0, rfl⟩, g⟩
end MoulinMajority.Sealed.Identify
