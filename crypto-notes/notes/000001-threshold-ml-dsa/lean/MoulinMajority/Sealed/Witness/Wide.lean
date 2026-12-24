import MoulinMajority.Sealed.Witness.Late
import MoulinMajority.Witness.Runs.Find2Calm
/-! # The batch under the network, at any dithers and beside corrupt parties whose streams are 0 -/
noncomputable section
namespace MoulinMajority.Sealed.Seen.Wide
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinMajority.Witness (servedW servedLog L V D own' nextBody Calm lq lqW LCalm LCalmW lateSpread lateView lateGot batchQ EveryL Served AnyAsk Kinds Calm1L)
open Moulin.Engine (nth)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' β : Type} {F : Form G V'} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {n₀ : ℕ} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {N n d : ℕ} {c : Config (layered F)} {pub : (types G V').Pub}
  {u : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)} {x : Dig × (Party G → Word G)}

/-- The tables give the dithers d, and the streams with corrupt parties are 0. -/
def Drawn (o : Tables G) (T : Table G) (d : ℕ → Pair) : Prop := (∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧
  (∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = d c) ∧ nth (fun c : Fin 64 => d c) = d
theorem coins_eq {d} (hδ : Drawn o T d) (a : Proc G) (i s salt) (h : a.depth = 1 ∧ i ∈ a.t.rounders) : nth (eval (wants o i s) (a.coins i salt) i) = d := by
  unfold Proc.coins
  rw [if_pos h, eval_bind, eval_map, eval_each]
  exact (congrArg nth (funext fun c => by rw [eval_map]; exact hδ.2.1 ..)).trans hδ.2.2
variable (G key n₀ T δ) in
def ownAt (n : ℕ) (j : Party G) : PartyState G := if n = 1 then ⟨fun k => (T j k, T k j), 0, 0⟩ else own' (whole G key n₀) T δ j
variable (G key n₀ T δ r) in
def Early (n : ℕ) (j : Party G) (m : Memory G) : Prop := let t := whole G key n₀
  ∃ a s k, m = { batch := some a } ∧ a.party = j ∧ a.transcript.task = t ∧ a.transcript.past.reverse.tail = (L t T δ r n).tail ∧
    a.transcript.past.length = n ∧ a.own = ownAt G key n₀ T δ n j ∧ Witness.after t j (L t T δ r n) = .send s k ∧ On a s k
variable (G key n₀ T δ r) in
def bodies (n : ℕ) : Party G → Message G := nextBody (whole G key n₀) (own' (whole G key n₀) T δ) (L (whole G key n₀) T δ r n)
variable (G key n₀ T δ r) in
def echoes (n : ℕ) (j : Party G) : Finset (Party G) := echoOf (Witness.after (whole G key n₀) j (L (whole G key n₀) T δ r n))
theorem Early.waits {j} {a : Proc G} (h : Early G key n₀ T δ r n j a.memory) : a.waits = true := by
  obtain ⟨x, s, k, e, -, -, -, -, -, -, hon⟩ := h; simp [Proc.waits, e, hon.1]
theorem narrow_after (hE : ∀ i, Each Narrow ((whole G key n₀).plan.engine (whole G key n₀) i)) (hn : 2 ≤ n) (j) :
    Each Narrow (Witness.after (whole G key n₀) j (L (whole G key n₀) T δ r n)) := by
  have len := Witness.L_length (whole G key n₀) T δ r n
  unfold Witness.after
  generalize L (whole G key n₀) T δ r n = l at len
  match l, len with
  | x :: y :: γ, _ =>
    have : ((whole G key n₀).plan.party (whole G key n₀) j).after (((x :: y :: γ).map fun r => (r, r.list))) =
        ((whole G key n₀).plan.engine (whole G key n₀) j).after (γ.map fun r => (r, r.list)) := rfl
    rw [this]; exact each_after (hE j) _
  | [], e | [_], e => simp at e; omega
section
variable {th rid : Dig} {w : Party G → Word G} {a : Party G → Proc G}
attribute [local irreducible] Plan.engine
/-- The inner step on reply n + 1. -/
theorem early_inner (hK : Keyed K st) (hδ : Drawn o T (δ (whole G key n₀).roundingRow)) (calm : Calm (whole G key n₀) T δ r N)
    (hr : ∀ n, (r n).request.1 = []) (h0 : n ≠ 0) (hn : n < N) {i} {p : Proc G} (sp : p.t = whole G key n₀ ∧ p.depth = n) (h : Early G key n₀ T δ r n i p.memory) (th') : let t := whole G key n₀
    ∃ a' : Batch G, a'.party = i ∧ a'.transcript.task = t ∧ a'.transcript.past.reverse.tail = (L t T δ r (n + 1)).tail ∧ a'.transcript.past.length = n + 1 ∧
      a'.own = own' t T δ i ∧ p.memory.phases = (fun _ => none) ∧
      let z := eval (needsAt o i (st i) rid th th') (Sessions.step (V := V') F.level i (st i).1 (eval (wants o i (st i)) (p.coins i (r n).sid)) p.memory 0
        (.inr (.reply (common t false (bodies G key n₀ T δ r n) (r n)) (handedTo t false (bodies G key n₀ T δ r n) i)
          fun j => tagsAt o K th (echoes G key n₀ T δ r n) (bodies G key n₀ T δ r n) j i)))
      (∀ s k, Witness.after t i (L t T δ r (n + 1)) = .send s k → let y := eval (needsAt o i (st i) rid th th') (send t false a' (.send s k))
        z = (y.1, { batch := some y.2 })) ∧
      ∀ κ, Witness.after t i (L t T δ r (n + 1)) = .done κ → z = eval (needsAt o i (st i) rid th th') (Sessions.commit i (st i).1 p.memory a' κ) := by
  intro t
  obtain ⟨x, s, k, e, hi, ht, tl, len, ow, af, hon⟩ := h
  have body (j s k) (e : Witness.after t j (L t T δ r n) = .send s k) : bodies G key n₀ T δ r n j = s.body (own' t T δ j) := by simp only [bodies, nextBody, t, e]
  have cm : common t false (bodies G key n₀ T δ r n) (r n) = (V t T δ r n).broadcast := rfl
  have nx : k (common t false (bodies G key n₀ T δ r n) (r n)) (common t false (bodies G key n₀ T δ r n) (r n)).list = Witness.after t i (L t T δ r (n + 1)) := by
    rw [Witness.after_succ, af, cm]; exact (PartySteps.after_nil _).symm
  have own : bodies G key n₀ T δ r n i = s.body x.own := by
    rw [body i s k af, ow, ownAt]; split_ifs with u
    · subst u
      obtain ⟨k', u⟩ := Witness.after_one t T δ r i rfl
      cases af.symm.trans u; rfl
    · rfl
  obtain ⟨s₁, k₁, e₁, sp', -⟩ := calm.fly n hn i (mem_univ _)
  cases af.symm.trans e₁
  have lst (j) : (common t false (bodies G key n₀ T δ r n) (r n)).list j = (bodies G key n₀ T δ r n j).entry j := if_pos ⟨mem_univ j, nofun⟩
  have := early_step (V := V') (o := o) (level := F.level) (sh := (st i).1) (c := eval (wants o i (st i)) (p.coins i (r n).sid)) (rid := rid) (th := th) (th' := th')
    (r := common t false (bodies G key n₀ T δ r n) (r n)) (handed := handedTo t false (bodies G key n₀ T δ r n) i) (E := echoes G key n₀ T δ r n)
    hK e hi hon (hr n) sp' own (lst i) (fun j m => ?_) (w := own' t T δ i) ?_
  · rw [nx, ht] at this
    refine ⟨⟨x.party, ⟨t, common t false (bodies G key n₀ T δ r n) (r n) :: x.transcript.past⟩, own' t T δ i, x.log, none, x.result⟩, hi, rfl, ?_, congrArg (· + 1) len, rfl, by rw [e], this⟩
    have ne : x.transcript.past.reverse ≠ [] := fun u => h0 (by rw [← len, ← List.length_reverse, u]; rfl)
    have ne' : L t T δ r n ≠ [] := fun u => h0 (by rw [← Witness.L_length t T δ r n, u]; rfl)
    rw [List.reverse_cons, List.tail_append_of_ne_nil ne, tl, Witness.L_succ, List.tail_append_of_ne_nil ne', cm]
  · obtain ⟨s', k', e', -, -⟩ := calm.fly n hn j (mem_univ _)
    refine ⟨by simp only [echoes, echoOf, show Witness.after (whole G key n₀) j _ = _ from e', ← calm.echo n hn i (mem_univ _) j (mem_univ _) _ _ _ _ af e', m], ?_⟩
    rw [lst, body j s' k' e']
    by_cases u : n = 1
    · subst u
      obtain ⟨_, u⟩ := Witness.after_one t T δ r j rfl
      cases e'.symm.trans u; rfl
    · rw [← calm.entry n hn j (mem_univ _) _ _ e' i, Witness.own_ge_twoC t T δ r hδ.1 (by omega) j rfl]
  · rw [ht, len, ow, ownAt, Task.hands_plain rfl]
    by_cases u : n = 1
    · subst u
      simp only [if_true]
      refine congrArg₂ (PartyState.mk _) (funext₂ fun b j => ?_) ?_
      · show _ = (nextBody t _ (L t T δ r 1) j).deal b i
        rw [Witness.nextBody_one t T δ r _ j rfl]; rfl
      · show Witness.dithOf t δ i = _
        simp only [Witness.dithOf, true_and]
        split_ifs with v
        · exact (coins_eq hδ p i _ _ ⟨sp.2, sp.1 ▸ v.1⟩).symm
        · rfl
    · simp only [u, if_false, false_and]; rfl
variable (o K st dec key n₀ T δ r) in
/-- The state after n replies, before the commit point. -/
def Before (n : ℕ) (pub : (types G V').Pub) (c : Config (layered F)) (x : Dig × (Party G → Word G)) : Prop := c.log.pub = pub ∧ ∃ a rid,
  Round (st := st) c (whole G key n₀) a rid x.1 n (Early G key n₀ T δ r n) ∧
    Carried o K dec x.1 n x.2 (bodies G key n₀ T δ r n) (tagsAt o K x.1 (echoes G key n₀ T δ r n) (bodies G key n₀ T δ r n))
/-- The premises on the tables, the code and the course of the batch. -/
structure Fair (F : Form G V') (o : Tables G) (K) (st : Party G → Store G) (dec) (key : KeyInfo) (n₀ : ℕ) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (N : ℕ) : Prop where
  (keyed : Keyed K st) (dith : Drawn o T (δ (whole G key n₀).roundingRow)) (streams : ∀ k a b, o (.inr (.streams k a b)) = T a b)
  (calm : Calm (whole G key n₀) T δ r N) (bare : ∀ n, (r n).request.1 = []) (wire : F.wire.Undoes dec)
  (engine : ∀ i, Each Narrow ((whole G key n₀).plan.engine (whole G key n₀) i)) (load : ∀ i word told, Each Narrow (openMaskedKey (whole G key n₀) i key word told))
  (admits : ∀ i, Admits i (st i).1 (whole G key n₀))
theorem before_step (h : Fair F o K st dec key n₀ T δ r N) {pub x} (h0 : n ≠ 0) (hn : n + 1 < N) (b : Before o K st dec key n₀ T δ r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key n₀) false (r n) x) c = (x', c') ∧ Before o K st dec key n₀ T δ r (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => h.calm.fly (n + 1) hn j (mem_univ _)
  choose a' hi ht tl len ow _ z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.dith h.calm h.bare h0 (by omega) ⟨(sa i).1.task, (sa i).1.depth⟩ (sa i).2 th'
  have body (j) : bodies G key n₀ T δ r (n + 1) j = (s j).body (own' (whole G key n₀) T δ j) := by simp only [bodies, nextBody, e]
  obtain ⟨th', w', c', b', r', p', at'', st', car', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodies G key n₀ T δ r (n + 1) i)) (y' := fun th' => tagsAt o K th' (echoes G key n₀ T δ r (n + 1)) (bodies G key n₀ T δ r (n + 1)))
    (m := fun th' i => { batch := some { a' i th' with wait := some (k i), log := (s i, (s i).body (a' i th').own) :: (a' i th').log } })
    (fun th' i => ((z i th').1 _ _ (e i)).trans (by
      rw [sent h.keyed false (hi i th') (E := echoes G key n₀ T δ r (n + 1)) (b := bodies G key n₀ T δ r (n + 1)) (by simp only [echoes, echoOf, e]) (by rw [body, ow])]))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by have := narrow_after (T := T) (δ := δ) (r := r) h.engine (n := n + 1) (by omega) i; rw [e] at this; rw [body]; exact this.1 _⟩)
  refine ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, _, s j, k j, (st' j).2.1, hi j th', ht j th', tl j th', len j th', ?_, e j, rfl, rfl⟩⟩, car' fun _ => rfl⟩
  rw [ownAt, if_neg (by omega)]; exact ow j th'
theorem before_steps (h : Fair F o K st dec key n₀ T δ r N) {pub} : ∀ (k n : ℕ) {c : Config (layered F)} {x}, n ≠ 0 → n + k < N → Before o K st dec key n₀ T δ r n pub c x →
    ∃ x' c', ran o (relays F dec (whole G key n₀) r k n x) c = (x', c') ∧ Before o K st dec key n₀ T δ r (n + k) pub c' x'
  | 0, _, c, x, _, _, b => ⟨x, c, rfl, b⟩
  | k + 1, n, _, _, h0, hn, b => by
    obtain ⟨x', c', e, b'⟩ := before_step h h0 (by omega) b
    obtain ⟨x'', c'', e', b''⟩ := before_steps h k (n + 1) (Nat.succ_ne_zero _) (by omega) b'
    exact ⟨x'', c'', (ran_then o e).trans e', by rwa [Nat.add_right_comm] at b''⟩
theorem before_one (h : Fair F o K st dec key n₀ T δ r N) (pub) (twin : Option (Party G)) (ht : ∀ i ∈ twin, i.val = 0) :
    ∃ th u y c c₀ w c', ran o (greet F (whole G key n₀)) ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ = ((th, u, y), c) ∧ ran o (split F u y twin) c = ((), c₀) ∧
    ran o (toAll F 0 fun _ => .first u fun _ => y) c₀ = (w, c') ∧ Before o K st dec key n₀ T δ r 1 pub c' (th, w) ∧ ∀ i ∈ twin, Twinned c' i := by
  obtain ⟨c, e, p, at', p₁, -⟩ := greet_ran (D := F) (o := o) (pub := pub) h.admits
  choose k ek using fun j => Witness.after_one (whole G key n₀) T δ r j rfl
  choose u v eb using fun j => eval_begin (D := F) (o := o) rfl (h.admits j) h.streams rfl (ek j)
  generalize hu : (fun i => (fresh o st (whole G key n₀) i).nonce) = nn at e eb
  generalize hy : (o (.inr (.hash (.part 0 0 none))) : Dig) = y at e eb
  generalize hr : (o (.inr (.hash (.rid (whole G key n₀) nn))) : Dig) = rid at e eb
  obtain ⟨c₀, e₀, p₀, at₀, tw⟩ : ∃ c₀, ran o (split F nn y twin) c = ((), c₀) ∧ c₀.log.pub = c.log.pub ∧ At c₀ st [] (whole G key n₀) (fresh o st (whole G key n₀)) ∧
      ∀ i ∈ twin, 0 ∈ ages c₀.log i rid ∧ ∃ z n, .step i 0 (.inr (.give 1 .stop)) (.sealed z, some (whole G key n₀, rid, n)) [] ∈ c₀.log.events := by
    obtain _ | i := twin
    · exact ⟨c, rfl, rfl, at', nofun⟩
    have off (d : Desk G V') (x) : ({ d with procs := update d.procs 1 x } : Desk G V').procs 0 = d.procs 0 := by simp
    have at₁ (d : Desk G V') (x) : ({ d with procs := update d.procs 1 x } : Desk G V').procs 1 = x := by simp
    obtain ⟨c₁, e₁, l₁, s₁, a₁⟩ := at'.aside (o := o) (ht i rfl) (.copy 0 1) (y := (.nothing, none))
      (d := { (c.state i).2 with procs := update (c.state i).2.procs 1 (some (fresh o st (whole G key n₀) i)) })
      (by simp only [stepAt, Desk.step, eval_pure, p₁ i, if_true, (at'.state i).2.2]) ⟨(at'.state i).2.1, (off (c.state i).2 _).trans (at'.state i).2.2⟩ nofun
    have q₁ : (c₁.state i).2.procs 1 = some (fresh o st (whole G key n₀) i) := by rw [s₁]; exact at₁ ..
    obtain ⟨c₂, e₂, l₂, s₂, a₂⟩ := a₁.aside (o := o) (ht i rfl) _ (give_one (x := .first nn fun _ => y) q₁ (by
      rw [(a₁.state i).1]; exact (take_first (by rfl) (by rfl)).trans (eb i)) one_ne_zero) ⟨(a₁.state i).2.1, (off (c₁.state i).2 _).trans (a₁.state i).2.2⟩ (by rintro _ ⟨⟩; rfl)
    have q₂ := (congrArg (·.procs 1) s₂).trans (at₁ ..)
    obtain ⟨b, q₂, lv, wt, cm, dp, tk, rd⟩ : ∃ b : Proc G, (c₂.state i).2.procs 1 = some b ∧ b.live = true ∧ b.waits = true ∧
        ¬ ((b.memory.phases 0).isSome ∨ commits b.memory) ∧ b.depth ≠ 0 ∧ b.t = whole G key n₀ ∧ b.rid = rid :=
      ⟨_, q₂, rfl, rfl, by simp [commits, dealt], one_ne_zero, rfl, rfl⟩
    obtain ⟨z, ez⟩ := take_stop (F := F) (wants o i (c₂.state i).1) i (c₂.state i).1.1 (c₂.state i).2.armed lv wt cm
    obtain ⟨c₃, e₃, l₃, -, a₃⟩ := a₂.aside (o := o) (ht i rfl) _ (give_one (x := .stop) q₂ ez dp) ⟨(a₂.state i).2.1, (off (c₂.state i).2 _).trans (a₂.state i).2.2⟩ (by rintro _ ⟨⟩; exact tk)
    refine ⟨c₃, (ran_then o e₁).trans ((ran_then o e₂).trans ((ran_then o e₃).trans rfl)), by rw [l₃, l₂, l₁]; rfl, a₃, ?_⟩
    rintro _ ⟨⟩
    refine ⟨?_, z, b.age, by rw [l₃, ← tk, ← rd]; exact .head _⟩
    rw [l₃, l₂]
    exact List.mem_filterMap.2 ⟨_, .tail _ (.head _), by simp [fresh, Proc.depth]⟩
  obtain ⟨c', e', p', at''⟩ := at₀.toAll o (fun _ => .first _ _) _ _ (fun i => (take_first (by rfl) (by rfl)).trans (eb i))
    fun i => ⟨rfl, one_ne_zero⟩
  have ev := at₀.events o (fun _ => .first _ _) _ _ (fun i => (take_first (by rfl) (by rfl)).trans (eb i)) fun i => one_ne_zero
  rw [e'] at ev
  refine ⟨_, _, _, c, c₀, _, c', e, e₀, e', ⟨p'.trans (p₀.trans p), _, _, ⟨at'', fun j => ⟨⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, _, _, k j, rfl, rfl, rfl, rfl, rfl, rfl, ek j, rfl, rfl⟩⟩,
    fun j => (if_pos rfl).mpr ⟨⟨u j, v j, ?_⟩, if_neg (by simp only [echoes, echoOf, ek]; exact notMem_empty _)⟩⟩, fun i m => ?_⟩
  · simp only [bodies, nextBody, ek]; rfl
  · obtain ⟨z₀, z, n, m⟩ := tw i m
    refine ⟨z, _, rid, n, by rw [ev]; exact List.mem_append_right _ m, ?_⟩
    rw [ages_round c₀.log c'.log 0 _ _ ev]
    simp [Option.filter, fresh, z₀]
end
theorem commit_round (h : Fair F o K st dec key n₀ T δ r (n + 1)) (h0 : n ≠ 0) {κ : Party G → PrepResult G}
    (done : ∀ j, Witness.after (whole G key n₀) j (L (whole G key n₀) T δ r (n + 1)) = .done (κ j))
    (hu : ∀ j, u j = update ((κ j).out j (own' (whole G key n₀) T δ j) + Pi.single .pad (padOver j univ (own' (whole G key n₀) T δ j).streams .online)) .key
      ((share (st j).1 (whole G key n₀) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (whole G key n₀) key (D (whole G key n₀) T δ r (n + 1)) (κ j).revealed j)
    (b : Before o K st dec key n₀ T δ r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key n₀) false (r n) x) c = (x', c') ∧ After o K st dec key n₀ u q₀ 0 (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (whole G key n₀) key (D (whole G key n₀) T δ r (n + 1)) (κ j).revealed j
  have e₀ (j) : lq (ora o) (whole G key n₀) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, hq, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.dith h.calm h.bare h0 (by omega) ⟨(sa i).1.task, (sa i).1.depth⟩ (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (D (whole G key n₀) T δ r (n + 1)).reply 4 := by
    have (l : List (Broadcast G)) : l.getD 3 {} = l.tail.getD 2 {} := by cases l <;> rfl
    simp only [Transcript.reply, D, List.reverse_reverse]; rw [this, this, tl]
  obtain ⟨th', w', c', b', r', p', at'', st', car', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 i) (u i)))
    (y' := fun th' => tagsAt o K th' (fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
    (m := fun th' i => ⟨some (a' i th'), update (a i).memory.phases 0 (some ⟨i, (a' i th').transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (commit_step h.keyed (ht i th') (w := u i)
      (E := fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) (b := fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
      (by rw [hu, ow]) (by rw [word]; exact e i) (by simp only [e₀, echoOf]) (by simp only [e₀, bodyOf])))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by
      have : Each Narrow (PartySteps.send (s i) (k i)) := e i ▸ Each.bind (h.load i _ _) fun _ => trivial
      simp only [e₀, bodyOf]; exact this.1 _⟩)
  exact ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, by
    rw [(st' j).2.1]; refine ⟨_, _, s j, k j, rfl, put_at .., ?_⟩; exact ⟨by simp [ph j th'], rfl, rfl, ht j th', e₀ j, rfl, rfl⟩⟩⟩, car' fun _ => rfl⟩
theorem sign_round (hK : Keyed K st) {a rid th p ts msg l} (hl : ∀ i, holding G V' F.level ((st i).1.map (·.2.1)) key = holding G V' F.level l key) {z : Request (types G V')}
    (hz : z = ⟨holding G V' F.level l key, univ, msg, .attempts ts⟩) (at' : At c st [z] (whole G key n₀) a)
    (sa : ∀ j, Stand (whole G key n₀) rid th d (a j) ∧ Ready key n₀ u p j (a j).memory)
    (hts : ∀ j, ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, (p j).image τ ≠ none)
    (hq : ∀ j, ∃ s k, lqW (ora o) (whole G key n₀) univ u q₀ 0 j = .send s k ∧
      (servedW (ora o) ((fun _ => none) <$> signing (whole G key n₀) j (p j) ts msg : PostCommit G (Option ReadyBatch))).2 = .send s k) :
    ∃ w c', ran o (toAll F 0 fun _ => .sign 0 z) c = (w, c') ∧ Wave o K st key n₀ u q₀ z 0 c.log.pub c' w := by
  choose s k e e' using hq
  choose a₀ y hb hp h1 ow ht res using fun j => (sa j).2
  choose m ev mb y' my yi yo yon using fun i => eval_sign (D := F) (E := fun j => echoOf (lqW (ora o) (whole G key n₀) univ u q₀ 0 j))
    (b := fun j => bodyOf (lqW (ora o) (whole G key n₀) univ u q₀ 0 j) (u j)) hK (hb i) (hp i) (h1 i) (ht i) (res i) (hts i) (e' i)
    (by simp only [e, echoOf]) (by simp only [e, bodyOf, ow])
  simp only [hl, ← hz] at ev
  obtain ⟨c', r', p', at''⟩ := at'.toAll o (fun _ => .sign 0 z) _ _ (fun i => (take_sign (sa i).1.live ⟨by simp [ready, hp, res], .head _⟩).trans (ev i)) fun i => ⟨(sa i).1.task, depth_pos (mb i)⟩
  exact ⟨_, c', r', p', _, o (.inr (.hash (.opening th ts msg))), at'', fun j => ⟨by dsimp only; rw [(sa j).1.th], (sa j).1.task, (sa j).1.live, by simp only [update_self]; rw [(sa j).1.th],
    _, _, s j, k j, mb j, my j, yi j, (yo j).trans (ow j), e j, yon j⟩⟩
end MoulinMajority.Sealed.Seen.Wide
