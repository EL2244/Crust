import MoulinHelped.Sealed.Witness.Inner
import MoulinHelped.Witness.Runs.OwnAt
import MoulinHelped.Witness.Runs.Half
import MoulinHelped.Witness.Runs.Load
import MoulinHelped.Witness.Runs.LateHalf
import MoulinHelped.Witness.Runs.BatchNfRun
/-! # The batch and its load under the network -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinHelped.Witness (servedW servedLog L V D own' nextBody Calm lq LCalm lateSpread lateView lateGot batchQ EveryL Served Kinds)
open Moulin.Engine (nth)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' β : Type} {F : Form G V'} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {n₀ : ℕ × Finset ℕ} {T : Table G} {r : ℕ → Broadcast G} {N n : ℕ} {th rid : Dig} {w : Party G → Word G} {c : Config (layered F)} {a : Party G → Proc G}

abbrev none' : Row → ℕ → Pair := fun _ => 0
abbrev whole (G : Setup) (key : KeyInfo) (n : ℕ × Finset ℕ) : Task G := .batch univ key ⟨n.1, 0, 0, n.2⟩
def bodyOf {O Q : Type} {R : Q → Type} (p : PartySteps G O Q R β) (x : O) : Message G := match p with | .send s _ => s.body x | _ => {}
def echoOf {O Q : Type} {R : Q → Type} (p : PartySteps G O Q R β) : Finset (Party G) := match p with | .send s _ => s.echo | _ => ∅
theorem each_after {O Q : Type} {R : Q → Type} {P} {p : PartySteps G O Q R β} (h : Each P p) (γ) : Each P (p.after γ) := by
  induction γ generalizing p with
  | nil => rwa [PartySteps.after_nil]
  | cons x γ ih =>
    cases p with
    | send m k => exact ih (h.2 x.1 x.2)
    | _ => simpa using h
theorem each_served {P} {p : PostCommit G β} (g) (h : Each P p) : Each P (servedW g p).2 := by
  induction p with
  | ask x k ih => exact ih _ (h _)
  | _ => exact h
theorem served_same (g) {P} {p : PostCommit G β} (h : EveryL P Served p) : (servedLog g p).2 = (servedW g p).2 := by
  induction p with
  | ask x k ih => cases x <;> first | exact ih _ (h.2 _) | exact h.1.elim
  | _ => rfl
theorem coins_zero (hδ : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) (a : Proc G) (i s salt) : eval (wants o i s) (a.coins i salt) = 0 := by
  unfold Proc.coins; split_ifs
  · rw [eval_bind, eval_map, eval_each]; funext j c; rw [eval_map]; exact hδ ..
  · rfl
/-- What the round leaves for the next one. -/
structure Round (c : Config (layered F)) (t : Task G) (a : Party G → Proc G) (rid th : Dig) (d : ℕ) (P : Party G → Memory G → Prop) : Prop where
  (at' : At c st [] t a) (stand : ∀ j, Stand t rid th d (a j) ∧ P j (a j).memory)
variable (G key n₀ T) in
def ownAt (n : ℕ) (j : Party G) : PartyState G := if n = 1 then ⟨fun k => (T j k, T k j), 0, 0⟩ else own' (whole G key n₀) T none' j
variable (G key n₀ T r) in
def Early (n : ℕ) (j : Party G) (m : Memory G) : Prop := let t := whole G key n₀
  ∃ a s k, m = { batch := some a } ∧ a.party = j ∧ a.transcript.task = t ∧ a.transcript.past.reverse.tail = (L t T none' r n).tail ∧
    a.transcript.past.length = n ∧ a.own = ownAt G key n₀ T n j ∧ Witness.after t j (L t T none' r n) = .send s k ∧ On a s k
variable (G key n₀ T r) in
def bodies (n : ℕ) : Party G → Message G := nextBody (whole G key n₀) (own' (whole G key n₀) T none') (L (whole G key n₀) T none' r n)
variable (G key n₀ T r) in
def echoes (n : ℕ) (j : Party G) : Finset (Party G) := echoOf (Witness.after (whole G key n₀) j (L (whole G key n₀) T none' r n))
theorem Early.waits {j} {a : Proc G} (h : Early G key n₀ T r n j a.memory) : a.waits = true := by
  obtain ⟨x, s, k, e, -, -, -, -, -, -, hon⟩ := h; simp [Proc.waits, e, hon.1]
theorem narrow_after (hE : ∀ i, Each Narrow ((whole G key n₀).plan.engine (whole G key n₀) i)) (hn : 2 ≤ n) (j) :
    Each Narrow (Witness.after (whole G key n₀) j (L (whole G key n₀) T none' r n)) := by
  have len := Witness.L_length (whole G key n₀) T none' r n
  unfold Witness.after
  generalize L (whole G key n₀) T none' r n = l at len
  match l, len with
  | x :: y :: γ, _ =>
    have : ((whole G key n₀).plan.party (whole G key n₀) j).after (((x :: y :: γ).map fun r => (r, r.list))) =
        ((whole G key n₀).plan.engine (whole G key n₀) j).after (γ.map fun r => (r, r.list)) := rfl
    rw [this]; exact each_after (hE j) _
  | [], e | [_], e => simp at e; omega
attribute [local irreducible] Plan.engine
/-- The inner step on reply n + 1. -/
theorem early_inner (hK : Keyed K st) (hC : G.corrupt = ∅) (hδ : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) (calm : Calm (whole G key n₀) T none' r N)
    (hr : ∀ n, (r n).request.1 = []) (h0 : n ≠ 0) (hn : n < N) {i} {p : Proc G} (h : Early G key n₀ T r n i p.memory) (th') : let t := whole G key n₀
    ∃ a' : Batch G, a'.party = i ∧ a'.transcript.task = t ∧ a'.transcript.past.reverse.tail = (L t T none' r (n + 1)).tail ∧ a'.transcript.past.length = n + 1 ∧
      a'.own = own' t T none' i ∧ p.memory.phases = (fun _ => none) ∧
      let z := eval (needsAt o i (st i) rid th th') (Sessions.step (V := V') F.level i (st i).1 (eval (wants o i (st i)) (p.coins i (r n).sid)) p.memory 0
        (.inr (.reply (common t false (bodies G key n₀ T r n) (r n)) (handedTo t false (bodies G key n₀ T r n) i)
          fun j => tagsAt o K th (echoes G key n₀ T r n) (bodies G key n₀ T r n) j i)))
      (∀ s k, Witness.after t i (L t T none' r (n + 1)) = .send s k → let y := eval (needsAt o i (st i) rid th th') (send t false a' (.send s k))
        z = (y.1, { batch := some y.2 })) ∧
      ∀ κ, Witness.after t i (L t T none' r (n + 1)) = .done κ → z = eval (needsAt o i (st i) rid th th') (Sessions.commit i (st i).1 p.memory a' κ) := by
  intro t
  obtain ⟨x, s, k, e, hi, ht, tl, len, ow, af, hon⟩ := h
  have body (j s k) (e : Witness.after t j (L t T none' r n) = .send s k) : bodies G key n₀ T r n j = s.body (own' t T none' j) := by simp only [bodies, nextBody, t, e]
  have cm : common t false (bodies G key n₀ T r n) (r n) = (V t T none' r n).broadcast := rfl
  have nx : k (common t false (bodies G key n₀ T r n) (r n)) (common t false (bodies G key n₀ T r n) (r n)).list = Witness.after t i (L t T none' r (n + 1)) := by
    rw [Witness.after_succ, af, cm]; exact (PartySteps.after_nil _).symm
  have own : bodies G key n₀ T r n i = s.body x.own := by
    rw [body i s k af, ow, ownAt]; split_ifs with u
    · subst u
      obtain ⟨k', u⟩ := Witness.after_one t T none' r i rfl
      cases af.symm.trans u; rfl
    · rfl
  obtain ⟨s₁, k₁, e₁, sp, -⟩ := calm.fly n hn i (mem_univ _)
  cases af.symm.trans e₁
  have lst (j) : (common t false (bodies G key n₀ T r n) (r n)).list j = (bodies G key n₀ T r n j).entry j := if_pos ⟨mem_univ j, nofun⟩
  have := early_step (V := V') (o := o) (level := F.level) (sh := (st i).1) (c := eval (wants o i (st i)) (p.coins i (r n).sid)) (rid := rid) (th := th) (th' := th')
    (r := common t false (bodies G key n₀ T r n) (r n)) (handed := handedTo t false (bodies G key n₀ T r n) i) (E := echoes G key n₀ T r n)
    hK e hi hon (hr n) sp own (lst i) (fun j m => ?_) (w := own' t T none' i) ?_
  · rw [nx, ht] at this
    refine ⟨⟨x.party, ⟨t, common t false (bodies G key n₀ T r n) (r n) :: x.transcript.past⟩, own' t T none' i, x.log, none, x.result⟩, hi, rfl, ?_, congrArg (· + 1) len, rfl, by rw [e], this⟩
    have ne : x.transcript.past.reverse ≠ [] := fun u => h0 (by rw [← len, ← List.length_reverse, u]; rfl)
    have ne' : L t T none' r n ≠ [] := fun u => h0 (by rw [← Witness.L_length t T none' r n, u]; rfl)
    rw [List.reverse_cons, List.tail_append_of_ne_nil ne, tl, Witness.L_succ, List.tail_append_of_ne_nil ne', cm]
  · obtain ⟨s', k', e', -, -⟩ := calm.fly n hn j (mem_univ _)
    refine ⟨by simp only [echoes, echoOf, show Witness.after (whole G key n₀) j _ = _ from e', ← calm.echo n hn i (mem_univ _) j (mem_univ _) _ _ _ _ af e', m], ?_⟩
    rw [lst, body j s' k' e']
    by_cases u : n = 1
    · subst u
      obtain ⟨_, u⟩ := Witness.after_one t T none' r j rfl
      cases e'.symm.trans u; rfl
    · rw [← calm.entry n hn j (mem_univ _) _ _ e' i, Witness.own_ge_two t T none' r hC (by omega) j rfl]
  · rw [coins_zero hδ, ht, len, ow, ownAt, Task.hands_plain rfl]
    have dz : (own' t T none' i).dither = 0 := by simp [own', Witness.ownOf, Witness.dithOf]
    by_cases u : n = 1
    · subst u
      simp only [if_true]
      refine congrArg₂ (PartyState.mk _) (funext₂ fun b j => ?_) ?_
      · show _ = (nextBody t _ (L t T none' r 1) j).deal b i
        rw [Witness.nextBody_one t T none' r _ j rfl]; rfl
      · refine dz.trans ?_
        split_ifs
        · funext k; simp [nth]
        · rfl
    · simp only [u, if_false, false_and]; rfl
variable (o K st dec key n₀ T r) in
/-- The state after n replies, before the commit point. -/
def Before (n : ℕ) (pub : (types G V').Pub) (c : Config (layered F)) (x : Dig × (Party G → Word G)) : Prop := c.log.pub = pub ∧ ∃ a rid,
  Round (st := st) c (whole G key n₀) a rid x.1 n (Early G key n₀ T r n) ∧
    Carried o K dec x.1 n x.2 (bodies G key n₀ T r n) (tagsAt o K x.1 (echoes G key n₀ T r n) (bodies G key n₀ T r n))
/-- The premises on the tables, the code and the course of the batch. -/
structure Fair (F : Form G V') (o : Tables G) (K) (st : Party G → Store G) (dec) (key : KeyInfo) (n₀ : ℕ × Finset ℕ) (T : Table G) (r : ℕ → Broadcast G) (N : ℕ) : Prop where
  (keyed : Keyed K st) (honest : G.corrupt = ∅) (dith : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) (streams : ∀ k a b, o (.inr (.streams k a b)) = T a b)
  (calm : Calm (whole G key n₀) T none' r N) (bare : ∀ n, (r n).request.1 = []) (wire : F.wire.Undoes dec)
  (engine : ∀ i, Each Narrow ((whole G key n₀).plan.engine (whole G key n₀) i)) (load : ∀ i word told, Each Narrow (openMaskedKey (whole G key n₀) i key word told))
  (admits : ∀ i, Admits i (st i).1 (whole G key n₀))
theorem before_step (h : Fair F o K st dec key n₀ T r N) {pub x} (h0 : n ≠ 0) (hn : n + 1 < N) (b : Before o K st dec key n₀ T r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key n₀) false (r n) x) c = (x', c') ∧ Before o K st dec key n₀ T r (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => h.calm.fly (n + 1) hn j (mem_univ _)
  choose a' hi ht tl len ow _ z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have body (j) : bodies G key n₀ T r (n + 1) j = (s j).body (own' (whole G key n₀) T none' j) := by simp only [bodies, nextBody, e]
  obtain ⟨th', w', c', b', r', p', at'', st', car'⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodies G key n₀ T r (n + 1) i)) (y' := fun th' => tagsAt o K th' (echoes G key n₀ T r (n + 1)) (bodies G key n₀ T r (n + 1)))
    (m := fun th' i => { batch := some { a' i th' with wait := some (k i), log := (s i, (s i).body (a' i th').own) :: (a' i th').log } })
    (fun th' i => ((z i th').1 _ _ (e i)).trans (by
      rw [sent h.keyed false (hi i th') (E := echoes G key n₀ T r (n + 1)) (b := bodies G key n₀ T r (n + 1)) (by simp only [echoes, echoOf, e]) (by rw [body, ow])]))
    (fun _ _ => rfl) (fun i => by have := narrow_after (T := T) (r := r) h.engine (n := n + 1) (by omega) i; rw [e] at this; rw [body]; exact this.1 _) (.inl ⟨fun _ => rfl, rfl⟩)
  refine ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, _, s j, k j, (st' j).2.1, hi j th', ht j th', tl j th', len j th', ?_, e j, rfl, rfl⟩⟩, car'⟩
  rw [ownAt, if_neg (by omega)]; exact ow j th'
theorem before_steps (h : Fair F o K st dec key n₀ T r N) {pub} : ∀ (k n : ℕ) {c : Config (layered F)} {x}, n ≠ 0 → n + k < N → Before o K st dec key n₀ T r n pub c x →
    ∃ x' c', ran o (relays F dec (whole G key n₀) r k n x) c = (x', c') ∧ Before o K st dec key n₀ T r (n + k) pub c' x'
  | 0, _, c, x, _, _, b => ⟨x, c, rfl, b⟩
  | k + 1, n, _, _, h0, hn, b => by
    obtain ⟨x', c', e, b'⟩ := before_step h h0 (by omega) b
    obtain ⟨x'', c'', e', b''⟩ := before_steps h k (n + 1) (Nat.succ_ne_zero _) (by omega) b'
    exact ⟨x'', c'', (ran_then o e).trans e', by rwa [Nat.add_right_comm] at b''⟩
theorem relays_succ (t : Task G) : ∀ (k n : ℕ) (x), relays F dec t r (k + 1) n x = relays F dec t r k n x >>= relay F dec t false (r (n + k))
  | 0, n, x => by simp [relays]
  | k + 1, n, x => by
    rw [relays, relays, LawfulMonad.bind_assoc]; refine congrArg _ (funext fun y => ?_)
    rw [relays_succ t k (n + 1), Nat.add_right_comm, Nat.add_assoc]
theorem take_first {g} {a : Proc G} {i l ar u y} (h : a.live = true) (h' : a.depth = 0) :
    eval g (a.take i F l ar (.first u y)) = eval g (a.begin i F l u y) := by
  unfold Proc.take; rw [if_neg (by simp [h])]; exact congrArg _ (if_pos h')
theorem At.aside {t a ar tw tw'} (h : At c st ar t a tw) {i : Party G} (hi : i.val ≠ 1) (x : Order G V') {y : Said G} {d : Desk G V'} (e : stepAt o c i (.inr x) = (y, d))
    (hd : d.armed = ar ∧ d.procs 0 = some (a i)) (hy : ∀ z ∈ y.2, z.1 = t) (ht : (∀ q, 2 ≤ q → d.procs q = tw' i q) ∧ ∀ j ≠ i, tw j = tw' j) : ∃ c', ran o (tell F i 0 (.inr x)) c = (y.1, c') ∧ c'.log = c.log.add (.step i 0 (.inr x) y []) ∧
      (c'.state i).2 = d ∧ At c' st ar t a tw' := by
  refine ⟨⟨c.log.add (.step i 0 (.inr x) y []), update c.state i ((c.state i).1, d), ()⟩, by rw [ran_tell o (h.clean i) (fun u => by cases u), e], rfl,
    by simp only [update_self], fun j m => ?_, fun j => ?_, fun u j run z m => ?_,
    fun _ _ _ _ _ _ _ _ m => ?_, fun j hj rid => ?_, fun _ _ _ _ _ m => ?_, fun j => ?_⟩
  · exact (List.mem_cons.1 m).elim nofun (h.clean j)
  · by_cases u : j = i
    · subst u; simp only [update_self]; exact ⟨(h.state j).1, hd⟩
    · simp only [update_of_ne u]; exact h.state j
  · obtain ⟨_, _, m⟩ := m
    exact (List.mem_cons.1 m).elim (fun u => by cases u) fun m => h.quiet u j run z ⟨_, _, m⟩
  · exact (List.mem_cons.1 m).elim (fun u => by cases u; exact hy _ rfl) (h.marks _ _ _ _ _ _ _ _)
  · have : ages (c.log.add (.step i 0 (.inr x) y [])) j rid = ages c.log j rid := by
      have ne : i ≠ j := fun u => hi (u ▸ hj)
      obtain ⟨w, _ | ⟨_, _, _⟩⟩ := y <;> simp [ages, Log.add, ne]
    exact this ▸ h.line j hj rid
  · exact (List.mem_cons.1 m).elim (fun u => by cases u; exact ⟨rfl, nofun⟩) (h.mute _ _ _ _ _)
  · by_cases u : j = i
    · subst u; simp only [update_self]; exact ht.1
    · simp only [update_of_ne u]; exact ht.2 j u ▸ h.spare j
theorem give_one {i : Party G} {x : Input G V'} {a b : Proc G} {w p} (h : (c.state i).2.procs p = some a)
    (e : eval (wants o i (c.state i).1) (a.take i F (c.state i).1.1 (c.state i).2.armed x) = some (w, b)) (hb : b.depth ≠ 0) :
    stepAt o c i (.inr (.give p x)) = ((w, some (b.t, b.rid, a.age)), { (c.state i).2 with procs := update (c.state i).2.procs p (some { b with age := a.age + 1 }) }) := by
  simp only [stepAt, Desk.step, h, eval_bind, e, eval_pure, if_neg hb]
theorem take_stop (g) {a : Proc G} (i l ar) (h : a.live = true) (h' : a.waits = true) (u : ¬ ((a.memory.phases 0).isSome ∨ commits a.memory)) :
    ∃ z, eval g (a.take i F l ar .stop) = some (.sealed z, { a with live := false }) := by
  rw [Proc.take, if_neg (by simp [h]), if_pos h', Proc.stop, if_neg u]
  simp only [eval_bind, Proc.drop, eval_pure]; exact ⟨_, rfl⟩
/-- The copy has forked and has sent a sealed disclosure. -/
def Twinned (c : Config (layered F)) (t : Task G) (i : Party G) : Prop :=
  ∃ z rid n, .step i 0 (.inr (.give 1 .stop)) (.sealed z, some (t, rid, n)) [] ∈ c.log.events ∧ ¬ (ages c.log i rid).Nodup
theorem Twinned.later {c' : Config (layered F)} {t i} (h : Twinned c t i) (u : c.log.events <:+ c'.log.events) : Twinned c' t i :=
  let ⟨z, rid, n, m, v⟩ := h; ⟨z, rid, n, u.subset m, fun w => v (w.sublist (u.sublist.filterMap _))⟩
theorem before_one (h : Fair F o K st dec key n₀ T r N) (pub) (twin : Option (Party G)) (ht : ∀ i ∈ twin, i.val ≠ 1) :
    ∃ th u y c c₀ w c', ran o (greet F (whole G key n₀)) ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ = ((th, u, y), c) ∧ ran o (split F u y twin) c = ((), c₀) ∧
    ran o (toAll F 0 fun _ => .first u fun _ => y) c₀ = (w, c') ∧ Before o K st dec key n₀ T r 1 pub c' (th, w) ∧ ∀ i ∈ twin, Twinned c' (whole G key n₀) i := by
  obtain ⟨c, e, p, at', p₁, -⟩ := greet_ran (D := F) (o := o) (pub := pub) h.admits
  choose k ek using fun j => Witness.after_one (whole G key n₀) T none' r j rfl
  choose u v eb using fun j => eval_begin (D := F) (o := o) rfl (h.admits j) h.streams rfl (ek j)
  generalize hu : (fun i => (fresh o st (whole G key n₀) i).nonce) = nn at e eb
  generalize hy : (o (.inr (.hash (.part 0 0 none))) : Dig) = y at e eb
  generalize hr : (o (.inr (.hash (.rid (whole G key n₀) nn))) : Dig) = rid at e eb
  obtain ⟨c₀, e₀, p₀, at₀, tw⟩ : ∃ c₀, ran o (split F nn y twin) c = ((), c₀) ∧ c₀.log.pub = c.log.pub ∧ At c₀ st [] (whole G key n₀) (fresh o st (whole G key n₀)) ∧
      ∀ i ∈ twin, 0 ∈ ages c₀.log i rid ∧ ∃ z n, .step i 0 (.inr (.give 1 .stop)) (.sealed z, some (whole G key n₀, rid, n)) [] ∈ c₀.log.events := by
    obtain _ | i := twin
    · exact ⟨c, rfl, rfl, at', nofun⟩
    have off (d : Desk G V') (x) : ({ d with procs := update d.procs 1 x } : Desk G V').procs 0 = d.procs 0 := by simp
    have off₂ (d : Desk G V') (x q) (hq : 2 ≤ q) : ({ d with procs := update d.procs 1 x } : Desk G V').procs q = d.procs q := update_of_ne (by omega) ..
    have at₁ (d : Desk G V') (x) : ({ d with procs := update d.procs 1 x } : Desk G V').procs 1 = x := by simp
    obtain ⟨c₁, e₁, l₁, s₁, a₁⟩ := at'.aside (o := o) (ht i rfl) (.copy 0 1) (y := (.nothing, none))
      (d := { (c.state i).2 with procs := update (c.state i).2.procs 1 (some (fresh o st (whole G key n₀) i)) })
      (by simp only [stepAt, Desk.step, eval_pure, p₁ i, if_true, (at'.state i).2.2]) ⟨(at'.state i).2.1, (off (c.state i).2 _).trans (at'.state i).2.2⟩ nofun
      (tw' := fun _ _ => none) ⟨fun q hq => (off₂ _ _ q hq).trans (at'.spare i q hq), fun _ _ => rfl⟩
    have q₁ : (c₁.state i).2.procs 1 = some (fresh o st (whole G key n₀) i) := by rw [s₁]; exact at₁ ..
    obtain ⟨c₂, e₂, l₂, s₂, a₂⟩ := a₁.aside (o := o) (ht i rfl) _ (give_one (x := .first nn fun _ => y) q₁ (by
      rw [(a₁.state i).1]; exact (take_first (by rfl) (by rfl)).trans (eb i)) one_ne_zero) ⟨(a₁.state i).2.1, (off (c₁.state i).2 _).trans (a₁.state i).2.2⟩ (by rintro _ ⟨⟩; rfl)
      (tw' := fun _ _ => none) ⟨fun q hq => (off₂ _ _ q hq).trans (a₁.spare i q hq), fun _ _ => rfl⟩
    have q₂ := (congrArg (·.procs 1) s₂).trans (at₁ ..)
    obtain ⟨b, q₂, lv, wt, cm, dp, tk, rd⟩ : ∃ b : Proc G, (c₂.state i).2.procs 1 = some b ∧ b.live = true ∧ b.waits = true ∧
        ¬ ((b.memory.phases 0).isSome ∨ commits b.memory) ∧ b.depth ≠ 0 ∧ b.t = whole G key n₀ ∧ b.rid = rid :=
      ⟨_, q₂, rfl, rfl, by simp [commits, dealt], one_ne_zero, rfl, rfl⟩
    obtain ⟨z, ez⟩ := take_stop (F := F) (wants o i (c₂.state i).1) i (c₂.state i).1.1 (c₂.state i).2.armed lv wt cm
    obtain ⟨c₃, e₃, l₃, -, a₃⟩ := a₂.aside (o := o) (ht i rfl) _ (give_one (x := .stop) q₂ ez dp) ⟨(a₂.state i).2.1, (off (c₂.state i).2 _).trans (a₂.state i).2.2⟩ (by rintro _ ⟨⟩; exact tk)
      (tw' := fun _ _ => none) ⟨fun q hq => (off₂ _ _ q hq).trans (a₂.spare i q hq), fun _ _ => rfl⟩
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
    refine ⟨z, rid, n, by rw [ev]; exact List.mem_append_right _ m, ?_⟩
    rw [ages_round c₀.log c'.log 0 _ _ ev]
    simp [Option.filter, fresh, z₀]
end MoulinHelped.Sealed.Seen
