import MoulinHelped.Sealed.Keys.Witness.Rounds
import MoulinHelped.Sealed.Keys.Witness.Decodes
import MoulinHelped.Witness.Runs.KeyValKinds
import MoulinHelped.Witness.Runs.RestFitsShare
/-! # A key generation under the network -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out Batch Phase hear send)
open MoulinHelped.Sealed.Seen (wants needsAt Carried tagsAt Stand On sent only_univ eval_send each_after view_eq)
open MoulinHelped.Witness (servedLog EveryL Served L V D own' nextBody Calm lq lateAt LCalm lateSpread lateView lateGot Calm1L keyQ)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Wire G} {o : Tables G} {dec : Bytes → Inner G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G}
  {N n d : ℕ} {c : Config (layered W)} {x : Dig × (Party G → Word G)} {th th' rid : Dig} {i : Party G}

abbrev ora (o : Tables G) : Oracles := fun z => o (.inl (.inl z))
section
variable {t : Task G} {m : Memory G} {v w : Vals} {y : Broadcast G} {handed : Bool → Party G → Vals} {E : Party G → Finset (Party G)} {b : Party G → Message G}
theorem eval_onward (a : Phase G) {p P s k} (h : EveryL P Served p) (e : (servedLog (ora o) p).2 = .send s k) (hi : a.party = i) (hE : E i = s.echo) (hb : b i = s.body a.own) :
    eval (needsAt (inner o) i (bare G i) rid th th') (onward t m a p) = ((.sent (b i), tagsAt (inner o) 0 th' E b i),
      { m with phases := update m.phases 0 (some { a with wait := some k, log := (s, s.body a.own) :: a.log }) }, firstStore a.own (servedLog (ora o) p).1) := by
  rw [onward, eval_bind, eval_asking _ _ _ h, eval_bind]
  erw [e]
  rw [sent keyed_bare true hi hE hb]; rfl
theorem early_step {a : Batch G} {s k} (hm : m = { batch := some a }) (hi : a.party = i) (h : On a s k) (e : s.spread = false) (own : b i = s.body a.own)
    (own' : y.list i = (b i).entry i) (ok : ∀ j ∈ s.echo, j ∈ E j ∧ y.list j = (b j).entry i) {u : PartyState G}
    (hu : u = ⟨a.own.streams, t.receives a.transcript.past.length a.own.received handed, a.own.dither⟩) :
    let a' : Batch G := { a with transcript := ⟨t, y :: a.transcript.past⟩, own := u, wait := none }
    let z := eval (needsAt (inner o) i (bare G i) rid th th') (replied i t m v rid w y handed fun j => tagsAt (inner o) 0 th E b j i)
    (∀ s' k', k y y.list = .send s' k' → let q := eval (needsAt (inner o) i (bare G i) rid th th') (send t false a' (.send s' k'))
      z = (q.1, { batch := some q.2 }, none)) ∧
    ∀ κ, k y y.list = .done κ → z = eval (needsAt (inner o) i (bare G i) rid th th') (entered i t m v rid w a' κ) := by
  intro a' z
  have z' : z = eval (needsAt (inner o) i (bare G i) rid th th') (match k y y.list with
      | .done κ => entered i t m v rid w a' κ
      | p => (fun q => (q.1, { m with batch := some q.2 }, none)) <$> send t false a' p) := by
    simp only [z, a', hu, hm, replied]
    rw [eval_bind, Sealed.Seen.heard keyed_bare false hi h (by rw [e]; rfl) own own' ok]; rfl
  exact ⟨fun s' k' u => by rw [z', u, hm]; exact eval_map .., fun κ u => by rw [z', u]⟩
theorem late_step {a : Phase G} {s k l} (hd : ¬ Departs i t) (hp : m.phases 0 = some a) (hi : a.party = i) (h : On a s k) (e : l = if s.spread then handed false else y.list)
    (own : b i = s.body a.own) (own' : l i = (b i).entry i) (ok : ∀ j ∈ s.echo, j ∈ E j ∧ l j = (b j).entry i) :
    eval (needsAt (inner o) i (bare G i) rid th th') (replied i t m v rid w y handed fun j => tagsAt (inner o) 0 th E b j i) =
      eval (needsAt (inner o) i (bare G i) rid th th') (onward t m { a with transcript := ⟨t, y :: a.transcript.past⟩, wait := none } (k y l)) := by
  simp only [replied, hp]
  rw [eval_bind, Sealed.Seen.heard keyed_bare true hi h e own own' ok]; dsimp only; rw [if_neg hd]
end

abbrev born (G : Setup) : Task G := .keygen 0
theorem stays_born : ¬ Departs i (born G) := fun u => nomatch u.1
theorem pad_born (j) : (born G).padSet j = (born G).parties := if_neg (notMem_empty _)
variable (T δ) in
def ownAt (n : ℕ) (j : Party G) : PartyState G := if n = 1 then ⟨fun k => (T j k, T k j), 0, 0⟩ else own' (born G) T δ j
variable (T δ r) in
def Early (n : ℕ) (j : Party G) (m : Memory G) : Prop := ∃ a s k, m = { batch := some a } ∧ a.party = j ∧ a.transcript.past.length = n ∧
  a.own = ownAt T δ n j ∧ Witness.after (born G) j (L (born G) T δ r n) = .send s k ∧ On a s k
variable (T δ r) in
def bodies (n : ℕ) : Party G → Message G := nextBody (born G) (own' (born G) T δ) (L (born G) T δ r n)
variable (T δ r) in
def tagSets (n : ℕ) (j : Party G) : Finset (Party G) := Sealed.Seen.echoOf (Witness.after (born G) j (L (born G) T δ r n))
theorem after_engine (hn : 2 ≤ n) (j) : ∃ γ, Witness.after (born G) j (L (born G) T δ r n) = ((born G).plan.engine (born G) j).after γ := by
  have len := Witness.L_length (born G) T δ r n
  unfold Witness.after
  generalize L (born G) T δ r n = l at len
  match l, len with
  | x :: y :: γ, _ => exact ⟨γ.map fun r => (r, r.list), rfl⟩
  | [], e | [_], e => simp at e; omega
theorem yields_after {O Q : Type} {R : Q → Type} {P} {p : PartySteps G O Q R β} (h : Yields P p) (γ) : Yields P (p.after γ) := by
  induction γ generalizing p with
  | nil => rwa [PartySteps.after_nil]
  | cons x γ ih =>
    cases p with
    | send m k => exact ih (h x.1 x.2)
    | _ => simpa using h
attribute [local irreducible] Plan.engine
/-- The premises on the table, the code and the course of the run. -/
structure Fit (W : Wire G) (o : Tables G) (dec) (T : Table G) (δ) (r : ℕ → Broadcast G) (N : ℕ) : Prop where
  (flat : Flat o) (all : (born G).parties = univ) (honest : G.corrupt = ∅) (ok : (born G).Ok) (wire : W.Undoes dec) (wide : ∀ x, wideOf (o (.inr (.wide x))) = 0)
  (name : ∀ u, o (.inl (.inr (.hash (.rid (born G) u)))) = 0) (streams : ∀ p a b, o (.inl (.inr (.streams (o (.inl (.inr (.keyed 0 (.run 0 p))))) a b))) = T a b)
  (calm : Calm (born G) T δ r N) (bare : ∀ n ≠ 0, r n = {}) (engine : ∀ i, Each Narrow ((born G).plan.engine (born G) i))
theorem early_inner (h : Fit W o dec T δ r N) (h0 : n ≠ 0) (hn : n < N) {m v} (u : Early T δ r n i m) : let t := born G
    ∃ a' : Batch G, a'.party = i ∧ a'.transcript.past.length = n + 1 ∧ a'.own = own' t T δ i ∧ m.phases = (fun _ => none) ∧ ∀ th',
      let z := eval (needsAt (inner o) i (bare G i) 0 th th') (replied i t m v 0 0 (common t false (bodies T δ r n) {}) (handedTo t false (bodies T δ r n) i)
          fun j => tagsAt (inner o) 0 th (tagSets T δ r n) (bodies T δ r n) j i)
      (∀ s k, Witness.after t i (L t T δ r (n + 1)) = .send s k → let y := eval (needsAt (inner o) i (bare G i) 0 th th') (send t false a' (.send s k))
        z = (y.1, { batch := some y.2 }, none)) ∧
      ∀ κ, Witness.after t i (L t T δ r (n + 1)) = .done κ → z = eval (needsAt (inner o) i (bare G i) 0 th th') (entered i t m v 0 0 a' κ) := by
  intro t
  have mem (j) : j ∈ t.parties := h.all ▸ mem_univ j
  obtain ⟨x, s, k, e, hi, len, ow, af, hon⟩ := u
  have body (j s k) (e : Witness.after t j (L t T δ r n) = .send s k) : bodies T δ r n j = s.body (own' t T δ j) := by simp only [bodies, nextBody, t, e]
  have cm : common t false (bodies T δ r n) {} = (V t T δ r n).broadcast := by rw [← h.bare n h0]; rfl
  have nx : k (common t false (bodies T δ r n) {}) (common t false (bodies T δ r n) {}).list = Witness.after t i (L t T δ r (n + 1)) := by
    rw [Witness.after_succ, af, cm]; exact (PartySteps.after_nil _).symm
  have own : bodies T δ r n i = s.body x.own := by
    rw [body i s k af, ow, ownAt]; split_ifs with u
    · subst u
      obtain ⟨k', u⟩ := Witness.after_one t T δ r i rfl
      cases af.symm.trans u; rfl
    · rfl
  obtain ⟨s₁, k₁, e₁, sp, -⟩ := h.calm.fly n hn i (mem i)
  cases af.symm.trans e₁
  have lst (j) : (common t false (bodies T δ r n) {}).list j = (bodies T δ r n j).entry j := if_pos ⟨mem j, nofun⟩
  have := fun th' => early_step (o := o) (t := t) (v := v) (w := 0) (rid := 0) (th := th) (th' := th') (y := common t false (bodies T δ r n) {})
    (handed := handedTo t false (bodies T δ r n) i) (E := tagSets T δ r n) e hi hon sp own (lst i) ?_ (u := own' t T δ i) ?_
  · rw [nx] at this
    exact ⟨⟨x.party, ⟨t, common t false (bodies T δ r n) {} :: x.transcript.past⟩, own' t T δ i, x.log, none, x.result⟩, hi, congrArg (· + 1) len, rfl, by rw [e], this⟩
  · intro j m
    obtain ⟨s', k', e', -, -⟩ := h.calm.fly n hn j (mem j)
    refine ⟨by simp only [tagSets, Sealed.Seen.echoOf, show Witness.after (born G) j _ = _ from e', ← h.calm.echo n hn i (mem i) j (mem j) _ _ _ _ af e', m], ?_⟩
    rw [lst, body j s' k' e']
    by_cases u : n = 1
    · subst u
      obtain ⟨_, u⟩ := Witness.after_one t T δ r j rfl
      cases e'.symm.trans u; rfl
    · rw [← h.calm.entry n hn j (mem j) _ _ e' i, Witness.own_ge_two t T δ r h.honest (by omega) j rfl]
  · rw [len, ow, ownAt, Task.hands_plain rfl]
    by_cases u : n = 1
    · subst u
      simp only [if_true]
      refine congrArg₂ (PartyState.mk _) (funext₂ fun b j => ?_) (if_neg fun v => v.2 rfl)
      show _ = (nextBody t _ (L t T δ r 1) j).deal b i
      rw [Witness.nextBody_one t T δ r _ j rfl]; rfl
    · simp only [u, if_false]; rfl
variable (o dec) in
/-- The machines stand on the hash x.1 after d replies with memories that meet P, have sent b with tags for E, and hold the shares l. -/
def State (d : ℕ) (P : Party G → Memory G → Prop) (b : Party G → Message G) (E : Party G → Finset (Party G)) (l : Party G → List (KeyInfo × Vals))
    (c : Config (layered W)) (x : Dig × (Party G → Word G)) : Prop := ∃ a rc, At c (born G) 0 a rc ∧ (∀ j, Stand (born G) 0 x.1 d (a j).proc ∧ P j (a j).proc.memory ∧
      (rc j).map (fun y => (y.1, y.2.1)) = l j) ∧ Carried (inner o) 0 dec x.1 d x.2 b (tagsAt (inner o) 0 x.1 E b)
variable (o dec T δ r) in
abbrev Before (n : ℕ) := State (W := W) o dec n (Early T δ r n) (bodies T δ r n) (tagSets T δ r n) fun _ => []
theorem Early.waits {j} {a : Proc G} (h : Early T δ r n j a.memory) : a.waits = true := by
  obtain ⟨x, s, k, e, -, -, -, -, hon⟩ := h; simp [Proc.waits, e, hon.1]
theorem before_step (h : Fit W o dec T δ r N) (h0 : n ≠ 0) (hn : n + 1 < N) (b : Before o dec T δ r n c x) :
    ∃ x' c', ran o ((relay (formOf W) dec (born G) false {} x).via (embed W 0)) c = (x', c') ∧ Before o dec T δ r (n + 1) c' x' := by
  obtain ⟨a, rc, at', sa, car⟩ := b
  choose s k e _ using fun j => h.calm.fly (n + 1) hn j (h.all ▸ mem_univ j)
  have body (j) : bodies T δ r (n + 1) j = (s j).body (own' (born G) T δ j) := by simp only [bodies, nextBody, e]
  choose a' hi len ow _ z using fun i => early_inner (th := x.1) (v := (a i).share) h h0 (by omega) (sa i).2.1
  obtain ⟨th', w', c', b', rc', r', at'', st', car'⟩ := relay_ran h.flat h.all h.wire h.wide at' (fun j => ⟨(sa j).1, (sa j).2.1.waits⟩) car false
    (b' := bodies T δ r (n + 1)) (y' := fun th' => tagsAt (inner o) 0 th' (tagSets T δ r (n + 1)) (bodies T δ r (n + 1))) (z := fun _ => none)
    (m := fun i => { batch := some { a' i with wait := some (k i), log := (s i, (s i).body (a' i).own) :: (a' i).log } })
    (fun th' i => ((z i th').1 _ _ (e i)).trans (by
      rw [sent keyed_bare false (hi i) (E := tagSets T δ r (n + 1)) (b := bodies T δ r (n + 1)) (by simp only [tagSets, Sealed.Seen.echoOf, e]) (by rw [body, ow])]))
    (fun _ => rfl) fun i => by
      obtain ⟨γ, u⟩ := after_engine (T := T) (δ := δ) (r := r) (n := n + 1) (by omega) i
      have := each_after (h.engine i) γ; rw [← u, e] at this; rw [body]; exact this.1 _
  refine ⟨_, c', r', b', rc', at'', fun j => ⟨(st' j).1, ⟨_, s j, k j, (st' j).2.1, hi j, len j, ?_, e j, rfl, rfl⟩, by rw [(st' j).2.2, (sa j).2.2]; rfl⟩, car'⟩
  rw [ownAt, if_neg (by omega)]; exact ow j
theorem before_steps (h : Fit W o dec T δ r N) : ∀ (k n : ℕ) {c : Config (layered W)} {x}, n ≠ 0 → n + k < N → Before o dec T δ r n c x →
    ∃ x' c', ran o ((relays (formOf W) dec (born G) (fun _ => {}) k n x).via (embed W 0)) c = (x', c') ∧ Before o dec T δ r (n + k) c' x'
  | 0, _, c, x, _, _, b => ⟨x, c, rfl, b⟩
  | k + 1, n, _, _, h0, hn, b => by
    obtain ⟨x', c', e, b'⟩ := before_step h h0 (by omega) b
    obtain ⟨x'', c'', e', b''⟩ := before_steps h k (n + 1) (Nat.succ_ne_zero _) (by omega) b'
    exact ⟨x'', c'', by rw [relays, via_bind]; exact (ran_then o e).trans e', by rwa [Nat.add_right_comm] at b''⟩

/-! ## After the commit point -/
variable {u : Party G → OutputShares} {D₀ : Transcript G} {l : Party G → List (KeyInfo × Vals)}
variable (o u D₀) in
abbrev steps (n : ℕ) := lq (ora o) (born G) univ u (keyQ (born G) D₀) n
variable (o u D₀) in
def Late (n : ℕ) (j : Party G) (m : Memory G) : Prop := ∃ a s k, m.batch.isSome ∧ m.phases 0 = some a ∧ a.party = j ∧ a.own = u j ∧ steps o u D₀ n j = .send s k ∧ On a s k
variable (o dec u D₀) in
abbrev After (n d : ℕ) := State (W := W) o dec d (Late o u D₀ n) (fun j => Sealed.Seen.bodyOf (steps o u D₀ n j) (u j)) fun j => Sealed.Seen.echoOf (steps o u D₀ n j)
theorem on_served {B P} (g) {p : PostCommit G β} (h : EachOn B P p) : EachOn B P (servedLog g p).2 := by
  induction p with
  | ask x k ih => cases x <;> first | exact ih _ (h _) | exact h
  | _ => exact h
theorem late_succ {j s k} (e : steps o u D₀ n j = .send s k) : lateAt (ora o) (born G) univ u (keyQ (born G) D₀) (n + 1) j =
    servedLog (ora o) (k (lateView (born G) univ u (steps o u D₀ n)).broadcast (lateGot (born G) univ u (steps o u D₀ n) j)) := by
  rw [lateAt, show (lateAt (ora o) (born G) univ u (keyQ (born G) D₀) n j).2 = .send s k from e]; rfl
theorem on_steps (j) : ∀ n, EachOn Brief Narrow (steps o u D₀ n j)
  | 0 => on_served _ ((on_finish _ _ _ _ _).bind fun _ => trivial)
  | n + 1 => by
    have ih := on_steps j n
    cases e : steps o u D₀ n j with
    | send s k => rw [e] at ih; rw [show steps o u D₀ (n + 1) j = _ from congrArg Prod.snd (late_succ e)]; exact on_served _ (ih.2 _ _)
    | _ => rw [show steps o u D₀ (n + 1) j = steps o u D₀ n j by simp only [steps, lq] at e ⊢; rw [lateAt, e]]; exact ih
theorem commit_round (h : Fit W o dec T δ r (n + 1)) (h0 : n ≠ 0) {κ : Party G → PrepResult G} (done : ∀ j, Witness.after (born G) j (L (born G) T δ r (n + 1)) = .done (κ j))
    (hu : ∀ j, u j = (κ j).out j (own' (born G) T δ j) + Pi.single .pad (padOver j (born G).parties (own' (born G) T δ j).streams .online) + Pi.single .wideMask 0)
    (sid : (D₀.reply 1).sid = 0) (brief : ∀ j, Brief (u j)) (b : Before o dec T δ r n c x) :
    ∃ x' c', ran o ((relay (formOf W) dec (born G) false {} x).via (embed W 0)) c = (x', c') ∧ After o dec u D₀ 0 (n + 1) (fun _ => []) c' x' := by
  obtain ⟨a, rc, at', sa, car⟩ := b
  choose s k e _ using fun j => Witness.keyQ_fly (born G) D₀ j
  have e₀ (j) : steps o u D₀ 0 j = .send (s j) (k j) := by simp only [steps, lq, lateAt, e]; rfl
  have q (j) : ((fun _ => none) <$> keygenFinish (born G) j 0 (code 0) (code 0) : PostCommit G (Option ReadyBatch)) = .send (s j) (k j) := by
    rw [← e, keyQ, sid, show code 0 = 0 by simp [code, Nat.ofDigits_eq_foldr, List.ofFn_const]]
  choose a' hi len ow ph z using fun i => early_inner (th := x.1) (v := (a i).share) h h0 (by omega) (sa i).2.1
  obtain ⟨th', w', c', b', rc', r', at'', st', car'⟩ := relay_ran h.flat h.all h.wire h.wide at' (fun j => ⟨(sa j).1, (sa j).2.1.waits⟩) car false
    (b' := fun j => Sealed.Seen.bodyOf (steps o u D₀ 0 j) (u j)) (z := fun _ => none)
    (y' := fun th' => tagsAt (inner o) 0 th' (fun j => Sealed.Seen.echoOf (steps o u D₀ 0 j)) fun j => Sealed.Seen.bodyOf (steps o u D₀ 0 j) (u j))
    (m := fun i => ⟨some (a' i), update (a i).proc.memory.phases 0 (some ⟨i, (a' i).transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (by
      simp only [entered]
      rw [q, ow, pad_born, ← hu]
      exact eval_onward (P := Calm1L (born G)) (s := s i) (k := k i) _ (e i ▸ Witness.everyL_keyQ (born G) D₀ i) rfl rfl
        (E := fun j => Sealed.Seen.echoOf (steps o u D₀ 0 j)) (b := fun j => Sealed.Seen.bodyOf (steps o u D₀ 0 j) (u j))
        (by simp only [e₀, Sealed.Seen.echoOf]) (by simp only [e₀, Sealed.Seen.bodyOf]))) (fun _ => rfl) fun i => by
      have := on_steps (o := o) (u := u) (D₀ := D₀) i 0; simp only [e₀, Sealed.Seen.bodyOf] at this ⊢; exact this.1 _ (brief i)
  exact ⟨_, c', r', b', rc', at'', fun j => ⟨(st' j).1, by
    rw [(st' j).2.1]; exact ⟨_, s j, k j, rfl, Sealed.Seen.put_at .., rfl, rfl, e₀ j, rfl, rfl⟩, by rw [(st' j).2.2, (sa j).2.2]; rfl⟩, car'⟩
theorem late_round (h : Fit W o dec T δ r N) {M} (calm : LCalm (ora o) (born G) univ u (keyQ (born G) D₀) M) (hn : n + 1 < M) (brief : ∀ j, Brief (u j))
    {sp} (hsp : sp = decide (lateSpread univ (steps o u D₀ n))) (b : After o dec u D₀ n d l c x) :
    ∃ x' c', ran o ((relay (formOf W) dec (born G) sp {} x).via (embed W 0)) c = (x', c') ∧ After o dec u D₀ (n + 1) (d + 1)
      (fun j => l j ++ (firstStore (u j) (lateAt (ora o) (born G) univ u (keyQ (born G) D₀) (n + 1) j).1).toList) c' x' := by
  obtain ⟨a, rc, at', sa, car⟩ := b
  choose y s k hb hp hi ow e hon using fun j => (sa j).2.1
  choose s' k' e' _ using fun j => calm.fly (n + 1) hn j (mem_univ j)
  have hn' : n < M := by omega
  let b₀ (j) := Sealed.Seen.bodyOf (steps o u D₀ n j) (u j)
  have body (j) : b₀ j = (s j).body (u j) := by simp only [b₀, e, Sealed.Seen.bodyOf]
  have spr (i) : (s i).spread = sp := by
    obtain ⟨_, _, e', -, v⟩ := calm.fly n hn' i (mem_univ _)
    cases (e i).symm.trans e'; rw [hsp, Bool.eq_iff_iff, decide_eq_true_eq]; exact v
  have nx (i) : lateAt (ora o) (born G) univ u (keyQ (born G) D₀) (n + 1) i =
      servedLog (ora o) (k i (common (born G) sp b₀ {}) (lateGot (born G) univ u (steps o u D₀ n) i)) := by rw [late_succ (e i), (view_eq _ rfl _ hsp i).1]
  obtain ⟨th', w', c', b', rc', r', at'', st', car'⟩ := relay_ran h.flat h.all h.wire h.wide at' (fun j => ⟨(sa j).1, by simp [Proc.waits, hp, (hon j).1]⟩) car sp
    (b' := fun j => Sealed.Seen.bodyOf (steps o u D₀ (n + 1) j) (u j)) (z := fun j => firstStore (u j) (lateAt (ora o) (born G) univ u (keyQ (born G) D₀) (n + 1) j).1)
    (y' := fun th' => tagsAt (inner o) 0 th' (fun j => Sealed.Seen.echoOf (steps o u D₀ (n + 1) j)) fun j => Sealed.Seen.bodyOf (steps o u D₀ (n + 1) j) (u j))
    (m := fun i => { (a i).proc.memory with phases := update (a i).proc.memory.phases 0 (some ⟨(y i).party, ⟨born G, common (born G) sp b₀ {} ::
      (y i).transcript.past⟩, (y i).own, (s' i, (s' i).body (y i).own) :: (y i).log, some (k' i), (y i).result⟩) })
    (fun th' i => by
      have ev := (Witness.lateAt_every (born G) (ora o) univ u D₀ n i).1
      rw [show lq (ora o) (born G) univ u (keyQ (born G) D₀) n i = _ from e i] at ev
      rw [late_step (l := lateGot (born G) univ u (steps o u D₀ n) i) (b := b₀) stays_born (hp i) (hi i) (hon i) (by rw [spr]; exact (view_eq _ rfl _ hsp i).2) (by rw [body, ow])
        (by rw [body]; exact (calm.entry n hn' i (mem_univ _) _ _ (e i) i (mem_univ _)).symm) fun j m => ⟨by
          simp only [e, Sealed.Seen.echoOf]; exact calm.echo n hn' i (mem_univ _) j (mem_univ _) _ _ _ _ (e i) (e j) ▸ m, by
          rw [body]; exact (calm.entry n hn' j (mem_univ _) _ _ (e j) i (mem_univ _)).symm⟩, nx]
      refine (eval_onward (s := s' i) (k := k' i) { y i with transcript := ⟨born G, common (born G) sp b₀ {} :: (y i).transcript.past⟩, wait := none } (ev.2 _ _) (by rw [← nx]; exact e' i) (hi i)
        (E := fun j => Sealed.Seen.echoOf (steps o u D₀ (n + 1) j)) (b := fun j => Sealed.Seen.bodyOf (steps o u D₀ (n + 1) j) (u j))
        (by simp only [steps, e', Sealed.Seen.echoOf]) (by simp only [steps, e', Sealed.Seen.bodyOf, ow])).trans ?_
      dsimp only; rw [show firstStore (y i).own = firstStore (u i) by rw [ow]]) hb fun i => by
      have := on_steps (o := o) (u := u) (D₀ := D₀) i (n + 1); simp only [steps, e', Sealed.Seen.bodyOf] at this ⊢; exact this.1 _ (brief i)
  exact ⟨_, c', r', b', rc', at'', fun j => ⟨(st' j).1, by
    rw [(st' j).2.1]; exact ⟨_, s' j, k' j, hb j, Sealed.Seen.put_at .., hi j, ow j, e' j, rfl, rfl⟩, by rw [(st' j).2.2, (sa j).2.2]⟩, car'⟩

/-! ## Rounds 1 and 2 -/
attribute [local irreducible] Plan.party Task.plan
theorem eval_dealt (g : (x : Need G) → x.Ans) {t : Task G} (hT : ∀ j, g (.stream t j true) = T i j ∧ g (.stream t j false) = T j i) {s k K₀}
    (e : t.plan.party t i = .send {} K₀) (e' : K₀ {} 0 = .send s k) : (eval g (dealt i t)).1.1 = .sent (s.body (Sealed.Seen.dealt t T i s k).own) ∧
      (eval g (dealt i t)).2 = { batch := some (Sealed.Seen.dealt t T i s k) } := by
  unfold dealt
  rw [eval_bind, e]
  dsimp only
  generalize hk : eval g (each G.n _) = ks
  obtain rfl : ks = fun j => (T i j, T j i) := by
    rw [← hk, eval_each]; funext j; rw [eval_bind, eval_bind, eval_pure, eval_call, eval_call, (hT j).1, (hT j).2]
  rw [e', eval_bind, eval_send, eval_pure]
  exact ⟨rfl, rfl⟩
theorem meet_ran (h : Fit W o dec T δ r N) (first : ∀ j, ∃ K₀ k, (born G).plan.party (born G) j = .send {} K₀ ∧
      K₀ {} 0 = .send { body := fun o => { deal := fun b => (born G).plan.entry (born G) j o b } } k ∧
      Witness.after (born G) j (L (born G) T δ r 1) = .send { body := fun o => { deal := fun b => (born G).plan.entry (born G) j o b } } k) :
    ∃ x c, ran o (meet W (born G)) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = (x, c) ∧ Before o dec T δ r 1 c x := by
  let t := born G
  let c₀ : Config (layered W) := ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩
  have mt (i) : mates i t = univ.erase i := by rw [← h.all]; rfl
  have ev : everyone t = univ := by rw [everyone, h.all]; exact union_empty _
  let u (i : Party G) : Dig := wishes o i (.old (fun _ => none) (.nonce (0, 0)))
  let ct (i j : Party G) : Ct := if j = i then 0 else ct₀
  have look (i j : Party G) : (((others univ i).zip ((others univ i).map fun _ => ct₀)).lookup j).getD 0 = ct i j := by
    by_cases v : j = i
    · subst v
      rw [List.lookup_eq_none_iff.2 fun y m => by
        have := (mem_erase.1 ((mem_sort _).1 (List.of_mem_zip m).1)).1; simpa using this.symm]; exact (if_pos rfl).symm
    · rw [Sealed.Seen.lookup_zip (l := others univ i) (fun _ => ct₀) ((mem_sort _).2 (mem_erase.2 ⟨v, mem_univ _⟩))]; exact (if_neg v).symm
  let a₀ (i : Party G) : Seat G := ⟨{ t := t, source := (0, 0), nonce := u i }, fun _ => none, 0, ct i⟩
  have s (i) : stepAt o c₀ i (.inr (.start 0 t (0, 0))) = ({ word := .nonce (u i), cts := (others univ i).map fun _ => ct₀ },
      { procs := update (fun _ => none) 0 (some (a₀ i)) }) := by
    have hold : (c₀.state i).2.holds i t = some (0, fun _ => none) := by unfold Desk.holds; split_ifs <;> rfl
    simp only [stepAt, Desk.step, hold]
    rw [if_pos ⟨rfl, h.ok, ev ▸ mem_univ i⟩, eval_bind, eval_bind, Sealed.Seen.eval_mapM, mt, eval_pure]
    exact congrArg (fun f => ((_ : Said G), ({ procs := update (fun _ => none) 0 (some ⟨_, _, _, f⟩) } : Desk G))) (funext (look i))
  obtain ⟨c₁, r₁, cl, -, e₁, st₁, -⟩ := ran_tells h.flat id injective_id 0 (fun _ => .inr (.start 0 t (0, 0))) id c₀ clear_start nofun
  have ag := (ages_round id injective_id c₀.log c₁.log 0 _ _ e₁ 0).1
  simp only [id, s, id_map] at r₁ e₁ st₁ ag
  have at₁ : At c₁ t 0 a₀ fun _ => [] := ⟨cl, fun i => by rw [st₁]; exact ⟨rfl, rfl, by simp, fun p v => by simp [v]⟩, fun _ _ _ _ _ m => by
    rw [e₁, List.append_nil, List.mem_reverse, List.mem_ofFn] at m
    obtain ⟨j, m⟩ := m; cases m; exact ⟨rfl, nofun⟩, fun j => by rw [ag]; exact ⟨List.nodup_nil, nofun⟩, nofun⟩
  let list (i : Party G) : Dig := o (.inr (.cts (ct i)))
  let v : Dig := o (.inl (.inr (.hash (.view 0 {} list))))
  choose K₀ k e e' af using first
  let b (i : Party G) : Seat G := { a₀ i with
    proc := { (a₀ i).proc with th := v, first := v, memory := { batch := some (Sealed.Seen.dealt t T i { body := fun o => { deal := fun b => t.plan.entry t i o b } } (k i)) } }
    ring := fun j => if j ∈ mates i t then some (if i < j then (t, ct i j, ct i j) else (t, ct i j, ct i j)) else none }
  have gr (i) : eval (wishes o i) ((a₀ i).take i W [] (.greet u (ct i) list)) = some (.deal (bodies T δ r 1 i) [] [], b i, none) := by
    obtain ⟨p, q⟩ := eval_dealt (needsAt (inner o) i (bare G i) 0 v v) (T := T) (fun j => ⟨h.streams _ _ _, h.streams _ _ _⟩) (e i) (e' i)
    have keep : only (mates i t) (ct i) = ct i := funext fun j => by
      by_cases w : j = i
      · subst w; simp [only, ct]
      · exact if_pos (mt i ▸ mem_erase.2 ⟨w, mem_univ _⟩)
    have x₁ : eval (α := Dig) (wishes o i) (old (fun _ => none) (want (.hash (.rid t (only (everyone t) u))))) = 0 := h.name _
    have x₂ : eval (α := Dig) (wishes o i) (old (fun _ => none) (want (.hash (.view 0 {} (only (everyone t) list))))) = v := by rw [ev, only_univ]; rfl
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, Bool.false_ne_true⟩, Seat.greet, eval_bind, keep, if_neg fun w => w.elim (· rfl) (· rfl), eval_bind, x₁, eval_bind, x₂, eval_bind, eval_via,
      needs_eq, eval_pure]
    erw [p, q]
    simp only [bodies, nextBody, af]; rfl
  obtain ⟨c₂, r₂, at₂⟩ := at₁.give h.flat (fun i => .greet u (ct i) list) _ b _ gr fun _ => ⟨rfl, rfl, one_ne_zero⟩
  refine ⟨(v, fun j => .deal (bodies T δ r 1 j) [] []), c₂, ?_, _, _, at₂, fun j => ⟨⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, ⟨_, _, k j, rfl, rfl, rfl, rfl, af j, rfl, rfl⟩, rfl⟩,
    fun j => (if_pos rfl).mpr ⟨⟨[], [], rfl⟩, if_neg (by simp only [tagSets, Sealed.Seen.echoOf, af]; exact notMem_empty _)⟩⟩
  have cc : (fun i j : Party G => if j = i then (0 : Ct) else (((others univ j).zip ((others univ j).map fun _ => ct₀)).lookup i).getD 0) = ct :=
    funext₂ fun i j => by rw [look]; by_cases w : j = i <;> [simp [ct, w]; simp [ct, w, Ne.symm w]]
  unfold meet
  rw [ran_then o r₁]
  dsimp only
  rw [ran_then o (ran_each o (v := list) fun i => congrArg (fun y => ((o (.inr (.cts y)) : Dig), c₁)) (congrFun cc i))]
  refine (ran_then o (a := v) (c' := c₁) (by exact congrArg (fun y => ((o (.inl (.inr (.hash (.view y {} list)))) : Dig), c₁)) (h.name u))).trans
    ((ran_then o (Eq.trans ?_ r₂)).trans rfl)
  exact congrArg (fun y : Party G → Party G → Ct => ran o (each G.n fun i => (·.word) <$> tell W i 0 (.inr (.give 0 (.greet u (y i) list)))) c₁) cc
end MoulinHelped.Sealed.Keys.Seen
