import MoulinMajority.Sealed.Witness.Late
/-! # The batch of Sealed/Witness at a table whose streams depend on the run key -/
noncomputable section
namespace MoulinMajority.Sealed.Seen.Again
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinMajority.Witness (servedW servedLog L V D own' nextBody Calm lq LCalm lateSpread lateView lateGot batchQ EveryL Served Kinds)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' β : Type} {F : Form G V'} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {n₀ : ℕ} {T : Table G} {r : ℕ → Broadcast G} {N n : ℕ} {th rid : Dig} {w : Party G → Word G} {c : Config (layered F)} {a : Party G → Proc G}
  {pub : (types G V').Pub} {u : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)} {x : Dig × (Party G → Word G)}

section
variable {D : Form G V'} {i : Party G} {t : Task G}
attribute [local irreducible] Plan.party Task.plan
theorem eval_begin (hp : t.parties = univ) (adm : Admits i (st i).1 t) {T : Table G} (hT : ∀ k u p a b, o (.inr (.streams (o (.inr (.keyed k (.run (o (.inr (.hash (.rid t u)))) p)))) a b)) = T a b) {s k K₀}
    (e : t.plan.party t i = .send {} K₀) (e' : K₀ {} 0 = .send s k) : let u i := (fresh o st t i).nonce; let h : Dig := o (.inr (.hash (.part 0 0 none)))
    let rid : Dig := o (.inr (.hash (.rid t u))); let th : Dig := o (.inr (.hash (.view rid {} fun _ => h)))
    ∃ x x', eval (wants o i (st i)) ((fresh o st t i).begin i D (st i).1 u fun _ => h) = some (.deal (s.body (dealt t T i s k).own) x x',
      { fresh o st t i with rid := rid, first := th, th := th, memory := { batch := some (dealt t T i s k) } }) := by
  intro u h rid th
  obtain ⟨e₁, e₂⟩ := eval_start (needsAt o i (st i) rid th th) adm (T := T) (fun j => by
    constructor <;> rw [needsAt, needs, eval_bind] <;> exact hT _ _ _ _ _) e e'
  have r₁ : o (.inr (.hash (.rid (fresh o st t i).t (only (fresh o st t i).t.parties u)))) = rid := by
    rw [show (fresh o st t i).t = t from rfl, hp, only_univ]
  have r₂ : o (.inr (.hash (.view rid {} (only (fresh o st t i).t.parties fun _ => h)))) = th := by
    rw [show (fresh o st t i).t = t from rfl, hp, only_univ]
  unfold Proc.begin
  rw [eval_bind, if_neg fun v => v.elim (· rfl) (· rfl)]
  simp only [eval_bind, ev_hash, wants_hash, eval_pure]
  rw [r₁, r₂, eval_inner]
  generalize hz : Hop.eval (needsAt _ _ _ _ _ _) (Sessions.step _ _ _ _ _ _ _) = z
  have hz' : eval (needsAt o i (st i) rid th th) (Sessions.begin t i (st i).1 {}) = z := hz
  rw [hz'] at e₁ e₂
  rw [e₁, e₂]
  exact ⟨_, _, rfl⟩
end
attribute [local irreducible] Plan.engine
/-- The premises on the tables, the code and the course of the batch. -/
structure Fair (F : Form G V') (o : Tables G) (K) (st : Party G → Store G) (dec) (key : KeyInfo) (n₀ : ℕ) (T : Table G) (r : ℕ → Broadcast G) (N : ℕ) : Prop where
  (keyed : Keyed K st) (honest : G.corrupt = ∅) (dith : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0)
  (streams : ∀ k u p a b, o (.inr (.streams (o (.inr (.keyed k (.run (o (.inr (.hash (.rid (whole G key n₀) u)))) p)))) a b)) = T a b)
  (calm : Calm (whole G key n₀) T none' r N) (bare : ∀ n, (r n).request.1 = []) (wire : F.wire.Undoes dec)
  (engine : ∀ i, Each Narrow ((whole G key n₀).plan.engine (whole G key n₀) i)) (load : ∀ i word told, Each Narrow (openMaskedKey (whole G key n₀) i key word told))
  (admits : ∀ i, Admits i (st i).1 (whole G key n₀))
theorem before_step (h : Fair F o K st dec key n₀ T r N) {pub x} (h0 : n ≠ 0) (hn : n + 1 < N) (b : Before o K st dec key n₀ T r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key n₀) false (r n) x) c = (x', c') ∧ Before o K st dec key n₀ T r (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => h.calm.fly (n + 1) hn j (mem_univ _)
  choose a' hi ht tl len ow _ z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have body (j) : bodies G key n₀ T r (n + 1) j = (s j).body (own' (whole G key n₀) T none' j) := by simp only [bodies, nextBody, e]
  obtain ⟨th', w', c', b', r', p', at'', st', car', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodies G key n₀ T r (n + 1) i)) (y' := fun th' => tagsAt o K th' (echoes G key n₀ T r (n + 1)) (bodies G key n₀ T r (n + 1)))
    (m := fun th' i => { batch := some { a' i th' with wait := some (k i), log := (s i, (s i).body (a' i th').own) :: (a' i th').log } })
    (fun th' i => ((z i th').1 _ _ (e i)).trans (by
      rw [sent h.keyed false (hi i th') (E := echoes G key n₀ T r (n + 1)) (b := bodies G key n₀ T r (n + 1)) (by simp only [echoes, echoOf, e]) (by rw [body, ow])]))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by have := narrow_after (T := T) (r := r) h.engine (n := n + 1) (by omega) i; rw [e] at this; rw [body]; exact this.1 _⟩)
  refine ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, _, s j, k j, (st' j).2.1, hi j th', ht j th', tl j th', len j th', ?_, e j, rfl, rfl⟩⟩, car' fun _ => rfl⟩
  rw [ownAt, if_neg (by omega)]; exact ow j th'
theorem before_steps (h : Fair F o K st dec key n₀ T r N) {pub} : ∀ (k n : ℕ) {c : Config (layered F)} {x}, n ≠ 0 → n + k < N → Before o K st dec key n₀ T r n pub c x →
    ∃ x' c', ran o (relays F dec (whole G key n₀) r k n x) c = (x', c') ∧ Before o K st dec key n₀ T r (n + k) pub c' x'
  | 0, _, c, x, _, _, b => ⟨x, c, rfl, b⟩
  | k + 1, n, _, _, h0, hn, b => by
    obtain ⟨x', c', e, b'⟩ := before_step h h0 (by omega) b
    obtain ⟨x'', c'', e', b''⟩ := before_steps h k (n + 1) (Nat.succ_ne_zero _) (by omega) b'
    exact ⟨x'', c'', (ran_then o e).trans e', by rwa [Nat.add_right_comm] at b''⟩
theorem before_one (h : Fair F o K st dec key n₀ T r N) (pub) : ∃ th u y c w c', ran o (greet F (whole G key n₀)) ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ = ((th, u, y), c) ∧
    ran o (toAll F 0 fun _ => .first u fun _ => y) c = (w, c') ∧ Before o K st dec key n₀ T r 1 pub c' (th, w) := by
  obtain ⟨c, e, p, at', -⟩ := greet_ran (D := F) (o := o) (pub := pub) h.admits
  choose k ek using fun j => Witness.after_one (whole G key n₀) T none' r j rfl
  choose u v eb using fun j => eval_begin (D := F) (o := o) rfl (h.admits j) h.streams rfl (ek j)
  obtain ⟨c', e', p', at''⟩ := at'.toAll o (fun _ => .first _ _) _ _ (fun i => (take_first (by rfl) (by rfl)).trans (eb i))
    fun i => ⟨rfl, one_ne_zero⟩
  refine ⟨_, _, _, c, _, c', e, e', p'.trans p, _, _, ⟨at'', fun j => ⟨⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, _, _, k j, rfl, rfl, rfl, rfl, rfl, rfl, ek j, rfl, rfl⟩⟩,
    fun j => (if_pos rfl).mpr ⟨⟨u j, v j, ?_⟩, if_neg (by simp only [echoes, echoOf, ek]; exact notMem_empty _)⟩⟩
  simp only [bodies, nextBody, ek]; rfl
theorem commit_round (h : Fair F o K st dec key n₀ T r (n + 1)) (h0 : n ≠ 0) {κ : Party G → PrepResult G}
    (done : ∀ j, Witness.after (whole G key n₀) j (L (whole G key n₀) T none' r (n + 1)) = .done (κ j))
    (hu : ∀ j, u j = update ((κ j).out j (own' (whole G key n₀) T none' j) + Pi.single .pad (padOver j univ (own' (whole G key n₀) T none' j).streams .online)) .key
      ((share (st j).1 (whole G key n₀) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (whole G key n₀) key (D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j)
    (b : Before o K st dec key n₀ T r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key n₀) false (r n) x) c = (x', c') ∧ After o K st dec key n₀ u q₀ 0 (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (whole G key n₀) key (D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j
  have e₀ (j) : lq (ora o) (whole G key n₀) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, hq, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (D (whole G key n₀) T none' r (n + 1)).reply 4 := by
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
end MoulinMajority.Sealed.Seen.Again
