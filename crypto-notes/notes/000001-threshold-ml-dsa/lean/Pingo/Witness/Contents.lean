import Pingo.Witness.Proper
import Pingo.Game.Contents.Stronger
import Pingo.Game.Honest.All
import Pingo.Game.Engine.Vault

/-! # Pingo: controls for forgery counted at complete contents

Under the zero key, a signature on a message that all signers approved, with no block bound to it, is a win here and no win at level 4.
A Reveal binds exactly if the signer answers it, and the digest that it binds is the hash on the digest of the approved message.
An honest run whose pool gets ready completes a content, so its signature is no win. -/
noncomputable section
namespace Pingo.Witness.Contents
open Classical Finset Function
open Common Common.Threshold Common.Threshold.Witness
open Pingo.Coin (Row rows)
open Pingo.Contents (bindings)
variable {Γ : Family} {C : Finset (Party Γ)}

/-! ## Approved, and not bound -/
/-- The game on `scheme` with its record. -/
abbrev host (Γ : Family) := noting (model Γ).answer fun x a g => bindings (scheme Γ) id (fun i => (g.state i).desk) x a
theorem approve_none (r : Request (types Γ)) (l : List (Party Γ)) (g) : Leaves (·.2.2 = ∅) ((approve r l).serve (host Γ) (g, ∅)) := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih => exact leaves_bind _ _ (leaves_map _ _ (leaves_all _ fun a => (Set.empty_union ∅).symm ▸ ih a.2))
theorem some_honest (few : #C < Γ.row.T) (L : Layout Γ) : ∃ j, L.S j ∉ C := by
  by_contra! k
  have := card_le_card_of_injOn L.S (s := univ) (t := C) (fun j _ => by simpa using k j) L.S.injective.injOn
  simp at this; omega
/-- Under a dealer of the zero key the signature wins with chance one, whoever was asked to approve. -/
theorem wins {D : Finset (Party Γ)} {l : List (Party Γ)} (m : Bytes) (zero : ∀ d ∈ Γ.deal.support, d.1 = 0) (few : #C ≤ Γ.row.f)
    (lt : Γ.row.f < Γ.row.T) : Contents.forgery Γ C (after D l m) = 1 := by
  refine pr_one _ fun g a _ ⟨s, x, parts⟩ hd tapes _ fair _ => ?_
  obtain rfl : s = 0 := zero _ hd
  show Under g id (Prog.serve (host Γ) (approve _ l >>= fun _ => fromKey m _) _ >>= _)
  rw [serve_seq, Pg.bind_assoc]
  refine Under.bind ((approve_none _ l _).and (leaves_of_map _ _ (Game.Contents.serve_noting _ _ _ (_, ∅) ▸
    approve_log l (shows_first (C := C) _ D ([], m))))) fun y hy => ?_
  show ((_ ∧ (_ ∧ _) ∧ _) ∧ _) ∧ _
  refine ⟨⟨⟨by simp, ⟨?_, ?_⟩, ?_⟩, hy.2.2.protects few lt⟩, fun ⟨x, _, all⟩ => ?_⟩
  · simp [size, centred]
  · refine congrArg (take 48) (congrArg (fun y => (g (.other (.fips y)) : Out)) (congrArg₂ (· ++ ·) rfl (congrArg w1Encode ?_)))
    exact (high_zero a.2 _).symm
  · simp [Common.weight]
  · obtain ⟨j, hj⟩ := some_honest (few.trans_lt lt) x.L
    simpa [hy.1, bindings] using all j hj
/-- **Control.** On each row, under the zero key, all members of a signer set approve the message and no block is bound. The signature
is no win at level 4 and a sure win at complete contents. -/
theorem approved_unbound {ρ : Row} (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (m : Bytes) :
    ∃ D : Finset (Fin ρ.N), #D = ρ.T ∧ forgery (zeroKey row) C (after D D.toList m) = 0 ∧
      Contents.forgery (zeroKey row) C (after D D.toList m) = 1 := by
  have size := (Coin.Proof.rowSizes.2 ρ row).corrupt
  obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.T) (by simpa using size.2.2.1)
  exact ⟨D, hD, approved (Γ := zeroKey row) m hD.ge fun c hc => .inr (mem_toList.2 hc),
    wins (Γ := zeroKey row) m (fun d hd => by rw [(PMF.mem_support_pure_iff _ _).1 hd]) few (show ρ.f < ρ.T by omega)⟩

/-! ## One step -/
section Step
variable {α β : Type} {key : KeyOnly.Public} {L : Layout Γ} {j : Place Γ} {x : Pool Γ} {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial}
  {ok : ℕ → Option (Approval Γ)}
theorem after_any {Q : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind _ _ (leaves_all _ h)
/-- Reveal on a block answers exactly if it leaves a content, and then the message was approved for the set. -/
theorem reveal_leaves (k b' cm sum u) : Leaves (fun a => (a.1 = none ∧ a.2 = .used) ∨ a.1 ≠ none ∧ (∃ ct, a.2.content = some ct) ∧
    ∃ r, ok k = some (univ.map L.S.toEmbedding, r)) (blocking key L j x m tr b ok (.reveal k b' cm sum) u) := by
  rw [blocking]
  rcases e : ok k with _ | ⟨D, r⟩
  · exact .inl ⟨rfl, rfl⟩
  dsimp only [Option.elim]
  split_ifs with hD
  swap; · exact .inl ⟨rfl, rfl⟩
  subst hD
  refine after_any _ fun mu => ?_
  unfold reveal
  split
  · exact after_any _ fun ct => after_any _ fun _ => .inr ⟨nofun, ⟨ct, rfl⟩, r, rfl⟩
  · split_ifs
    · exact after_any _ fun _ => after_any _ fun ct => after_any _ fun _ => .inr ⟨nofun, ⟨ct, rfl⟩, r, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
/-- **A Reveal binds a block exactly if the signer answers it.** -/
theorem binds_iff (s : State Γ) (i n k b cm sum) : Leaves (fun a => (∃ x, a.2.desk.Binds n (.reveal k b cm sum) x) ↔ a.1 ≠ none)
    (s.step i n (.inr (.reveal k b cm sum))) := by
  rw [State.step, Desk.step]
  rcases e : s.desk.pool n with _ | ⟨L, j, z⟩
  · exact iff_of_false (fun ⟨_, _, _, _, _, _, _, _, _, _, q, _⟩ => nomatch e.symm.trans q) fun q => q rfl
  refine leaves_map _ _ (leaves_served (P := fun a : Option (Said Γ) × Stage Γ => ∀ d : Desk Γ, d.pool n = some ⟨L, j, a.2⟩ → d.approved = s.desk.approved →
    ((∃ x, d.Binds n (.reveal k b cm sum) x) ↔ a.1 ≠ none)) _ ?_ _ |>.mono fun a h => h (s.desk.after n L j a.1.2) (update_self ..) rfl)
  have no (z : Stage Γ) (h : ∀ x m tr, z = .ready x m tr → b < L.blocks → (x.block b).content = none) (d : Desk Γ)
      (q : d.pool n = some ⟨L, j, z⟩) : ¬ ∃ x, d.Binds n (.reveal k b cm sum) x := by
    rintro ⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _, _, ⟨⟩, -, q', -, lt, c⟩
    cases q.symm.trans q'
    exact nomatch (h _ _ _ rfl lt).symm.trans c
  cases z <;> simp only [Stage.step, In.block]
  case ready x m tr =>
    split_ifs with hb
    · refine leaves_map _ _ ((reveal_leaves ..).mono ?_)
      rintro ⟨o, u⟩ (⟨rfl, rfl⟩ | ⟨h, ⟨ct, c⟩, r, q⟩) d hd hd'
      · exact iff_of_false (no _ (by rintro _ _ _ ⟨⟩ -; simp [Block.content]) d hd) fun q => q rfl
      · exact iff_of_true ⟨⟨L, x.pid, b, ct, r⟩, k, cm, sum, j, _, m, tr, rfl, hd' ▸ q, hd, rfl, hb, by simpa using c⟩ h
    · exact fun d hd _ => iff_of_false (no _ (fun _ _ _ _ q => (hb q).elim) d hd) fun q => q rfl
  all_goals exact fun d hd _ => iff_of_false (no _ (fun _ _ _ q => by cases q) d hd) fun q => q rfl
open Honest in
/-- **The digest that Reveal binds holds the approved message.** At each table it is the hash on `tr`, the block, the digest `μ` of
that message, the commitments and one more digest. -/
theorem content_holds {X : Honest.Ctx Γ} {k cm sum u s a t ct} (c : Can X.rel (blocking key X.L X.j x m tr b ok (.reveal k b cm sum) u) s a t)
    (e : a.2.content = some ct) :
    ∃ r ∈ ok k, ∃ d, ct = digOf X.g (.content tr b (muOf (hashOf X.g) key.pk (format r.2)) cm d) := by
  have no (c : Can X.rel (pure (none, Block.used)) s a t) : False := by rw [(can_pure.1 c).1] at e; cases e
  rw [blocking] at c
  rcases q : ok k with _ | r <;> rw [q] at c
  · exact (no c).elim
  dsimp only [Option.elim] at c
  split_ifs at c
  swap; · exact (no c).elim
  replace c := (gives_fips (gives_digest _ _ _)).seq.1 c
  refine ⟨r, rfl, ?_⟩
  rcases sum with sum | d <;> cases u <;> try exact (no c).elim
  · by_cases h : (∀ a, Γ.seat X.j b a = X.j → cm a = ‹Dig›) ∧ ∀ k, X.L.size ≤ k → sum k = 0
    · rw [((gives_bound h.1 h.2 _ _).1 c).1] at e; exact ⟨_, (Option.some.inj e).symm⟩
    · rw [reveal, if_neg h] at c; exact (no c).elim
  · rw [((gives_idle _ _ _).1 c).1] at e; exact ⟨_, (Option.some.inj e).symm⟩
end Step

/-! ## An honest run -/
section Run
open Honest Game.Engine
theorem can_within {Q α σ : Type} {R : Q → Type} {H : Rel Q R σ} {P : Q → Prop} {Z : α → Prop} {I : σ → Prop} {p : Prog Q R α} {s a t}
    (hp : Within P Z p) (h : ∀ x s r t, P x → I s → H x s r t → I t) (c : Can H p s a t) (e : I s) : I t ∧ Z a := by
  induction p generalizing s with
  | ret b => obtain ⟨rfl, rfl⟩ := can_pure.1 c; exact ⟨e, hp⟩
  | draw l k ih => obtain ⟨b, -, c⟩ := can_draw.1 (show Can H (sample l >>= k) s a t from c); exact ih b (hp b) c e
  | ask x k ih =>
    obtain ⟨r, u, m, c⟩ := can_bind.1 (Prog.ask_eq x k ▸ c)
    exact ih r (hp.2 r) c (h x s r u hp.1 e (can_call.1 m))
/-- The content on which a block stands, from Reveal to Answer. -/
def carries : Block Γ → Option Dig
  | .approved ct | .bound _ ct .. | .scored _ ct _ | .proved ct .. => some ct
  | _ => none
theorem blocking_carries (key L j x m tr b ok) (y : In Γ) (u : Block Γ) : Within (fun _ => True) (fun a => ∀ ct, carries a.2 = some ct →
    carries u = some ct ∨ (∃ k b cm sum, y = .reveal k b cm sum) ∧ a.2.content = some ct) (blocking key L j x m tr b ok y u) := by
  have any {α β : Type} {Z : β → Prop} (p : Acts Γ α) {f : α → Acts Γ β} (h : ∀ a, Within (fun _ => True) Z (f a)) :
      Within (fun _ => True) Z (p >>= f) := (Within.any p).bind fun a _ => h a
  unfold blocking
  split
  · exact any _ fun _ => any _ fun _ => nofun
  · next k _ _ _ =>
    cases ok k
    · exact nofun
    dsimp only [Option.elim]
    split_ifs
    swap; · exact nofun
    refine any _ fun _ => ?_
    unfold reveal
    split
    · exact any _ fun _ => any _ fun _ _ e => .inr ⟨⟨_, _, _, _, rfl⟩, e⟩
    · split_ifs
      exacts [any _ fun _ => any _ fun _ => any _ fun _ _ e => .inr ⟨⟨_, _, _, _, rfl⟩, e⟩, nofun]
    · exact nofun
  · refine any _ fun _ => ?_
    split_ifs
    exacts [any _ fun _ _ => .inl, nofun]
  · next k _ _ _ r =>
    cases r k
    · exact nofun
    dsimp only [Option.elim]
    unfold proving
    split_ifs
    swap; · exact nofun
    refine any _ fun _ => any _ fun π => ?_
    cases π
    exacts [nofun, any _ fun _ _ => .inl]
  · exact (Within.any _).map fun _ _ => nofun
  · split_ifs
    exacts [(Within.any _).map fun _ _ => nofun, nofun]
  · exact nofun

variable {g : Honest.Table Γ} {α : Type}
/-- The world of machines, with a record that holds each binding of an honest party. -/
def recRel (g : Honest.Table Γ) (C : Finset (Party Γ)) : Rel (Move (scheme Γ)) Move.Reply (World Γ × Set (Party Γ × Content Γ)) :=
  fun x u r u' => netRel g C x u.1 r u'.1 ∧ u.2 ⊆ u'.2 ∧
    ∀ i n y z, x = .step i n (.inr y) → i ∉ C → (u'.1.st i).desk.Binds n y z → (i, z) ∈ u'.2
theorem plain {p : Net Γ α} {u a u'} (c : Can (recRel g C) p u a u') : Can (netRel g C) p u.1 a u'.1 ∧ u.2 ⊆ u'.2 := by
  obtain ⟨_, c', rfl⟩ := c.follow (H' := netRel g C) (S := fun u w => w = u.1) (fun _ _ _ t _ e k => ⟨t.1, e ▸ k.1, rfl⟩) rfl
  exact ⟨c', c.keeps (I := (u.2 ⊆ ·.2)) (fun _ _ _ _ e k => e.trans k.2.1) subset_rfl⟩
theorem follows_rec (p : Public Γ.X) (x : Move (scheme Γ)) (y : Kept Γ × (Config (scheme Γ) × Set (Party Γ × Content Γ)) × Unit)
    (r : x.Reply) (y' : Kept Γ × (Config (scheme Γ) × Set (Party Γ × Content Γ)) × Unit) (u : World Γ × Set (Party Γ × Content Γ)) (s : Honest.Shows C p (y.1, y.2.1.1, ()) u.1 ∧ u.2 = y.2.1.2)
    (h : Can (fun x (v : _ × Unit) r v' => Can (fix g) (host Γ x v.1) v.2 (r, v'.1) v'.2) (obeying x y.1) y.2 (r, y'.1) y'.2) :
    ∃ u', recRel g C x u r u' ∧ Honest.Shows C p (y'.1, y'.2.1.1, ()) u'.1 ∧ u'.2 = y'.2.1.2 := by
  obtain ⟨_, h', rfl⟩ := h.follow (H' := gameRel g) (S := fun v w => w = (v.1.1, ())) (fun _ _ _ t _ e k => ⟨_, by
    obtain ⟨a, k, q⟩ := can_map.1 k
    rw [e, gameRel, (Prod.mk.inj q).1, (Prod.mk.inj q).2]; exact k, rfl⟩) rfl
  obtain ⟨w', n, s'⟩ := follows p x (y.1, y.2.1.1, ()) r (y'.1, y'.2.1.1, ()) u.1 s.1 h'
  refine ⟨(w', y'.2.1.2), ⟨n, s.2 ▸ h.keeps (I := (y.2.1.2 ⊆ ·.1.2)) (fun _ _ _ _ e k => ?_) subset_rfl, ?_⟩, s', rfl⟩
  · obtain ⟨a, -, q⟩ := can_map.1 k
    rw [(Prod.mk.inj q).2]; exact e.trans Set.subset_union_left
  rintro i n m z rfl hi b
  have none {K c w} (s : Honest.Shows C p (K, c, ()) w) : K i = none := by simpa [hi] using s.kept i
  rw [s'.st, none s'] at b
  rw [obeying, none s.1] at h
  obtain ⟨_, k, e⟩ := can_map.1 h
  obtain ⟨a, k, q⟩ := can_map.1 (can_call.1 k)
  rw [Model.answer, if_pos ⟨by rw [show y.2.1.1.log.Corrupt = _ from s.1.bad]; exact hi, trivial, nofun⟩] at k
  obtain ⟨_, -, k⟩ := can_draw.1 k
  obtain ⟨_, _, -, k⟩ := can_bind.1 k
  rw [(Prod.mk.inj q).2] at b ⊢
  rw [(can_pure.1 k).1] at b ⊢
  exact .inr ⟨rfl, b⟩

variable {Y : Crew Γ} {x : Ready Γ} {b : Serial}
/-- The moves of steps 5 to 7. -/
def Opens (b : Serial) (z : Move (scheme Γ)) : Prop := ∀ i n y, z = .step i n y →
  n = 0 ∧ ∃ m, y = .inr m ∧ m.block = some b ∧ ∀ k b cm sum, m = .reveal k b cm sum → k = 1
attribute [local irreducible] Within every below in
theorem opening_opens (J : Job Γ) (p) : Only (Opens b) (J.opening p x b) := by
  have needs' {ι β γ : Type} {v : ι → Option β} {z : γ} {k : (ι → β) → Net Γ γ} (h : ∀ u, Only (Opens b) (k u)) : Only (Opens b) (needs v z k) := by
    unfold needs; split_ifs; exacts [h _, only_pure _]
  have round {ι β : Type} [Fintype ι] {who : ι → Place Γ} {m} {read : Said Γ → Option β} (h : m.block = some b)
      (h' : ∀ k b cm sum, m = .reveal k b cm sum → k = 1) : Only (Opens b) (J.round 0 who (.inr m) read) :=
    only_every fun _ => only_map (Within.call (by rintro _ _ _ ⟨⟩; exact ⟨rfl, m, rfl, h, h'⟩))
  have ora (z) : Only (Opens b) (Honest.oracle (Γ := Γ) z) :=
    Within.call (P := Opens b) (R := Move.Reply) (x := Move.oracle (S := scheme Γ) (.other z)) fun _ _ _ e => by cases e
  have std {γ : Type} (q : P γ) : Only (Opens b) (standard (Γ := Γ) q) := (Within.any q).via fun y _ => ora (.fips y)
  exact only_bind (round rfl nofun) fun _ => needs' fun _ => only_bind (ora _) fun _ => only_bind (std _) fun _ => only_bind (ora _) fun _ =>
    only_bind (round rfl (by rintro _ _ _ _ ⟨⟩; rfl)) fun _ => needs' fun _ => only_bind (round rfl (by rintro _ _ _ _ ⟨⟩; rfl)) fun _ =>
    needs' fun _ => only_bind (only_every fun _ => only_every fun _ => only_ite (ora _) (only_pure _)) fun _ =>
    only_bind (round rfl nofun) fun _ => needs' fun _ => only_bind (only_below fun _ => only_bind (only_every fun _ => ora _) fun _ =>
    only_map (std _)) fun _ => only_pure _
/-- Steps 5 to 7 complete a content. -/
theorem opening_completes {z u u' o} (few : Γ.row.active ≤ Γ.row.T) (f : Y.Fleet x z u.1) (hb : b < Y.J.L.blocks)
    (fresh : Y.Fresh x z b u.1) (c : Can (recRel Y.g Y.C) (Y.J.opening Y.p x b) u o u') :
    ∃ ct, Content.Complete Y.C u'.2 ⟨Y.J.L, x.pid, b, ct, Y.J.msg⟩ := by
  obtain ⟨-, -, v, y, r, -, sc⟩ := Crew.can_opening few f hb fresh (plain c).1
  refine (fun I => ?_) (can_within (opening_opens Y.J Y.p) (I := fun u => ∀ j, Y.J.L.S j ∉ Y.C →
    (u.1.st (Y.J.L.S j)).desk.approved 1 = some (univ.map Y.J.L.S.toEmbedding, Y.J.msg) ∧ ∃ blk,
      Y.At u.1 j (.ready (Y.pool x blk) x.m x.tr) ∧
      ∀ ct, carries (blk b) = some ct → (Y.J.L.S j, ⟨Y.J.L, x.pid, b, ct, Y.J.msg⟩) ∈ u.2) (fun m s r t P I k j hj => ?_) c
    fun j _ => ⟨f.ok j, _, f.ready j, fun ct e => ?_⟩).1
  · refine ⟨v.ct, fun j hj => ?_⟩
    obtain ⟨-, blk, a, k⟩ := I j hj
    refine k _ ?_
    rw [← show Y.B u'.1 j = blk from a.B]
    by_cases e : Γ.Active b j
    · obtain ⟨i, e⟩ := e
      rw [← show Y.J.seat b i = j from e]; exact congrArg carries (sc.state i)
    · exact congrArg carries (sc.idle j e)
  · obtain ⟨ok, blk, a, old⟩ := I j hj
    have same (e : t.1.st (Y.J.L.S j) = s.1.st (Y.J.L.S j)) := And.intro (e ▸ ok)
      (⟨blk, by rw [Crew.At, e]; exact a, fun ct q => k.2.1 (old ct q)⟩ : ∃ blk, Y.At t.1 j (.ready (Y.pool x blk) x.m x.tr) ∧
        ∀ ct, carries (blk b) = some ct → (Y.J.L.S j, ⟨Y.J.L, x.pid, b, ct, Y.J.msg⟩) ∈ t.2)
    cases m with
    | oracle o => exact same (by rw [k.1.2])
    | corrupt i => exact same (by rw [show t.1 = s.1 from k.1])
    | ideal c o => exact same (by rw [k.1.1])
    | step i n m =>
      obtain ⟨rfl, m, rfl, hm, one⟩ := P _ _ _ rfl
      rcases k.1 with ⟨-, -, -, e⟩ | ⟨out, q, z', run, -, e⟩
      · exact same (by rw [e])
      by_cases hi : Y.J.L.S j = i
      swap; · exact same (by rw [e]; exact update_of_ne hi ..)
      subst hi
      have e' : t.1.st (Y.J.L.S j) = q := by rw [e]; exact update_self ..
      obtain ⟨keep, w, pool, run⟩ := can_block hm hb a run
      have ok' : q.desk.approved 1 = _ := keep.2.2 ▸ ok
      refine ⟨e' ▸ ok', update blk b w, by rw [Crew.At, e']; exact pool, fun ct h => ?_⟩
      rw [update_self] at h
      rcases (can_within (I := fun _ => True) (blocking_carries ..) (fun _ _ _ _ _ _ _ => trivial) run trivial).2 ct h with
        h | ⟨⟨n, b', cm, sum, rfl⟩, h⟩
      · exact k.2.1 (old ct h)
      · cases one _ _ _ _ rfl; cases hm
        exact k.2.2 _ _ _ _ rfl hj (e' ▸ ⟨1, cm, sum, j, _, _, _, rfl, ok', pool, rfl, hb, by simpa using h⟩)
  · by_cases a : Γ.Active b j
    · obtain ⟨_, q, -⟩ := (fresh j).1 a; rw [q] at e; cases e
    · rw [((fresh j).2 a).1] at e; cases e
/-- A run in which the pool gets ready completes a content on the message. -/
theorem coordinate_completes {u u' r} (fit : Y.J.Fit Y.C) (st : Y.Store u.1) (fresh : ∀ i n, ¬ u.1.begun i n)
    (none : ∀ p i, u.1.z.passed p Y.J.L i = none) (h : Can (recRel Y.g Y.C) (Y.J.coordinate Y.p) u r u') (e : r.made = .ready x) :
    ∃ z : Content Γ, z.msg = Y.J.msg ∧ z.Complete Y.C u'.2 := by
  obtain ⟨made, u₁, c₁, c₂⟩ := can_bind.1 h
  obtain ⟨b₁, m⟩ := Crew.can_pool fit st fresh none (plain c₁).1
  have s₁ := st.next (plain c₁).1
  cases made with
  | fault => exact m.elim
  | unfit pid m' => rw [(can_pure.1 c₂).1] at e; cases e
  | ready x =>
    obtain ⟨_, u₂, r₂, c₃⟩ := can_bind.1 c₂
    replace r₂ := (plain r₂).1
    obtain ⟨z₂, -, -, p₂⟩ := can_round injective_id (I := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans)
      (Step := fun j _ q _ => q.desk.pool = (u₁.1.st (Y.J.L.S j)).desk.pool ∧ q.vault = (u₁.1.st (Y.J.L.S j)).vault ∧
        q.desk.approved 1 = some (univ.map Y.J.L.S.toEmbedding, Y.J.msg)) (fun _ _ _ _ _ _ => id) (fun _ _ => b₁ _)
      (fun j z o q z' _ k => by
        rw [← (s₁ (Y.J.L.S j)).1] at k
        obtain ⟨a, -, -, b⟩ := can_approve fit.2.2.2.2.2 k
        exact ⟨a.symm, b⟩) r₂
    choose _ _ pool vault ok using p₂
    have B j : Y.B u₂.1 j = Y.B u₁.1 j := by simp only [Crew.B]; rw [show (u₂.1.st (Y.J.L.S j)).desk.pool = _ from pool j]
    have V j : Y.V u₂.1 j = Y.V u₁.1 j := congrFun (vault j) 0
    obtain ⟨_, c₄, -⟩ := can_map.1 c₃
    obtain ⟨b, l, n, hb⟩ : ∃ b l, Y.J.numbers = b :: l ∧ b < Y.J.L.blocks := by
      rcases n : Y.J.numbers with _ | ⟨b, l⟩
      · have := congrArg List.length n
        rw [Job.numbers, List.length_ofFn] at this
        exact absurd fit.2.2.2.1 (by simp [show Y.J.L.blocks.val = 0 from this])
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (n ▸ List.mem_cons_self : b ∈ Y.J.numbers)
        exact ⟨_, l, rfl, k.2⟩
    rw [n] at c₄
    obtain ⟨_, u₃, c₅, c₆⟩ := can_bind.1 c₄
    obtain ⟨_, u₄, c₇, c₈⟩ := can_bind.1 c₅
    obtain ⟨ct, k⟩ := opening_completes (z := u₁.1.z) fit.1.2.1
      ⟨z₂.symm, s₁.next r₂, ok, fun j => by rw [B]; exact (congrFun (pool j) 0).trans (m.2 j).2.1⟩ hb
      (fun j => by rw [B, V]; exact (m.2 j).2.2 _ hb) c₇
    exact ⟨_, rfl, fun j hj => (plain c₆).2 ((plain c₈).2 (k j hj))⟩

/-- The honest network of `Statement/Completes`. It claims a signature on its message if the pool got ready, and names a context string
that is too long if not. -/
def claiming (J : Job Γ) (σ : Report Γ → Sig) : Adversary (scheme Γ) (Forgery (types Γ)) := fun v =>
  (fun r => ⟨holding v.1, if ∃ x, r.1.made = .ready x then J.msg else (List.replicate 256 0, []), σ r.1⟩) <$> J.network v
/-- No signature on the message of an honest run is a win. The claim alone also holds for a signature that is not valid. That the content is
complete is the lemma `coordinate_completes`. -/
theorem honest_excused (J : Job Γ) (fit : J.Fit C) (σ : Report Γ → Sig) : Contents.forgery Γ C (claiming J σ) = 0 := by
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (by_contra fun m => ?_))
  obtain ⟨_, h₀, m⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff ..).2 m)
  obtain ⟨⟨_, T⟩, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  let g : Honest.Table Γ := fun z => (T z).getD (Folding.answers (unif Dig) (unif F) Other.law z).support_nonempty.some
  obtain ⟨y, _, s, h⟩ := can_bind.1 (mem_fixed.1 (of_random (g := g) m fun z v e => by simp [g, e]))
  obtain ⟨a, -, s⟩ := can_draw.1 s
  obtain ⟨d, -, s⟩ := can_draw.1 s
  obtain ⟨T, -, s⟩ := can_draw.1 s
  obtain ⟨E, -, s⟩ := can_draw.1 s
  obtain ⟨rfl, -⟩ := can_pure.1 s
  obtain ⟨⟨f, c, B⟩, _, run, h⟩ := can_bind.1 h
  obtain ⟨ok, _, valid, h⟩ := can_bind.1 h
  have win : ok ∧ ¬ ∃ z : Content Γ, z.msg = f.msg ∧ z.Complete C B := (can_pure.1 h).1 ▸ trivial
  rw [claiming, serve_map] at run
  obtain ⟨⟨⟨rep, K⟩, c', B'⟩, net, e⟩ := can_map.1 run
  cases e
  let Y : Crew Γ := ⟨g, C, J, ⟨(a, image a.2 d.1), d.2.1⟩, d.2.2⟩
  obtain ⟨u, net, -, e⟩ := (can_serve.1 (can_serve.1 net)).follow (follows_rec (g := g) (C := C) Y.p)
    (u := (⟨fun i => ⟨_, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩, _, fun _ _ => False⟩, ∅))
    ⟨⟨fun i => by dsimp only; split_ifs <;> rfl, rfl, fun i => by dsimp only; split_ifs with k <;> simp [k],
      by funext i; simp [Log.Corrupt], rfl, fun i n t ⟨o, l, k⟩ => by simp at k⟩, rfl⟩
  by_cases made : ∃ x, rep.made = .ready x
  · refine win.2 ?_
    rw [if_pos made, ← show u.2 = B from e]
    exact coordinate_completes (Y := Y) fit (fun _ => ⟨rfl, rfl⟩) (fun _ _ => id) (fun _ _ => rfl) net made.choose_spec
  · obtain ⟨v, _, valid, q⟩ := can_bind.1 valid
    obtain ⟨_, -, rfl⟩ := can_map.1 valid
    have := ((can_pure.1 q).1 ▸ win.1 :).1.1
    rw [if_neg made, List.length_replicate] at this
    exact lt_irrefl _ this
/-- In the toy family such a run exists. -/
theorem toy_ready (v : Vec 5 Fq) {C : Finset (Party (Toy.toy v))} (few : #C < 5) : (Toy.job v (3 • v)).Fit C ∧
    ∃ r ∈ (fixed Toy.table ((Toy.job v (3 • v)).run C)).support, ∃ x, r.1.1.made = .ready x :=
  let ⟨r, m, c, good⟩ := Toy.chosen completes few
  ⟨Toy.job_fit few, r, m, c.ready good.1⟩
end Run
end Pingo.Witness.Contents
