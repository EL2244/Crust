import Refine.Pingo.Proof.Plays.Check
/-! # Answer -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ}

theorem mapM_cases {α β : Type} (g : α → P β) (T : α → Prop) (d : α → β)
    (h : ∀ i s, ∀ r ∈ (g i s).run, match r with | .ok q => T i ∧ q = (d i, s) | .error _ => ¬ T i) : ∀ (l : List α) (s), ∀ r ∈ (l.mapM g s).run,
    match r with | .ok q => (∀ i ∈ l, T i) ∧ q = (l.map d, s) | .error _ => ∃ i ∈ l, ¬ T i
  | [], s, r, hr => by obtain rfl := Option.some.inj hr; simp
  | i :: l, s, r, hr => by
    rw [List.mapM_cons, run_bind] at hr
    rcases e : (g i s).run with _ | x | q <;> rw [e] at hr
    · cases hr
    · obtain rfl := Option.some.inj hr; exact ⟨i, by simp, h i s _ e⟩
    · obtain ⟨t, rfl⟩ := h i s _ e
      replace hr : ((l.mapM g >>= fun y => pure (d i :: y)) s).run = some r := hr
      rw [run_bind] at hr
      rcases e' : (l.mapM g s).run with _ | x | q <;> rw [e'] at hr
      · cases hr
      · obtain rfl := Option.some.inj hr
        obtain ⟨j, hj, c⟩ := mapM_cases g T d h l s _ e'
        exact ⟨j, by simp [hj], c⟩
      · obtain ⟨t', rfl⟩ := mapM_cases g T d h l s _ e'
        obtain rfl := Option.some.inj hr
        exact ⟨by simpa [t] using t', rfl⟩
theorem kept_flat {n : ℕ} {β : Type} (c : Fin n → Prop) (f : Fin n → β) (g : β → Bytes) :
    ((List.finRange n).filter fun a => c a).flatMap (fun a => g (f a)) = (ofFn fun a => (if c a then some (f a) else none).elim [] g).flatten := by
  rw [List.ofFn_eq_map, ← List.flatMap_def]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => by_cases h : c a <;> simp [h, ih]
/-- A read along a list fails if the reads before some place pass and this one fails. -/
theorem mapM_fails {α β : Type} (g : α → P β) (x : α → Bytes) (a : α → β) (bad : α → Prop) (hb : ∀ i s, bad i → ∃ e, (g i s).run = some (.error e))
    (hg : ∀ i, ¬ bad i → Fwd (g i) (a i) (x i)) : ∀ l : List α, (∃ i ∈ l, bad i) → ∀ r, ∃ e, (l.mapM g (l.flatMap x ++ r)).run = some (.error e)
  | [], h, _ => by simp at h
  | i :: l, h, r => by
    rw [List.mapM_cons]
    by_cases c : bad i
    · obtain ⟨e, he⟩ := hb i _ c; exact ⟨e, by rw [run_bind, he]; rfl⟩
    · obtain ⟨e, he⟩ := mapM_fails g x a bad hb hg l (by simpa [c] using h) r
      exact ⟨e, by rw [List.flatMap_cons, List.append_assoc, (hg i c).next, run_bind, he]; rfl⟩

section Shape
variable (K : Signer Γ) (O : Outside) (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ) (ct : Bytes) (own : Option Proved)
def listedP (k : ℕ) (hash : Bytes) (o : List ℕ) (a : Slot Γ) : P Bytes := match if Γ.seat K.j b a = K.j then own else none with
  | some p => do need (k = p.k ∧ hash = p.hash ∧ o[a.val]! = p.sent) .Refused; pure p.proof
  | none => take K.proofLength
def keyOf (vw : Bytes) (a : Slot Γ) (U : Sets Γ.row.T Γ.row.f) : F := drawF (K.ofSet "pingo/key" vw U) (32 * a)
def partOf (vw : Bytes) (Δ : F) (a : Slot Γ) : F := Seeds.part Γ.places (Γ.seat K.j b a) (keyOf K vw a)
  (fun U => drawF (K.ofSet "pingo/blind" vw U) (32 * a)) (across K.j fun p => drawF (K.ofPair "pingo/pad" vw p) (32 * a)) K.j Δ
def zOf (vw : Bytes) (lock y : Common.Vec 5 Fq) : Common.Vec 5 Fq :=
  Seeds.response (Γ.actives b) (Γ.keepers b) (across K.j fun l => vector (K.ofPair "pingo/mask" vw l) 0) lock y K.j
def finish (vw hash : Bytes) (Δ : F) : P (Bytes × Block) :=
  let parts := ((List.finRange _).filter fun a => Keeps a).flatMap fun a => putF (partOf K b vw Δ a)
  match own with
  | none => pure (parts, .used)
  | some p => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    pure (parts ++ putBits (.replicate 1280 23) (ofFn fun i => (zOf K b vw ((K.slot b).elim 0 fun s =>
      vector (lockOf vw (K.party K.j) (value (without K.j (keyOf K vw s)))) 0)
      (p.nonce + Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) part.1) i).val), .used)
def body : P (Bytes × Block) := do
  let request ← get
  let k ← K.attempt
  let hash ← take 48
  let o ← many Γ.row.active score'
  let proofs ← (List.finRange _).mapM (listedP K b own k hash o)
  done
  need (K.Window x b k o) .Refused
  let view := folds Γ.row.active (.view (ct :: request.take (50 + 2 * Γ.row.active) :: proofs))
  let Δ ← (List.finRange _).mapM fun a => K.check O x tr m b own ct k hash o[a.val]! a proofs[a.val]!
  finish K b own (ofFn view.1) hash (Folding.total view.2 fun a => Δ[a.val]!)
theorem answer_idle : K.answer O x tr m b (.approved ct) = body K O x tr m b ct none := rfl
theorem answer_own (p : Proved) : K.answer O x tr m b (.proved p) = body K O x tr m b p.ct (some p) := rfl
end Shape

variable (A : W.Agree) {v : Vault Γ} {x : Pool} {u : MPool Γ} {m : Place Γ → MRoots Γ} {tr : Dig} {b : Serial} (h : Ready W v x u m tr b)
include A
theorem vault_answer (vw ct : Dig) (k : Serial) (c γ) (I : Slot Γ → Item Γ) (d) (hd : ∀ a, Can (W.table b none) ((I a).point W.L W.K.j) (d a)) :
    Can (W.table b none) (v.answer W.key.1.2 W.part W.L W.K.j (.answer vw ct b k c γ I))
      ((fun a => if Keeps a then some (partOf W.K b (ofFn vw) (Folding.total γ d) a) else none,
        (W.K.slot b).map fun s => zOf W.K b (ofFn vw) (vector (lockOf (ofFn vw) (W.K.party W.K.j) (value (without W.K.j (keyOf W.K (ofFn vw) s)))) 0)
          (Common.modq (JointTest.parts ((v.att b k).elim 0 (·.nonce))).1 + Common.scale c (W.part (W.L.team b)).share)), v) := by
  have parts : Can (W.table b none) (every fun p : Slot Γ => if Keeps p then do
      let key ← cells W.L (.elem (.key vw (W.L.S (Γ.seat W.K.j b p)))); let blind ← cells W.L (.elem (.blind vw (W.L.S (Γ.seat W.K.j b p))))
      let pad ← _root_.Pingo.pairs W.L W.K.j (.elem (.pad vw (W.L.S (Γ.seat W.K.j b p))))
      pure (some (Seeds.part Γ.places (Γ.seat W.K.j b p) key blind (across W.K.j pad) W.K.j (Folding.total γ d)))
      else pure none) fun a => if Keeps a then some (partOf W.K b (ofFn vw) (Folding.total γ d) a) else none := by
    refine Can.forAll _ _ fun a => ?_
    split
    · exact (can_cells _ (keyOf W.K (ofFn vw) a) fun U _ => by simp only [World.cell, slotOf_seat A, keyOf]).seq
        ((can_cells _ (fun U => drawF (W.K.ofSet "pingo/blind" (ofFn vw) U) (32 * a)) fun U _ => by simp only [World.cell, slotOf_seat A]).seq
          ((can_pairs _ (fun p => drawF (W.K.ofPair "pingo/pad" (ofFn vw) p) (32 * a)) fun p _ => by simp only [World.cell, slotOf_seat A]).seq
            ((Can.ret _).to (by rw [partOf]))))
    · exact Can.ret _
  have dd := Can.forAll _ d hd
  simp only [Vault.answer]
  rcases e : W.K.slot b with _ | s
  · rw [if_neg fun ⟨s, hs⟩ => by rw [(slot_iff A b s).2 hs] at e; cases e]
    exact (Can.ret _).seq (dd.seq (parts.on _))
  · have hs := (slot_iff A b s).1 e
    rw [if_pos ⟨s, hs⟩]
    refine (can_pairs _ (fun l => vector (W.K.ofPair "pingo/mask" (ofFn vw) l) 0) fun _ _ => rfl).seq ?_
    split
    · have := slotOf_seat A b s
      rw [hs] at this
      refine (can_cells _ (keyOf W.K (ofFn vw) s) fun U _ => by simp only [World.cell, this, keyOf]).seq ((can_ora _).seq ((Can.ret _).seq
        (dd.seq ((parts.on _).to ?_))))
      simp only [Option.map_some, zOf, party_eq A, World.oracle]
    · refine (Can.ret _).seq ((Can.ret _).seq (dd.seq ((parts.on _).to ?_)))
      simp only [Option.map_some, zOf, Seeds.response, if_neg ‹_›]
include h
theorem answers (own : Option Proved) (ct : Dig) (k : Serial) (pick : Common.Seed) (o : Slot Γ → Coin.Score) (π : Slot Γ → MProof)
    (hπ : ∀ a, W.Shaped (π a)) (idle : own = none → ¬ Γ.Active b W.K.j)
    (ho : ∀ y ∈ own, Γ.Active b W.K.j ∧ W.O.twist (ofFn tr) b k (W.K.party W.K.j) = some y.twist ∧ W.O.void y.twist = false ∧
      k.val = y.k ∧ ofFn pick = y.hash ∧ (∀ a, Γ.seat W.K.j b a = W.K.j → (o a).val = y.sent ∧ y.proof = World.putProof (Γ := Γ) (π a)) ∧
      ∃ z ∈ v.att b k, y.nonce = Common.modq (JointTest.parts z.nonce).1) :
    ∀ r ∈ (body W.K W.O x (ofFn tr) (ofFn fun p => W.readRoots (m p)) b (ofFn ct) own (two k.val ++ (ofFn pick ++ (World.scores o ++
      (ofFn fun a => if Γ.seat W.K.j b a = W.K.j then [] else World.putProof (Γ := Γ) (π a)).flatten)))).run,
    ∃ out, Act' W b none (Pingo.answer W.L W.K.j u m tr b k pick o π ct) v out v ∧ match r, out with
      | .ok q, some said => q.1.2 = .used ∧ ∀ z, W.Says b z q.1.1 said
      | .error _, none => True
      | _, _ => False := by
  intro r hr
  have pl : (ofFn pick).length = 48 := List.length_ofFn
  have head (t : Bytes) : (two k.val ++ (ofFn pick ++ (World.scores o ++ t))).take (50 + 2 * Γ.row.active) =
      two k.val ++ ofFn pick ++ World.scores o := by
    rw [← List.append_assoc, ← List.append_assoc]
    refine List.take_left' ?_
    simp only [List.length_append, two_length, pl, World.scores, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    simp [Nat.mul_comm]
  have proofs := fwd_fin (listedP W.K b own k (ofFn pick) (ofFn fun a => (o a).val)) (fun a => World.putProof (Γ := Γ) (π a))
      (fun a => if Γ.seat W.K.j b a = W.K.j then [] else World.putProof (Γ := Γ) (π a)) fun a => by
    unfold listedP
    by_cases c : Γ.seat W.K.j b a = W.K.j
    · rcases own with _ | p
      · exact absurd ⟨a, c⟩ (idle rfl)
      · obtain ⟨-, -, -, e1, e2, e3, -⟩ := ho p rfl
        simp only [if_pos c]
        exact fun s => by rw [List.nil_append, need_yes ⟨e1, e2, by rw [ofFn_bang, (e3 a c).1]⟩, (e3 a c).2]; rfl
    · simp only [if_neg c]; exact fwd_take (proof_length A (hπ a))
  choose t d t1 t2 t3 using fun a => check_both A h own ct k pick (o a) a (hπ a) fun y hy => ⟨(ho y hy).2.1, (ho y hy).2.2.1⟩
  rw [Pingo.answer]
  rw [body, get_next] at hr
  by_cases c1 : k < W.L.size
  swap
  · rw [attempt_no A k c1] at hr; obtain rfl := Option.some.inj hr
    exact ⟨none, by rw [if_neg fun e => c1 e.1]; exact Does.ret _ _, trivial⟩
  rw [(fwd_attempt A k c1).next, (fwd_take pl).next, (fwd_scores o).next, proofs.last, done_nil] at hr
  by_cases c2 : Pingo.Passes u b k o
  swap
  · rw [need_no (mt (window_iff A h k c1 o).1 c2)] at hr; obtain rfl := Option.some.inj hr
    exact ⟨none, by rw [if_neg fun e => c2 e.2]; exact Does.ret _ _, trivial⟩
  rw [need_yes ((window_iff A h k c1 o).2 c2), head] at hr
  rw [if_pos ⟨c1, c2⟩]
  simp only [ofFn_bang] at hr
  rw [run_bind] at hr
  have q := mapM_cases (fun a => W.K.check W.O x (ofFn tr) (ofFn fun p => W.readRoots (m p)) b own (ofFn ct) k (ofFn pick) (o a).val a
    (World.putProof (Γ := Γ) (π a))) (fun a => (t a).1) d (fun i s r hr => by have := t3 i s r hr; rcases r with _ | _ <;> exact this) (List.finRange _) []
  generalize ExceptT.run (List.mapM (m := P) _ (List.finRange Γ.row.active) []) = y at hr q
  rcases y with _ | e | y
  · cases hr
  · obtain ⟨a, -, n⟩ := q _ rfl
    obtain rfl := Option.some.inj hr
    refine ⟨none, (does_hash _).seq ((Does.forAll _ t v t1).seq ?_), trivial⟩
    rw [if_neg fun all => n (all a)]; exact Does.ret _ _
  obtain ⟨all, rfl⟩ := q _ rfl
  let view : Dig × (Slot Γ → F) := W.oracle (.view ⟨ct, k, pick, o, π⟩)
  replace hr : (finish W.K b own (ofFn view.1) (ofFn pick) (Folding.total view.2 fun a => ((List.finRange _).map d)[a.val]!) []).run = some r := hr
  simp only [← List.ofFn_eq_map, ofFn_bang] at hr
  refine ⟨_, (does_hash _).seq ((Does.forAll _ t v t1).seq (by
    rw [if_pos fun a => all a (List.mem_finRange a)]
    exact (does_oracles (Can.ask _)).seq ((does_act (vault_answer A view.1 ct k _ view.2 _ d t2)).on _))), ?_⟩
  rcases own with _ | p
  · obtain rfl := Option.some.inj hr
    have : W.K.slot b = none := Option.eq_none_iff_forall_ne_some.2 fun s e => idle rfl ⟨s, (slot_iff A b s).1 e⟩
    refine ⟨rfl, fun z => ?_⟩
    simp only [World.Says, this, Option.map_none, Option.elim_none, List.append_nil]; exact kept_flat _ _ putF
  · obtain ⟨⟨s, hs⟩, -, -, -, -, -, z, hz, en⟩ := ho p rfl
    simp only [finish] at hr
    rw [A.part b ⟨s, hs⟩, (slot_iff A b s).2 hs, some_next] at hr
    obtain rfl := Option.some.inj hr
    refine ⟨rfl, fun _ => ?_⟩
    simp only [World.Says, (slot_iff A b s).2 hs, Option.map_some, Option.elim_some, Option.mem_def.1 hz, en, World.oracle]
    rw [kept_flat _ _ putF]
omit A h

theorem follows_answer : FollowsAt Γ (fun y => ∃ b k c o π, y = .answer b k c o π) := by
  rintro W ok fresh s z v _ x ⟨b, k, pick, o, π, rfl⟩ A hs - ⟨rfl, hπ, mine⟩
  simp only [World.request, List.append_assoc, World.step]
  refine block_follows hs rfl fun x u m tr hz h r hr => ?_
  have hb := h.block
  unfold Matches
  generalize x.blocks[b.val]! = y at hr hb
  generalize eb : u.block b = y' at hb
  cases y <;> cases y' <;> try exact hb.elim
  case approved.approved ct ct' =>
    obtain ⟨idle, rfl⟩ := hb
    obtain ⟨out, d, q⟩ := answers A h none ct' k pick o π hπ (fun _ => idle) (by simp) r (answer_idle .. ▸ hr)
    refine ⟨out, .used, v, d.on _, Apart.rfl, ?_⟩
    rcases r with _ | r <;> rcases out with _ | said <;> first | exact q.elim | rfl | exact ⟨q.1 ▸ trivial, q.2 _⟩
  case proved.proved p ct k' c own π' =>
    obtain ⟨act, e1, e2, e3, e4, e5, -, e6, e7, e8⟩ := hb
    have mine := mine u m tr ct k' c own π' hz eb
    by_cases q : k = k' ∧ c.ct = pick ∧ ∀ a, Γ.seat W.K.j b a = W.K.j → o a = own ∧ π a = π'
    · obtain ⟨rfl, rfl, q3⟩ := q
      obtain ⟨out, d, q⟩ := answers A h (some p) ct k c.ct o π hπ nofun (by
        rintro _ ⟨⟩
        exact ⟨act, e6, e7, e2.symm, e3.symm, fun a ha => ⟨by rw [(q3 a ha).1, e4], by rw [(q3 a ha).2, e5]⟩, e8⟩) r (by rw [← e1, ← answer_own]; exact hr)
      refine ⟨out, .used, v, ?_, Apart.rfl, ?_⟩
      · simp only [_root_.Pingo.blocking]; rw [if_pos ⟨trivial, trivial, q3⟩]; exact d.on _
      · rcases r with _ | r <;> rcases out with _ | said <;> first | exact q.elim | rfl | exact ⟨q.1 ▸ trivial, q.2 _⟩
    · have : ∃ e, r = .error e := by
        obtain ⟨s, hs⟩ := act
        have pl : (ofFn pick).length = 48 := List.length_ofFn
        rw [answer_own, body, get_next] at hr
        by_cases c1 : k < W.L.size
        swap
        · rw [attempt_no A k c1] at hr; exact ⟨_, (Option.some.inj hr).symm⟩
        rw [(fwd_attempt A k c1).next, (fwd_take pl).next, (fwd_scores o).next, run_bind] at hr
        obtain ⟨e, he⟩ := mapM_fails (listedP W.K b (some p) k (ofFn pick) (ofFn fun a => (o a).val)) (fun a => if Γ.seat W.K.j b a = W.K.j then [] else World.putProof (Γ := Γ) (π a))
          (fun a => World.putProof (Γ := Γ) (π a)) (fun a => Γ.seat W.K.j b a = W.K.j) (fun a t ha => ⟨_, by
            simp only [listedP, if_pos ha]
            refine need_no (fun ⟨n1, n2, n3⟩ => q ⟨Fin.ext (n1.trans e2), List.ofFn_injective (e3.symm.trans n2.symm), fun a' ha' => ⟨?_, mine a' ha'⟩⟩) _ _ _
            rw [seat_inj A _ _ (ha'.trans ha.symm)]
            exact ZMod.val_injective _ (by rw [← e4, ← n3, ofFn_bang])⟩)
          (fun a ha => by simp only [listedP, if_neg ha]; exact fwd_take (proof_length A (hπ a))) (List.finRange _) ⟨s, List.mem_finRange s, hs⟩ []
        rw [List.append_nil, List.flatMap_def, ← List.ofFn_eq_map] at he
        rw [he] at hr; exact ⟨_, (Option.some.inj hr).symm⟩
      obtain ⟨e, rfl⟩ := this
      exact ⟨none, .used, v, by simp only [_root_.Pingo.blocking]; rw [if_neg q]; exact Does.ret _ _, Apart.rfl, rfl⟩
  all_goals (obtain rfl := Option.some.inj hr; exact ⟨none, .used, v, Does.ret _ _, Apart.rfl, rfl⟩)

theorem check_proof {W : World Γ} (A : W.Agree) {x tr m b own ct k hash o a proof s q} (h : (W.K.check W.O x tr m b own ct k hash o a proof s).run = some (.ok q)) :
    ∃ π, W.Shaped π ∧ proof = World.putProof (Γ := Γ) π := by
  obtain ⟨y, _, h1, -⟩ := bind_ok h
  exact proof_ok A (within_ok h1).1
theorem decodes_answer : DecodesAt Γ (fun y => ∃ b k c o π, y = .answer b k c o π) := by
  rintro W ok fresh s z v _ x r s' ⟨_, _, _, _, _, rfl⟩ A hs hr
  obtain ⟨b, rest, p, u, m, tr, q, rfl, rfl, h, hq⟩ := block_ok hs hr
  have key (ct own) (hq : (body W.K W.O p (ofFn tr) (ofFn fun p => W.readRoots (m p)) b ct own rest).run = some (.ok q))
      (idle : own = none → ¬ Γ.Active b W.K.j) : ∃ (k : Serial) (pick : Common.Seed) (o : Slot Γ → Coin.Score) (π : Slot Γ → MProof),
      rest = two k.val ++ (ofFn pick ++ (World.scores o ++
        (ofFn fun a => if Γ.seat W.K.j b a = W.K.j then [] else World.putProof (Γ := Γ) (π a)).flatten)) ∧
      ∀ a, Γ.seat W.K.j b a ≠ W.K.j → W.Shaped (π a) := by
    rw [body, get_next] at hq
    obtain ⟨k, _, h1, hq⟩ := bind_ok hq
    obtain ⟨hash, _, h2, hq⟩ := bind_ok hq
    obtain ⟨l, _, h3, hq⟩ := bind_ok hq
    obtain ⟨proofs, _, h4, hq⟩ := bind_ok hq
    obtain ⟨_, _, h5, hq⟩ := bind_ok hq
    obtain ⟨_, _, -, hq⟩ := bind_ok hq
    obtain ⟨Δ, _, h6, -⟩ := bind_ok hq
    obtain ⟨lt, e1⟩ := attempt_ok h1
    obtain ⟨l2, rfl⟩ := take_ok h2
    obtain ⟨o, rfl, rfl⟩ := scores_ok h3
    obtain ⟨f, rfl, -, rfl⟩ := fin_ok _ (fun _ _ => True) (fun a y => if Γ.seat W.K.j b a = W.K.j then [] else y) (fun a t y r e => ⟨trivial, by
      unfold listedP at e
      by_cases c : Γ.seat W.K.j b a = W.K.j
      · rcases own with _ | w
        · exact absurd ⟨a, c⟩ (idle rfl)
        · simp only [if_pos c] at e ⊢
          obtain ⟨_, _, n1, n2⟩ := bind_ok e
          rw [(need_ok n1).2, (pure_ok n2).2]; rfl
      · simp only [if_neg c] at e ⊢; exact (take_ok e).2⟩) h4
    obtain ⟨rfl, -⟩ := done_ok h5
    have sh (a : Slot Γ) : ∃ π, W.Shaped π ∧ f a = World.putProof (Γ := Γ) π := by
      have ex : ∀ (l : List (Slot Γ)) (g : Slot Γ → P F) s y, (l.mapM g s).run = some (.ok y) → ∀ a ∈ l, ∃ s q, (g a s).run = some (.ok q) := by
        intro l g
        induction l with
        | nil => simp
        | cons i l ih =>
          intro s y e a ha
          rw [List.mapM_cons] at e
          obtain ⟨_, _, n1, e⟩ := bind_ok e
          obtain ⟨_, _, n2, -⟩ := bind_ok e
          rcases List.mem_cons.1 ha with rfl | ha
          exacts [⟨_, _, n1⟩, ih _ _ n2 a ha]
      obtain ⟨_, _, e⟩ := ex _ _ _ _ h6 a (List.mem_finRange a)
      simpa only [ofFn_bang] using check_proof A e
    choose π s1 s2 using sh
    exact ⟨⟨k, lt⟩, fix 48 hash, o, π, by simp only [e1, ofFn_fix _ _ l2, s2, List.append_nil], fun a _ => s1 a⟩
  have hb := h.block
  generalize p.blocks[b.val]! = y at hq hb
  generalize eb : u.block b = y' at hb
  cases y <;> try cases hq
  all_goals cases y' <;> try exact hb.elim
  · obtain ⟨k, pick, o, π, rfl, sh⟩ := key _ none hq fun _ => hb.1
    refine ⟨.answer b k pick o π, rfl, fun _ => trivial, by simp only [World.request, List.append_assoc], fun a => sh a fun e => hb.1 ⟨a, e⟩, ?_⟩
    rintro _ _ _ _ _ _ _ _ ⟨⟩ e; rw [eb] at e; cases e
  · rename_i π'
    obtain ⟨k, pick, o, π, rfl, sh⟩ := key _ (some _) hq nofun
    refine ⟨.answer b k pick o fun a => if Γ.seat W.K.j b a = W.K.j then π' else π a, rfl, fun _ => trivial, ?_, fun a => ?_, ?_⟩
    · simp only [World.request, List.append_assoc]
      congr 6; funext a; split <;> rfl
    · dsimp only; split
      exacts [hb.2.2.2.2.2.2.1, sh a ‹_›]
    · rintro _ _ _ _ _ _ _ _ ⟨⟩ e a ha; rw [eb] at e; cases e; exact if_pos ha
end Pl

end Refine.Pingo
