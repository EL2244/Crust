import Nunatak.Engine.Witness.WireRuns.Steps
/-! # A run over bytes with no slip on keys

Let the name oracle give every request the same name. Let the keys of the hidden seeds at that name differ from each other
and from those of the seeds that the forger holds. A network that calls the digest and the MACs under no hidden key then meets
no slip on keys. -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
open Nunatak.Engine.Reaches (All all_map all_true all_bind allKeys keysOf_sublist)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} {α β : Type}

/-- Each run with a name has the name `sd`, each key of the forger meets `ok`, and no slip on keys came. -/
structure Still (sd : Sid) (ok : B32 → Prop) (z : RState F M) : Prop where
  names : ∀ r ∈ z.runs, ∀ s, r.sid = some s → s = sd
  held : ∀ k ∈ z.forgerKeys, ok k
  slips : SlipKind.key ∉ z.slips
namespace Still
variable {sd : Sid} {ok : B32 → Prop} {z : RState F M} (h : Still sd ok z)
include h
theorem slip {k : SlipKind} (hk : k ≠ .key) (b : Prop) : Still sd ok (z.slip k b) := by
  unfold RState.slip
  split
  · exact ⟨h.names, h.held, fun e => (List.mem_append.1 e).elim h.slips fun e => hk (List.mem_singleton.1 e).symm⟩
  · exact h
theorem keyCheck {hid : List B32} (n : hid.Nodup ∧ ∀ k ∈ hid, ¬ ok k) : Still sd ok (z.keyCheck hid) := by
  unfold RState.keyCheck RState.slip
  rw [if_neg (not_or.2 ⟨fun ⟨k, a, b⟩ => n.2 k b (h.held k a), not_not.2 n.1⟩)]
  exact h
theorem more {l : List B32} (hl : ∀ k ∈ l, ok k) : Still sd ok { z with forgerKeys := z.forgerKeys ++ l } :=
  ⟨h.names, fun k e => (List.mem_append.1 e).elim (h.held k) (hl k), h.slips⟩
theorem named (rq : Request) (s : Sid) : Still sd ok (z.named rq s) := by
  have h' : Still sd ok (if rq.plan.Ok then z.reads rq.plan else z) := by
    split
    exacts [⟨h.names, h.held, h.slips⟩, h]
  have h'' := h'.slip (k := .clash) (by decide) ((if rq.plan.Ok then z.reads rq.plan else z).clash rq s)
  exact ⟨h''.names, h''.held, h''.slips⟩
theorem setRun (i : ℕ) {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) : Still sd ok (z.setRun i r) :=
  ⟨fun r' e => (List.mem_or_eq_of_mem_set e).elim (h.names r') fun e => e ▸ hr, h.held, h.slips⟩
theorem push {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) : Still sd ok { z with runs := z.runs ++ [r] } :=
  ⟨fun r' e => (List.mem_append.1 e).elim (h.names r') fun e => List.mem_singleton.1 e ▸ hr, h.held, h.slips⟩
theorem same {z' : RState F M} (e : z'.runs = z.runs ∧ z'.forgerKeys = z.forgerKeys ∧ z'.slips = z.slips := by exact ⟨rfl, rfl, rfl⟩) :
    Still sd ok z' := ⟨e.1 ▸ h.names, e.2.1 ▸ h.held, e.2.2 ▸ h.slips⟩
theorem drop (p : Party) (plan : Plan) : Still sd ok (z.drop p plan) := h.same
theorem keep (r : Run F M) (I : Inputs F M) : Still sd ok (z.keep r I) := h.same
theorem join (rq : Request) (s : Sid) (idx : List ℕ) : Still sd ok (z.join rq s idx) := h.same
theorem failRun (i : ℕ) {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) : Still sd ok (z.failRun i r) := by
  unfold RState.failRun
  split_ifs
  exacts [h.setRun _ hr, (h.setRun _ (by exact hr)).drop _ _]
theorem at' {i : ℕ} {r : Run F M} (e : z.runs[i]? = some r) : ∀ s, r.sid = some s → s = sd := h.names r (List.mem_of_getElem? e)
end Still

/-! ## Networks that call under no hidden key -/
/-- The key of a call of the digest or of a MAC meets `ok`. -/
def Allowed (ok : B32 → Prop) : (W.Q ⊕ Call F M) ⊕ Wire.Ask F M → Prop
  | .inl (.inr (.digest k ..)) | .inl (.inr (.mac k _)) | .inr (.hash (.mac k ..)) => ok k
  | .inr (.pass (.onlineKey _) _) => False
  | _ => True
/-- The answer to a call for a name is `sd`. -/
def Named (sd : Sid) : (x : (W.Q ⊕ Call F M) ⊕ Wire.Ask F M) → Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M) x → Prop
  | .inl (.inr (.sid _)), v => v = sd
  | _, _ => True
/-- If each name is `sd`, the network's keys meet `ok` and its result meets `P`. -/
def Mild (sd : Sid) (ok : B32 → Prop) (P : α → Prop) :
    Prog ((W.Q ⊕ Call F M) ⊕ Wire.Ask F M) (Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M)) α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Mild sd ok P (k b)
  | .ask x k => Allowed ok x ∧ ∀ v, Named sd x v → Mild sd ok P (k v)
/-- The keys of a program of a party meet `ok`. -/
def Keyed (ok : B32 → Prop) : Prog (Call F M) (Call.Reply F M) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Keyed ok (k b)
  | .ask x k => Allowed (W := .plain (fun _ _ => 0) fun _ => Classical.arbitrary _) ok (.inl (.inr x)) ∧ ∀ v, Keyed ok (k v)
section Mild
variable {sd : Sid} {ok : B32 → Prop}
theorem Mild.seq {P : α → Prop} {P' : β → Prop} {p : ByteNet W F M α} {f : α → ByteNet W F M β} (hp : Mild sd ok P p)
    (hf : ∀ a, P a → Mild sd ok P' (f a)) : Mild sd ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun v e => ih v (hp.2 v e)⟩
theorem mild_ask {x : Wire.Ask F M} (h : Allowed (W := W) ok (.inr x)) : Mild sd ok (fun _ => True) (ask (W := W) x) :=
  ⟨h, fun _ _ => trivial⟩
theorem mild_hash {p : Engine.Ask F M α} (h : Keyed ok p) : Mild sd ok (fun _ => True) (pass (Net.hash (W := W) p)) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨by have := h.1; cases x <;> exact this, fun v _ => ih v (h.2 v)⟩
theorem keyed_bind {p : Engine.Ask F M α} {f : α → Engine.Ask F M β} (hp : Keyed ok p) (hf : ∀ a, Keyed ok (f a)) :
    Keyed ok (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem keyed_digests (I : Inputs F M) (P : Part F M) (h : ok (I.seedD I.sid).salt) : Keyed ok (I.digests P) := by
  cases P
  · trivial
  · repeat refine ⟨h, fun _ => ?_⟩
    trivial
theorem keyed_nextBody (I : Inputs F M) (P : Part F M) (st : RunState F M) (h : ok (I.seedD I.sid).salt)
    (h' : ok (I.seedC I.sid).exchangeMac) : Keyed ok (I.nextBody P st) := by
  have h1 := keyed_digests I P h
  have h2 (gs) : Keyed ok (I.dealerCoins gs) := by
    repeat refine ⟨trivial, fun _ => ?_⟩
    trivial
  have ite {α : Type} {c : Prop} [Decidable c] {p q : Engine.Ask F M α} (hp : Keyed ok p) (hq : Keyed ok q) :
      Keyed ok (if c then p else q) := by split <;> assumption
  exact keyed_bind h1 fun _ => keyed_bind (ite (keyed_bind (keyed_bind h1 fun _ => keyed_bind (h2 _) fun _ => trivial)
    fun _ => trivial) trivial) fun _ => keyed_bind (ite ⟨trivial, fun _ => trivial⟩ trivial) fun _ => ite ⟨h', fun _ => trivial⟩ trivial
theorem keyed_deal (d : Deal F M) (h₁ : ok (d.sB d.sd).salt) (h₂ : ok (d.sA d.sd).linkMac) (h₃ : ok (d.sB d.sd).linkMac) :
    Keyed ok d.prog := by
  refine keyed_bind ⟨h₁, fun _ => trivial⟩ fun _ => keyed_bind ?_ fun _ =>
    ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨h₂, fun _ => ⟨h₃, fun _ => trivial⟩⟩⟩⟩
  repeat refine ⟨trivial, fun _ => ⟨h₁, fun _ => ?_⟩⟩
  exact ⟨trivial, fun _ => trivial⟩
end Mild

/-! ## The host keeps still -/
variable [EarlyRule] (C : Code F M L) {c : Corruption} {Fw : PairKey → Sid → Record F M L} (a : Rho × Mat) (s : Pair)
  (piece : Party → ModPair) {keys : Party → PairKey} {sv : Party → Sid → Seed F M} (H : (y : Hash) → y.Reply)
  (Pd : Party → Sid → Pads L) (g : (y : W.Q) → W.R y) {o : (y : Call F M) → Call.Reply F M y} {sd : Sid}
/-- The key is no key of a hidden seed at the name `sd`. -/
def Open (c : Corruption) (sv : Party → Sid → Seed F M) (sd : Sid) (k : B32) : Prop := ∀ p, hiddenKey c p → k ∉ allKeys (sv p sd)
/-- The keys of the hidden seeds at the name `sd` differ from each other and from those of the seeds that the forger holds. -/
structure Spread (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey) (sv : Party → Sid → Seed F M)
    (sd : Sid) : Prop where
  own : ∀ p, hiddenKey c p → (allKeys (sv p sd)).Nodup
  hidden : ∀ p p', hiddenKey c p → hiddenKey c p' → p ≠ p' → ∀ k ∈ allKeys (sv p sd), k ∉ allKeys (sv p' sd)
  known : ∀ p, ¬ hiddenKey c p → ∀ k ∈ allKeys (seeds Fw (keys p) sd), Open c sv sd k
/-- The keys noted so far differ, and each is a key of a hidden seed that was read at the name `sd`. -/
def Noted (c : Corruption) (sv : Party → Sid → Seed F M) (sd : Sid) (t : RandState F M) : Prop :=
  t.hiddenKeys.Nodup ∧ ∀ k ∈ t.hiddenKeys, ∃ p, hiddenKey c p ∧ (p, sd) ∈ t.readSeeds ∧ k ∈ allKeys (sv p sd)
omit [EarlyRule] in
theorem Noted.apart {t : RandState F M} (h : Noted c sv sd t) : t.hiddenKeys.Nodup ∧ ∀ k ∈ t.hiddenKeys, ¬ Open c sv sd k :=
  ⟨h.1, fun k e q => let ⟨p, h1, _, h2⟩ := h.2 k e; q p h1 h2⟩
variable {g} (ho : ∀ rq, o (.sid rq) = sd) (hv : Spread c Fw keys sv sd) {z : RState F M} {t : RandState F M}
  (hz : Still sd (Open c sv sd) z) (ht : Noted c sv sd t)
section Hook
include ht
theorem src_none (p s') : All (Reaches.both g o) (fun r => Noted c sv sd r.2)
    ((fixedHook W c Fw a s piece keys sv).src p none s' t) := by
  simp only [hook]
  split <;> exact ht
include hv
theorem src_some (p rq) : All (Reaches.both g o) (fun r => Noted c sv sd r.2 ∧ (¬ hiddenKey c p → r.1 = seeds Fw (keys p) sd))
    ((fixedHook W c Fw a s piece keys sv).src p (some rq) sd t) := by
  simp only [hook]
  split
  swap; · exact ⟨ht, fun _ => rfl⟩
  next hp =>
  refine ⟨?_, fun e => absurd hp e⟩
  simp only [note]
  split
  · exact ht
  next new =>
  refine ⟨List.nodup_append.2 ⟨ht.1, (hv.own p hp).sublist (keysOf_sublist ..), ?_⟩, fun k hk => ?_⟩
  · rintro k hk _ hk' rfl
    obtain ⟨p', h0, h1, h2⟩ := ht.2 k hk
    exact hv.hidden p' p h0 hp (by rintro rfl; exact new h1) k h2 ((keysOf_sublist ..).subset hk')
  · rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p', h0, h1, h2⟩ := ht.2 k hk
      exact ⟨p', h0, List.mem_append_left _ h1, h2⟩
    · exact ⟨p, hp, by simp, (keysOf_sublist ..).subset hk⟩
theorem fetch_noted (p rq) : All (Reaches.both g o) (fun r => Noted c sv sd r.2 ∧ (¬ hiddenKey c p → r.1 sd = seeds Fw (keys p) sd))
    ((fixedHook W c Fw a s piece keys sv).fetch p rq sd t) := by
  have fold (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (t : RandState F M) (ht : Noted c sv sd t) :
      All (Reaches.both g o) (fun r => Noted c sv sd r.2) (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
        let (v, s) ← (fixedHook W c Fw a s piece keys sv).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (acc, t)) := by
    induction l generalizing acc t with
    | nil => exact ht
    | cons x l ih => rw [List.foldlM_cons, bind_assoc]; exact (src_none a s piece ht ..).seq fun _ e => ih _ _ e
  exact (src_some a s piece hv ht p rq).seq fun r e => (fold _ _ _ e.1).seq fun _ e' => ⟨e', fun q => (if_pos rfl).trans (e.2 q)⟩
include hz
theorem seedsZ_still (rq) : All (Reaches.both g o) (fun r => Still sd (Open c sv sd) r.2.1 ∧ Noted c sv sd r.2.2)
    ((fixedHook W c Fw a s piece keys sv).seedsZ c rq sd z t) := by
  have ks {K : Piece} {v : Seed F M} (e : ¬ hiddenKey c (rq.plan.roles (lacking K)) → v = seeds Fw (keys (rq.plan.roles (lacking K))) sd) :
      ∀ k ∈ (if hiddenKey c (rq.plan.roles (lacking K)) then [] else keysOf K v), Open c sv sd k := fun k hk => by
    split at hk
    · cases hk
    · next q => exact hv.known _ q k ((keysOf_sublist ..).subset (e q ▸ hk))
  rw [Hook.seedsZ, Hook.seeds, bind_assoc]
  refine (fetch_noted a s piece hv ht ..).seq fun r₀ e₀ => ?_
  rw [bind_assoc]
  refine (fetch_noted a s piece hv e₀.1 ..).seq fun r₁ e₁ => ?_
  rw [bind_assoc]
  exact (fetch_noted a s piece hv e₁.1 ..).seq fun r₂ e₂ =>
    ⟨(((hz.more (ks e₀.2)).more (ks e₁.2)).more (ks e₂.2)).keyCheck e₂.1.apart, e₂.1⟩
end Hook
theorem run_still (p : Engine.Ask F M α) (t) :
    All (Reaches.both g o) (fun r => r.2 = t) ((fixedHook W c Fw a s piece keys sv).run p t) := by
  rw [show (fixedHook W c Fw a s piece keys sv).run p t = _ from serve_still _ p t]
  exact (all_map _).2 ((all_true _ _).mono fun _ _ => rfl)
include hv hz ht
theorem takeBody_still (i : ℕ) {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) (b : Body F) :
    All (Reaches.both g o) (fun x => Still sd (Open c sv sd) x.2.1 ∧ Noted c sv sd x.2.2)
      (z.takeBody (fixedHook W c Fw a s piece keys sv) a.2 c piece i r b t) := by
  unfold RState.takeBody
  split
  swap; · exact ⟨hz, ht⟩
  rename_i e _
  obtain rfl := hr _ e
  split
  swap; · exact ⟨hz, ht⟩
  refine (seedsZ_still a s piece hv hz ht _).seq ?_
  rintro ⟨seed, z₁, s₁⟩ ⟨hz₁, hs₁⟩
  refine (run_still a s piece _ _).seq ?_
  rintro ⟨⟨out, st⟩, _⟩ rfl
  dsimp only at hz₁ hs₁ ⊢
  have k (b₁ b₂ b₃ : Prop) (r' : Run F M) (e : r'.sid = r.sid) := (((hz₁.slip (k := .coin) (by decide) b₁).slip
    (k := .dealerRel) (by decide) b₂).slip (k := .signerRel) (by decide) b₃).setRun i (r := r') (e ▸ hr)
  split
  · refine ⟨?_, hs₁⟩
    dsimp only
    split_ifs
    exacts [k _ _ _ _ (by rfl), (k _ _ _ _ (by rfl)).drop _ _]
  · split_ifs
    exacts [⟨((k _ _ _ _ (by rfl)).keep _ _).join .., hs₁⟩, ⟨(k _ _ _ _ (by rfl)).keep _ _, hs₁⟩, ⟨k _ _ _ _ (by rfl), hs₁⟩]
theorem part_still (i x mac) : All (Reaches.both g o) (fun r => Still sd (Open c sv sd) r.2.1 ∧ Noted c sv sd r.2.2)
    (engine (fixedHook W c Fw a s piece keys sv) a.2 c piece (.inr (.part i x mac)) (z, t)) := by
  rcases x with x | x <;> simp only [engine] <;> split
  all_goals try exact ⟨hz, ht⟩
  all_goals
    rename_i r hi
    have hr := hz.at' hi
    split
    swap; · exact ⟨hz, ht⟩
    rename_i e
    obtain rfl := hr _ e
    split
    swap; · exact ⟨hz, ht⟩
    refine (seedsZ_still a s piece hv hz ht _).seq ?_
    rintro ⟨seed, z₁, s₁⟩ ⟨hz₁, hs₁⟩
    dsimp only at hz₁ hs₁ ⊢
    refine (run_still a s piece _ _).seq ?_
    rintro ⟨mac', _⟩ rfl
    dsimp only at hz₁ hs₁ ⊢
    have k (b : Prop) (r' : Run F M) (e : r'.sid = r.sid) := (hz₁.slip (k := .part) (by decide) b).setRun i (r := r') (e ▸ hr)
    split
    swap; · exact ⟨k _ _ (by rfl), hs₁⟩
    refine (run_still a s piece _ _).seq ?_
    rintro ⟨gs, _⟩ rfl
    dsimp only
    split
    · refine (run_still a s piece _ _).seq ?_
      rintro ⟨⟨out, st⟩, _⟩ rfl
      exact ⟨k _ _ (by rfl), hs₁⟩
    · exact ⟨k _ _ (by rfl), hs₁⟩
omit hv in
theorem answer_still (i y) (f : Prop) : All (Reaches.both g o) (fun r => Still sd (Open c sv sd) r.2.1.1 ∧ Noted c sv sd r.2.1.2)
    ((fun r => (r.1, (r.2, f))) <$> answer C (fixedHook W c Fw a s piece keys sv) (fun y => pure (H y))
      (fun p nm i j => pure (Pd p nm i j)) i y (z, t)) := by
  unfold answer
  split
  · exact (all_map _).2 ((src_none a s piece ht ..).seq fun _ e => ⟨hz, e⟩)
  · exact ⟨hz, ht⟩
include ho
theorem host_still (x) (hx : Allowed (Open c sv sd) x) (f : Prop) :
    All (Reaches.both g o) (fun r => Named sd x r.1 ∧ Still sd (Open c sv sd) r.2.1.1 ∧ Noted c sv sd r.2.1.2)
      (fixedHost W C c Fw a s piece keys sv H Pd x ((z, t), f)) := by
  have name (rq) : All (Reaches.both g o) (fun r : Sid × RandState F M => r = (sd, t))
      ((fixedHook W c Fw a s piece keys sv).ora (.inr (.sid rq)) t) := congrArg (·, t) (ho rq)
  rcases x with (y | y) | (_ | _) | ⟨x, hx'⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact ⟨trivial, hz.keyCheck ht.apart, ht⟩
  · cases y
    case sid => exact ⟨ho _, (hz.named ..).keyCheck ht.apart, ht⟩
    case digest => exact ⟨trivial, (hz.more (List.forall_mem_singleton.2 hx)).keyCheck ht.apart, ht⟩
    case mac => exact ⟨trivial, (hz.more (List.forall_mem_singleton.2 hx)).keyCheck ht.apart, ht⟩
    all_goals exact ⟨trivial, hz.keyCheck ht.apart, ht⟩
  · exact ⟨trivial, hz, ht⟩
  · exact ⟨trivial, (hz.more (List.forall_mem_singleton.2 hx)).keyCheck ht.apart, ht⟩
  · refine (all_map _).2 (All.mono (P := fun r => Still sd (Open c sv sd) r.2.1 ∧ Noted c sv sd r.2.2) ?_ fun _ e => ⟨trivial, e⟩)
    cases x <;> try first | exact absurd hx' Bool.false_ne_true | exact hx.elim
    case start plan =>
      simp only [engine]
      split_ifs
      · exact fun n => ⟨((hz.slip (k := .fresh) (by decide) _).same (z' := RState.reads _ _)).push fun _ e => (nomatch e), ht⟩
      · exact ⟨hz, ht⟩
    case join plan n₁ =>
      simp only [engine]
      split_ifs
      swap; · exact ⟨hz, ht⟩
      refine fun n => (name _).seq ?_
      rintro _ rfl
      exact (seedsZ_still a s piece hv ((hz.slip (by decide) _).named ..) ht _).seq fun _ e =>
        ⟨e.1.push fun _ e => (Option.some.inj e).symm, e.2⟩
    case adopt i n₂ =>
      simp only [engine]
      repeat' split
      all_goals try exact ⟨hz, ht⟩
      refine (name _).seq ?_
      rintro _ rfl
      exact (seedsZ_still a s piece hv (hz.named ..) ht _).seq fun _ e => ⟨e.1.setRun _ fun _ e => (Option.some.inj e).symm, e.2⟩
    case deal rq t₁ t₂ =>
      simp only [engine]
      split_ifs
      swap; · exact ⟨hz, ht⟩
      refine (name _).seq ?_
      rintro _ rfl
      refine (seedsZ_still a s piece hv (hz.named ..) ht _).seq ?_
      rintro ⟨seed, z₁, s₁⟩ ⟨hz₁, hs₁⟩
      dsimp only
      split_ifs
      · refine (run_still a s piece _ _).seq ?_
        rintro ⟨out, _⟩ rfl
        exact ⟨hz₁.same, hs₁⟩
      · exact ⟨hz₁, hs₁⟩
    case sign y =>
      cases y <;> simp only [engine] <;> first
        | exact ⟨hz, ht⟩
        | exact (all_map _).2 ((all_map _).2 ((all_true _ _).mono fun _ _ => ⟨hz, ht⟩))
  · exact (part_still a s piece hv hz ht ..).seq fun r e => (answer_still C a s piece H Pd e.1 e.2 ..).mono fun _ e => ⟨trivial, e⟩
  simp only [host, unwrap_eq]
  split
  swap; · exact ⟨trivial, hz, ht⟩
  rename_i r v hi _
  split
  swap; · exact ⟨trivial, hz, ht⟩
  refine (src_none a s piece ht ..).seq fun u e => ?_
  rw [pure_bind]
  split
  · exact ⟨trivial, hz.failRun _ (hz.at' hi), e⟩
  · exact (takeBody_still a s piece hv hz e _ (hz.at' hi) _).seq fun r e =>
      (answer_still C a s piece H Pd e.1 e.2 ..).mono fun _ e => ⟨trivial, e⟩
omit hz ht in
/-- **No slip on keys.** -/
theorem serve_still' {P : α → Prop} {N : ByteNet W F M α} (hN : Mild sd (Open c sv sd) P N) : ∀ {z t} (f : Prop),
    Still sd (Open c sv sd) z → Noted c sv sd t → All (Reaches.both g o) (fun r => SlipKind.key ∉ r.2.1.1.slips)
      (N.serve (fixedHost W C c Fw a s piece keys sv H Pd) ((z, t), f)) := by
  induction N with
  | ret a => exact fun _ hz _ => hz.slips
  | draw l k ih => exact fun f hz ht b => ih b (hN b) f hz ht
  | ask x k ih =>
    exact fun f hz ht => (host_still C a s piece H Pd ho hv hz ht x hN.1 f).seq fun r e => ih r.1 (hN.2 _ e.1) r.2.2 e.2.1 e.2.2
end Nunatak.Engine.Wire.Carried
