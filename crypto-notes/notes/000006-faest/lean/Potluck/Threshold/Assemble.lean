import Potluck.Threshold.Count
/-! The four hops give the bound for the threshold game. -/
namespace Faest.Thr.Asm
open Prog hiding pure bind
open Group
variable {G : Group} {α β σ : Type} {S S' : Sig} (H : Query → G.C.Ans)

theorem all_lift {P : α → Prop} {p : Prog S α} (h : All P p) (g : (q : S.Q) → Prog S' (S.R q)) : All P (p.lift g) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact all_bind.2 (all_of_forall (fun r => ih r (h r)) _)
theorem skip {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h _)

theorem ex_keyGen (f) : ex H G.C.keyGen f = (G.C.keyGen (S := Sig.empty)).expect f := rfl
theorem ex_deal (k f) : ex H (G.deal k) f = (G.deal (S := Sig.empty) k).expect f := by
  simp only [ex, under, deal, bind_eq, pure_eq, lift_bind, lift_pure, (samples_random _).lift,
    (((samples_random _).vec _).vec _).lift]
theorem simulate_deal (h : Handler S S' σ) (s k) : (G.deal k).simulate h s = (G.deal k).bind fun a => .pure (a, s) := by
  simp only [deal, bind_eq, pure_eq, simulate_bind, simulate_pure, (samples_random _).simulate,
    (((samples_random _).vec _).vec _).simulate, bind_assoc', pure_bind']

theorem noCoin_hash (C : Ctx) (t i n) : NoCoin (C.hash t i n) := fun _ => trivial
theorem noCoin_verify (C : Ctx) (pk msg s) : NoCoin (C.verifyBits' pk msg s) := by
  have hh := noCoin_hash C
  unfold Ctx.verifyBits'; split; · trivial
  simp only [Ctx.verify', Ctx.digest, Ctx.label, bind_eq, pure_eq]
  refine (hh _ _ _).bind fun _ => (hh _ _ _).bind fun _ => (hh _ _ _).bind fun _ => ?_
  split; · trivial
  refine NoCoin.bind ?_ fun _ => ?_
  · unfold Ctx.uhash; split; trivial; exact hh _ _ _
  split; · trivial
  refine NoCoin.bind ?_ fun _ => (hh _ _ _).bind fun _ => (hh _ _ _).bind fun _ => (hh _ _ _).bind fun _ => trivial
  simp only [Ctx.reconstruct, Ctx.hashComs, Ctx.h5, bind_eq, pure_eq]
  exact ((noCoin_mapList (fun _ => hh _ _ _) _).bind fun _ => hh _ _ _).bind fun _ =>
    (noCoin_mapList (fun _ => hh _ _ _) _).bind fun _ => trivial

theorem ex_mapList {g : α → Prog G.C.O β} (hg : ∀ a, NoCoin (g a)) (l f) :
    ex H (mapList g l) f = f (l.map fun a => val H (g a)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [mapList, ex_bind, ex_pure, ih, ex_val H (hg a), List.map_cons]

theorem ex_verify (pk msg s f) : ex H (G.C.verifyBits' pk msg s) f = f (val H (G.C.verifyBits' pk msg s)) :=
  ex_val H (noCoin_verify _ _ _ _) f
theorem ex_digest (pk msg f) : ex H (G.C.digest pk msg) f = f (val H (G.C.digest pk msg)) := rfl
theorem samples_keys : Samples fun S => (vec (vec (bits _) _) _ : Prog S G.PairKeys) := ((samples_bits _).vec _).vec _

/-- The threshold experiment, with payoff `F`. -/
noncomputable def real (A : PK G.C.P → Prog G.Api α) (F : PK G.C.P → α → State G → Rat) : Rat :=
  (G.C.keyGen (S := Sig.empty)).expect fun kp => (G.deal (S := Sig.empty) ⟨kp.1⟩).expect fun sh =>
    avg fun keys : G.PairKeys => ex H ((A kp.2).simulate (G.oracles kp.1 kp.2 sh keys) {}) fun r => F kp.2 r.1 r.2

/-- The simulated experiment, with a payoff that sees what the single signer issued. -/
def ideal (A : PK G.C.P → Prog G.Api α) (F : PK G.C.P → α → G.C.Signed → Rat) : Rat :=
  (G.C.keyGen (S := Sig.empty)).expect fun kp =>
    ex H ((G.simulated kp.2 (A kp.2)).simulate (G.C.preOracles kp.1 kp.2) {}) fun r => F kp.2 r.1 r.2.signed

theorem expect_le_add (p : Prog Sig.empty α) {f g : α → Rat} {c : Rat} (h : ∀ a, f a ≤ g a + c) :
    p.expect f ≤ p.expect g + c := by
  have := expect_mono p h
  rwa [expect_add, expect_const] at this

theorem avg_le_add [Enum α] [Nonempty α] {f g : α → Rat} {c : Rat} (h : ∀ a, f a ≤ g a + c) : avg f ≤ avg g + c := by
  have := avg_mono h
  rwa [avg_add, avg_const] at this

structure Hops (G : Group) : Prop where
  key : KeyHop G
  seed : SeedHop G
  mask : MaskHop G
  core : CoreHop G

/-- The part of `Bounded` on which the error depends. -/
def Limited (A : PK G.C.P → Prog G.Api α) (q : Budget) : Prop :=
  ∀ pk, (A pk).AtMost Call.isPresign q.presign ∧ (A pk).AtMost Call.isPrf q.prf ∧ (A pk).AtMost Call.isRound2 q.round2

/-- The four hops in a row, for any program and any winning condition. -/
theorem hops (h : Hops G) {A : PK G.C.P → Prog G.Api α} {q} (hA : Limited A q) (W : PK G.C.P → α → G.C.Signed → Prop) :
    real H A (fun pk o s => ind (WinsMid pk H ⟨s.corrupt, s.sessions, s.signed⟩ s.votes (W pk o))) ≤
      ideal H A (fun pk o L => ind (W pk o L)) + G.epsThreshold q := by
  refine expect_le_add _ fun kp => ?_
  have e : G.epsThreshold q = (q.round2 : Rat) / 2 ^ G.C.P.lam + (q.prf : Rat) / 2 ^ (2 * G.C.P.lam)
      + 3 * (q.presign : Rat) / 2 ^ G.C.P.lam := by
    simp only [epsThreshold, Rat.div_def, Rat.natCast_mul, Rat.natCast_add]
    generalize ((2 : Rat) ^ G.C.P.lam)⁻¹ = x, ((2 : Rat) ^ (2 * G.C.P.lam))⁻¹ = y
    grind
  obtain ⟨hp, he, h2⟩ := hA kp.2
  simp only [simulated, bind_eq, pure_eq, simulate_bind, simulate_pure, simulate_deal, samples_keys.simulate, ex_bind,
    ex_pure, ex_deal, samples_keys.ex]
  rw [expect_avg_comm]
  refine Rat.le_trans (avg_le_add fun keys => h.key H kp.1 kp.2 keys _ _ hp _ (fun _ => ind_nonneg _) fun _ => ind_le_one _) ?_
  rw [e, ← Rat.add_assoc, Rat.add_le_add_right, ← expect_avg_comm]
  refine expect_le_add _ fun sh =>
    Rat.le_trans (h.seed H kp.1 kp.2 sh _ _ he fun o b v => WinsMid kp.2 H b v (W kp.2 o)) ?_
  rw [← Rat.add_assoc, Rat.add_le_add_right]
  refine avg_le_add fun keys => ?_
  have h3 := h.mask H kp.1 kp.2 ((A kp.2).simulate (G.outer sh keys) {}) fun o => W kp.2 o.1
  have h4 := h.core H kp.1 kp.2 _ _ (Count.core_round2 h2 sh keys kp.2) fun o => W kp.2 o.1.1
  exact Rat.le_trans h3 h4

/-! ## Collisions -/

def Coll (pk : PK G.C.P) (msg : Bits) (s : State G) : Prop :=
  ∃ v ∈ s.votes, v.msg ≠ msg ∧ v.req.mu = val H (G.C.digest pk msg)

def Hashed (pk : PK G.C.P) (votes : List (Vote G)) : Prop := ∀ v ∈ votes, v.req.mu = val H (G.C.digest pk v.msg)

theorem hashed (k pk sh keys) (A : Prog G.Api α) :
    All (fun r => Hashed H pk r.2.votes) (under H (A.simulate (G.oracles k pk sh keys) {})) := by
  rw [under, lift_simulate]
  refine all_simulate (I := fun s : State G => Hashed H pk s.votes) (fun q s hs => ?_) A fun _ h => nomatch h
  cases q <;> simp only [oracles, bind_eq, pure_eq]
  case round1 sid i Q msg =>
    split; · exact hs
    split; · exact hs
    rw [lift_bind]
    refine All.bind (P := (· = val H (G.C.digest pk msg))) (show val H (G.C.digest pk msg) = _ from rfl) fun mu e => all_lift ?_ _
    split; · exact hs
    exact skip fun _ => List.forall_mem_cons.2 ⟨e, hs⟩
  all_goals refine all_lift ?_ _
  case corrupt => split <;> exact hs
  case presign =>
    split; · exact hs
    refine skip fun _ => skip fun _ => skip fun _ => ?_
    split; · exact hs
    exact skip fun _ => skip fun _ => skip fun _ => hs
  case round2 =>
    split; · exact hs
    split; · exact hs
    exact skip fun _ => skip fun _ => hs
  all_goals exact skip fun _ => hs

theorem coll_le (A : G.Forger) :
    real H A (fun pk o s => ind (Coll H pk o.1 s)) ≤ probWith H (G.C.collisionGame (G.collisionFinder A)) := by
  have hd (pk m) : G.C.hash .H20 (G.C.z0 pk m) (2 * G.C.P.lam) = G.C.digest pk m := rfl
  simp only [probWith_eq, Ctx.collisionGame, collisionFinder, play, bind_eq, pure_eq, ex_bind, ex_pure, ex_keyGen,
    ex_deal, samples_keys.ex, hd, ex_digest]
  refine expect_mono _ fun kp => expect_mono _ fun sh => avg_mono fun keys =>
    expect_mono_on (hashed H _ _ _ _ _) fun r hr => ind_mono ?_
  rintro ⟨e, he, hc⟩
  generalize hf : List.find? _ _ = x
  cases x with
  | none => exact absurd (decide_eq_true hc) (List.find?_eq_none.1 hf e he)
  | some x =>
    have h1 := List.find?_some hf
    rw [decide_eq_true_eq, hr x (List.mem_of_find?_eq_some hf)] at h1
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨fun h => h1.1 (List.append_cancel_left h).symm, h1.2.symm⟩

/-- The `N(msg)` signatures that the game accounts for. -/
def accounted (pk : PK G.C.P) (msg : Bits) (s : State G) : List (Option (Signature G.C.P)) :=
  ((s.sessions.filter fun e => (G.complete s.corrupt (s.votes.filter (·.msg = msg))).any (·.sid = e.1)).map fun e =>
    val H (G.C.finish e.2.1 (val H (G.C.digest pk msg)))) ++ (s.signed.filter (·.1 = msg)).map (·.2)

theorem length_accounted (pk msg) (s : State G) : (accounted H pk msg s).length = G.timesSigned s msg := by
  simp only [accounted, timesSigned, List.length_append, List.length_map, List.countP_eq_length_filter]

theorem complete_filter {c votes} {r : Request G} (h : r ∈ G.complete c votes) {p : Vote G → Bool}
    (hp : ∀ v ∈ votes, v.req = r → p v = true) : r ∈ G.complete c (votes.filter p) := by
  simp only [complete, List.mem_filter, List.mem_map, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h ⊢
  exact ⟨h.1.imp fun v h => ⟨⟨h.1, hp v h.1 h.2⟩, h.2⟩,
    fun i hi => (h.2 i hi).imp_right (Exists.imp fun v h => ⟨⟨h.1, hp v h.1 h.2.1⟩, h.2⟩)⟩

theorem winsMid {pk msg} {s : State G} (hs : G.singleUse s = true) (hc : ¬ Coll H pk msg s) {W : G.C.Signed → Prop}
    (hw : ∀ L : G.C.Signed, (∀ x ∈ L, x.1 = msg → x.2 ∈ accounted H pk msg s) → W L) :
    WinsMid pk H ⟨s.corrupt, s.sessions, s.signed⟩ s.votes W := by
  refine ⟨?_, fun L hL => hw L fun x hx e => ?_⟩
  · rintro _ _ _ ⟨r, hr, e, rfl⟩ ⟨r', hr', e', rfl⟩
    exact of_decide_eq_true hs r hr r' hr' (e.trans e'.symm)
  subst e
  rcases hL x hx with h | ⟨sid, e, he, ⟨r, hr, h1, h2⟩, hx⟩
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨h, decide_eq_true rfl⟩))
  obtain ⟨l₁, l₂, hl : s.sessions = _, -⟩ := List.lookup_eq_some_iff.1 he
  refine List.mem_append_left _ (List.mem_map.2 ⟨(sid, e), List.mem_filter.2 ⟨by simp [hl], ?_⟩, hx.symm⟩)
  exact List.any_eq_true.2 ⟨r, complete_filter hr fun v hv e => decide_eq_true
    (Classical.byContradiction fun hn => hc ⟨v, hv, hn, (congrArg _ e).trans h2⟩), decide_eq_true h1⟩

/-- The hops, with messages compared in the place of digests. -/
theorem main (h : Hops G) {A : PK G.C.P → Prog G.Api (Bits × α)} {q} (hA : Limited A q) {c : Rat}
    (hc : real H A (fun pk o s => ind (Coll H pk o.1 s)) ≤ c)
    {Win : PK G.C.P → Bits × α → State G → Prop} {W : PK G.C.P → Bits × α → G.C.Signed → Prop}
    (hw : ∀ pk o s (L : G.C.Signed), Win pk o s → (∀ x ∈ L, x.1 = o.1 → x.2 ∈ accounted H pk o.1 s) → W pk o L) :
    real H A (fun pk o s => ind (G.singleUse s = true ∧ Win pk o s)) ≤
      ideal H A (fun pk o L => ind (W pk o L)) + c + G.epsThreshold q := by
  have key : ∀ {a b d i c e : Rat}, a ≤ b + d → b ≤ i + e → d ≤ c → a ≤ i + c + e := by clear hw hc hA; grind
  refine key ?_ (hops H h hA W) hc
  simp only [real, ex, ← expect_add, ← avg_add]
  exact expect_mono _ fun kp => expect_mono _ fun sh => avg_mono fun keys => expect_mono _ fun r =>
    Rat.le_trans (ind_mono fun hwin => Classical.or_iff_not_imp_right.2 fun hn =>
      winsMid H hwin.1 hn fun L => hw _ _ _ L hwin.2) (ind_or_le _ _)

/-! ## The game -/

theorem stale_iff {strong L msg s} : G.C.isFresh strong L msg s = false ↔
    ∃ x ∈ L, x.1 = msg ∧ (strong = false ∨ x.2.map Signature.toBits = some s) := by
  simp only [Ctx.isFresh, Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true']

theorem issued_eq (k pk q) (s : G.C.PreState) :
    All (fun r => G.issued q r.1 ++ s.signed = r.2.signed) (G.C.preOracles k pk q s) := by
  cases q <;> simp only [Ctx.preOracles, bind_eq, pure_eq]
  case fin =>
    split
    · exact skip fun _ => skip fun _ => all_pure.2 rfl
    · exact all_pure.2 rfl
  all_goals exact skip fun _ => all_pure.2 rfl

theorem record_eq (k pk) (B : Prog G.C.PreSig α) (s : G.C.PreState) (F) :
    ex H ((B.simulate G.recordIssued s.signed).simulate (G.C.preOracles k pk) s) F =
      ex H (B.simulate (G.C.preOracles k pk) s) fun r => F ((r.1, r.2.signed), r.2) := by
  induction B generalizing s with
  | pure a => rfl
  | unif n f ih => simp only [simulate_unif, ex_unif, ih]
  | query q f ih =>
    rw [simulate_query, recordIssued]
    simp only [simulate_query, bind_eq, pure_eq, simulate_bind, simulate_pure, ex_bind, ex_pure]
    rw [simulate_ask (S := G.C.PreSig) (G.C.preOracles k pk) q s]
    exact expect_congr_on (all_lift (issued_eq k pk q s) _) fun r hr => by rw [hr]; exact ih _ _

def pick (G : Group) (o : Bits × List Bits) (L : G.C.Signed) : Bits := (o.2.find? (G.C.isFresh true L o.1)).getD []

def Forges (strong : Bool) (pk : PK G.C.P) (o : Bits × List Bits) (s : State G) : Prop :=
  (∀ x ∈ o.2, val H (G.C.verifyBits' pk o.1 x) = true) ∧ o.2.Nodup ∧ G.timesSigned s o.1 < o.2.length ∧
    (strong = true ∨ G.timesSigned s o.1 = 0)

def Picks (strong : Bool) (pk : PK G.C.P) (o : Bits × List Bits) (L : G.C.Signed) : Prop :=
  val H (G.C.verifyBits' pk o.1 (pick G o L)) = true ∧ G.C.isFresh strong L o.1 (pick G o L) = true

theorem game_eq (strong) (A : G.Forger) : probWith H (G.game strong A) =
    real H A fun pk o s => ind (G.singleUse s = true ∧ Forges H strong pk o s) := by
  have hm (pk msg l f) := ex_mapList H (noCoin_verify G.C pk msg) l f
  simp only [probWith_eq, game, play, bind_eq, pure_eq, ex_bind, ex_pure, ex_keyGen, ex_deal, samples_keys.ex, hm,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, id, real,
    Forges, and_assoc]

theorem reduction_eq (strong) (A : G.Forger) : probWith H (G.C.preGame strong (G.reduction A)) =
    ideal H A fun pk o L => ind (Picks H strong pk o L) := by
  have hr (k pk) (B : Prog G.C.PreSig (Bits × List Bits)) (F) := record_eq H k pk B {} F
  dsimp only at hr
  simp only [probWith_eq, Ctx.preGame, reduction, bind_eq, pure_eq, simulate_bind, simulate_pure,
    ex_bind, ex_pure, ex_keyGen, ex_verify, hr, Bool.and_eq_true, ideal, pick, Picks]

theorem length_le_of_subset {l₁ l₂ : List α} (hn : l₁.Nodup) (hs : ∀ a ∈ l₁, a ∈ l₂) : l₁.length ≤ l₂.length := by
  have := lsum_le_of_subset hn hs (f := fun _ => 1) fun _ _ => by decide
  rwa [lsum_const, lsum_const, Rat.mul_one, Rat.mul_one, Rat.natCast_le_natCast] at this

/-- Pigeonhole: one of the forger's signatures was not issued. -/
theorem picks (strong pk o) (s : State G) (L : G.C.Signed) (hw : Forges H strong pk o s)
    (hL : ∀ x ∈ L, x.1 = o.1 → x.2 ∈ accounted H pk o.1 s) : Picks H strong pk o L := by
  obtain ⟨hv, hn, hlt, hs⟩ := hw
  rw [← length_accounted H pk] at hlt hs
  generalize accounted H pk o.1 s = l at *
  unfold Picks pick
  cases hf : o.2.find? (G.C.isFresh true L o.1) with
  | some x =>
    refine ⟨hv x (List.mem_of_find?_eq_some hf), ?_⟩
    rcases hs with rfl | hs
    · exact List.find?_some hf
    · refine Bool.eq_true_of_ne_false fun h => ?_
      obtain ⟨y, hy, h1, -⟩ := stale_iff.1 h
      have := List.length_pos_of_mem (hL y hy h1)
      omega
  | none =>
    have := length_le_of_subset hn (l₂ := l.map fun x => (x.map Signature.toBits).getD []) fun b hb => by
      obtain ⟨x, hx, h1, h2⟩ := stale_iff.1 (Bool.eq_false_iff.2 (List.find?_eq_none.1 hf b hb))
      refine List.mem_map.2 ⟨x.2, hL x hx h1, ?_⟩
      rw [h2.resolve_left nofun]; rfl
    rw [List.length_map] at this
    exact absurd hlt (Nat.not_lt.2 this)

theorem game_le' (h : Hops G) {A : G.Forger} {q} (hA : Limited A q) (strong : Bool) :
    probWith H (G.game strong A) ≤ probWith H (G.C.preGame strong (G.reduction A))
      + probWith H (G.C.collisionGame (G.collisionFinder A)) + G.epsThreshold q := by
  rw [game_eq, reduction_eq]
  exact main H h hA (coll_le H A) (picks H strong)

theorem game_le (h : Hops G) {A : G.Forger} {q} (hA : G.Bounded A q) (strong : Bool) :
    probWith H (G.game strong A) ≤ probWith H (G.C.preGame strong (G.reduction A))
      + probWith H (G.C.collisionGame (G.collisionFinder A)) + G.epsThreshold q :=
  game_le' H h (fun pk => ⟨(hA pk).2.2.2.1, (hA pk).2.1, (hA pk).2.2.2.2.2⟩) strong

end Faest.Thr.Asm
