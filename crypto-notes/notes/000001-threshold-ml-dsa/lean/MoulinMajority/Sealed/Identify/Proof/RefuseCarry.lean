import MoulinMajority.Sealed.Identify.Proof.RefusePlan
import MoulinMajority.Sealed.Identify.Proof.CarriesTop
import MoulinMajority.Sealed.Identify.Proof.SeatPlace
import MoulinMajority.Sealed.Identify.Proof.BatchForms
/-! # The chain carries labelled refusals to the game, and the bound follows -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Spurn
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}
open scoped ENNReal BigOperators
set_option exponentiation.threshold 600

def candCode (m : Bytes) (x : Cand G) : X Prop := match x.1.task, (List.range 32).find? (toldOf x.1 · ≠ none) with
  | .batch _ key _, some τ => refuseCode x.1.task key (secretOf x.1.task.signers x.1.task.f x.2.2) (imageBy x.1.task (wordOf x.1) (toldOf x.1) τ) τ m
  | _, _ => pure False
/-- The candidate sits in the game under a key of the list, with this task, identifier and first salt. -/
def Placed (keys : List KeyInfo) (z : GameState G) (u : Task G) (rid salt : Dig) (x : Cand G) : Prop := SitsAt z x.1 x.2.1 x.2.2 ∧
  (∃ S key K, x.1.task = .batch S key K ∧ key ∈ keys) ∧ x.1.past ≠ [] ∧ x.1.task = u ∧ (x.1.reply 1).sid = rid ∧ (x.1.reply 2).sid = salt
def Chosen {n : ℕ} (s : Salts n) (k : ℕ) (y : List KeyInfo × Asked) (z : GameState G) (P : Cand G → Prop) : Prop :=
  (y.2.map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (u : ℕ → Task G) (rid : ℕ → Dig), Set.InjOn (fun i => (u i, rid i)) I ∧
    ∀ i ∈ I, (i, rid i) ∈ y.2 ∧ ∃ x, P x ∧ Placed y.1 z (u i) (rid i) (s.at i (rid i)) x
def missVer {n : ℕ} (s : Salts n) (m : Bytes) (k : ℕ) (E : List KeyInfo × Asked → GameState G → Prop) (y : List KeyInfo × Asked) (z : GameState G) : X Bool :=
  tally (candCode m) (cands z) fun l => E y z ∧ Chosen s k y z fun x => (x, True) ∈ l
section
attribute [local irreducible] NoDraw pickOffset digest
theorem noDraw_code' (t : Task G) (key x W τ m) : NoDraw (refuseCode t key x W τ m) :=
  Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (noDraw_mu ..) fun _ => Hop.noDraw_bind (noDraw_pick ..) fun
    | none => Hop.noDraw_pure _
    | some _ => Hop.noDraw_pure _
end
attribute [local irreducible] refuseCode
section
theorem noDraw_cand (m) (x : Cand G) : NoDraw (candCode m x) := by
  unfold candCode; split
  exacts [noDraw_code' .., trivial]
variable {n k : ℕ} {s : Salts n} {m : Bytes} {E : List KeyInfo × Asked → GameState G → Prop} {y : List KeyInfo × Asked} {z : GameState G} {g : Oracles}
theorem cand_at {x : Cand G} {S key K τ} (t : x.1.task = .batch S key K) (f : (List.range 32).find? (toldOf x.1 · ≠ none) = some τ) :
    candCode m x = refuseCode x.1.task key (secretOf x.1.task.signers x.1.task.f x.2.2) (imageBy x.1.task (wordOf x.1) (toldOf x.1) τ) τ m := by
  obtain ⟨⟨_, past⟩, x⟩ := x
  cases t
  unfold candCode
  rw [f]
theorem cand_none {x : Cand G} (f : (List.range 32).find? (toldOf x.1 · ≠ none) = none) : candCode m x = pure False := by
  unfold candCode
  rw [f]; split
  · rename_i e; cases e
  · rfl
attribute [local irreducible] candCode
theorem missVer_at : fixed g (missVer s m k E y z) true = if E y z ∧ Chosen s k y z (fun x => x ∈ cands z ∧ eval g (candCode m x)) then 1 else 0 := by
  rw [missVer, tally_at (noDraw_cand m)]
  simp only [mem_tally]
/-- With one session for each identifier, reported keys and no stray salt, all tagged sessions refuse. -/
theorem allMiss_of (hG : G.Ok) (told : ∀ key ∈ y.1, ∃ j, (j, key) ∈ z.2.reports) (one : OneSession z.1) (far : ¬ Stray s y.2 z.1)
    (h : Chosen s k y z fun x => x ∈ cands z ∧ eval g (candCode m x)) (l : ℕ) :
    ∃ I ∈ powersetCard k (range (n - 1)), ∀ J ∈ powersetCard l I, AllRefuse g z (fun rid u => ∃ i ∈ J, u = s.at i rid) m l := by
  obtain ⟨nd, I₀, hI₀, u, rid, inj₀, all₀⟩ := h
  refine ⟨I₀, hI₀, fun I hJ => ?_⟩
  have sub := (mem_powersetCard.1 hJ).1
  have hI : I ∈ powersetCard l (range (n - 1)) := mem_powersetCard.2 ⟨sub.trans (mem_powersetCard.1 hI₀).1, (mem_powersetCard.1 hJ).2⟩
  have inj := inj₀.mono (coe_subset.2 sub)
  have all (i) (hi : i ∈ I) := all₀ i (sub hi)
  have run (i) (hi : i ∈ I) : ∃ x : Cand G, eval g (candCode m x) ∧ Placed y.1 z (u i) (rid i) (s.at i (rid i)) x ∧ ∃ a ∈ z.1.runs, a.transcript = x.1 ∧ a.result.isSome := by
    obtain ⟨-, x, ⟨-, c⟩, p⟩ := all i hi
    obtain ⟨j, hj, nj⟩ := MoulinMajority.Threshold.exists_honest hG (p.1.2.1.after hG)
    rw [Task.after_old] at hj
    obtain ⟨⟨a, ma, -, ta, ra, -⟩, -⟩ := p.1.2.2 j (mem_sdiff.2 ⟨hj, nj⟩)
    exact ⟨x, c, p, a, ma, ta, ra⟩
  have last {d : Transcript G} (ne : d.past ≠ []) : ∃ J, d.sid = some J ∧ J.1 = d.task ∧ J.2.2 = (d.reply 1).sid := by
    obtain ⟨l, r, e⟩ := (List.eq_nil_or_concat' d.past).resolve_left ne
    exact ⟨_, by rw [Transcript.sid, e, List.getLast?_concat]; rfl, rfl, by simp [Transcript.reply, e]⟩
  have sid (i) (hi : i ∈ I) : ∃ J : SessionId G, (J.1, J.2.2) = (u i, rid i) ∧ J ∈ (z.1.runs.filterMap (·.transcript.sid)).toFinset ∧
      Tagged (fun rid u => ∃ i ∈ I, u = s.at i rid) z.1 J := by
    obtain ⟨x, -, ⟨-, ⟨S, key, K, t, -⟩, ne, e₀, e₁, e₂⟩, a, ma, ta, ra⟩ := run i hi
    rw [← ta] at t ne e₀ e₁ e₂
    obtain ⟨J, hJ, f₀, f₁⟩ := last ne
    exact ⟨J, Prod.ext (f₀.trans e₀) (f₁.trans e₁), List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, ma, hJ⟩), a, ma, hJ, ra, ⟨S, key, K, t⟩, i, hi, e₁ ▸ e₂⟩
  have : Nonempty (SessionId G) := ⟨⟨.keygen 0, fun _ => none, 0⟩⟩
  choose! J eJ mJ tJ using sid
  refine ⟨(mem_powersetCard.1 hI).2 ▸ card_le_card_of_injOn J (fun i hi => mem_coe.2 (mem_filter.2 ⟨mJ i hi, tJ i hi⟩))
    fun i hi i' hi' e => inj hi hi' ((eJ i hi).symm.trans (e ▸ eJ i' hi')), ?_⟩
  rintro L ⟨b, mb, sb, -, bt, i, hi, tag⟩
  have lt : i < n := (mem_range.1 ((mem_powersetCard.1 hI).1 hi)).trans_le (Nat.sub_le ..)
  have asked : (i, (b.transcript.reply 1).sid) ∈ y.2 := by_contra fun u => far ⟨b, mb, i, lt, u, tag⟩
  have same : (b.transcript.reply 1).sid = rid i := congrArg Prod.snd (List.inj_on_of_nodup_map nd asked (all i hi).1 rfl)
  obtain ⟨x, c, ⟨sits, ⟨S, key, K, t, kept⟩, ne, -, e₁, -⟩, a, ma, ta, -⟩ := run i hi
  have e := one b mb a ma bt ⟨S, key, K, ta ▸ t⟩ (fun u => by simp [Transcript.sid, u] at sb) (ta ▸ ne) (by rw [same, ta, e₁])
  rcases f : (List.range 32).find? (toldOf x.1 · ≠ none) with _ | τ
  · rw [cand_none f] at c; exact c.elim
  rw [cand_at t f] at c
  exact ⟨x.1, _, _, S, key, K, τ, by rw [← ta, ← e, sb], sits, t, told key kept, f, (Hop.fixed_eval g (noDraw_code' ..)).trans (congrArg PMF.pure (eq_true c))⟩
end
attribute [local irreducible] candCode
theorem word_root (b : Transcript G) (r : Broadcast G) : wordOf (Core.rooted r b) = wordOf b := by
  obtain ⟨t, past⟩ := b
  obtain rfl | ⟨L, r₀, rfl⟩ := List.eq_nil_or_concat' past <;> by_cases z : t.slots = 0 <;> simp [wordOf, Core.rooted, Transcript.reply, z]
theorem worded (hG : G.Ok) {w : Core.Both D} {t c} (u : Seats' w t c) : ∃ d h o root rid, d.task = t ∧ d.past.getLast? = some (Core.firstReply root rid) ∧ SitsAt w.z d h o ∧
    (∀ j ∈ t.signers \ G.corrupt, ∀ a ∈ (w.S.desk j).procs (c j), a.rid = rid ∧ d.reply 2 = a.past.getLastD {}) ∧
    toldAt w.S.desk t c = toldOf d ∧ whole w.S.desk t c = secretOf t.signers t.f o ∧ wordAt w.S.desk t c = wordOf d := by
  obtain ⟨d, h, o, root, rid, rfl, rt, la, sits, all⟩ := u
  have tk {b : Sessions.Batch G} (e : d = Core.rooted (Core.firstReply root rid) b.transcript) : b.transcript.task = d.task := by rw [e]; rfl
  obtain ⟨j, hj, e⟩ := Sure.head_honest hG sits.2.1
  obtain ⟨a, ha, -, b, hb, -, e', -⟩ := all j hj
  have u₁ : early' w.S.desk c j = some b := by rw [early', Option.mem_def.1 ha]; exact hb
  refine ⟨d, h, o, root, rid, rfl, la, sits, fun j hj a ha => ?_, ?_, funext fun x => total_congr fun j hj => ?_, ?_⟩
  · obtain ⟨a', ha', er, _, -, -, -, two, -⟩ := all j hj
    cases ha.symm.trans ha'; exact ⟨er, two⟩
  · rw [toldAt, toldOf, e]
    simp only [Option.bind_some, u₁]
    have := told_root j b.transcript (Core.firstReply root rid)
    rw [← e', tk e'] at this
    rcases u : (d.task.plan.party d.task j).after b.transcript.gots with κ | _ | _ | _
    · rw [(this κ).2 u]
    all_goals
      rcases u' : (d.task.plan.party d.task j).after d.gots with κ | _ | _ | _
      · cases u.symm.trans ((this κ).1 u')
      all_goals rfl
  · obtain ⟨a, ha, -, _, -, -, -, -, e, he, eo⟩ := all j hj
    rw [Option.mem_def.1 ha, Option.bind_some, Option.mem_def.1 he, ← eo]; rfl
  · rw [wordAt, e, Option.bind_some, u₁, Option.elim_some, ← word_root b.transcript (Core.firstReply root rid), ← e']
variable {n k : ℕ} {s : Salts n} {m : Bytes}
def Labelled (s : Salts n) (k : ℕ) (Q : Asked) (w : Log (layered D)) (q : Party G → Desk G V) (l : List (Outcome G × Prop)) : Prop :=
  Budget w ∧ (Q.map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (u : ℕ → Task G) (rid : ℕ → Dig), Set.InjOn (fun i => (u i, rid i)) I ∧
    ∀ i ∈ I, (i, rid i) ∈ Q ∧ ∃ x ∈ l, x.2 ∧ Outcome.Marks w.pub.1 q (u i) (rid i) (s.at i (rid i)) x.1
def missFin (s : Salts n) (m : Bytes) (k : ℕ) (y : Logged G × Asked) (S : Seats D) : X Bool :=
  tally (Outcome.spurns S.desk m) y.1.1.2 fun l => Labelled s k y.2 S.log S.desk l ∧ Marked S.log S.desk
theorem noDraw_fails (q : Party G → Desk G V) (m) (e : Outcome G) : NoDraw (e.spurns q m) := by
  cases e with
  | load => trivial
  | phase t c => rw [Outcome.spurns]; cases firstLive q t c; exacts [trivial, noDraw_code' ..]
theorem fin_opens (A : Threshold.Adversary (layered D) (Logged G × Asked)) : advOf (spurned s m k) A ≤ (keyed G).chance ((worldBy D (missFin s m k)).run A) := by
  refine (marked_goal _ A).trans (opens_by _ (fun g x c S e st => le_of_eq ?_) A)
  have e₂ : (fun i => (c.state i).2) = S.desk := funext fun i => (st i).2
  rw [spurned, e₂, e, Functor.map_map, Functor.map_map, missFin, tally, lifted, Hop.via_map]
  exact congrArg (fun f => fixed g (f <$> _) true) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem fin_lost (o : Oracles) (y : Logged G × Asked) (S : Seats D) (b : ¬ Budget S.log) : fixed o (missFin s m k y S) true = 0 := by
  rw [missFin, tally_at (noDraw_fails _ _), if_neg fun u => b u.1.1]
theorem placed_of (hG : G.Ok) {w : Core.Both D} {r} (h : w.Inv r) (ap : Core.Apart w.s.seen) (bud : Budget w.S.log) (mk : Marked w.S.log w.S.desk) {g : Oracles}
    {e : Outcome G} {u rid salt} (bad : eval g (e.spurns w.S.desk m)) (tags : e.Marks w.S.log.pub.1 w.S.desk u rid salt) :
    ∃ x, (x ∈ cands w.z ∧ eval g (candCode m x)) ∧ Placed w.B.log.pub.1 w.z u rid salt x := by
  rcases e with _ | ⟨t, c, p, part, ts, msg, got⟩
  · exact tags.elim
  obtain ⟨rfl, ⟨S, K, ht⟩, st, same⟩ := tags
  obtain ⟨d, hd, o, root, rid', rfl, first, sits, mine, told, wh, wd⟩ := worded hG (h.seats hG ap st bud mk)
  obtain ⟨⟨S', key, K', ht', kept⟩, ok, _, _, live⟩ := st
  cases ht.symm.trans ht'
  obtain ⟨j, hj, nj⟩ := MoulinMajority.Threshold.exists_honest hG (ok.after hG)
  rw [Task.after_old] at hj
  have hj := mem_sdiff.2 ⟨hj, nj⟩
  obtain ⟨a, ma, -⟩ := live j hj
  obtain ⟨e₁, e₂⟩ := same j hj a ma
  obtain ⟨f₁, f₂⟩ := mine j hj a ma
  let h' (i : Party G) : PartyState G := if i ∈ d.task.signers \ G.corrupt then hd i else ⟨0, 0, 0⟩
  let o' (i : Party G) : OutputShares := if i ∈ d.task.signers \ G.corrupt then o i else 0
  have eo : secretOf d.task.signers d.task.f o' = secretOf d.task.signers d.task.f o := funext fun x => total_congr fun i hi => by simp only [o', if_pos hi]
  obtain ⟨l, last⟩ := List.getLast?_eq_some_iff.1 first
  refine ⟨(d, h', o'), ⟨mem_toList.2 (mem_product.2 ⟨?_, mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, Fintype.mem_piFinset.2 fun i => ?_⟩⟩), ?_⟩,
    ⟨sits.1, sits.2.1, fun i hi => ?_⟩, ⟨S, _, K, ht, h.static.log ▸ kept⟩, by simp [last], rfl, ?_, f₂ ▸ e₂⟩
  · obtain ⟨⟨b, mb, -, tb, -⟩, -⟩ := sits.2.2 j hj
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨b, mb, tb⟩)
  · by_cases hi : i ∈ d.task.signers \ G.corrupt
    · obtain ⟨⟨b, mb, -, -, -, ob⟩, -⟩ := sits.2.2 i hi
      exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨b, mb, ob.trans (if_pos hi).symm⟩))
    · exact mem_insert.2 (.inl (if_neg hi))
  · by_cases hi : i ∈ d.task.signers \ G.corrupt
    · obtain ⟨-, b, mb, -, ob, -⟩ := sits.2.2 i hi
      exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨b, mb, ob.trans (if_pos hi).symm⟩))
    · exact mem_insert.2 (.inl (if_neg hi))
  · rw [Outcome.spurns, firstLive, told] at bad
    rcases f : (List.range 32).find? (toldOf d · ≠ none) with _ | τ
    · rw [f] at bad; exact bad.elim
    rw [f, Option.elim_some, wh, wd, ← eo] at bad
    rw [cand_at (x := (d, h', o')) ht f]; exact bad
  · simpa only [h', o', if_pos hi] using sits.2.2 i hi
  · rw [← e₁, f₁]; simp [Transcript.reply, last, Core.firstReply]
theorem fin_ends (hG : G.Ok) (y : Logged G × Asked) {w : Core.Both D} {r} (h : w.Inv r) (ap : Core.Apart w.s.seen) (g : Oracles) :
    fixed g (missFin s m k y w.S) true ≤ fixed g (missVer s m k (fun _ _ => True) (w.B.log.pub.1, y.2) w.z) true := by
  rw [missFin, tally_at (noDraw_fails _ _), missVer_at]
  split_ifs with u v
  · exact le_rfl
  · obtain ⟨⟨bud, nd, I, hI, t, rid, inj, all⟩, mk⟩ := u
    refine (v ⟨trivial, nd, I, hI, t, rid, inj, fun i hi => ⟨(all i hi).1, ?_⟩⟩).elim
    obtain ⟨-, x, mx, bad, tags⟩ := all i hi
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 mx
    exact placed_of hG h ap bud mk bad tags
  all_goals exact zero_le
theorem ver_mono {E E' : List KeyInfo × Asked → GameState G → Prop} {y z} {g : Oracles} (h : E y z → E' y z) :
    fixed g (missVer s m k E y z) true ≤ fixed g (missVer s m k E' y z) true := by
  rw [missVer_at, missVer_at]
  split_ifs with u v
  exacts [le_rfl, (v ⟨h u.1, u.2⟩).elim, zero_le, le_rfl]
theorem carriesRefuse : CarriesRefuse := fun below G V D dec B n s m k j q n₀ M₀ S₀ r M hG jk room keys rep hq hM => by
  intro c
  have e : EndsOn (advOf (spurned s m k) (B.salted dec n s)) (missFin s m k) (keysAsked D) (missVer s m k fun _ _ => True) (B.salted dec n s) :=
    ⟨fin_opens _, guarded_by _ _, Core.books_wide fin_lost (fun o y w _ h ap _ => fin_ends hG y h ap o) Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM,
      Naming.names_on G _, game_on _ _ _⟩
  have grows := gainsGrow.1 q
  refine (add_of_near (near_on (eight Core.toBooks) hG room ⟨grows.1, grows.2.1, fun n n' μ l p => (grows.2.2 n n' μ l p).1⟩
    (grows.2.2 _ _ _ le_rfl (by positivity)).2 ((tools.meets _ _ _ _ _).1 _ q hq) hM e) (chance_nonneg ..)).trans (add_le_add ?_ le_rfl)
  let E (y : List KeyInfo × Asked) (z : GameState G) : Prop := (∀ key ∈ y.1, ∃ j, (j, key) ∈ z.2.reports) ∧ OneSession z.1
  refine (rooted_by (pick := keysAsked D) (ver' := missVer s m k E) room.1 rep (fun _ _ _ => rfl) (fun o y z a b => ?_) _).trans
    ((on_split (b := missVer s m k fun y z => E y z ∧ ¬ Stray s y.2 z.1) (fun g y z => ?_) _).trans (add_le_add ?_ le_rfl))
  · exact ver_mono fun _ => ⟨a, b⟩
  · by_cases u : Stray s y.2 z.1
    · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (by rw [decide_eq_true u, Hop.fixed_pure, PMF.pure_apply_self]))
    · exact le_add_right (ver_mono fun v => ⟨v, u⟩)
  refine below G _ _ _ (fun i rid u => u = s.at i rid) m (n - 1) k j _ r hG jk (unlayer_all hG room hq hM) (unlayer_keys hG keys hM) fun g y z u => ?_
  rw [missVer_at] at u
  split_ifs at u with v
  exacts [allMiss_of hG v.1.1.1 v.1.1.2 v.1.2 v.2 j, (u rfl).elim]
theorem refusals_of (below : RefuseBelow) (table : FromTable) (calls : SaltedCalls) (far : Strays) (labels : Spurns) : FewRefusals :=
    fun G V D dec B m n k j q n₀ M₀ S₀ r M hG jk room keys reads rep hq hM => by
  have grows := gainsGrow.1 q
  have l : own G M ≤ n₀ + own G M := Nat.le_add_left ..
  have one (s : Salts n) : advOf (fun y => refusals m k y.1) (B.salted dec n s) ≤ strays dec B n s + (refusalError G n k j q n₀ M₀ r M - n * G.maxRuns / 2 ^ 512) := by
    have hq' (z) := calls G V D dec B n s z _ _ (hq z)
    have hM' : Common.Sends Threshold.Move.isOracle (B.salted dec n s) M := fun z => calls G V D dec B n s z _ _ (hM z)
    have a := labels G V D dec B n s m k M (.counted q) hG reads grows ((tools.meets _ _ _ _ _).1 _ q hq') hM'
    have b := carriesRefuse below G V D dec B n s m k j q n₀ M₀ S₀ r M hG jk room keys rep hq' hM'
    have c₁ := (grows.2.2 _ _ (1 / 2 ^ 384) l (by positivity)).1
    have c₂ := (grows.2.2 _ _ (1 / 2 ^ 512) l (by positivity)).1
    dsimp only [refusalError] at b ⊢
    linarith
  refine (table G V D dec B n (refusals m k)).trans ((expect_le_expect fun s _ => one s).trans ?_)
  rw [expect_add_distrib, expect_const univ_nonempty]
  have := far G V D dec B n hG
  linarith
theorem refusalsAlone (h : FewRefusals) : FewRefusalsAlone := fun G V D dec A msg n k j q n₀ M₀ S₀ r m ok jk room keys rd rep calls s => by
  have cap : Capped A m (.counted q) := ⟨s, .inl ⟨q, rfl, calls⟩⟩
  rw [adv_kept]
  exact h G V D dec (One.cheaters A) msg n k j _ n₀ M₀ S₀ r _ ok jk room keys rd rep (fun z => ((Sure.keptTied G V D dec n z).1 _ _ _).2 (One.calls_joined calls z))
    fun z => ((Sure.keptTied G V D dec n z).1 _ _ _).2 (cap.joined.2 z)
end MoulinMajority.Sealed.Identify.Spurn
