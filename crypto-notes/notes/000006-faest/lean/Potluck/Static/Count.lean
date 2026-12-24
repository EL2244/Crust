import Potluck.Static.Defs
import Potluck.Spec.StaticStatement
import Potluck.Threshold.Count
/-! Query bounds of the static reductions. -/
namespace Faest.Static.Cnt
open Prog hiding pure bind
open Thr.Count (bind0 bind1 vec0 random0 sim1 union query1 query0 lazily0 coins0 deal0 keyGen0 lowC is20)
variable {G : Group} (E : Setup G) {α : Type} {r : Tag → Bool} {sg pr pr' rd : Bool} {n : Nat}

def topC (r : Tag → Bool) (sg pr rd : Bool) : Call G → Bool
  | .ro q => r q.tag | .sign .. => sg | .presign .. => pr | .round1 .. => r .H20 | .round2 .. => r .H20 || rd | _ => false
def tickC (r : Tag → Bool) (sg pr rd : Bool) : TicketQ G → Bool
  | .ro q => r q.tag | .sign .. => sg | .presign .. => pr | .redeem .. => rd | _ => false

theorem masked0 {S : Sig} {p : S.Q → Bool} {m} (sid) (x : Vector G.K m) (pad) : AtMost p (maskedShares sid x pad) 0 :=
  (vec0 (vec0 random0 _) _).map _

theorem hash_via {S : Sig} {p : S.Q → Bool} {g : Query → Prog S G.C.Ans} {t inp m} (h : AtMost p (g ⟨t, inp⟩) n) :
    AtMost p ((G.C.hash t inp m).lift (S := G.C.O) g) n := bind1 h fun _ => trivial

theorem outer_count {A : Prog (Api G) α} (h : A.AtMost (topC r sg pr rd) n) (hx : (r .H20 && rd) = false) (pk share s) :
    (A.simulate (outer E pk share) s).AtMost (tickC r sg pr rd) n := by
  have dig (msg) : AtMost (S := TicketApi G) (tickC r sg pr rd)
      ((G.C.digest pk msg).lift fun q => ask (S := TicketApi G) (.ro q)) (if r .H20 then 1 else 0) :=
    hash_via (atMost_ask (S := TicketApi G) (.ro _))
  refine sim1 (fun q s => ?_) h s
  cases q <;> simp only [outer, bind_eq, pure_eq]
  case check => split; trivial; split; trivial; exact bind0 random0 fun _ => trivial
  case presign =>
    split; · trivial
    split; · exact bind0 (atMost_bits _ _) fun _ => trivial
    refine query1 fun _ => ?_
    split; · trivial
    exact bind0 (vec0 (coins0 G) _) fun _ => bind0 (masked0 _ _ _) fun _ => bind0 (masked0 _ _ _) fun _ =>
      bind0 (vec0 random0 _) fun _ => trivial
  case round1 =>
    split; · trivial
    split; · trivial
    refine bind1 (dig _) fun _ => ?_
    split; · trivial
    refine bind0 (lazily0 ?_ _ _) fun _ => trivial
    unfold newPart; split
    · exact query0 rfl fun _ => trivial
    · exact vec0 random0 _
  case round2 =>
    split; · trivial
    split; · trivial
    refine AtMost.mono (AtMost.bind (m := if rd then 1 else 0) (dig _) fun _ => query1 fun _ => ?_) ?_
    · split <;> trivial
    · exact (by decide : ∀ a b : Bool, (a && b) = false →
        (if a then 1 else 0) + (if b then 1 else 0) ≤ if (a || b) then 1 else 0) _ _ hx
  all_goals exact query1 fun _ => trivial

theorem redeems {A : Prog (Api G) α} (h : A.AtMost Call.isRound2 n) (pk share) :
    (A.simulate (outer E pk share) {}).AtMost TicketQ.isRedeem n :=
  Thr.Count.congr (outer_count E (r := fun _ => false) (sg := false) (pr := false) (rd := true)
    (Thr.Count.congr h fun q => by cases q <;> rfl) rfl pk share {}) fun q => by cases q <;> rfl

abbrev one (b : Bool) : Nat := if b then 1 else 0

theorem query_then {S : Sig} {p : S.Q → Bool} {q : S.Q} {k : S.R q → Prog S α} (h : ∀ r, AtMost p (k r) n) :
    AtMost p (.query q k) (one (p q) + n) := AtMost.bind (atMost_ask q) h

theorem inner_count {B : Prog (TicketApi G) α} (h : B.AtMost (tickC r sg pr' false) n)
    (hx : one pr + (one (r .Hlbl) + one (r .H4)) ≤ one pr') (pk s) :
    (B.simulate (inner E pk) s).AtMost (lowC r sg pr) n := by
  refine sim1 (fun q s => ?_) h s
  cases q <;> simp only [inner, bind_eq, pure_eq]
  case redeem => trivial
  case presign =>
    split; · trivial
    refine AtMost.mono (query_then (S := G.C.PreSig) (q := .pre) fun _ => ?_) hx
    refine bind1 ?_ fun _ => trivial
    rw [lift_bind]
    exact AtMost.bind (hash_via (atMost_ask (S := G.C.PreSig) (.ro _))) fun _ => hash_via (atMost_ask (S := G.C.PreSig) (.ro _))
  case ticket =>
    split; trivial; trivial
    refine query0 rfl fun _ => ?_
    split; · trivial
    exact bind0 (vec0 random0 _) fun _ => trivial
  all_goals exact query1 fun _ => trivial

theorem reduction_count {A : Forger G} {pk} (h : ∀ l, (A pk l).AtMost (topC r sg pr' false) n)
    (hx : one pr + (one (r .Hlbl) + one (r .H4)) ≤ one pr') : (reduction E A pk).AtMost (lowC r sg pr) n :=
  bind0 (deal0 G 0) fun sh => bind1 (sim1 (h := G.recordIssued) (fun q _ => (atMost_ask q).map _)
    (inner_count E (outer_count E (h _) (Bool.and_false _) pk sh {}) hx pk {}) []) fun _ => trivial

theorem guarded {S : Sig} {p : S.Q → Bool} {a : Prog S α} (c : Prop) [Decidable c] (h : a.AtMost p n) :
    a.AtMost (fun q => c && p q) (if c then n else 0) := by
  by_cases e : c <;> simp [e, h, atMost_false]

theorem top_hash {A : Forger G} {q} (h : Bounded A q) (t pk l) :
    (A pk l).AtMost (topC (· = t) false (t = .Hlbl ∨ t = .H4) false) (qReduction q t) := by
  obtain ⟨hq, -, -, hp, h1, h2⟩ := h pk l
  refine Thr.Count.congr (union (union (hq t) (guarded (t = .H20) (union h1 h2))) (guarded (t = .Hlbl ∨ t = .H4) hp)) fun q => ?_
  cases q <;> simp [topC, Call.isRO, Call.isRound1, Call.isRound2, Call.isPresign, eq_comm (a := Tag.H20)]

theorem reduction_bounded {A : Forger G} {q} (h : Bounded A q) :
    G.C.PreBounded (reduction E A) (qReduction q) q.sign q.presign := fun pk =>
  ⟨fun t => Thr.Count.congr (reduction_count E (pr := false) (top_hash h t pk) (by cases t <;> decide)) fun q => by cases q <;> rfl,
    Thr.Count.congr (reduction_count E (r := fun _ => false) (sg := true) (pr := false) (pr' := false)
      (fun l => Thr.Count.congr (h pk l).2.1 fun q => by cases q <;> rfl) (by decide)) fun q => by cases q <;> rfl,
    Thr.Count.congr (reduction_count E (r := fun _ => false) (sg := false) (pr := true) (pr' := true)
      (fun l => Thr.Count.congr (h pk l).2.2.2.1 fun q => by cases q <;> rfl) (by decide)) fun q => by cases q <;> rfl⟩

/-! ## The experiment: `d`, `c`, `m` select digests and the two kinds of PRF call -/

variable {d c m : Bool}

def prfC (d c m : Bool) : PrfQ G → Bool | .ro q => d && is20 q | .coins .. => c | .mask .. => m
def cost (d c m : Bool) : Call G → Nat
  | .ro q => one (d && is20 q) | .check .. => 0 | .presign .. => G.n * one c | .round1 .. => one d + G.n * one m | _ => one d

theorem hashing_off (p : Prog G.C.O α) : (hashing p).AtMost (S := PrfSig G) (prfC false c m) 0 :=
  atMost_lift_zero (fun q => atMost_ask (S := PrfSig G) (p := prfC false c m) (.ro q)) p

theorem hashing_le {p : Prog G.C.O α} (h : p.AtMost (S := G.C.O) is20 n) :
    (hashing p).AtMost (S := PrfSig G) (prfC d c m) (if d then n else 0) := by
  cases d
  · exact hashing_off p
  · exact h.lift fun q => atMost_ask (S := PrfSig G) (p := prfC true c m) (.ro q)

theorem hashing0 {p : Prog G.C.O α} (h : p.AtMost (S := G.C.O) is20 0) : (hashing p).AtMost (S := PrfSig G) (prfC d c m) 0 :=
  (hashing_le h).mono (by simp)

theorem expand_le (lbl sid l v) : (expandAll E lbl sid l v).AtMost (S := PrfSig G) (prfC d c m) (l.length * one c) := by
  induction l generalizing v with
  | nil => trivial
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact AtMost.bind (atMost_ask (S := PrfSig G) (p := prfC d c m) (.coins (E.seedLabel sid, [i]) (lbl, sid, i))) fun _ => ih _

theorem few {l : List G.Party} (h : l.Nodup) : l.length ≤ G.n := by simpa only [card_fin] using length_le_card h

theorem oracles_le (k pk lbl share q s) : (oracles E k pk lbl share q s).AtMost (S := PrfSig G) (prfC d c m) (cost d c m q) := by
  cases q <;> simp only [oracles, bind_eq, pure_eq, cost]
  case ro => exact query1 fun _ => trivial
  case sign => exact bind1 (hashing_le (Thr.Count.sign1 G.C _ _ _ _)) fun _ => trivial
  case check => split; trivial; exact bind0 random0 fun _ => trivial
  case presign b sid _ =>
    split; · trivial
    next hw =>
    have nd : sid.signers.Nodup := Classical.byContradiction fun h => hw (.inr fun e => h (of_decide_eq_true e).2.1)
    split; · exact bind0 (atMost_bits _ _) fun _ => trivial
    exact bind0 (hashing0 (Thr.Count.fresh0 G.C _ _)) fun _ =>
      bind1 ((expand_le E _ _ _ _).mono (Nat.mul_le_mul_right _ (few (nd.filter _)))) fun _ =>
      bind0 (masked0 _ _ _) fun _ => bind0 (masked0 _ _ _) fun _ => bind0 (vec0 random0 _) fun _ => trivial
  case round1 =>
    split; · trivial
    split; · trivial
    refine AtMost.bind (hashing_le (Thr.Count.digest1 G.C _ _)) fun _ => ?_
    split; · trivial
    refine bind1 (AtMost.mono (atMost_mapList (n := one m) fun _ _ => ?_) (Nat.mul_le_mul_right _ (few ?_))) fun _ => trivial
    · exact atMost_ask (S := PrfSig G) (p := prfC d c m) (.mask _ _)
    · exact ((List.nodup_finRange _).filter _).filter _
  case round2 =>
    split; · trivial
    split; · trivial
    refine bind1 (hashing_le (Thr.Count.digest1 G.C _ _)) fun _ => ?_
    split; · trivial
    exact bind0 (hashing0 (Thr.Count.challenge0 G.C _ _ _)) fun _ => trivial

theorem play_le {A : Forger G} {p : Call G → Bool} {w : Nat} (h : ∀ pk l, (A pk l).AtMost p n)
    (hc : ∀ q, cost d c m q ≤ if p q then w else 0) : (play E A).AtMost (S := PrfSig G) (prfC d c m) (w * n) := by
  simp only [play, bind_eq, pure_eq]
  exact bind0 (keyGen0 G) fun kp => bind0 (hashing0 (Thr.Count.hash0 G.C (by decide))) fun _ => bind0 (deal0 G _) fun _ =>
    bind1 ((atMost_simulate₂ (c₁ := w) (c₂ := 0) (fun q s => (oracles_le E _ _ _ _ q s).mono (Nat.le_add_right_of_le (hc q)))
      (h _ _) (h _ _) _).mono (by omega)) fun _ => trivial

theorem experiment_le {A : Forger G} (h : (play E A).AtMost (S := PrfSig G) (prfC false c m) n) (strong) :
    (experiment E strong A).AtMost (S := PrfSig G) (prfC false c m) n := by
  simp only [experiment, bind_eq, pure_eq]
  exact bind1 h fun _ => bind0 (hashing_off _) fun _ => trivial

theorem experiment_bounded {A : Forger G} {q} (h : Bounded A q) (strong) :
    (experiment E strong A).AtMost PrfQ.isCoins (G.n * q.presign) ∧ (experiment E strong A).AtMost PrfQ.isMask (G.n * q.round1) :=
  ⟨Thr.Count.congr (experiment_le E (c := true) (m := false) (play_le E (fun pk l => (h pk l).2.2.2.1) fun q => by
      cases q <;> simp [cost, one, Call.isPresign]) strong) fun q => by cases q <;> rfl,
    Thr.Count.congr (experiment_le E (c := false) (m := true) (play_le E (fun pk l => (h pk l).2.2.2.2.1) fun q => by
      cases q <;> simp [cost, one, Call.isRound1]) strong) fun q => by cases q <;> rfl⟩

theorem finder_bounded {A : Forger G} {q} (h : Bounded A q) :
    (collisionFinder E A).AtMost (fun x : Query => x.tag = .H20) (qReduction q .H20 + q.sign + 1) := by
  have hp := play_le E (d := true) (c := false) (m := false) (w := 1) (fun pk l => union (top_hash h .H20 pk l) (h pk l).2.1)
    fun q => by cases q <;> simp [cost, one, topC, Call.isSign]
  rw [Nat.one_mul] at hp
  simp only [collisionFinder, withRandom, bind_eq, pure_eq]
  refine AtMost.bind (AtMost.map (sim1 (fun q s => ?_) hp _) _) fun _ => (Thr.Count.digest1 G.C _ _).map _
  cases q <;> simp only [idealPrf, bind_eq, pure_eq]
  · exact query1 fun _ => trivial
  · exact bind0 (lazily0 (coins0 G) _ _) fun _ => trivial
  · exact bind0 (lazily0 (vec0 random0 _) _ _) fun _ => trivial

end Faest.Static.Cnt
