import Selection.Proof.Threshold.Spend
import Selection.Proof.Threshold.Defs
import Selection.Spec.ThresholdSanity
/-! The calls of the reductions. -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Protocol
variable {G : Protocol} {α : Type} {p : G.S.Query → Bool} {n : Nat}

section
variable {T : Sig} {c : T.Q → Nat}
theorem done {a : α} : Cost c (.pure a) n := Nat.zero_le _
theorem cost_coins : Cost c (G.randomCoins : Prog T _) 0 :=
  (cost_vec cost_random _).bind0 fun _ => (cost_vec cost_random _).bind0 fun _ => cost_random.bind0 fun _ =>
    (cost_vec cost_random _).map _
theorem cost_share {m} (x : Vector G.K m) : Cost c (G.share x : Prog T _) 0 := (cost_vec (cost_vec cost_random _) _).map _
theorem cost_masked {m} (sid) (x : Vector G.K m) (pad) : Cost c (G.maskedShares sid x pad : Prog T _) 0 := (cost_share x).map _

end

def topC (p : G.S.Query → Bool) (sg pr r₁ r₂ : Nat) : Call G → Nat
  | .fn q => one (p q) | .sign .. => sg | .presign .. => pr | .round1 .. => r₁ | .round2 .. => r₂
def tickC (p : G.S.Query → Bool) (sg pr rd : Nat) : TicketQ G → Nat
  | .fn q => one (p q) | .sign .. => sg | .presign .. => pr | .ticket .. => 0 | .redeem .. => rd
def lowC (p : G.S.Query → Bool) (e : Nat) : G.S.PreQ → Nat
  | .fn q => one (p q) | .pre _ => e | .fin .. => 0

theorem top_cost {A : G.Forger} {q} (h : Bounded p A q) (pk) (sg pr r₁ r₂ : Nat) :
    Cost (topC p sg pr r₁ r₂) (A pk) (q.fn + sg * q.sign + pr * q.presign + r₁ * q.round1 + r₂ * q.round2) := by
  obtain ⟨a, b, c, d, e⟩ := h pk
  exact Cost.weaken ((((Spend.add (cost_iff.2 a) (cost_of b sg)).add (cost_of c pr)).add (cost_of d r₁)).add (cost_of e r₂))
    fun q => by cases q <;> simp [topC, one, Call.isFn, Call.isSign, Call.isPresign, Call.isRound1, Call.isRound2] <;> exact Nat.le_refl _

theorem Bounded.none {A : G.Forger} {q} (h : Bounded p A q) : Bounded (fun _ => false) A { q with fn := 0 } := fun pk =>
  ⟨Count.congr (atMost_false _ _) fun q => by cases q <;> rfl, (h pk).2⟩

theorem outer_cost {sg pr rd d : Nat} (pk) (hd : ∀ msg, (G.S.others (G.digest pk msg)).AtMost p d) {A : Prog G.Api α}
    (h : Cost (topC p sg pr d (d + rd)) A n) (s) : Cost (tickC p sg pr rd) (A.simulate (G.outer pk) s) n := by
  have dig (msg) : Cost (S := G.TicketApi) (tickC p sg pr rd)
      ((G.S.others (G.digest pk msg)).lift (S := G.S.All) fun q => ask (S := G.TicketApi) (.fn q)) d :=
    (cost_iff.2 (hd msg)).lift fun q => cost_ask (S := G.TicketApi) (.fn q)
  refine Cost.simulate0 (fun q s => ?_) h s
  cases q <;> simp only [outer, bind_eq, pure_eq]
  case presign =>
    split; · exact done
    refine spend_query (n := 0) fun _ => ?_
    split; · exact done
    exact (cost_vec cost_coins _).bind0 fun _ => (cost_masked ..).bind0 fun _ => (cost_masked ..).map _
  case round1 =>
    split; · exact done
    split; · exact done
    refine (dig _).bind (m := 0) fun _ => Cost.map (cost_lazily ?_ _ _) _
    unfold newPart; split
    · exact spend_query (n := 0) fun _ => done
    · exact cost_vec cost_random _
  case round2 =>
    split; · exact done
    split; · exact done
    refine (dig _).bind (m := rd) fun _ => spend_query (n := 0) fun _ => ?_
    split <;> exact done
  all_goals exact spend_query (n := 0) fun _ => done

theorem redeems {A : Prog G.Api α} (h : A.AtMost Call.isRound2 n) (pk) :
    (A.simulate (G.outer pk) {}).AtMost TicketQ.isRedeem n :=
  cost_iff.1 (Cost.weaken (outer_cost (p := fun _ => false) (sg := 0) (pr := 0) (rd := 1) (d := 0) pk
    (fun _ => atMost_false _ _) (Cost.weaken (cost_iff.2 h) fun q => by cases q <;> exact Nat.le_refl _) {})
    fun q => by cases q <;> exact Nat.le_refl _)

/-- The sessions with no ticket yet. -/
def waiting (s : Inner G) : Nat := s.sessions.countP fun e => (s.issued.lookup e.1).isNone

theorem countP_lt {β : Type} {l : List β} {f g : β → Bool} (h : ∀ x, g x → f x) {x} (hx : x ∈ l) (hf : f x) (hg : ¬ g x) :
    l.countP g + 1 ≤ l.countP f := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    have mono : l.countP g ≤ l.countP f := List.countP_mono_left fun x _ => h x
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [ite_eq_left hf, ite_eq_right hg]; omega
    · have := ih hx
      by_cases e : g y
      · rw [ite_eq_left e, ite_eq_left (h y e)]; omega
      · rw [ite_eq_right e]; omega

theorem waiting_issue {s : Inner G} {sid e} (hi : s.issued.lookup sid = none) (hs : s.sessions.lookup sid = some e) (x) :
    waiting { s with issued := (sid, x) :: s.issued } + 1 ≤ waiting s := by
  obtain ⟨l, l', hl, -⟩ := List.lookup_eq_some_iff.1 hs
  refine countP_lt (x := (sid, e)) (fun y => ?_) (by simp [hl]) (by simp [hi]) (by simp)
  simp only [lookup_cons]
  split
  · nofun
  · exact id

variable {mu ch en e : Nat}

theorem cost_compute {a : Prog G.S.All α} (h : a.AtMost p n) : Cost (S := G.S.PreSig) (lowC p e) (G.compute a) n :=
  (cost_iff.2 h).lift fun q => cost_ask (S := G.S.PreSig) (.fn q)

theorem inner_cost (hm : ∀ msg, (G.S.others (G.mu msg)).AtMost p mu) (hc : ∀ pub a μ, (G.S.challenge pub a μ).AtMost p ch)
    (he : ∀ pub a μ row z, (G.S.others (G.S.enc pub a μ row z)).AtMost p en) {B : Prog G.TicketApi α}
    (h : Cost (tickC p (e + (mu + (ch + en))) (e + (mu + ch)) 0) B n) :
    Cost (S := G.S.PreSig) (lowC p e) (B.simulate G.inner {}) n := by
  refine (Cost.simulate (Φ := fun s => (mu + ch) * waiting s) (fun q s => ?_) h {}).cost
  cases q <;> simp only [inner, bind_eq, pure_eq, tickC]
  case fn => exact spend_query fun _ => Nat.le_refl _
  case sign =>
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    refine spend_query (S := G.S.PreSig) (q := .pre true) fun _ => (cost_compute (hm _)).bind fun _ => ?_
    refine (spend_query (S := G.S.PreSig) (q := .fin _ _) fun _ => ?_).le (Nat.le_of_eq (Nat.zero_add _))
    exact (cost_compute (hc ..)).bind fun _ => (cost_compute (he ..)).bind fun _ => Nat.le_refl _
  case presign =>
    split; · exact Nat.le_add_left ..
    rw [Nat.add_assoc]
    refine spend_query (S := G.S.PreSig) (q := .pre false) fun _ => ?_
    show _ * List.countP _ (_ :: _) ≤ _
    rw [List.countP_cons, Nat.add_comm (mu + ch), ← Nat.mul_succ]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add (a := waiting s) (d := 1) (Nat.le_refl _) ?_)
    split <;> omega
  case ticket sid msg Y =>
    split
    · exact Nat.le_add_left ..
    · exact Nat.le_add_left ..
    next hi hs =>
    obtain ⟨k, hk⟩ : ∃ k, waiting s = k + 1 := ⟨waiting s - 1, by
      have := waiting_issue hi hs ⟨zeros, zeros, zeros, none, []⟩; omega⟩
    have after (x) : (mu + ch) * waiting { s with issued := (sid, x) :: s.issued } ≤ (mu + ch) * k :=
      Nat.mul_le_mul_left _ (by have := waiting_issue hi hs x; omega)
    rw [hk, Nat.zero_add, Nat.mul_succ, Nat.add_comm _ (mu + ch), Nat.add_assoc]
    refine (cost_compute (hm _)).bind fun _ => ?_
    refine (spend_query (S := G.S.PreSig) (q := .fin _ _) fun _ => ?_).le (Nat.le_of_eq (Nat.zero_add _))
    exact (cost_compute (hc ..)).bind fun _ => (cost_vec cost_random _).bind0 fun _ => after _
  case redeem => exact Nat.le_add_left ..

theorem reduction_cost {d : Nat} {A : G.Forger} {q} (h : Bounded p A q) (hm : ∀ msg, (G.S.others (G.mu msg)).AtMost p mu)
    (hd : ∀ pk msg, (G.S.others (G.digest pk msg)).AtMost p d) (hc : ∀ pub a μ, (G.S.challenge pub a μ).AtMost p ch)
    (he : ∀ pub a μ row z, (G.S.others (G.S.enc pub a μ row z)).AtMost p en) (e pk) :
    Cost (S := G.S.PreSig) (lowC p e) (G.reduction A pk)
      (q.fn + d * (q.round1 + q.round2) + (e + mu + ch) * (q.presign + q.sign) + en * q.sign + mu) := by
  refine ((inner_cost hm hc he (outer_cost pk (hd pk) (top_cost h pk _ _ _ _) {})).bind fun _ =>
    (cost_compute (hm _)).map _).le (Nat.le_of_eq ?_)
  simp only [Nat.mul_add, Nat.add_mul, Nat.add_zero]; omega

/-! ## The experiment -/

def prfC (p : G.S.Query → Bool) (a : Nat) (m : KeyName G → Nat) : PrfQ G → Nat
  | .fn q => one (p q) | .coins .. => a | .mask key _ => m key

variable {a b : Nat} {m : KeyName G → Nat} {c : Costs}

theorem cost_call {x : Prog G.S.All α} (h : x.AtMost p n) : Cost (S := G.PrfSig) (prfC p a m) (G.call x) n :=
  (cost_iff.2 h).lift fun q => cost_ask (S := G.PrfSig) (.fn q)

theorem cost_expand (pk sid l v) : Cost (S := G.PrfSig) (prfC p a m) (G.expandAll pk sid l v) (l.length * a) := by
  induction l generalizing v with
  | nil => exact done
  | cons i l ih => rw [List.length_cons, Nat.succ_mul, Nat.add_comm]; exact spend_query fun _ => ih _

theorem few {l : List G.Party} (h : l.Nodup) : l.length ≤ G.n := by simpa only [card_fin] using length_le_card h

theorem sign_le (hc : c.Hold G p) (pk w msg) : (G.ownerSign pk w msg).AtMost p (c.pre + (c.mu + (c.challenge + c.enc))) :=
  (hc.pre true pk w).bind fun _ => (hc.mu msg).bind fun _ => (hc.challenge ..).bind fun _ => hc.enc ..

theorem oracles_cost (hc : c.Hold G p) (hm : ∀ i j, j ≠ i → m (.pair (G.pair i j)) ≤ b) (pk w q s) :
    Cost (S := G.PrfSig) (prfC p a m) (G.oracles pk w q s) (topC p (c.pre + (c.mu + (c.challenge + c.enc))) (G.n * a + c.pre)
      (c.digest + G.n * b) (c.digest + (c.mu + c.challenge)) q) := by
  cases q <;> simp only [oracles, bind_eq, pure_eq, topC]
  case fn => exact spend_query (n := 0) fun _ => done
  case sign => exact (cost_call (sign_le hc ..)).map _
  case presign sid _ =>
    split; · exact done
    next hw =>
    have nd : sid.signers.Nodup := Classical.byContradiction fun h => hw (.inr fun e => h (of_decide_eq_true e).1)
    exact Cost.bind ((cost_expand ..).le (Nat.mul_le_mul_right _ (few (nd.filter _)))) fun _ =>
      (cost_call (hc.pre false ..)).bind (m := 0) fun _ => (cost_masked ..).bind0 fun _ => (cost_masked ..).map _
  case round1 =>
    split; · exact done
    split; · exact done
    refine (cost_call (hc.digest ..)).bind fun _ => Cost.map ?_ _
    refine (cost_mapList (n := b) fun j hj => ?_).le (Nat.mul_le_mul_right _ (few ((members_nodup _).filter _)))
    exact (cost_ask (S := G.PrfSig) (.mask _ _)).le (hm _ j (mem_peers.1 hj).2.2)
  case round2 =>
    split; · exact done
    split; · exact done
    refine (cost_call (hc.digest ..)).bind fun _ => ?_
    split; · exact done
    exact (cost_call (hc.mu ..)).bind fun _ => (cost_call (hc.challenge ..)).map _

theorem play_cost {A : G.Forger} {q} (h : Bounded p A q) (hc : c.Hold G p) (hm : ∀ i j, j ≠ i → m (.pair (G.pair i j)) ≤ b) :
    Cost (S := G.PrfSig) (prfC p a m) (G.play A) (c.run q + G.n * a * q.presign + G.n * b * q.round1) := by
  refine ((cost_call hc.gen).bind fun kp =>
    (Cost.simulate0 (oracles_cost hc hm kp.1 kp.2) (top_cost h kp.1 _ _ _ _) {}).map _).le (Nat.le_of_eq ?_)
  simp only [Costs.run, Nat.mul_add, Nat.add_mul]; omega

theorem experiment_cost {A : G.Forger} {q} (h : Bounded p A q) (hc : c.Hold G p)
    (hm : ∀ i j, j ≠ i → m (.pair (G.pair i j)) ≤ b) : Cost (S := G.PrfSig) (prfC p a m) (G.experiment A)
      (c.run q + G.n * a * q.presign + G.n * b * q.round1 + (c.mu + c.check)) :=
  (play_cost h hc hm).bind fun o => cost_call (AtMost.map ((hc.mu o.2.1.1).bind fun _ => (hc.check ..).map _) _)

theorem hold_none : Costs.Hold ⟨0, 0, 0, 0, 0, 0, 0⟩ G fun _ => false := by
  constructor <;> intros <;> exact atMost_false _ _

/-- At most one message is added by each request and each signature. -/
theorem hashed_le (pk w q) (s : State G) : Spend (S := G.PrfSig) (fun _ => 0) (fun r => r.2.hashed.length)
    (G.oracles pk w q s) (topC (fun _ => false) 1 0 1 1 q + s.hashed.length) := by
  have skip {β γ : Type} {x : Prog G.PrfSig β} {f : β → Prog G.PrfSig γ} {Ψ k} (h : ∀ y, Spend (fun _ => 0) Ψ (f y) k) :
    Spend (fun _ => 0) Ψ (x.bind f) k := (cost_zero x).bind0 h
  cases q <;> simp only [oracles, bind_eq, pure_eq, topC]
  case fn => exact spend_query fun _ => Nat.le_refl _
  all_goals repeat' first
    | exact Nat.le_add_left ..
    | exact Nat.le_of_eq (Nat.add_comm ..)
    | (with_reducible refine skip fun _ => ?_)
    | split

theorem finder_cost {A : G.Forger} {q} (h : Bounded p A q) (hc : c.Hold G p) :
    (G.collisionFinder A).AtMost p (c.run q + (c.mu + c.digest) * (q.round1 + q.round2 + q.sign + 1)) := by
  have h1 := play_cost (a := 0) (b := 0) (m := fun _ => 0) h hc fun _ _ _ => Nat.le_refl _
  have h2 : Spend (S := G.PrfSig) (fun _ => 0) (fun o => o.2.2.hashed.length) (G.play A) (q.round1 + q.round2 + q.sign) :=
    (cost_zero _).bind0 fun kp => Spend.bind ((Cost.simulate (Φ := fun s : State G => s.hashed.length) (hashed_le kp.1 kp.2)
      (top_cost (Bounded.none h) kp.1 _ _ _ _) {}).le (by simp only [List.length_nil]; omega)) fun _ _ e => e
  have h3 := h1.add (h2.smul (c.mu + c.digest))
  have h4 := h3.simulate (c' := fun x => one (p x)) (h := G.idealPrf) (fun x s => by
    cases x <;> simp only [idealPrf, bind_eq, pure_eq]
    · exact spend_query fun _ => done
    · exact Cost.map ((cost_lazily cost_coins _ _).le (Nat.zero_le _)) _
    · exact Cost.map ((cost_lazily (cost_vec cost_random _) _ _).le (Nat.zero_le _)) _) ([], [])
  refine cost_iff.1 ?_
  simp only [collisionFinder, withRandom, bind_eq, pure_eq, bind_assoc', pure_bind']
  refine (h4.mono (Φ' := fun r => (c.mu + c.digest) * (r.1.2.2.hashed.length + 1)) (fun _ => Nat.le_refl _) (fun _ _ e => ?_)
    ?_).bind fun r k e => Cost.map ?_ _
  · simp only [Nat.mul_add, Nat.mul_zero, Nat.zero_mul] at e ⊢; omega
  · simp only [Nat.mul_add, Nat.mul_zero, Nat.zero_mul]; omega
  · refine (cost_mapList (n := c.mu + c.digest) fun x _ => ?_).le (by rw [List.length_cons, Nat.mul_comm]; exact e)
    exact (cost_iff.2 (hc.mu x)).bind fun _ => (cost_iff.2 (hc.digest _ x)).map _

theorem challenge_hash (S : Scheme) (pub a μ) : (S.challenge pub a μ).AtMost Scheme.Query.isHash (S.d + S.c) := by
  have chain (l v) : (S.chain pub a l v).AtMost Scheme.Query.isHash l.length := by
    induction l generalizing v with
    | nil => trivial
    | cons j l ih => exact ⟨Nat.le_add_left .., fun _ => ih _⟩
  refine AtMost.bind (AtMost.map (by simpa using chain (List.finRange S.d) _) _) fun ι => Count.bind1 (AtMost.map ?_ _) fun _ =>
    (others_hash S _).map _
  simpa using atMost_mapList (S := S.All) (p := Scheme.Query.isHash) (n := 1) (l := List.finRange S.c)
    (f := fun ctr => (ask (S := S.All) (.last ι μ ctr) : Prog S.All (BitVec S.h))) fun ctr _ => atMost_ask (S := S.All) (.last ι μ ctr)
where others_hash {α : Type} (S : Scheme) (x : Prog S.O α) : (S.others x).AtMost Scheme.Query.isHash 0 :=
  atMost_lift_zero (fun q => atMost_ask (S := S.All) (p := Scheme.Query.isHash) (.other q)) x

/-! ## The wrappers -/

theorem ofBox_count (B) (A : G.BoxForger B) (p q) (h : ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo p) q) (pk) :
    (G.ofBox B A pk).AtMost p q := by
  refine cost_iff.1 ((cost_share _).bind0 fun sh => Cost.map (Cost.simulate0 (fun x s => ?_) (cost_iff.2 (h pk _)) []) _)
  cases x <;> simp only [boxSimulator, bind_eq, pure_eq]
  case check => split; exact done; split; exact done; exact Cost.map cost_random _
  case presign =>
    split; · exact Cost.map ((cost_bits _).le (Nat.zero_le _)) _
    refine spend_query (n := 0) fun _ => ?_
    split; exact done; exact (cost_vec cost_random _).map _
  all_goals exact spend_query (n := 0) fun _ => done

theorem behind_cost {sg pr r₁ r₂ d : Nat} (rule pk) (hd : ∀ msg, (G.S.others (G.digest pk msg)).AtMost p d) {A : G.Forger}
    (h : Cost (topC p sg pr (d + r₁) r₂) (A pk) n) : Cost (topC p sg pr r₁ r₂) (G.behind rule A pk) n := by
  refine Cost.map (Cost.simulate0 (fun x s => ?_) h []) _
  cases x <;> simp only [callers, bind_eq, pure_eq]
  case round1 =>
    refine Cost.bind ((cost_iff.2 (hd _)).lift fun q => cost_ask (S := G.Api) (.fn q)) fun _ => ?_
    split
    · exact spend_query (n := 0) fun _ => done
    · exact done
  all_goals exact spend_query (n := 0) fun _ => done

end Selection.Thr

namespace Selection.Protocol
open Faest Thr
open Faest.Prog hiding pure bind

theorem reductionCalls : ReductionCalls := fun G p A q c h hc => by
  have off {α : Type} (x : Prog G.S.All α) : x.AtMost (fun _ => false) 0 := atMost_false _ _
  have none (a b m hm) := experiment_cost (a := a) (b := b) (m := m) (Bounded.none h) hold_none hm
  refine ⟨fun pk => ⟨?_, ?_⟩, finder_cost h hc, ?_, ?_, ?_, ?_⟩
  · refine cost_iff.1 (Cost.weaken ((reduction_cost (Bounded.none h) (fun _ => off _) (fun _ _ => off _) (fun _ _ _ => off _)
      (fun _ _ _ _ _ => off _) 1 pk).le (by simp)) fun x => ?_)
    cases x <;> exact Nat.le_refl _
  · refine cost_iff.1 (Cost.weaken ((reduction_cost h hc.mu hc.digest hc.challenge hc.enc 0 pk).le (by simp)) fun x => ?_)
    cases x <;> exact Nat.le_refl _
  · refine cost_iff.1 (Cost.weaken ((experiment_cost (a := 0) (b := 0) (m := fun _ => 0) h hc fun _ _ _ => Nat.le_refl _).le
      (by simp [Nat.add_assoc])) fun x => ?_)
    cases x <;> exact Nat.le_refl _
  · refine cost_iff.1 (Cost.weaken ((none 1 0 (fun _ => 0) fun _ _ _ => Nat.le_refl _).le (by simp [Costs.run])) fun x => ?_)
    cases x <;> exact Nat.le_refl _
  · refine cost_iff.1 (Cost.weaken ((none 0 1 (fun _ => 1) fun _ _ _ => Nat.le_refl _).le (by simp [Costs.run])) fun x => ?_)
    cases x <;> exact Nat.le_refl _
  · refine cost_iff.1 (Cost.weaken ((none 0 0 (fun | .pair (i, j) => one (!decide (i < j)) | _ => 1) fun i j e => ?_).le
      (by simp [Costs.run])) fun x => ?_)
    · have : (G.pair i j).1 < (G.pair i j).2 := by
        have := Fin.val_ne_of_ne e
        unfold pair
        split <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega
      generalize G.pair i j = x at this
      simp [one, this]
    · rcases x with _ | _ | ⟨_ | _, _⟩ <;> exact Nat.le_refl _

theorem reductionHashCalls : ReductionHashCalls := fun G A q h pk => by
  have off {α : Type} (x : Prog G.S.O α) := challenge_hash.others_hash G.S x
  refine cost_iff.1 (Cost.weaken ((reduction_cost h (fun _ => off _) (fun _ _ => off _) (challenge_hash G.S)
    (fun _ _ _ _ _ => off _) 0 pk).le (by simp)) fun x => ?_)
  cases x <;> exact Nat.le_refl _

theorem wrapperCalls : WrapperCalls := fun G => ⟨ofBox_count, fun rule p A q c h hc pk => by
  have none (sg pr r₁ r₂) := behind_cost (sg := sg) (pr := pr) (r₁ := r₁) (r₂ := r₂) (d := 0) rule pk
    (fun _ => atMost_false _ _) (top_cost (Bounded.none h) pk _ _ _ _)
  refine ⟨cost_iff.1 (Cost.weaken ((behind_cost (sg := 0) (pr := 0) (r₁ := 0) (r₂ := 0) rule pk (hc.digest pk)
      (top_cost h pk _ _ _ _)).le (by simp)) fun x => ?_),
    cost_iff.1 (Cost.weaken ((none 1 0 0 0).le (by simp)) fun x => ?_),
    cost_iff.1 (Cost.weaken ((none 0 1 0 0).le (by simp)) fun x => ?_),
    cost_iff.1 (Cost.weaken ((none 0 0 1 0).le (by simp)) fun x => ?_),
    cost_iff.1 (Cost.weaken ((none 0 0 0 1).le (by simp)) fun x => ?_)⟩ <;> cases x <;> exact Nat.le_refl _⟩

theorem Sanity.budgetsCount : Sanity.BudgetsCount := by
  intro G p q sid given i Q msg known a m first shares b key x y
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, ?_, rfl⟩
  rcases key with _ | ⟨i, j⟩
  · simp [PrfQ.isOddMask]
  · simp only [PrfQ.isOddMask, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
    exact ⟨fun h => ⟨i, j, h, rfl⟩, fun ⟨_, _, h, e⟩ => by cases e; exact h⟩

end Selection.Protocol
