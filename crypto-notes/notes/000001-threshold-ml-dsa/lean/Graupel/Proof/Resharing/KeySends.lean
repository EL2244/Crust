import Graupel.Proof.Resharing.BookStep
import Graupel.Proof.Resharing.KeyCca
import Graupel.Proof.Resharing.KeyCount
import Graupel.Statement.Resharing.FromCca
open Common.Hop Graupel.Reshare.Out
/-! # Graupel across resharing: the capsules that honest machines make, counted by the cap on requests

Capsules are made only when a machine takes up a request to reshare, one for each participant with which it makes a key.
So the cap on requests bounds the capsules for each machine by 2 ^ 32 and all capsules by 255 · 2 ^ 32. -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Out
open Common (onBelow Sends)
open Graupel.Out.Mu (calls_serveBy)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK α β : Type}

/-- A party of its committee. -/
def Member (d : Seat L) : Prop := d.2.val < L.n d.1
/-- A capsule made by an honest machine for the honest machine d, or for any honest machine if d is none. -/
def sendTo (C : Finset (Seat L)) (d : Option (Seat L)) : StoreCall L CT → Bool
  | (s, .send _ _ _ _ _ dest) => decide (d.all (· = dest) ∧ s ∉ C ∧ dest ∉ C) | _ => false
def isSendTo (d : Option (Seat L)) : Reshare.Ask E L CT → Bool
  | .key (.send _ _ _ _ _ dest) => decide (d.all (· = dest)) | _ => false
/-- The capsules of one step: at a request to reshare, one for a party d of its committee and none for another machine, and
255 in all. -/
def starts (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : ℕ := if x matches .inl (.reshare ..) then 1 else 0
def perRequest (d : Option (Seat L)) : ℕ := d.elim 255 fun d => if Member d then 1 else 0
def stepCap (d : Option (Seat L)) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : ℕ := starts x * perRequest d
theorem calls_sum {Q : Type} {n : ℕ} {c : Q → Bool} {R : Q → Type} {f : Fin n → Prog Q R α} {b : Fin n → ℕ} (h : ∀ i, Law.Calls c (f i) (b i)) :
    Law.Calls c (each n f) (∑ i, b i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact calls_add (h 0) fun _ => calls_add (m := 0) (ih fun i => h i.succ) fun _ => trivial
/-- Distinct participants of a request sit at distinct machines. -/
theorem seat_inj {q : Request L} (ok : q.Admits) {a b : Number} (ha : q.Old a ∨ q.New a) (hb : q.Old b ∨ q.New b)
    (e : q.seat a = q.seat b) : a = b := by
  have lt := ok.2.2
  unfold Request.seat at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rcases ha with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rcases hb with ⟨b1, -⟩ | ⟨b1, -⟩
  · rw [← Runs.old_party a1, ← Runs.old_party b1, e2]
  · rw [if_pos a1, if_neg (by omega)] at e1; exact absurd lt (by rw [e1]; exact lt_irrefl _)
  · rw [if_neg (by omega), if_pos b1] at e1; exact absurd lt (by rw [e1]; exact lt_irrefl _)
  · rw [← Runs.new_party a1, ← Runs.new_party b1, e2]
theorem member_seat {q : Request L} (ok : q.Admits) {k : Number} (h : q.Old k ∨ q.New k) : Member (q.seat k) := by
  unfold Member Request.seat
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_pos a]; exact ok.1 _ b
  · rw [if_neg (by omega)]; exact b
theorem sends_greet (c : Core E L) (r q me) (ok : q.Admits) (d : Option (Seat L)) :
    Law.Calls (isSendTo (E := E) (CT := CT) d) (greet c r q me) (d.elim 255 fun d => if Member d then 1 else 0) := by
  unfold greet
  refine Law.calls_mono (calls_add (n := 0) (calls_sample _) fun _ => calls_add (n := 0) (free_call rfl) fun _ =>
    calls_add (n := 0) (free_call rfl) fun _ => calls_add (calls_sum (b := fun k => if q.Keyed me k ∧ d.all (· = q.seat k) then 1 else 0)
      fun k => ?_) fun _ => calls_pure (n := 0) _) ?_
  · by_cases i : q.Keyed me k
    · simp only [whenever, if_pos i]
      refine Law.calls_map.2 (calls_call _ ?_)
      split_ifs with j
      · exact Bool.toNat_le _
      · simp [isSendTo, not_and.1 j i]
    · simp only [if_neg i, false_and, if_false]; exact calls_pure _
  · simp only [zero_add, add_zero]
    rw [sum_boole]
    cases d with
    | none =>
      refine (card_le_card (t := univ.erase me) fun k m => mem_erase.2 ⟨(mem_filter.1 m).2.1.1, mem_univ _⟩).trans ?_
      simp
    | some d =>
      dsimp only [Option.elim]
      split_ifs with mem
      · refine card_le_one.2 fun a ha b hb => ?_
        obtain ⟨ka, ea⟩ := (mem_filter.1 ha).2; obtain ⟨kb, eb⟩ := (mem_filter.1 hb).2
        simp only [Option.all_some, decide_eq_true_eq] at ea eb
        exact seat_inj ok (ka.2.elim .inr fun z => .inl z.1) (kb.2.elim .inr fun z => .inl z.1) (ea.symm.trans eb)
      · refine Nat.le_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ ⟨kk, e⟩ => mem ?_))
        simp only [Option.all_some, decide_eq_true_eq] at e
        exact e ▸ member_seat ok (kk.2.elim .inr fun z => .inl z.1)
/-- The capsules that a step makes. -/
theorem sends_step (c : Core E L) (r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (d : Option (Seat L)) :
    Law.Calls (isSendTo d) (c.step r x) (stepCap d x) := by
  have zero {γ} {p : Steps E L kem.CT γ} (h : Law.Calls (isSendTo d) p 0) : Law.Calls (isSendTo d) p (stepCap d x) :=
    Law.calls_mono h (Nat.zero_le _)
  have tags (o : Role L) (P rid name view) : Law.Calls (isSendTo (E := E) (CT := kem.CT) d) (o.tags r P rid name view) 0 :=
    free_whenever fun _ => free_call rfl
  have heard (o : Role L) (P rid name view t) : Law.Calls (isSendTo (E := E) (CT := kem.CT) d) (o.heard r P rid name view t) 0 :=
    Law.calls_map.2 (free_whenever fun _ => free_call rfl)
  unfold Core.step
  dsimp only
  split
  · exact calls_pure _
  · cases c.held
    exacts [calls_pure _, Law.calls_map.2 (zero (calls_via (k := 0) (Out.calls_none _) fun y => by cases y <;> exact calls_call _ le_rfl))]
  next q e =>
    obtain ⟨_, _, _, rfl⟩ := Runs.Book.start_left e
    show Law.Calls _ _ (1 * perRequest d)
    rw [Nat.one_mul]
    split_ifs with ok
    · cases c.role _
      · exact calls_pure _
      · exact Law.calls_map.2 (sends_greet c r q _ ok d)
    · exact calls_pure _
  refine zero (Law.calls_map.2 ?_)
  unfold advance
  dsimp only
  split
  case h_1 =>
    refine calls_ite (calls_add (n := 0) (free_call rfl) fun _ => calls_add (m := 0) (calls_each (n := 0) fun j => ?_) fun _ =>
      Law.calls_map.2 (tags ..)) (calls_pure _)
    cases (‹Number → Option kem.CT› j); exacts [calls_pure _, free_call rfl]
  all_goals
    repeat' first
      | exact calls_pure _ | exact free_call rfl | exact free_whenever fun _ => free_call rfl | exact Law.calls_map.2 (tags ..)
      | exact heard .. | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_

/-! ## Through the players -/
/-- A count of calls through a host whose calls spend what a measure of its state loses. -/
theorem calls_budget {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (Φ : σ → ℕ) (Inv : σ → Prop) (step : ∀ x t, Inv t → Law.Spends c (h x t) (Φ t) fun r m => Inv r.2 ∧ Φ r.2 ≤ m) :
    ∀ (p : Prog Q R α) t N, Inv t → Φ t ≤ N → Law.Spends c (p.serve h t) N fun r m => Inv r.2 ∧ Φ r.2 ≤ m := by
  intro p
  induction p with
  | ret a => exact fun t N i l => ⟨i, l⟩
  | draw q f ih => exact fun t N i l b _ => ih b t N i l
  | ask x f ih =>
    intro t N i l
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    refine Law.spends_bind.2 (((step x t i).add k).imp fun r m ⟨j, ⟨u, v⟩, e⟩ => ih r.1 r.2 m u (by omega))
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
theorem requests_step (w : Log (scheme F)) (i r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (o n) :
    requests (w.add (.step i r x o n)) = starts x + requests w := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem spends_ite {Q : Type} {R : Q → Type} {c : Q → Bool} {p q : Prog Q R α} {P : Prop} [Decidable P] {n : ℕ} {S : α → ℕ → Prop}
    (h : P → Law.Spends c p n S) (h' : ¬ P → Law.Spends c q n S) : Law.Spends c (if P then p else q) n S := by
  split_ifs with u; exacts [h u, h' u]
theorem host_spends (d : Option (Seat L)) (w : StoreCall L kem.CT → Bool) (hw : ∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat)
    (y : Move (scheme F)) (g : Players F) (inv : requests g.log ≤ 2 ^ 32) :
    Law.Spends (onBelow w) ((players F C (verdict F moment (Apart F))).host y g) (perRequest d * (2 ^ 32 - requests g.log))
      fun r m => requests r.2.log ≤ 2 ^ 32 ∧ perRequest d * (2 ^ 32 - requests r.2.log) ≤ m := by
  rcases y with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact Law.spends_map.2 ⟨Nat.zero_le _, fun _ => ⟨inv, le_rfl⟩⟩
  · refine spends_ite (fun ok => ?_) fun _ => ⟨inv, le_rfl⟩
    have calls : Law.Calls (onBelow w) (((g.core i).step run x).serve (serving F i) g.trace) (stepCap d x) := by
      refine calls_serveBy (c := isSendTo d) (fun a u => ?_) (sends_step _ _ _ d) _
      rcases a with z | (a | a) | a
      · exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
      · exact calls_pure _
      · exact calls_pure _
      · rcases a with _ | ⟨_, _, _ | _ | _, _⟩ | ⟨_, _, _, _, _, dest⟩ | _ | _ | _ | _ | _
        all_goals exact Law.calls_map.2 (calls_call _ (hw _ _))
    have cap := (requests_step F g.log i run x _ _).symm.trans_le ok.2.1.2.2
    have arith (s p R : ℕ) (hs : s ≤ 1) (hc : s + R ≤ 2 ^ 32) : s * p ≤ p * (2 ^ 32 - R) ∧
        ∀ m, p * (2 ^ 32 - R) - s * p ≤ m → p * (2 ^ 32 - (s + R)) ≤ m := by
      refine ⟨?_, fun m hm => le_trans ?_ hm⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
        · simp
        · rw [Nat.one_mul]; exact Nat.le_mul_of_pos_right _ (by omega)
      · rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_add, Nat.sub_add_eq, Nat.mul_comm s p, Nat.sub_right_comm]
    have one : starts x ≤ 1 := by unfold starts; split_ifs <;> omega
    obtain ⟨a, b⟩ := arith (starts x) (perRequest d) (requests g.log) one cap
    refine Law.spends_map.2 (Law.spends_of_calls calls a fun y m hm => ?_)
    have e := requests_step F g.log i run x y.1.1 (notes g.log.pub.1.pk y.1.1)
    dsimp only
    simp only [e]
    exact ⟨by omega, b m hm⟩
  · show Law.Spends _ (pure (none, g)) _ _; exact ⟨inv, le_rfl⟩
  · exact x.elim
theorem requests_start (l : List (Seat L)) (pub) : requests (F := F) ⟨pub, l.map .corrupt⟩ = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (zero_add _).trans ih
theorem caller_sends' (A : Adversary F) (d : Option (Seat L)) (w : StoreCall L kem.CT → Bool)
    (hw : ∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat) (x) :
    Law.Calls w (caller F C moment A x) (perRequest d * 2 ^ 32) := by
  unfold caller Layer.run
  refine calls_aside _ (Law.calls_bind.2 ?_)
  refine Law.spends_map.2 ?_
  refine Law.spends_of_calls (k := 0) (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)
    fun y m hm => ?_
  refine Law.calls_bind.2 ((calls_budget (c := onBelow w) (fun g : Players F => perRequest d * (2 ^ 32 - requests g.log))
    (fun g => requests g.log ≤ 2 ^ 32) (host_spends F C moment d w hw) _ _ _ (by rw [requests_start]; omega) (by rw [requests_start]; simpa using hm)).imp
    fun r m _ => ?_)
  exact Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)

theorem sendTo_le (d : Option (Seat L)) (i : Seat L) (a : KeyCall L kem.CT) :
    (sendTo C d (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat := by
  cases a
  case send r me fresh k tid dest =>
    simp only [sendTo, isSendTo]; cases Option.all (fun x => decide (x = dest)) d <;> simp <;> exact Bool.toNat_le _
  all_goals exact Nat.zero_le _
theorem caller_sends (A : Adversary F) (d : Option (Seat L)) (x) :
    Law.Calls (sendTo C d) (caller F C moment A x) (perRequest d * 2 ^ 32) :=
  caller_sends' F C moment A d _ (sendTo_le C d) x
/-- A capsule made by an honest machine, for any machine. -/
def sendFrom (C : Finset (Seat L)) : StoreCall L CT → Bool | (s, .send ..) => decide (s ∉ C) | _ => false
theorem caller_sendFrom (A : Adversary F) (x) : Law.Calls (sendFrom C) (caller F C moment A x) (255 * 2 ^ 32) :=
  caller_sends' F C moment A none _ (fun i a => by cases a <;> simp [sendFrom, isSendTo] <;> exact Bool.toNat_le _) x

/-! ## Through the reduction to ML-KEM -/
/-- The problem's capsules for d, or all of them if d is none. -/
def KemCall.encTo (d : Option (Seat L)) : KemCall L CT → Bool | .enc e => d.all (· = e) | .dec .. => false
theorem vault_sends (d : Option (Seat L)) (ek x v) :
    Law.Calls (onBelow (KemCall.encTo d)) (vault F C 3 false (asking ek) x v) (sendTo C d x).toNat := by
  have one (k o y) : Law.Calls (onBelow (KemCall.encTo d)) (ev F (asking ek).use k o y) 0 := by
    cases k; exacts [calls_pure _, calls_call _ le_rfl]
  obtain ⟨s, x⟩ := x
  cases x
  case send r me fresh k tid dest =>
    rw [vault_send]
    refine Law.calls_map.2 ?_
    by_cases h : 3 ≤ 3 ∧ s ∉ C ∧ dest ∉ C
    · rw [if_pos h]
      refine calls_call _ ?_
      simp only [onBelow, asking, Sum.elim_inl, KemCall.encTo, sendTo, h.2.1, h.2.2, not_false_eq_true, and_true]
      cases Option.all (fun x => decide (x = dest)) d <;> simp
    · rw [if_neg h]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _))
  case link r me k tid got =>
    rw [vault_link]
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · exact calls_pure _
    refine Law.calls_map.2 ?_
    rw [linkKey]
    refine calls_ite (calls_pure _) (calls_le (n := 0) (m := 0) (calls_ite (calls_pure _) (Law.calls_map.2
      (calls_call _ (by simp [onBelow, asking, KemCall.encTo])))) (fun _ => ?_) (Nat.zero_le _))
    rw [halves]
    exact calls_add (n := 0) (m := 0) (one ..) fun _ => calls_add (n := 0) (m := 0) (one ..) fun _ => calls_pure _
  case test => rw [vault_test]; exact calls_ite (calls_pure _) (Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
  case keep =>
    rw [vault_keep]
    refine Law.calls_map.2 (Law.calls_mono (calls_each (n := 0) fun j => calls_ite (calls_ite (calls_pure _)
      (Law.calls_map.2 (one ..))) ?_) (Nat.zero_le _))
    split; exacts [calls_pure _, Law.calls_map.2 (one ..)]
  all_goals first
    | (rw [vault_sign]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
    | (rw [vault_draw]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
    | (rw [vault_point]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
    | (rw [vault_tag]; exact Law.calls_map.2 (Law.calls_mono (one ..) (Nat.zero_le _)))
attribute [local irreducible] Law.Calls in
theorem toKem_sends (d : Option (Seat L)) (B : Asker L kem) {n} (h : ∀ x, Law.Calls (sendTo C d) (B x) n) (ek) :
    Law.Calls (KemCall.encTo d) ((toKem F C).run B ek) n := by
  rw [toKem_run]
  refine calls_aside _ (calls_le (calls_closed _ _) (fun k => ?_) (Nat.zero_add n).le)
  dsimp only; rw [ran]
  generalize (fun s => if s ∈ C then k.1 s else ek s) = ek'
  have := calls_serveBy (c := sendTo C d) (vault_sends F C d ek') (h (issued C (ek', k.2))) (.start C 3 k.2)
  exact calls_le (n := n) (m := 0) this (fun _ => calls_pure _) le_rfl
/-! ## Decapsulations -/
/-- The problem's decapsulations. -/
def KemCall.isDec : KemCall L CT → Bool | .dec .. => true | .enc _ => false
/-- The slots of honest machines that hold a capsule not yet answered. -/
def filled (C : Finset (Seat L)) (v : Vault L CT) : Set (Seat L × ℕ × Number) := {z | z.1 ∉ C ∧ ((v.ring z.1).sent z.2.1 z.2.2).isSome}
theorem filled_ring {v v' : Vault L CT} (h : v'.ring = v.ring) : filled C v' = filled C v := by simp [filled, h]
theorem filled_sent {v v' : Vault L CT} {s : Seat L} {g : Named L CT} (e : v'.ring = update v.ring s g) (r k o)
    (hs : g.sent = put (v.ring s).sent r k o) : filled C v' ⊆ insert (s, r, k) (filled C v) ∧
      (o = none → filled C v' = filled C v \ {(s, r, k)}) := by
  have at' (z : Seat L × ℕ × Number) : (v'.ring z.1).sent z.2.1 z.2.2 =
      if z = (s, r, k) then o else (v.ring z.1).sent z.2.1 z.2.2 := by
    obtain ⟨z1, z2, z3⟩ := z
    rw [e]
    by_cases a : z1 = s
    · subst a; rw [update_self, hs]
      by_cases b : z2 = r
      · subst b
        by_cases c : z3 = k
        · subst c; simp [put]
        · rw [if_neg (by simp [c])]; simp [put, update_of_ne c]
      · rw [if_neg (by simp [b])]; simp [put, update_of_ne b]
    · rw [update_of_ne a, if_neg (by simp [a])]
  refine ⟨fun z m => ?_, fun n => Set.ext fun z => ?_⟩
  · by_cases q : z = (s, r, k)
    · exact .inl q
    · refine .inr ⟨m.1, ?_⟩
      have e := at' z
      rw [if_neg q] at e
      rw [← e]; exact m.2
  · simp only [filled, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, at' z]
    by_cases q : z = (s, r, k)
    · simp [q, n]
    · simp [q]
theorem filled_afterSend (v : Vault L CT) (s r k y x) : filled C (afterSend C v s r k y x) ⊆ insert (s, r, k) (filled C v) :=
  (filled_sent C (v' := afterSend C v s r k y x) rfl r k (some y) rfl).1
theorem filled_afterLink (v : Vault L CT) (s r me k tid dest key) :
    filled C (afterLink v s r me k tid dest key) = filled C v \ {(s, r, k)} :=
  (filled_sent C (v' := afterLink v s r me k tid dest key) rfl r k none rfl).2 rfl
/-- Each answer to a capsule empties the slot that the capsule filled. -/
theorem vault_decs (ek) (x) (v : Vault L kem.CT) (fin : (filled C v).Finite) :
    Law.Spends (onBelow KemCall.isDec) (vault F C 3 false (asking ek) x v) ((filled C v).ncard + (sendFrom C x).toNat)
      fun r m => (filled C r.2).Finite ∧ (filled C r.2).ncard ≤ m := by
  have zero {γ : Type} {p : Prog (KemCall L kem.CT ⊕ PrfAsk L kem.CT) (Two (KemCall.Ans (L := L) (CT := kem.CT)) PrfAsk.Ans) γ} (h : Law.Calls (onBelow KemCall.isDec) p 0) {f : γ → (x.2.Ans × Vault L kem.CT)}
      (same : ∀ y, filled C (f y).2 = filled C v) : Law.Spends (onBelow KemCall.isDec) (f <$> p)
        ((filled C v).ncard + (sendFrom C x).toNat) fun r m => (filled C r.2).Finite ∧ (filled C r.2).ncard ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls h (Nat.zero_le _) fun y m hm => ⟨same y ▸ fin, by rw [same]; omega⟩)
  have one (k o y) : Law.Calls (onBelow KemCall.isDec) (ev F (asking ek).use k o y) 0 := by
    cases k; exacts [calls_pure _, calls_call _ le_rfl]
  obtain ⟨s, x⟩ := x
  cases x
  case send r me fresh k tid dest =>
    rw [vault_send]
    refine Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_ite (calls_call _ le_rfl)
      (Law.calls_map.2 (one ..))) (Nat.zero_le _) fun y m hm => ?_)
    have sub := filled_afterSend C v s r k (y.1, if 4 ≤ 3 ∧ s ∉ C ∧ dest ∉ C then .inr (.capsule y.1) else .inl y.2, dest)
      (.capsule me fresh k tid)
    refine ⟨(fin.insert _).subset sub, le_trans ?_ hm⟩
    by_cases hs : s ∈ C
    · have : filled C (afterSend C v s r k _ (.capsule me fresh k tid)) ⊆ filled C v := fun z m =>
        (sub m).elim (fun e => (m.1 (e ▸ hs)).elim) id
      exact (Set.ncard_le_ncard this fin).trans (Nat.le_add_right ..)
    · simp only [sendFrom, hs, not_false_eq_true, decide_true, Bool.toNat_true, Nat.sub_zero]
      exact (Set.ncard_le_ncard sub (fin.insert _)).trans (Set.ncard_insert_le ..)
  case link r me k tid got =>
    rw [vault_link]
    cases e : ((v.ring s).sent r k).filter fun _ => s ∉ C with
    | none => exact ⟨fin, by simp [sendFrom]⟩
    | some y =>
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      have mem : (s, r, k) ∈ filled C v := ⟨by simpa using e2, by simp [e1]⟩
      have pos : 0 < (filled C v).ncard := (Set.ncard_pos fin).2 ⟨_, mem⟩
      refine Law.spends_map.2 ?_
      rw [linkKey, if_neg (by omega), if_neg (by omega)]
      have cost : ((onBelow (Z := PrfAsk L kem.CT) KemCall.isDec) (Sum.inl (KemCall.dec s got))).toNat ≤
          (filled C v).ncard + (sendFrom C (s, KeyCall.link r me k tid got)).toNat := by
        show 1 ≤ _; omega
      refine Law.spends_bind.2 (Law.spends_map.2 ⟨cost, fun d => ?_⟩)
      change Law.Spends _ (halves F (asking ek) me k tid y.1 got y.2.1 (.inl d)) _ _
      refine Law.spends_of_calls (k := 0) ?_ (Nat.zero_le _) fun key m hm => ?_
      · unfold halves; exact calls_add (n := 0) (m := 0) (one ..) fun _ => calls_add (n := 0) (m := 0) (one ..) fun _ => calls_pure _
      · have gone := filled_afterLink C v s r me k tid y.2.2 key
        refine ⟨gone ▸ fin.diff, ?_⟩
        rw [gone, Set.ncard_diff_singleton_of_mem mem]
        simp only [onBelow, asking, Sum.elim_inl, KemCall.isDec, Bool.toNat_true] at hm
        omega
  case keep r rid handle share N =>
    rw [vault_keep]
    exact zero (calls_each (n := 0) fun j => by
      unfold keepKey; split_ifs
      · exact calls_pure _
      · exact Law.calls_map.2 (one ..)
      · split; exacts [calls_pure _, Law.calls_map.2 (one ..)]) fun y => Set.ext fun z => by
      simp only [filled, afterKeep, Set.mem_setOf_eq]
      by_cases e : z.1 = s
      · rw [e, update_self]
      · rw [update_of_ne e]
  case test ref t u =>
    rw [vault_test]
    split_ifs
    all_goals first | exact ⟨fin, by simp [sendFrom]⟩ | exact zero (one ..) fun _ => rfl
  case sign => rw [vault_sign]; exact zero (one ..) fun _ => rfl
  case draw => rw [vault_draw]; exact zero (one ..) fun _ => rfl
  case point => rw [vault_point]; exact zero (one ..) fun _ => rfl
  case tag => rw [vault_tag]; exact zero (one ..) fun _ => filled_ring C rfl
/-- A count through a host whose calls spend what a measure of its state loses, plus a weight of the call. -/
theorem calls_budget' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (Φ : σ → ℕ) (Inv : σ → Prop) (w : Q → Bool)
    (step : ∀ x t, Inv t → Law.Spends c (h x t) (Φ t + (w x).toNat) fun r m => Inv r.2 ∧ Φ r.2 ≤ m) :
    ∀ (p : Prog Q R α) t n N, Inv t → Law.Calls w p n → Φ t + n ≤ N → Law.Spends c (p.serve h t) N fun r m => Inv r.2 ∧ Φ r.2 ≤ m := by
  intro p
  induction p with
  | ret a => exact fun t n N i _ l => ⟨i, show Φ t ≤ N by omega⟩
  | draw q f ih => exact fun t n N i u l b hb => ih b t n N i (u b hb) l
  | ask x f ih =>
    intro t n N i u l
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show Φ t + (w x).toNat ≤ N by have := u.1; omega)
    refine Law.spends_bind.2 (((step x t i).add j).imp fun r m ⟨q, ⟨a, b⟩, e⟩ => ih r.1 r.2 _ m a (u.2 r.1) (by omega))
attribute [local irreducible] Law.Calls in
/-- Decapsulations are at most the capsules that honest machines made. -/
theorem toKem_decs (B : Asker L kem) {n} (h : ∀ x, Law.Calls (sendFrom C) (B x) n) (ek) :
    Law.Calls KemCall.isDec ((toKem F C).run B ek) n := by
  rw [toKem_run]
  refine calls_aside _ (calls_le (calls_closed _ _) (fun k => ?_) (Nat.zero_add n).le)
  dsimp only; rw [ran]
  generalize (fun s => if s ∈ C then k.1 s else ek s) = ek'
  refine Law.calls_bind.2 ((calls_budget' (fun v : Vault L kem.CT => (filled C v).ncard) (fun v => (filled C v).Finite)
    (sendFrom C) (fun x v i => vault_decs F C ek' x v i) _ _ n n ?_ (h _) ?_).imp fun _ _ _ => calls_pure _)
  · have : filled C (Vault.start C 3 k.2) = ∅ := Set.eq_empty_of_forall_notMem fun z m => by simp [filled, Vault.start] at m
    rw [this]; exact Set.finite_empty
  · have : filled C (Vault.start C 3 k.2) = ∅ := Set.eq_empty_of_forall_notMem fun z m => by simp [filled, Vault.start] at m
    rw [this, Set.ncard_empty, zero_add]
theorem calls_congr {Q : Type} {R : Q → Type} {c c' : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : ∀ y, c y = c' y) :
    Law.Calls c p n ↔ Law.Calls c' p n := by rw [funext h]
attribute [local irreducible] rings Law.Calls
theorem counts : Counts := fun E L kem F C moment A => by
  refine ⟨fun x => ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2 (Law.calls_mono
      (toKem_sends F C none _ (caller_sends F C moment A none) x) (by norm_num [perRequest])),
    (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (Law.calls_mono
      (toKem_decs F C _ (caller_sendFrom F C moment A) x) (by norm_num))⟩, fun x s => ?_⟩
  refine (calls_congr (c' := KemCall.encTo (some s)) fun y => ?_).2 (toKem_sends F C (some s) _ (fun y => ?_) x)
  · cases y
    · simp only [KemCall.encTo, KemCall.toward, Option.all_some]; exact decide_eq_decide.2 eq_comm
    · rfl
  by_cases c : s ∈ C
  · refine (calls_congr (c' := fun _ => false) ?_).2 (Law.calls_mono (Out.calls_none _) (Nat.zero_le _))
    rintro ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [sendTo]
    rintro rfl _; exact c
  · refine Law.calls_mono (caller_sends F C moment A (some s) y) ?_
    by_cases m : s.2.val < L.n s.1 <;> simp [perRequest, Member, most, m, c]
theorem rungs_nonneg (B : (Seat L → kem.EK) → Ask L kem) (ρ : Rates kem) (cap n q) : 0 ≤ rungs B cap n q ρ.δ ρ.δ' ρ.γ := by
  obtain ⟨a, b, c⟩ := rates ρ.mean ρ.worst ρ.spread
  unfold rungs; positivity
theorem kemTerm : KemTerm := fun E L kem F C moment A ρ cap keeps =>
  add_le_add_left (add_le_add_right (max_le (rungs_nonneg ..) (ladder L kem _ _ _ _ cap _ _ ρ.mean ρ.worst ρ.spread fun x =>
    ⟨((counts E L kem F C moment A).1 x).1, ((counts E L kem F C moment A).1 x).2, keeps x⟩)) _) _
end Graupel.Reshare.Keys
