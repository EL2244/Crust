import Graupel.Moves.Witness.Round
/-! # One move, with falls before any round -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure)
open Graupel.Reshare.Control hiding Scene Plays Plays.bind Plays.map Does Conf Player round moving order Ended Moved Won Met started_add corrupt_add answer_step
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {β : Type}

/-- The public values, the request, the machines before the move, their strings and the number of the run. -/
structure Scene (F : Prims E L kem.CT) where (y : Given L kem) (q : Request L) (m : Seat L → Machine E L kem) (fresh : Number → Seed) (run : ℕ)
namespace Scene
variable (s : Scene F)
def role (a : Number) : Role L := ⟨s.q, a, s.fresh a⟩
def ring (a : Number) : Ring kem := (s.m (s.q.seat a)).2
def core (a : Number) : Core E L := knowing F s.y.2 (s.m (s.q.seat a)).1
def share (j : Party) : RQ := shareOf (s.m (s.q.old, j)).1
def tid : Digest := F.hash (.inr (s.q.task fun r => F.hash (.inr (roster s.y.2 r))))
def nonce (a : Number) : Digest := F.prf (coinAt (s.ring a) a.party a) (.draw a (s.fresh a) .nonce s.tid)
def sent (a k : Number) : kem.CT × Key := capsule F s.y.2 (s.ring a) a.party (s.role a) s.tid k
def rid : Digest := F.hash (.inr (.run s.tid (marked (In s.q) s.nonce)))
def key (a k : Number) : Key := pairKey F (s.ring a).dk a k s.tid (s.sent a k) (s.sent k a).1
def both (a k : Number) : Key := if s.q.Keyed a k then s.key a k else (s.ring a).held k.party
def Linked (a : Number) (ρ : Ring kem) : Prop := Lasts (s.ring a) ρ ∧ ∀ k, s.q.Keyed a k → ρ.made s.run k = s.key a k
/-- The participant a is at the stage x of the run, with a store that meets R. -/
def At (m : Machine E L kem) (a : Number) (x : Stage L) (R : Ring kem → Prop) : Prop := ∃ ρ, m = ((s.core a).put s.run x, ρ) ∧ R ρ
def tags (a : Number) (P : Number → Prop) (name : TagName) (view : Digest) (sender : Number → Number) : Number → Option Key :=
  marked (fun k => P k ∧ k ≠ a) fun k => F.prf (s.both a k) (.tag ((s.role a).tagIn s.rid name view k (sender k)))
def stream (j i : Party) : Point :=
  F.prf (s.key (oldNo j) (newNo i)) (.point s.rid (min (oldNo j) (newNo i)) (max (oldNo j) (newNo i)) (i ∉ low (L.t s.q.new)))
def blinds (j : Party) : Fin 40 → BlindBytes :=
  F.prf (coinAt (s.ring (oldNo j)) j (oldNo j)) (.draw (oldNo j) (s.fresh (oldNo j)) .blinds s.rid)
def dealt (j : Party) : ZQ → Point := curve (L.t s.q.new) (lagrange s.q.signers j • s.share j, fun l => blind (s.blinds j l))
  fun i => (marked (·.val < L.n s.q.new) (s.stream j) i).getD 0
/-- The polynomial of the new shares and blinds. -/
def total (a : ZQ) : Point := ∑ j ∈ s.q.signers, s.dealt j a
def secret : RQ := ∑ j ∈ s.q.signers, lagrange s.q.signers j • s.share j
def bytes (i : Party) : Digest :=
  F.prf (coinAt (s.ring (newNo i)) i (newNo i)) (.draw (newNo i) (s.fresh (newNo i)) .bytes s.rid)
def view : Digest := F.hash (.inr (.view s.rid (marked (·.val < L.n s.q.new) s.bytes)))
def weights (g : (z : Oracles) → z.Ans) : Weights := fun l k => (g (.inr (s.rid, marked (·.val < L.n s.q.new) s.bytes)) l k).val - 128
def list (g : (z : Oracles) → z.Ans) (a : ZQ) : Values := listOf s.y.1 (s.weights g) (s.total a)
def name (g : (z : Oracles) → z.Ans) : Digest := F.hash (.inr (.group s.y.1.toPublished (L.t s.q.new) (L.n s.q.new)
  (F.hash (.inr (.handle s.view (marked (·.val < L.n s.q.new) fun j => s.list g (point j)))))))
/-- The machines can run the move, and the old shares hold a secret with short phases. -/
structure Ready : Prop where
  (sized : Sized L) (admits : s.q.Admits) (most : #s.q.signers ≤ 121) (short : Opening s.y.1 s.secret)
  (seat : ∀ a, In s.q a → (s.core a).seat = s.q.seat a) (table : ∀ a, In s.q a → (s.core a).table = s.y.1)
  opens : ∀ a, In s.q a → ∀ c, kem.decaps (s.ring a).dk (kem.encaps (s.y.2 (s.q.seat a)) c).1 = (kem.encaps (s.y.2 (s.q.seat a)) c).2
  pairs : ∀ a b, s.q.Old a → s.q.Old b → a ≠ b → (s.ring a).held b.party = (s.ring b).held a.party
  old : ∀ a, s.q.Old a → (s.core a).held.map (·.secrets.handle) = some s.q.handle
  new : ∀ a, s.q.New a → (s.core a).held = none
variable {s} {a b : Number} {ρ : Ring kem}
theorem key_symm (m : s.Ready) (ha : In s.q a) (hb : In s.q b) (ne : a ≠ b) : s.key a b = s.key b a := by
  have open' (a b) (h : In s.q a) : kem.decaps (s.ring a).dk (s.sent b a).1 = (s.sent b a).2 := m.opens a h _
  simp only [key, pairKey, open' a b ha, open' b a hb]
  have swap (x y : kem.CT) : (if b < a then x else y) = if a < b then y else x := by
    rcases lt_or_gt_of_ne ne with h | h <;> simp [h, not_lt_of_gt h]
  rw [swap, swap]
  exact funext fun _ => Fin.xor_comm ..
theorem both_symm (m : s.Ready) (ha : In s.q a) (hb : In s.q b) (ne : a ≠ b) : s.both a b = s.both b a := by
  unfold both
  by_cases k : s.q.Keyed a b
  · rw [if_pos k, if_pos (keyed_symm ha k), key_symm m ha hb ne]
  have k' := mt (keyed_symm hb) k
  rw [if_neg k, if_neg k', m.pairs a b (ha.resolve_right fun n => k' ⟨ne, .inl n⟩) (hb.resolve_right fun n => k ⟨ne.symm, .inl n⟩) ne]
theorem Linked.tags (h : s.Linked a ρ) (P name view sender) :
    tagsAt F ρ s.run (s.role a) P s.rid name view sender = s.tags a P name view sender := by
  refine congrArg (marked _) (funext fun k => congrArg (F.prf · _) ?_)
  unfold Role.ref both
  split_ifs with m m' m'
  exacts [h.2 k m, (m' m).elim, (m m').elim, congrFun h.1.2.2 _]
/-- The coordinator passes to b the tags that the senders made for it. -/
theorem passed (m : s.Ready) {P P' : Number → Prop} {y : Number → Said kem.CT} {name view} (hb : In s.q b) (p : P' b)
    (sub : ∀ k, P k → In s.q k) (yes : ∀ k, P k → tagsIn (y k) = s.tags k P' name view fun _ => k)
    (no : ∀ k, ¬ P k → y k = none) : (fun k => tagsIn (y k) b) = s.tags b P name view id := funext fun k => by
  by_cases u : P k
  · rw [yes k u]
    unfold tags
    by_cases e : k = b
    · rw [marked_neg fun v => v.2 e.symm, marked_neg fun v => v.2 e]
    rw [marked_pos ⟨p, Ne.symm e⟩, marked_pos ⟨u, e⟩]
    simp only [both_symm m (sub k u) hb e, Role.tagIn, role, id]
    rw [min_comm, max_comm]
  · rw [no k u]; exact (marked_neg fun v => u v.1).symm
theorem total_low (m : s.Ready) : Low (L.t s.q.new) s.total := low_sum fun _ _ => low_curve (m.sized _).1 _ _
theorem total_zero : s.total 0 = (s.secret, ∑ j ∈ s.q.signers, fun l => (blind (s.blinds j l) : ZQ)) := by
  simp only [total, dealt, curve_zero]
  exact Prod.ext Prod.fst_sum Prod.snd_sum
theorem passes (m : s.Ready) (g) : Passes (L.t s.q.new) (L.n s.q.new) fun j =>
    (marked (·.val < L.n s.q.new) (fun j => s.list g (point j)) j).getD 0 := by
  refine ((total_low m).lists (m.sized _).1 s.y.1 (s.weights g)).passes (m.sized _).2.1 (m.sized _).2.2 (fun j x => by rw [marked_pos x]; rfl)
    fun l => ?_
  rw [total_zero]
  exact list_small m.short (fun l j => by have := (g (.inr (s.rid, marked (·.val < L.n s.q.new) s.bytes)) l j).2
                                          simp only [weights, abs_le]; omega) m.most _ _
end Scene
theorem put_put (c : Core E L) (r x y) : (c.put r x).put r y = c.put r y := by simp [Core.put]
theorem put_run (c : Core E L) (r x) : (c.put r x).runs r = x := by simp [Core.put]
/-- Round 7 stores the share and the stored pair keys, and keeps the other lasting keys. -/
theorem acts_keep {g ek i ρ} {c : Core E L} {r o rid view l x v} (h : c.runs r = .listed o rid view x v)
    (ok : On (·.val < L.n o.q.new) l ∧ l o.me.party = some v ∧ Passes (L.t o.q.new) (L.n o.q.new) (fun k => (l k).getD 0) ∧ c.held.isNone) :
    Acts F g ek i (advance c r (.lists l)) ρ fun y => (∃ t, y.1.1 = .stored t) ∧ y.1.2 = { c.put r .idle with
      held := some ⟨⟨o.me.party, L.t o.q.new, L.n o.q.new, c.table, F.hash (.inr (.group c.table.toPublished (L.t o.q.new)
        (L.n o.q.new) (F.hash (.inr (.handle view l))))), x, 0⟩, fun _ => .idle, fun _ => none⟩ } ∧ y.2.dk = ρ.dk ∧ y.2.hk = ρ.hk ∧
      ∀ j, j ≠ i → y.2.held j = F.prf (ρ.made r (newNo j)) (.stored rid (min i j) (max i j)) := by
  simp only [advance, h]
  rw [if_pos ok]
  exact (gets_hash _).next (Acts.next (P := fun y => y.2.dk = ρ.dk ∧ y.2.hk = ρ.hk ∧ ∀ j, j ≠ i → y.2.held j = F.prf (ρ.made r (newNo j))
    (.stored rid (min i j) (max i j))) ⟨rfl, rfl, fun j ne => if_neg ne⟩ fun y u => (gets_hash _).next (gets_tags.last ⟨⟨_, rfl⟩, rfl, u⟩))

variable {g : (z : Query kem.CT) → z.Ans} {s : Scene (under F g)} {a : Number}
theorem does_msg {m : Machine E L kem} {x y R} {Q : _ → Prop} (h : s.At m a x R) (step : ∀ ρ, R ρ →
    Acts (under F g) (oraOf g) s.y.2 a.party (advance ((s.core a).put s.run x) s.run y) ρ fun z => Q (.inr z.1.1, z.1.2, z.2)) :
    Does F g s.y.2 (s.q.seat a) s.run m (.inr (.inr y)) Q := by
  obtain ⟨ρ, rfl, r⟩ := h
  exact Acts.next (step ρ r) fun _ u => u
theorem does_gets {m : Machine E L kem} {x x' y R o} (h : s.At m a x R) (step : ∀ ρ, R ρ → Gets (under F g) (oraOf g) s.y.2 a.party
    (advance ((s.core a).put s.run x) s.run y) ρ (o, ((s.core a).put s.run x).put s.run x')) :
    Does F g s.y.2 (s.q.seat a) s.run m (.inr (.inr y)) fun z => z.1 = .inr o ∧ s.At z.2 a x' R :=
  does_msg h fun ρ r => Sure.mono (step ρ r) (by rintro _ rfl; exact ⟨rfl, ρ, by rw [put_put], r⟩)
theorem action_order {c : Core E L} {pk} (q : Request L) (h : c.table.pk = pk) : action (CT := kem.CT) c (order (kem := kem) pk q) = some (.start q) := by
  have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
  simp only [action, order, z, h]
  exact if_pos ⟨trivial, trivial⟩
theorem does_start (h : s.Ready) (b : Number) (m : In s.q b) :
    Does F g s.y.2 (s.q.seat b) s.run (s.m (s.q.seat b)) (order s.y.1.pk s.q) fun z => ∃ u, let s' : Scene (under F g) := { s with fresh := fun _ => u }
      z.1 = .inr (.greeting (s'.nonce b) (marked (s.q.Keyed b) fun c => (s'.sent b c).1)) ∧
      s'.At z.2 b (.greeted (s'.role b) s.tid (s'.nonce b)) fun ρ => Lasts (s.ring b) ρ ∧
        ∀ c, s.q.Keyed b c → ρ.sent s.run c = some (s'.sent b c) := by
  have role : (s.core b).role s.q = some b := by
    rw [Core.role, h.seat b m]
    rcases m with m | m
    · exact (if_pos ⟨if_pos m.1, m.2, h.old b m⟩).trans (congrArg some (old_party m.1))
    · have e : (s.q.seat b).1 = s.q.new := if_neg m.1.not_gt
      exact (if_neg fun u => h.admits.2.2.ne' (e.symm.trans u.1)).trans ((if_pos ⟨e, m.2, by rw [h.new b m]; rfl⟩).trans
        (congrArg some (new_party m.1)))
  show Acts _ _ _ b.party ((s.core b).step _ _) _ _
  simp only [Core.step, action_order s.q (congrArg (·.pk) (h.table b m))]
  rw [if_pos h.admits, role]
  exact Acts.next (acts_greet s.q b) fun y ⟨u, e, l⟩ =>
    ⟨u, congrArg Sum.inr (congrArg Prod.fst e), y.2, congrArg (·, y.2) (congrArg Prod.snd e), l⟩
/-- The command of an order. -/
def asked (pk : PK) (q : Request L) : Command (types L kem.EK) := .reshare ⟨pk, committee q.old⟩ (committee q.new) (.inr (q.signers, q.handle))
variable (g) in
/-- The log and the machines after the move, where the machines of D have fallen by its end. -/
structure Ended (s : Scene (under F g)) (D : Finset (Seat L)) (w : Conf F) (z : Taken E L kem) : Prop where
  began : ∀ b, In s.q b → s.q.seat b ∉ D → w.log.Started (s.q.seat b) s.run (asked s.y.1.pk s.q) ∧
    (∃ caps t, .step (s.q.seat b) s.run (.inr (.inr (.greetings (marked (In s.q) s.nonce) caps))) (.inr (.tags t)) [] ∈ w.log.events) ∧
    ∃ m ∈ (w.state (s.q.seat b)).2, m.1.runs s.run = .greeted (s.role b) s.tid (s.nonce b)
  old : ∀ b, s.q.Old b → s.At (now z w (s.q.seat b)) b .idle (Lasts (s.ring b)) ∧
    (s.q.seat b ∉ D → ∃ t x d, .step (s.q.seat b) s.run (.inr (.inr (.tags t))) (.inr (.points x d)) [] ∈ w.log.events)
  new : ∀ b, s.q.New b → let m := now z w (s.q.seat b)
    m.1 = { (s.core b).put s.run .idle with held := some ⟨⟨b.party, L.t s.q.new, L.n s.q.new, s.y.1, s.name (oraOf g),
      (s.total (point b.party)).1, 0⟩, fun _ => .idle, fun _ => none⟩ } ∧ m.2.dk = (s.ring b).dk ∧ m.2.hk = (s.ring b).hk ∧
    (∀ j : Party, j ≠ b.party → j.val < L.n s.q.new →
      m.2.held j = prfOf g (s.key b (newNo j)) (.stored s.rid (min b.party j) (max b.party j))) ∧
    (s.q.seat b ∉ D → w.log.Noted (s.q.seat b) s.run (.key s.y.1.pk) ∧
      ∃ m ∈ (w.state (s.q.seat b)).2, m.1.runs s.run = .added (s.role b) s.rid (s.total (point b.party)) (s.bytes b.party))
  rest : ∀ i, (∀ b, In s.q b → i ≠ s.q.seat b) → now z w i = s.m i
theorem said_of {y : Option β} {o' : β} {A : Prop} {X : β → Prop} (h : ∃ o, y = some o ∧ (o = o' ∧ A) ∧ X o) : y = some o' ∧ A ∧ X o' :=
  h.elim fun _ v => ⟨v.2.1.1 ▸ v.1, v.2.1.2, v.2.1.1 ▸ v.2.2⟩
variable (g) in
/-- The log, the replies and the machines after round 2, where the machines of D have fallen by then. -/
structure Linking (s : Scene (under F g)) (D : Finset (Seat L)) (w : Conf F) (r : (Number → Said kem.CT) × Taken E L kem) : Prop where
  began : ∀ b, In s.q b → s.q.seat b ∉ D → w.log.Started (s.q.seat b) s.run (asked s.y.1.pk s.q) ∧
    (∃ caps t, .step (s.q.seat b) s.run (.inr (.inr (.greetings (marked (In s.q) s.nonce) caps))) (.inr (.tags t)) [] ∈ w.log.events) ∧
    ∃ m ∈ (w.state (s.q.seat b)).2, m.1.runs s.run = .greeted (s.role b) s.tid (s.nonce b)
  yes : ∀ b, In s.q b → r.1 b = some (.inr (.tags (s.tags b s.q.Old .joined s.rid fun _ => b))) ∧
    s.At (now r.2 w (s.q.seat b)) b (.joined (s.role b) s.rid) (s.Linked b)
  no : ∀ b, ¬ In s.q b → r.1 b = none
  rest : ∀ i, (∀ b, In s.q b → i ≠ s.q.seat b) → now r.2 w i = s.m i
variable (g) in
/-- The log, the replies of the old signers and the machines after round 3, where the machines of D have fallen by then. -/
structure Begun (s : Scene (under F g)) (D : Finset (Seat L)) (w : Conf F) (r : (Number → Said kem.CT) × Taken E L kem) : Prop where
  began : ∀ b, In s.q b → s.q.seat b ∉ D → w.log.Started (s.q.seat b) s.run (asked s.y.1.pk s.q) ∧
    (∃ caps t, .step (s.q.seat b) s.run (.inr (.inr (.greetings (marked (In s.q) s.nonce) caps))) (.inr (.tags t)) [] ∈ w.log.events) ∧
    ∃ m ∈ (w.state (s.q.seat b)).2, m.1.runs s.run = .greeted (s.role b) s.tid (s.nonce b)
  old : ∀ b, s.q.Old b → r.1 b = some (.inr (.points (fun i => if i ∈ low (L.t s.q.new) then none else
      (marked (·.val < L.n s.q.new) (s.stream b.party) i).map (s.dealt b.party (point i) + ·)) (s.tags b s.q.New .dealt s.rid fun _ => b))) ∧
    s.At (now r.2 w (s.q.seat b)) b .idle (s.Linked b) ∧
    (s.q.seat b ∉ D → ∃ t x d, .step (s.q.seat b) s.run (.inr (.inr (.tags t))) (.inr (.points x d)) [] ∈ w.log.events)
  no : ∀ b, ¬ s.q.Old b → r.1 b = none
  new : ∀ b, s.q.New b → s.At (now r.2 w (s.q.seat b)) b (.joined (s.role b) s.rid) (s.Linked b)
  rest : ∀ i, (∀ b, In s.q b → i ≠ s.q.seat b) → now r.2 w i = s.m i
variable {y : Given L kem} {C D : Finset (Seat L)} {n : ℕ} {cmd : Orders L kem} {w : Conf F} {z : Taken E L kem} {old : L.Place} {name : Digest} {l : Leg L}
/-- Rounds 1 and 2, and then k. -/
theorem plays_linking {run} (st : Stand y C D n cmd w z) (small : n ≤ 2 ^ 21)
    (h : (Scene.mk y ⟨old, name, l.signers, l.new⟩ (now z w) 0 run : Scene (under F g)).Ready)
    (out : ∀ b, In ⟨old, name, l.signers, l.new⟩ b → (Request.mk old name l.signers l.new).seat b ∉ C) (free : ∀ i c, ¬ cmd i run c)
    {k : _ → _ → Player F β} {P} : let q : Request L := ⟨old, name, l.signers, l.new⟩
    let go (n : Fin 7) (P : Number → Prop) (x : Number → Input' L kem) (z : Taken E L kem) :=
      takes F (l.falls n).toList z >>= round F y.2 q run x (univ.filter P).toList
    (∀ r r' w' u, let s : Scene (under F g) := ⟨y, q, now z w, u, run⟩
      Stand y C (D ∪ l.falls 0 ∪ l.falls 1) (n + 512) (fun i n c => cmd i n c ∨ i ∉ D ∧ n = run ∧ c = asked y.1.pk q) w' r'.2 →
      Grows w w' → (fun b => nonceIn (r.1 b)) = marked (In q) s.nonce → Linking g s (D ∪ l.falls 0 ∪ l.falls 1) w' r' →
      Plays g (k r r') w' P) →
    Plays g (go 0 (fun k => q.Old k ∨ q.New k) (fun _ => order y.1.pk q) z >>= fun r =>
      go 1 (fun k => q.Old k ∨ q.New k) (fun me => .inr (.inr (.greetings (fun k => nonceIn (r.1 k)) fun k => capsulesIn (r.1 k) me))) r.2 >>=
        k r) w P := by
  intro q _ next
  have inj : Injective q.seat := seat_inj h.admits.2.2.ne
  refine Plays.bind (plays_go (cmd' := fun i n c => cmd i n c ∨ i ∉ D ∧ n = run ∧ c = asked y.1.pk q) inj _ st (by omega) out
    (fun _ _ _ => free _) (fun _ _ _ => .inl) (fun _ _ _ e o => .inr ⟨fun m => o (mem_union_left _ m), rfl, (Sum.inl.inj e).symm⟩)
    (does_start h)) ?_
  rintro ⟨⟨y₁, z₁⟩, w₁⟩ ⟨st, r₁⟩
  choose! o said u e₁ using fun b m => (r₁.yes b m).imp fun o v => And.intro v.1 v.2.1
  have began (b) (n : In q b) (d : q.seat b ∉ D ∪ l.falls 0) : w₁.log.Started (q.seat b) run (asked y.1.pk q) :=
    (r₁.yes b n).elim fun _ v => ⟨_, _, (v.2.2 d).1⟩
  let s : Scene (under F g) := ⟨y, q, now z w, u, run⟩
  replace h : s.Ready := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
  have y₁' (b) (n : In s.q b) : y₁ b = some (.inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1))) :=
    (said b n).trans (congrArg some (e₁ b n).1)
  have nonces : (fun b => nonceIn (y₁ b)) = marked (In s.q) s.nonce := funext fun b => by
    by_cases n : In s.q b
    · rw [y₁' b n, marked_pos n]; rfl
    · rw [show y₁ b = none from r₁.no b n, marked_neg n]; rfl
  have caps (b) (n : In s.q b) : (fun c => capsulesIn (y₁ c) b) = marked (s.q.Keyed b) fun c => (s.sent c b).1 := funext fun c => by
    by_cases v : In s.q c
    · rw [y₁' c v]
      show marked (s.q.Keyed c) (fun b => (s.sent c b).1) b = _
      by_cases x : s.q.Keyed b c
      · rw [marked_pos (keyed_symm n x), marked_pos x]
      · rw [marked_neg (mt (keyed_symm v) x), marked_neg x]
    · rw [show y₁ c = none from r₁.no c v, marked_neg fun x : s.q.Keyed b c => v (x.2.symm.imp_left (·.1))]; rfl
  dsimp only at st ⊢
  -- round 2
  refine Plays.bind (plays_go (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.Old .joined s.rid fun _ => b)) ∧
      s.At z.2 b (.joined (s.role b) s.rid) (s.Linked b)) inj _ st (by omega) out (fun _ _ e => by cases e) (fun _ _ _ => id)
      (fun _ _ _ e => by cases e) fun b n => by
    rw [caps b n, nonces]
    exact does_msg (s := s) (e₁ b n).2 fun ρ l => Sure.mono (acts_join (put_run ..) on_marked (marked_pos n) l.2)
      fun z ⟨e, l', d⟩ => have k : s.Linked b z.2 := ⟨⟨l'.1.trans l.1.1, l'.2.1.trans l.1.2.1, l'.2.2.trans l.1.2.2⟩,
          fun c v => (d c v).trans (by rw [l.1.1]; rfl)⟩
        ⟨by rw [e, ← k.tags]; rfl, z.2, by rw [e, put_put]; rfl, k⟩) ?_
  rintro ⟨⟨y₂, z₂⟩, w₂⟩ ⟨st, r₂⟩
  have yes := r₂.yes
  dsimp only at st yes ⊢
  have y₂' (b) (n : In s.q b) := said_of (yes b n)
  refine next _ _ _ u st (r₁.grows.trans r₂.grows) nonces ⟨fun b n d => ?_, fun b n => ⟨(y₂' b n).1, (y₂' b n).2.1⟩, r₂.no,
    fun i n => (r₂.same i n).trans (r₁.same i n)⟩
  obtain ⟨_, _, e⟩ := began b n fun m => d (mem_union_left _ m)
  have t := (y₂' b n).2.2 d
  obtain ⟨ρ, e', -⟩ := (e₁ b n).2
  exact ⟨⟨_, _, r₂.grows.1 e⟩, ⟨_, _, nonces ▸ t.1⟩, _, t.2, (congrArg (·.1.runs s.run) e').trans (put_run ..)⟩
/-- Rounds 1 to 3, and then k. -/
theorem plays_rounds {run} (st : Stand y C D n cmd w z) (small : n ≤ 2 ^ 21)
    (h : (Scene.mk y ⟨old, name, l.signers, l.new⟩ (now z w) 0 run : Scene (under F g)).Ready)
    (out : ∀ b, In ⟨old, name, l.signers, l.new⟩ b → (Request.mk old name l.signers l.new).seat b ∉ C) (free : ∀ i c, ¬ cmd i run c)
    {k : _ → _ → Player F β} {P} : let q : Request L := ⟨old, name, l.signers, l.new⟩
    let go (n : Fin 7) (P : Number → Prop) (x : Number → Input' L kem) (z : Taken E L kem) :=
      takes F (l.falls n).toList z >>= round F y.2 q run x (univ.filter P).toList
    (∀ r r' w' u, let s : Scene (under F g) := ⟨y, q, now z w, u, run⟩
      Stand y C (D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2) (n + 768) (fun i n c => cmd i n c ∨ i ∉ D ∧ n = run ∧ c = asked y.1.pk q) w' r'.2 →
      Grows w w' → (fun b => nonceIn (r.1 b)) = marked (In q) s.nonce → Begun g s (D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2) w' r' →
      Plays g (k r r') w' P) →
    Plays g (go 0 (fun k => q.Old k ∨ q.New k) (fun _ => order y.1.pk q) z >>= fun r =>
      go 1 (fun k => q.Old k ∨ q.New k) (fun me => .inr (.inr (.greetings (fun k => nonceIn (r.1 k)) fun k => capsulesIn (r.1 k) me))) r.2 >>=
        fun r' => go 2 q.Old (fun me => .inr (.inr (.tags fun k => tagsIn (r'.1 k) me))) r'.2 >>= k r) w P := by
  intro q _ next
  have inj : Injective q.seat := seat_inj h.admits.2.2.ne
  refine plays_linking st small h out free ?_
  rintro r₁ ⟨y₂, z₂⟩ w₂ u s st grow nonces r₂
  replace h : s.Ready := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
  have y₂' := r₂.yes
  dsimp only at st y₂' ⊢
  refine Plays.bind (plays_go (Q := fun b z => z.1 = .inr (.points (fun i => if i ∈ low (L.t l.new) then none else
      (marked (·.val < L.n l.new) (s.stream b.party) i).map (s.dealt b.party (point i) + ·)) (s.tags b s.q.New .dealt s.rid fun _ => b)) ∧
      s.At z.2 b .idle (s.Linked b)) inj _ st (by omega) (fun b n => out b (.inl n)) (fun _ _ e => by cases e) (fun _ _ _ => id)
      (fun _ _ _ e => by cases e) fun b n => by
    rw [Scene.passed h (.inl n) n (fun _ => id) (fun c v => congrArg tagsIn (y₂' c v).1) r₂.no]
    refine does_gets (y₂' b (.inl n)).2 fun ρ k => ?_
    have := acts_deal (F := under F g) (g := oraOf g) (ek := y.2) (i := b.party) (ρ := ρ) (put_run (s.core b) s.run (.joined (s.role b) s.rid)) n.1
    rw [k.tags, k.tags] at this
    have str : marked (·.val < L.n l.new) (fun j => streamAt (under F g) ρ s.run b (newNo j) s.rid (j ∉ low (L.t l.new))) =
        marked (·.val < L.n l.new) (s.stream b.party) := funext fun j => by
      unfold marked
      split_ifs with v
      · beta_reduce
        rw [streamAt, k.2 _ ⟨fun e : newNo j = b => (new_high j).not_gt (e ▸ n.1), .inl (new_iff.2 v)⟩, Scene.stream, old_party n.1]
      · rfl
    have own : ((s.core b).put s.run (.joined (s.role b) s.rid)).held.elim 0 (·.secrets.share) = s.share b.party :=
      congrArg (fun i => shareOf (s.m i).1) (Prod.ext (if_pos n.1) rfl)
    have coin : (under F g).prf (coinAt ρ b.party b) (.draw b (u b) .blinds s.rid) = s.blinds b.party := by
      rw [k.1.coin, Scene.blinds, old_party n.1]
    dsimp only at this
    rw [own] at this
    unfold Scene.dealt
    exact coin ▸ str ▸ this) ?_
  rintro ⟨⟨y₃, z₃⟩, w₃⟩ ⟨st, r₃⟩
  have yes := r₃.yes
  dsimp only at st yes ⊢
  have y₃' (b) (n : s.q.Old b) := said_of (yes b n)
  refine next _ _ _ u st (grow.trans r₃.grows) nonces ⟨fun b n d => ?_, fun b n => ⟨(y₃' b n).1, (y₃' b n).2.1,
    fun d => ⟨_, _, _, ((y₃' b n).2.2 d).1⟩⟩, r₃.no, fun b n => r₃.same _ (fun _ o e => n.1.not_gt (inj (a₁ := b) e ▸ o.1)) ▸ (y₂' b (.inr n)).2,
    fun i n => (r₃.same i fun b m => n b (.inl m)).trans (r₂.rest i n)⟩
  obtain ⟨⟨_, _, a⟩, ⟨_, _, a'⟩, m, i, e⟩ := r₂.began b n fun m => d (mem_union_left _ m)
  exact ⟨⟨_, _, r₃.grows.1 a⟩, ⟨_, _, r₃.grows.1 a'⟩, m, r₃.grows.2 _ i, e⟩
theorem plays_moving (st : Stand y C D n cmd w z) (small : n ≤ 2 ^ 21)
    (h : (Scene.mk y ⟨old, name, l.signers, l.new⟩ (now z w) 0 (runTo l.new) : Scene (under F g)).Ready)
    (out : ∀ b, In ⟨old, name, l.signers, l.new⟩ b → (Request.mk old name l.signers l.new).seat b ∉ C) (free : ∀ i c, ¬ cmd i (runTo l.new) c) :
    let q : Request L := ⟨old, name, l.signers, l.new⟩; let D' := D ∪ univ.sup l.falls
    Plays g (moving F y old name l z) w fun r => Stand y C D' (n + 1792)
      (fun i n c => cmd i n c ∨ i ∉ D ∧ n = runTo l.new ∧ c = asked y.1.pk q) r.2 r.1.2 ∧ Grows w r.2 ∧
      ∃ u, let s : Scene (under F g) := ⟨y, q, now z w, u, runTo l.new⟩; r.1.1 = s.name (oraOf g) ∧ Ended g s D' r.2 r.1.2 := by
  intro q D'
  have inj : Injective q.seat := seat_inj h.admits.2.2.ne
  unfold moving
  refine plays_rounds st small h out free ?_
  rintro r₁ ⟨y₃, z₃⟩ w₃ u s st grow nonces r₃
  replace h : s.Ready := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
  have msg {P : Number → Prop} {x : Number → Msg kem.CT} {w : Conf F} {z : Taken E L kem} {D n Q cmd} (k : Fin 7) (st : Stand y C D n cmd w z)
      (small : n ≤ 2 ^ 29) (sub : ∀ b, P b → In s.q b) (spec) := plays_go (g := g) (P := P) (Q := Q) (run := s.run)
    (x := fun b => .inr (.inr (x b))) inj (l.falls k) st small (fun b n => out b (sub b n)) nofun (fun _ _ _ => id) nofun spec
  have y₃' := r₃.old
  dsimp only at st y₃' ⊢
  rw [nonces]
  have apart {a b} (n : s.q.New b) (o : s.q.Old a) : q.seat b ≠ q.seat a := fun e => n.1.not_gt (inj e ▸ o.1)
  -- round 4
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.bytes (s.bytes b.party)) ∧
      s.At z.2 b (.added (s.role b) s.rid (s.total (point b.party)) (s.bytes b.party)) (s.Linked b)) 3 st (by omega) (fun _ => .inr) fun b n => by
    have got : (fun j => pointsIn (y₃ (oldNo j)) b.party) = marked (fun j => j ∈ l.signers ∧ ¬ b.party ∈ low (L.t l.new))
        fun j => s.dealt j (point b.party) + s.stream j b.party := funext fun j => by
      by_cases v : j ∈ l.signers
      · rw [show y₃ _ = _ from (y₃' _ (old_iff.2 v)).1, party_old]
        by_cases x : b.party ∈ low (L.t l.new)
        · exact (if_pos x).trans (marked_neg fun e => e.2 x).symm
        · exact (if_neg x).trans (by rw [marked_pos n.2, marked_pos ⟨v, x⟩]; rfl)
      · rw [show y₃ _ = none from r₃.no _ (mt old_iff.1 v), marked_neg fun e => v e.1]; rfl
    rw [got, Scene.passed h (.inr n) n (fun _ => .inl) (fun c v => congrArg tagsIn (y₃' c v).1) r₃.no]
    refine does_gets (r₃.new b n) fun ρ k => ?_
    have := acts_add (F := under F g) (g := oraOf g) (ek := y.2) (i := b.party) (ρ := ρ) (put_run (s.core b) s.run (.joined (s.role b) s.rid)) n.1
      (x := marked (fun j => j ∈ l.signers ∧ ¬ b.party ∈ low (L.t l.new)) fun j => s.dealt j (point b.party) + s.stream j b.party) on_marked
    have coin : prfOf g (coinAt ρ b.party b) (.draw b (s.fresh b) .bytes s.rid) = s.bytes b.party := by
      rw [k.1.coin, Scene.bytes, new_party n.1]
    rw [k.tags] at this
    dsimp only [Scene.role] at this
    rw [coin, sum_congr rfl (g := fun j => s.dealt j (point b.party)) fun j v => ?_] at this
    · exact this
    have ne : oldNo j ≠ b := fun e => n.1.not_gt (e ▸ j.2)
    have str (d) : streamAt (under F g) ρ s.run b (oldNo j) s.rid (@decide (¬ b.party ∈ low (L.t s.q.new)) d) = s.stream j b.party := by
      rw [streamAt, k.2 _ ⟨ne, .inr ⟨old_iff.2 v, n.1⟩⟩, Scene.stream, new_party n.1, Scene.key_symm h (.inl (old_iff.2 v)) (.inr n) ne,
        min_comm, max_comm]; congr
    rw [str]
    by_cases x : b.party ∈ low (L.t l.new)
    · exact (if_pos x).trans ((curve_low _ _ x).trans (by rw [marked_pos n.2]; rfl)).symm
    · rw [marked_pos ⟨v, x⟩]; exact (if_neg x).trans (add_sub_cancel_right ..)) ?_
  rintro ⟨⟨y₄, z₄⟩, w₄⟩ ⟨st, r₄⟩
  have yes := r₄.yes
  dsimp only at st yes ⊢
  have y₄' (b) (n : s.q.New b) := said_of (yes b n)
  have listed {γ : Type} {y : Number → Said kem.CT} {f : Said kem.CT → Option γ} {v : Party → γ} (none' : f none = none)
      (yes : ∀ b, s.q.New b → f (y b) = some (v b.party)) (no : ∀ b, ¬ s.q.New b → y b = none) :
      (fun i => f (y (newNo i))) = marked (·.val < L.n l.new) v := funext fun i => by
    by_cases x : i.val < L.n l.new
    · rw [yes _ (new_iff.2 x), party_new, marked_pos x]
    · rw [no _ (mt new_iff.1 x), none', marked_neg x]
  rw [listed (f := bytesIn) rfl (fun b n => congrArg bytesIn (y₄' b n).1) r₄.no]
  -- round 5
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.New .weights s.view fun _ => b)) ∧
      s.At z.2 b (.weighed (s.role b) s.rid s.view (s.total (point b.party)) (s.weights (oraOf g))) (s.Linked b))
      4 st (by omega) (fun _ => .inr) fun b n => does_gets (y₄' b n).2.1 fun ρ l =>
        l.tags .. ▸ acts_weigh (put_run ..) on_marked (marked_pos n.2)) ?_
  rintro ⟨⟨y₅, z₅⟩, w₅⟩ ⟨st, r₅⟩
  have yes := r₅.yes
  dsimp only at st yes ⊢
  have y₅' (b) (n : s.q.New b) := said_of (yes b n)
  -- round 6
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.list (s.list (oraOf g) (point b.party))) ∧ s.At z.2 b
      (.listed (s.role b) s.rid s.view (s.total (point b.party)).1 (s.list (oraOf g) (point b.party))) (s.Linked b))
      5 st (by omega) (fun _ => .inr) fun b n => by
    rw [Scene.passed h (.inr n) n (fun _ => .inr) (fun c v => congrArg tagsIn (y₅' c v).1) r₅.no]
    refine does_gets (y₅' b n).2.1 fun ρ l => ?_
    rw [Scene.list, ← h.table b (.inr n)]
    exact l.tags .. ▸ acts_list (put_run ..)) ?_
  rintro ⟨⟨y₆, z₆⟩, w₆⟩ ⟨st, r₆⟩
  have yes := r₆.yes
  dsimp only at st yes ⊢
  have y₆' (b) (n : s.q.New b) := said_of (yes b n)
  rw [listed (f := listIn) (v := fun i => s.list (oraOf g) (point i)) rfl (fun b n => congrArg listIn (y₆' b n).1) r₆.no]
  -- round 7
  refine Plays.bind (msg (Q := fun b z => (∃ t, z.1 = .inr (.stored t)) ∧ z.2.1 = { (s.core b).put s.run .idle with
      held := some ⟨⟨b.party, L.t l.new, L.n l.new, y.1, s.name (oraOf g), (s.total (point b.party)).1, 0⟩, fun _ => .idle, fun _ => none⟩ } ∧
      z.2.2.dk = (s.ring b).dk ∧ z.2.2.hk = (s.ring b).hk ∧ ∀ j : Party, j ≠ b.party → j.val < L.n l.new →
        z.2.2.held j = prfOf g (s.key b (newNo j)) (.stored s.rid (min b.party j) (max b.party j)))
      6 st (by omega) (fun _ => .inr) fun b n => does_msg (y₆' b n).2.1 fun ρ k => by
    refine Sure.mono (acts_keep (put_run ..) ⟨on_marked, marked_pos n.2, Scene.passes h _, Option.isNone_iff_eq_none.2 (h.new b n)⟩)
      fun z v => ⟨v.1.imp fun _ => congrArg _, ?_, v.2.2.1.trans k.1.1, v.2.2.2.1.trans k.1.2.1, fun j ne lt => ?_⟩
    · rw [v.2.1, put_put, show ((s.core b).put s.run _).table = y.1 from h.table b (.inr n)]; rfl
    · rw [v.2.2.2.2 j ne, k.2 _ ⟨fun e => ne (by rw [← e, party_new]), .inl (new_iff.2 lt)⟩]) ?_
  rintro ⟨⟨y₇, z₇⟩, w₇⟩ ⟨st, r₇⟩
  have all : D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2 ∪ l.falls 3 ∪ l.falls 4 ∪ l.falls 5 ∪ l.falls 6 = D' := by
    ext i; simp [D', Fin.exists_fin_succ, or_assoc]
  have g₆ := r₆.grows.trans r₇.grows; have g₃ := r₄.grows.trans (r₅.grows.trans g₆)
  have still (i) (n : ∀ b, s.q.New b → i ≠ q.seat b) : now z₇ w₇ i = now z₃ w₃ i :=
    (r₇.same i n).trans ((r₆.same i n).trans ((r₅.same i n).trans (r₄.same i n)))
  have early {i} (d : i ∉ D') : i ∉ D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2 := fun m => d (all ▸ by simp only [mem_union] at m ⊢; simp only [m, true_or])
  refine ⟨all ▸ st, grow.trans g₃, u, rfl, fun b n d => ?_, fun b n => ⟨?_, fun d => ?_⟩, fun b n => ?_,
    fun i n => (still i fun b m => n b (.inr m)).trans (r₃.rest i n)⟩
  · obtain ⟨⟨_, _, a⟩, ⟨_, _, a'⟩, m, i, e⟩ := r₃.began b n (early d)
    exact ⟨⟨_, _, g₃.1 a⟩, ⟨_, _, g₃.1 a'⟩, m, g₃.2 _ i, e⟩
  · obtain ⟨ρ, e, k⟩ := (y₃' b n).2.1
    exact ⟨ρ, (still _ fun _ m => (apart m n).symm).trans e, k.1⟩
  · exact ((y₃' b n).2.2 (early d)).imp fun _ => .imp fun _ => .imp fun _ m => g₃.1 m
  · obtain ⟨o, -, ⟨⟨t, rfl⟩, v⟩, took⟩ := r₇.yes b n
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, fun d => ?_⟩
    rw [← all] at d
    obtain ⟨ρ, e, -⟩ := (y₆' b n).2.1
    obtain ⟨ρ', e', -⟩ := (y₄' b n).2.1
    have noted := (took d).1
    rw [show (now z₆ w₆ (q.seat b)).1.table = y.1 from (congrArg (·.1.table) e).trans (h.table b (.inr n))] at noted
    simp only [mem_union, not_or] at d
    exact ⟨⟨_, _, _, noted, .head _⟩, _, (((y₅' b n).2.2 (by simp [d])).grows g₆).2, (congrArg (·.1.runs s.run) e').trans (put_run ..)⟩
end Graupel.Reshare.Moves.Control
