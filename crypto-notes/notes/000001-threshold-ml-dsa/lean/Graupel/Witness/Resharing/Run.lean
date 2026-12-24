import Graupel.Witness.Resharing.Game
/-! # Graupel across resharing: an honest run, a changed list, and the forger -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans} {β : Type}

/-! ## Numbers -/
theorem party_old (j : Party) : (oldNo j).party = j := Fin.ext (Nat.mod_eq_of_lt j.2)
theorem party_new (i : Party) : (newNo i).party = i := Fin.ext (by simp [newNo, Number.party])
theorem old_party {k : Number} (h : k.val < 128) : oldNo k.party = k := Fin.ext (Nat.mod_eq_of_lt h)
theorem new_party {k : Number} (h : 128 ≤ k.val) : newNo k.party = k := Fin.ext (by simp [newNo, Number.party]; omega)
theorem new_high (i : Party) : 128 ≤ (newNo i).val := Nat.le_add_right ..
section
variable {q : Request L}
theorem seat_inj (h : q.old ≠ q.new) : Injective q.seat := fun a b e => by
  have p : a.val % 128 = b.val % 128 := congrArg (·.2.val) e
  have r := congrArg (·.1) e
  simp only [Request.seat] at r
  split_ifs at r <;> first | exact Fin.ext (by omega) | exact (h r).elim | exact (h r.symm).elim
theorem seat_old (j : Party) : q.seat (oldNo j) = (q.old, j) := Prod.ext (if_pos j.2) (party_old j)
theorem seat_new (i : Party) : q.seat (newNo i) = (q.new, i) := Prod.ext (if_neg (new_high i).not_gt) (party_new i)
theorem old_iff {j : Party} : q.Old (oldNo j) ↔ j ∈ q.signers := by simp [Request.Old, party_old, show (oldNo j).val < 128 from j.2]
theorem new_iff {i : Party} : q.New (newNo i) ↔ i.val < L.n q.new := by simp [Request.New, party_new, new_high]
abbrev In (q : Request L) (k : Number) : Prop := q.Old k ∨ q.New k
theorem keyed_symm {a b : Number} (h : In q a) (k : q.Keyed a b) : q.Keyed b a :=
  ⟨k.1.symm, h.symm.imp_right fun o => ⟨o, k.2.elim (·.1) fun u => by have := o.1; omega⟩⟩

/-! ## One round -/
theorem round_all {pub n cmd cmd'} {x : Number → Given' L kem} {P : Number → Prop} {w : Conf F} (inj : Injective q.seat)
    (h : Shape pub C n cmd w.log) (small : n ≤ 2 ^ 20) (good : ∀ k, P k → q.seat k ∉ C)
    (fresh : ∀ k, (x k).isLeft → ∀ c, ¬ cmd c) (more : ∀ c, cmd c → cmd' c) (u : ∀ k c, x k = .inl c → cmd' c)
    (no : ∀ k r, x k ≠ .inl (.sign r)) {Q : Number → _ → Prop} (spec : ∀ k, P k → Does g (w.state (q.seat k)) (x k) (Q k)) :
    Plays g (round F q x (univ.filter P).toList) w fun r => Shape pub C (n + 256) cmd' r.2.log ∧
      (∀ k, P k → ∃ o, r.1 k = some o ∧ Q k (o, r.2.state (q.seat k)) ∧
        .step (q.seat k) 0 (x k) o (notes (Core.table (w.state (q.seat k)).1).pk o) ∈ r.2.log.events) ∧
      (∀ k, ¬ P k → r.1 k = none ∧ r.2.state (q.seat k) = w.state (q.seat k)) ∧ w.log.events ⊆ r.2.log.events := by
  have len : (univ.filter P).toList.length ≤ 256 := by simpa using card_le_univ (univ.filter P)
  have mem {k} : k ∈ (univ.filter P).toList ↔ P k := by simp
  refine Sure.mono (Sure.and (round_shape _ (h.more le_rfl more) u)
    (round_steps inj _ (nodup_toList _) (fun k m c => good k (mem.1 m) ((h.corrupt _).1 c))
      (fun k _ l c s => fresh k l c (h.started _ _ _ s)) no (by have := h.short; omega) fun k m => spec k (mem.1 m))) ?_
  rintro r ⟨a, b, c, d⟩
  exact ⟨a.more (by omega) fun _ => id, fun k m => b k (mem.2 m), fun k m => c k (mt mem.1 m), d⟩
end

/-! ## The values of an honest run -/
/-- The set-up, the request, and the strings of the runs. -/
structure Scene (F : Prims E L kem.CT) where
  (k : Rings L kem) (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) (S : Finset Party) (r : L.Place) (fresh : Number → Seed)
namespace Scene
variable (s : Scene F)
def q : Request L := request F s.κ.table s.S s.r
def role (a : Number) : Role L := ⟨s.q, a, s.fresh a⟩
def ring (a : Number) : Ring kem := s.k.2 (s.q.seat a)
def core (a : Number) : Core E L := cores F s.k.1 s.κ.table (shares s.κ s.a) (s.q.seat a)
def tid : Digest := F.hash (.inr (s.q.task fun r => F.hash (.inr (roster s.k.1 r))))
def nonce (a : Number) : Digest := F.prf (coinAt (s.ring a) a.party a) (.draw a (s.fresh a) .nonce s.tid)
def sent (a k : Number) : kem.CT × Key := capsule F s.k.1 (s.ring a) a.party (s.role a) s.tid k
def rid : Digest := F.hash (.inr (.run s.tid (marked (In s.q) s.nonce)))
def key (a k : Number) : Key := pairKey F (s.ring a).dk a k s.tid (s.sent a k) (s.sent k a).1
def both (a k : Number) : Key := if s.q.Keyed a k then s.key a k else (s.ring a).held k.party
def Linked (a : Number) (ρ : Ring kem) : Prop := Lasts (s.ring a) ρ ∧ ∀ k, s.q.Keyed a k → ρ.made 0 k = s.key a k
/-- The participant a is at the stage x of run 0, with a store that meets R. -/
def At (m : (scheme F).State) (a : Number) (x : Stage L) (R : Ring kem → Prop) : Prop :=
  ∃ ρ, m = ((s.core a).put 0 x, ρ, s.k.1) ∧ R ρ
def tags (a : Number) (P : Number → Prop) (name : TagName) (view : Digest) (sender : Number → Number) : Number → Option Key :=
  marked (fun k => P k ∧ k ≠ a) fun k => F.prf (s.both a k) (.tag ((s.role a).tagIn s.rid name view k (sender k)))
def stream (j i : Party) : Point :=
  F.prf (s.key (oldNo j) (newNo i)) (.point s.rid (min (oldNo j) (newNo i)) (max (oldNo j) (newNo i)) (i ∉ low (L.t s.r)))
def blinds (j : Party) : Fin 40 → BlindBytes :=
  F.prf (coinAt (s.ring (oldNo j)) j (oldNo j)) (.draw (oldNo j) (s.fresh (oldNo j)) .blinds s.rid)
def dealt (j : Party) : ZQ → Point := curve (L.t s.r) (lagrange s.S j • shares s.κ s.a j, fun l => blind (s.blinds j l))
  fun i => (marked (·.val < L.n s.r) (s.stream j) i).getD 0
/-- The polynomial of the new shares and blinds. -/
def total (a : ZQ) : Point := ∑ j ∈ s.S, s.dealt j a
def bytes (i : Party) : Digest :=
  F.prf (coinAt (s.ring (newNo i)) i (newNo i)) (.draw (newNo i) (s.fresh (newNo i)) .bytes s.rid)
def view : Digest := F.hash (.inr (.view s.rid (marked (·.val < L.n s.r) s.bytes)))
def weights (g : (z : Oracles) → z.Ans) : Weights := fun l k => (g (.inr (s.rid, marked (·.val < L.n s.r) s.bytes)) l k).val - 128
def list (g : (z : Oracles) → z.Ans) (a : ZQ) : Values := listOf s.κ.table (s.weights g) (s.total a)
def name (l : ByParty Values) : Digest :=
  F.hash (.inr (.group s.κ.table.toPublished (L.t s.r) (L.n s.r) (F.hash (.inr (.handle s.view l)))))
variable {s} {a b : Number} {ρ : Ring kem}
theorem key_symm (m : Matched s.k) (ne : a ≠ b) : s.key a b = s.key b a := by
  have open' (a b) : kem.decaps (s.ring a).dk (s.sent b a).1 = (s.sent b a).2 := m.1 ..
  simp only [key, pairKey, open']
  have swap (x y : kem.CT) : (if b < a then x else y) = if a < b then y else x := by
    rcases lt_or_gt_of_ne ne with h | h <;> simp [h, not_lt_of_gt h]
  rw [swap, swap]
  exact funext fun _ => Fin.xor_comm ..
theorem both_symm (m : Matched s.k) (ha : In s.q a) (hb : In s.q b) (ne : a ≠ b) : s.both a b = s.both b a := by
  unfold both
  by_cases k : s.q.Keyed a b
  · rw [if_pos k, if_pos (keyed_symm ha k), key_symm m ne]
  have k' := mt (keyed_symm hb) k
  have low {a b} (hb : In s.q b) (ne : a ≠ b) (k : ¬ s.q.Keyed a b) : s.ring b = s.k.2 (0, b.party) :=
    congrArg s.k.2 (Prod.ext (if_pos (hb.resolve_right fun n => k ⟨ne.symm, .inl n⟩).1) rfl)
  rw [if_neg k, if_neg k', low hb ne k, low ha ne.symm k', m.2]
theorem Linked.tags (h : s.Linked a ρ) (P name view sender) :
    tagsAt F ρ 0 (s.role a) P s.rid name view sender = s.tags a P name view sender := by
  refine congrArg (marked _) (funext fun k => congrArg (F.prf · _) ?_)
  unfold Role.ref both
  split_ifs with m m' m'
  exacts [h.2 k m, (m' m).elim, (m m').elim, congrFun h.1.2.2 _]
/-- The coordinator passes to b the tags that the senders made for it. -/
theorem passed (m : Matched s.k) {P P' : Number → Prop} {y : Number → Said kem.CT} {name view} (hb : In s.q b) (p : P' b)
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
theorem relayed (m : Matched s.k) {P P' : Number → Prop} {y : Number → Said kem.CT} {name view} (hb : In s.q b) (p : P' b)
    (sub : ∀ k, P k → In s.q k) (yes : ∀ k, P k → y k = some (.inr (.tags (s.tags k P' name view fun _ => k))))
    (no : ∀ k, ¬ P k → y k = none) : (fun k => tagsIn (y k) b) = s.tags b P name view id :=
  passed m hb p sub (fun k u => congrArg tagsIn (yes k u)) no
theorem does_msg {m : (scheme F).State} {x y R} {Q : _ → Prop} (h : s.At m a x R) (step : ∀ ρ, R ρ →
    Acts F g s.k.1 a.party (advance ((s.core a).put 0 x) 0 y) ρ fun z => Q (.inr z.1.1, z.1.2, z.2, s.k.1)) :
    Does g m (.inr (.inr y)) Q := by
  obtain ⟨ρ, rfl, r⟩ := h
  exact Acts.next (step ρ r) fun _ u => u
theorem put_put (c : Core E L) (x y) : (c.put 0 x).put 0 y = c.put 0 y := by simp [Core.put]
theorem put_run (c : Core E L) (x) : (c.put 0 x).runs 0 = x := by simp [Core.put]
theorem does_gets {m : (scheme F).State} {x x' y R o} (h : s.At m a x R) (step : ∀ ρ, R ρ →
    Gets F g s.k.1 a.party (advance ((s.core a).put 0 x) 0 y) ρ (o, ((s.core a).put 0 x).put 0 x')) :
    Does g m (.inr (.inr y)) fun z => z.1 = .inr o ∧ s.At z.2 a x' R :=
  does_msg h fun ρ r => Sure.mono (step ρ r) (by rintro _ rfl; exact ⟨rfl, ρ, by rw [put_put], r⟩)
end Scene

/-! ## The run -/
/-- The hypotheses on the move. -/
structure Fair (C : Finset (Seat L)) (S : Finset Party) (r : L.Place) : Prop where
  (fits : Fits C) (later : 0 < r) (many : L.t 0 ≤ #S) (old : ∀ j ∈ S, j.val < L.n 0 ∧ (0, j) ∉ C)
  (new : ∀ i : Party, i.val < L.n r → (r, i) ∉ C)
variable (F) in
def order (table : Table) (S : Finset Party) (r : L.Place) : Command (types L kem.EK) :=
  .reshare ⟨table.pk, committee 0⟩ (committee r) (.inr (S, first F table))
variable {k : Rings L kem} {κ : Keys} {a : Fin (L.t 0 - 1) → RQ} {S : Finset Party} {r : L.Place}
theorem Fair.pos (h : Fair C S r) (p : ℕ) : 0 < L.t p := (h.fits.2 p).1
theorem Fair.good (h : Fair C S r) {q : Request L} (e : q.old = 0 ∧ q.signers = S ∧ q.new = r) (k) (m : In q k) : q.seat k ∉ C := by
  rcases m with m | m
  · rw [← old_party m.1, seat_old, e.1]; exact (h.old _ (e.2.1 ▸ m.2)).2
  · rw [← new_party m.1, seat_new, e.2.2]; exact h.new _ (e.2.2 ▸ m.2)
theorem Scene.total_low (s : Scene F) (h : Fair C s.S s.r) : Low (L.t s.r) s.total := low_sum fun _ _ => low_curve (h.pos _) _ _
theorem Scene.secret (s : Scene F) (h : Fair C s.S s.r) : ∑ j ∈ s.S, lagrange s.S j • shares s.κ s.a j = ringElement s.κ.ok := by
  exact (low_dealt (h.pos 0) (ringElement s.κ.ok) s.a s.S h.many 0).trans
    (add_eq_left.2 (sum_eq_zero fun _ _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ (s.a _)))
theorem Scene.total_zero (s : Scene F) (h : Fair C s.S s.r) :
    s.total 0 = (ringElement s.κ.ok, ∑ j ∈ s.S, fun l => (blind (s.blinds j l) : ZQ)) := by
  simp only [total, dealt, curve_zero, ← s.secret h]
  exact Prod.ext Prod.fst_sum Prod.snd_sum
theorem does_start (h : Fair C S r) (b : Number) (m : In (request F κ.table S r) b) :
    Does g ((start F C k κ a).state ((request F κ.table S r).seat b)) (.inl (order F κ.table S r)) fun z => ∃ u,
      let s : Scene F := ⟨k, κ, a, S, r, fun _ => u⟩
      z.1 = .inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1)) ∧
      s.At z.2 b (.greeted (s.role b) s.tid (s.nonce b)) fun ρ => Lasts (s.ring b) ρ ∧
        ∀ c, s.q.Keyed b c → ρ.sent 0 c = some (s.sent b c) := by
  let q := request F κ.table S r
  let c := cores (E := E) F k.1 κ.table (shares κ a) (q.seat b)
  have act : action (CT := kem.CT) c (.inl (order F κ.table S r)) = some (.start q) := by
    have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
    simp only [action, order, z]
    exact if_pos ⟨rfl, trivial⟩
  have role : c.role q = some b := by
    rcases m with m | m
    · have e : q.seat b = (0, b.party) := Prod.ext (if_pos m.1) rfl
      exact (if_pos ⟨congrArg (·.1) e, m.2, by simp only [c, cores, e, if_true]; rfl⟩).trans (congrArg some (old_party m.1))
    · have e : q.seat b = (r, b.party) := Prod.ext (if_neg m.1.not_gt) rfl
      have ne : (q.seat b).1 ≠ 0 := e ▸ h.later.ne'
      exact (if_neg fun u => ne u.1).trans ((if_pos ⟨congrArg (·.1) e, m.2, by simp only [c, cores, if_neg ne]; rfl⟩).trans
        (congrArg some (new_party m.1)))
  show Acts F g k.1 b.party (c.step 0 _) _ _
  simp only [Core.step, act]
  rw [if_pos ⟨fun j m => (h.old j m).1, h.many, h.later⟩, role]
  exact Acts.next (acts_greet q b) fun y ⟨u, e, l⟩ =>
    ⟨u, congrArg Sum.inr (congrArg Prod.fst e), y.2, congrArg (·, y.2, k.1) (congrArg Prod.snd e), l⟩
variable (g) in
/-- The state after the run: the order went to the participants, the old signers keep their shares, and a new party
stores its share if its list stands and the lists pass. -/
structure Ended (s : Scene F) (change : Party → Values) (w : Conf F) : Prop where
  started : ∀ b, In s.q b → w.log.Started (s.q.seat b) 0 (order F s.κ.table s.S s.r)
  old : ∀ j : Party, share F w (0, j) = some (shares s.κ s.a j)
  out : ∀ i : Party, L.n s.r ≤ i.val → share F w (s.r, i) = none
  new : ∀ i : Party, i.val < L.n s.r → let l := marked (·.val < L.n s.r) fun j => s.list g (point j) + change j
    if l i = some (s.list g (point i)) ∧ Passes (L.t s.r) (L.n s.r) fun j => (l j).getD 0 then
      w.log.Noted (s.r, i) 0 (.key s.κ.table.pk) ∧ share F w (s.r, i) = some (s.total (point i)).1 ∧
        (Core.held (w.state (s.r, i)).1).map (·.secrets.handle) = some (s.name l) else share F w (s.r, i) = none
theorem said_of {y : Option β} {o' : β} {A : Prop} {X : β → Prop} (h : ∃ o, y = some o ∧ (o = o' ∧ A) ∧ X o) : y = some o' ∧ A :=
  h.elim fun _ v => ⟨v.2.1.1 ▸ v.1, v.2.1.2⟩
theorem plays_moving (h : Fair C S r) (m : Matched k) (change) : Plays g (moving F κ.table S r change) (start F C k κ a) fun y =>
    Shape (κ.table, k.1) C 1792 (· = order F κ.table S r) y.2.log ∧ ∃ u, Ended g ⟨k, κ, a, S, r, u⟩ change y.2 := by
  have inj : Injective (request F κ.table S r).seat := seat_inj h.later.ne
  have good := h.good (q := request F κ.table S r) ⟨rfl, rfl, rfl⟩
  unfold moving
  refine Plays.bind (round_all (cmd' := (· = order F κ.table S r)) inj (shape_start k κ a) (by omega) good (fun _ _ _ => id) nofun
    (fun _ _ e => (Sum.inl.inj e).symm) nofun (does_start h)) ?_
  rintro ⟨y, w₁⟩ ⟨sh, yes, no₁, -⟩
  dsimp only at sh no₁
  choose! o said u e₁ using fun b m => (yes b m).imp fun o v => And.intro v.1 v.2.1
  have began (b) (n : In (request F κ.table S r) b) : w₁.log.Started _ 0 _ := (yes b n).elim fun _ v => ⟨_, _, v.2.2⟩
  clear yes
  let s : Scene F := ⟨k, κ, a, S, r, u⟩
  have msg {P : Number → Prop} {x : Number → Msg kem.CT} {w : Conf F} {n Q}
      (sh : Shape (κ.table, k.1) C n (· = order F κ.table S r) w.log)
      (small : n ≤ 2 ^ 20) (sub : ∀ b, P b → In s.q b) (spec) := round_all (g := g) (P := P) (Q := Q)
    (x := fun b => .inr (.inr (x b))) inj sh small (fun b n => good b (sub b n)) nofun (fun _ => id) nofun nofun spec
  have y₁ (b) (n : In s.q b) : y b = some (.inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1))) :=
    (said b n).trans (congrArg some (e₁ b n).1)
  have nonces : (fun b => nonceIn (y b)) = marked (In s.q) s.nonce := funext fun b => by
    by_cases n : In s.q b
    · rw [y₁ b n, marked_pos n]; rfl
    · rw [(no₁ b n).1, marked_neg n]; rfl
  have caps (b) (n : In s.q b) : (fun c => capsulesIn (y c) b) = marked (s.q.Keyed b) fun c => (s.sent c b).1 := funext fun c => by
    by_cases v : In s.q c
    · rw [y₁ c v]
      show marked (s.q.Keyed c) (fun b => (s.sent c b).1) b = _
      by_cases x : s.q.Keyed b c
      · rw [marked_pos (keyed_symm n x), marked_pos x]
      · rw [marked_neg (mt (keyed_symm v) x), marked_neg x]
    · rw [(no₁ c v).1, marked_neg fun x : s.q.Keyed b c => v (x.2.symm.imp_left (·.1))]; rfl
  dsimp only
  rw [nonces]
  -- round 2
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.Old .joined s.rid fun _ => b)) ∧
      s.At z.2 b (.joined (s.role b) s.rid) (s.Linked b)) sh (by omega) (fun _ => id) fun b n => by
    rw [caps b n]
    exact Scene.does_msg (s := s) (e₁ b n).2 fun ρ l => Sure.mono (acts_join (Scene.put_run ..) on_marked (marked_pos n) l.2)
      fun z ⟨e, l', d⟩ => have k : s.Linked b z.2 := ⟨⟨l'.1.trans l.1.1, l'.2.1.trans l.1.2.1, l'.2.2.trans l.1.2.2⟩,
          fun c v => (d c v).trans (by rw [l.1.1]; rfl)⟩
        ⟨by rw [e, ← k.tags]; rfl, z.2, by rw [e, Scene.put_put]; rfl, k⟩) ?_
  rintro ⟨y, w₂⟩ ⟨sh, yes₂, no₂, sub₂⟩
  dsimp only at sh yes₂ no₂ sub₂ ⊢
  have y₂ (b) (n : In s.q b) := said_of (yes₂ b n)
  -- round 3
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.points (fun i => if i ∈ low (L.t r) then none else
      (marked (·.val < L.n r) (s.stream b.party) i).map (s.dealt b.party (point i) + ·)) (s.tags b s.q.New .dealt s.rid fun _ => b)) ∧
      s.At z.2 b .idle (s.Linked b))
      sh (by omega) (fun _ => .inl) fun b n => by
    rw [Scene.relayed (s := s) m (.inl n) n (fun _ => id) (fun c v => (y₂ c v).1) fun c v => (no₂ c v).1]
    refine Scene.does_gets (y₂ b (.inl n)).2 fun ρ l => ?_
    have := acts_deal (F := F) (g := g) (ek := k.1) (i := b.party) (ρ := ρ) (Scene.put_run (s.core b) (.joined (s.role b) s.rid)) n.1
    rw [l.tags, l.tags] at this
    have str : marked (·.val < L.n r) (fun j => streamAt F ρ 0 b (newNo j) s.rid (j ∉ low (L.t r))) =
        marked (·.val < L.n r) (s.stream b.party) := funext fun j => by
      unfold marked
      split_ifs with v
      · beta_reduce
        rw [streamAt, l.2 _ ⟨fun e : newNo j = b => (new_high j).not_gt (e ▸ n.1), .inl (new_iff.2 v)⟩, Scene.stream, old_party n.1]
      · rfl
    have own : ((s.core b).put 0 (.joined (s.role b) s.rid)).held.elim 0 (·.secrets.share) = shares κ a b.party := by
      show (if (s.q.seat b).1 = 0 then _ else _ : Option (State E)).elim _ _ = _
      rw [if_pos (show (s.q.seat b).1 = 0 from if_pos n.1)]; rfl
    have coin : F.prf (coinAt ρ b.party b) (.draw b (u b) .blinds s.rid) = s.blinds b.party := by
      rw [l.1.coin, Scene.blinds, old_party n.1]
    dsimp only at this
    rw [own] at this
    unfold Scene.dealt
    exact coin ▸ str ▸ this) ?_
  rintro ⟨y, w₃⟩ ⟨sh, yes₃, no₃, sub₃⟩
  dsimp only at sh yes₃ no₃ sub₃ ⊢
  have y₃ (b) (n : s.q.Old b) := said_of (yes₃ b n)
  have apart {b} (n : s.q.New b) : ¬ s.q.Old b := fun v => n.1.not_gt v.1
  -- round 4
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.bytes (s.bytes b.party)) ∧
      s.At z.2 b (.added (s.role b) s.rid (s.total (point b.party)) (s.bytes b.party)) (s.Linked b))
      sh (by omega) (fun _ => .inr) fun b n => by
    have got : (fun j => pointsIn (y (oldNo j)) b.party) = marked (fun j => j ∈ S ∧ ¬ b.party ∈ low (L.t r))
        fun j => s.dealt j (point b.party) + s.stream j b.party := funext fun j => by
      by_cases v : j ∈ S
      · rw [(y₃ _ (old_iff.2 v)).1, party_old]
        by_cases x : b.party ∈ low (L.t r)
        · exact (if_pos x).trans (marked_neg fun e => e.2 x).symm
        · exact (if_neg x).trans (by rw [marked_pos n.2, marked_pos ⟨v, x⟩]; rfl)
      · rw [(no₃ _ (mt old_iff.1 v)).1, marked_neg fun e => v e.1]; rfl
    rw [got, Scene.passed (s := s) m (.inr n) n (fun _ => .inl) (fun c v => congrArg tagsIn (y₃ c v).1) fun c v => (no₃ c v).1]
    refine Scene.does_gets ((no₃ b (apart n)).2 ▸ (y₂ b (.inr n)).2) fun ρ l => ?_
    have := acts_add (F := F) (g := g) (ek := k.1) (i := b.party) (ρ := ρ) (Scene.put_run (s.core b) (.joined (s.role b) s.rid)) n.1
      (x := marked (fun j => j ∈ S ∧ ¬ b.party ∈ low (L.t r)) fun j => s.dealt j (point b.party) + s.stream j b.party) on_marked
    have coin : F.prf (coinAt ρ b.party b) (.draw b (u b) .bytes s.rid) = s.bytes b.party := by
      rw [l.1.coin, Scene.bytes, new_party n.1]
    rw [l.tags] at this
    dsimp only [Scene.role] at this
    rw [coin, sum_congr rfl (g := fun j => s.dealt j (point b.party)) fun j v => ?_] at this
    · exact this
    have ne : oldNo j ≠ b := fun e => n.1.not_gt (e ▸ j.2)
    have str (d) : streamAt F ρ 0 b (oldNo j) s.rid (@decide (¬ b.party ∈ low (L.t s.q.new)) d) = s.stream j b.party := by
      rw [streamAt, l.2 _ ⟨ne, .inr ⟨old_iff.2 v, n.1⟩⟩, Scene.stream, new_party n.1, Scene.key_symm m ne, min_comm, max_comm]; congr
    rw [str]
    by_cases x : b.party ∈ low (L.t r)
    · exact (if_pos x).trans ((curve_low _ _ x).trans (by rw [marked_pos n.2]; rfl)).symm
    · rw [marked_pos ⟨v, x⟩]; exact (if_neg x).trans (add_sub_cancel_right ..)) ?_
  rintro ⟨y, w₄⟩ ⟨sh, yes₄, no₄, sub₄⟩
  dsimp only at sh yes₄ no₄ sub₄ ⊢
  have y₄ (b) (n : s.q.New b) := said_of (yes₄ b n)
  have listed {γ : Type} {y : Number → Said kem.CT} {f : Said kem.CT → Option γ} {v : Party → γ} (none' : f none = none)
      (yes : ∀ b, s.q.New b → f (y b) = some (v b.party)) (no : ∀ b, ¬ s.q.New b → y b = none) :
      (fun i => f (y (newNo i))) = marked (·.val < L.n r) v := funext fun i => by
    by_cases x : i.val < L.n r
    · rw [yes _ (new_iff.2 x), party_new, marked_pos x]
    · rw [no _ (mt new_iff.1 x), none', marked_neg x]
  rw [listed (f := bytesIn) rfl (fun b n => congrArg bytesIn (y₄ b n).1) fun b n => (no₄ b n).1]
  -- round 5
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.New .weights s.view fun _ => b)) ∧
      s.At z.2 b (.weighed (s.role b) s.rid s.view (s.total (point b.party)) (s.weights g)) (s.Linked b))
      sh (by omega) (fun _ => .inr) fun b n => Scene.does_gets (y₄ b n).2 fun ρ l =>
        l.tags .. ▸ acts_weigh (Scene.put_run ..) on_marked (marked_pos n.2)) ?_
  rintro ⟨y, w₅⟩ ⟨sh, yes₅, no₅, sub₅⟩
  dsimp only at sh yes₅ no₅ sub₅ ⊢
  have y₅ (b) (n : s.q.New b) := said_of (yes₅ b n)
  -- round 6
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.list (s.list g (point b.party))) ∧
      s.At z.2 b (.listed (s.role b) s.rid s.view (s.total (point b.party)).1 (s.list g (point b.party))) (s.Linked b))
      sh (by omega) (fun _ => .inr) fun b n => by
    rw [Scene.relayed (s := s) m (.inr n) n (fun _ => .inr) (fun c v => (y₅ c v).1) fun c v => (no₅ c v).1]
    exact Scene.does_gets (y₅ b n).2 fun ρ l => l.tags .. ▸ acts_list (Scene.put_run ..)) ?_
  rintro ⟨y, w₆⟩ ⟨sh, yes₆, no₆, sub₆⟩
  dsimp only at sh yes₆ no₆ sub₆ ⊢
  have y₆ (b) (n : s.q.New b) := said_of (yes₆ b n)
  have bare (i : Party) : (s.core (newNo i)).held = none := if_neg (by rw [seat_new]; exact h.later.ne')
  rw [show (fun i => (listIn (y (newNo i))).map (· + change i)) = marked (·.val < L.n r) fun j => s.list g (point j) + change j from
    funext fun i => by
      rw [congrFun (listed (f := listIn) (v := fun i => s.list g (point i)) rfl (fun b n => congrArg listIn (y₆ b n).1) fun b n => (no₆ b n).1) i]
      unfold marked; split_ifs <;> rfl]
  generalize hl : (marked (·.val < L.n r) fun j => s.list g (point j) + change j) = l
  -- round 7
  refine Plays.bind (msg (Q := fun b z => if l b.party = some (s.list g (point b.party)) ∧ Passes (L.t r) (L.n r) fun j => (l j).getD 0
      then (∃ t, z.1 = .inr (.stored t)) ∧ (Core.held z.2.1).map (·.secrets.share) = some (s.total (point b.party)).1 ∧
        (Core.held z.2.1).map (·.secrets.handle) = some (s.name l)
      else Core.held z.2.1 = none) sh (by omega) (fun _ => .inr) fun b n => Scene.does_msg (y₆ b n).2 fun ρ _ => by
    have none' : (s.core b).held = none := new_party n.1 ▸ bare _
    split_ifs with ok
    · exact Sure.mono (acts_store (Scene.put_run ..) ⟨hl ▸ on_marked, ok.1, ok.2, Option.isNone_iff_eq_none.2 none'⟩)
        fun z v => ⟨v.1.imp fun _ => congrArg _, v.2⟩
    · exact Sure.mono (acts_refuse (Scene.put_run ..) ok) (by rintro _ rfl; exact none')) ?_
  rintro ⟨y, w₇⟩ ⟨sh, yes₇, no₇, sub₇⟩
  dsimp only at sh yes₇ no₇ sub₇
  have still (b) (n : ¬ s.q.New b) : w₇.state (s.q.seat b) = w₃.state (s.q.seat b) :=
    (no₇ b n).2.trans ((no₆ b n).2.trans ((no₅ b n).2.trans (no₄ b n).2))
  have never (b) (n : ¬ In s.q b) : w₇.state (s.q.seat b) = (start F C k κ a).state (s.q.seat b) :=
    (still b fun v => n (.inr v)).trans ((no₃ b fun v => n (.inl v)).2.trans ((no₂ b n).2.trans (no₁ b n).2))
  refine ⟨sh, u, fun b n => ?_, fun j => ?_, fun i v => ?_, fun i v => ?_⟩
  · obtain ⟨_, _, e⟩ := began b n
    exact ⟨_, _, sub₇ (sub₆ (sub₅ (sub₄ (sub₃ (sub₂ e)))))⟩
  · have e : (0, j) = s.q.seat (oldNo j) := (seat_old (q := s.q) j).symm
    have low : ¬ s.q.New (oldNo j) := fun v => v.1.not_gt j.2
    have core : (s.core (oldNo j)).held.map (·.secrets.share) = some (shares κ a j) := by rw [Scene.core, ← e]; rfl
    unfold share
    rw [e]
    by_cases v : s.q.Old (oldNo j)
    · obtain ⟨ρ, e', -⟩ := (y₃ _ v).2
      rw [(still _ low).trans e']; exact core
    · rw [never _ fun x => x.elim v low]; exact core
  · unfold share
    rw [show (r, i) = s.q.seat (newNo i) from (seat_new (q := s.q) i).symm, never _ fun x => x.elim (fun x => (new_high i).not_gt x.1)
      fun x => v.not_gt (new_iff.1 x)]
    exact congrArg _ (bare i)
  · obtain ⟨o, -, z, e⟩ := yes₇ _ (new_iff.2 v)
    obtain ⟨ρ, e', -⟩ := (y₆ _ (new_iff.2 v)).2
    rw [e'] at e
    rw [seat_new, party_new] at *
    subst hl
    dsimp only
    split_ifs at z ⊢ with ok
    · obtain ⟨⟨t, rfl⟩, z⟩ := z
      exact ⟨⟨_, _, _, e, .head _⟩, z⟩
    · exact congrArg _ z
end Graupel.Reshare.Control
