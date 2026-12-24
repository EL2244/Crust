import Graupel.Moves.Witness.Around
import Graupel.Moves.Witness.Logs
import Graupel.Moves.Witness.Move
/-! # Moves in a row -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure)
open Graupel.Reshare.AfterKeygen (title)
open Graupel.Reshare.AfterKeygen.Control (offsets)
open Graupel.Reshare.Control (In Rings Matched shares seat_old seat_new old_iff new_iff old_party new_party party_old party_new new_high)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : (z : Query kem.CT) → z.Ans} {y : Given L kem}
  {C D A : Finset (Seat L)} {n : ℕ} {w : Conf F} {z : Taken E L kem} {key : RQ} {V : L.Place → Prop} {c : L.Place} {name : Digest}

theorem holds_mono {w w' : Log (scheme F)} (h : w.events ⊆ w'.events) {s} (u : Holds w s) : Holds w' s := by
  induction u with
  | dealt j => exact .dealt j
  | moved _ a b d e f k ih =>
    exact .moved ih (a.imp fun _ => .imp fun _ m => h m) (h b) (h d) (e.imp fun _ => .imp fun _ m => h m) (h f)
      (k.imp fun _ => .imp fun _ => .imp fun _ m => ⟨h m.1, m.2⟩)
theorem covered_key {w w' : Log (scheme F)} (pub : w'.pub.1.pk = w.pub.1.pk) (h : w.events ⊆ w'.events) {r} (u : Covered w r) : Covered w' r := by
  have up {s run x} (a : w.Started s run x) : w'.Started s run x := a.imp fun _ => .imp fun _ m => h m
  refine u.imp_right fun ⟨j, aux, a, b, e, run, t, x, d, v, v'⟩ =>
    ⟨j, aux, holds_mono h a, b, le_trans e (card_le_card fun s m => ?_), run, t, x, d, pub ▸ up v, h v'⟩
  exact mem_filter.2 ((mem_filter.1 m).imp_right (.imp (pub ▸ .imp fun _ => up) fun v => honest_iff.not.2 fun u => v (honest_iff.2 fun k => u (h k))))
theorem covered_mono {w w' : Log (scheme F)} (pub : w'.pub = w.pub) (h : w.events ⊆ w'.events) {r} (u : Covered w r) : Covered w' r :=
  covered_key (congrArg (·.1.pk) pub) h u
theorem committee_inj {r r' : L.Place} (h : committee (EK := kem.EK) r = committee r') : r = r' := Fin.ext (congrArg (·.label) h)
/-- The commands so far are orders to move the key to visited committees up to c. -/
def Told (y : Given L kem) (V : L.Place → Prop) (c : L.Place) : Orders L kem := fun _ n x =>
  ∃ q : Request L, x = asked y.1.pk q ∧ n = runTo q.new ∧ q.new ≤ c ∧ V q.new
/-- The machine knows its place and the table, and it opens the capsules to its listed key. -/
def Placed (y : Given L kem) (s : Seat L) (m : Machine E L kem) : Prop := m.1.seat = s ∧ m.1.table = y.1 ∧
  ∀ u, kem.decaps m.2.dk (kem.encaps (y.2 s) u).1 = (kem.encaps (y.2 s) u).2
/-- Committee c holds the key under this name, and later committees hold nothing. -/
structure Holder (y : Given L kem) (C : Finset (Seat L)) (key : RQ) (c : L.Place) (name : Digest) (m : Seat L → Machine E L kem) : Prop where
  placed : ∀ s ∉ C, Placed y s (m s)
  shares : ∃ f : ZQ → RQ, Low (L.t c) f ∧ f 0 = key ∧ ∀ i : Party, i.val < L.n c → (c, i) ∉ C →
    (m (c, i)).1.held = some ⟨⟨i, L.t c, L.n c, y.1, name, f (point i), 0⟩, fun _ => .idle, fun _ => none⟩
  pairs : ∀ i j : Party, i.val < L.n c → j.val < L.n c → (c, i) ∉ C → (c, j) ∉ C → i ≠ j → (m (c, i)).2.held j = (m (c, j)).2.held i
  later : ∀ s ∉ C, c < s.1 → (m s).1.held = none
variable {m : Seat L → Machine E L kem}
theorem Holder.opens (h : Holder y C key c name m) {P : Finset Party} (many : L.t c ≤ #P) (inside : ∀ i ∈ P, i.val < L.n c ∧ (c, i) ∉ C) :
    ∑ i ∈ P, lagrange P i • shareOf (m (c, i)).1 = key := by
  obtain ⟨f, low, zero, held⟩ := h.shares
  exact (sum_congr rfl fun i v => by rw [shareOf, held i (inside i v).1 (inside i v).2]; rfl).trans ((low P many 0).trans zero)
theorem Holder.ready (h : Holder y C key c name m) {P r u run} (sized : Sized L) (short : Opening y.1 key) (ok : (Request.mk c 0 P r).Admits)
    (most : #P ≤ 121) (old : ∀ j ∈ P, (c, j) ∉ C) (new : ∀ i, (r, i) ∉ C) :
    (Scene.mk y ⟨c, name, P, r⟩ m u run : Scene F).Ready ∧ ∀ b, In ⟨c, name, P, r⟩ b → (Request.mk c name P r).seat b ∉ C := by
  have a {b} (v : (Request.mk c name P r).Old b) : (Request.mk c name P r).seat b = (c, b.party) := Prod.ext (if_pos v.1) rfl
  have a' {b} (v : (Request.mk c name P r).New b) : (Request.mk c name P r).seat b = (r, b.party) := Prod.ext (if_neg v.1.not_gt) rfl
  have out (b) (v : In ⟨c, name, P, r⟩ b) : (Request.mk c name P r).seat b ∉ C := v.elim (fun v => a v ▸ old _ v.2) fun v => a' v ▸ new _
  refine ⟨⟨sized, ok, most, (congrArg (Opening y.1) (h.opens ok.2.1 fun i v => ⟨ok.1 i v, old i v⟩)).mpr short, fun b v => (h.placed _ (out b v)).1,
    fun b v => (h.placed _ (out b v)).2.1, fun b v => (h.placed _ (out b v)).2.2, fun b b' v v' ne => ?_, fun b v => ?_,
    fun b v => h.later _ (out b (.inr v)) (a' v ▸ ok.2.2)⟩, out⟩
  · unfold Scene.ring
    rw [a v, a v']
    exact h.pairs _ _ (ok.1 _ v.2) (ok.1 _ v'.2) (old _ v.2) (old _ v'.2) fun e => ne ((old_party v.1).symm.trans (e ▸ old_party v'.1))
  · obtain ⟨f, -, -, held⟩ := h.shares
    exact congrArg _ ((congrArg (fun s => (m s).1.held) (a v)).trans (held _ (ok.1 _ v.2) (old _ v.2)))
theorem Ended.holder {s : Scene (under F g)} (e : Ended g s D w z) (r : s.Ready) (placed : ∀ i ∉ C, Placed s.y i (s.m i))
    (later : ∀ i ∉ C, s.q.new < i.1 → (s.m i).1.held = none) : Holder s.y C s.secret s.q.new (s.name (oraOf g)) (now z w) := by
  have new (i : Party) (v : i.val < L.n s.q.new) := e.new _ (new_iff.2 v)
  simp only [seat_new, party_new] at new
  refine ⟨fun i o => ?_, ⟨_, (Scene.total_low r).map (LinearMap.fst ZQ _ _), congrArg (·.1) Scene.total_zero, fun i v _ =>
    congrArg (·.held) (new i v).1⟩, fun i j v v' _ _ ne => ?_, fun i o lt => ?_⟩
  · by_cases u : ∃ b, In s.q b ∧ i = s.q.seat b
    swap; · exact e.rest i (fun b v a => u ⟨b, v, a⟩) ▸ placed i o
    obtain ⟨b, v, rfl⟩ := u
    have p := placed _ o
    rcases v with v | v
    · obtain ⟨ρ, a, k⟩ := (e.old b v).1
      exact a ▸ ⟨p.1, p.2.1, fun u => k.1 ▸ p.2.2 u⟩
    · obtain ⟨a, k, -⟩ := e.new b v
      exact ⟨(congrArg (·.seat) a).trans p.1, (congrArg (·.table) a).trans p.2.1, fun u => k ▸ p.2.2 u⟩
  · rw [(new i v).2.2.2.1 j ne.symm v', (new j v').2.2.2.1 i ne v, party_new, party_new, min_comm, max_comm, Scene.key_symm r (.inr (new_iff.2 v)) (.inr (new_iff.2 v'))
      fun a => ne ((party_new i).symm.trans (a ▸ party_new j))]
  · refine e.rest i (fun b _ a => ?_) ▸ later i o lt
    have := r.admits.2.2
    rw [a, Request.seat] at lt
    split_ifs at lt
    exacts [lt_asymm lt this, lt_irrefl _ lt]
/-- If a holder deals, the new members that do not fall hold a share of the key, and their committee is one of the key. -/
theorem Ended.holds {s : Scene (under F g)} {cmd} (e : Ended g s D w z) (r : s.Ready) (st : Stand s.y C D n cmd w z) {j} (m : j ∈ s.q.signers)
    (good : (s.q.old, j) ∉ D) (held : Holds w.log (s.q.old, j)) :
    Covered w.log s.q.new ∧ ∀ i : Party, i.val < L.n s.q.new → (s.q.new, i) ∉ D → Holds w.log (s.q.new, i) := by
  have began (j) (m : j ∈ s.q.signers) := e.began _ (.inl (old_iff.2 m))
  have dealt := (e.old _ (old_iff.2 m)).2
  simp only [seat_old] at began dealt
  obtain ⟨a, ⟨_, _, b⟩, -⟩ := began j m good
  obtain ⟨_, _, _, d⟩ := dealt good
  refine ⟨.inr ⟨_, _, held, r.admits.1 j m, r.admits.2.1.trans (card_le_card_of_injOn (Prod.mk s.q.old) (fun i v => mem_coe.2
    (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, r.admits.1 i v⟩, ?_⟩)) fun _ _ _ _ x => congrArg (·.2) x), _, _, _, _, st.pub ▸ a, d⟩,
    fun i v o => ?_⟩
  · by_cases o : (s.q.old, i) ∈ D
    exacts [.inr (honest_iff.not.2 (not_not.2 ((st.corrupt _).2 o))), .inl ⟨_, st.pub ▸ (began i v o).1⟩]
  · have x := e.began _ (.inr (new_iff.2 v)); have x' := (e.new _ (new_iff.2 v)).2.2.2.2
    rw [seat_new] at x x'
    obtain ⟨a', ⟨_, _, b'⟩, -⟩ := x o
    exact .moved held a b d a' b' (x' o).1
/-- The state between two moves, where A holds all machines that will ever fall. -/
structure Between (y : Given L kem) (C D A : Finset (Seat L)) (n : ℕ) (key : RQ) (V : L.Place → Prop) (c : L.Place) (name : Digest)
    (w : Conf F) (z : Taken E L kem) : Prop where
  (stand : Stand y C D n (Told y V c) w z) (holder : Holder y C key c name (now z w))
  (holds : ∀ i : Party, i.val < L.n c → (c, i) ∉ A → Holds w.log (c, i)) (covered : ∀ r, V r → Covered w.log r)
theorem plays_leg (h : Between y C D A n key V c name w z) (sized : Sized L) (short : Opening y.1 key) {l : Leg L} {l'} (path : Path C c (l :: l'))
    (small : n ≤ 2 ^ 21) (sub : D ∪ univ.sup l.falls ⊆ A) (few : #{j | (c, j) ∈ A} < L.t c) : Plays g (moving F y c name l z) w fun r =>
      Between y C (D ∪ univ.sup l.falls) A (n + 1792) key (fun r => V r ∨ l.new = r) l.new r.1.1 r.2 r.1.2 ∧ Grows w r.2 ∧
      ∃ u, Ended g ⟨y, ⟨c, name, l.signers, l.new⟩, now z w, u, runTo l.new⟩ (D ∪ univ.sup l.falls) r.2 r.1.2 := by
  obtain ⟨ok, most, old, new, -⟩ := path
  have ready u := h.holder.ready (F := under F g) (u := u) (run := runTo l.new) sized short ok most old new
  refine Sure.mono (plays_moving h.stand small (ready 0).1 (ready 0).2 ?_) ?_
  · rintro i x ⟨q, -, e, le, -⟩
    exact (le.trans_lt ok.2.2).ne (Fin.ext (Nat.add_right_cancel e).symm)
  rintro ⟨⟨name', z'⟩, w'⟩ ⟨st, grow, u, named, e⟩
  dsimp only at st grow named e ⊢
  obtain ⟨j, m, good⟩ : ∃ j ∈ l.signers, (c, j) ∉ A := by
    by_contra! all
    exact (few.trans_le ok.2.1).not_ge (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, all j m⟩)
  obtain ⟨a, b⟩ := e.holds (ready u).1 st m (fun v => good (sub v)) (holds_mono grow.1 (h.holds j (ok.1 j m) good))
  have held := e.holder (ready u).1 h.holder.placed fun i o lt => h.holder.later i o (ok.2.2.trans lt)
  have same : (Scene.mk y ⟨c, name, l.signers, l.new⟩ (now z w) u (runTo l.new) : Scene (under F g)).secret = key :=
    h.holder.opens ok.2.1 fun i v => ⟨ok.1 i v, old i v⟩
  rw [same, ← named] at held
  refine ⟨⟨st.more le_rfl ?_, held, fun i v o => b i v fun x => o (sub x), fun r v => v.elim
    (fun v => covered_mono (st.pub.trans h.stand.pub.symm) grow.1 (h.covered r v)) (· ▸ a)⟩, grow, u, e⟩
  rintro i k x (⟨q, p₁, p₂, p₃, p₄⟩ | ⟨-, rfl, rfl⟩)
  exacts [⟨q, p₁, p₂, p₃.trans ok.2.2.le, .inl p₄⟩, ⟨_, rfl, rfl, le_rfl, .inr rfl⟩]
theorem plays_tour (sized : Sized L) (short : Opening y.1 key) (l : List (Leg L)) (h : Between y C D A n key V c name w z) (path : Path C c l)
    (small : n + 1792 * l.length ≤ 2 ^ 20) (sub : fallen D l ⊆ A) (few : ∀ r, (r = c ∨ ∃ x ∈ l, x.new = r) → #{j | (r, j) ∈ A} < L.t r) :
    Plays g (tour F y c name l z) w fun r => ∃ name, Between y C (fallen D l) A (n + 1792 * l.length) key (fun r => V r ∨ ∃ x ∈ l, x.new = r)
      ((l.getLast?.map (·.new)).getD c) name r.2 r.1 := by
  induction l generalizing D n V c name w z with
  | nil => exact ⟨name, by simpa [fallen] using h⟩
  | cons x l ih =>
    have e : fallen D (x :: l) = fallen (D ∪ univ.sup x.falls) l := by simp [fallen, union_assoc]
    rw [List.length_cons] at small
    rw [e] at sub ⊢
    refine (plays_leg h sized short path (by omega) (subset_union_left.trans sub) (few c (.inl rfl))).bind fun r ⟨u, _⟩ =>
      Sure.mono (ih u path.2.2.2.2 (by omega) sub fun r v => few r (.inr (v.elim (⟨x, .head _, ·.symm⟩) fun ⟨a, b, d⟩ => ⟨a, .tail _ b, d⟩)))
        fun _ ⟨name, v⟩ => ⟨name, ?_⟩
    convert v using 1
    · simp; omega
    · simp [or_assoc]
    · cases l <;> simp [List.getLast?_cons]
attribute [local irreducible] Tamper.Short in
theorem opening_key (E : Evaluator) {κ : Keys} (h : Short κ) : Opening κ.table (ringElement κ.ok) := fun z =>
  near_within ((Tamper.Short.low (E := E) 0 0 ∅ (κ := κ.below) h).1 z)
variable {d : Change} {k : Rings L kem} {κ : Keys} {a b : Fin (L.t 0 - 1) → RQ}
theorem dealt_share (aligned : d.shares = offsets L b) (i) :
    (shares κ a + d.shares) i = ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • (a + b) k := by
  rw [aligned, Pi.add_apply, shares, offsets, add_assoc, ← sum_add_distrib]
  exact congrArg (ringElement κ.ok + ·) (sum_congr rfl fun k _ => by simp only [Pi.add_apply, Algebra.smul_def, mul_add])
theorem Changed.between (h : Changed C d k κ a w) (sized : Sized L) (m : Matched k) (aligned : d.shares = offsets L b) :
    Between ((d.moved κ).table, k.1) C C A 0 (ringElement κ.ok) (· = 0) 0 (F.hash (title d.handle (d.moved κ).table)) w fun _ => none := by
  have now' (s) : now (fun _ => none) w s = (w.state s).1 := rfl
  refine ⟨h.stand.more le_rfl nofun, ⟨fun s _ => ?_, ⟨fun p => ringElement κ.ok + ∑ k, p ^ (k.val + 1) • (a + b) k, low_dealt (sized 0).1 _ _,
    add_eq_left.2 (sum_eq_zero fun _ _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ ((a + b) _)), fun i _ _ => ?_⟩, fun i j _ _ u v _ => ?_,
    fun s _ lt => ?_⟩, fun i _ _ => .dealt i, fun _ => .inl⟩
  all_goals simp only [now', h.state]
  · exact ⟨rfl, rfl, m.1 s⟩
  · exact congrArg (fun x => some (⟨⟨i, _, _, _, _, x, 0⟩, _, _⟩ : State E)) (dealt_share aligned i)
  · exact (if_neg fun x => x.2 (iff_of_false u v)).trans ((m.2 i j).trans (if_neg fun x => x.2 (iff_of_false v u)).symm)
  · exact congrArg (Option.map _) (if_neg lt.ne')
variable {l : List (Leg L)}
/-- The state after the moves from the first sharing. -/
theorem plays_toured (h : Changed C d k κ a w) (sized : Sized L) (m : Matched k) (aligned : d.shares = offsets L b) (short : Short (d.moved κ))
    (path : Path C 0 l) (len : l.length ≤ 512) (few : ∀ r, Visits l r → #{j | (r, j) ∈ fallen C l} < L.t r) :
    Plays g (toured F d l ((d.moved κ).table, k.1)) w fun r => ∃ name, Between ((d.moved κ).table, k.1) C (fallen C l) (fallen C l)
      (0 + 1792 * l.length) (ringElement κ.ok) (Visits l) (stop l) name r.2 r.1 := by
  have key : Opening (d.moved κ).table (ringElement κ.ok) := opening_key E short
  have run := plays_tour (g := g) (y := ((d.moved κ).table, k.1)) sized key l (h.between sized m aligned) path (by omega) Subset.rfl few
  unfold toured Visits stop
  exact run
end Graupel.Reshare.Moves.Control
