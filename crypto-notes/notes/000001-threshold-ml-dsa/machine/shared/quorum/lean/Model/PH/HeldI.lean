import Model.PH.HeldB
import Model.PH.Names
/-! Each note on an honest party rests on a claim or on its row. -/
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
variable {K : Kem1} {c : Cx} {s t : RWorld K} {x y v : SB K} {σ : Sh K} {z : RW K} {p : Party} {D : RDisk} {α : Type}

def Rise (x y : SB K) : Prop := (∀ q u, look x.1.ro q = some u → look y.1.ro q = some u) ∧
  (∀ k, k < x.1.names.length → y.1.name k = x.1.name k ∧ k < y.1.names.length) ∧ (∀ n q m, DerN x n q m → DerN y n q m) ∧
  ∀ n q u, ans x.1 n q = some u → ans y.1 n q = some u
theorem Grow.rise (g : Grow x y) : Rise x y := ⟨g.ro, fun _ l => ⟨g.name l, g.lt l⟩, fun _ _ _ h => h.grow g, fun _ _ _ => g.ansv⟩
theorem Wax.rise (g : Wax x.1 y.1) (so : Sound y) : Rise x y := ⟨g.ro, fun _ => g.name, fun _ _ _ => g.dern, fun _ _ _ => g.ans so⟩
/-- u is the fingerprint of the key k. -/
def Print (y : SB K) (k : Nat) (name : Y) (a b : Id) (u : Bytes) : Prop := k < y.1.names.length ∧ ∃ m w,
  DerN y (y.1.name k) (.run name (lo a b) (hi a b)) m ∧ ans y.1 m (.rkHash name (lo a b) (hi a b)) = some w ∧ u = w.take 64
theorem Print.rise {k name a b u} (h : Print x k name a b u) (g : Rise x y) : Print y k name a b u :=
  let ⟨l, m, w, a, b, d⟩ := h; ⟨(g.2.1 k l).2, m, w, (g.2.1 k l).1 ▸ g.2.2.1 _ _ _ a, g.2.2.2 _ _ _ b, d⟩
def RowOf (c : Cx) (y : SB K) (p : Party) (D : RDisk) (fps : List Bytes) : Prop := let G := fellows (c.U.com p.1) (oldId p.2)
  fps.length = G.length ∧ ∀ e ∈ G.zip fps, Print y (D.pk e.1) D.name (oldId p.2) e.1 e.2
def Backed (c : Cx) (s : RWorld K) (y : SB K) (cx : Y) (who : Id) : Prop := ∃ d name dg, Hs y (.ctx d name dg) cx ∧ ∀ w : Fin 128, oldId w = who →
  (c.U.com d).bad w = false → (∃ st, Hs y (.claim st) dg) ∨ ∃ D ∈ s.disk (d, w), D.name = name ∧ ∃ fps, Hs y (.rowd name who fps) dg ∧ RowOf c y (d, w) D fps
def Ink (c : Cx) (s : RWorld K) (y : SB K) : Prop := ∀ n cx i j who u, look y.1.priv (n, noteCall cx i j who) = some u → Backed c s y cx who
theorem Backed.rise {cx who} (h : Backed c s x cx who) (g : Rise x y) (e : ∀ p, ∀ d ∈ s.disk p, d ∈ t.disk p := by exact fun _ _ => id) :
    Backed c t y cx who :=
  have hs : ∀ {q a}, Hs x q a → Hs y q a := fun ⟨u, a, b⟩ => ⟨u, g.1 _ _ a, b⟩
  let ⟨d, name, dg, a, b⟩ := h
  ⟨d, name, dg, hs a, fun w u k => (b w u k).imp (·.imp fun _ => hs) fun ⟨D, m, n, fps, r, l, f⟩ =>
    ⟨D, e _ _ m, n, fps, hs r, l, fun e he => (f e he).rise g⟩⟩
def Soft (q : BQ K) : Prop := Easy q ∧ NoNote q
def Inked (c : Cx) (s : RWorld K) (x y : SB K) : Prop := Sound y ∧ Grow x y ∧ Ink c s y
theorem Inked.step {T : BP K α} {P : α → SB K → Prop} (h : Inked c s x y) (e : AllQ Soft T) (k : Post c T y P) :
    Post c T y fun a v => Inked c s x v ∧ Grow y v ∧ P a v :=
  (((Post.grow (e.mono fun _ q => q.1) h.1).and (post_wax T)).and k).mono fun _ _ q => ⟨⟨q.1.1.2, h.2.1.trans q.1.1.1, fun _ _ _ _ _ _ l =>
    (h.2.2 _ _ _ _ _ _ (q.1.2.2 (e.mono fun _ q => q.2) _ _ _ _ _ _ l)).rise q.1.1.1.rise⟩, q.1.1.1, q.2⟩
theorem Inked.notes (h : Inked c s x y) (pk : Id → Nat) {cx : Y} (me : Id) {who : Id} (G : List Id) (b : Backed c s y cx who) :
    Post c (notes pk cx me who G) y fun _ v => Inked c s x v ∧ Grow y v :=
  ((Post.grow (.each fun _ _ => (AllQ.getBig trivial).map _) h.1).and (Post.newP (A := fun u => ∃ l, u = noteCall cx me l who)
    (.each fun l _ => (AllQ.getBig (.inr ⟨trivial, _, _, rfl, l, rfl⟩)).map _))).mono fun _ _ q => ⟨⟨q.1.2, h.2.1.trans q.1.1, fun _ _ _ _ w _ l => by
      rcases q.2 _ _ l with o | ⟨_, o⟩
      · exact (h.2.2 _ _ _ _ _ _ o).rise q.1.1.rise
      · simp only [noteCall, KCall.echo.injEq, Vec.mk.injEq, List.cons.injEq] at o
        rw [o.2.2.2.1, show w = who from Fin.ext (nat_id w.isLt who.isLt o.2.2.2.2.1.1)]
        exact b.rise q.1.1.rise⟩, q.1.1⟩
theorem soft_hash (q : PCall) : AllQ Soft (hashP (K := K) q) := .hashP ⟨trivial, trivial⟩
theorem soft_check (k u n b) : AllQ Soft (getBit (K := K) (.check k u n b)) := .getBit ⟨trivial, trivial⟩
theorem soft_told (k) : AllQ Soft (told (K := K) k) := ⟨⟨trivial, trivial⟩, fun a => by cases a <;> trivial⟩
theorem soft_run (k : Nat) (rid : Y) (a b : Id) : AllQ Soft (runHash (K := K) k rid a b) :=
  (AllQ.getH ⟨trivial, trivial⟩).bind fun _ => .getBig ⟨trivial, fun _ _ _ _ e => by cases e⟩
theorem soft_agrees (k : Nat) (st : Claim) : AllQ Soft (agrees (K := K) k st) := by
  unfold agrees; split
  · exact (AllQ.getH ⟨trivial, trivial⟩).bind fun _ => (AllQ.getBig ⟨trivial, fun _ _ _ _ e => by cases e⟩).map _
  · exact .getBit ⟨trivial, trivial⟩
  · exact (soft_run ..).map _
  · exact (AllQ.getBig ⟨trivial, fun _ _ _ _ e => by cases e⟩).map _
theorem soft_ticketed (k : Nat) (st : Claim) (tk : Bytes) : AllQ Soft (ticketed (K := K) k st tk) := by
  unfold ticketed; split
  · exact .getBit ⟨trivial, trivial⟩
  · trivial
theorem soft_vouched (pk f cx me i G sl) : AllQ Soft (vouched (K := K) pk f cx me i G sl) := (AllQ.each fun _ _ => .getBit ⟨trivial, trivial⟩).map _
theorem soft_ite {q : Prop} [Decidable q] {a b : BP K α} (ha : AllQ Soft a) (hb : AllQ Soft b) : AllQ Soft (if q then a else b) := by split <;> assumption
theorem post_ite {q : Prop} [Decidable q] {a b : BP K α} {P} (ha : q → Post c a y P) (hb : ¬ q → Post c b y P) : Post c (if q then a else b) y P := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
variable (R : RInv c s x σ z) (hD : D ∈ s.disk p)
include R hD
/-- A note that passes under the key of an honest party was made. -/
theorem post_noted (g : Grow x y) {l : Id} (hl : l ∈ fellows (c.U.com p.1) (oldId p.2)) (cx : Y) (who : Id) (b : Bytes) :
    Post c (getBit (.check (D.pk l) (noteCall cx l (oldId p.2) who) 32 b)) y fun a v => a = true → ∀ w, l = oldId w → (c.U.com p.1).bad w = false →
      ∃ n u, look v.1.priv (n, noteCall cx l (oldId p.2) who) = some u :=
  (post_check rfl).mono fun a v q e w ew hw => by
    obtain ⟨u, rfl, lt, ne⟩ := fellow hl
    cases old_one ew
    obtain ⟨r, -, k⟩ := q.2.2 e
    rw [g.name (R.inv.toInv0.base.keys p D hD _ lt ne).1, valAt_sec _ (R.hidden hD lt ne hw)] at k
    exact ⟨_, r, k⟩
theorem post_held (h : Inked c s x y) (cx : Y) (i : Id) (sl : Id → Bytes) :
    Post c (vouched D.pk (c.U.com p.1).f cx (oldId p.2) i (fellows (c.U.com p.1) (oldId p.2)) sl) y fun a v => Inked c s x v ∧ Grow y v ∧
      (a = true → ∀ w, i = oldId w → (c.U.com p.1).bad w = false → Backed c s v cx i) :=
  (h.step (soft_vouched ..) ((Post.each (I := fun l a v => a = true → ∀ w, l = oldId w → (c.U.com p.1).bad w = false →
      ∃ n u, look v.1.priv (n, noteCall cx l (oldId p.2) i) = some u) (fun _ => (soft_check ..).mono fun _ q => q.1)
    (fun _ _ _ _ k g a w b d => let ⟨n, u, e⟩ := k a w b d; ⟨n, u, g.priv _ _ e⟩) (Grow x) (fun _ _ => Grow.trans) _ h.1 h.2.1
    fun l hl _ _ g => post_noted R hD g hl cx i (sl l)).map (S := fun a v => a = true → ∀ w, i = oldId w → (c.U.com p.1).bad w = false →
      ∃ l n u, look v.1.priv (n, noteCall cx l (oldId p.2) i) = some u) fun bs _ q e w ew hw => by
        subst ew
        obtain ⟨l, m, hl⟩ := vouched_hon c.U hw (of_decide_eq_true e)
        exact ⟨_, q.2 _ m rfl l rfl hl⟩)).mono fun _ _ q => ⟨q.1, q.2.1, fun e w ew hw =>
          let ⟨_, _, _, k⟩ := q.2.2 e w ew hw; q.1.2.2 _ _ _ _ _ _ k⟩
/-- What the answer a to the call q tells. -/
def Tells (c : Cx) (s : RWorld K) (p : Party) (D : RDisk) (q : Hear) (a : RAns K) (v : SB K) : Prop :=
  (q = .row → ∃ fps ns, a = .said [fps.flatten, ns] ∧ RowOf c v p D fps) ∧ ∀ w dg sl, q = .held (oldId w) dg sl → a = .said [[1]] →
    (c.U.com p.1).bad w = false → ∃ cx, Hs v (.ctx p.1 D.name dg) cx ∧ Backed c s v cx (oldId w)
theorem post_hear (I : Ink c s x) (q : Hear) : Post c (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) x fun a v =>
    Inked c s x v ∧ Tells c s p D q a v := by
  have h : Inked c s x x := ⟨R.inv.sound, .refl x, I⟩
  cases q with
  | row =>
    refine (h.step (.each fun _ _ => (soft_run ..).map _) (Post.each (I := fun l u y => Print y (D.pk l) D.name (oldId p.2) l u)
      (fun _ => ((soft_run ..).map _).mono fun _ q => q.1) (fun _ _ _ _ h g => h.rise g.rise) (Grow x) (fun _ _ => Grow.trans) _ h.1 (.refl x)
      fun l hl y so g => ?_)).bind fun fps _ ⟨h1, _, q⟩ => (h1.step (soft_hash _) (.hashP _)).bind fun dg _ ⟨h2, g2, a⟩ =>
      (h2.step (soft_hash _) (.hashP _)).bind fun cx y ⟨h3, g3, b⟩ => ?_
    · obtain ⟨w, rfl, a, b⟩ := fellow hl
      have lt := g.lt (R.inv.toInv0.base.keys p D hD w a b).1
      exact Post.map (P := fun u v => Print v _ _ _ _ (u.take 64)) (Post.bindG so (.getH trivial) (post_derive rfl nofun) fun _ _ ⟨_, e, _⟩ g1 _ =>
        (post_eval (u := .rkHash ..) trivial).mono fun u _ ⟨p1, _, g2⟩ =>
          ⟨(g1.trans g2).lt lt, _, u, (g1.trans g2).name lt ▸ e.grow g2, p1, rfl⟩) fun _ _ h => h
    have r : RowOf c y p D fps := ⟨q.1, fun e m => (q.2 e m).rise (g2.trans g3).rise⟩
    exact (h3.notes _ _ _ ⟨_, _, _, b, fun w e _ => .inr ⟨D, old_one e ▸ hD, rfl, fps, g3.hs a, old_one e ▸ r⟩⟩).map fun _ _ k =>
      ⟨k.1, fun _ => ⟨fps, _, rfl, r.1, fun e m => (r.2 e m).rise k.2.rise⟩, nofun⟩
  | accuse st tk =>
    have no : ∀ {y}, Inked c s x y → Post c (.ret .quiet) y fun a v => Inked c s x v ∧ Tells c s p D (.accuse st tk) a v := fun k => .ret ⟨k, nofun, nofun⟩
    exact post_ite (fun _ => no h) fun _ => (h.step (soft_ticketed ..) (.triv _)).bind fun _ _ k => post_ite (fun _ => no k.1) fun _ =>
      (k.1.step (soft_agrees ..) (.triv _)).bind fun _ _ k => post_ite (fun _ => no k.1) fun _ =>
      (k.1.step ((soft_run ..).map _) (.triv _)).bind fun _ _ k => post_ite (fun _ => no k.1) fun _ =>
      (k.1.step (soft_hash _) (.hashP _)).bind fun _ _ a => (a.1.step (soft_hash _) (.hashP _)).bind fun _ _ b =>
      (b.1.notes _ _ _ ⟨_, _, _, b.2.2, fun _ _ _ => .inl ⟨st, b.2.1.hs a.2.2⟩⟩).map fun _ _ k => ⟨k.1, nofun, nofun⟩
  | witness i j dg b =>
    refine post_ite (fun _ => .ret ⟨h, nofun, nofun⟩) fun u => (h.step (soft_hash _) (.hashP _)).bind fun cx _ a => ?_
    have m := (Classical.not_not.1 u).1
    refine (a.1.step (soft_check ..) (post_noted R hD a.1.2.1 m cx i b)).bind fun _ _ k => post_ite (fun _ => .ret ⟨k.1, nofun, nofun⟩)
      fun e => (k.1.notes _ _ _ ?_).map fun _ _ k => ⟨k.1, nofun, nofun⟩
    obtain ⟨w, rfl, _⟩ := fellow m
    cases hw : (c.U.com p.1).bad w with
    | false => exact let ⟨_, _, o⟩ := k.2.2 (Classical.not_not.1 e) w rfl hw; k.1.2.2 _ _ _ _ _ _ o
    | true => exact ⟨_, _, _, k.2.1.hs a.2.2, fun w' ew b => by rw [old_one ew, hw] at b; cases b⟩
  | «show» st sl =>
    exact (h.step (soft_ite (.ret _) ((soft_hash _).bind fun _ => (soft_hash _).bind fun _ => (soft_vouched ..).bind fun _ => soft_ite (.ret _)
      (((soft_run ..).map _).bind fun _ => soft_ite (.ret _) ((soft_agrees ..).bind fun _ => soft_ite (.ret _) (soft_told _))))) (.triv _)).mono
      fun _ _ k => ⟨k.1, nofun, nofun⟩
  | held i dg sl =>
    refine post_ite (fun _ => .ret ⟨h, nofun, nofun⟩) fun _ => (h.step (soft_hash _) (.hashP _)).bind fun cx _ a =>
      (post_held R hD a.1 cx i sl).map fun b _ k => ⟨k.1, nofun, fun w _ _ e o hw => ?_⟩
    cases e
    exact ⟨cx, k.2.1.hs a.2.2, k.2.2 (by cases b; cases o; rfl) w rfl hw⟩
end E2E.SR
