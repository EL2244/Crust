import MoulinHelped.Proof.LinkPlacePoint
noncomputable section
namespace MoulinHelped.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place
variable {G : Setup} {s s' : HiddenStore G} {l l' : Link G} {j j' : Party G} {h h' : Bool} {L : List (First G)} {P : List (Link G)}

def ppt (s : HiddenStore G) (l : Link G) (j : Party G) (h : Bool) : Place := (1, ((pairOf s l j).bind (·.getLeft?)).getD 0, label "pad",
  encode ([l.digest, l.task.part (min l.party j), l.task.part (max l.party j)] ++ [le 8 (modulus h)]))
def pent (l : Link G) (j : Party G) (h : Bool) : Ent G := (padKey l, min l.party j, max l.party j, .online, h)
def POwns (s : HiddenStore G) (P : List (Link G)) (x : Place) (e : Ent G) : Prop :=
  ∃ l ∈ P, ∃ j ∈ mates l, ∃ h, x = ppt s l j h ∧ e = pent l j h
def Twins (s : HiddenStore G) (l l' : Link G) : Prop := ∀ j ∈ mates l, ∀ j' ∈ mates l', l.digest = l'.digest → l.task = l'.task ∧
  (pairOf s l j = pairOf s l' j' ↔ l'.party = l.party ∧ j' = j ∨ l'.party = j ∧ j' = l.party)
theorem Twins.symm (u : Twins s l l') : Twins s l' l := fun j' m' j m e => by
  obtain ⟨a, b⟩ := u j m j' m' e.symm
  refine ⟨a.symm, eq_comm.trans (b.trans ?_)⟩
  constructor <;> rintro (⟨x, y⟩ | ⟨x, y⟩)
  exacts [.inl ⟨x.symm, y.symm⟩, .inr ⟨y.symm, x.symm⟩, .inl ⟨x.symm, y.symm⟩, .inr ⟨y.symm, x.symm⟩]
structure PadsOk (s : HiddenStore G) (L : List (First G)) (P : List (Link G)) : Prop where
  len : ∀ l ∈ P, l.digest.length = 64
  hid : ∀ l ∈ P, ∀ j ∈ mates l, (∃ c, pairOf s l j = some (.inl c)) ∧ ∀ y ∈ L, l.digest ≠ y.2.2.sid
  twins : ∀ l ∈ P, ∀ l' ∈ P, Twins s l l'
  real : ∀ y ∈ L, y.2.1.2.1 ≠ fun _ => none
def PStable (s s' : HiddenStore G) (P : List (Link G)) : Prop := ∀ l ∈ P, ∀ j ∈ mates l, pairOf s' l j = pairOf s l j
theorem PStable.of_eq (p : s'.pairs = s.pairs) : PStable s s' P := fun _ _ _ _ => by simp [pairOf, p]
theorem PadsOk.stable (o : PadsOk s L P) (p : s.pairs <+: s'.pairs) : PStable s s' P := fun l m j mj => by
  obtain ⟨c, e⟩ := (o.hid l m j mj).1
  obtain ⟨t, q⟩ := p
  unfold pairOf at *; rw [← q, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
theorem PStable.owns (u : PStable s s' P) : POwns s' P = POwns s P := by
  funext x e; apply propext
  exact exists_congr fun l => and_congr_right fun m => exists_congr fun j => and_congr_right fun mj => by simp only [ppt, u l m j mj]
theorem PStable.ok (u : PStable s s' P) (o : PadsOk s L P) : PadsOk s' L P :=
  ⟨o.len, fun l m j mj => by rw [u l m j mj]; exact o.hid l m j mj, fun l m l' m' j mj j' mj' e => by
    rw [u l m j mj, u l' m' j' mj']; exact o.twins l m l' m' j mj j' mj' e, o.real⟩
theorem enc_pad {y y' : Bytes} {t t' : Task G} {a b a' b' : Party G} (r : y.length = 64)
    (e : encode ([y, t.part a, t.part b] ++ [le 8 (modulus h)]) = encode ([y', t'.part a', t'.part b'] ++ [le 8 (modulus h')])) :
    y = y' ∧ h = h' := by
  have pa := part_length (t := t) a; have pb := part_length (t := t) b
  have := Byte.encode_inj _ _ ((Byte.encode_length_le _ fun p m => Byte.small_lt (by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> first | omega | simp [Byte.le_length])).trans_lt
    (Byte.small_lt (by simp [Byte.le_length]; omega))) e
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at this
  exact ⟨this.1, modulus_inj this.2.2.2⟩
theorem same_pair {a b a' b' : Party G} : min a b = min a' b' ∧ max a b = max a' b' ↔ a' = a ∧ b' = b ∨ a' = b ∧ b' = a := by
  constructor
  · rintro ⟨x, y⟩
    rcases le_total a b with u | u <;> rcases le_total a' b' with v | v <;> simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, u, v] at x y
    exacts [.inl ⟨x.symm, y.symm⟩, .inr ⟨y.symm, x.symm⟩, .inr ⟨x.symm, y.symm⟩, .inl ⟨y.symm, x.symm⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨rfl, rfl⟩, ⟨min_comm .., max_comm ..⟩]
theorem key_dg (a : l.digest.length = 64) (b : l'.digest.length = 64) (e : padKey l = padKey l') : l.task = l'.task ∧ l.digest = l'.digest := by
  refine ⟨congrArg (·.1) e, List.ext_getElem (a.trans b.symm) fun n u u' => ?_⟩
  simpa [padKey, u, u'] using congrFun (congrArg (·.2.2) e) ⟨n, a ▸ u⟩
variable (o : PadsOk s L P) (m : l ∈ P) (mj : j ∈ mates l)
include o m mj
theorem PadsOk.iff (m' : l' ∈ P) (mj' : j' ∈ mates l') : ppt s l j h = ppt s l' j' h' ↔ pent l j h = pent l' j' h' := by
  obtain ⟨c, e⟩ := (o.hid l m j mj).1; obtain ⟨c', e'⟩ := (o.hid l' m' j' mj').1
  have tw := o.twins l m l' m' j mj j' mj'
  simp only [ppt, pent, e, e', Option.bind_some, Sum.getLeft?_inl, Option.getD_some, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨rfl, q⟩
    obtain ⟨d, rfl⟩ := enc_pad (o.len l m) q
    obtain ⟨t, u⟩ := tw d
    have := same_pair.2 (u.1 (e.trans e'.symm))
    exact ⟨by simp only [padKey, t, d], this.1, this.2, rfl⟩
  · rintro ⟨k, a, b, rfl⟩
    obtain ⟨t, d⟩ := key_dg (o.len l m) (o.len l' m') k
    have := (tw d).2.2 (same_pair.1 ⟨a, b⟩)
    rw [e, e'] at this
    exact ⟨by cases this; rfl, by rw [d, t, a, b]⟩
theorem PadsOk.off {y : First G} (hy : y ∈ L) {i a b u f} : pt s y.2.2 i a b u f ≠ some (ppt s l j h) := fun e => by
  rcases pt_cases e with ⟨-, c, -, q⟩ | ⟨-, c, w, -, -, q⟩ <;> simp only [ppt, Prod.mk.injEq] at q
  · exact (o.hid l m j mj).2 y hy (enc_pad (o.len l m) q.2.2.2).1
  · exact absurd q.1 (by decide)
omit o m mj
theorem PadsOk.key (o : PadsOk s L P) {y : First G} (hy : y ∈ L) : padKey l ≠ y.2.1 := fun e => o.real y hy (congrArg (·.2.1) e).symm
theorem POwns.one {x e} (u : POwns s P x e) : x.1 = 1 ∧ x.2.2.1 = label "pad" := by obtain ⟨_, -, _, -, _, rfl, -⟩ := u; exact ⟨rfl, rfl⟩
theorem POwns.not_two {x e} (u : POwns s P x e) : x.1 ≠ 2 := by rw [u.one.1]; decide
theorem PadsOk.apart (o : PadsOk s L P) {x e} (u : POwns s P x e) {y : First G} (hy : y ∈ L) :
    e.1 ≠ y.2.1 ∧ ∀ i a b v f, pt s y.2.2 i a b v f ≠ some x := by
  obtain ⟨l, m, j, mj, h, rfl, rfl⟩ := u
  exact ⟨o.key hy, fun _ _ _ _ _ => o.off m mj hy⟩

def dmates (l : Link G) : Finset (Party G) := (l.task.parties \ G.corrupt).erase l.party
def cpt (s : HiddenStore G) (l : Link G) (j : Party G) (h : Bool) (y : Bytes) : Place := (1, ((pairOf s l j).bind (·.getLeft?)).getD 0,
  label "pad", encode ([y, l.task.part (min l.party j), l.task.part (max l.party j)] ++ [le 8 (modulus h)]))
def Seals (s : HiddenStore G) (Q : List (Link G)) (p q : Place) : Prop :=
  ∃ l ∈ Q, ∃ j ∈ dmates l, ∃ h, p = cpt s l j h l.ctx ∧ q = cpt s l j h l.sid
def SealsOk (s : HiddenStore G) (L : List (First G)) (P Q : List (Link G)) : Prop := ∀ l ∈ Q, l.ctx.length = 64 ∧
  (∀ y ∈ L, l.ctx ≠ y.2.2.sid) ∧ (∀ l' ∈ P, ∀ j ∈ mates l', l.ctx ≠ l'.digest) ∧ (∀ l' ∈ Q, l'.ctx = l.ctx → l'.sid = l.sid) ∧
  ∀ j ∈ dmates l, ∃ c, pairOf s l j = some (.inl c)
def SStable (s s' : HiddenStore G) (Q : List (Link G)) : Prop := ∀ l ∈ Q, ∀ j ∈ dmates l, pairOf s' l j = pairOf s l j
variable {Q : List (Link G)}
theorem SStable.of_eq (p : s'.pairs = s.pairs) : SStable s s' Q := fun _ _ _ _ => by simp [pairOf, p]
theorem SealsOk.stable (o : SealsOk s L P Q) (p : s.pairs <+: s'.pairs) : SStable s s' Q := fun l m j mj => by
  obtain ⟨c, e⟩ := (o l m).2.2.2.2 j mj
  obtain ⟨t, q⟩ := p
  unfold pairOf at *; rw [← q, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
theorem SStable.seals (u : SStable s s' Q) : Seals s' Q = Seals s Q := by
  funext x e; apply propext
  exact exists_congr fun l => and_congr_right fun m => exists_congr fun j => and_congr_right fun mj => by simp only [cpt, u l m j mj]
theorem SStable.ok (u : SStable s s' Q) (o : SealsOk s L P Q) : SealsOk s' L P Q := fun l m =>
  let ⟨a, b, c, d, e⟩ := o l m; ⟨a, b, c, d, fun j mj => by rw [u l m j mj]; exact e j mj⟩
theorem SealsOk.off (o : SealsOk s L P Q) {p q} (u : Seals s Q p q) {y : First G} (hy : y ∈ L) {i a b v f} : pt s y.2.2 i a b v f ≠ some p := fun e => by
  obtain ⟨l, m, j, -, h, rfl, -⟩ := u
  rcases pt_cases e with ⟨-, c, -, q⟩ | ⟨-, c, w, -, -, q⟩ <;> simp only [cpt, Prod.mk.injEq] at q
  · exact (o l m).2.1 y hy (enc_pad (o l m).1 q.2.2.2).1
  · exact absurd q.1 (by decide)
theorem SealsOk.pad (o : SealsOk s L P Q) {p q} (u : Seals s Q p q) {e} : ¬ POwns s P p e := by
  obtain ⟨l, m, j, -, h, rfl, -⟩ := u
  rintro ⟨l', m', j', mj', h', w, -⟩
  simp only [cpt, ppt, Prod.mk.injEq] at w
  exact (o l m).2.2.1 l' m' j' mj' (enc_pad (o l m).1 w.2.2.2).1
theorem Seals.one {p q} (u : Seals s Q p q) : p.1 = 1 ∧ p.2.2.1 = label "pad" := by obtain ⟨_, -, _, -, _, rfl, -⟩ := u; exact ⟨rfl, rfl⟩
theorem SealsOk.fun (o : SealsOk s L P Q) {p q q'} (u : Seals s Q p q) (u' : Seals s Q p q') : q' = q := by
  obtain ⟨l, m, j, -, h, rfl, rfl⟩ := u; obtain ⟨l', m', j', -, h', e, rfl⟩ := u'
  simp only [cpt, Prod.mk.injEq, true_and] at e ⊢
  have pa := part_length (t := l.task) (min l.party j); have pb := part_length (t := l.task) (max l.party j); have r := (o l m).1
  have := Byte.encode_inj _ _ ((Byte.encode_length_le _ fun p m => Byte.small_lt (by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> first | omega | simp [Byte.le_length])).trans_lt
    (Byte.small_lt (by simp [Byte.le_length]; omega))) e.2
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at this
  exact ⟨e.1.symm, by rw [(o l m).2.2.2.1 l' m' this.1.symm, ← this.2.1, ← this.2.2.1, ← this.2.2.2]⟩
end MoulinHelped.Fast.Link
