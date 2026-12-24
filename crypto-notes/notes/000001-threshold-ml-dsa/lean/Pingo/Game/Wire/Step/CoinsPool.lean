import Pingo.Game.Wire.Steps

/-! # Pingo: a name gets its layout -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

theorem layout_grows {l l' : Ledger Γ} (e : l <:+ l') {p : Dig} (h : l.layout p ≠ none) : l'.layout p ≠ none := by
  obtain ⟨t, rfl⟩ := e
  intro h'; apply h
  simp only [Ledger.layout, List.findSome?_eq_none_iff] at h' ⊢
  exact fun x hx => h' x (List.mem_append_right _ hx)

/-- The ledger `l'` is `l`, with the layout `Y` for the name `pid` if the name is new. -/
structure Laid (pid : Dig) (Y : Layout Γ) (l l' : Ledger Γ) : Prop where
  shape : l' = l ∨ l.layout pid = none ∧ l' = ⟨.pool pid Y, ()⟩ :: l
  here : l'.layout pid = some Y
  place : l'.place = l.place

namespace Laid
variable {pid : Dig} {Y : Layout Γ} {l l' : Ledger Γ}
theorem same (h : l.layout pid = some Y) : Laid pid Y l l := ⟨.inl rfl, h, rfl⟩
theorem fresh {C : Finset (Party Γ)} {T : Tapes Γ} (h : l.layout pid = none)
    (law : ∀ e l₀, e :: l₀ <:+ l → ∃ pick, Ledger.Allows C T l₀ pick e.1) : Laid pid Y l (⟨.pool pid Y, ()⟩ :: l) := by
  refine ⟨.inr ⟨h, rfl⟩, by simp [Ledger.layout], funext fun ct => ?_⟩
  simp only [Ledger.place, List.findSome?_cons]
  refine Option.bind_congr fun y hy => ?_
  obtain ⟨l₁, e, l₂, rfl, he, -⟩ := List.findSome?_eq_some_iff.1 hy
  obtain ⟨pick, ok⟩ := law e l₂ (List.suffix_append _ _)
  have : y.1 ≠ pid := by
    rintro rfl
    obtain ⟨x, a⟩ := e
    cases x <;> simp only [reduceCtorEq] at he
    split_ifs at he
    cases he
    obtain ⟨-, Z, hZ, -⟩ := ok
    exact layout_grows ((List.suffix_cons _ _).trans (List.suffix_append _ _)) (by simp [Option.mem_def.1 hZ]) h
  simp [Ledger.layout, this.symm]
variable (P : Laid pid Y l l')
include P
theorem listed : l'.listed = l.listed := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem scene : l'.scene = l.scene := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem twist : l'.twist = l.twist := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem scored : l'.scored = l.scored := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem tossed : l'.tossed = l.tossed := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem proved : l'.proved = l.proved := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem weighed : l'.weighed = l.weighed := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem folded : l'.folded = l.folded := by rcases P.shape with rfl | ⟨-, rfl⟩ <;> rfl
theorem mem (e) : e ∈ l' ↔ e ∈ l ∨ l.layout pid = none ∧ e = ⟨.pool pid Y, ()⟩ := by
  rcases P.shape with rfl | ⟨h, rfl⟩
  · simp [P.here]
  · exact List.mem_cons.trans ⟨fun e => e.elim (fun e => .inr ⟨h, e⟩) .inl, fun e => e.elim .inr fun e => .inl e.2⟩
theorem has (x) : l'.Has x ↔ l.Has x ∨ l.layout pid = none ∧ x = .pool pid Y := by
  simp only [Ledger.Has, P.mem, exists_or, exists_and_left]
  refine or_congr_right (and_congr_right fun _ => ⟨fun ⟨_, e⟩ => congrArg Sigma.fst e, ?_⟩)
  rintro rfl; exact ⟨(), rfl⟩
theorem got (x) (hx : x ≠ .pool pid Y) : l'.got x = l.got x := by
  rcases P.shape with rfl | ⟨-, rfl⟩
  · rfl
  · exact List.dlookup_cons_ne _ _ hx
theorem got_coins (p) : l'.got (.coins p) = l.got (.coins p) := P.got _ nofun
theorem got_kappa (p n j) : l'.got (.kappa p n j) = l.got (.kappa p n j) := P.got _ nofun
theorem off {p} (h : p ≠ pid) : l'.layout p = l.layout p := by
  rcases P.shape with rfl | ⟨-, rfl⟩
  · rfl
  · simp [Ledger.layout, h.symm]
theorem lay {p} (h : l.layout p ≠ none) : l'.layout p = l.layout p := by
  rcases P.shape with rfl | ⟨h', -⟩
  · rfl
  · exact P.off fun e => h (e ▸ h')
theorem keep {p Z} (h : l.layout p = some Z) : l'.layout p = some Z := (P.lay (by simp [h])).trans h
theorem about (x) : Ledger.about l' x = Ledger.about l x := by
  cases x <;> simp only [Ledger.about, P.listed, P.place, P.scene]
theorem opened (p b j) : l'.Opened p b j ↔ l.Opened p b j := by simp [Ledger.Opened, P.place, P.has]
theorem own (p b ct k j x) : l'.Own p b ct k j x ↔ l.Own p b ct k j x := by
  simp only [Ledger.Own, P.twist, P.scored, P.proved, P.weighed, P.folded, P.got_kappa]
end Laid

/-- The state after the party `i` has started on the name. -/
def Mir.begin (s : Mir Γ) (l' : Ledger Γ) (pid : Dig) (Y : Layout Γ) (i : Party Γ) : Mir Γ :=
  ⟨{ s.book with started := fun p M i' => s.book.started p M i' ∨ (p, M, i') = (pid, Y, i) }, l', s.foul, s.truth⟩
/-- The run `n` owns the name at place `j`. -/
def Ghost.begin (h : Ghost Γ) (pid : Dig) (j : Place Γ) (n : ℕ) : Ghost Γ :=
  ⟨fun p j' => if (p, j') = (pid, j) then some n else h.owner p j', fun p j' => if (p, j') = (pid, j) then none else h.held p j', h.ready⟩

section Begin
variable {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ}
theorem Names.laid (N : Names g C key s L h) {x : Inner Γ} {p j} (hx : s.ledger.Has x) (e : Ledger.about s.ledger x = some (p, j)) :
    s.ledger.layout p ≠ none := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 (N.about _ ha _ e)
  obtain ⟨Y, hY, -⟩ := N.owner _ _ _ hn
  simp [Option.mem_def.1 hY]
theorem has_of_twist {l : Ledger Γ} {p b k j} (e : l.twist p b k j ≠ none) : ∃ w, l.Has (.cells p b k j w) := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨⟨x, a⟩, hx, he⟩ := List.exists_of_findSome?_eq_some hw
  cases x <;> simp only [reduceCtorEq] at he
  split_ifs at he with e'
  cases e'; exact ⟨_, a, hx⟩
variable {pid : Dig} {Y : Layout Γ} {l' : Ledger Γ} {i : Party Γ} (T : Tabs g C key s L) (N : Names g C key s L h)
  (P : Laid pid Y s.ledger l')
include N P
theorem begin_bind (lst : Dig) : (l'.listed lst).bind l'.layout = (s.ledger.listed lst).bind s.ledger.layout := by
  rw [P.listed]; exact Option.bind_congr fun p hp => P.lay ((N.listed lst).2 p hp).1
theorem begin_tossed (lst : Dig) : l'.Tossed C lst ↔ s.ledger.Tossed C lst := by
  simp only [Ledger.Tossed, P.listed, P.has, reduceCtorEq, and_false, or_false]
  refine exists_congr fun p => exists_congr fun Z => exists_congr fun j => and_congr_right fun hp => ?_
  rw [P.lay ((N.listed lst).2 p hp).1]
omit N in
theorem begin_released (vw p) : (s.begin l' pid Y i).Released C vw p ↔ s.Released C vw p := by
  simp only [Mir.Released, Mir.begin, P.scene, P.place, P.has, reduceCtorEq, and_false, or_false]
omit N in
theorem begin_waits (y) : (s.begin l' pid Y i).Waits C y ↔ s.Waits C y := by
  cases y <;> simp only [Mir.Waits, begin_released P]
  simp only [Mir.begin, P.scene, P.place]
theorem begin_commit (p b) (Q R : Layout Γ → Place Γ → Prop) :
    (∃ Z ∈ l'.layout p, ∃ j, Q Z j ∧ s.ledger.Has (.commit p b j) ∧ R Z j) ↔
      ∃ Z ∈ s.ledger.layout p, ∃ j, Q Z j ∧ s.ledger.Has (.commit p b j) ∧ R Z j :=
  ⟨fun ⟨Z, hZ, j, a, hj, c⟩ => ⟨Z, P.lay (N.laid hj rfl) ▸ hZ, j, a, hj, c⟩, fun ⟨Z, hZ, r⟩ => ⟨Z, P.keep hZ, r⟩⟩
include T
theorem begin_hit (y) : (s.begin l' pid Y i).Hit C y ↔ s.Hit C y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Hit, begin_released P] <;>
    simp only [Mir.begin, P.scene, P.place, P.proved, P.opened, P.has, reduceCtorEq, and_false, or_false, begin_bind N P,
      begin_tossed N P, begin_commit N P]
  exact ⟨fun ⟨Z, hZ, j, e, ⟨a, ha, e'⟩, r⟩ => ⟨Z, P.lay (N.laid ((T.att ..).1 (Option.ne_none_iff_exists'.2 ⟨a, ha⟩)) rfl) ▸ hZ,
    j, e, ⟨a, ha, e'⟩, r⟩, fun ⟨Z, hZ, r⟩ => ⟨Z, P.keep hZ, r⟩⟩
omit T N in
theorem begin_made {y} (m : s.Made y) : (s.begin l' pid Y i).Made y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Made] at m ⊢ <;>
    simp only [Mir.begin, P.scene, P.place, P.listed, P.has, reduceCtorEq, and_false, or_false] <;>
    first | exact m | (obtain ⟨Z, hZ, r⟩ := m; exact ⟨Z, P.keep hZ, r⟩)
theorem tabs_begin : Tabs g C key (s.begin l' pid Y i) L where
  mints := T.mints
  hashes := T.hashes
  once := T.once
  table := T.table
  covered z a e := by simp only [begin_hit T N P, begin_waits P]; exact T.covered z a e
  missed y e := T.missed y ((begin_hit T N P y).1 e)
  calls y e := (T.calls y e).imp_right (begin_made P)
  att p b k j := by simpa [Mir.begin, P.has] using T.att p b k j
  leaf p b k j Z hZ a ha := T.leaf p b k j Z
    (P.lay (N.laid ((T.att ..).1 (Option.ne_none_iff_exists'.2 ⟨a, ha⟩)) rfl) ▸ hZ) a ha
  leafOnly p b k i' salt v d e e' := by
    obtain ⟨Z, hZ, r⟩ := T.leafOnly p b k i' salt v d e ((begin_hit T N P _).1 e'); exact ⟨Z, P.keep hZ, r⟩
  cm p b j Z hZ e := by
    have e' : s.ledger.Has (.commit p b j) := by simpa [Mir.begin, P.has] using e
    exact T.cm p b j Z (P.lay (N.laid e' rfl) ▸ hZ) e'
  pad p b k j Z hZ e := by
    have e' : s.ledger.twist p b k j ≠ none := P.twist ▸ e
    obtain ⟨w, hw⟩ := has_of_twist e'
    exact T.pad p b k j Z (P.lay (N.laid hw rfl) ▸ hZ) e'
  padOnly p b k i' sd u e e' := by
    obtain ⟨Z, hZ, j, r, r'⟩ := T.padOnly p b k i' sd u e ((begin_hit T N P _).1 e')
    exact ⟨Z, P.keep hZ, j, r, P.twist ▸ r'⟩
  cover ct j i' u e := by simpa only [Mir.begin, P.place] using T.cover ct j i' u e
  gate ct j i' e := T.gate ct j i' (by simpa [Mir.begin, P.has] using e)
  coverOnly ct j i' x u e e' := by
    simpa only [Mir.begin, P.place] using T.coverOnly ct j i' x u e ((begin_hit T N P _).1 e')
  lock vw j u e := by
    simpa only [Mir.begin, P.place, P.scene, P.has, reduceCtorEq, and_false, or_false] using T.lock vw j u e
  lockOnly vw i' x u e e' := by
    simpa only [Mir.begin, P.place, P.scene] using T.lockOnly vw i' x u e ((begin_hit T N P _).1 e')
  turnOnly lst x d a tr e e' := T.turnOnly lst x d a tr e ((begin_hit T N P _).1 e')
end Begin

section Names
variable {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ}
  {pid : Dig} {Y : Layout Γ} {l' : Ledger Γ} {j : Place Γ} {n : ℕ}
theorem Ghost.begin_off {p j'} (e : h.owner pid j = none) (e' : h.owner p j' ≠ none) :
    (h.begin pid j n).owner p j' = h.owner p j' ∧ (h.begin pid j n).held p j' = h.held p j' := by
  have : (p, j') ≠ (pid, j) := fun c => by cases c; exact e' e
  simp only [Ghost.begin, if_neg this, and_self]
theorem Ghost.begin_owner {p j'} (e' : h.owner p j' ≠ none) : (h.begin pid j n).owner p j' ≠ none := by
  simp only [Ghost.begin]; split_ifs <;> simp [e']
theorem Names.pointed (N : Names g C key s L h) {lst p j'} (e : s.ledger.listed lst = some p) (e' : s.ledger.Has (.point lst j')) :
    h.owner p j' ≠ none := by
  obtain ⟨a, ha⟩ := e'
  exact N.about _ ha (p, j') (by simp [Ledger.about, e])
theorem names_begin (N : Names g C key s L h) (P : Laid pid Y s.ledger l') (good : Y.S j ∉ C) {list} (gave : L.Gave (.pool Y list) pid)
    (pos : 0 < Y.blocks.val * Y.size) (bytes : ⟨.bytes, list j⟩ ∈ L)
    (spent : ∀ i n' r, (s.book.desk i).pool n' = some r → r.stage ≠ .named (list j)) (free : h.owner pid j = none) :
    Names g C key (s.begin l' pid Y (Y.S j)) L (h.begin pid j n) where
  clean := N.clean
  started p Z i e := by
    rcases e with e | e
    · obtain ⟨a, b, j', c, d⟩ := N.started p Z i e
      exact ⟨P.keep a, b, j', c, Ghost.begin_owner d⟩
    · cases e; exact ⟨P.here, good, j, rfl, by simp [Ghost.begin]⟩
  layout p Z hZ := by
    by_cases e : s.ledger.layout p = none
    · have : p = pid := by_contra fun c => by simp [Mir.begin, P.off c, e] at hZ
      subst this
      cases P.here.symm.trans hZ
      exact ⟨⟨_, .inr rfl⟩, ⟨_, gave⟩, pos⟩
    · obtain ⟨⟨i, a⟩, b⟩ := N.layout p Z (P.lay e ▸ hZ)
      exact ⟨⟨i, .inl a⟩, b⟩
  owner p j' n' e := by
    by_cases c : (p, j') = (pid, j)
    · cases c; exact ⟨Y, P.here, .inr rfl, list, gave, bytes, spent⟩
    · obtain ⟨Z, hZ, a, b⟩ := N.owner p j' n' (by simpa only [Ghost.begin, if_neg c] using e)
      exact ⟨Z, P.keep hZ, .inl a, b⟩
  about e he y hy := by
    rcases (P.mem e).1 he with he | ⟨-, rfl⟩
    · exact Ghost.begin_owner (N.about e he y (P.about _ ▸ hy))
    · cases hy
  passed p Z i e := P.keep (N.passed p Z i e)
  coins p d e := by
    rcases (P.mem _).1 e with e | ⟨-, e⟩
    · obtain ⟨Z, hZ, r⟩ := N.coins p d e; exact ⟨Z, P.keep hZ, r⟩
    · cases e
  held p j' y e := by
    refine (P.got_coins p).trans (N.held p j' y ?_)
    simp only [Ghost.begin] at e; split_ifs at e; exact e
  listed lst := by
    simp only [Mir.begin, P.listed]
    exact ⟨(N.listed lst).1, fun p hp => ⟨P.lay ((N.listed lst).2 p hp).1 ▸ ((N.listed lst).2 p hp).1, ((N.listed lst).2 p hp).2⟩⟩
  point lst j' e := by
    simp only [Mir.begin, P.listed, P.has, reduceCtorEq, and_false, or_false] at e ⊢
    obtain ⟨p, hp, a, b, c⟩ := N.point lst j' e
    exact ⟨p, hp, (Ghost.begin_off free (N.pointed hp e)).2 ▸ a, b, P.lay ((N.listed lst).2 p hp).1 ▸ c⟩
  ready p j' tr e := by
    simp only [Mir.begin, P.listed, P.has, reduceCtorEq, and_false, or_false]
    obtain ⟨a, lst, x, y, Z, hZ, b, c, d, r⟩ := N.ready p j' tr e
    exact ⟨a, lst, x, y, Z, P.keep hZ, (Ghost.begin_off free (N.pointed c d)).2 ▸ b, c, d, r⟩
  late p e := (N.late p e).imp_right fun ⟨j', tr, lst, x, d, a, Z, hZ, r⟩ => ⟨j', tr, lst, x, d, a, Z, P.keep hZ, r⟩
  live p tr e := by
    simp only [Mir.begin, P.listed, P.tossed, P.has, reduceCtorEq, and_false, or_false]
    obtain ⟨a, lst, j', y, Z, hZ, o, b, c, d, r⟩ := N.live p tr e
    exact ⟨a, lst, j', y, Z, P.keep hZ, o, (Ghost.begin_off free (N.pointed c d)).2 ▸ b, c, d, r⟩
  tossed p b k y e := by
    obtain ⟨tr, m, Z, hZ, r⟩ := N.tossed p b k y (P.tossed ▸ e); exact ⟨tr, m, Z, P.keep hZ, r⟩
  quiet p b j' e := N.quiet p b j' (by simpa [Mir.begin, P.has] using e)
  content ct := by simp only [Mir.begin, P.place]; exact N.content ct
  bound ct j' := by simp only [Mir.begin, P.place, P.has, reduceCtorEq, and_false, or_false]; exact N.bound ct j'
  gated ct j' i := by simp only [Mir.begin, P.has, reduceCtorEq, and_false, or_false]; exact N.gated ct j' i
  replied ct j' := by simp only [Mir.begin, P.place, P.has, reduceCtorEq, and_false, or_false]; exact N.replied ct j'
  opened ct j' := by simp only [Mir.begin, P.place, P.has, reduceCtorEq, and_false, or_false]; exact N.opened ct j'
  closed ct := by simp only [Mir.begin, P.place, P.has, reduceCtorEq, and_false, or_false]; exact N.closed ct
  picks ct j' z := by simp only [Mir.begin, P.place, P.has, reduceCtorEq, and_false, or_false]; exact N.picks ct j' z
  msgs := N.msgs
  scored p b k j' c o e := by
    obtain ⟨ct, tr, mu, cm, x, sum, sd, Z, hZ, r⟩ := N.scored p b k j' c o (P.scored ▸ e)
    exact ⟨ct, tr, mu, cm, x, sum, sd, Z, P.keep hZ, by simpa only [Mir.begin, P.place] using r⟩
  viewed vw := by
    simp only [Mir.begin, P.place, P.scene, P.got_coins]; exact N.viewed vw
  respond vw j' := by
    simp only [Mir.begin, P.place, P.scene, P.own, P.has, reduceCtorEq, and_false, or_false]; exact N.respond vw j'
  part vw j' p := by
    simp only [Mir.begin, P.place, P.scene, P.has, reduceCtorEq, and_false, or_false]; exact N.part vw j' p
  lawful e l he := by
    rcases P.shape with c | ⟨c, c'⟩
    · exact N.lawful e l (c ▸ he)
    · rcases List.suffix_cons_iff.1 (c' ▸ he :) with e' | e'
      · cases e'; exact ⟨s.truth.pick, c⟩
      · exact N.lawful e l e'
  vals ct j' k y := by simp only [Mir.begin, P.place, P.proved]; exact N.vals ct j' k y
theorem shut_begin (P : Laid pid Y s.ledger l') {i} (S : Shut C s) : Shut C (s.begin l' pid Y i) := by
  intro ct j'; simp only [Mir.begin, P.place]; exact S ct j'
theorem block_begin (P : Laid pid Y s.ledger l') {i Z j' p tr b u} (B : BlockOk g s L Z j' p tr b u) :
    BlockOk g (s.begin l' pid Y i) L Z j' p tr b u := by
  cases u <;> simp only [BlockOk, Unbound, Leaves, Twisted, Bound, Mute, Mir.begin, P.place, P.scene, P.twist, P.scored, P.proved,
    P.weighed, P.folded, P.has, reduceCtorEq, and_false, or_false] at B ⊢ <;> exact B
theorem stage_begin (P : Laid pid Y s.ledger l') (free : h.owner pid j = none) {i n' Z j' u} (S : StageOk g s L h n' Z j' u) :
    StageOk g (s.begin l' pid Y i) L (h.begin pid j n) n' Z j' u := by
  have K {p j' m} (k : Kappas s p j' m) : Kappas (s.begin l' pid Y i) p j' m := fun n κ e => (P.got_kappa ..).trans (k n κ e)
  have O {p} (e : h.owner p j' = some n') := Ghost.begin_off (n := n) free (p := p) (j' := j') (by simp [e])
  cases u with
  | named x => exact S
  | ended => trivial
  | started p =>
    obtain ⟨a, b, c, d, e⟩ := S
    refine ⟨(O a).1 ▸ a, P.keep b, (O a).2 ▸ c, d, fun x hx => ?_⟩
    rcases (P.mem x).1 hx with hx | ⟨-, rfl⟩
    · exact P.about _ ▸ e x hx
    · nofun
  | rooted x own =>
    obtain ⟨a, b, c, d, e, f, r⟩ := S
    exact ⟨(O a).1 ▸ a, P.keep b, (O a).2 ▸ c, d, K e, by simpa [Mir.begin, P.listed, P.has] using f,
      fun b hb => ⟨block_begin P (r b hb).1, (r b hb).2⟩⟩
  | tossed x m lst y =>
    obtain ⟨a, b, c, d, e, f, f1, f2, f3, f4, r⟩ := S
    exact ⟨(O a).1 ▸ a, P.keep b, (O a).2 ▸ c, d, K e, f, f1, P.listed ▸ f2, (P.has _).2 (.inl f3), f4,
      fun b hb => ⟨block_begin P (r b hb).1, (r b hb).2⟩⟩
  | ready x m tr =>
    obtain ⟨a, b, c, d, e, f, f1, r⟩ := S
    exact ⟨(O a).1 ▸ a, P.keep b, (O a).2 ▸ c, d, K e, f, f1, fun b hb => block_begin P (r b hb)⟩
/-- The stage of the run that has just started. -/
theorem stage_started (N : Names g C key s L h) (P : Laid pid Y s.ledger l') (free : h.owner pid j = none) {i} :
    StageOk g (s.begin l' pid Y i) L (h.begin pid j n) n Y j (.started pid) := by
  refine ⟨by simp [Ghost.begin], P.here, by simp [Ghost.begin], ?_, fun x hx => ?_⟩
  · by_contra c
    obtain ⟨tr, e⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨-, lst, x, y, Z, -, -, c, d, -⟩ := N.ready pid j tr e
    exact N.pointed c d free
  · rcases (P.mem x).1 hx with hx | ⟨-, rfl⟩
    · exact fun e => N.about x hx _ (P.about _ ▸ e) free
    · nofun
end Names
end Pingo.Game
