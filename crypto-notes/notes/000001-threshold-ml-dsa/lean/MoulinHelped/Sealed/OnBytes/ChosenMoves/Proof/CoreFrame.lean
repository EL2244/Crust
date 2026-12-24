import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTied
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTail
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreMoves
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Numbers
import MoulinHelped.Sealed.OnBytes.Proof.CoreMore
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf echoAt quickAt stepOf bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
/-- Each entry of l is an entry of l'. -/
abbrev Extends {A C : Type} [BEq A] (l l' : List (A × C)) : Prop := OnBytes.Core.Both.Grows l l'

/-! ## The logs grow -/
/-- The fields of the service that only grow. -/
structure Notes (G : Setup) where
  (seen : Seen G) (sends : Sends' G) (took : List Ct) (early : Bool) (kinds : List (Dig × Bool))
  (names truth : List ((Dig × Party G × Party G) × Option (Handle G))) (offs : List (Dig × (Party G × Party G) × Option (Handle G)))
  (roles : List (Dig × Finset (Party G)))
abbrev notes (s : Mid G) : Notes G := ⟨s.seen, s.sends, s.took, s.early, s.kinds, s.names, s.truth, s.offs, s.roles⟩
abbrev noted (s : Mid G) (N : Notes G) : Mid G := { s with
  seen := N.seen, sends := N.sends, took := N.took, early := N.early, kinds := N.kinds, names := N.names, truth := N.truth, offs := N.offs, roles := N.roles }
/-- Only the log of hashes grows. -/
abbrev hashed (s : Mid G) (new : Seen G) : Notes G := { notes s with seen := new ++ s.seen }
def Later (L L' : Log (layered W)) : Prop := L.events <:+ L'.events ∧ ∀ j, L'.Corrupt j → L.Corrupt j
theorem Later.refl (L : Log (layered W)) : Later L L := ⟨List.suffix_refl _, fun _ => id⟩
theorem later_step (L : Log (layered W)) (x y n) : Later L (L.add (.step i run x y n)) :=
  ⟨List.suffix_cons .., fun _ u => (List.mem_cons.1 u).resolve_left nofun⟩
theorem Later.ages {L L' : Log (layered W)} (h : Later L L') (j rid) : ages L j rid <:+ ages L' j rid := h.1.filterMap _
theorem Later.stored {L L' : Log (layered W)} (h : Later L L') {key} (u : Stored L key) : Stored L' key :=
  let ⟨i, r, x, y, n, a, b⟩ := u; ⟨i, r, x, y, n, h.1.subset a, b⟩
theorem Later.ran {L L' : Log (layered W)} (h : Later L L') {t rid} (u : Ran L t rid) : Ran L' t rid :=
  let ⟨i, r, x, y, n, o, a, b⟩ := u; ⟨i, r, x, y, n, o, h.1.subset a, b⟩
theorem ages_step (L : Log (layered W)) (x wd c t rid n st) {nm tu co} : ages (L.add (.step i run x ⟨wd, c, some (t, rid, n), st, nm, tu, co⟩ [])) i rid = n :: ages L i rid := by
  simp only [ages, Log.add, List.filterMap_cons, and_self, if_true]
theorem Summed.grow {l l' : Seen G} {v₀ v Y} (h : Summed l v₀ v Y) (u : l ⊆ l') : Summed l' v₀ v Y := by
  induction h with
  | first => exact .first
  | next s k y v' _ m ih => exact .next s k y v' ih (u m)
/-- A context follows from one first hash and one list of sums. -/
theorem Summed.one {l : Seen G} (A : l.Apart) {v₀ v₀' v Y Y' th th' f f' ts ts' k k'} (o : (.inl (.opening th f ts k), v₀) ∈ l)
    (o' : (.inl (.opening th' f' ts' k'), v₀') ∈ l) (h : Summed l v₀ v Y) (h' : Summed l v₀' v Y') : v₀ = v₀' ∧ Y = Y' := by
  induction h generalizing Y' with
  | first => cases h' with
    | first => exact ⟨rfl, rfl⟩
    | next _ _ _ _ _ m => cases A.eq o m
  | next s k y v' _ m ih => cases h' with
    | first => cases A.eq o' m
    | next _ _ _ _ p m' => cases A.eq m m'; exact (ih p).imp_right (congrArg _)
theorem pair_ends {a b i j : Party G} (h : pairOf a b = pairOf i j) : a = i ∧ b = j ∨ a = j ∧ b = i := by
  rcases le_total a b with u | u <;> rcases le_total i j with v | v <;> simp only [pairOf, u, v, min_eq_left, max_eq_right, min_eq_right, max_eq_left, Prod.mk.injEq] at h
  exacts [.inl h, .inr h, .inr h.symm, .inl h.symm]
namespace Both
theorem Began.seen {j f v₀ o th H a ts msg} (h : w.Began j f v₀ o th H a ts msg) : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen := h.2.2.2.2.2.2.2.2.2
/-- The logs grow, and the desks and the list of draws change. -/
def ext (w : Both W) (N : Notes G) (L : Log (layered W)) (dS dB : Party G → Desk G) (dr : List ((Party G × Dig × Task G × List Bytes) × Source × Bytes × Bytes)) : Both W := { w with
  S := ⟨L, dS⟩, s := noted w.s N, B := { w.B with log := L, desk := dB, drawn := dr } }
structure Wider (w : Both W) (N : Notes G) (L : Log (layered W)) (dS : Party G → Desk G) : Prop where
  (seen : w.s.seen ⊆ N.seen) (sends : w.s.sends ⊆ N.sends) (truth : Extends w.s.truth N.truth) (offs : w.s.offs ⊆ N.offs)
  off : ∀ (k : Dig × Party G × Party G) h, (k.1, k.2, h) ∈ w.s.offs → w.s.truth.lookup k ≠ some h → N.truth.lookup k ≠ some h
  (later : Later w.S.log L) (recs : ∀ j, (w.S.desk j).named <+: (dS j).named) (apart : N.seen.Apart) (true : True' w.g N.seen N.sends)
theorem Inv.mono {m'} (h : w.Inv m) (u : m' ≤ m) : w.Inv m' :=
  { h with static := { h.static with room := by have := h.static.room; have := Nat.mul_le_mul_left (min G.n 256) u; omega } }
/-- Only hashes are added, and the records stay. -/
theorem Inv.wider (h : w.Inv m) {new L} {dS : Party G → Desk G} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (l : Later w.S.log L)
    (r : ∀ j, (w.S.desk j).named <+: (dS j).named) : w.Wider (hashed w.s new) L dS :=
  ⟨List.subset_append_right .., fun _ => id, fun _ _ => id, fun _ => id, fun _ _ _ => id, l, r, A,
    fun a u => (List.mem_append.1 u).elim (tr.1 a) (h.static.seen.1 a), h.static.seen.2⟩
section
variable {N : Notes G} {L : Log (layered W)} {dS dB : Party G → Desk G} {dr : List ((Party G × Dig × Task G × List Bytes) × Source × Bytes × Bytes)} {j : Party G} {o o' : Origin G}
  {v v₀ th rid : Dig} {H H' : Path G} (V : w.Wider N L dS)
include V
theorem Flagged.ext (h : w.Flagged o) : (w.ext N L dS dB dr).Flagged o := fun k => by
  have := h k
  split_ifs at this ⊢
  exacts [this, V.truth _ _ this, ⟨V.offs this.1, V.off _ _ this.1 this.2⟩]
theorem holds_ext {t p y} (h : heldIn W (w.S.desk j).named j t p = some y) : heldIn W (dS j).named j t p = some y := by
  obtain ⟨r, e⟩ := V.recs j; rw [← e]; exact heldIn_append h r
theorem At.ext (h : w.At j o v H) : (w.ext N L dS dB dr).At j o v H :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, let ⟨κ, a, b⟩ := h.2.2.2.2.1; ⟨κ, holds_ext V a, b.mono V.seen V.sends⟩, h.2.2.2.2.2.ext V⟩
theorem Aged.ext {n} (h : w.Aged j rid n) : (w.ext N L dS dB dr).Aged j rid n := fun k u => (V.later.ages j rid).subset (h k u)
theorem Line.ext (h : (w.ext N L dS dB dr).Line j rid) : w.Line j rid := List.Nodup.sublist (V.later.ages j rid).sublist h
theorem Did.ext {r} (h : w.Did j r) : (w.ext N L dS dB dr).Did j r := let ⟨run, o, n, u⟩ := h; ⟨run, o, n, V.later.1.subset u⟩
theorem Began.ext {f a ts msg} (h : w.Began j f v₀ o th H a ts msg) : (w.ext N L dS dB dr).Began j f v₀ o th H a ts msg :=
  ⟨h.1.ext V, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, V.seen h.seen⟩
theorem Context.ext (h : w.Context v o th) : (w.ext N L dS dB dr).Context v o th :=
  h.imp (fun ⟨k, u⟩ => ⟨k, V.seen u⟩) fun ⟨v₀, ts, k, Y, a, b⟩ => ⟨v₀, ts, k, Y, V.seen a, b.grow V.seen⟩
/-- Two records of one first hash agree. -/
theorem Began.back {f f' a a' ts ts' msg msg' th'} (b₀ : w.Began j f' v₀ o' th' H' a' ts' msg') (b : (w.ext N L dS dB dr).Began j f v₀ o th H a ts msg) :
    w.Began j f v₀ o th H a ts msg := by
  cases V.apart.eq (V.seen b₀.seen) b.seen
  obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB dr) V.apart V.true (b₀.1.ext V) b.1
  cases b₀.2.2.2.2.2.1.symm.trans b.2.2.2.2.2.1
  exact b₀
theorem hint_ext {k h} (u : w.s.Hint j k h rid) : (noted w.s N).Hint j k h rid :=
  let ⟨t, n, a, b⟩ := u; ⟨t, n, V.seen a, b.imp_right fun ⟨h', c, x, d, k, e⟩ => ⟨h', c, x, V.seen d, k, V.sends e⟩⟩
/-- A party that sealed on a hash stood there before the logs grew. -/
theorem Inv.at_old (h : w.Inv m) (g : w.B.Gave .view v j) (a : (w.ext N L dS dB dr).At j o v H) : w.At j o v H := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨o₀, r, H₀, a₀, -⟩ := h.records.view v j f u
  obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB dr) V.apart V.true (a₀.ext V) a
  exact a₀
theorem Inv.began_old (h : w.Inv m) {f a ts msg} (s : w.Opened f v₀ j) (b : (w.ext N L dS dB dr).Began j f v₀ o th H a ts msg) :
    w.Began j f v₀ o th H a ts msg := by
  cases f
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.said.lookup (v₀, j)).isSome from s)
    rcases h.tags.true v₀ j y u with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
    · obtain ⟨_, -, t⟩ := (a₀.ext (dB := dB) (dr := dr) V).2.2.2.2.1
      exact (Led.ne_tied V.apart b.seen .first t).elim
    obtain ⟨rfl, -⟩ := Led.unique V.apart (V.seen b₀.seen) b.seen (ld.mono V.seen) .first
    exact b₀.back V b
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.spoke.lookup (v₀, j)).isSome from s)
    obtain ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, Y, c, b₀, -, sm, -⟩ := h.pads.record v₀ j y u
    obtain ⟨rfl, -⟩ := Summed.one V.apart (V.seen b₀.seen) b.seen (sm.grow V.seen) .first
    exact b₀.back V b
/-- A context on which a party spoke stood before the logs grew. -/
theorem Inv.summed_old (h : w.Inv m) {f ts msg Y} (op : (.inl (.opening th f ts msg), v₀) ∈ N.seen) (s : (w.B.spoke.lookup (v, j)).isSome)
    (sm : Summed N.seen v₀ v Y) : Summed w.s.seen v₀ v Y := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, -, sm₀, -⟩ := h.pads.record v j y u
  obtain ⟨rfl, rfl⟩ := Summed.one V.apart (V.seen b₀.seen) op (sm₀.grow V.seen) sm
  exact sm₀
theorem Inv.said_old (h : w.Inv m) {y} (s : w.Spoke v j y) (a : (w.ext N L dS dB dr).At j o v H) : w.At j o v H := by
  rcases h.tags.true v j y s with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB dr) V.apart V.true (a₀.ext V) a
    exact a₀
  · obtain ⟨_, -, t⟩ := a.2.2.2.2.1
    exact (Led.ne_tied V.apart (V.seen b₀.seen) (ld.mono V.seen) t).elim
omit V in
theorem Inv.begun_began (h : w.Inv m) (b : w.Begun v₀ j) : ∃ f o th H a ts msg, w.Began j f v₀ o th H a ts msg ∧ w.Opened f v₀ j := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨-, f, o, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ j n u
  refine ⟨f, o, th, H, a, ts, msg, bg, (all j (mem_sdiff.2 ⟨?_, bg.1.2.1⟩)).2⟩
  split
  exacts [bg.2.2.2.2.2.2.2.2.1 ‹_›, bg.2.2.2.1]
theorem Inv.begun_old (h : w.Inv m) {f a ts msg} (bg : w.Begun v₀ j) (b : (w.ext N L dS dB dr).Began j f v₀ o th H a ts msg) :
    w.Began j f v₀ o th H a ts msg := let ⟨_, _, _, _, _, _, _, b₀, _⟩ := h.begun_began bg; b₀.back V b
theorem ProcOk.ext {a a'} (h : w.ProcOk j a a') : (w.ext N L dS dB dr).ProcOk j a a' := by
  refine ⟨h.1, h.2.1, h.2.2.1, V.seen h.2.2.2.1, trivial, fun l => (h.2.2.2.2.2 l).imp
    (And.imp_right (And.imp (holds_ext V) fun u => ⟨fun c => (u.1 c).mono V.seen, fun k c => V.sends (u.2 k c)⟩))
    fun ⟨o, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ => ⟨o, H, p₁, p₂, p₃, p₄.ext V, p₅, p₆, p₇, p₈.ext V,
      p₉.imp_right fun ⟨q₀, q₁, q₂, q₇, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₀, q₁, q₂, q₇, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
  exact (q₆ k).imp_right fun ⟨c, f, ts, msg, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ => ⟨c, f, ts, msg, r₁, V.seen r₂, r₃, r₄, r₅, r₆, r₇,
    r₈.imp_right (Or.imp (fun ⟨u, Y, s₁, s₂, s₃, s₄⟩ => ⟨u, Y, s₁, s₂, s₃.grow V.seen, s₄⟩)
      fun ⟨u, X, y, s₁, s₂, s₃, s₄⟩ => ⟨u, X, y, s₁, s₂, s₃.mono V.seen, s₄⟩)⟩
omit V in
/-- The process descends from each phase that its party opened, and from each message of four rounds that it sent, at a lower age. -/
def Descends (w : Both W) (j : Party G) (a : Seat G) : Prop := (∀ f v₀ o th H b ts msg, w.Began j f v₀ o th H b ts msg → w.Opened f v₀ j →
  w.Line j o.x.rid → a.proc.live → a.proc.depth ≠ 0 → a.proc.rid = o.x.rid → w.opened (v₀, j) < a.proc.age →
    a.proc.th = th ∧ ready a.proc.memory ∧ ∀ τ ∈ ts, Spent a τ) ∧
  ∀ v v₀ o th H b ts msg Y, (w.B.spoke.lookup (v, j)).isSome → w.Began j true v₀ o th H b ts msg → Summed w.s.seen v₀ v Y → w.Line j o.x.rid →
    a.proc.live → a.proc.depth ≠ 0 → a.proc.rid = o.x.rid → w.told (v, j) < a.proc.age → Beyond a.proc v₀ Y.length
omit V in
theorem Descends.dead {a : Seat G} (h : ¬ (a.proc.live ∧ a.proc.depth ≠ 0)) : w.Descends j a :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ l d => (h ⟨l, d⟩).elim, fun _ _ _ _ _ _ _ _ _ _ _ _ _ l d => (h ⟨l, d⟩).elim⟩
omit V in
/-- The record of a context, read on any account of its phase. -/
theorem Inv.told_line (h : w.Inv m) (A : w.s.seen.Apart) {b ts msg Y} (s : (w.B.spoke.lookup (v, j)).isSome)
    (bg : w.Began j true v₀ o th H b ts msg) (sm : Summed w.s.seen v₀ v Y) : w.Aged j o.x.rid (w.told (v, j) + 1) ∧ (w.Line j o.x.rid →
      ∀ p c, (w.S.desk j).procs p = some c → c.proc.live → c.proc.depth ≠ 0 → c.proc.rid = o.x.rid → w.told (v, j) < c.proc.age → Beyond c.proc v₀ Y.length) := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, -, sm₀, -, -, -, -, -, -, -, -, -, -, ag, ln⟩ := h.pads.record v j f u
  obtain ⟨rfl, rfl⟩ := Summed.one A b₀.seen bg.seen sm₀ sm
  cases A.eq b₀.seen bg.seen
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen b₀.1 bg.1
  exact ⟨ag, fun l => (ln l).1⟩
omit V in
theorem Inv.spoke_opened (h : w.Inv m) (A : w.s.seen.Apart) {f ts msg Y} (s : (w.B.spoke.lookup (v, j)).isSome)
    (op : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen) (sm : Summed w.s.seen v₀ v Y) : w.Opened true v₀ j := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, op₀, sm₀, -⟩ := h.pads.record v j f u
  obtain ⟨rfl, -⟩ := Summed.one A b₀.seen op sm₀ sm
  exact op₀
/-- A phase in which a party spoke began before the logs grew. -/
theorem Inv.spoke_old (h : w.Inv m) {b ts msg Y} (s : (w.B.spoke.lookup (v, j)).isSome) (bg : (w.ext N L dS dB dr).Began j true v₀ o th H b ts msg)
    (sm : Summed N.seen v₀ v Y) : w.Began j true v₀ o th H b ts msg := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, -, sm₀, -⟩ := h.pads.record v j f u
  obtain ⟨rfl, -⟩ := Summed.one V.apart (V.seen b₀.seen) bg.seen (sm₀.grow V.seen) sm
  exact b₀.back V bg
theorem Descends.ext (h : w.Inv m) {a} (u : w.Descends j a) : (w.ext N L dS dB dr).Descends j a :=
  ⟨fun f v₀ o th H b ts msg bg s l => u.1 f v₀ o th H b ts msg (h.began_old V s bg) s (l.ext V),
    fun v v₀ o th H b ts msg Y s bg sm l => u.2 v v₀ o th H b ts msg Y s (h.spoke_old V s bg sm) (h.summed_old V bg.seen s sm) (l.ext V)⟩
theorem Inv.descends (h : w.Inv m) {q a} (u : (w.S.desk j).procs q = some a) : (w.ext N L dS dB dr).Descends j a :=
  Descends.ext V h ⟨fun f v₀ o th H b ts msg bg s l => ((h.phases.opened j f v₀ o th H b ts msg bg s).2.2.2.2.2.2.2 l).1 q a u,
    fun _ _ _ _ _ _ _ _ _ s bg sm l => (h.told_line (V.apart.mono V.seen) s bg sm).2 l q a u⟩
theorem Inv.ext (h : w.Inv m) (nm : (w.ext N L dS dB dr).Names) (sto : (w.ext N L dS dB dr).Stores)
    (arm : ∀ j, (dB j).armed = (dS j).armed ∧ ∀ r ∈ (dS j).armed, (w.ext N L dS dB dr).Did j r)
    (old : ∀ j ∉ G.corrupt, ∀ q, (dS j).procs q = none ∧ (dB j).procs q = none ∨
      ∃ a a', (dS j).procs q = some a ∧ (dB j).procs q = some a' ∧ (w.ext N L dS dB dr).ProcOk j a a')
    (line : ∀ j q a, (dS j).procs q = some a → (w.ext N L dS dB dr).Descends j a) : (w.ext N L dS dB dr).Inv m := by
  obtain ⟨st, -, -, sl, rc, tg, ph, rn, pd, pr⟩ := id h
  refine ⟨⟨rfl, fun j => ⟨fun u => (st.bad j).1 (st.log ▸ V.later.2 j u), fun u => V.later.1.subset (show w.S.log.Corrupt j from st.log ▸ (st.bad j).2 u)⟩,
      st.tidy, st.room, st.caps, st.shown, arm, V.true,
      fun z u => ⟨(st.sown z u).1, let ⟨o, a, b, c⟩ := (st.sown z u).2; ⟨o, a, b, c.ext V⟩⟩,
      fun τ u S key k ts msg f past a b => (st.signed τ u S key k ts msg f past a b).imp V.later.stored fun d c => (d c).ext V, st.pads, st.waits⟩, nm, sto,
    { sl with }, ⟨fun v j f u => ?_, fun rid j f u => ?_, fun j v o H v' o' H' l g g' a a' => ?_, fun rid j κ u => ?_⟩,
    { tg with mine := fun c j k v e u => ?_, said := fun c j k v e u => ?_, true := fun v j y u => ?_, echo := fun c j k v e u o H a => ?_,
              given := fun j o v H a g => tg.given j o v H (h.at_old V g a) g },
    ⟨fun j f v₀ o th H a ts msg b s => ?_, fun v₀ j n u => ?_, fun j v₀ o th H a ts msg X v y s b ld sp => ?_, ph.apart, ph.loads⟩,
    ⟨fun rid j p u => ?_, rn.dealt, fun rid t root u => ?_, rn.sids, rn.once⟩,
    ⟨pd.spoke, fun v j f u => ?_, pd.gap, pd.closed, pd.passed, fun y u => ?_, fun rid v u => ?_⟩, old⟩
  · obtain ⟨o, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rc.view v j f u
    exact ⟨o, r, H, p₁.ext V, p₂, p₃, p₄, p₅, p₆.ext V, p₇⟩
  · obtain ⟨o, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := rc.fail rid j f u
    exact ⟨o, v, H, p₁.ext V, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉.ext V, q₁, fun l v' o' H' g a => q₂ (l.ext V) v' o' H' g (h.at_old V g a), q₃⟩
  · exact rc.line j v o H v' o' H' (l.ext V) g g' (h.at_old V g a) (h.at_old V g' a')
  · obtain ⟨o, p₁, p₂⟩ := rc.failed rid j κ u
    exact ⟨o, p₁.ext V, p₂⟩
  · exact (tg.mine c j k v e u).imp_right fun ⟨o, H, p₁, p₂⟩ => ⟨o, H, p₁.ext V, p₂⟩
  · exact (tg.said c j k v e u).imp_right fun ⟨o, x, p₁, p₂⟩ => ⟨o, x, p₁.ext V, p₂⟩
  · exact (tg.true v j y u).imp (fun ⟨o, H, p₁, p₂⟩ => ⟨o, H, p₁.ext V, p₂⟩) fun ⟨v₀, o, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄⟩ =>
      ⟨v₀, o, th, H, a, ts, msg, X, p₁.ext V, p₂, p₃.mono V.seen, p₄⟩
  · rcases tg.said c j k v e u with ⟨y, s, -⟩ | ⟨_, _, -, -, g, -⟩
    exacts [tg.echo c j k v e u o H (h.said_old V s a), tg.echo c j k v e u o H (h.at_old V g a)]
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j f v₀ o th H a ts msg (h.began_old V s b) s
    exact ⟨fun c S key k u => (p₁ c S key k u).ext V, p₂, p₃, p₄, p₅, p₆, p₇.ext V, fun l => ⟨fun q c u => (line j q c u).1 f v₀ o th H a ts msg b s l,
      fun f' v₀' o' th' H' a' ts' m' b' s' => (p₈ (l.ext V)).2 f' v₀' o' th' H' a' ts' m' (h.began_old V s' b') s'⟩⟩
  · obtain ⟨p₀, f, o, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄⟩ := ph.begun v₀ j n u
    refine ⟨p₀, f, o, th, H, a, ts, msg, root, p₁.ext V, p₂, p₃, ?_⟩
    cases f
    · exact ⟨p₄.1, fun X s => let ⟨v, y, q₁, q₂⟩ := p₄.2 X s; ⟨v, y, q₁.mono V.seen, q₂⟩⟩
    obtain ⟨⟨v, b, q₁, q₂⟩, q₃, q₄⟩ : w.Quick v₀ j o a ts msg root n := p₄
    exact ⟨⟨v, b, q₁.grow V.seen, q₂⟩, fun y Y s => let ⟨v, r₁, r₂⟩ := q₃ y Y s; ⟨v, r₁.grow V.seen, r₂⟩, fun v Y sm c => q₄ v Y (h.summed_old V
      (V.seen p₁.seen) ((pd.spoke _).1 (c j (mem_sdiff.2 ⟨p₁.2.2.2.2.2.2.2.2.1 rfl, p₁.1.2.1⟩))) sm) c⟩
  · rcases tg.true v j y sp with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X₀, b₀, s₀, ld₀, -⟩
    · obtain ⟨_, -, t⟩ := (a₀.ext (dB := dB) (dr := dr) V).2.2.2.2.1
      exact (Led.ne_tied V.apart b.seen ld t).elim
    obtain ⟨rfl, rfl, rfl, rfl, e⟩ := Led.unique V.apart (V.seen b₀.seen) b.seen (ld₀.mono V.seen) ld
    have b' := b₀.back V b
    obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB dr) V.apart V.true (b₀.1.ext V) b.1
    cases b₀.2.2.2.2.2.1.symm.trans b'.2.2.2.2.2.1
    exact ph.tagged _ _ _ _ _ _ _ _ X v y s b' (e ▸ ld₀) sp
  · obtain ⟨o, root, v, H, p₁, p₂, p₃, p₄, p₅, p₀, p₆⟩ := rn.base rid j p u
    refine ⟨o, root, v, H, p₁, p₂, p₃.ext V, p₄, p₅, p₀, fun f => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, q₀, fun v' o' H' a e₁ e₂ e₃ e₄ => q₃ v' o' H' (h.at_old V (e₃.resolve_left e₂).1 a) e₁ e₂ e₃ e₄, ?_⟩
    by_cases bt : ¬ isBatch o.t
    · rw [if_pos bt] at q₄ ⊢; exact q₄
    rw [if_neg bt] at q₄ ⊢
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₀, s₃, s₄⟩ := q₄
      refine ⟨r, list, th, V.seen s₁, s₂, s₀, fun f v₀ o' th' H' a ts msg b bg => s₃ f v₀ o' th' H' a ts msg (h.begun_old V bg b) bg, ?_⟩
      refine (congrArg (Mirror w.z _ _ _ · p _) (funext fun τ => propext ?_)).mpr s₄
      refine ⟨fun ⟨f, v₀, ts, msg, bg, o, mτ⟩ => ⟨f, v₀, ts, msg, bg, ?_, mτ⟩, fun ⟨f, v₀, ts, msg, bg, o, mτ⟩ => ⟨f, v₀, ts, msg, bg, V.seen o, mτ⟩⟩
      obtain ⟨_, _, _, _, _, _, _, b, -⟩ := h.begun_began bg
      exact V.apart.eq (V.seen b.seen) o ▸ b.seen
    · exact ⟨fun f v₀ o' th' H' a ts msg b bg => q₄.1 f v₀ o' th' H' a ts msg (h.begun_old V bg b) bg, q₄.2⟩
  · obtain ⟨⟨nonces, p₁⟩, p₂, p₃, p₄⟩ := rn.roots rid t root u
    exact ⟨⟨nonces, V.seen p₁⟩, p₂, V.later.ran p₃, p₄⟩
  · obtain ⟨v₀, o, th, H, a, ts, msg, Y, b, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₅, q₆, q₇⟩ := pd.record v j f u
    exact ⟨v₀, o, th, H, a, ts, msg, Y, b, p₁.ext V, p₂, p₃.grow V.seen, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃,
      fun y Y' e => ⟨V.seen (q₅ y Y' e).1, (q₅ y Y' e).2⟩, q₆.ext V, fun l => ⟨fun q c u' => (line j q c u').2 v v₀ o th H a ts msg Y
        (by rw [show (w.ext N L dS dB dr).B.spoke.lookup (v, j) = _ from u]; rfl) (p₁.ext V) (p₃.grow V.seen) l, fun v' Y' sm s =>
        (q₇ (l.ext V)).2 v' Y' (h.summed_old V (V.seen p₁.seen) s sm) s⟩⟩
  · exact (pd.uses y u).imp_left fun ⟨rid, k, p₁, p₂⟩ => ⟨rid, k, p₁, V.seen p₂⟩
  · obtain ⟨j, o, th, H, a, p₁, p₂⟩ := pd.named rid v u
    exact ⟨j, o, th, H, a, p₁.ext V, p₂⟩
/-- The stores stay if no share is stored. -/
theorem Inv.stores_ext (h : w.Inv m) (r₀ : ∀ j, (dS j).named = (w.S.desk j).named) (r' : ∀ j, (dB j).named = (w.B.desk j).named)
    (no : ∀ key, Stored L key → Stored w.S.log key) : (w.ext N L dS dB dr).Stores := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₇, a₈⟩ := h.stores
  have r (j) : (dS j).records = (w.S.desk j).records := by rw [Desk.records, r₀]; rfl
  refine ⟨fun j => ?_, fun j hj y u => ?_, fun key u => ?_, fun j hj y u => a₄ j hj y (r j ▸ u), fun j hj k hk y u y' u' => a₅ j hj k hk y (r j ▸ u) y' (r k ▸ u'),
    a₇, fun rid u => let ⟨t, root, a, b, c⟩ := a₈ rid u; ⟨t, root, a, b, fun j mj => let ⟨o, v, H, d, e⟩ := c j mj; ⟨o, v, H, d.ext V, e⟩⟩⟩
  · show ((dB j).named.map _) = (dS j).named.map _; rw [r₀, r']; exact a₁ j
  · obtain ⟨b, o, v, H, c, d⟩ := a₂ j hj y (r₀ j ▸ u); exact ⟨V.later.stored b, o, v, H, c.ext V, d⟩
  · obtain ⟨j, hj, y, b, c⟩ := a₃ key (no key u); exact ⟨j, hj, y, (r j).symm ▸ b, c⟩
/-- The names, if no ciphertext is sent. -/
theorem Inv.names_ext (h : w.Inv m) (e₁ : N.sends = w.s.sends) (e₂ : N.early = w.s.early)
    (took : ∀ c v, (.inr (.inr (.inl c)), v) ∈ N.seen → (.inr (.inr (.inl c)), v) ∈ w.s.seen ∨ ∀ j, c j ∈ N.took) (tk : w.s.took ⊆ N.took)
    (kinds : ∀ y ∈ N.kinds, y ∈ w.s.kinds ∨ Kind N.seen y.1 y.2)
    (roles : ∀ y ∈ N.roles, y ∈ w.s.roles ∨ ∃ t nonces, (.inl (.rid t nonces), y.1) ∈ N.seen ∧ y.2 = t.receivers) : let w' := w.ext N L dS dB w.B.drawn
    (∀ y ∈ N.names, y ∈ w.s.names ∨ ∃ i j o, w'.At i o o.x.th [] ∧ isBatch o.t ∧ y = ((o.x.rid, pairOf i j), o.ring j)) →
    (∀ y ∈ N.truth, y ∈ w.s.truth ∨ ∃ i j o, w'.At i o o.x.th [] ∧ ¬ isBatch o.t ∧ j ∉ G.corrupt ∧ y = ((o.x.rid, pairOf i j), o.ring j) ∧
      w'.s.Hint i j (o.ring j) o.x.rid) →
    (∀ y ∈ N.offs, y ∈ w.s.offs ∨ ∃ i j o, w'.At i o o.x.th [] ∧ ¬ isBatch o.t ∧ j ∉ G.corrupt ∧ y = (o.x.rid, pairOf i j, o.ring j) ∧
      (N.early = false → ¬ w'.s.Hint i j (o.ring j) o.x.rid)) → w'.Names := by
  intro w' names truth offs
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, ar, al, a₀, tl⟩ := h.names
  refine ⟨a₁, a₂, fun j u t pt src z e => ⟨V.seen (a₃ j u t pt src z e).1, fun i c => ⟨((a₃ j u t pt src z e).2 i c).1.mono V.seen, ?_⟩⟩, fun y u => ?_,
    fun c v u j => (took c v u).elim (fun u => tk (a₅ c v u j)) (· j), fun y u => (kinds y u).elim (fun u => (a₆ y u).mono V.seen) id,
    fun y u => (names y u).elim (fun u => let ⟨i, j, o, a, b⟩ := a₇ y u; ⟨i, j, o, a.ext V, b⟩) id,
    fun y u => (truth y u).elim (fun u => let ⟨i, j, o, a, b, c, d, e⟩ := a₈ y u; ⟨i, j, o, a.ext V, b, c, d, hint_ext V e⟩) id,
    fun y u => (offs y u).elim (fun u => ?_) id,
    fun y u => (roles y u).elim (fun u => let ⟨t, n, a, b⟩ := ar y u; ⟨t, n, V.seen a, b⟩) id,
    fun y u => let ⟨i, j, o, th, H, a, b, c, d, e⟩ := al y u; ⟨i, j, o, th, H, a.ext V, b, c, d, e.ext V⟩, fun y u => (a₀ y u).imp_left fun ⟨t, n, a⟩ => ⟨t, n, V.seen a⟩, tl⟩
  · show (N.sends.lookup _).isSome; rw [e₁]; exact ((a₃ j u t pt src z e).2 i c).2
  · obtain ⟨a, x, b, c, z, d, e⟩ := a₄ y (e₁ ▸ u); exact ⟨a, x, V.seen b, c, z, d.mono V.seen, e⟩
  · obtain ⟨i, j, o, a, b, c, d, e⟩ := a₉ y u
    refine ⟨i, j, o, a.ext V, b, c, d, fun f ⟨t, n, r, k⟩ => e (e₂ ▸ f) ?_⟩
    obtain ⟨n₀, -, -, r₀, -⟩ := a.named
    obtain ⟨rfl, rfl⟩ := Hashed.rid.inj (V.apart.eq (V.seen r₀) r)
    refine ⟨_, _, r₀, k.imp_right fun ⟨h', c', x, s₁, ky, s₂⟩ => ?_⟩
    have s₂' : _ ∈ w.s.sends := e₁ ▸ (show _ ∈ N.sends from s₂)
    obtain ⟨-, z, s₃, -⟩ := a₄ _ s₂'
    have := (V.true.1 _ s₁).trans (V.true.1 _ (V.seen s₃)).symm
    exact ⟨h', c', x, (show n₀ j = z from this) ▸ s₃, ky, s₂'⟩
end
/-- The names, if only hashes of inputs other than ciphertexts are added. -/
theorem Inv.names_hashed (h : w.Inv m) {new L dS dB} (V : w.Wider (hashed w.s new) L dS) (no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new) :
    (w.ext (hashed w.s new) L dS dB w.B.drawn).Names :=
  h.names_ext V rfl rfl (fun c v u => .inl ((List.mem_append.1 u).resolve_left (no c v))) (fun _ => id) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) fun _ => .inl

/-! ## A process leaves its desk and comes back -/
theorem Shifted.mend {o a'} (h : w.Shifted o a') (b : Books W) (i : Party G) : w.Shifted o (b.mended i a') := fun k c u => by
  obtain ⟨c', u', rfl⟩ := Option.map_eq_some_iff.1 (show a'.proc.memory.batch.map _ = some c from u)
  exact h k c' u'
theorem ProcOk.mended {a a'} (h : w.ProcOk i a a') (b : Books W) : w.ProcOk i a (b.mended i a') :=
  ⟨h.1.mended b, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun l => (h.2.2.2.2.2 l).imp_right fun ⟨o, H, p₁, p₂, p₃, p₄⟩ => ⟨o, H, p₁, p₂, p₃.mend b i, p₄⟩⟩
abbrev mendedDesk (w : Both W) (i : Party G) : Desk G := { w.B.desk i with procs := fun q => ((w.B.desk i).procs q).map (w.B.mended i) }
/-- The desk d with process p set and the records y added. -/
abbrev placed (d : Desk G) (p : ℕ) (a : Option (Seat G)) (y : Option (Bytes × Record G) := none) : Desk G :=
  { d with named := d.named ++ y.toList, procs := update d.procs p a }
/-- The logs grow, the shadows of i take the open messages, process p of i leaves both desks, and the records y and y' are added. -/
def grown (w : Both W) (i : Party G) (p : ℕ) (N : Notes G) (e : Event (layered W)) (y y' : Option (Bytes × Record G) := none) : Both W :=
  w.ext N (w.S.log.add e) (update w.S.desk i (placed (w.S.desk i) p none y)) (update w.B.desk i (placed (w.mendedDesk i) p none y')) w.B.drawn
theorem recs_placed (d : Party G → Desk G) (a y j) : (d j).named <+: (update d i (placed (d i) p a y) j).named := by
  by_cases c : j = i
  · subst c; rw [update_self]; exact List.prefix_append ..
  · rw [update_of_ne c]
theorem recs_same (d : Party G → Desk G) {d' : Desk G} (e : d'.named = (d i).named) (j) : (update d i d' j).named = (d j).named := by
  by_cases c : j = i
  · subst c; rw [update_self, e]
  · rw [update_of_ne c]
/-- Both desks of i change alike, with processes that were there before. -/
theorem Inv.desks (h : w.Inv m) {N L dr} {d d' : Desk G} (V : w.Wider N L (update w.S.desk i d)) : let w' := w.ext N L (update w.S.desk i d) (update w.B.desk i d') dr
    w'.Names → w'.Stores → (d'.armed = d.armed ∧ ∀ r ∈ d.armed, w'.Did i r) →
    (∀ q, d.procs q = none ∧ d'.procs q = none ∨ ∃ q', d.procs q = (w.S.desk i).procs q' ∧ d'.procs q = (w.mendedDesk i).procs q') → w'.Inv m := by
  intro w' nm sto arm old
  refine h.ext V nm sto (fun j => ?_) (fun j hj q => ?_) fun j q a u => ?_
  · by_cases c : j = i
    · subst c; simp only [update_self]; exact arm
    · simp only [update_of_ne c]; exact ⟨(h.static.armed j).1, fun r u => ((h.static.armed j).2 r u).ext V⟩
  · by_cases c : j = i
    swap; · simp only [update_of_ne c]; exact (h.procs j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.ext V⟩
    subst c; simp only [update_self]
    obtain n | ⟨q', e, e'⟩ := old q
    · exact .inl n
    rw [e, e']
    exact (h.procs j hj q').imp (fun u => by simp [u.1, u.2]) fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, _, p₁, by simp only [p₂]; rfl, (p₃.mended _).ext V⟩
  · by_cases c : j = i
    swap; · exact h.descends V (q := q) (by simpa only [update_of_ne c] using u)
    subst c; rw [update_self] at u
    obtain n | ⟨q', e, -⟩ := old q
    · cases n.1.symm.trans u
    exact h.descends V (e ▸ u)
theorem Inv.grow (h : w.Inv m) {N e y y'} (V : w.Wider N (w.S.log.add e) (update w.S.desk i (placed (w.S.desk i) p none y)))
    (nm : (w.grown i p N e y y').Names) (sto : (w.grown i p N e y y').Stores) : (w.grown i p N e y y').Inv m :=
  h.desks V nm sto ⟨(h.static.armed i).1, fun r u => ((h.static.armed i).2 r u).ext V⟩ fun q => by
    by_cases c : q = p
    · subst c; exact .inl ⟨update_self .., update_self ..⟩
    · exact .inr ⟨q, update_of_ne c .., update_of_ne c ..⟩
theorem stored_step {L : Log (layered W)} {x} {y : Said G} (n : y.stored = none) (key) (u : Stored (L.add (.step i run x y [])) key) : Stored L key := by
  obtain ⟨j, r, x', y', n', a, b⟩ := u
  rcases List.mem_cons.1 a with a | a
  · cases a; cases n.symm.trans b
  · exact ⟨j, r, x', y', n', a, b⟩
theorem Inv.stores_grown (h : w.Inv m) {N x} {y : Said G} (V : w.Wider N (w.S.log.add (.step i run x y [])) (update w.S.desk i (placed (w.S.desk i) p none)))
    (n : y.stored = none) : (w.grown i p N (.step i run x y [])).Stores :=
  h.stores_ext V (recs_same _ (List.append_nil _)) (recs_same _ (List.append_nil _)) (stored_step n)
/-- A step that stores nothing and adds only hashes, none of ciphertexts. -/
theorem Inv.grow_hashed (h : w.Inv m) {new x} {y : Said G} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new)
    (n : y.stored = none) : w.Wider (hashed w.s new) (w.S.log.add (.step i run x y [])) (update w.S.desk i (placed (w.S.desk i) p none)) ∧
      (w.grown i p (hashed w.s new) (.step i run x y [])).Inv m :=
  have V := h.wider A tr (later_step ..) (recs_placed _ _ _)
  ⟨V, h.grow V (h.names_hashed V no) (h.stores_grown V n)⟩
/-- Process p of i joins both desks. -/
def seated (w : Both W) (i : Party G) (p : ℕ) (a a' : Seat G) : Both W := { w with
  S := { w.S with desk := update w.S.desk i { w.S.desk i with procs := update (w.S.desk i).procs p (some a) } }
  B := { w.B with desk := update w.B.desk i { w.B.desk i with procs := update (w.B.desk i).procs p (some a') } } }
theorem Inv.seat (h : w.Inv m) (A : w.s.seen.Apart) (hi : i ∉ G.corrupt) {a a'} (ok : w.ProcOk i a a') (line : w.Descends i a) : (w.seated i p a a').Inv m := by
  let dS := update w.S.desk i { w.S.desk i with procs := update (w.S.desk i).procs p (some a) }
  let dB := update w.B.desk i { w.B.desk i with procs := update (w.B.desk i).procs p (some a') }
  have r : ∀ j, (dS j).named = (w.S.desk j).named := recs_same _ rfl
  have V : w.Wider (hashed w.s []) w.S.log dS := h.wider A ⟨nofun, nofun⟩ (.refl _) fun j => r j ▸ List.prefix_refl _
  have e : w.seated i p a a' = w.ext (hashed w.s []) w.S.log dS dB w.B.drawn := by
    simp only [seated, ext, dS, dB, List.nil_append]; rw [h.static.log]; congr 1
  rw [e]
  refine h.ext V (h.names_hashed V nofun) (h.stores_ext V r (recs_same _ rfl) fun _ => id) (fun j => ?_) (fun j hj q => ?_) fun j q c u => ?_
  · have := h.static.armed j
    by_cases c : j = i
    · subst c; simp only [dS, dB, update_self]; exact ⟨this.1, fun r u => (this.2 r u).ext V⟩
    · simp only [dS, dB, update_of_ne c]; exact ⟨this.1, fun r u => (this.2 r u).ext V⟩
  · have old : _ ∨ ∃ c c', (w.S.desk j).procs q = some c ∧ (w.B.desk j).procs q = some c' ∧ (w.ext _ _ dS dB w.B.drawn).ProcOk j c c' :=
      (h.procs j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.ext V⟩
    by_cases c : j = i
    swap; · simp only [dS, dB, update_of_ne c]; exact old
    subst c; simp only [dS, dB, update_self]
    by_cases c : q = p
    · subst c; exact .inr ⟨a, a', update_self .., update_self .., ok.ext V⟩
    · simp only [update_of_ne c]; exact old
  · by_cases e : j = i
    swap; · simp only [dS, update_of_ne e] at u; exact h.descends V u
    subst e; simp only [dS, update_self] at u
    by_cases e : q = p
    · subst e; rw [update_self] at u; cases u
      exact line.ext V h
    · rw [update_of_ne e] at u; exact h.descends V u

/-! ## Chains of hashes -/
section
variable {g j j' k : Party G} {o o' : Origin G} {v v' : Dig} {H H' : Path G}
theorem Inv.met (h : w.Inv m) (l v j k c) : w.s.Met l v j k c ↔ w.B.Met l v j k c := by
  refine ⟨fun ⟨x, a, b⟩ => let ⟨f, c, d⟩ := h.seals.ring _ x a; ⟨f, c, d ▸ b⟩, fun ⟨f, a, b⟩ => ?_⟩
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((h.seals.gave l v j).2 (by rw [Books.Gave, a]; rfl))
  obtain ⟨f', c, d⟩ := h.seals.ring _ x e
  cases a.symm.trans c
  exact ⟨x, e, d ▸ b⟩
theorem Inv.out (h : w.Inv m) (l v S j κ) : w.s.Out l v S j κ ↔ w.B.Out l v S j κ := forall₂_congr fun _ _ => h.met ..
theorem Open.gave (op : w.Open j o v H) (ne : H ≠ []) (hg : g ∈ tagging o.t (H.length + 1) \ G.corrupt) : w.B.Gave .view v g := by
  obtain ⟨a, b⟩ := op.resolve_left ne
  by_cases c : g = j
  · exact c ▸ a
  · obtain ⟨x, e, -⟩ := b g (mem_sdiff.2 ⟨mem_erase.2 ⟨c, (mem_sdiff.1 hg).1⟩, (mem_sdiff.1 hg).2⟩)
    rw [Books.Gave, e]; rfl
/-- A party that sealed on a hash stands there. -/
theorem Inv.gave_at (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) (u : w.B.Gave .view v g) :
    ∃ o' H', w.At g o' v H' ∧ o'.t = o.t ∧ o'.x.rid = o.x.rid ∧ H'.length = H.length ∧ w.Passed g o' H' ∧ w.Says o' H' ∧
      w.s.formed.lookup (.view, v, g) = some (tagging o.t (H.length + 1), o'.ring) := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨o₀, r, H₀, a₀, ps, -, st, -, -, -, -, -, -, -, -, -, hd, -⟩ := h.records.view v g f u
  obtain ⟨e₁, e₂, -, -, len, -⟩ := a₀.across A a
  exact ⟨o₀, _, a₀, e₁, e₂, len, ps, st, e₁ ▸ len ▸ hd.1⟩
/-- Two open hashes of one depth in a session are equal if a good party tags at this depth: Lemma 2. -/
theorem Inv.chain (h : w.Inv m) (A : w.s.seen.Apart) (hg : g ∈ tagging o.t (H.length + 1) \ G.corrupt) (ln : w.Line g o.x.rid)
    (a : w.At j o v H) (a' : w.At j' o' v' H') (e : o'.x.rid = o.x.rid) (len : H'.length = H.length) (ne : H ≠ [])
    (op : w.Open j o v H) (op' : w.Open j' o' v' H') : v' = v := by
  have et := (a'.rid A a e).1
  have g₁ := op.gave ne hg
  have g₂ := op'.gave (fun c => ne (List.length_eq_zero_iff.1 (by rw [← len, c]; rfl))) (g := g) (by rw [et, len]; exact hg)
  obtain ⟨o₁, H₁, a₁, -, e₁, l₁, -⟩ := h.gave_at A a g₁
  obtain ⟨o₂, H₂, a₂, -, e₂, l₂, -⟩ := h.gave_at A a' g₂
  exact h.records.line g v o₁ H₁ v' o₂ H₂ (e₁ ▸ ln) g₁ g₂ a₁ a₂ (by rw [e₁, e₂, e]) (by omega)
theorem batch_iff {t : Task G} : isBatch t ↔ ∃ S key K, t = .batch S key K := by cases t <;> simp [isBatch]
theorem At.admits (a : w.At j o v H) (b : isBatch o.t) : Admits o.x.i (mine o.recs o.x.i) o.t := Core.admits b a.2.2.1 a.mem
theorem mates_batch {t : Task G} (b : isBatch t) (i) : mates i t = ∅ := by obtain ⟨_, _, _, rfl⟩ := batch_iff.1 b; rfl
/-- A batch whose good signer has disclosed has no open hash at the commit round or after it. -/
theorem Inv.early (h : w.Inv m) (A : w.s.seen.Apart) (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (a : w.At j o v H) (ne : H ≠ [])
    (op : w.Open j o v H) (f : w.B.Gave .failed o.x.rid g) : H.length + 1 < lockAt o.t := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨o₀, v₀, H₀, a₀, b₀, e₀, -, s₀, p₀, c₀, -, -, -, bd, -⟩ := h.records.fail o.x.rid g y u
  have et := (a₀.rid A a e₀).1
  have gv := op.gave ne (g := g) (by
    rw [tagging_batch (et ▸ b₀)]; exact mem_sdiff.2 ⟨OnBytes.Core.Both.signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩)
  obtain ⟨o₁, H₁, a₁, -, e₁, l₁, -⟩ := h.gave_at A a gv
  have le := bd ln v o₁ H₁ gv a₁ e₁
  rw [Both.A, run_batch b₀] at p₀ c₀
  obtain ⟨s₁, s₂, -⟩ := OnBytes.Core.Sent.stage (a₀.admits b₀) ((sent_batch b₀).1 s₀)
  rw [show (flat H₀).length = H₀.length from List.length_map _, et] at s₁ s₂
  have n₁ : ¬ lockAt o.t < H₀.length + 1 := fun c => by have := s₁.2 c; rw [← et, p₀] at this; cases this
  have n₂ : H₀.length + 1 ≠ lockAt o.t := fun c => c₀ (et ▸ s₂.2 c)
  omega
/-- All who sealed on a hash did so under one label and among one set, and each party with one ring. -/
theorem Inv.agreed (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) :
    (∀ y ∈ w.s.formed, y.1.2.1 = v → y.1.1 = .view ∧ y.2.1 = tagging o.t (H.length + 1) ∧ (y.1.2.2 = j → y.2.2 = o.ring) ∧ y.2.2.new = o.ring.new) ∧
    (isBatch o.t → ∀ y ∈ w.s.formed, y.1.2.1 = o.x.rid → y.1.1 = .failed ∧ y.2.1 = o.t.parties ∧ (y.1.2.2 = j → y.2.2 = o.ring) ∧ y.2.2.new = o.ring.new) := by
  have gave {l v j S} (u : ((l, v, j), S) ∈ w.s.formed) : w.B.Gave l v j := (h.seals.gave l v j).1 (by rw [Mid.Gave, h.seals.formed _ u]; rfl)
  have fail {rid j S} (u : ((.failed, rid, j), S) ∈ w.s.formed) : ∃ o v H, w.At j o v H ∧ o.x.rid = rid ∧ S = (o.t.parties, o.ring) := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (gave u)
    obtain ⟨o₀, v₀, H₀, a₀, -, e₀, -, -, -, -, -, -, hd, -⟩ := h.records.fail rid j y e
    exact ⟨o₀, v₀, H₀, a₀, e₀, Option.some.inj ((h.seals.formed _ u).symm.trans hd.1)⟩
  refine ⟨fun ⟨⟨l, v', j'⟩, S⟩ u e => ?_, fun b ⟨⟨l, v', j'⟩, S⟩ u e => ?_⟩ <;> obtain rfl : v' = _ := e <;> cases l
  · obtain ⟨o₁, H₁, a₁, et, -, -, -, -, e⟩ := h.gave_at A a (gave u)
    cases (h.seals.formed _ u).symm.trans e
    exact ⟨rfl, rfl, fun c => by cases c; rw [(a₁.same A h.static.seen a).1], by rw [a₁.new, a.new, et]⟩
  · obtain ⟨o₀, v₀, H₀, a₀, e₀, -⟩ := fail u
    obtain ⟨_, -, -, r, -⟩ := a₀.named
    exact (a.ne_rid A (e₀ ▸ r)).elim
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (gave u)
    obtain ⟨o₀, r, H₀, a₀, -⟩ := h.records.view _ j' f e
    obtain ⟨_, -, -, r, -⟩ := a.named
    exact (a₀.ne_rid A r).elim
  · obtain ⟨o₀, v₀, H₀, a₀, e₀, rfl⟩ := fail u
    have := a.rid A a₀ e₀.symm
    exact ⟨rfl, by rw [this.1], fun c => (((this.2 c.symm).2.2.2 b).1).symm, by rw [a₀.new, a.new, this.1]⟩
theorem Inv.agrees (hG : G.Ok) (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) :
    (j ∈ tagging o.t (H.length + 1) → w.s.Agrees .view v (tagging o.t (H.length + 1)) j o.ring) ∧ (isBatch o.t → w.s.Agrees .failed o.x.rid o.t.parties j o.ring) :=
  have inj := a.new ▸ number_injOn hG a.2.2.1
  ⟨fun u => ⟨(h.agreed A a).1, u, inj.mono (coe_subset.2 tagging_sub)⟩,
    fun b => ⟨(h.agreed A a).2 b, everyone_batch b ▸ a.2.2.2.1, inj.mono (coe_subset.2 subset_union_left)⟩⟩
theorem _root_.MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Tied.kept {g : Fix G} {l n κ} (h : Tied W g l n κ o v H) (u : k ∉ mates o.x.i o.t) : o.ring k = κ k := by
  induction h with
  | batch _ _ _ e => rw [e]
  | key _ _ _ _ _ _ _ _ _ _ _ e => rw [e]; exact if_neg u
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
/-- Two parties that read one sharing hold one name for their stored key. -/
theorem Inv.ring_old (h : w.Inv m) (a : w.At j o v H) (a' : w.At k o' v' H') (e : o'.t = o.t) (pj : j ∈ o.t.parties) (pk : k ∈ o.t.parties) (ne : j ≠ k)
    (key : (keyIn o.t).isSome) (u : k ∉ mates j o.t) (u' : j ∉ mates k o.t) : o.ring k = o'.ring j := by
  obtain ⟨rfl, hj, -, -, ⟨κ, r, t⟩, -⟩ := a
  obtain ⟨rfl, hk, -, -, ⟨κ', r', t'⟩, -⟩ := a'
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 key
  rw [e] at r'
  rw [t.kept u, t'.kept (e ▸ u')]
  obtain ⟨z, mz, ez⟩ := heldIn_mem r pj ey; obtain ⟨z', mz', ez'⟩ := heldIn_mem r' pk ey
  exact (ez _).trans ((h.stores.rings _ hj _ hk _ mz _ mz' rfl ne).trans (ez' _).symm)
theorem Inv.ring_batch (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) (a' : w.At k o' v' H') (e : o'.x.rid = o.x.rid) (b : isBatch o.t) (ne : j ≠ k) :
    o.ring k = o'.ring j := by
  have et := (a'.rid A a e).1
  refine h.ring_old a a' et (everyone_batch b ▸ a.2.2.2.1) (everyone_batch b ▸ et ▸ a'.2.2.2.1) ne ?_ (by simp [mates_batch b]) (by simp [mates_batch b])
  obtain ⟨_, _, _, c⟩ := batch_iff.1 b; rw [c]; rfl
end
/-- One context serves one session. -/
theorem Context.rid (A : w.s.seen.Apart) {j k o o' v th th' H H'} (a : w.At j o th H) (a' : w.At k o' th' H') (c : w.Context v o th) (c' : w.Context v o' th') :
    o.x.rid = o'.x.rid := by
  rcases c with ⟨_, c⟩ | ⟨_, _, _, _, c, s⟩ <;> rcases c' with ⟨_, c'⟩ | ⟨_, _, _, _, c', s'⟩
  · exact (deposit_eq A c c').1
  · exact (s'.ne_deposit A c' c).elim
  · exact (s.ne_deposit A c c').elim
  · obtain ⟨-, rfl, -⟩ := Summed.unique A c c' s s'
    exact (a.across A a').2.1
/-- The names under which pads of a context were read are those of each party of its batch. -/
theorem Inv.laned (h : w.Inv m) (A : w.s.seen.Apart) {o v th H} (a : w.At i o th H) (b : isBatch o.t) (c : w.Context v o th) {j y}
    (e : ((v, pairOf i j), y) ∈ w.s.lanes) : y = o.ring j := by
  obtain ⟨i', j', o', th', H', a', -, -, e', c'⟩ := h.names.lanes _ e
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
  have e₂ := c.rid A a a' c'
  have e₃ := (Prod.mk.inj e₁).2
  by_cases n : i' = i
  · subst n
    rw [(((a.rid A a' e₂).2 rfl).2.2.2 b).1]
    rcases pair_ends e₃ with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases pair_ends e₃ with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    exacts [(n rfl).elim, (h.ring_batch A a a' e₂.symm b (Ne.symm n)).symm]
/-- So after the names of i are laid, the first name of each pair of i is that of i. -/
theorem Inv.lay_lookup (h : w.Inv m) (A : w.s.seen.Apart) {o v th H S j} (a : w.At i o th H) (b : isBatch o.t) (c : w.Context v o th) (mj : j ∈ others S i) :
    (w.s.lay i o.ring v S).lanes.lookup (v, pairOf i j) = some (o.ring j) := by
  have mem : ((v, pairOf i j), o.ring j) ∈ (w.s.lay i o.ring v S).lanes := List.mem_append_right _ (List.mem_map.2 ⟨j, mj, rfl⟩)
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (show ((w.s.lay i o.ring v S).lanes.lookup (v, pairOf i j)).isSome from List.lookup_isSome_iff.2 ⟨_, mem, by simp⟩)
  rw [e]
  rcases List.mem_append.1 (OnBytes.Core.lookup_mem e) with u | u
  · rw [h.laned A a b c u]
  · obtain ⟨k, -, u⟩ := List.mem_map.1 u
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj u
    rcases pair_ends (Prod.mk.inj e₁).2 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
/-- The parties of which one must be good. -/
abbrev eligible (t : Task G) : Finset (Party G) := if t matches .batch .. then t.signers else everyone t
theorem good_party {L : Log (layered W)} (bad : ∀ i, L.Corrupt i ↔ i ∈ G.corrupt) {t rid} (b : Budget L) (r : Ran L t rid) :
    ∃ g ∈ eligible t \ G.corrupt, (ages L g rid).Nodup :=
  let ⟨g, mg, c, nd⟩ := b t rid r; ⟨g, mem_sdiff.2 ⟨mg, fun u => c ((bad g).2 u)⟩, nd⟩
theorem ran_step {L : Log (layered W)} {x} {y : Said G} {t rid n} (e : y.mark = some (t, rid, n)) : Ran (L.add (.step i run x y [])) t rid :=
  ⟨i, run, x, y, n, [], .head _, e⟩
/-- Other uses of contexts, first contexts of deposits and names of pads. -/
abbrev laid (w : Both W) (uses : List (Dig × (Dig ⊕ Finset (Party G) × (ℕ × ℕ) × Bool))) (named : List (Dig × Dig))
    (lanes : List ((Dig × Party G × Party G) × Option (Handle G))) : Both W := { w with s := { w.s with uses := uses, named := named, lanes := lanes } }
theorem Inv.lay (h : w.Inv m) {uses named lanes} (sub : w.s.uses ⊆ uses)
    (hu : ∀ y ∈ uses, y ∈ w.s.uses ∨ (∃ rid masked, y.2 = .inl rid ∧ (.inl (.deposit rid masked), y.1) ∈ w.s.seen) ∨
      ∃ j f S n own, y.2 = .inr (S, n, own) ∧ w.B.spoke.lookup (y.1, j) = some f ∧ S = f.1.proc.t.signers ∧ ∃ b ∈ f.1.proc.memory.phases (f.2.1 + 1),
        n = sizeOf f.1.proc.t (attemptsOf b) (stepOf b) ∧ own = (stepOf b matches .accept _))
    (hn : ∀ rid v, named.lookup rid = some v → w.s.named.lookup rid = some v ∨ ∃ j o th H a, w.At j o th H ∧ w.Passed j o H ∧ isBatch o.t ∧ o.x.rid = rid ∧
      (w.A o H).2.phases 0 = some a ∧ ready (w.A o H).2 ∧ v = base w.g (.hash (.deposit rid (slotted (maskedOf a)))))
    (hl : ∀ y ∈ lanes, y ∈ w.s.lanes ∨ ∃ i j o th H, w.At i o th H ∧ isBatch o.t ∧ j ≠ i ∧ y = ((y.1.1, pairOf i j), o.ring j) ∧ w.Context y.1.1 o th) :
    (w.laid uses named lanes).Inv m :=
  { static := { h.static with }, stores := { h.stores with }, seals := { h.seals with }, records := { h.records with }, tags := { h.tags with }
    phases := { h.phases with }, runs := { h.runs with }, procs := h.procs
    names := { h.names with lanes := fun y u => (hl y u).elim (h.names.lanes y) id }
    pads := { h.pads with
      record := fun v j f u => let ⟨v₀, o, th, H, a, ts, msg, Y, b, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := h.pads.record v j f u
        ⟨v₀, o, th, H, a, ts, msg, Y, b, p₁, p₂, p₃, p₄, p₅, p₆, sub p₇, p₈⟩
      uses := fun y u => (hu y u).elim (h.pads.uses y) id
      named := fun rid v u => (hn rid v u).elim (h.pads.named rid v) id } }
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
