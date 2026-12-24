import Graupel.Proof.LastMessage.QuietHanded
import Graupel.Proof.Strong.Box
open Graupel.Proof.Commit Graupel.Proof.Up
/-! # Graupel: what a request changes below the members' public work, with the notes of the layer guard -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val once)
open Common (Game Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Top Caps Yields Output ballsOf)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends added)
open Graupel.Proof.Two.Up.Held (Rosters Look Disks Ask handing)
open Graupel.LastMessage (Does sideOk onLeft Watched)
open Graupel.OneMore (Tally Picked guard guarding marking askTop askHash)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
open Graupel.LastMessage (Made Step exactOp answer_step does_looks does_opening does_read does_lot exactAsk)
variable {E : Engine} {S : Up.Setup E} {C : Caps} {α : Type} (G : Ground C S)

abbrev Marked (C : Caps) (S : Up.Setup E) : Type := (Up.Table E × Late C S) × Noted S
abbrev PN := Up.beside G.own G.noting
/-- The host of the steps on secrets, with the notes. -/
def HN : (y : Op C S ⊕ Empty) → Marked C S → PMF (Two Op.Reply Nothing y × Marked C S)
  | .inl x, t => (lawWith G.PN (imitating G.R G.N t.1.1 x t.1.2) t.2).map fun r => (r.1.1, (t.1.1, r.1.2), r.2)
  | .inr e, _ => e.elim
def bare (t : Marked C S) : Right C S := (t.1, t.2.2)
theorem pn_proj (y) (s : Noted S) : G.PR y s.2 = (G.PN y s).map fun r => (r.1, r.2.2) := by
  rcases y with x | z
  · exact (PMF.map_id _).symm.trans (PMF.map_comp (fun r : x.Reply × Summed S => (r.1, (s.1.1, G.noteOf s.1.1 s.1.2 x r.1), r.2))
      (G.PR (.inl x) s.2) fun r => (r.1, r.2.2)).symm
  · exact (PMF.pure_map (fun r : _ × Noted S => (r.1, r.2.2)) (G.own z, s)).symm
theorem hn_proj (y) (t : Marked C S) : G.HR y (bare t) = (G.HN y t).map fun r => (r.1, bare r.2) := by
  rcases y with x | e
  swap; · exact e.elim
  refine Sign.Once.pmf_ext fun F => ((val_call G.HR (Sum.inl x) (fun a t => F (a, t)) _).symm.trans (G.right_any ..)).trans ?_
  rw [Hop.val, law_proj Prod.snd G.pn_proj, Hyb.avg_map, Hyb.avg_map]
  exact (Hyb.avg_map (lawWith G.PN (imitating G.R G.N t.1.1 x t.1.2) t.2) (fun r => (r.1.1, (t.1.1, r.1.2), r.2))
    fun b : x.Reply × Marked C S => F (b.1, bare b.2)).symm
/-- The call is no moment and no close. -/
def Mild : Held.Ask S → Prop | .sum (.moment _) .. | .sum (.close ..) .. => False | _ => True
def Same (s s' : Noted S) : Prop := G.Mirror s' ∧ s'.1.2.picks = s.1.2.picks ∧ s'.1.2.locked = s.1.2.locked
abbrev exactly := sideOk (V := Own.Ans (seals C E)) (exactAsk (S := S) (hashOf G.top) G.κ.table.pk)
theorem mild {P : α → Prop} {p : Lower C S α} (u : Does G.exactly (onLeft Mild) P p) {s₀ s} (m : G.Same s₀ s) :
    All G.PN (fun a s => P a ∧ G.Same s₀ s) p s := by
  refine All.does (fun y s c i r hr => ?_) u s m
  rcases y with x | z
  swap; · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨trivial, i⟩
  obtain ⟨a, ⟨b, d⟩, e⟩ := G.noting_step x s i.1 r hr
  refine ⟨?_, a, (b.resolve_right ?_).trans i.2.1, (d.resolve_right ?_).trans i.2.2⟩
  · rcases x with _ | ⟨z | _ | _ | _ | _, k, n⟩ | _ | _ <;> try trivial
    rw [eq_of_heq (e z k n rfl)]
    rcases z with (((y | _) | _) | _) | _ <;> try trivial
    exact fun _ => rfl
  · rintro ⟨_, _, _, _, _, rfl, -⟩; exact c
  · rintro ⟨_, _, _, _, _, rfl, -⟩; exact c
/-- No input for z is new, apart from x by the seat j. -/
def Locks (l l' : Late C S) (new : Option (Input S × _root_.Graupel.Party)) : Prop :=
  ∀ W r ls i ct k, (l'.sent (.z W r ls i ct) k).isSome →
    (l.sent (.z W r ls i ct) k).isSome ∨ new = some (.z W r ls i ct, k)
variable {G} in
theorem locks_note {l : Late C S} {x a u} (n : ∀ W r ls i ct, x ≠ .z W r ls i ct) {new} : Locks l (l.note x a u) new :=
  fun _ _ _ _ _ _ v => .inl (by simp only [Late.note, update_of_ne (n _ _ _ _ _).symm] at v; exact v)
/-- The step opens no commitment to w and sends no last message. -/
def Plain : Op C S → Prop | .opens .. | .close .. => False | _ => True
theorem does_plain (T) (x : Op C S) (l : Late C S) (c : Plain x) : Does G.exactly (onLeft Mild) (fun r =>
    exactOp (hashOf G.top) G.κ.table.pk x r.1 ∧ r.2.content = l.content ∧ Locks l r.2 none) (imitating G.R G.N T x l) := by
  have h' : l.content = l.content ∧ Locks l l none := ⟨rfl, fun _ _ _ _ _ _ => .inl⟩
  cases x with
  | ora z =>
    cases z
    · exact .map (.call (x := Sum.inl (Held.Ask.sum (.ora _) 0 0)) trivial) fun _ u => ⟨u, h'⟩
    · exact .over (does_read ..) fun _ => ⟨trivial, h'⟩
  | pass y =>
    refine .over (.ask (x := Sum.inl y.ask) (by cases y <;> trivial)) fun r => ⟨trivial, ?_⟩
    rcases y with e | q | ⟨p, ρ⟩
    · cases r <;> exact h'
    · cases q <;> first | exact h' | rcases r with _ | _ | _ <;> exact h'
    · cases r <;> exact h'
  | coin r j U =>
    simp only [imitating]
    cases (handle none r).filter _
    exacts [⟨trivial, h'⟩, .over (does_lot ..) fun _ => ⟨trivial, h'⟩]
  | reveal r j U L =>
    simp only [imitating]
    cases handle none r
    · exact ⟨trivial, h'⟩
    refine .bind (P := fun y => y.2.sent = l.sent ∧ y.2.content = l.content) ?_ fun y e => .over ?_ fun r =>
      ⟨trivial, e.2, fun _ _ _ _ _ _ v => .inl (e.1 ▸ v)⟩
    · unfold Late.piece; dsimp only; split_ifs
      · exact (does_looks ..).then fun _ => (Does.ask (x := Sum.inl (Held.Ask.sum (.more _) _ _)) trivial).then fun _ _ => ⟨rfl, rfl⟩
      · exact fun _ => ⟨rfl, rfl⟩
    · unfold State.opens; split; exacts [fun _ => trivial, trivial]
  | test st d seed =>
    refine .over ?_ fun _ => ⟨trivial, h'⟩
    unfold State.test; split_ifs; exacts [trivial, .over (does_read ..) fun _ => trivial]
  | fix a B =>
    simp only [imitating]
    cases a.handle
    exacts [⟨trivial, h'⟩, .over (does_lot ..) fun _ => ⟨trivial, h'⟩]
  | tell a W r o =>
    refine .over ?_ fun u => ⟨trivial, rfl, locks_note fun _ _ _ _ _ e => by cases e⟩
    split_ifs
    exacts [.over (.ask (x := Sum.inl (Held.Ask.sum (.tell _) _ _)) trivial) fun _ => trivial, .sample _]
  | opens => exact c.elim
  | close => exact c.elim
/-- Nothing that the notes read has changed. -/
def Frame (t t' : Marked C S) : Prop := t'.1.1 = t.1.1 ∧ G.Same t.2 t'.2 ∧ t'.1.2.content = t.1.2.content ∧ Locks t.1.2 t'.1.2 none
theorem plain {P : α → Prop} {p : Above C S α} (u : Does (sideOk (exactOp (hashOf G.top) G.κ.table.pk)) (onLeft Plain) P p)
    (t) (m : G.Mirror t.2) : All G.HN (fun a t' => P a ∧ G.Frame t t') p t := by
  refine All.does (I := G.Frame t) (fun y s c i r hr => ?_) u t ⟨rfl, ⟨m, rfl, rfl⟩, rfl, fun _ _ _ _ _ _ => .inl⟩
  rcases y with x | e
  swap; · exact e.elim
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨a, b, d⟩, e⟩ := G.mild (G.does_plain s.1.1 x s.1.2 c) i.2.1 q hq
  exact ⟨a, i.1, e, b.trans i.2.2.1, fun W r ls j ct k v => (d W r ls j ct k v).elim (i.2.2.2 W r ls j ct k) nofun⟩
theorem all_op {x : Op C S} {P : x.Reply → Marked C S → Prop} {t : Marked C S}
    (u : All G.PN (fun q s => P q.1 ((t.1.1, q.2), s)) (imitating G.R G.N t.1.1 x t.1.2) t.2) : All G.HN P (op x) t :=
  All.call (x := Sum.inl x) fun r hr => by
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact u q hq
/-- The contents after seat a opened on W. -/
abbrev filled (l : Late C S) (a : At S) (W : Content S) := update l.content W.toFixed (update (l.content W.toFixed) a.i
  (update (l.content W.toFixed a.i) a.party (some W)))
theorem all_summed (U : Task) (x) (s) (mi : G.Mirror s) : All G.PN
    (fun _ s' => G.Mirror s' ∧ G.Notes s (.sum x U.target fun _ => U.name) s') (Wide.summed (C := C) U x) s :=
  All.call (x := Sum.inl (Held.Ask.sum x U.target fun _ => U.name)) fun r hr =>
    let u := G.noting_step (Held.Ask.sum x U.target fun _ => U.name) s mi r hr; ⟨u.1, u.2.1⟩
/-- The picks after a moment at τ with the message m, if it was made. -/
def Picks (s s' : Noted S) (τ : Sign.Name) (m : Bytes) : Prop := s'.1.2.picks = s.1.2.picks ∨ s.2.1.2.1.t.stage τ = .new ∧
  ∃ p, s'.1.2.picks = update s.1.2.picks τ p ∧ ∀ z ∈ p, z.take 64 = muOf (hashOf G.top) G.κ.table.pk m
theorem all_moment (l : Late C S) (a W m body s) (mi : G.Mirror s) : All G.PN (fun _ s' => G.Mirror s' ∧
    s'.1.2.locked = s.1.2.locked ∧ G.Picks s s' (W.rid G.N, a.i) m) (l.moment G.R G.N a W m body) s := by
  unfold Late.moment; dsimp only
  by_cases u : l.Last G.R (Input.w W.toFixed a.i) a.party
  swap; · rw [if_neg u]; exact All.sample _ fun _ => ⟨mi, rfl, .inl rfl⟩
  rw [if_pos u]
  refine All.bind ((All.does (I := (· = s)) (c := onLeft fun _ => False) (ok := G.exactly) ?_ (does_looks ..) s rfl).mono ?_)
  · rintro (x | z) _ c rfl r hr
    · exact c.elim
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨trivial, rfl⟩
  rintro y _ ⟨-, rfl⟩
  refine All.bind ((G.all_summed _ _ _ mi).mono fun r s' ⟨m', b, d⟩ => All.pure ⟨m', d.resolve_right ?_, b.imp_right ?_⟩)
  · rintro ⟨_, _, _, _, _, ⟨⟩, -⟩
  · rintro ⟨_, _, _, m₀, p, ⟨⟩, c, new, f, g⟩
    obtain rfl : m = m₀ := Option.some.inj (Option.ite_none_right_eq_some.1 c).2
    exact ⟨new, p, f, g⟩
theorem all_opens (a W m) (t : Marked C S) (mi : G.Mirror t.2) : All G.HN (fun _ t' => t'.1.1 = t.1.1 ∧ G.Mirror t'.2 ∧
    t'.2.1.2.locked = t.2.1.2.locked ∧ Locks t.1.2 t'.1.2 none ∧
    (t'.2.1.2.picks = t.2.1.2.picks ∧ t'.1.2.content = t.1.2.content ∨ t'.1.2.content = filled t.1.2 a W ∧
      G.Picks t.2 t'.2 (W.rid G.N, a.i) m)) (op (.opens a W m)) t := by
  obtain ⟨⟨T, l⟩, s⟩ := t
  refine G.all_op ?_
  rw [imitating]
  rcases a.handle (C := C) with _ | h
  · exact All.pure ⟨rfl, mi, rfl, fun _ _ _ _ _ _ => .inl, .inl ⟨rfl, rfl⟩⟩
  refine All.bind ((G.all_moment l a W m _ s mi).mono fun u s' ⟨m', b, d⟩ => (G.mild (P := fun q : _ × Late C S =>
    q.2.content = filled l a W ∧ Locks l q.2 none) (.over ?_ fun _ => ⟨rfl, locks_note (x := .w W.toFixed a.i) (a := a) (u := u)
      fun _ _ _ _ _ e => by cases e⟩) ⟨m', rfl, rfl⟩).mono fun q s'' e => ⟨rfl, e.2.1, e.2.2.2.trans b, e.1.2, .inr ⟨e.1.1, ?_⟩⟩)
  · unfold State.opens; split; exacts [fun _ => trivial, trivial]
  · unfold Picks at d ⊢; rw [e.2.2.1]; exact d
theorem all_close (a W ρ o ls l') (t : Marked C S) (mi : G.Mirror t.2) : let x := a.onZ (added t.1.1 t.1.2.e) W ρ o ls
    All G.HN (fun _ t' => t'.1.1 = t.1.1 ∧ G.Mirror t'.2 ∧ t'.2.1.2.picks = t.2.1.2.picks ∧ t'.1.2.content = t.1.2.content ∧
    Locks t.1.2 t'.1.2 (some (x, a.party)) ∧ (t'.2.1.2.locked = t.2.1.2.locked ∨ t.1.2.Last G.R x a.party ∧
      t'.2.1.2.locked = (W.rid G.N, a.i) :: t.2.1.2.locked)) (op (.close a W ρ o ls l')) t := by
  intro x
  obtain ⟨⟨T, l⟩, s⟩ := t
  refine G.all_op ?_
  have locks (u u') : Locks l ((l.note (a.onLock (added T l.e) W ρ o ls l') a u).note x a u') (some (x, a.party)) :=
      fun W' r ls' i ct k v => by
    have old := locks_note (l := l) (x := a.onLock (added T l.e) W ρ o ls l') (a := a) (u := u) (new := none)
      (fun _ _ _ _ _ e => by cases e) W' r ls' i ct k
    generalize l.note (a.onLock (added T l.e) W ρ o ls l') a u = l₁ at v old
    simp only [Late.note] at v
    by_cases e : Input.z W' r ls' i ct = x
    · by_cases e' : k = a.party
      · exact .inr (by rw [e, e'])
      · rw [e, update_self, update_of_ne e'] at v; exact .inl ((old (e ▸ v)).resolve_right nofun)
    · rw [update_of_ne e] at v; exact .inl ((old v).resolve_right nofun)
  rw [imitating]
  refine All.map (All.mono (P := fun _ s' => G.Mirror s' ∧ s'.1.2.picks = s.1.2.picks ∧ (s'.1.2.locked = s.1.2.locked ∨
    l.Last G.R x a.party ∧ s'.1.2.locked = (W.rid G.N, a.i) :: s.1.2.locked)) ?_ fun _ _ e => ⟨rfl, e.1, e.2.1, rfl, locks _ _, e.2.2⟩)
  by_cases last : l.Last G.R x a.party
  · rw [if_pos last]
    refine All.bind (All.sample _ fun _ =>
      All.map ((G.all_summed _ _ _ mi).mono fun r s' ⟨m', b, d⟩ => ⟨m', b.resolve_right ?_, d.imp_right ?_⟩))
    · rintro ⟨_, _, _, _, _, ⟨⟩, -⟩
    · rintro ⟨_, _, _, _, _, ⟨⟩, -, e⟩; exact ⟨last, e⟩
  · rw [if_neg last]
    exact All.bind (All.sample _ fun _ => All.bind (All.sample _ fun _ => All.pure ⟨mi, rfl, .inl rfl⟩))
end Graupel.Proof.Two.Whole.Wide.Ground
