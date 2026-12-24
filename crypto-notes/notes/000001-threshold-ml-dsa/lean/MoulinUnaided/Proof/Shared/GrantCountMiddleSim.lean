import Moulin.Proof.Engine.TossPlan
import Moulin.Proof.Majority.Grant.CountBook
import MoulinUnaided.Proof.Shared.GrantMiddleSim
open Moulin.Engine Moulin.Proof.Taken.Grant
noncomputable section
namespace MoulinUnaided.Whole.Committees.Grant.Count
open Classical Finset _root_.Common
open List (Subperm)
open Moulin.Engine (Setup honest)
open Moulin.Engine
open Moulin.Proof.Taken.Grant (Path)
open Moulin.Proof.Taken.Grant.Count (Tight)
open MoulinUnaided.Whole.Committees.Grant.Engine (begun advanced)
variable {G : Setup} {F : Face G} {W α β : Type}

def first (d : Digest G) : Option (Party G → ℕ ⊕ ℕ) := d.2.getLast?.map (·.nonces)
theorem first_cons {d : Digest G} {r : Common G} {j c} (h : d.2 = [] → r.nonces j = .inl c) :
    first (d.1, r :: d.2) = first d ∨ first d = none ∧ ∀ n ∈ first (d.1, r :: d.2), n j = .inl c := by
  obtain ⟨t, _ | _⟩ := d
  · exact .inr ⟨rfl, fun n hn => by cases hn; exact h rfl⟩
  · exact .inl rfl
variable (f : Moulin.Engine.Task G → Moulin.Engine.Task G)
def row (j : Party G) (d : Digest G) : Moulin.Proof.Taken.Grant.Count.Row (Party G) (Moulin.Engine.Task G) := (j, f d.1, first d)
def Booked (w : World G) : List (Party G × Moulin.Engine.Task G) → List (Moulin.Engine.Task G) → Prop :=
  Tight (fun t => (honest t.old).head?) (fun t => (t.old ∪ t.new) \ G.C) (·.to.isSome)
    (w.runs.map fun a => (row f a.party a.dg, a.kept.isSome)) (w.tags.map fun τ => row f τ.party τ.dg) w.passed
variable {f} {w : World G} {m : List (Party G × Moulin.Engine.Task G)} {o : List (Moulin.Engine.Task G)} {S : Moulin.Engine.Top F → Prop} {μ : Mode F}
theorem Booked.set (h : Booked f w m o) {c a₀} (e : w.runs[c]? = some a₀) {a : Run G} (seat : a.party = a₀.party) (task : a.dg.1 = a₀.dg.1)
    (hf : first a.dg = first a₀.dg ∨ first a₀.dg = none ∧ ∀ n ∈ first a.dg, n a₀.party = .inl c)
    (kept : a.kept.isSome → (first a.dg).isSome) {l : List (Tag G)} (hl : ∀ τ ∈ l, τ.party = a.party ∧ τ.dg = a.dg) :
    Booked f { w with runs := w.runs.set c a, tags := l ++ w.tags } m o := by
  unfold Booked
  rw [List.map_set, List.map_append]
  refine Tight.set h (by rw [List.getElem?_map, e]; rfl) seat (congrArg f task) hf kept fun τ e => ?_
  obtain ⟨τ, he, rfl⟩ := List.mem_map.1 e
  rw [(hl τ he).1, (hl τ he).2]
theorem Booked.drop (h : Booked f w m o) {c a} (e : w.runs[c]? = some a) :
    Booked f { w with runs := w.runs.set c { a with wait := none } } m o :=
  h.set (a := { a with wait := none }) (l := []) e rfl rfl (.inl rfl) (h.own c _ (by rw [List.getElem?_map, e]; rfl)).2 nofun
theorem Booked.settle (h : Booked f w m o) (hd : ∀ x l, S (.draw x l)) {c a₀} (e : w.runs[c]? = some a₀) {a : Run G}
    (seat : a.party = a₀.party) (task : a.dg.1 = a₀.dg.1)
    (hf : first a.dg = first a₀.dg ∨ first a₀.dg = none ∧ ∀ n ∈ first a.dg, n a₀.party = .inl c) (p : Steps G (Kept G))
    (hp : (first a.dg).isSome ∨ a.kept = none ∧ ∃ s k, p.run = .ask (.send s) k) :
    Moulin.Proof.Taken.Grant.Path S (w.settle μ c a p) fun r => Booked f r.2 m o := by
  have k (e : a.kept.isSome) : (first a.dg).isSome := hp.elim id fun x => by rw [x.1] at e; cases e
  refine Path.bind (P := fun y => (first a.dg).isSome ∨ Sum.isRight y) ?_ fun y hy => ?_
  · rcases hp with hp | ⟨_, _, _, hp⟩
    · exact (advanced hd _ _).mono (fun _ => id) fun _ _ => .inl hp
    · rw [hp]; exact .inr rfl
  rcases y with (_ | kept) | ⟨s, g⟩
  · exact h.set (a := { a with wait := none }) (l := []) e seat task hf k nofun
  · show Booked f (Prod.snd (ite _ _ _)) m o
    split
    · exact h.set (a := { a with wait := none }) (l := []) e seat task hf k nofun
    · exact h.set (a := { a with wait := none, kept := kept }) (l := [_]) e seat task hf (fun _ => hy.elim id nofun) fun τ e => by
        cases List.mem_singleton.1 e; exact ⟨rfl, rfl⟩
  · exact h.set (l := List.map _ _) e (by exact seat) (by exact task) (by exact hf) (by exact k) fun τ e => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 e; exact ⟨rfl, rfl⟩

theorem same_four (hc : ∀ r v, Moulin.Proof.Taken.Grant.Path S (inTop F (F.box none (.toss r v))) fun _ => True) (d) :
    Moulin.Proof.Taken.Grant.Path S (w.four μ d) fun r => ∃ l, r.2 = { w with fours := l } := by
  unfold World.four
  cases w.fours.lookup d.near
  exacts [.map ((hc _ _).mono (fun _ => id) fun _ _ => ⟨_, rfl⟩), ⟨_, rfl⟩]
theorem Booked.answer (h : Booked f w m o) (hf : ∀ t, (f t).to = t.to) (ρ : Rules G) (s) (wave : F.Q → List W) (x : Move F)
    (hx : ∀ c v, x ≠ .pass c v) (outer : ∀ y, F.outer y → S (.base y)) (draw : ∀ x l, S (.draw x l))
    (coin : ∀ r v, Moulin.Proof.Taken.Grant.Path S (inTop F (F.box none (.toss r v))) fun _ => True)
    (code : ∀ c D j x, ∃ s k, (μ.code c D j x).run = .ask (.send s) k) :
    Moulin.Proof.Taken.Grant.Path S (Moulin.Engine.answer ρ s μ x w) fun r => Booked f r.2 ((begun f wave x).filterMap Sum.getRight? ++ m) o := by
  have up : Booked f w ((begun f wave x).filterMap Sum.getRight? ++ m) o := h.more (List.sublist_append_right ..).subperm
  cases x <;> simp only [Moulin.Engine.answer]
  case base y =>
    split
    exacts [.map ⟨outer y ‹_›, fun _ => up⟩, up]
  case start j t =>
    split
    swap
    · exact up
    refine (advanced draw _ _).bind fun y _ => ?_
    cases y
    swap
    · exact up
    refine Booked.settle ?_ draw List.getElem?_concat_length rfl rfl (.inl rfl) _ (.inr ⟨rfl, ?_⟩)
    · unfold Booked
      rw [List.map_append]
      refine (Tight.push h j (f t)).more (.append ?_ (.refl _))
      simp only [begun, hf]
      split <;> exact .refl _
    · split
      · exact code ..
      · split <;> exact ⟨_, _, rfl⟩
  case audit c =>
    show Booked f (Prod.snd (Option.elim _ _ _)) _ _
    rcases e : w.runs[c]? with _ | a
    · exact h
    · simp only [Option.filter]
      split
      exacts [h.drop e, h]
  case coin e d =>
    split
    · split
      exacts [.map ((same_four coin d).mono (fun _ => id) fun _ ⟨_, e⟩ => e ▸ h), h]
    · exact h
  case pass c v => exact (hx c v rfl).elim
  case reply c r held off =>
    split
    swap
    · exact h
    next a e =>
    split
    swap
    · exact h
    split
    swap
    · exact h.drop e
    next ad =>
    have one : (first (a.dg.1, r :: a.dg.2)).isSome := by simp [first]
    split
    · refine (same_four coin _).bind fun ⟨g, _⟩ ⟨_, e'⟩ => ?_
      cases e'
      exact Booked.settle (by exact h) draw (by exact e) (by rfl) (by rfl) (by exact first_cons fun e' => (ad.1 e').1) _ (.inl (by exact one))
    · exact h.settle draw e (by rfl) (by rfl) (by exact first_cons fun e' => (ad.1 e').1) _ (.inl (by exact one))
  case look => exact h

end MoulinUnaided.Whole.Committees.Grant.Count
