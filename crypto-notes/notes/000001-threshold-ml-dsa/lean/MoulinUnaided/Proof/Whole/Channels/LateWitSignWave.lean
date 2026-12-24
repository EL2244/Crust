import MoulinUnaided.Proof.Box.CalmWaveStep
import MoulinUnaided.Proof.Whole.Channels.LateWitSignGate
import MoulinUnaided.Proof.Whole.Channels.LateWitSignLow
open Common MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Late.Wit.Later
open Classical Finset Function MoulinUnaided.Join
open Moulin.Engine (Common Point Val)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Whole.DigestLayer (Turn tally later)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Wit (only sw opening afterTwo afterThree gatedOf fourth taken)
open MoulinUnaided.Whole.PadLayer (vec field)
variable {G : Setup} {k : Kit G} {p : Plan k} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {X₀ X : Board k}
  {OK : (y : Box.Ora) → y.Ans} {OG : Point (E G) → Val (E G)} {s : Engine.Crs (E G)} {z : (W G).K.σ} {cs : List (Common (E G))}
  {L M : Seen G} {a b : Party G} {key : StoredShare} {n : Fin 4}

variable (K dr OK OG s) in
def Two (x x' : Turn (E G) (Item G) Empty) (v : List Fp) (z : (W G).K.σ) (X : Board k) (z' : (W G).K.σ) (X' : Board k) : Prop :=
  ∃ z₁ X₁, ∃ q q' : Long, Calls K dr OK OG s x (.inr (.inr ((.quiet, some q), []))) z X z₁ X₁ ∧
    Calls K dr OK OG s x' (.inr (.inr ((.quiet, some q'), []))) z₁ X₁ z' X' ∧ q + q' = vec v
theorem later_three (bt : p.t.kind matches .batch ..) (hj : a ∈ p.all) : later p.t a 3 = none := by
  have := all_old bt ▸ hj
  obtain ⟨⟨_ | _ | _⟩, _⟩ := p <;> first | exact if_neg (not_not.2 this) | cases bt
variable (B : Base p dr X₀) (h : Past p X₀ X cs L) (hP : p.t.old = {a, b}) (ne : a ≠ b)
include B h hP ne
theorem cancel (π : Streams G Long) (u v : Long) : u + pad π p.t.old a + (v + pad π p.t.old b) = u + v := by
  have := Wit.sum_pad π p.t.old
  rw [show p.t.old \ G.C = _ from MoulinUnaided.Engine.Witness.Enter.honest_old B.honest] at this
  rw [add_add_add_comm, ← sum_pair (f := pad π p.t.old) ne, ← hP, this, add_zero]
theorem both : a ∈ p.all ∧ b ∈ p.all := by rw [all_old h.batch, hP]; simp
theorem turn_pair {x v} {w w' : Party G → Request G} {m y : Party G → Msg} {T : Party G → List (Tag G)}
    (hw : (inside z).requests = [w a, w b]) (hu : (inside z).runs[X₀.b.gates.length]? = some (.batch p.t.old key))
    (at₀ : ∀ j, (w j).party = j ∧ (w j).run = X₀.b.gates.length)
    (at₁ : ∀ j, (w' j).party = j ∧ (w' j).run = X₀.b.gates.length ∧ (w' j).seen = M ∧ due (w' j) (m j) = some (y j))
    (step : ∀ j (s' : MoulinUnaided.Box.State G) c, Common.fixed OK (s'.turn (.batch p.t.old key) c (w j) x) = PMF.pure (some (m j, sw s' c (w' j) (T j))))
    (hn : tally (stack k idle) M = n) (sum : vec (field M (y a)) + vec (field M (y b)) = vec v) :
    ∃ z' X', Two K dr OK OG s (.turn 0 x) (.turn 1 x) v z X z' X' ∧ Past p X₀ X' cs L ∧ (inside z').requests = [w' a, w' b] ∧
      (inside z').runs = (inside z).runs ∧ (inside z).tags ⊆ (inside z').tags := by
  have one (j) (hj : j ∈ p.all) (c z X) (h : Past p X₀ X cs L) (hc : (inside z).requests[c]? = some (w j))
      (hu : (inside z).runs[X₀.b.gates.length]? = some (.batch p.t.old key)) : ∃ z' X', Calls K dr OK OG s (.turn c x)
        (.inr (.inr ((.quiet, some (vec (field M (y j)) + pad (streams p cs n M) p.t.old j)), []))) z X z' X' ∧ Past p X₀ X' cs L ∧
        inside z' = sw (inside z) c (w' j) (T j) := by
    obtain ⟨K', log, nt, q⟩ := z
    have set : (sw q.w.1 c (w' j) (T j)).requests[c]? = some (w' j) := List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨r, q', z', a1, a2, a3, a4⟩ := pads_turn (OK := OK) (K := K') (log := log) (n := nt) (j := j) (v := vec (field M (y j)))
      (d := (p.t.old, X₀.b.gates.length, M)) hc ((at₀ j).2 ▸ hu) (walk_sure (step j _ c)) (by
        obtain ⟨e1, e2, e3, e4⟩ := at₁ j
        simp only [trip, MoulinUnaided.Whole.PadLayer.moved, set, Option.bind_eq_bind, Option.bind_some, e1, e2, e3, e4]
        erw [hu]
        rfl)
    obtain ⟨z'', X', c1, c2, c3⟩ := pad_passes (z := (K', log, nt, q)) (K := K) (OG := OG) (s := s) (x := .turn c x) (M := M) B h hj (.inr ⟨c, x, (w j).seen, rfl, rfl, by
        simp only [view, List.getElem?_map, show q.w.1.requests[c]? = _ from hc, Option.map_some, at₀ j], by
        simp only [view, List.getElem?_map, show z'.2.2.2.w.1 = _ from a3, set, Option.map_some, at₁ j]⟩) a1 a2 hn (by
      show Option.elim (inside z').runs[_]? _ _ = _
      rw [a3]; erw [hu]; rfl)
    exact ⟨z'', X', by rw [a4] at c1; exact c1, c2, (congrArg Prod.fst c3).trans a3⟩
  obtain ⟨z₁, X₁, c₁, h₁, e₁⟩ := one a (both B h hP ne).1 0 z X h (by rw [hw]; rfl) hu
  obtain ⟨z₂, X₂, c₂, h₂, e₂⟩ := one b (both B h hP ne).2 1 z₁ X₁ h₁ (by rw [e₁]; simp [sw, State.request, hw]) (by rw [e₁]; exact hu)
  exact ⟨z₂, X₂, ⟨z₁, X₁, _, _, c₁, c₂, (cancel B h hP ne ..).trans sum⟩, h₂, by rw [e₂, e₁]; simp [sw, State.request, hw],
    by rw [e₂, e₁]; rfl, by rw [e₂, e₁]; exact fun _ e => List.mem_append_right _ (List.mem_append_right _ e)⟩
attribute [local irreducible] answered coverOn digitLine testLine cellLine phi fourth Table.pick Table.mu in
theorem wave_passes {d dw m ch g} {pool : Party G → Pool} {t : Party G → Ready} (len : L.length = 3)
    (hu : (inside z).runs[X₀.b.gates.length]? = some (.batch p.t.old key)) (idle : (inside z).requests = [] ∧ (inside z).met = 0)
    (hN : 1 ≤ G.N) (hl : lead p.t.old = some a) (hm : ∀ j ∈ p.all, (inside z).place X₀.b.gates.length j = ⟨L, .serving d dw (pool j)⟩ ∧
      (pool j).attempts (0, 0) = some (t j)) (hc : ∀ row A mu wt, (Table.pick OK row A mu wt).map (·.c) = some ch) :
    let row := (G.cls key.home).row
    let two (j : Party G) (i : Fin 256) := (digitLine ((t j).rows.digit i) (dw (0, 0)) i).sent (Least p.t.old j)
    let four (j : Party G) := fourth row (Calm.gating row d.v (dw (0, 0)) (two a + two b) (t j) ch) (inF3 g)
    let five (j : Party G) := answered (t j).y1 (pool j).ks ch + coverOn (fun i => ((t j).rows.cover i).unmasked) (four a + four b)
    (testLine (t a).rows.test row ch d.v).sent (Least p.t.old a) + (testLine (t b).rows.test row ch d.v).sent (Least p.t.old b) = inF3 g →
    let r := X₀.b.gates.length
    ∃ z₅ X₅ z₆ X₆ z₇ X₇ z₈ X₈, Two K dr OK OG s (.net r a (.request {(0, 0)} m)) (.net r b (.request {(0, 0)} m))
        (List.ofFn (flat fun i => coords ((two a + two b) i))) z X z₅ X₅ ∧
      Two K dr OK OG s (.turn 0 (.two fun _ => two a + two b)) (.turn 1 (.two fun _ => two a + two b)) [g] z₅ X₅ z₆ X₆ ∧
      Two K dr OK OG s (.turn 0 (.three fun _ => inF3 g)) (.turn 1 (.three fun _ => inF3 g)) (List.ofFn (coords (four a + four b))) z₆ X₆ z₇ X₇ ∧
      Two K dr OK OG s (.turn 0 (.four fun _ => four a + four b)) (.turn 1 (.four fun _ => four a + four b)) (List.ofFn (five a + five b))
        z₇ X₇ z₈ X₈ ∧ Past p X₀ X₈ cs L ∧ ¬ Unsigned (inside z₈) key m [] := by
  intro row two four five hg r
  obtain ⟨ha, hb⟩ := both B h hP ne
  let x₀ : Item G := .request {(0, 0)} m
  let w₀ (j : Party G) := Wit.opening OK r p.t.old key L d dw (0, 0) m j (pool j) (t j)
  let nx (j : Party G) : PartyRun G := ⟨L, .serving d dw (taken (pool j) (0, 0))⟩
  have one (j) (hj : j ∈ p.all) (z X) (h : Past p X₀ X cs L) (hu : (inside z).runs[r]? = some (.batch p.t.old key))
      (e : (inside z).place r j = ⟨L, .serving d dw (pool j)⟩) (hN : (inside z).met + (if lead p.t.old = some j then 1 else 0) ≤ G.N) :
      ∃ z' X', Calls K dr OK OG s (.net r j x₀) (.inr (.inr ((.quiet, some (vec (List.ofFn (flat fun i => coords (two j i))) +
        pad (streams p cs 0 (x₀ :: L)) p.t.old j)), []))) z X z' X' ∧ Past p X₀ X' cs L ∧
        inside z' = MoulinUnaided.Box.Wit.began (inside z) p.t.old (nx j) (w₀ j) := by
    obtain ⟨K', log, nt, q⟩ := z
    have last : (MoulinUnaided.Box.Wit.began q.w.1 p.t.old (nx j) (w₀ j)).requests.getLast? = some (w₀ j) := List.getLast?_concat ..
    obtain ⟨r', q', z', a1, a2, a3, a4⟩ := pads_wave (OK := OK) (K := K') (log := log) (n := nt) (d := (p.t.old, r, x₀ :: L))
      (v := vec (List.ofFn (flat fun i => coords (two j i)))) (B.free hj) hu (walk_sure (Wit.step_wave e (hm j hj).2 hN)) (by
        simp only [trip, MoulinUnaided.Whole.PadLayer.moved, Option.bind_eq_bind]
        erw [last, Option.bind_some, hu]
        exact congrArg (fun l => some (_, j, vec l)) (tried_only _ _))
    obtain ⟨z'', X', c1, c2, c3⟩ := pad_passes (z := (K', log, nt, q)) (K := K) (OG := OG) (s := s) (x := .net r j x₀) (M := x₀ :: L) (n := 0) B h hj
      (.inl ⟨x₀, rfl, rfl, rfl, by
        rw [e, len]; exact later_three h.batch hj, by
        simp only [view, List.getLast?_map, show z'.2.2.2.w.1 = _ from a3]; erw [last]; rfl⟩) a1 a2 rfl (by
      show Option.elim (inside z').runs[_]? _ _ = _
      rw [a3]; erw [hu]; rfl)
    exact ⟨z'', X', by rw [a4] at c1; exact c1, c2, (congrArg Prod.fst c3).trans a3⟩
  obtain ⟨z₁, X₁, c₁, h₁, e₁⟩ := one a ha z X h hu (hm a ha).1 (by rw [idle.2, if_pos hl]; exact hN)
  obtain ⟨z₅, X₅, c₂, h₅, e₅⟩ := one b hb z₁ X₁ h₁ (by rw [e₁]; exact hu) (by
      rw [e₁, ← (hm b hb).1]; simp [MoulinUnaided.Box.Wit.began, State.put, w₀, Wit.opening, update_of_ne ne.symm, r]) (by
    rw [e₁, if_neg (by rw [hl]; exact fun e => ne (Option.some.inj e))]
    simpa [MoulinUnaided.Box.Wit.began, idle.2, w₀, Wit.opening, hl] using hN)
  have u₅ : (inside z₅).runs[r]? = some (.batch p.t.old key) := by rw [e₅, e₁]; exact hu
  let u : Run G := .batch p.t.old key
  let y₂ (_ : Tn) := two a + two b
  let w₁ (j : Party G) := afterTwo u (w₀ j) (0, 0) y₂ (t j) ch
  let gt (j : Party G) := gatedOf row (w₀ j) (0, 0) y₂ (t j) ch
  obtain ⟨z₆, X₆, t₆, h₆, v₆, r₆, g₆⟩ := turn_pair (K := K) (OG := OG) (s := s) (z := z₅) (n := 1) (v := [g]) (M := .two y₂ :: x₀ :: L) (w := w₀) (w' := w₁)
    (m := fun _ => .quiet) (y := fun j => .values (only (0, 0) ((gt j).test.sent (Least p.t.old j)))) B h₅ hP ne
    (by rw [e₅, e₁]; simp [MoulinUnaided.Box.Wit.began, State.put, idle.1]) u₅ (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun j s' c => Wit.turn_two rfl (hc _ _ _)) rfl (sum_three _ _ hg _ _)
  let w₂ (j : Party G) := afterThree u (w₁ j) (0, 0) (fun _ => inF3 g) (gt j)
  obtain ⟨z₇, X₇, t₇, h₇, v₇, r₇, g₇⟩ := turn_pair (K := K) (OG := OG) (s := s) (z := z₆) (n := 2)
    (M := .three (fun _ => inF3 g) :: .two y₂ :: x₀ :: L) (v := List.ofFn (coords (four a + four b)))
    (w := w₁) (w' := w₂) (m := fun _ => .quiet) (y := fun j => .values (only (0, 0) (four j))) B h₆ hP ne v₆ (r₆ ▸ u₅)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun j s' c => Wit.turn_three rfl) rfl (sum_four ..)
  obtain ⟨z₈, X₈, t₈, h₈, v₈, r₈, g₈⟩ := turn_pair (K := K) (OG := OG) (s := s) (z := z₇) (n := 3) (T := fun _ => []) (x := .four fun _ => four a + four b)
    (M := .four (fun _ => four a + four b) :: .three (fun _ => inF3 g) :: .two y₂ :: x₀ :: L) (v := List.ofFn (five a + five b))
    (w := w₂) (w' := fun j => { w₂ j with seen := .four (fun _ => four a + four b) :: (w₂ j).seen, attempts := .done })
    (m := fun j => .cover (only (0, 0) (five j))) (y := fun j => .cover (only (0, 0) (five j))) B h₇ hP ne v₇ (r₇ ▸ r₆ ▸ u₅)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun j s' c => Wit.turn_four (i := (0, 0)) (ch := ch) (a := w₂ j)
      (t := ⟨fun i => ((t j).rows.cover i).unmasked, (t j).y1⟩) rfl rfl) rfl (sum_five (five a) (five b) _)
  refine ⟨z₅, X₅, z₆, X₆, z₇, X₇, z₈, X₈, ⟨z₁, X₁, _, _, c₁, c₂, (cancel B h hP ne ..).trans ((Sum3.ofFn _ _).vec.trans ?_)⟩,
    t₆, t₇, t₈, h₈, fun un => un _ (v₈ ▸ List.mem_cons_self) ⟨u, r₈ ▸ r₇ ▸ r₆ ▸ u₅, rfl, ⟨a, lead_mem hl⟩, fun i hi => ?_⟩ rfl⟩
  · exact congrArg (fun f => vec (List.ofFn f)) (funext fun i => by simp [flat])
  refine g₈ (g₇ (g₆ ?_))
  rw [e₅, e₁]
  have : i ∈ ({a, b} : Finset (Party G)) := hP ▸ (mem_sdiff.1 hi).1
  rcases mem_insert.1 this with rfl | e
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact mem_singleton.1 e ▸ List.mem_cons_self
end Moulin.Proof.Late.Wit.Later
