import Gyre.Party.Many.Proof.LinksTyped
import Gyre.Party.Many.Proof.LinksSim
/-! # The cells of the table and the encapsulations of the service that were read so far -/
noncomputable section
namespace Gyre.Records.Typed.Linking
open Common Classical Function
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Key Digest)
open Gyre.Party.Many (put put_self put_ne put_kept)
variable {p : Setup} {π : Primitives} {D : Type} {kem : Slot π → π.kem.EK × π.kem.DK} {dg : π.kem.EK → D} {σ σ₀ : Typed.Drawn p π}
  {s t : State p π} {b : Book p.N π}

theorem tag_party {n : ℕ} (i : Fin n) (f : Bool) : (tag i f).divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, _))
theorem tag_ne {n : ℕ} (i : Fin n) : tag i true ≠ tag i false := fun e => by
  have := congrArg Prod.snd (finProdFinEquiv.injective e); simp at this
theorem slot_found {P a} (h : σ.slot P = some a) : ∃ x, σ[a.val]? = some x ∧ P x := by
  simpa using List.find?_some h
/-- What a link tells of its ends. -/
theorem aim_some {i u ek t a} (h : aim σ i u ek = some (t, a)) : i = some t.divNat ∧ ∃ y, σ[a.val]? = some y ∧ y.2.2.2 = ek ∧
    if t = tag t.divNat false then u = y.2.1 else y.2.2.1 = some u := by
  unfold aim at h
  split at h
  · next e =>
    obtain ⟨i, rfl, ⟨⟩⟩ := Option.map_eq_some_iff.1 h; obtain ⟨y, hy, k, k'⟩ := slot_found e
    exact ⟨by rw [tag_party], y, hy, k, by rw [tag_party, if_pos rfl, k']⟩
  · next e =>
    obtain ⟨i, rfl, ⟨⟩⟩ := Option.map_eq_some_iff.1 h; obtain ⟨y, hy, k, k'⟩ := slot_found e
    exact ⟨by rw [tag_party], y, hy, k, by rw [tag_party, if_neg (tag_ne i), k']⟩
  · cases h
theorem aim_grows (pre : σ₀ <+: σ) (keys : ∀ a : Slot π, ∀ e ∈ σ[a.val]?, e.2.2.2 = (kem a).1) {ek}
    (new : ∀ a : Slot π, σ₀.length ≤ a.val → (kem a).1 ≠ ek) (i u) : aim σ i u ek = aim σ₀ i u ek := by
  have same (P : Party p × Digest × Option Digest × π.kem.EK → Prop) : (σ.slot fun x => x.2.2.2 = ek ∧ P x) = σ₀.slot fun x => x.2.2.2 = ek ∧ P x := by
    obtain ⟨l, rfl⟩ := pre
    refine congrArg (List.find? · _) (funext fun a => decide_eq_decide.2 ?_)
    by_cases c : a.val < σ₀.length
    · rw [List.getElem?_append_left c]
    · refine ⟨fun ⟨x, hx, k, _⟩ => absurd ((keys a x hx).symm.trans k) (new a (not_lt.1 c)), fun ⟨x, hx, _⟩ => ?_⟩
      exact absurd (List.getElem?_eq_some_iff.1 hx).1 c
  unfold aim
  rw [same fun x => x.2.1 = u, same fun x => x.2.2.1 = some u]

/-- The keys only grow, and each process stays at its place. -/
def Later (s t : State p π) : Prop := s.seeds <+: t.seeds ∧ ∀ n : ℕ, ∀ x ∈ s.procs[n]?, ∃ y ∈ t.procs[n]?, Firm x y
theorem Later.refl (s : State p π) : Later s s := ⟨List.prefix_rfl, fun _ x hx => ⟨x, hx, .refl x⟩⟩
theorem Later.trans {u : State p π} (h : Later s t) (k : Later t u) : Later s u := ⟨h.1.trans k.1, fun n x hx => by
  obtain ⟨y, hy, a⟩ := h.2 n x hx; obtain ⟨w, hw, c⟩ := k.2 n y hy
  exact ⟨w, hw, c.1.trans a.1, c.2.1.trans a.2.1, c.2.2.1.trans a.2.2.1, fun b e => c.2.2.2 b (a.2.2.2 b e)⟩⟩
theorem Still.later (h : Still s t) : Later s t ∧ t.seeds = s.seeds ∧ t.procs.length = s.procs.length := by
  obtain ⟨e, h | ⟨m, a, y, ha, h, f⟩⟩ := h
  · exact ⟨⟨e ▸ List.prefix_rfl, fun _ x hx => ⟨x, h ▸ hx, .refl x⟩⟩, e, by rw [h]⟩
  refine ⟨⟨e ▸ List.prefix_rfl, fun n x hx => ?_⟩, e, by rw [h, List.length_set]⟩
  by_cases c : m = n
  · subst c; cases ha.symm.trans hx
    exact ⟨y, h ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, f⟩
  · exact ⟨x, by rw [h, Option.mem_def, List.getElem?_set_ne c]; exact hx, .refl x⟩
theorem later_of (h : s.seeds <+: t.seeds ∧ s.procs <+: t.procs) : Later s t := ⟨h.1, fun n x hx => by
  obtain ⟨l, e⟩ := h.2
  exact ⟨x, by rw [← e, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx, .refl x⟩⟩
theorem Names.firm {x y : Proc p π} (f : Firm x y) {ek} : Names y ek ↔ Names x ek := by unfold Names; rw [f.2.1]
theorem Fair.back (h : Later s t) (e : t.seeds = s.seeds) (l : t.procs.length = s.procs.length) (x) (f : Fair t.seeds t.procs x) :
    Fair s.seeds s.procs x := by
  have back (y) (hy : y ∈ t.procs) : ∃ x ∈ s.procs, Firm x y := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨w, hw, k⟩ := h.2 n _ (List.getElem?_eq_getElem (l ▸ hn))
    rw [List.getElem?_eq_getElem hn] at hw; cases hw
    exact ⟨_, List.getElem_mem _, k⟩
  rcases x with x | x; swap; · trivial
  cases x <;> first | trivial | skip
  · obtain ⟨y, hy, ek, n, k⟩ := f; obtain ⟨x, hx, q⟩ := back y hy
    exact ⟨x, hx, ek, (Names.firm q).1 n, by rw [← q.1, ← q.2.1, ← e]; exact k⟩
  · obtain ⟨y, hy, a, n, k⟩ := f; obtain ⟨x, hx, q⟩ := back y hy
    exact ⟨x, hx, q.2.2.1 ▸ a, (Names.firm q).1 n, by rw [← q.1, ← q.2.1, ← e]; exact k⟩
theorem Fair.empty {L} (x) (f : Fair σ [] x) : Fair σ L x := by
  rcases x with x | x; swap; · trivial
  cases x <;> first | trivial | exact absurd f.choose_spec.1 List.not_mem_nil

variable (kem) in
/-- A process at slot `a` names the key `ek`. When no later slot had this key, the encapsulation went by the link `y`, or by none. -/
def Went (s : State p π) (a : Slot π) (ek : π.kem.EK) (y : Option (Tag π.seats × Slot π)) : Prop := ∃ x ∈ s.procs, x.slot = a ∧ Names x ek ∧
  ∃ σ₀, σ₀ <+: s.seeds ∧ (∀ c : Slot π, σ₀.length ≤ c.val → (kem c).1 ≠ ek) ∧ aim σ₀ (seatOf π x.duty.who.com x.party) x.duty.purpose ek = y
theorem Went.later {a ek y} (w : Went kem s a ek y) (h : Later s t) : Went kem t a ek y := by
  obtain ⟨x, hx, e, n, σ₀, pre, new, k⟩ := w
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hx
  obtain ⟨x', hx', f⟩ := h.2 m x hm
  exact ⟨x', List.mem_of_getElem? hx', f.2.2.1.trans e, (Names.firm f).2 n, σ₀, pre.trans h.1, new, by rw [f.1, f.2.1]; exact k⟩
theorem Good.went (g : Good kem dg s b) {x} (hx : x ∈ s.procs) {ek} (n : Names x ek) :
    Went kem s x.slot ek (aim s.seeds (seatOf π x.duty.who.com x.party) x.duty.purpose ek) := ⟨x, hx, rfl, n, _, List.prefix_rfl, g.known x hx ek n, rfl⟩
theorem Good.seats (g : Good kem dg s b) {x} (hx : x ∈ s.procs) : seatsOf s.procs x.duty.purpose = seatOf π x.duty.who.com :=
  seatsOf_own hx fun y hy => g.one y hy x hx
theorem Good.now (g : Good kem dg s b) {a ek y} (w : Went kem s a ek y) :
    ∃ e ∈ s.seeds[a.val]?, aim s.seeds (seatsOf s.procs e.2.1 e.1) e.2.1 ek = y := by
  obtain ⟨x, hx, rfl, -, σ₀, pre, new, k⟩ := w
  obtain ⟨e, he, e₁, e₂⟩ := g.slot x hx
  exact ⟨e, he, by rw [e₁, e₂, g.seats hx, aim_grows pre (fun a e he => (g.seeds a e he).2.1) new, k]⟩
/-- A cell stands for one key and one way to encapsulate. -/
theorem Good.cell (g : Good kem dg s b) {a ek ek' y y'} (w : Went kem s a ek y) (w' : Went kem s a ek' y') (e : dg ek = dg ek') : ek = ek' ∧ y = y' := by
  obtain ⟨c, hc, k⟩ := g.now w; obtain ⟨c', hc', k'⟩ := g.now w'
  obtain ⟨x, hx, rfl, n, -⟩ := w; obtain ⟨x', hx', q, n', -⟩ := w'
  cases g.apart x hx x' hx' q.symm ek ek' n n' e
  cases hc.symm.trans hc'
  exact ⟨rfl, k.symm.trans k'⟩
/-- A link stands for one slot and one key. -/
theorem Good.link (g : Good kem dg s b) {a a' ek ek' y} (w : Went kem s a ek (some y)) (w' : Went kem s a' ek' (some y)) : a = a' ∧ ek = ek' := by
  obtain ⟨c, hc, k⟩ := g.now w; obtain ⟨c', hc', k'⟩ := g.now w'
  obtain ⟨t, l⟩ := y
  obtain ⟨i, v, hv, e, q⟩ := aim_some k; obtain ⟨i', v', hv', e', q'⟩ := aim_some k'
  cases hv.symm.trans hv'
  suffices u : c.2.1 = c'.2.1 from ⟨g.once a a' c hc c' hc' (seatsOf_inj i (u ▸ i')) u, e.symm.trans e'⟩
  split at q
  · next r => rw [if_pos r] at q'; exact q.trans q'.symm
  · next r => rw [if_neg r] at q'; exact Option.some.inj (q.symm.trans q')

abbrev Wraps (π : Primitives) := List ((Slot π × π.kem.EK) × π.kem.CT × Key)
variable (kem dg) in
/-- The cells `T` of the table match the coins `U` of links and the other encapsulations `w`. -/
structure Mem (s : State p π) (T : Slot π × D → Option Key) (U : Tag π.seats × Slot π → Option Key) (w : Wraps π) : Prop where
  cells : ∀ a d v, T (a, d) = some v → ∃ ek y, Went kem s a ek y ∧ dg ek = d ∧
    y.elim (w.find? (·.1 = (a, ek)) = some ((a, ek), π.wrap ek v)) (U · = some v)
  links : ∀ y, (U y).isSome → ∃ a ek, Went kem s a ek (some y) ∧ (T (a, dg ek)).isSome
  wraps : ∀ a ek, (w.find? (·.1 = (a, ek))).isSome → (T (a, dg ek)).isSome
variable {T : Slot π × D → Option Key} {U : Tag π.seats × Slot π → Option Key} {w : Wraps π}
theorem Mem.later (m : Mem kem dg s T U w) (h : Later s t) : Mem kem dg t T U w :=
  ⟨fun a d v e => (m.cells a d v e).imp fun _ => .imp fun _ k => ⟨k.1.later h, k.2⟩,
    fun y e => (m.links y e).imp fun _ => .imp fun _ k => ⟨k.1.later h, k.2⟩, m.wraps⟩
theorem Mem.known (m : Mem kem dg s T U w) (g : Good kem dg s b) {a ek y v} (k : Went kem s a ek y) (e : T (a, dg ek) = some v) :
    y.elim (w.find? (·.1 = (a, ek)) = some ((a, ek), π.wrap ek v)) (U · = some v) := by
  obtain ⟨ek', y', k', d, r⟩ := m.cells a _ v e
  obtain ⟨rfl, rfl⟩ := g.cell k' k d
  exact r
theorem Mem.newLink (m : Mem kem dg s T U w) (g : Good kem dg s b) {a ek y} (k : Went kem s a ek (some y)) (e : T (a, dg ek) = none) :
    U y = none ∧ ∀ v, Mem kem dg s (put T (a, dg ek) v) (put U y v) w := by
  have free : U y = none := Option.not_isSome_iff_eq_none.1 fun h => by
    obtain ⟨a', ek', k', r⟩ := m.links y h
    obtain ⟨rfl, rfl⟩ := g.link k' k
    rw [e] at r; cases r
  refine ⟨free, fun v => ⟨fun a' d v' r => ?_, fun y' r => ?_, fun a' ek' r => put_kept v (m.wraps a' ek' r)⟩⟩
  · by_cases c : (a', d) = (a, dg ek)
    · cases c; rw [put_self] at r; cases r
      exact ⟨ek, some y, k, rfl, put_self ..⟩
    rw [put_ne c] at r
    obtain ⟨ek', y', k', q, r'⟩ := m.cells a' d v' r
    refine ⟨ek', y', k', q, ?_⟩
    cases y' with
    | none => exact r'
    | some y' => exact (put_ne (by rintro rfl; cases free.symm.trans r')).trans r'
  · by_cases c : y' = y
    · subst c; exact ⟨a, ek, k, by rw [put_self]; rfl⟩
    rw [put_ne c] at r
    exact (m.links y' r).imp fun _ => .imp fun _ q => ⟨q.1, put_kept v q.2⟩
theorem Mem.newWrap (m : Mem kem dg s T U w) {a ek} (k : Went kem s a ek none) (e : T (a, dg ek) = none) :
    w.find? (·.1 = (a, ek)) = none ∧ ∀ v, Mem kem dg s (put T (a, dg ek) v) U (((a, ek), π.wrap ek v) :: w) := by
  have free : w.find? (·.1 = (a, ek)) = none := Option.not_isSome_iff_eq_none.1 fun h => by
    have := m.wraps a ek h; rw [e] at this; cases this
  refine ⟨free, fun v => ⟨fun a' d v' r => ?_, fun y' r => (m.links y' r).imp fun _ => .imp fun _ q => ⟨q.1, put_kept v q.2⟩, fun a' ek' r => ?_⟩⟩
  · by_cases c : (a', d) = (a, dg ek)
    · cases c; rw [put_self] at r; cases r
      exact ⟨ek, none, k, rfl, List.find?_cons_of_pos (by simp)⟩
    rw [put_ne c] at r
    obtain ⟨ek', y', k', q, r'⟩ := m.cells a' d v' r
    refine ⟨ek', y', k', q, ?_⟩
    cases y' with
    | some y' => exact r'
    | none => exact (List.find?_cons_of_neg (by simp only [decide_eq_true_eq]; rintro ⟨⟩; exact c (by rw [q]))).trans r'
  · by_cases c : (a, ek) = (a', ek')
    · cases c; rw [put_self]; rfl
    rw [List.find?_cons_of_neg (by simpa using c)] at r
    exact put_kept v (m.wraps a' ek' r)
end Gyre.Records.Typed.Linking
