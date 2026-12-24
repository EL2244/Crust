import MoulinHelped.Adaptive.Witness.Carry
import MoulinHelped.Adaptive.Witness.InBatchCut
import MoulinHelped.Adaptive.Witness.InBatchPath
/-! # A session goes on after a fall before its commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Early
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables Accepted)
open MoulinHelped.Witness (PathN)
variable {G : Setup} {g : Tables}

def Alike (j : Party G) (a b : PrepRun G) : Prop := b.party = a.party ∧ b.transcript.sid = a.transcript.sid ∧
  b.log.reverse[2]? = a.log.reverse[2]? ∧ (a.party ≠ j → b.result = a.result)
theorem find_alike {α} {R : α → α → Prop} {p : α → Bool} (hp : ∀ a b, R a b → p b = p a) :
    ∀ {l l' : List α}, List.Forall₂ R l l' → Option.Rel R (l.find? p) (l'.find? p)
  | _, _, .nil => .none
  | a :: _, b :: _, .cons h t => by
    simp only [List.find?_cons, hp a b h]
    cases p a
    exacts [find_alike hp t, .some h]
theorem peer_alike {j} {w w' : World G} (h : List.Forall₂ (Alike j) w.runs w'.runs) (d i) : Option.Rel (Alike j) (w.peerRun d i) (w'.peerRun d i) :=
  find_alike (fun a b u => by rw [u.1, u.2.1]) h
theorem told_alike {j} {w w' : World G} (h : List.Forall₂ (Alike j) w.runs w'.runs) (d n) : told w' d n = told w d n := sum_congr rfl fun i _ => by
  have := peer_alike h d i
  generalize w.peerRun d i = x, w'.peerRun d i = y at this
  cases this with
  | none => rfl
  | some u => simp only [Option.elim_some, u.2.2.1]
theorem no_wave {C : Finset (Party G)} {z z' : MoulinHelped.Witness.Play (G.static C)} {xs} (p : PathN g z xs z') : ∀ x ∈ xs.map (·.up), ∀ c ts m,
    x ≠ .online (.sign c ts m) ∧ ∀ v, x ≠ .online (.fastSign c ts m v) := fun x u c ts m => by
  obtain ⟨x, u', rfl⟩ := List.mem_map.1 u
  refine ⟨fun e => ?_, fun v e => ?_⟩ <;> rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> cases e
  exacts [(p.2 _ u' _ _ _).1 rfl, (p.2 _ u' _ _ _).2 _ rfl]
/-- The parts of a cut that the fall reads. From K, where no run waits, a session I begins, and at M each of its runs has got two replies. -/
structure Halt (g : Tables) (K M z : MoulinHelped.Witness.Play (G.static ∅)) (I : MoulinHelped.SessionId (G.static ∅)) (T : MoulinHelped.Table (G.static ∅)) : Prop where
  first : ∃ xs, PathN g MoulinHelped.Witness.Play.init xs K
  idle : ∀ a ∈ K.1.runs, a.wait = none ∧ a.transcript.sid ≠ some I
  second : ∃ xs, PathN g K xs M
  third : ∃ xs, PathN g M xs z
  len : z.1.runs.length = M.1.runs.length
  table : M.1.tables.lookup I = some T
  named : ∀ a ∈ M.1.runs, a.own.1.named = fun _ => none
  fresh : ∀ c a, K.1.runs.length ≤ c → M.1.runs[c]? = some a → a.transcript.sid = some I ∧ 3 ≤ a.log.length ∧ a.result = none
theorem Halt.of {t K M z I T} (h : MoulinHelped.Fast.Witness.Cut (G := G.static ∅) g t K M z I T) : Halt g K M z I T :=
  ⟨h.first, h.idle, h.second, h.third, h.len, h.table, h.named, h.fresh⟩
/-- Any party j falls at M. The others follow the static path to z, and on along xs, which may open sessions of six rounds. -/
theorem after_halt (hno : ∀ S key ρ, ¬ (Task.reshare S key ρ : Task G).Ok) {K M z I T} (h : Halt (G := G) g K M z I T) {xs z'}
    (more : MoulinHelped.Witness.Path MoulinHelped.Task.plan g z xs z') (hw : z'.1 = z.1) (slow : ∀ x ∈ xs, ∀ c ts m v, x ≠ .online (.fastSign c ts m v)) :
    ∃ (xs₀ : _) (z₀ : Stand G), Path g .init xs₀ z₀ ∧ z₀.falls = [] ∧ static z₀ = upGame (M.1, M.2.1) ∧ Calm z₀ ∧ z₀.opened = [] ∧ z₀.links = [] ∧
      z₀.s.fast.marks = [] ∧ ∀ j, ∃ (ys : _) (z₂ : Stand G), Path g (z₀.without j) ys z₂ ∧
      Follows j (upSid I) (upTable T) (z₀.without j).w z₀.s.stored (upGame (z'.1, z'.2.1)) z₂ ∧
      Quiet (z₀.without j) z₂ ((xs.map (·.up)).map cost).sum ∧ List.Forall₂ (Alike j) z.1.up.runs z₂.w.runs := by
  let _ := Bad.of (G := G) ∅
  obtain ⟨_, p₁⟩ := h.first
  obtain ⟨_, p₂⟩ := h.second
  obtain ⟨x₃, p₃⟩ := h.third
  have p₀ := PathN.append g p₁ p₂
  obtain ⟨xs₀, z₀, -, q₀, f₀, st, calm, l₀, d₀, o₀⟩ := path_of_still hno (calm_start []) rfl (g := g) (fun x m c ts msg v => (no_wave p₀ x m c ts msg).2 v)
    (still_of_path (G := G) (C := ∅) p₀.1)
  replace o₀ := o₀ fun x m c ts msg => (no_wave p₀ x m c ts msg).1
  refine ⟨_, z₀, q₀, f₀, st, calm, o₀, l₀, congrArg (·.marks) d₀, fun j => ?_⟩
  have ew : z₀.w = M.1.up := congrArg (·.1) st
  have kind (c : ℕ) (a) (e : M.1.up.runs[c]? = some a) : a.wait = none ∧ a.transcript.sid ≠ some (upSid I) ∨
      a.transcript.sid = some (upSid I) ∧ 3 ≤ a.log.length ∧ a.result = none := by
    rcases lt_or_ge c K.1.runs.length with u | u
    · obtain ⟨k₁, k₂⟩ := h.idle _ (List.getElem_mem u)
      obtain ⟨b, e', v⟩ := went_path (still_of_path (C := ∅) p₂.1) (i := c) (a := upPrep K.1.runs[c]) (by simp [upGame, u])
      have w₀ : (upPrep (C := ∅) K.1.runs[c]).wait = none := by simp only [upPrep, MoulinHelped.Run.up, k₁]; rfl
      obtain rfl := (Option.some.inj (e.symm.trans e')).trans (v.2.2.2 w₀)
      refine .inl ⟨w₀, fun q => k₂ ?_⟩
      obtain ⟨I', e₁, e₂⟩ := Option.map_eq_some_iff.1 ((up_sid _).symm.trans q)
      exact sid_up_inj.1 e₂ ▸ e₁
    · rw [up_prepRuns, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨b, e, rfl⟩ := e
      obtain ⟨k₁, k₂, k₃⟩ := h.fresh c b u e
      exact .inr ⟨(up_sid _).trans (by rw [k₁]; rfl), by simpa [upPrep, MoulinHelped.Run.up] using k₂, by simp only [upPrep, MoulinHelped.Run.up, k₃]; rfl⟩
  have fol := follows_fall (j := j) (I := upSid I) (T := upTable T) f₀ (by rw [ew, up_tables, h.table]; rfl) (fun a m => by
      rw [ew] at m
      obtain ⟨c, e⟩ := List.getElem?_of_mem m
      refine ⟨fun u => (kind c a e).elim (fun v => by rw [v.1] at u; cases u) (·.1), ?_⟩
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
      simp only [upPrep, MoulinHelped.Run.up, MoulinHelped.Private.up, h.named b mb]; rfl) fun a m u => by
    obtain ⟨c, e⟩ := List.getElem?_of_mem (ew ▸ m)
    exact (kind c a e).elim (fun v => absurd u v.2) (·.2.2)
  rw [st] at fol
  have rest := still_of_path (C := ∅) p₃.1
  have len : z.1.up.runs.length = M.1.up.runs.length := by simp [h.len]
  obtain ⟨ys, z₂, q₂, fol₂, qt⟩ := follow_path (still_of_path (C := ∅) (MoulinHelped.Witness.Path.append g p₃.1 more)) (by rw [upGame, hw]; exact len.le)
    (fun x m c ts msg v e => by
      rw [List.map_append, List.mem_append] at m
      obtain m | m := m
      · exact (no_wave p₃ x m c ts msg).2 v e
      · obtain ⟨x, u, rfl⟩ := List.mem_map.1 m
        rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> cases e
        exact slow _ u _ _ _ _ rfl) ((congrArg (·.2.fast.waits) st).symm.trans (congrArg (·.waits) d₀)) fol
  rw [List.map_append, List.map_append, List.sum_append, cost_zero fun x m c ts msg => (no_wave p₃ x m c ts msg).1, zero_add] at qt
  refine ⟨ys, z₂, q₂, fol₂, qt, ?_⟩
  · have n := fol₂.2.1
    rw [upGame, hw] at n
    have l₂ : z₂.w.runs.length = M.1.up.runs.length := by simpa [heads, Stand.without, ew] using congrArg List.length n.heads
    refine List.forall₂_of_length_eq_of_get (len.trans l₂.symm) fun c u u' => ?_
    have e : z.1.up.runs[c]? = some (z.1.up.runs.get ⟨c, u⟩) := List.getElem?_eq_getElem u
    have e' : z₂.w.runs[c]? = some (z₂.w.runs.get ⟨c, u'⟩) := List.getElem?_eq_getElem u'
    generalize z.1.up.runs.get ⟨c, u⟩ = a at e
    generalize z₂.w.runs.get ⟨c, u'⟩ = b at e'
    by_cases q : a.party = j
    · have e₀ : M.1.up.runs[c]? = some M.1.up.runs[c] := List.getElem?_eq_getElem (len ▸ u)
      generalize M.1.up.runs[c] = a₀ at e₀
      obtain ⟨a', e₁, v⟩ := went_path rest e₀
      obtain rfl := Option.some.inj (e.symm.trans e₁)
      obtain ⟨b₀, eb, b₁, b₂, b₃⟩ : ∃ b₀, (z₀.without j).w.runs[c]? = some b₀ ∧ b₀.party = a₀.party ∧ b₀.transcript = a₀.transcript ∧ b₀.log = a₀.log :=
        ⟨_, (List.getElem?_map ..).trans (congrArg (Option.map _) (show z₀.w.runs[c]? = some a₀ from ew ▸ e₀)), rfl, rfl, rfl⟩
      have eb' : b = b₀ := Option.some.inj (e'.symm.trans (n.still c _ eb (b₁.trans (v.1.symm.trans q))))
      rw [eb', Alike, b₁, b₂, b₃]
      rcases kind c a₀ e₀ with k | k
      · rw [v.2.2.2 k.1] at q ⊢; exact ⟨rfl, rfl, rfl, fun u => absurd q u⟩
      · refine ⟨v.1.symm, k.1.trans (v.2.2.1 _ k.1).symm, ?_, fun u => absurd q u⟩
        obtain ⟨l, e⟩ := v.2.1
        rw [← e, List.reverse_append, List.getElem?_append_left (by simp; omega)]
    · obtain ⟨nm, e₁, -⟩ := n.runs c a e q
      obtain rfl := Option.some.inj (e'.symm.trans e₁)
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
theorem after_cut (hno : ∀ S key ρ, ¬ (Task.reshare S key ρ : Task G).Ok) {t K M z I T} (h : MoulinHelped.Fast.Witness.Cut (G := G.static ∅) g t K M z I T) :
    ∃ (xs₀ : _) (z₀ : Stand G), Path g .init xs₀ z₀ ∧ z₀.falls = [] ∧ static z₀ = upGame (M.1, M.2.1) ∧ Calm z₀ ∧ ∀ j, ∃ (ys : _) (z₂ : Stand G),
      Path g (z₀.without j) ys z₂ ∧ Follows j (upSid I) (upTable T) (z₀.without j).w z₀.s.stored (upGame (z.1, z.2.1)) z₂ ∧
      z₂.opened = [] ∧ z₂.links = [] ∧ z₂.s.fast.marks = [] ∧ List.Forall₂ (Alike j) z.1.up.runs z₂.w.runs := by
  obtain ⟨xs₀, z₀, a, b, c, d, o, l, m, go⟩ := after_halt hno (.of h) (.nil z) rfl nofun
  refine ⟨xs₀, z₀, a, b, c, d, fun j => ?_⟩
  obtain ⟨ys, z₂, p, fol, q, like⟩ := go j
  exact ⟨ys, z₂, p, fol, (q.same rfl).trans o, q.links.trans l, (congrArg (·.marks) q.fast).trans m, like⟩
end MoulinHelped.Adaptive.Witness.Early
