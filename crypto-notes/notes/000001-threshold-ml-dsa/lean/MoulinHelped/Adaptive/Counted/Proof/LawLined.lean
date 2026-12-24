import MoulinHelped.Adaptive.Counted.Proof.LawLineAdd
import MoulinHelped.Adaptive.Proof.Sane
/-! # The runs of a state form families, so a message of a round of four has one run behind it -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority Lines
variable {G : Setup} {z : Stand G} {sp : Spoke G} {l : List (OnlineRun G)} {a a' b : OnlineRun G} {c : ℕ}

namespace Lines
/-- The run without its points. -/
def shorn (a : OnlineRun G) : OnlineRun G := { a with own := (a.own.1, 0) }
def skel (l : List (OnlineRun G)) (c : ℕ) : Option (OnlineRun G) := l[c]?.map shorn
theorem skel_get (h : l[c]? = some a) : skel l c = some (shorn a) := by rw [skel, h]; rfl
theorem skel_some (h : skel l c = some b) : ∃ a, l[c]? = some a ∧ shorn a = b := Option.map_eq_some_iff.1 h
theorem skel_free : skel l l.length = none := by simp [skel]
theorem skel_set (h : l[c]? = some a) : skel (l.set c a') = update (skel l) c (some (shorn a')) := funext fun i => by
  by_cases n : i = c
  · rw [n, update_self]; exact skel_get (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1)
  · rw [update_of_ne n, skel, List.getElem?_set_ne (Ne.symm n), skel]
theorem skel_push : skel (l ++ [a]) = update (skel l) l.length (some (shorn a)) := funext fun i => by
  rcases lt_trichotomy i l.length with n | rfl | n
  · rw [update_of_ne n.ne, skel, List.getElem?_append_left n, skel]
  · rw [update_self]; exact skel_get List.getElem?_concat_length
  · rw [update_of_ne n.ne', skel, skel, List.getElem?_eq_none n.le, List.getElem?_eq_none (by simpa using n)]
theorem skel_map {g : OnlineRun G → OnlineRun G} (h : ∀ b, shorn (g b) = shorn b) : skel (l.map g) = skel l := funext fun i => by
  rw [skel, List.getElem?_map, Option.map_map, show shorn ∘ g = shorn from funext h, skel]
end Lines

/-- The messages that were formed under a pad, by party and transcript. -/
abbrev marked (s : State G) : List (Party G × Transcript G) := s.fast.marks.map (·.1)
/-- The runs of z form families, and no transcript has two tables of streams for pads. -/
def Lined (z : Stand G) (sp : Spoke G) : Prop :=
  (∃ e, Line z.fallen z.w (skel z.s.runs) z.s.fast.waits (marked z.s) sp e) ∧ (z.links.map (·.1)).Nodup
/-- The run belongs to a batch, at one of its signers. -/
def Seated (w : World G) (a : OnlineRun G) : Prop :=
  ∃ I ∈ w.committed[a.own.1]?, I.1.1.attempts ≠ 0 ∧ a.transcript.task = I.1.1.afterCommit ∧ a.party ∈ I.1.1.signers

theorem lined_init : Lined (.init : Stand G) fun _ _ => none := ⟨⟨fun _ => [], nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, List.nodup_nil⟩
theorem Lined.came (h : Lined z sp) (m : a ∈ z.s.runs) : Came z.w a :=
  let ⟨c, x⟩ := List.getElem?_of_mem m; let ⟨_, h⟩ := h.1; (h.came c _ (skel_get x) :)
theorem Lined.seated (h : Lined z sp) (m : a ∈ z.s.runs) (u : a.party ∈ a.transcript.task.signers) : Seated z.w a := by
  let _ := Bad.of z.fallen
  obtain ⟨-, I, x, t, ok, -⟩ := h.came m
  rw [t, Task.after_keepers] at u
  refine ⟨I, x, ?_, t, u⟩
  rcases q : I.1.1 with _ | ⟨_, _, K⟩ | _ <;> rw [q] at u ok <;> try exact absurd u (notMem_empty _)
  exact (lt_of_lt_of_le (by decide) ok.2.2.2.1 : 0 < K.attempts).ne'
/-- A run of a key generation or a batch lies in the committee of its session. -/
theorem Lined.inside (h : Lined z sp) (m : a ∈ z.s.runs) {I} (x : z.w.committed[a.own.1]? = some I) (n : I.1.1.receivers = ∅) :
    G.committee a.party = I.1.1.committee := by
  obtain ⟨-, J, y, -, ok, u⟩ := h.came m
  cases x.symm.trans y
  rw [n, union_empty] at u
  exact (mem_filter.1 (ok.1 u)).2
theorem Lined.waits (h : Lined z sp) {k} (m : (c, k) ∈ z.s.fast.waits) : ∃ a ∈ z.s.runs[c]?, a.party ∉ z.fallen ∧ Seated z.w a := by
  obtain ⟨_, g⟩ := h.1
  obtain ⟨_, y, u, -⟩ := g.waits _ m
  obtain ⟨a, x, rfl⟩ := skel_some y
  exact ⟨a, x, u.1, h.seated (List.mem_of_getElem? x) u.2.1⟩
theorem Lined.gone (h : Lined z sp) (m : a ∈ z.s.runs) (f : a.party ∈ z.fallen) (p) : a.result ≠ some (some p) := fun q => by
  obtain ⟨c, x⟩ := List.getElem?_of_mem m
  obtain ⟨_, h⟩ := h.1
  have : a.result.join = none := (h.idle c _ (skel_get x)).1 f
  rw [q] at this; cases this
/-- The run that a search over all runs finds behind a message is the run that the table names. -/
theorem Lined.sender (h : Lined z sp) (d : Transcript G) (i : Party G) : sp d i = none ∧ z.sender d i = none ∧ (i, d) ∉ marked z.s ∨
    ∃ c f a l, sp d i = some (c, f) ∧ z.s.runs[c]? = some a ∧ z.sender d i = some ({ a with transcript := d, log := l }, f) := by
  obtain ⟨e, h⟩ := h.1
  rcases x : sp d i with _ | ⟨c, f⟩
  · have n : (i, d) ∉ marked z.s := fun m => by simpa [x] using h.marks i d m
    exact .inl ⟨rfl, by simp only [Stand.sender, guard, if_neg n]; rfl, n⟩
  obtain ⟨_, m, hs, mk, fit, lg, one, count⟩ := h.found x
  obtain ⟨a, ha, rfl⟩ := skel_some hs
  have found : z.s.runs.find? (fun a : OnlineRun G => a.party = i ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past) = some a := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun a : OnlineRun G =>
      a.party = i ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past) |>.2 ⟨a, List.mem_of_getElem? ha, decide_eq_true fit⟩)
    have fb := List.find?_some hb
    obtain ⟨c', y⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hb)
    obtain rfl := one c' _ (skel_get y) (of_decide_eq_true fb).1 (of_decide_eq_true fb).2.2
    exact hb.trans (y.symm.trans ha)
  obtain ⟨y, hy, rfl⟩ : ∃ y, a.log.reverse[m]? = some y ∧ y.1 = f := Option.map_eq_some_iff.1 lg
  refine .inr ⟨c, _, a, (a.log.reverse.take m).reverse, rfl, ha, ?_⟩
  simp only [Stand.sender, guard, if_pos mk, found, count, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
theorem kept_map {w w' : World G} {g : PrepRun G → PrepRun G} (e : w'.runs = w.runs.map g) (r : ∀ b, (g b).result = b.result)
    (e' : w'.committed = w.committed) : Kept w w' :=
  ⟨fun c b x y => ⟨g b, by rw [e, List.getElem?_map, x]; rfl, r b ▸ y⟩, e' ▸ List.prefix_rfl⟩
/-- A party falls. -/
theorem Lined.without (h : Lined z sp) (j : Party G) : Lined (z.without j) sp := by
  obtain ⟨⟨e, h⟩, n⟩ := h
  refine ⟨⟨e, Line.kept (w := z.w) ?_ (kept_map rfl (fun _ => rfl) rfl)⟩, n⟩
  rw [Stand.fallen_without]
  refine h.calm (fun _ a => if a.party = j then { a with wait := none, result := none } else a) (fun c => ?_) (fun c a _ => ?_) fun y m => ?_
  · simp only [skel, Stand.without, List.getElem?_map, Option.map_map]
    refine congrArg (Option.map · _) (funext fun a => ?_)
    by_cases q : a.party = j <;> simp only [comp, shorn, q, if_true, if_false]
  · split_ifs with q
    · exact ⟨rfl, rfl, rfl, rfl, .inr rfl, nofun, fun _ => .inr ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, .inl rfl, fun p m => ⟨p, m, fun _ => id⟩, fun m => .inl ((mem_insert.1 m).resolve_left q)⟩
  · obtain ⟨m, q⟩ := List.mem_filter.1 m
    refine ⟨m, fun a x f => ?_⟩
    obtain ⟨_, x', u, -⟩ := h.waits y m
    cases x.symm.trans x'
    obtain ⟨b, hb, rfl⟩ := skel_some x
    exact (mem_insert.1 f).elim (of_decide_eq_true q b hb) u.1
/-- A session is patched. -/
theorem Lined.patchAt {z : Stand G × Notes G} (h : Lined z.1 sp) (D : Finset (Party G)) (j : Party G) (no : ℕ) : Lined (Stand.patchAt D j z no).1 sp := by
  have key (o : Option (Stand G × Notes G)) (u : ∀ v, o = some v → Lined v.1 sp) : Lined (o.getD z).1 sp := by
    cases o; exacts [h, u _ rfl]
  refine key _ fun v q => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := q
  obtain ⟨⟨e, h⟩, n⟩ := h
  refine ⟨⟨e, ?_⟩, n⟩
  rw [skel_map fun b => by split_ifs with q; exacts [by rw [shorn, shorn, ← q], rfl]]
  exact h.kept (kept_map rfl (fun b => by split_ifs <;> rfl) rfl)
end MoulinHelped.Adaptive.Stored
