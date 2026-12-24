import Refine.StatelessKeygen.Proof.Coord.Reads3
import Refine.StatelessKeygen.Proof.Coord.Reads4
import Refine.StatelessKeygen.Proof.Coord.Sent
import Refine.Stateless.Proof.RoundsBase
/-! # The requests of the coordinator -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

theorem at_mem {T : Type} {N : Usize} {a : Std.Array T N} {i : ℕ} {h : i < a.val.length} {x : T} (e : x = a.val[i]) : x ∈ a.val :=
  e ▸ List.getElem_mem h
theorem wide_list {B : ℕ} (hB : B < 2 ^ 32) {L : alloc.vec.Vec keygen.seeds.Header} {d} {f : List keygen.seeds.Forward} {w}
    (hL : (toList L).Fits) (hd : GoodDeals d) (hf : f.length ≤ B ∧ ∀ x ∈ f, (toForward x).Fits) (hw : GoodWindows w) :
    (listBytes (toList L) (toDeals d) (f.map toForward) (w.map toWindow)).length ≤ 70801 + 5267 * 2 ^ 32 := by
  have := list_request_le hL hd (f := []) ⟨by simp, by simp⟩ hw
  have := counted_le (l := f.map toForward) (f := Forward.bytes) (n := 5267) (m := 2 ^ 32) (by simp; omega) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact forward_le (hf.2 a ha)
  simp only [listBytes, List.length_append, List.map_nil, counted, le_length, List.flatMap_nil, List.length_nil] at *
  omega
theorem Cut.good {l : List engine.Window} (h : Cut l) : GoodWindows l := ⟨h.1.trans (by norm_num), fun w hw => (h.2 w hw).1⟩
theorem sent_good {c : Coordinator} (h : GoodCircuit c.circuit) {r : ℕ} (hr : r < 2) {b : Bool} {v : List engine.Window}
    (e : v = if b then (c.circuit.windows.val[r]!).val else []) : GoodWindows v := by
  subst e
  split
  · rw [getElem!_pos _ _ (by simpa using hr)]
    exact (h.windows _ (List.getElem_mem _)).good
  · exact ⟨by simp, by simp⟩

variable {B : ℕ} (hB : B < 2 ^ 32) (c : Coordinator) (h : Shape B c)
include h

theorem forward_request_spec (j : Usize) (hj : j.val < 4) :
    lists.Coordinator.forward_request c j ⦃ r => ∀ x ∈ r, Wide x ⦄ := by
  unfold lists.Coordinator.forward_request
  step as ⟨o, eo⟩
  have := h.dealt.hellos o (at_mem eo)
  have hl := h.chosen.list
  cases o <;> step*
  rintro x ⟨⟩
  exact .of_good ⟨by simpa [*] using hl, by simp_all⟩
theorem pair_request_spec (j : Usize) (hj : j.val < 4) :
    ending.Coordinator.pair_request c j ⦃ r => ∀ x ∈ r, Wide x ⦄ := by
  unfold ending.Coordinator.pair_request
  step with pair_item_spec c j hj h.ending as ⟨o, ho⟩
  split
  · simp
  rename_i l el
  have hl := h.ending.repairing l el
  cases o with
  | none => simp
  | some k =>
    obtain ⟨l', e', hk⟩ := ho k rfl
    obtain rfl : l = l' := by simpa [el] using e'
    step as ⟨a, ea⟩
    step as ⟨v, ev⟩
    rw [getElem!_pos c.dealt.items.val _ (by simpa using hl), ← ea, getElem!_pos a.val _ (by simpa using hj), ← ev] at hk
    step as ⟨p, ep⟩
    have := (h.dealt.items a (at_mem ea) v (at_mem ev)).2 p (ep ▸ List.getElem_mem _)
    obtain ⟨p, q⟩ := p
    simp only [BuiltinClone, bind_tc_ok]
    step*
    rintro x ⟨⟩
    exact .of_good this
include hB
theorem repair_request_spec (j : Usize) (hj : j.val < 4) : ending.Coordinator.repair_request c j ⦃ r => Wide r ⦄ := by
  unfold ending.Coordinator.repair_request
  step as ⟨L, eL⟩
  step with deals_for_spec c j hj h.dealt as ⟨d, hd⟩
  step as ⟨f, ef⟩
  step as ⟨f', ef'⟩
  step with replies_spec c h.circuit as ⟨r, hr⟩
  step with first_signatures_spec _ _ h.circuit.finals as ⟨s, hs⟩
  simp only [commits, bind_tc_ok]
  step with first_signatures_spec _ _ h.chosen.signed.2 as ⟨t, ht⟩
  subst eL ef'
  refine ⟨fun v hv => (hr.2 v hv).1, ?_⟩
  have := wide_list hB h.chosen.list hd (h.chosen.forwards _ (at_mem ef)) (w := []) ⟨by simp, by simp⟩
  have := vectors_le hr.1.le hr.2; have := hs.length_le; have := ht.length_le
  simp only [toStep, Step.bytes, List.length_append, le_length, List.map_nil] at *
  omega
theorem bare_request_wide (j : Usize) (a : Ask) (hj : j.val < 4) (ha : GoodAsk a) :
    Coordinator.bare_request c j a ⦃ r => ∀ x ∈ r, Wide x ⦄ := by
  unfold Coordinator.bare_request
  cases a <;> dsimp only
  case Marks | Hello | Sign => simp only [spec_ok]; rintro x ⟨⟩; exact .of_good trivial
  case Tags => simp only [spec_ok]; rintro x ⟨⟩; exact .of_good ha
  case Deal =>
    step as ⟨v, ev⟩
    rintro x ⟨⟩
    exact .of_good (ev ▸ h.shown)
  case List b =>
    step as ⟨L, eL⟩
    step with deals_for_spec c j hj h.dealt as ⟨d, hd⟩
    step as ⟨f, ef⟩
    step as ⟨f', ef'⟩
    step as ⟨v, ev⟩
    subst eL ef'
    rintro x ⟨⟩
    have := wide_list hB h.chosen.list hd (h.chosen.forwards _ (at_mem ef)) (sent_good h.circuit (by simp) ev)
    exact ⟨trivial, by simp only [toStep, Step.bytes, List.length_append, le_length]; omega⟩
  case Forward => exact forward_request_spec c h _ ha
  case Commit b =>
    step as ⟨o, ho⟩
    step as ⟨v, ev⟩
    step as ⟨v', ev'⟩
    step as ⟨u, eu⟩
    rintro x ⟨⟩
    exact .of_good ⟨fun y hy => h.chosen.certificate y (ho y hy), ev' ▸ h.circuit.opened.1 v (at_mem ev),
      sent_good h.circuit (by simp) eu⟩
  case Prove =>
    step as ⟨v, ev⟩
    step as ⟨v', ev'⟩
    step with all_windows_spec c h.circuit.windows as ⟨u, h1, h2⟩
    rintro x ⟨⟩
    exact .of_good ⟨ev' ▸ h.circuit.opened.1 v (at_mem ev), h1.trans (by norm_num), fun w hw => (h2 w hw).1⟩
  case Ends =>
    step with ends_request_spec c j hj h.circuit as ⟨r, hr⟩
    rintro x ⟨⟩; exact .of_good hr
  case Cubes =>
    step with cubes_request_spec c j hj h.circuit h.chosen.signed.2 as ⟨r, hr⟩
    rintro x ⟨⟩; exact .of_good hr
  case Key | Final => exact spec_mono (opening_request_total c j _ hj (by simp)) fun r hr x hx => .of_good (hr h.circuit x hx)
  case Repair =>
    step with repair_request_spec hB c h j hj as ⟨r, hr⟩
    rintro x ⟨⟩; exact hr
  case Pair => exact pair_request_spec c h j hj

/-- Each value that m can give has P. -/
def Only {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ r, m = ok r → P r
omit h hB in
theorem Only.ok {α : Type} {P : α → Prop} {a : α} (g : P a) : Only (ok a) P := fun _ e => Result.ok_injective e ▸ g
omit h hB in
theorem Only.bind {α β : Type} {m : Result α} {f : α → Result β} {P : β → Prop} (g : ∀ a, Only (f a) P) : Only (m >>= f) P :=
  fun _ e => let ⟨a, _, e⟩ := Stateless.Round.of_bind e; g a _ e
omit h hB in
theorem Only.pair {α β γ : Type} {f : α → β → Result γ} {x : α × β} {P : γ → Prop} (g : ∀ a b, Only (f a b) P) :
    Only (Std.uncurry f x) P := g x.1 x.2
omit h hB in
theorem Only.then {α β : Type} {m : Result α} {f : α → Result β} {Q : α → Prop} {P : β → Prop} (g : Only m Q)
    (k : ∀ a, Q a → Only (f a) P) : Only (m >>= f) P := fun _ e => let ⟨a, x, e⟩ := Stateless.Round.of_bind e; k a (g a x) _ e
/-- The step shows no certificate but the one held, and a step that may show one has its sizes. -/
def Carries (c : Coordinator) (s : Step) : Prop := Trip.Plain s ∧ ∀ y ∈ s.certificate, y ∈ c.chosen.certificate.map toCertificate
/-- The step is of another kind than commit. -/
def Other : keygen.wire.Request → Prop
  | .Commit .. => False
  | _ => True
omit h hB in
theorem Other.carries {x} (g : Other x) : Carries c (toStep x) := by
  cases x <;> first | exact g.elim | exact ⟨fun _ _ _ => nofun, nofun⟩
theorem bare_request_spec (j : Usize) (a : Ask) (hj : j.val < 4) (ha : GoodAsk a) :
    Coordinator.bare_request c j a ⦃ r => ∀ x ∈ r, Wide x ∧ Carries c (toStep x) ⦄ := by
  by_cases k : ∃ b, a = .Commit b
  · obtain ⟨b, rfl⟩ := k
    unfold Coordinator.bare_request
    dsimp only
    step as ⟨o, ho⟩
    step as ⟨v, ev⟩
    step as ⟨v', ev'⟩
    step as ⟨u, eu⟩
    rintro x ⟨⟩
    have g : GoodStep (.Commit o v' u) := ⟨fun y hy => h.chosen.certificate y (ho y hy),
      ev' ▸ h.circuit.opened.1 v (at_mem ev), sent_good h.circuit (by simp) eu⟩
    refine ⟨.of_good g, fun _ _ _ _ => ⟨fun y hy => ?_, by simpa [Vector14] using g.2.1.2, by simpa using g.2.2.1, fun y hy => ?_⟩,
      fun y hy => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact g.1 z hz
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact ⟨g.2.2.2 z hz, by simp [toWindow]⟩
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact Option.map_eq_some_iff.2 ⟨z, ho z hz, rfl⟩
  have other : Only (Coordinator.bare_request c j a) (∀ x ∈ ·, Other x) := by
    unfold Coordinator.bare_request
    cases a <;> dsimp only
    case Commit b => exact absurd ⟨b, rfl⟩ k
    case Ends | Cubes | Repair =>
      refine .then (Q := Other) ?_ fun _ g => .ok (by rintro _ ⟨⟩; exact g)
      simp only [circuit.Coordinator.ends_request, circuit.Coordinator.cubes_request, ending.Coordinator.repair_request]
      repeat' first | exact .ok trivial | refine .bind fun _ => ?_ | refine .pair fun _ _ => ?_ | split
    all_goals
      try simp only [lists.Coordinator.forward_request, circuit.Coordinator.opening_request, ending.Coordinator.pair_request]
      repeat' first | exact .ok (by rintro _ ⟨⟩; trivial) | exact .ok nofun | refine .bind fun _ => ?_ | refine .pair fun _ _ => ?_ | split
  obtain ⟨r, e, g⟩ := spec_imp_exists (bare_request_wide hB c h j a hj ha)
  rw [e, spec_ok]
  exact fun x hx => ⟨g x hx, (other r e x hx).carries c⟩

/-- A request that can be written, in under 2^48 bytes with its stamp, in which a party reads no certificate but the one held. -/
def Sendable (c : Coordinator) (x : keygen.wire.Request) : Prop := LowRequest x ∧ (toRequest x).bytes.length + 33 < 2 ^ 48 ∧
  ∀ r ∈ Request.bare (toRequest x).bytes, ∀ y ∈ r.certificates, y ∈ c.chosen.certificate.map toCertificate
omit h hB in
theorem Wide.one {x} (w : Wide x ∧ Carries c (toStep x)) : Sendable c x := by
  obtain ⟨⟨l, n⟩, p, g⟩ := w
  have e : toRequest x = .one (toStep x) := by cases x <;> first | rfl | exact l.elim
  refine ⟨by cases x <;> first | exact l | exact l.elim, e ▸ (Nat.add_le_add_right n 33).trans_lt (by norm_num), fun r hr y hy => ?_⟩
  rw [e] at hr
  rw [Trip.read_certificates (r := .one _) p hr] at hy
  exact g y (by simpa [Request.certificates] using hy)
omit h hB in
theorem Wide.on {x} (w : Wide x ∧ Carries c (toStep x)) (v) : Sendable c (.At v x) :=
  ⟨w.1.1, by have := w.1.2; simp [toRequest, Request.bytes]; omega, fun r hr y hy => by
    rw [Trip.read_certificates (r := .on _ _) ⟨by simp, w.2.1⟩ hr] at hy
    exact w.2.2 y (by simpa [Request.certificates] using hy)⟩
omit h hB in
theorem Wide.whole {l : alloc.vec.Vec keygen.wire.Request} (n : l.val.length ≤ 7)
    (w : ∀ x ∈ l.val, Wide x ∧ Carries c (toStep x)) : Sendable c (.Whole l) := by
  refine ⟨fun s hs => (w s hs).1.1, ?_, fun r hr y hy => ?_⟩
  · have := counted_le (l := l.val.map toStep) (f := (str4 ·.bytes)) (n := 4 + 2 ^ 45) (m := 7) (by simpa using n) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := (w a ha).1.2; simp [str4]; omega
    simp only [toRequest, Request.bytes, List.length_append, le_length]; omega
  · rw [Trip.read_certificates (r := .whole _) ⟨by simpa using n, fun s hs => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact (w a ha).2.1⟩ hr] at hy
    obtain ⟨s, hs, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    exact (w a ha).2.2 y (by simpa using hy)
theorem whole_request_spec (j : Usize) (a : Ask) (hj : j.val < 4) (ha : GoodAsk a) :
    Coordinator.whole_request c j a ⦃ r => ∀ x ∈ r, Sendable c x ⦄ := by
  unfold Coordinator.whole_request Coordinator.whole_request_loop
  have := usize_big
  step as ⟨n, hn⟩
  refine turns _ (fun k l => l.val.length ≤ k ∧ ∀ x ∈ l.val, Wide x ∧ Carries c (toStep x)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' l hk e hl
    simp only [Coordinator.whole_request_loop.body, e, bind_tc_ok]
    step as ⟨b, eb⟩
    have gb : GoodAsk b := by
      have := at_mem eb
      simp [Array.make] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    step with bare_request_spec hB c h j b hj gb as ⟨o, ho⟩
    cases o <;> simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok] <;> step*
    rw [steps1_post]
    exact ⟨by simp; omega, fun x hx => (List.mem_append.1 hx).elim (hl.2 x) fun hx => ho x (by simpa [eq_comm] using hx)⟩
  · intro it it' l e hl
    simp only [Coordinator.whole_request_loop.body, e, bind_tc_ok]
    step with bare_request_spec hB c h j a hj ha as ⟨o, ho⟩
    cases o <;> simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok] <;> step*
    rintro x ⟨⟩
    refine Wide.whole c (by rw [steps1_post]; simp; omega) fun x hx => ?_
    rw [steps1_post] at hx
    exact (List.mem_append.1 hx).elim (hl.2 x) fun hx => ho x (by simpa [eq_comm] using hx)
theorem request_spec {C : Calls} (law : Laws C) (j : Usize) (a : Ask) (hj : j.val < 4) (ha : GoodAsk a) :
    Coordinator.request c j a ⦃ r => ∀ x ∈ r, Sendable c x ⦄ := by
  have bare := bare_request_spec hB c h j a hj ha
  have plain : Coordinator.bare_request c j a ⦃ r => ∀ x ∈ r, Sendable c x ⦄ := spec_mono bare fun r hr x hx => Wide.one c (hr x hx)
  have named (v) : (do
      let o ← Coordinator.bare_request c j a
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At v r))) ⦃ r => ∀ x ∈ r, Sendable c x ⦄ := by
    step with bare as ⟨o, ho⟩
    cases o <;> simp only [spec_ok]
    · simp
    · rintro x ⟨⟩; exact Wide.on c (ho _ rfl) v
  unfold Coordinator.request
  step as ⟨b⟩
  split
  · exact whole_request_spec hB c h j a hj ha
  cases a <;> dsimp only
  case Commit | Prove | Key | Final => exact spec_bind (view_after_spec law c _ (by simp) h.circuit) fun v _ => named v
  case Ends | Sign | Cubes => exact spec_bind (check_context_spec law c h.circuit) fun v _ => named v.1
  all_goals exact plain

end Refine.StatelessKeygen.Coord
