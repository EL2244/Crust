import Gyre.Records.Late.Proof.Facts
import Gyre.Reshare.Proof.Program
/-! # The translation under a sane record is one to one -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid forget)
variable {p : Setup} {κ : Kinds p} {ρ : Record κ}

/-- The points that name parties are one to one. -/
theorem point_inj (hN : p.N ≤ 2 ^ 20) : Function.Injective (Engine.point (p := p)) := by
  intro i j h
  have h1 : ((i.val : ℕ) : Fq) = (j.val : ℕ) := by simpa [Engine.point] using h
  have hi := i.isLt; have hj := j.isLt
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at h1
  exact Fin.ext h1

theorem mem_zipIdx_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ n, (a, n) ∈ l.zipIdx := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
  exact ⟨n, List.mem_zipIdx_iff_getElem?.2 (by simpa using hn)⟩

theorem listOf_eq (hB : Bound ρ.log) {job M obj key sid} (hl : .datum (.list job M obj key) sid ∈ ρ.log) :
    ∃ n, listOf ρ sid = some (job, M, n) := by
  unfold listOf
  cases hf : ρ.log.zipIdx.findSome? (fun | (.datum (.list job M ..) d, n) => if d = sid then some (job, M, n) else none | _ => none) with
  | none =>
    obtain ⟨n, hn⟩ := mem_zipIdx_of_mem hl
    have := List.findSome?_eq_none_iff.1 hf _ hn
    simp at this
  | some y =>
    obtain ⟨⟨e, n⟩, he, hy⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨e', -⟩ := List.mem_zipIdx_iff_getElem?.1 he |> fun h => (⟨e, h⟩ : ∃ e', _)
    match e, hy with
    | .datum (.list job' M' obj' key') d, hy =>
      simp only at hy
      split at hy
      · rename_i hd; subst hd
        have hm : Entry.datum (.list job' M' obj' key') d ∈ ρ.log := by
          have := List.mem_zipIdx_iff_getElem?.1 he; exact List.mem_of_getElem? (by simpa using this)
        have := hB _ _ _ hl hm
        simp only [Datum.list.injEq] at this
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact ⟨n, hy.symm⟩
      · cases hy

theorem findSome_of_unique {α β : Type} {l : List α} {f : α → Option β} {a : α} {b : β} (ha : a ∈ l) (hb : f a = some b)
    (u : ∀ a' ∈ l, ∀ b', f a' = some b' → b' = b) : l.findSome? f = some b := by
  cases hf : l.findSome? f with
  | none => have := List.findSome?_eq_none_iff.1 hf a ha; rw [hb] at this; cases this
  | some c => obtain ⟨a', ha', hc⟩ := List.exists_of_findSome?_eq_some hf; rw [u a' ha' c hc]

theorem view_eq (hB : Bound ρ.log) {sid c m D h u head} (hl : .datum (.first sid c m D h u) head ∈ ρ.log) (rest : View p) :
    view ρ head rest = .dealt D (fun i => (h i).map (header' ρ sid i)) :: rest := by
  unfold view
  rw [findSome_of_unique (b := .dealt D (fun i => (h i).map (header' ρ sid i)) :: rest) hl (by simp) ?_]; · rfl
  intro a ha b hb
  match a, hb with
  | .datum (.first sid' c' m' D' h' u') d, hb =>
    simp only at hb; split at hb
    · rename_i hd; subst hd
      have := hB _ _ _ hl ha; simp only [Datum.first.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this; cases hb; rfl
    · cases hb

theorem comOf_eq (hB : Bound ρ.log) {job M obj key sid} (hl : .datum (.list job M obj key) sid ∈ ρ.log) : comOf ρ sid = job.com := by
  obtain ⟨n, e⟩ := listOf_eq hB hl; simp [comOf, e]
theorem settingOf_eq (hB : Bound ρ.log) {job M obj key sid} (hl : .datum (.list job M obj key) sid ∈ ρ.log) :
    settingOf ρ sid = job.setting := by
  obtain ⟨n, e⟩ := listOf_eq hB hl; simp [settingOf, e]
theorem sid'_list (hB : Bound ρ.log) {job M obj key sid} (hl : .datum (.list job M obj key) sid ∈ ρ.log) :
    sid' ρ sid = (task' ρ job, members ρ sid) := by
  obtain ⟨n, e⟩ := listOf_eq hB hl; simp [sid', e]

theorem body_eq (hB : Bound ρ.log) {v d} (hl : .datum (.body v) d ∈ ρ.log) : body ρ d = v := by
  have e : ∃ v, Entry.datum (.body v) d ∈ ρ.log := ⟨v, hl⟩
  have := hB _ _ _ (epsilon_spec e) hl
  simpa [body] using this

theorem gamma_eq {ν} (hI : Inv ν ρ) {sid i d a γ} (h₁ : .datum (.dealt sid (num (comOf ρ sid) i) d) a ∈ ρ.log)
    (h₂ : .read (.challenge a) γ ∈ ρ.log) : gamma ρ sid i d = γ := by
  have e : ∃ γ a, Entry.datum (.dealt sid (num (comOf ρ sid) i) d) a ∈ ρ.log ∧ Entry.read (.challenge a) γ ∈ ρ.log := ⟨γ, a, h₁, h₂⟩
  obtain ⟨a', h₁', h₂'⟩ := epsilon_spec e
  obtain rfl := hI.data _ _ _ h₁ h₁'
  exact hI.reads _ _ _ h₂' h₂

variable {ν : Fin p.procs → κ.Digest}
theorem hello_inj (hν : Function.Injective ν) (hI : Inv ν ρ) {n n' : ℕ} {y y'} (h : ρ.procs[n]? = some y)
    (h' : ρ.procs[n']? = some y') (e : y.hello = y'.hello) : n = n' := by
  obtain ⟨-, ⟨hn, a⟩, -⟩ := hI.honest n y h
  obtain ⟨-, ⟨hn', a'⟩, -⟩ := hI.honest n' y' h'
  have := hν (a.symm.trans ((congrArg Prod.fst e).trans a'))
  simpa using this

theorem list_unique (hB : Bound ρ.log) {j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂ sid} (h₁ : .datum (.list j₁ M₁ o₁ k₁) sid ∈ ρ.log)
    (h₂ : .datum (.list j₂ M₂ o₂ k₂) sid ∈ ρ.log) : j₁ = j₂ ∧ M₁ = M₂ ∧ o₁ = o₂ ∧ k₁ = k₂ := by
  have := hB _ _ _ h₁ h₂; simpa using this

theorem find_of_unique {α : Type} {l : List α} {f : α → Bool} {a : α} (ha : a ∈ l) (hf : f a) (u : ∀ b ∈ l, f b → b = a) :
    l.find? f = some a := by
  cases h : l.find? f with
  | none => have := List.find?_eq_none.1 h a ha; simp_all
  | some b => rw [u b (List.mem_of_find?_eq_some h) (List.find?_some h)]

theorem batch_of {b : Option (κ.Digest × Hellos κ)} {sid : κ.Digest} (h : b.map (·.1) = some sid) : ∃ M, b = some (sid, M) := by
  cases b with
  | none => cases h
  | some c => obtain ⟨a, M⟩ := c; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact ⟨M, rfl⟩

theorem member_eq (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid i} {n : ℕ} {y} (hy : ρ.procs[n]? = some y)
    (hp : y.party = i) (hb : y.batch.map (·.1) = some sid) : ρ.member sid i = some (y, n) := by
  unfold State.member
  refine find_of_unique (List.mem_zipIdx_iff_getElem?.2 (by simpa using hy)) (by simp [hp, hb]) fun ⟨y', n'⟩ hm hf => ?_
  have hy' : ρ.procs[n']? = some y' := by simpa using List.mem_zipIdx_iff_getElem?.1 hm
  simp only [decide_eq_true_eq] at hf
  obtain ⟨hp', hb'⟩ := hf
  obtain ⟨M, e₁⟩ := batch_of hb
  obtain ⟨M', e₂⟩ := batch_of hb'
  have m₁ := List.mem_of_getElem? hy; have m₂ := List.mem_of_getElem? hy'
  obtain ⟨o₁, l₁, -⟩ := hI.joined y m₁ sid M e₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined y' m₂ sid M' e₂
  obtain ⟨-, rfl, -, -⟩ := list_unique hB l₁ l₂
  have a₁ := hI.listed y m₁ _ e₁; have a₂ := hI.listed y' m₂ _ e₂
  simp only [hp, hp'] at a₁ a₂
  have := hello_inj hν hI hy' hy (Option.some.inj (a₂.symm.trans a₁))
  subst this; rw [hy] at hy'; cases hy'; rfl

theorem members_eq (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {job M obj key sid}
    (hl : .datum (.list job M obj key) sid ∈ ρ.log) (i : Party p) : ((members ρ sid i).isSome ↔ (M i).isSome) ∧
    (i ∉ p.C → ∀ m ∈ M i, ∃ n, members ρ sid i = some n ∧ ∃ y, ρ.procs[n]? = some y ∧ y.hello = m ∧ y.party = i) := by
  obtain ⟨n₀, e⟩ := listOf_eq hB hl
  refine ⟨by simp [members, e], fun hi m hm => ?_⟩
  obtain ⟨y, hy, hp, -, hh⟩ := (hI.lists _ _ _ _ _ hl).2.2.2.2.1 i hi m hm
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hy
  have ex : ∃ a ∈ ρ.procs, (fun z : Proc κ => decide (z.hello = m)) a = true := ⟨y, hy, by simp [hh]⟩
  have lt := List.findIdx_lt_length_of_exists ex
  have ok := List.findIdx_getElem (w := lt)
  simp only [decide_eq_true_eq] at ok
  refine ⟨ρ.procs.findIdx (·.hello = m), by
    have hm' : M i = some m := hm
    simp [members, e, hm', hi], _, List.getElem?_eq_getElem lt, ok, ?_⟩
  have := hello_inj hν hI (List.getElem?_eq_getElem lt) hk (ok.trans hh.symm)
  have h2 : ρ.procs[ρ.procs.findIdx (·.hello = m)]? = some y := by rw [this]; exact hk
  rw [List.getElem?_eq_getElem lt] at h2; cases h2; exact hp

/-- A transcript's digest has one first digest and one list of events. -/
theorem chain_unique (hB : Bound ρ.log) {h₁ h₂ : κ.Digest} (hh₁ : Heads ρ h₁) (hh₂ : Heads ρ h₂) {r₁ : View p} {V : κ.Digest}
    (c₁ : Chain ρ.log h₁ r₁ V) : ∀ {r₂}, Chain ρ.log h₂ r₂ V → h₁ = h₂ ∧ r₁ = r₂ := by
  obtain ⟨sid₁, _, _, D₁, g₁, u₁, f₁⟩ := hh₁
  obtain ⟨sid₂, _, _, D₂, g₂, u₂, f₂⟩ := hh₂
  induction c₁ with
  | nil =>
    intro r₂ c₂
    cases c₂ with
    | nil => exact ⟨rfl, rfl⟩
    | snoc _ hm => have := hB _ _ _ f₁ hm; cases this
  | snoc c₁' hm₁ ih =>
    intro r₂ c₂
    cases c₂ with
    | nil => have := hB _ _ _ f₂ hm₁; cases this
    | snoc c₂' hm₂ =>
      have := hB _ _ _ hm₁ hm₂
      simp only [Datum.next.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨rfl, rfl⟩ := ih c₂'
      exact ⟨rfl, rfl⟩

theorem viewAt_eq (hB : Bound ρ.log) {head : κ.Digest} {rest : View p} {V : κ.Digest} (hh : Heads ρ head)
    (c : Chain ρ.log head rest V) : viewAt ρ V = view ρ head rest := by
  have e : ∃ y : κ.Digest × View p, Heads ρ y.1 ∧ Chain ρ.log y.1 y.2 V := ⟨(head, rest), hh, c⟩
  obtain ⟨a, b⟩ := epsilon_spec e
  obtain ⟨h1, h2⟩ := chain_unique hB a hh b c
  simp only [viewAt]; rw [h1, h2]

theorem listOf_spec {sid : κ.Digest} {j M} {n : ℕ} (h : listOf ρ sid = some (j, M, n)) :
    ∃ obj key, ρ.log[n]? = some (.datum (.list j M obj key) sid) := by
  obtain ⟨⟨e, n'⟩, he, hy⟩ := List.exists_of_findSome?_eq_some h
  have hn := List.mem_zipIdx_iff_getElem?.1 he
  cases e with
  | datum a d =>
    cases a with
    | list j' M' obj key =>
      simp only at hy; split at hy
      · rename_i hd; subst hd; cases hy; exact ⟨obj, key, by simpa using hn⟩
      · cases hy
    | _ => simp at hy
  | read _ _ => simp at hy

/-- The key that a list names is the key of the task. -/
theorem key_of_list (hI : Inv ν ρ) (hB : Bound ρ.log) {j M obj key sid} (hl : .datum (.list j M obj key) sid ∈ ρ.log) :
    ∃ x ∈ ρ.procs, x.job = j ∧ key = x.named := by
  obtain ⟨⟨x, hx, hj, hb, -⟩, -⟩ := hI.lists _ _ _ _ _ hl
  obtain ⟨obj', l', -⟩ := hI.joined x hx sid M hb
  obtain ⟨-, -, -, rfl⟩ := list_unique hB hl l'
  exact ⟨x, hx, hj, rfl⟩

theorem stored_spec {s : State κ} {i : Party p} {a : κ.Digest} {k : Share κ} (h : s.stored i a = some k) :
    k ∈ s.disk ∧ k.party = i ∧ k.line.name = a :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The line of a process is stored under the name of its job. -/
theorem held_line (hI : Inv ν ρ) {x : Proc κ} (hx : x ∈ ρ.procs) {a : Line κ} (ha : x.line = some a) :
    ρ.Held a ∧ x.job.name = some a.name ∧ a.com = x.job.com := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨-, -, hl, hc, -⟩ := hI.honest n x hn
  rw [ha] at hl
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hl.symm
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨m, -, e⟩ := stored_spec hs
  obtain ⟨a', ha', ec⟩ := hc (by simp [hb])
  rw [Option.mem_def, ha] at ha'; cases ha'
  exact ⟨⟨k, m, rfl⟩, by rw [hb, e], ec⟩

/-- A process has a line if and only if its job names a key. -/
theorem line_isSome (hI : Inv ν ρ) {x : Proc κ} (hx : x ∈ ρ.procs) : x.line.isSome ↔ x.job.name.isSome := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨-, -, -, hc, -⟩ := hI.honest n x hn
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
    simp [(held_line hI hx ha).2.1]
  · obtain ⟨a, ha, -⟩ := hc h
    rw [Option.mem_def] at ha; simp [ha]

theorem held_old (hI : Inv ν ρ) {a old c sid V} (h : ρ.Held (.moved a old c sid V)) : ρ.Held old := by
  obtain ⟨k, hk, e⟩ := h
  have := (hI.disk k hk).2.2
  rw [e] at this
  obtain ⟨-, x, hx, -, hl, -⟩ := this
  exact (held_line hI hx hl).1

theorem held_root (hI : Inv ν ρ) {a : Line κ} (h : ρ.Held a) : ρ.Held a.root := by
  induction a with
  | born => exact h
  | moved _ _ _ _ _ ih => exact ih (held_old hI h)

/-- A stored sharing of a fit committee has a fit path, since a newcomer takes a share from a fit committee alone. -/
theorem held_fit (hI : Inv ν ρ) {a : Line κ} (h : ρ.Held a) (fit : a.com.Fit) : a.Fit := by
  induction a with
  | born => exact fit
  | moved a old c sid V ih =>
    refine ⟨ih (held_old hI h) ?_, fit⟩
    obtain ⟨k, hk, e⟩ := h
    have := (hI.disk k hk).2.2
    rw [e] at this
    obtain ⟨-, x, hx, hj, hl, -, -, hc⟩ := this
    rw [(held_line hI hx hl).2.2, hj]; exact hc

/-- The job of the batch that made a sharing. -/
def Line.job : Line κ → Job κ | .born _ c .. => .keygen c | .moved _ old c .. => .reshare c old.name
/-- The transcript at which the sharing was made. -/
def Line.at : Line κ → κ.Digest | .born _ _ _ V .. | .moved _ _ _ _ V => V

theorem gift_mem {s : State κ} {i : Party p} {sid V : κ.Digest} (h : (s.gift i sid V).isSome) : ∃ y ∈ s.gifts, y.1 = (i, sid, V) := by
  unfold State.gift at h
  rw [Option.isSome_map, List.find?_isSome] at h
  simpa using h

/-- A stored sharing has its name, its list, a first transcript and a chain in the record. -/
theorem held_src (hI : Inv ν ρ) (hB : Bound ρ.log) {a : Line κ} (h : ρ.Held a) :
    .datum (.name a.sid a.at a.key.1 a.key.2) a.name ∈ ρ.log ∧ (∃ M o k, .datum (.list a.job M o k) a.sid ∈ ρ.log) ∧
      ∃ c m D g u head rest, .datum (.first a.sid c m D g u) head ∈ ρ.log ∧ Chain ρ.log head rest a.at := by
  obtain ⟨k, hk, e⟩ := h
  have := (hI.disk k hk).2.2
  rw [e] at this
  cases a with
  | born a c sid V rho t =>
    obtain ⟨hn, x, hx, -, hj, hb, W, hW, rest, -, ch⟩ := this
    obtain ⟨M, hM⟩ := batch_of hb
    obtain ⟨o, l, -⟩ := hI.joined x hx _ M hM
    obtain ⟨-, -, -, g, u, f, -⟩ := hI.tested x hx _ hM W hW
    exact ⟨hn, ⟨_, _, _, hj ▸ l⟩, _, _, _, _, _, _, _, f, ch⟩
  | moved a old c sid V =>
    obtain ⟨hn, x, hx, hj, -, hb, hg, -⟩ := this
    obtain ⟨M, hM⟩ := batch_of hb
    obtain ⟨o, l, -⟩ := hI.joined x hx _ M hM
    obtain ⟨y, hy, ey⟩ := gift_mem hg
    obtain ⟨x', hx', -, -, hb', W, hW, rest, d, -, ch, -⟩ := hI.gifts y hy
    rw [ey] at hb' ch
    obtain ⟨M', hM'⟩ := batch_of hb'
    obtain ⟨-, -, -, g, u, f, -⟩ := hI.tested x' hx' _ hM' W hW
    exact ⟨hn, ⟨_, _, _, hj ▸ l⟩, _, _, _, _, _, _, _, f, ch⟩

/-- A name has one path. -/
theorem line_eq (hI : Inv ν ρ) (hB : Bound ρ.log) {a b : Line κ} (ha : ρ.Held a) (hb : ρ.Held b) (e : a.name = b.name) : a = b := by
  induction a generalizing b with
  | born a c sid V rho t =>
    obtain ⟨n₁, ⟨_, _, _, l₁⟩, -⟩ := held_src hI hB ha
    obtain ⟨n₂, ⟨_, _, _, l₂⟩, -⟩ := held_src hI hB hb
    rw [← e] at n₂
    have en := hB _ _ _ n₁ n₂
    simp only [Datum.name.injEq] at en
    rw [← en.1] at l₂
    have ej := (list_unique hB l₁ l₂).1
    cases b with
    | born => simp only [Line.job, Job.keygen.injEq] at ej; simp_all [Line.sid, Line.at, Line.key, Line.name]
    | moved => cases ej
  | moved a old c sid V ih =>
    obtain ⟨n₁, ⟨_, _, _, l₁⟩, -⟩ := held_src hI hB ha
    obtain ⟨n₂, ⟨_, _, _, l₂⟩, -⟩ := held_src hI hB hb
    rw [← e] at n₂
    have en := hB _ _ _ n₁ n₂
    simp only [Datum.name.injEq] at en
    rw [← en.1] at l₂
    have ej := (list_unique hB l₁ l₂).1
    cases b with
    | born => cases ej
    | moved a' old' c' sid' V' =>
      simp only [Line.job, Job.reshare.injEq] at ej
      obtain rfl := ih (held_old hI ha) (held_old hI hb) ej.2
      simp_all [Line.sid, Line.at, Line.name]

theorem lineOf_eq (hI : Inv ν ρ) (hB : Bound ρ.log) {a : Line κ} (ha : ρ.Held a) : lineOf ρ a.name = some a := by
  unfold lineOf
  cases h : ρ.disk.find? (·.line.name = a.name) with
  | none =>
    obtain ⟨k, hk, rfl⟩ := ha
    have := List.find?_eq_none.1 h k hk; simp at this
  | some k =>
    exact congrArg some (line_eq hI hB ⟨k, List.mem_of_find?_eq_some h, rfl⟩ ha (by simpa using List.find?_some h))

theorem nameOf_eq (hI : Inv ν ρ) (hB : Bound ρ.log) {a : Line κ} (ha : ρ.Held a) : nameOf ρ a.name = name' ρ a := by
  simp [nameOf, lineOf_eq hI hB ha]

theorem name_sid (hI : Inv ν ρ) (hB : Bound ρ.log) {a : Line κ} (ha : ρ.Held a) : (name' ρ a).sid = sid' ρ a.sid := by
  obtain ⟨-, ⟨_, _, _, l⟩, -⟩ := held_src hI hB ha
  rw [sid'_list hB l]
  have es := settingOf_eq hB l
  cases a with
  | born a c sid V rho t => simp only [name', Name.sid, task', Line.job, Line.sid] at es ⊢; rw [es]
  | moved a old c sid V =>
    simp only [name', Name.sid, task', Line.job, Line.sid] at es ⊢; rw [es, nameOf_eq hI hB (held_old hI ha)]

theorem line_job (hI : Inv ν ρ) (hB : Bound ρ.log) {x y : Proc κ} (hx : x ∈ ρ.procs) (hy : y ∈ ρ.procs) (e : x.job.name = y.job.name) :
    x.line = y.line := by
  cases ha : x.line with
  | none =>
    have := (line_isSome hI hy).trans (e ▸ (line_isSome hI hx).symm)
    rw [ha] at this; exact Eq.symm (by simpa using this)
  | some a =>
    have := (line_isSome hI hy).trans (e ▸ (line_isSome hI hx).symm)
    rw [ha] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (this.2 rfl)
    obtain ⟨h₁, n₁, -⟩ := held_line hI hx ha
    obtain ⟨h₂, n₂, -⟩ := held_line hI hy hb
    rw [hb, line_eq hI hB h₁ h₂ (Option.some.inj (n₁.symm.trans (e.trans n₂)))]

theorem named_eq (hI : Inv ν ρ) (hB : Bound ρ.log) {x y : Proc κ} (hx : x ∈ ρ.procs) (hy : y ∈ ρ.procs) (e : x.job = y.job) :
    x.named = y.named := by
  unfold Face.named; rw [line_job hI hB hx hy (by rw [e])]

theorem task_name (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) : (task' ρ x.job).name = x.line.map (name' ρ) := by
  rw [task'_name]
  cases ha : x.line with
  | none =>
    have := line_isSome hI hx
    rw [ha] at this
    have : x.job.name = none := by simpa using this
    rw [this]; rfl
  | some a =>
    obtain ⟨h₁, n₁, -⟩ := held_line hI hx ha
    rw [n₁, Option.map_some, Option.map_some, nameOf_eq hI hB h₁]

theorem task_com (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) : (task' ρ x.job).com = x.job.com := by
  have named {a : κ.Digest} (h : x.job.name = some a) : (nameOf ρ a).com = x.job.com := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((line_isSome hI hx).2 (by simp [h]))
    obtain ⟨h₁, n₁, c₁⟩ := held_line hI hx hb
    rw [h] at n₁; cases n₁
    rw [nameOf_eq hI hB h₁, name'_com, c₁]
  cases hj : x.job with
  | keygen c => rfl
  | sign c a w B => rw [hj] at named; exact named rfl
  | reshare c a => rw [hj] at named; exact named rfl

theorem list_ok (hI : Inv ν ρ) (hB : Bound ρ.log) {job M obj key sid} (hl : .datum (.list job M obj key) sid ∈ ρ.log) :
    job.com.Ok ∧ (task' ρ job).com = job.com ∧ (task' ρ job).Ok ∧ ∀ i, (M i).isSome → i ∈ job.com.members := by
  obtain ⟨⟨x, hx, rfl, -⟩, -, -, hm, -⟩ := hI.lists _ _ _ _ _ hl
  obtain ⟨ok, -, -, nx⟩ := hI.sound x hx
  have ec := task_com hI hB hx
  refine ⟨ok, ec, ⟨ec ▸ ok, ?_⟩, hm⟩
  cases hj : x.job with
  | reshare c a => exact nx c a hj
  | _ => trivial

theorem members_inj (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid₁ sid₂ j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂}
    (h₁ : .datum (.list j₁ M₁ o₁ k₁) sid₁ ∈ ρ.log) (h₂ : .datum (.list j₂ M₂ o₂ k₂) sid₂ ∈ ρ.log)
    (em : members ρ sid₁ = members ρ sid₂) : sid₁ = sid₂ := by
  have iso (i : Party p) : (M₁ i).isSome ↔ (M₂ i).isSome :=
    ((members_eq hν hI hB h₁ i).1.symm.trans (by rw [em])).trans (members_eq hν hI hB h₂ i).1
  obtain ⟨n₁, l₁⟩ := listOf_eq hB h₁
  obtain ⟨n₂, l₂⟩ := listOf_eq hB h₂
  by_cases hc : ∃ i ∈ p.C, (M₁ i).isSome
  · obtain ⟨i, hi, hs⟩ := hc
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.1 ((iso i).1 hs)
    have a : members ρ sid₁ i = some n₁ := by simp [members, l₁, hm₁, hi]
    have b : members ρ sid₂ i = some n₂ := by simp [members, l₂, hm₂, hi]
    rw [em, b] at a; cases a
    obtain ⟨oa, ka, x₁⟩ := listOf_spec l₁
    obtain ⟨ob, kb, x₂⟩ := listOf_spec l₂
    rw [x₁] at x₂; cases x₂; rfl
  · push Not at hc
    have none₁ : ∀ i ∈ p.C, M₁ i = none := fun i hi => by simpa using hc i hi
    have none₂ : ∀ i ∈ p.C, M₂ i = none := fun i hi => by simpa using mt (iso i).2 (by simpa using hc i hi)
    have eM : M₁ = M₂ := by
      funext i
      by_cases hi : i ∈ p.C
      · rw [none₁ i hi, none₂ i hi]
      cases hm : M₁ i with
      | none =>
        cases hm2 : M₂ i with
        | none => rfl
        | some m' => exact absurd ((iso i).2 (by simp [hm2])) (by simp [hm])
      | some m =>
        obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 ((iso i).1 (by simp [hm]))
        obtain ⟨n, a, y, hy, hh, -⟩ := (members_eq hν hI hB h₁ i).2 hi m hm
        obtain ⟨n', b, y', hy', hh', -⟩ := (members_eq hν hI hB h₂ i).2 hi m' hm'
        rw [em, b] at a; cases a
        rw [hy] at hy'; cases hy'
        rw [hm', ← hh, hh']
    subst eM
    have eo (o : Finset (Party p × Party p)) (ho : ∀ a ∈ o, (M₁ a.1).isSome ∧ (M₁ a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)) : o = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨s₁, s₂, c⟩ := ho a ha
      rcases c with c | c
      · simp [none₁ _ c] at s₁
      · simp [none₁ _ c] at s₂
    have o₁e := eo o₁ (hI.lists _ _ _ _ _ h₁).2.2.2.2.2
    have o₂e := eo o₂ (hI.lists _ _ _ _ _ h₂).2.2.2.2.2
    obtain ⟨x, hx, hj, hb, hxm⟩ := (hI.lists _ _ _ _ _ h₁).1
    have hxC : x.party ∉ p.C := by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx; exact (hI.honest n x hn).1
    obtain ⟨y, hy, -, hyj, hyh⟩ := (hI.lists _ _ _ _ _ h₂).2.2.2.2.1 x.party hxC x.hello hxm
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨n', hn'⟩ := List.mem_iff_getElem?.1 hy
    have := hello_inj hν hI hn hn' hyh.symm
    subst this; rw [hn] at hn'; cases hn'
    have ej : j₁ = j₂ := hj.symm.trans hyj
    subst ej
    obtain ⟨a, ha, ja, ka⟩ := key_of_list hI hB h₁
    obtain ⟨b, hb', jb, kb⟩ := key_of_list hI hB h₂
    have ek : k₁ = k₂ := by rw [ka, kb]; exact named_eq hI hB ha hb' (ja.trans jb.symm)
    subst ek; subst o₁e; subst o₂e
    exact hI.data _ _ _ h₁ h₂

theorem accepted_unique {sid : κ.Digest} {i j : Party p} {d : Digests κ} {v v' : Rows p Fq}
    (ha : ρ.Accepted sid i d j v) (hb : ρ.Accepted sid i d j v') : v = v' := by
  obtain ⟨x, hx, -, -, -, rfl⟩ := ha
  obtain ⟨x', hx', -, -, -, rfl⟩ := hb
  rw [Option.mem_def] at hx hx'; rw [hx] at hx'; cases hx'; rfl

theorem accepted {sid : κ.Digest} {i j : Party p} {d : Digests κ} {v : Rows p Fq} (hi : i ∈ p.C) (hj : j ∉ p.C)
    (ha : ρ.Accepted sid i d j v) : pointsFor ρ sid i d j = v := by
  have hne : j ≠ i := fun e => hj (e ▸ hi)
  have ex : ∃ v, ρ.Accepted sid i d j v := ⟨v, ha⟩
  simp only [pointsFor, if_neg hne, dif_pos ex]
  exact accepted_unique ex.choose_spec ha

theorem heads_unique (hB : Bound ρ.log) {x : Proc κ} {h h' : Party p → Option (Head κ)} (a : ρ.heads x h) (b : ρ.heads x h') :
    h = h' := by
  obtain ⟨sid, V, u, e1, e2, d⟩ := a
  obtain ⟨sid', V', u', e1', e2', d'⟩ := b
  rw [e1] at e1'; cases e1'; rw [e2] at e2'; cases e2'
  have := hB _ _ _ d d'; simp only [Datum.first.injEq] at this; exact this.2.2.2.2.1

/-- The first process of each party in the batch, with the header that it tested. -/
theorem heads_of_first (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid c m D g u head}
    (hf : .datum (.first sid c m D g u) head ∈ ρ.log) : ∃ (n : ℕ) (x : Proc κ), ρ.procs[n]? = some x ∧ ρ.member sid x.party = some (x, n) ∧
      ρ.heads x g ∧ ∃ M, x.batch = some (sid, M) ∧ ∃ V, x.seen = some V ∧ V.head = head ∧ V.D = D ∧ c = x.job.com ∧ m = count M := by
  obtain ⟨x, hx, hb, V, hV, hh, hD⟩ := hI.firsts _ _ _ _ _ _ _ hf
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨M, hM⟩ := batch_of hb
  obtain ⟨-, -, -, g', u', df, -⟩ := hI.tested x hx _ hM V hV
  rw [hh, hD] at df
  have := hB _ _ _ hf df; simp only [Datum.first.injEq] at this; obtain ⟨-, rfl, rfl, -, rfl, rfl⟩ := this
  exact ⟨n, x, hn, member_eq hν hI hB hn rfl hb, ⟨(sid, M), V, u, hM, hV, by rw [hh, hD]; exact hf⟩, M, hM, V, hV, hh, hD, rfl, rfl⟩

/-- The header that a member tested, for each dealer. -/
theorem tested_first (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) {sid M} (hb : x.batch = some (sid, M)) {V}
    (hV : x.seen = some V) {c m g u} (hf : .datum (.first sid c m V.D g u) V.head ∈ ρ.log) (i : Party p) :
    if i ∈ V.D then (M i).isSome ∧ ∃ k ∈ g i, if i ∈ p.C then ∃ w key a γ u,
        (∃ d ∈ κ.pick x.job.com (listed M) x.party k.digests, Entry.datum (.parcel w) d ∈ ρ.log) ∧
        .read (.kappa key sid (num x.job.com i) (num x.job.com x.party)) (κ.kappa w) ∈ ρ.log ∧
        .read (.stream key sid (num x.job.com i) (num x.job.com x.party)) u ∈ ρ.log ∧
        .datum (.dealt sid (num x.job.com i) k.digests) a ∈ ρ.log ∧ .read (.challenge a) γ ∈ ρ.log ∧
        x.points i = κ.spread (rows x.job M) u + κ.item (rows x.job M) w ∧ (∀ e, x.job.com.f < e.val → k.sums e = 0) ∧
        ∑ e, x.job.com.point x.party ^ e.val • k.sigma x.job.com M i e = total γ (x.points i)
      else ∃ y ∈ ρ.member sid i, y.1.own = some k else g i = none := by
  obtain ⟨-, -, -, g', u', df, hall⟩ := hI.tested x hx _ hb V hV
  have := hB _ _ _ hf df; simp only [Datum.first.injEq] at this; obtain ⟨-, -, -, -, rfl, -⟩ := this
  exact hall i

/-- The dealers of a transcript are members of the committee. -/
theorem dealers_sub (hI : Inv ν ρ) {x : Proc κ} (hx : x ∈ ρ.procs) {b} (hb : x.batch = some b) {V} (hV : x.seen = some V) :
    V.D ⊆ x.job.com.members := by
  intro i hi
  obtain ⟨-, -, -, g, u, -, hall⟩ := hI.tested x hx _ hb V hV
  have := hall i; rw [if_pos hi] at this
  obtain ⟨o, l, -⟩ := hI.joined x hx b.1 b.2 hb
  exact (hI.lists _ _ _ _ _ l).2.2.2.1 i this.1

theorem view_inj (hp : p.N ≤ 2 ^ 20) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid c₁ c₂ m₁ m₂ D₁ D₂ g₁ g₂ u₁ u₂ h₁ h₂}
    {r₁ r₂ : View p} (f₁ : .datum (.first sid c₁ m₁ D₁ g₁ u₁) h₁ ∈ ρ.log) (f₂ : .datum (.first sid c₂ m₂ D₂ g₂ u₂) h₂ ∈ ρ.log)
    (e : view ρ h₁ r₁ = view ρ h₂ r₂) : h₁ = h₂ ∧ r₁ = r₂ := by
  rw [view_eq hB f₁, view_eq hB f₂] at e
  simp only [List.cons.injEq, Event.dealt.injEq] at e
  obtain ⟨⟨rfl, eh⟩, rfl⟩ := e
  have eu := hI.aux _ _ _ _ _ _ _ _ _ _ _ _ _ f₁ f₂; subst eu
  obtain ⟨n₁, x₁, hn₁, hm₁, hh₁, M₁, hb₁, V₁, hV₁, hd₁, hD₁, rfl, rfl⟩ := heads_of_first hν hI hB f₁
  obtain ⟨n₂, x₂, hn₂, hm₂, hh₂, M₂, hb₂, V₂, hV₂, hd₂, hD₂, rfl, rfl⟩ := heads_of_first hν hI hB f₂
  have hx₁ := List.mem_of_getElem? hn₁; have hx₂ := List.mem_of_getElem? hn₂
  obtain ⟨o₁, l₁, -⟩ := hI.joined x₁ hx₁ sid M₁ hb₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined x₂ hx₂ sid M₂ hb₂
  obtain ⟨ej, rfl, -, -⟩ := list_unique hB l₁ l₂
  obtain ⟨nl, el⟩ := listOf_eq hB l₁
  have t₁ := tested_first hI hB hx₁ hb₁ hV₁ (by rw [hD₁, hd₁]; exact f₁)
  have t₂ := tested_first hI hB hx₂ hb₂ hV₂ (by rw [hD₂, hd₂]; exact f₂)
  have eg : g₁ = g₂ := by
    funext i
    have a₁ := t₁ i; have a₂ := t₂ i
    rw [hD₁] at a₁; rw [hD₂] at a₂
    by_cases hi : i ∈ D₁
    · rw [if_pos hi] at a₁ a₂
      obtain ⟨-, k₁, hk₁, c₁⟩ := a₁
      obtain ⟨-, k₂, hk₂, c₂⟩ := a₂
      rw [Option.mem_def] at hk₁ hk₂
      rw [hk₁, hk₂]
      congr 1
      by_cases hC : i ∈ p.C
      · have ehi := congrFun eh i
        rw [hk₁, hk₂] at ehi
        simp only [Option.map_some, Option.some.injEq, header', if_pos hC, el, Option.elim] at ehi
        obtain ⟨ep, es, -, -⟩ := (Header.mk.injEq ..).mp ehi
        have acc (x : Proc κ) (n : ℕ) (hm : ρ.member sid x.party = some (x, n)) (g) (hh : ρ.heads x g) (k : Head κ)
            (hk : g i = some k) : ∃ a v, ρ.Accepted sid i k.digests a v :=
          ⟨x.party, x.points i, ⟨(x, n), hm, g, hh, by simp [hk], rfl⟩⟩
        have d₁ : ∃ v, ρ.Accepted sid i k₁.digests (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i k₁.digests a v) v :=
          epsilon_spec (acc x₁ n₁ hm₁ g₁ hh₁ k₁ hk₁)
        have d₂ : ∃ v, ρ.Accepted sid i k₂.digests (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i k₂.digests a v) v :=
          epsilon_spec (acc x₂ n₂ hm₂ g₂ hh₂ k₂ hk₂)
        have pe := congrFun (Option.some.inj ep) i
        simp only [pointsFor] at pe
        have ea := point_inj hp (congrFun pe ⟨0, by omega⟩)
        rw [ea] at d₁
        obtain ⟨v₁, y₁, hy₁, h'₁, hh'₁, hd'₁, -⟩ := d₁
        obtain ⟨v₂, y₂, hy₂, h'₂, hh'₂, hd'₂, -⟩ := d₂
        rw [Option.mem_def] at hy₁ hy₂; rw [hy₁] at hy₂; cases hy₂
        obtain rfl := heads_unique hB hh'₁ hh'₂
        rw [hd'₁] at hd'₂
        have ed := Option.some.inj hd'₂
        have esum : k₁.sums = k₂.sums := (κ.coeff x₁.job.com (listed M₁) i).injective es
        cases k₁; cases k₂; simp_all
      · rw [if_neg hC] at c₁ c₂
        obtain ⟨y, hy, hk⟩ := c₁
        obtain ⟨y', hy', hk'⟩ := c₂
        rw [Option.mem_def] at hy hy'; rw [hy] at hy'; cases hy'
        exact Option.some.inj (hk.symm.trans hk')
    · rw [if_neg hi] at a₁ a₂; rw [a₁, a₂]
  subst eg
  rw [← ej] at f₂
  exact ⟨hI.data _ _ _ f₁ f₂, rfl⟩

theorem sid_inj (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid₁ sid₂ j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂}
    (h₁ : .datum (.list j₁ M₁ o₁ k₁) sid₁ ∈ ρ.log) (h₂ : .datum (.list j₂ M₂ o₂ k₂) sid₂ ∈ ρ.log) (e : sid' ρ sid₁ = sid' ρ sid₂) :
    sid₁ = sid₂ := members_inj hν hI hB h₁ h₂ (congrArg Prod.snd e)

theorem Chain.inv {l : List (Entry κ)} {h : κ.Digest} {r : View p} {V : κ.Digest} (c : Chain l h r V) :
    (r = [] ∧ V = h) ∨ ∃ rest e V₀, r = rest ++ [e] ∧ Chain l h rest V₀ ∧ .datum (.next V₀ e) V ∈ l := by
  cases c with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc c hm => exact .inr ⟨_, _, _, rfl, c, hm⟩

theorem chain_det (hI : Inv ν ρ) {h : κ.Digest} {r : View p} {V V' : κ.Digest} (c : Chain ρ.log h r V) : Chain ρ.log h r V' → V = V' := by
  induction c generalizing V' with
  | nil =>
    intro c'
    rcases c'.inv with ⟨-, rfl⟩ | ⟨rest, e, V₀, he, -, -⟩
    · rfl
    · exact absurd he.symm (by simp)
  | snoc c₁ hm ih =>
    intro c'
    rcases c'.inv with ⟨he, -⟩ | ⟨rest, e, V₀, he, c₂, hm₂⟩
    · exact absurd he (by simp)
    · obtain ⟨rfl, h2⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, and_true] at h2; subst h2
      obtain rfl := ih c₂
      exact hI.data _ _ _ hm hm₂

theorem name_inj (hp : p.N ≤ 2 ^ 20) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {a b : Line κ}
    (ha : ρ.Held a) (hb : ρ.Held b) (e : name' ρ a = name' ρ b) : a = b := by
  obtain ⟨n₁, ⟨_, _, _, l₁⟩, _, _, D₁, g₁, u₁, hd₁, r₁, f₁, c₁⟩ := held_src hI hB ha
  obtain ⟨n₂, ⟨_, _, _, l₂⟩, _, _, D₂, g₂, u₂, hd₂, r₂, f₂, c₂⟩ := held_src hI hB hb
  have ek : a.key = b.key := by rw [← name'_key ρ a, e, name'_key]
  have es : a.sid = b.sid := sid_inj hν hI hB l₁ l₂ (by rw [← name_sid hI hB ha, e, name_sid hI hB hb])
  have ev : viewAt ρ a.at = viewAt ρ b.at := by
    cases a <;> cases b <;> simp only [name', Name.born.injEq, Name.moved.injEq, reduceCtorEq] at e
    · exact e.2.2.2.1
    · exact e.2.2.2.2
  rw [viewAt_eq hB ⟨_, _, _, _, _, _, f₁⟩ c₁, viewAt_eq hB ⟨_, _, _, _, _, _, f₂⟩ c₂] at ev
  rw [← es] at f₂ n₂
  obtain ⟨rfl, rfl⟩ := view_inj hp hν hI hB f₁ f₂ ev
  rw [← chain_det hI c₁ c₂, ← ek] at n₂
  exact line_eq hI hB ha hb (hI.data _ _ _ n₁ n₂)

theorem member_spec {sid : κ.Digest} {j : Party p} {x : Proc κ × ℕ} (h : x ∈ ρ.member sid j) :
    ρ.procs[x.2]? = some x.1 ∧ x.1.party = j ∧ x.1.batch.map (·.1) = some sid := by
  rw [Option.mem_def] at h
  have m := List.mem_of_find?_eq_some h
  have s := List.find?_some h
  simp only [decide_eq_true_eq] at s
  exact ⟨by simpa using List.mem_zipIdx_iff_getElem?.1 m, s⟩

/-- A member's batch has a list with the member's job. -/
theorem listed_of_member (hI : Inv ν ρ) {sid : κ.Digest} {j : Party p} {x : Proc κ × ℕ} (hx : x ∈ ρ.member sid j) :
    ∃ M o k, .datum (.list x.1.job M o k) sid ∈ ρ.log := by
  obtain ⟨hn, -, hb⟩ := member_spec hx
  obtain ⟨M, e⟩ := batch_of hb
  obtain ⟨o, l, -⟩ := hI.joined _ (List.mem_of_getElem? hn) _ _ e
  exact ⟨_, _, _, l⟩

theorem comOf_ok (hI : Inv ν ρ) (hB : Bound ρ.log) {sid : κ.Digest} {j : Party p} {x : Proc κ × ℕ} (hx : x ∈ ρ.member sid j) :
    (comOf ρ sid).Ok := by
  obtain ⟨_, _, _, l⟩ := listed_of_member hI hx
  rw [comOf_eq hB l]; exact (list_ok hI hB l).1

theorem leads_unique (hI : Inv ν ρ) (hB : Bound ρ.log) {a : κ.Digest} {y₁ y₂ : HashIn p} (h₁ : Leads ρ a y₁) (h₂ : Leads ρ a y₂) :
    y₁ = y₂ := by
  have notChain {sid i d s c m D g u head rest} (hd : Entry.datum (.dealt sid i d) a ∈ ρ.log)
      (hf : .datum (.first s c m D g u) head ∈ ρ.log) (c : Chain ρ.log head rest a) : False := by
    rcases c.inv with ⟨-, rfl⟩ | ⟨_, _, _, -, -, hm⟩
    · have := hB _ _ _ hd hf; cases this
    · have := hB _ _ _ hd hm; cases this
  rcases h₁ with ⟨sid, d, i, hi, hd, c₁⟩ | ⟨sid, _, _, D, g, u, head, rest, hf, c, rfl⟩ <;>
    rcases h₂ with ⟨sid', d', i', hi', hd', c₂⟩ | ⟨sid', _, _, D', g', u', head', rest', hf', c', rfl⟩
  · have := hB _ _ _ hd hd'; simp only [Datum.dealt.injEq] at this; obtain ⟨rfl, en, rfl⟩ := this
    have ok : (comOf ρ sid).Ok := by
      split at c₁
      · obtain ⟨⟨_, _, x, hx, -⟩, -⟩ := c₁; exact comOf_ok hI hB hx
      · obtain ⟨⟨x, hx, -⟩, -⟩ := c₁; exact comOf_ok hI hB hx
    obtain rfl := num_inj ok hi hi' en
    split at c₁ <;> split at c₂ <;> simp_all
  · exact (notChain hd hf' c').elim
  · exact (notChain hd' hf c).elim
  · obtain ⟨rfl, rfl⟩ := chain_unique hB ⟨_, _, _, _, _, _, hf⟩ ⟨_, _, _, _, _, _, hf'⟩ c c'
    have := hB _ _ _ hf hf'; simp only [Datum.first.injEq] at this; obtain ⟨rfl, -⟩ := this
    rfl

theorem routeG_eq (hI : Inv ν ρ) (hB : Bound ρ.log) {a : κ.Digest} {y : HashIn p} (h : Leads ρ a y) : routeG ρ a = some y := by
  have ex : ∃ y, Leads ρ a y := ⟨y, h⟩
  simp only [routeG, dif_pos ex]
  exact congrArg some (leads_unique hI hB ex.choose_spec h)

section Shape
variable {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)
include G in
/-- The length of a vector that a program opens reads no value. -/
theorem front_len (n : ℕ) (k : Reshare.Kind p) (s1 s1' : Vec 5 Fq) (τ τ' : ℕ → Fq) (V : View p) :
    ((program Γ H E n s1 τ k).run V).1.front.2.1.length = ((program Γ H E n s1' τ' k).run V).1.front.2.1.length := by
  have a := Reshare.program_map H E (forget Fq) G n s1 τ k
  have b := Reshare.program_map H E (forget Fq) G n s1' τ' k
  have e : (program Γ H E n (⇑(forget Fq) ∘ s1) (⇑(forget Fq) ∘ τ) k) = program Γ H E n (⇑(forget Fq) ∘ s1') (⇑(forget Fq) ∘ τ') k := rfl
  rw [a, b] at e
  have := congrArg (fun c => (c.run V).1.front.2.1.length) e
  simpa only [Plan.run_map, Plan.front_map, List.length_map] using this
end Shape

theorem pair_eq {α : Type} [LinearOrder α] {a j a' j' : α} (h₁ : min a j = min a' j') (h₂ : max a j = max a' j') :
    (a = a' ∧ j = j') ∨ (a = j' ∧ j = a') := by
  rcases le_total a j with h | h <;> rcases le_total a' j' with h' | h' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] at h₁ h₂ <;> simp_all

variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem pads_unique (G : Γ.Good) (hI : Inv ν ρ) (hB : Bound ρ.log) {F : Format κ} {k sid d u i l} {y₁ y₂ : PadIn p × Fq}
    (h₁ : Pads ρ F Γ H E k sid d u i l y₁) (h₂ : Pads ρ F Γ H E k sid d u i l y₂) : y₁ = y₂ := by
  obtain ⟨j₁, x₁, hx₁, W₁, hW₁, rest₁, V₁, G₁, v₁, a₁, ha₁, hj₁, s₁, ei₁, el₁, -, c₁, g₁, -, lt₁, inj₁, u₁, rfl⟩ := h₁
  obtain ⟨j₂, x₂, hx₂, W₂, hW₂, rest₂, V₂, G₂, v₂, a₂, ha₂, hj₂, s₂, ei₂, el₂, -, c₂, g₂, -, lt₂, inj₂, u₂, rfl⟩ := h₂
  have := hB _ _ _ g₁ g₂; simp only [Datum.group.injEq] at this; obtain ⟨rfl, eG⟩ := this
  obtain ⟨n₁, p₁, b₁⟩ := member_spec hx₁
  obtain ⟨n₂, p₂, b₂⟩ := member_spec hx₂
  have m₁ := List.mem_of_getElem? n₁; have m₂ := List.mem_of_getElem? n₂
  obtain ⟨M₁, e₁⟩ := batch_of b₁; obtain ⟨M₂, e₂⟩ := batch_of b₂
  obtain ⟨-, -, -, f₁, w₁, df₁, -⟩ := hI.tested _ m₁ _ e₁ W₁ hW₁
  obtain ⟨-, -, -, f₂, w₂, df₂, -⟩ := hI.tested _ m₂ _ e₂ W₂ hW₂
  obtain ⟨eh, rfl⟩ := chain_unique hB ⟨_, _, _, _, _, _, df₁⟩ ⟨_, _, _, _, _, _, df₂⟩ c₁ c₂
  rw [eh] at df₁
  have := hB _ _ _ df₁ df₂; simp only [Datum.first.injEq] at this; obtain ⟨-, -, -, eD, -, -⟩ := this
  obtain ⟨o₁, l₁, -⟩ := hI.joined _ m₁ _ _ e₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined _ m₂ _ _ e₂
  obtain ⟨ej, rfl, -, ek⟩ := list_unique hB l₁ l₂
  have en : (node Γ H E ρ x₁.1 W₁.D rest₁).1.front.2.1.length = (node Γ H E ρ x₂.1 W₂.D rest₁).1.front.2.1.length := by
    simp only [node, e₁, e₂, Option.elim, ej, ek, eD]
    exact front_len G H E _ _ _ _ _ _ _
  rw [eD] at inj₁ lt₁ u₁ en; rw [en] at inj₁ lt₁ u₁
  obtain rfl := inj₁ lt₁ lt₂ (u₁.symm.trans u₂)
  have ok := (hI.sound _ m₂).1
  have t₁ := s₁.trans (dealers_sub hI m₁ e₁ hW₁); have t₂ := s₂.trans (dealers_sub hI m₂ e₂ hW₂)
  rw [ej] at eG ei₁ el₁ t₁
  obtain rfl := image_num_inj ok t₁ t₂ eG
  obtain ⟨ne₁, ma₁⟩ := mem_erase.1 ha₁; obtain ⟨-, ma₂⟩ := mem_erase.1 ha₂
  rw [eh, ej]
  rcases pair_eq (ei₁.symm.trans ei₂) (el₁.symm.trans el₂) with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · rw [num_inj ok (t₁ ma₁) (t₁ ma₂) ea, num_inj ok (t₁ hj₁) (t₁ hj₂) eb]
  · obtain rfl := num_inj ok (t₁ ma₁) (t₁ hj₂) ea
    obtain rfl := num_inj ok (t₁ hj₁) (t₁ ma₂) eb
    have nn : num x₂.1.job.com a₁ ≠ num x₂.1.job.com j₁ := fun e => ne₁ (num_inj ok (t₁ ma₁) (t₁ hj₁) e)
    have ne : a₁.val ≠ j₁.val := fun e => ne₁ (Fin.ext e)
    rw [min_comm j₁, max_comm j₁, if_congr (Q := a₁ < j₁ ↔ num x₂.1.job.com a₁ < num x₂.1.job.com j₁) _ rfl rfl]
    simp only [Fin.lt_def]; omega

theorem routeP_eq (G : Γ.Good) (hI : Inv ν ρ) (hB : Bound ρ.log) {F : Format κ} {k sid d u i l} {y : PadIn p × Fq}
    (h : Pads ρ F Γ H E k sid d u i l y) : routeP ρ F Γ H E k sid d u i l = some y := by
  have ex : ∃ y, Pads ρ F Γ H E k sid d u i l y := ⟨y, h⟩
  simp only [routeP, dif_pos ex]
  exact congrArg some (pads_unique G hI hB ex.choose_spec h)

/-- What the steps read of a sane record. -/
theorem facts (F : Format κ) (hp : p.N ≤ 2 ^ 20) (G : Γ.Good) (h : Sane ν ρ) : Facts F Γ H E ν ρ := by
  obtain ⟨hν, hI, hB, -⟩ := h
  exact {
    listOf_eq := fun _ _ _ _ _ hl => listOf_eq hB hl
    comOf_eq := fun _ _ _ _ _ hl => comOf_eq hB hl
    settingOf_eq := fun _ _ _ _ _ hl => settingOf_eq hB hl
    list_ok := fun _ _ _ _ _ hl => list_ok hI hB hl
    members_eq := fun _ _ _ _ _ hl i => members_eq hν hI hB hl i
    view_eq := fun _ _ _ _ _ _ _ rest hl => view_eq hB hl rest
    viewAt_eq := fun _ _ _ hh c => viewAt_eq hB hh c
    line_eq := fun _ _ ha hb e => line_eq hI hB ha hb e
    lineOf_eq := fun _ ha => lineOf_eq hI hB ha
    name_eq := fun _ ha => nameOf_eq hI hB ha
    name_sid := fun _ ha => name_sid hI hB ha
    name_inj := fun _ _ ha hb e => name_inj hp hν hI hB ha hb e
    held_old := fun _ _ _ _ _ ha => held_old hI ha
    held_root := fun _ ha => held_root hI ha
    held_line := fun _ hx _ ha => held_line hI hx ha
    line_job := fun _ hx _ hy e => line_job hI hB hx hy e
    task_com := fun _ hx => task_com hI hB hx
    task_name := fun _ hx => task_name hI hB hx
    body_eq := fun _ _ hl => body_eq hB hl
    gamma_eq := fun _ _ _ _ _ h₁ h₂ => gamma_eq hI h₁ h₂
    sid_inj := fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ e => sid_inj hν hI hB h₁ h₂ e
    view_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ e => view_inj hp hν hI hB h₁ h₂ e
    hello_inj := fun _ _ _ _ h₁ h₂ e => hello_inj hν hI h₁ h₂ e
    member_eq := fun _ _ _ _ hy hp' hb => member_eq hν hI hB hy hp' hb
    accepted := fun _ _ _ _ _ hi hj ha => accepted hi hj ha
    routeG_eq := fun _ _ hl => routeG_eq hI hB hl
    routeP_eq := fun _ _ _ _ _ _ _ hl => routeP_eq G hI hB hl }

theorem listed_of_first (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid c m D g u head}
    (hf : .datum (.first sid c m D g u) head ∈ ρ.log) : ∃ job M o k, .datum (.list job M o k) sid ∈ ρ.log := by
  obtain ⟨n, x, -, hm, -⟩ := heads_of_first hν hI hB hf
  exact ⟨_, listed_of_member hI (x := (x, n)) hm⟩

theorem leads_inj (hp : p.N ≤ 2 ^ 20) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {a a' : κ.Digest} {y : HashIn p}
    (h : Leads ρ a y) (h' : Leads ρ a' y) : a = a' := by
  rcases h with ⟨sid, d, i, -, hd, c⟩ | ⟨sid, _, _, D, g, u, head, rest, hf, ch, rfl⟩ <;>
    rcases h' with ⟨sid', d', i', -, hd', c'⟩ | ⟨sid', _, _, D', g', u', head', rest', hf', ch', e⟩
  · by_cases hi : i ∈ p.C <;> by_cases hi' : i' ∈ p.C <;> simp only [hi, hi', if_true, if_false] at c c'
    · obtain ⟨⟨j, v, ha⟩, rfl⟩ := c
      obtain ⟨⟨j', v', ha'⟩, e⟩ := c'
      simp only [Prod.mk.injEq, Sum.inl.injEq, Option.some.injEq] at e
      obtain ⟨es, rfl, ep⟩ := e
      obtain ⟨x, hx, -⟩ := id ha; obtain ⟨x', hx', -⟩ := id ha'
      obtain ⟨_, _, _, l⟩ := listed_of_member hI hx
      obtain ⟨_, _, _, l'⟩ := listed_of_member hI hx'
      obtain rfl := sid_inj hν hI hB l l' es
      have pe := congrFun (congrFun ep i) ⟨0, by omega⟩
      simp only [pointsFor, if_true] at pe
      have ea := point_inj hp pe
      have d₁ : ∃ v, ρ.Accepted sid i d (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i d a v) v :=
        epsilon_spec (p := fun a => ∃ v, ρ.Accepted sid i d a v) ⟨j, v, ha⟩
      have d₂ : ∃ v, ρ.Accepted sid i d' (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i d' a v) v :=
        epsilon_spec (p := fun a => ∃ v, ρ.Accepted sid i d' a v) ⟨j', v', ha'⟩
      rw [ea] at d₁
      obtain ⟨v₁, y₁, hy₁, h'₁, hh'₁, hd'₁, -⟩ := d₁
      obtain ⟨v₂, y₂, hy₂, h'₂, hh'₂, hd'₂, -⟩ := d₂
      rw [Option.mem_def] at hy₁ hy₂; rw [hy₁] at hy₂; cases hy₂
      obtain rfl := heads_unique hB hh'₁ hh'₂
      rw [hd'₁] at hd'₂; cases hd'₂
      exact hI.data _ _ _ hd hd'
    · obtain ⟨-, e₁⟩ := c; obtain ⟨-, e₂⟩ := c'; rw [e₁] at e₂; simp at e₂
    · obtain ⟨-, e₁⟩ := c; obtain ⟨-, e₂⟩ := c'; rw [e₁] at e₂; simp at e₂
    · obtain ⟨⟨x, hx, ho⟩, rfl⟩ := c
      obtain ⟨⟨x', hx', ho'⟩, e⟩ := c'
      simp only [Prod.mk.injEq, Sum.inl.injEq] at e
      obtain ⟨es, rfl, -⟩ := e
      obtain ⟨_, _, _, l⟩ := listed_of_member hI hx
      obtain ⟨_, _, _, l'⟩ := listed_of_member hI hx'
      obtain rfl := sid_inj hν hI hB l l' es
      rw [Option.mem_def] at hx hx'; rw [hx] at hx'; cases hx'
      rw [ho] at ho'; cases ho'
      exact hI.data _ _ _ hd hd'
  · split at c <;> (obtain ⟨-, rfl⟩ := c; simp at e)
  · split at c' <;> (obtain ⟨-, e⟩ := c'; simp at e)
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at e
    obtain ⟨es, ev⟩ := e
    obtain ⟨_, _, _, _, l⟩ := listed_of_first hν hI hB hf
    obtain ⟨_, _, _, _, l'⟩ := listed_of_first hν hI hB hf'
    obtain rfl := sid_inj hν hI hB l l' es
    obtain ⟨rfl, rfl⟩ := view_inj hp hν hI hB hf hf' ev
    exact chain_det hI ch ch'

theorem pads_inj (hp : p.N ≤ 2 ^ 20) (G : Γ.Good) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {F : Format κ}
    {k k' sid sid₂ d d' u u' i i' l l'} {y y' : PadIn p × Fq} (h₁ : Pads ρ F Γ H E k sid d u i l y)
    (h₂ : Pads ρ F Γ H E k' sid₂ d' u' i' l' y') (e : y.1 = y'.1) : k = k' ∧ sid = sid₂ ∧ d = d' ∧ u = u' ∧ i = i' ∧ l = l' := by
  obtain ⟨j₁, x₁, hx₁, W₁, hW₁, rest₁, V₁, G₁, v₁, a₁, ha₁, hj₁, -, rfl, rfl, -, c₁, g₁, ek₁, lt₁, inj₁, u₁, rfl⟩ := h₁
  obtain ⟨j₂, x₂, hx₂, W₂, hW₂, rest₂, V₂, G₂, v₂, a₂, ha₂, hj₂, -, rfl, rfl, -, c₂, g₂, ek₂, lt₂, inj₂, u₂, rfl⟩ := h₂
  simp only [Prod.mk.injEq] at e
  obtain ⟨es, ev, rfl, rfl, ei, el⟩ := e
  obtain ⟨n₁, p₁, b₁⟩ := member_spec hx₁
  obtain ⟨n₂, p₂, b₂⟩ := member_spec hx₂
  have m₁ := List.mem_of_getElem? n₁; have m₂ := List.mem_of_getElem? n₂
  obtain ⟨M₁, e₁⟩ := batch_of b₁; obtain ⟨M₂, e₂⟩ := batch_of b₂
  obtain ⟨o₁, l₁, -⟩ := hI.joined _ m₁ _ _ e₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined _ m₂ _ _ e₂
  obtain rfl := sid_inj hν hI hB l₁ l₂ es
  obtain ⟨ej, rfl, -, ek⟩ := list_unique hB l₁ l₂
  obtain ⟨-, -, -, f₁, w₁, df₁, -⟩ := hI.tested _ m₁ _ e₁ W₁ hW₁
  obtain ⟨-, -, -, f₂, w₂, df₂, -⟩ := hI.tested _ m₂ _ e₂ W₂ hW₂
  obtain ⟨eh, rfl⟩ := view_inj hp hν hI hB df₁ df₂ ev
  rw [eh] at c₁ df₁
  obtain rfl := chain_det hI c₁ c₂
  rw [ej] at g₁
  obtain rfl := hI.data _ _ _ g₁ g₂
  have := hB _ _ _ df₁ df₂; simp only [Datum.first.injEq] at this; obtain ⟨-, -, -, eD, -, -⟩ := this
  have en : (node Γ H E ρ x₁.1 W₁.D rest₁).1.front.2.1.length = (node Γ H E ρ x₂.1 W₂.D rest₁).1.front.2.1.length := by
    simp only [node, e₁, e₂, Option.elim, ej, ek, eD]
    exact front_len G H E _ _ _ _ _ _ _
  have hc₁ : j₁ ∉ p.C := p₁ ▸ (hI.honest _ _ n₁).1
  have hc₂ : j₂ ∉ p.C := p₂ ▸ (hI.honest _ _ n₂).1
  rw [ek₁, ek₂, u₁, u₂, en, eD, ej]
  rcases pair_eq ei el with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Option.mem_def] at hx₁ hx₂; rw [hx₁] at hx₂; cases hx₂; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨by rw [if_neg hc₂, if_neg hc₁], rfl, rfl, rfl, min_comm _ _, max_comm _ _⟩

theorem routeG_some {a : κ.Digest} {y : HashIn p} (h : routeG ρ a = some y) : Leads ρ a y := by
  unfold routeG at h; split at h
  · rename_i ex; cases h; exact ex.choose_spec
  · cases h
theorem routeP_some {F : Format κ} {k sid d u i l} {y : PadIn p × Fq} (h : routeP ρ F Γ H E k sid d u i l = some y) :
    Pads ρ F Γ H E k sid d u i l y := by
  unfold routeP at h; split at h
  · rename_i ex; cases h; exact ex.choose_spec
  · cases h

theorem route_cases {F : Format κ} (x : In κ) : (∃ a y, x = .challenge a ∧ routeG ρ a = some y ∧ route ρ F Γ H E x = .inl (.inl y)) ∨
    (∃ k sid d u i l y, x = .pad k sid d u i l ∧ routeP ρ F Γ H E k sid d u i l = some y ∧ route ρ F Γ H E x = .inl (.inr y.1)) ∨
    route ρ F Γ H E x = .inr x := by
  cases x with
  | challenge a =>
    cases h : routeG ρ a with
    | none => exact .inr (.inr (by simp [route, h]))
    | some y => exact .inl ⟨a, y, rfl, h, by simp [route, h]⟩
  | pad k sid d u i l =>
    cases h : routeP ρ F Γ H E k sid d u i l with
    | none => exact .inr (.inr (by simp [route, h]))
    | some y => exact .inr (.inl ⟨k, sid, d, u, i, l, y, rfl, h, by simp [route, h]⟩)
  | _ => exact .inr (.inr rfl)

theorem routes : Routes := by
  rintro p κ F Γ G H E ν ρ hp ⟨hν, hI, hB, -⟩ x x' e
  rcases route_cases (ρ := ρ) (Γ := Γ) (H := H) (E := E) (F := F) x with ⟨a, y, rfl, hy, ex⟩ | ⟨k, sid, d, u, i, l, y, rfl, hy, ex⟩ | ex <;>
  rcases route_cases (ρ := ρ) (Γ := Γ) (H := H) (E := E) (F := F) x' with ⟨a', y', rfl, hy', ex'⟩ | ⟨k', sid', d', u', i', l', y', rfl, hy', ex'⟩ | ex' <;>
  rw [ex, ex'] at e <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · subst e; rw [leads_inj hp hν hI hB (routeG_some hy) (routeG_some hy')]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := pads_inj hp G hν hI hB (routeP_some hy) (routeP_some hy') e
    rfl
  · exact e
end Gyre.Records.Late
