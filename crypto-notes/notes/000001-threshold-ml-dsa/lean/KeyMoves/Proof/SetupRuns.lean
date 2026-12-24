import KeyMoves.Proof.FactsRepair
import KeyMoves.Proof.Forest

/-! # Where accepted and admitted set-ups come from -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' s₀ s₁ : State T} {tr pre : List (State T)} {p q n m j : ℕ} {su : T.Name}
  {x : Setup T} {K : Com T} {r r' : Run T} {kind : Kind} {L : Finset ℕ} {a : Act T}

theorem mem_roles_left {S : Finset ℕ} {l : Role} : l ∈ roles S ∅ ↔ l.new = false ∧ l.index ∈ S := by
  obtain ⟨b, i⟩ := l
  have : rising ∅ = [] := List.eq_nil_iff_forall_not_mem.2 fun a h => by simpa using mem_rising.1 h
  simp only [roles, this, List.map_nil, List.append_nil, List.mem_map, mem_rising, Role.mk.injEq]
  exact ⟨by rintro ⟨a, h, rfl, rfl⟩; exact ⟨rfl, h⟩, fun ⟨a, b⟩ => ⟨i, b, a.symm, rfl⟩⟩
/-- A run of a set-up after the task. -/
structure Run.Sets (D : Design T) (r : Run T) (K : Com T) (kind : Kind) (L : Finset ℕ) : Prop where
  (invite : ∃ I, r.invite = .setup K kind I) (task : r.task = some (.setup K kind L)) (sets : r.sets = (L, ∅))
  (name : ∃ heard, r.rid = D.H (.rid (.setup K kind L) heard)) (adm : K.Admissible D) (fits : (D.forest K kind L).Fits D L K kind) (lines : L ⊆ K.all)
  (old : r.me.new = false) (good : r.me.index ∈ L \ K.bad D)
  peers : ∀ l ∈ L.erase r.me.index, (⟨false, l⟩ : Role) ∈ r.cast ∧ (⟨false, l⟩ : Role) ∈ r.invite.peers r.me
theorem Run.Fine.sets (f : r.Fine D p n) (h2 : 2 ≤ r.step) {I} (e : r.invite = .setup K kind I) : r.Sets D K kind r.sets.1 := by
  obtain ⟨t, ht, hr, hm, hc, hf⟩ := f.task h2
  rw [e] at hf
  rcases t with ⟨K', kind', L⟩ | _
  swap; · exact hf.elim
  obtain ⟨rfl, rfl, fits, -⟩ := hf
  have hs : r.sets = (L, ∅) := by simp [Run.sets, ht, Task.sets]
  have cast {l} : l ∈ r.cast ↔ l.new = false ∧ l.index ∈ L := by simp only [Run.cast, hs, mem_roles_left]
  have side (b) : r.invite.side b = K' := by rw [e]; rfl
  have inv {l} (hl : l ∈ r.cast) : l ∈ r.invite.invited := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hc l hl).1; exact (f.list (by omega)).2.1 y hy
  have line := f.line; rw [side] at line
  rw [hs]
  refine ⟨⟨I, e⟩, ht, hs, ⟨_, hr⟩, side false ▸ f.sides false, fits, fun l hl => ?_, (cast.1 hm).1, mem_sdiff.2 ⟨(cast.1 hm).2, fun hb => ?_⟩, fun l hl => ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (f.lines ⟨false, l⟩ (inv (cast.2 ⟨rfl, hl⟩)))
    rw [side] at hy; exact Com.mem_all_of_line hy
  · obtain ⟨-, y, hy, hb⟩ := mem_filter.1 hb
    rw [line] at hy; cases hy; simp [f.named] at hb
  · have c : (⟨false, l⟩ : Role) ∈ r.cast := cast.2 ⟨rfl, mem_of_mem_erase hl⟩
    refine ⟨c, List.mem_filter.2 ⟨inv c, ?_⟩⟩
    have : (⟨false, l⟩ : Role) ≠ r.me := fun e => ne_of_mem_erase hl (congrArg Role.index e)
    simp [this]

/-- The run `r` has accepted the list, and line `j` wrote `x`. -/
structure Took (D : Design T) (tr : List (State T)) (su : T.Name) (j : ℕ) (x : Setup T) (p n : ℕ) (r : Run T) (list : List ((ℕ × ℕ) × T.Name)) : Prop where
  (was : Was tr p n r) (step : r.step = 4) (invite : ∃ I, r.invite = .setup x.K x.kind I) (me : r.me.index = j) (name : su = D.H (.su r.rid list))
  all : list.map Prod.fst = pairs r.sets.1
  own : ∀ l ∈ r.sets.1.erase j, r.entry D (D.forest x.K x.kind r.sets.1) l ∈ list
  form : x = r.written D x.K x.kind
/-- A run ends once. -/
theorem StepIn.ends_once {a' s₀' s₁' pre'} (i : StepIn D C k tr s₀ a s₁ pre) (i' : StepIn D C k tr s₀' a' s₁' pre') (b : (s₀.place p).runs n = some r)
    (e : (s₁.place p).runs n = none) (b' : (s₀'.place p).runs n = some r') (e' : (s₁'.place p).runs n = none) : s₀ = s₀' ∧ s₁ = s₁' := by
  rcases List.suffix_or_suffix_of_suffix i.suffix i'.suffix with f | f <;> rcases List.suffix_cons_iff.1 f with f | f
  · cases f; exact ⟨rfl, rfl⟩
  · rw [i'.trace.tail.dropped (f.subset (.head _)) e (i.trace.run_lt (Was.head b).cons)] at b'; cases b'
  · cases f; exact ⟨rfl, rfl⟩
  · rw [i.trace.tail.dropped (f.subset (.head _)) e' (i'.trace.run_lt (Was.head b').cons)] at b; cases b
theorem Trace.accept_step (h : Trace D C k tr) (hs : s ∈ tr) (e : s.past.accepted su j = some x) : ∃ s₀ s₁ pre p n r list,
    StepIn D C k tr s₀ (.accept p n list) s₁ pre ∧ (s₀.place p).runs n = some r ∧ (s₁.place p).runs n = none ∧ s₀.past.accepted su j ≠ some x ∧
    s₁.past.accepted su j = some x ∧ Took D tr su j x p n r list := by
  obtain ⟨a, s₀, s₁, pre, i, b, c, -⟩ := h.first (P := fun s => s.past.accepted su j = some x) nofun hs e
  rcases i.did.accepted c with f | ⟨p, n, list, r, K, kind, I, rfl, live, step, inv, name, rfl, rfl, gone⟩
  · exact (b f).elim
  refine ⟨s₀, s₁, pre, p, n, r, list, i, live.run, gone, b, c, ?_⟩
  cases i.did with | accept live' _ inv' all own =>
  cases live.run.symm.trans live'.run; cases inv.symm.trans inv'
  exact ⟨⟨s₀, i.old, live.run⟩, step, ⟨I, inv⟩, rfl, name, all, own, rfl⟩
theorem Trace.took (h : Trace D C k (st :: tr)) (e : st.past.accepted su j = some x) : ∃ p n r list, Took D (st :: tr) su j x p n r list :=
  let ⟨_, _, _, p, n, r, list, _, _, _, _, _, a⟩ := h.accept_step (.head _) e; ⟨p, n, r, list, a⟩
/-- The run that accepted under this name and line is the run with this name and line. -/
theorem Took.run (hH : Injective D.H) (h : Trace D C k tr) {list list'} (t : Took D tr (D.H (.su r.rid list)) r.me.index x q m r' list') (w : Was tr p n r)
    (h2 : 2 ≤ r.step) : q = p ∧ m = n := by
  obtain ⟨I, hI⟩ := t.invite
  obtain ⟨e, -, -, f⟩ := h.same_rid hH t.was w (by have := t.step; omega) h2 (Word.su.inj (hH t.name)).1.symm
  have b := ((h.fine t.was).sets (by have := t.step; omega) hI).old
  have c := ((h.fine w).sets h2 (e.symm.trans hI)).old
  refine f ?_
  have := t.me
  generalize r.me = u at c this; generalize r'.me = v at b this
  cases u; cases v; simp_all
theorem Trace.accept_fresh (hH : Injective D.H) (h : Trace D C k (st :: tr)) (e : (st.place p).runs n = some r) (h2 : 2 ≤ r.step) (list) :
    st.past.accepted (D.H (.su r.rid list)) r.me.index = none := by
  by_contra f
  obtain ⟨x, f⟩ := Option.ne_none_iff_exists'.1 f
  obtain ⟨s₀, s₁, pre, q, m, r', list', i, b, c, -, -, t⟩ := h.accept_step (.head _) f
  obtain ⟨rfl, rfl⟩ := t.run hH h (.head e) h2
  rw [i.ended h b c] at e; cases e
theorem Trace.signed_accept (hH : Injective D.H) (h : Trace D C k (st :: tr)) (e : (q, D.H (.claim K j .accept su)) ∈ st.logs.sigs) :
    ∃ x, st.past.accepted su j = some x ∧ x.K = K := by
  obtain ⟨a, s₀, s₁, pre, i, b, c, -⟩ := h.first (P := fun s => (q, D.H (.claim K j .accept su)) ∈ s.logs.sigs) nofun (.head _) e
  rcases i.did.sigs c with f | ⟨w, e, f⟩
  · exact (b f).elim
  cases hH e
  cases f with | accept _ _ _ _ _ _ wrote => exact ⟨_, (h.earlier hH i.new).accepted _ _ _ wrote, rfl⟩
theorem Trace.setup_held (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).setups su = some x) :
    ∃ j, (s.place p).seat = some (x.K, j) ∧ s.past.accepted su j = some { x with admitted := false } := by
  refine h.all (P := fun s => ∀ x, (s.place p).setups su = some x → ∃ j, (s.place p).seat = some (x.K, j) ∧
    s.past.accepted su j = some { x with admitted := false }) nofun (fun s₀ pre a s₁ f h₀ d ih x e => ?_) hs x e
  have later := (h.suffix f (by simp)).earlier hH (s := s₀) (by simp)
  rcases d.setups e with e | ⟨n, list, r, K, kind, I, -, live, -, inv, -, rfl, wrote⟩ | ⟨_, _, _, _, _, _, x₀, -, -, -, e', rfl, -⟩
  · obtain ⟨j, b, c⟩ := ih x e; exact ⟨j, later.seat _ _ b, later.accepted _ _ _ c⟩
  · have := h₀.seat_of_run (.head live.run); rw [inv] at this
    exact ⟨_, later.seat _ _ this, wrote⟩
  · obtain ⟨j, b, c⟩ := ih x₀ e'; exact ⟨j, later.seat _ _ b, later.accepted _ _ _ c⟩
theorem Trace.setup_ok (hH : Injective D.H) (h : Trace D C k (st :: tr)) (e : (st.place p).setups su = some x) (hK : (st.place p).seat = some (K, j)) :
    x.K = K ∧ st.past.accepted su j = some { x with admitted := false } := by
  obtain ⟨j', a, b⟩ := h.setup_held hH (.head _) e
  cases a.symm.trans hK; exact ⟨rfl, b⟩
theorem Trace.admitted (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).setups su = some x) (ha : x.admitted = true) : su ∈ s.past.admitted := by
  refine h.all (P := fun s => ∀ x, (s.place p).setups su = some x → x.admitted = true → su ∈ s.past.admitted) nofun (fun s₀ pre a s₁ f h₀ d ih x e ha => ?_) hs x e ha
  rcases d.setups e with e | ⟨_, _, _, _, _, _, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, e⟩
  exacts [d.before.admitted (ih x e ha), (nomatch ha), e]
theorem Trace.record (hH : Injective D.H) (h : Trace D C k (st :: tr)) (e : su ∈ st.past.admitted) : ∃ K kind L heard list j x,
    su = suOf D K kind L heard list ∧ st.past.accepted su j = some x ∧ ∀ l ∈ L, st.Signed D K l (.claim K l .accept su) := by
  obtain ⟨a, s₀, s₁, pre, i, b, c, -⟩ := h.first (P := fun s => su ∈ s.past.admitted) nofun (.head _) e
  rcases i.did.admitted c with f | ⟨p, kind, L, heard, list, K, j, x, -, -, name, held, sig⟩
  · exact (b f).elim
  obtain ⟨j, -, f⟩ := h.setup_held hH i.old held
  exact ⟨K, kind, L, heard, list, j, _, name, (h.earlier hH i.old).accepted _ _ _ f, fun l hl => (h.before i.old).signed (sig l hl)⟩
/-- A place opens a run or accepts it, and not both. -/
theorem Trace.opened_origin (hH : Injective D.H) (h : Trace D C k (st :: tr)) {rid} (e : rid ∈ st.past.opened) :
    ∃ p n r, Was (st :: tr) p n r ∧ 2 ≤ r.step ∧ r.rid = rid ∧ ∀ list, st.past.accepted (D.H (.su rid list)) r.me.index = none := by
  obtain ⟨a, s₀, s₁, pre, i, b, c, -⟩ := h.first (P := fun s => rid ∈ s.past.opened) nofun (.head _) e
  rcases i.did.opened c with f | ⟨p, n, r, live, rfl, gone, f⟩
  · exact (b f).elim
  have h2 : 2 ≤ r.step := by
    rcases f with ⟨-, f, -⟩ | ⟨_, -, -, f⟩
    · exact f
    · unfold Run.Waits at f; split at f <;> omega
  refine ⟨p, n, r, ⟨s₀, i.old, live.run⟩, h2, rfl, fun list => by_contra fun g => ?_⟩
  obtain ⟨x, g⟩ := Option.ne_none_iff_exists'.1 g
  obtain ⟨s₀', s₁', pre', q, m, r', list', i', b', c', d, d', t⟩ := h.accept_step (.head _) g
  obtain ⟨rfl, rfl⟩ := t.run hH h ⟨s₀, i.old, live.run⟩ h2
  obtain ⟨rfl, rfl⟩ := i.ends_once i' live.run gone b' c'
  rcases i.did.accepted d' with e | ⟨_, _, _, _, _, _, _, rfl, -⟩
  · exact d e
  · simp at f

end KeyMoves
