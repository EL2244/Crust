import Proof.Stack.Check
import Isa.AbiLemmas
/-! # What the kind of an instruction says about its step -/
namespace PQ.Stack
open Isa Isa.Core Isa.X86

section
variable (μ : Micro) (sym : Sym → W) (nx : W)

def adr (reg : Loc → W) : W := μ.acc.elim 0 (·.addr.eval sym nx reg fun _ => 0)
def sz : Nat := μ.acc.elim 0 (·.size)
def loads : Bool := μ.acc.elim false (·.load)
def sto : List E := μ.acc.elim [] (·.store)
def lds (s : State) : Nat → W := if loads μ then s.mem.word (adr μ sym nx s.reg) (sz μ) else fun _ => 0
def ev (s : State) : E → W := E.eval sym nx s.reg (lds μ sym nx s)

def post (u : Loc → W) (s : State) : State where
  reg := setAll s.reg (μ.sets.map (fun p => (p.1, ev μ sym nx s p.2)) ++ μ.undef.map fun l => (l, u l))
  mem := if (sto μ).isEmpty then s.mem else s.mem.write (adr μ sym nx s.reg) (sz μ) ((sto μ).map (ev μ sym nx s))
  rip := match μ.next with
    | .fall => nx
    | .jump t => ev μ sym nx s t
    | .branch c t => if ev μ sym nx s c = 0 then nx else ev μ sym nx s t

def event (s : State) : Event := ⟨s.rip, adr μ sym nx s.reg, sz μ, !(sto μ).isEmpty, μ.leaks.map (ev μ sym nx s)⟩

def fine (s : State) : Bool :=
  μ.acc.elim true (fun x => (adr μ sym nx s.reg).toNat % x.align == 0) && (μ.require.map (ev μ sym nx s)).all (· != 0)

theorem step_eq (u s) : μ.step sym nx u s = if fine μ sym nx s then some (post μ sym nx u s, event μ sym nx s) else none := by
  obtain ⟨acc, _, _, _, _, _⟩ := μ
  cases acc <;> rfl
end

theorem srcFree_eval {l : Loc} {r r' : Loc → W} (h : ∀ k, k ≠ l → r' k = r k) (ld) {s : Src} (f : srcFree l s = true) :
    s.eval r' ld = s.eval r ld := by
  cases s with
  | loc k => exact h k fun e => by simp [srcFree, e] at f
  | _ => rfl

theorem free_eval {l : Loc} {sym nx} {r r' : Loc → W} (h : ∀ k, k ≠ l → r' k = r k) (ld) :
    ∀ {e : E}, free l e = true → e.eval sym nx r' ld = e.eval sym nx r ld
  | .src _, f => srcFree_eval h ld f
  | .sym _, _ | .next, _ => rfl
  | .op _ a b c, f => by
    simp only [free, Bool.and_eq_true] at f
    simp only [E.eval, free_eval h ld f.1.1, free_eval h ld f.1.2, free_eval h ld f.2]
  | .sel x alts, f => by
    simp only [free, Bool.and_eq_true, List.all_eq_true] at f
    simp only [E.eval, free_eval h ld f.1, List.getD_eq_getElem?_getD]
    cases e : alts[(x.eval sym nx r ld).toNat]? with
    | none => rfl
    | some a => exact srcFree_eval h ld (f.2 a (List.mem_of_getElem? e))

theorem offset_eval {l : Loc} {e : E} {k} (h : offset l e = some k) (sym nx r ld) : e.eval sym nx r ld = r l + k := by
  unfold offset at h
  split at h
  · split at h <;> cases h; subst_vars; simp [E.eval, Src.eval]
  · split at h <;> cases h; subst_vars; rfl
  · split at h <;> cases h; subst_vars; exact BitVec.sub_eq_add_neg ..
  · cases h

theorem setAll_filter (l : Loc) : ∀ (L : List (Loc × W)) (r r' : Loc → W), r' l = r l → setAll r L l = setAll r' (L.filter (·.1 == l)) l
  | [], _, _, h => h.symm
  | (k, v) :: L, r, r', h => by
    by_cases e : k = l
    · subst e; simp only [List.filter, beq_self_eq_true, setAll]; exact setAll_filter k L _ _ (by simp)
    · have : (k == l) = false := by simpa using e
      simp only [List.filter, this, setAll]; exact setAll_filter l L _ _ (by simp [h, Ne.symm e])

theorem post_reg (μ : Micro) (sym nx u s) {l : Loc} (h : l ∉ μ.undef) : (post μ sym nx u s).reg l =
    setAll s.reg ((μ.sets.filter (·.1 == l)).map fun p => (p.1, ev μ sym nx s p.2)) l := by
  have : (μ.undef.map fun l => (l, u l)).filter (·.1 == l) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_map]; rintro _ ⟨k, m, rfl⟩ e; exact h (by simpa using (beq_iff_eq.1 e) ▸ m)
  simp only [post]
  rw [setAll_filter l _ _ s.reg rfl, List.filter_append, this, List.append_nil, List.filter_map]; rfl

theorem setAll_congr {l : Loc} {f f' : E → W} (tail : List (Loc × W)) : ∀ (L : List (Loc × E)) (r r' : Loc → W), r' l = r l →
    (∀ p ∈ L, p.1 = l → f' p.2 = f p.2) →
    setAll r' (L.map (fun p => (p.1, f' p.2)) ++ tail) l = setAll r (L.map (fun p => (p.1, f p.2)) ++ tail) l
  | [], r, r', h, _ => by rw [List.map_nil, List.map_nil, List.nil_append, setAll_filter l tail r r' h, ← setAll_filter l tail r' r' rfl]
  | p :: L, r, r', h, k => by
    refine setAll_congr tail L _ _ ?_ fun q m => k q (List.mem_cons_of_mem _ m)
    show (if l = p.1 then _ else _) = if l = p.1 then _ else _
    split
    · exact k p (List.mem_cons_self ..) (Eq.symm ‹_›)
    · exact h

variable {G : Arch} {μ : Micro} {use move link falls target}

structure Says (G : Arch) (μ : Micro) (use : Option Use) (move : W) (link : Option Tag) (falls : Bool) (target : Option Tag) : Prop where
  stores : ∀ e ∈ sto μ, free G.sp e = true
  other : use = none → ∀ sym nx (r r' : Loc → W), (∀ k, k ≠ G.sp → r' k = r k) → adr μ sym nx r' = adr μ sym nx r
  own : ∀ x, use = some x → (∀ sym nx r, adr μ sym nx r = r G.sp + x.off) ∧ sz μ = x.size ∧ loads μ = x.load ∧ x.store = (sto μ).map (tag G.lr)
  sp : ∀ sym nx u s, (post μ sym nx u s).reg G.sp = s.reg G.sp + move
  fixed : ∀ sym nx u s, ∀ l ∈ G.fixed, (post μ sym nx u s).reg l = s.reg l
  regs : ∀ sym nx u s t, (∀ k, k ≠ G.sp → t.reg k = s.reg k) → lds μ sym nx t = lds μ sym nx s →
    (post μ sym nx u t).rip = (post μ sym nx u s).rip ∧ ∀ k, k ≠ G.sp → (post μ sym nx u t).reg k = (post μ sym nx u s).reg k
  link : ∀ sym nx u s, (link = none → (post μ sym nx u s).reg G.lr = s.reg G.lr) ∧
    ∀ t, link = some t → t = .other ∨ ∃ e, t = tag G.lr e ∧ (post μ sym nx u s).reg G.lr = ev μ sym nx s e
  next : ∀ sym nx u s, falls = true ∧ (post μ sym nx u s).rip = nx ∨ ∃ e, target = some (tag G.lr e) ∧ (post μ sym nx u s).rip = ev μ sym nx s e

theorem ev_free {sym nx} {s t : State} (h : ∀ k, k ≠ G.sp → t.reg k = s.reg k) (l : lds μ sym nx t = lds μ sym nx s) {e} (f : free G.sp e = true) :
    ev μ sym nx t e = ev μ sym nx s e := by rw [ev, ev, l, free_eval h _ f]

theorem says (h : full G μ = some (.full use move link falls target)) : Says G μ use move link falls target := by
  unfold full at h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, reduceCtorEq] at h
  obtain ⟨u, hu, m, hm, n, hn, e⟩ := h
  cases e
  rename_i td
  simp only [tidy, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ← Bool.not_eq_true, List.contains_iff_mem] at td
  have U : (∀ e ∈ sto μ, free G.sp e = true) ∧ (use = none → ∀ sym nx (r r' : Loc → W), (∀ k, k ≠ G.sp → r' k = r k) → adr μ sym nx r' = adr μ sym nx r) ∧
      ∀ x, use = some x → (∀ sym nx r, adr μ sym nx r = r G.sp + x.off) ∧ sz μ = x.size ∧ loads μ = x.load ∧ x.store = (sto μ).map (tag G.lr) := by
    simp only [sto, adr, sz, loads]
    cases ha : μ.acc with
    | none => rw [ha] at hu; cases hu; simp
    | some x =>
      simp only [ha, useOf] at hu
      split at hu
      · rename_i st
        refine ⟨List.all_eq_true.1 st, ?_⟩
        split at hu
        · cases hu; exact ⟨fun _ _ _ _ _ k => free_eval k _ ‹_›, nofun⟩
        · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hu
          exact ⟨nofun, fun _ e => by cases e; exact ⟨fun _ _ _ => offset_eval ho .., rfl, rfl, rfl⟩⟩
      · cases hu
  refine ⟨U.1, U.2.1, U.2.2, fun sym nx u s => ?_, fun sym nx u s l hl => ?_, fun sym nx u s t k l => ⟨?_, fun j hj => ?_⟩, fun sym nx u s => ?_,
    fun sym nx u s => ?_⟩
  · rw [post_reg _ _ _ _ _ fun m => (td.2 _ m).2 rfl]
    unfold moveOf at hm
    split at hm <;> rename_i e <;> try rw [e]
    · cases hm; simp [setAll]
    · rename_i p
      have : p.1 = G.sp := eq_of_beq (List.mem_filter.1 (e ▸ List.mem_cons_self (a := p) (l := []) :)).2
      simp only [List.map, setAll, this, if_true]; exact offset_eval hm ..
    · cases hm
  · rw [post_reg _ _ _ _ _ fun m => (td.2 _ m).1 hl, List.filter_eq_nil_iff.2 fun p m e => (td.1 p m).1 ((eq_of_beq e : p.1 = l) ▸ hl)]; rfl
  · simp only [post]
    cases e : μ.next <;> simp only [e, nextOf] at hn ⊢
    · split at hn <;> cases hn; exact ev_free k l ‹_›
    · split at hn <;> cases hn
      rename_i f; simp only [Bool.and_eq_true] at f
      rw [ev_free k l f.1, ev_free k l f.2]
  · exact setAll_congr _ _ _ _ (k j hj) fun p m e => ev_free k l ((td.1 p m).2.resolve_left (e ▸ hj))
  · unfold linkOf
    by_cases c : μ.undef.contains G.lr = true
    · rw [if_pos c]; exact ⟨nofun, fun _ e => .inl (Option.some.inj e).symm⟩
    · rw [if_neg c, post_reg _ _ _ _ _ (by simpa using c)]
      cases e : μ.sets.filter (·.1 == G.lr) with
      | nil => exact ⟨fun _ => rfl, nofun⟩
      | cons p r =>
        cases r with
        | cons => exact ⟨nofun, fun _ e => .inl (Option.some.inj e).symm⟩
        | nil =>
          have : p.1 = G.lr := eq_of_beq (List.mem_filter.1 (e ▸ List.mem_cons_self (a := p) (l := []) :)).2
          exact ⟨nofun, fun _ e => .inr ⟨_, (Option.some.inj e).symm, by simp [setAll, this]⟩⟩
  · simp only [post]
    cases e : μ.next <;> simp only [e, nextOf] at hn ⊢
    · cases hn; exact .inl ⟨rfl, trivial⟩
    · split at hn <;> cases hn; exact .inr ⟨_, rfl, rfl⟩
    · split at hn <;> cases hn
      split
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, rfl, rfl⟩

/-- A kind comes from a full kind with the same step. -/
theorem kind_says {k} (h : kind G μ = some k) : ∃ use move link falls target, Says G μ use move link falls target ∧
    ∀ pc A, k.step G pc A = (Kind.full use move link falls target).step G pc A := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  cases f with
  | plain => unfold full at hf; split at hf <;> simp [Option.bind_eq_some_iff] at hf
  | full a b c d e =>
    refine ⟨a, b, c, d, e, says hf, fun pc A => ?_⟩
    split
    · rename_i q; cases q; rfl
    · rfl

end PQ.Stack
