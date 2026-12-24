import NistP.Small.Check.ExtraEnds
import NistP.Small.Extra.ArmBase
import NistP.Small.A64.Unmarked
import NistP.Small.A64.Frame.Sound
/-! # The end of the further runs on AArch64: the return, the frame, and what stays of secrets -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000
variable {env : Env} {p pq : Program} {C : Curve} {R : C.S} {X : Format C.p} {U : Setup} {d : Done} {D : Dump} {groups : List (List Mode)} {g : Call} {dit : W}

/-- A byte of a cell that the run names in l -/
def InCells (p : Program) (β : ℕ → W) (l : List ℕ) (a : W) : Prop := ∃ o < 8 * memoryWords, o / 8 ∈ l ∧ a = addr β (p.data.length + 2) o

/-- As `Confines`, where the states may also differ in the cells that the run names as results -/
def ConfinesBut (env : Env) (p : Program) (g : Call) (dit : W) : Prop := ∀ β x x' s s' u u', Begins env p g dit β x s → Begins env p g dit β x' s' → s.reg = s'.reg → (∀ i, g.nArg ≤ i → x.getD i 0 = x'.getD i 0) →
  ∃ n t e n' t' e', Isa.Core.run env n u s = some (t, e) ∧ Isa.Core.run env n' u' s' = some (t', e') ∧ t.rip = x.getD g.nArg 0 ∧ t'.rip = t.rip ∧
    (∀ l, l ≠ xLoc 0 → l ∉ scratch (aapcs 0) false → t.reg l = t'.reg l) ∧ ∀ a, s.mem a = s'.mem a → ¬ InT2 p β a → ¬ InCells p β g.memOut a → t.mem a = t'.mem a

/-- The call returns with zeros in the cells that it is given. -/
def ClearsGiven (env : Env) (p : Program) (g : Call) (dit : W) : Prop := ∀ β x s u, Begins env p g dit β x s →
  ∃ n t e, Isa.Core.run env n u s = some (t, e) ∧ t.rip = x.getD g.nArg 0 ∧ ∀ a, InCells p β g.memIn a → t.mem a = 0

def StacksBut (env : Env) (p : Program) (g : Call) (dit : W) : Prop :=
  ∃ c f, Isa.Valid env p c f (fun _ => True) ∧ g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ stackedBut g p.data.length c

theorem StacksBut.confines (h : StacksBut env p g dit) : ConfinesBut env p g dit := fun β x x' s s' u u' b b' er ex => by
  obtain ⟨c, f, ⟨T, v⟩, o, r, k⟩ := h
  obtain ⟨n, t, e, P, -⟩ := v β x s u (b.of o).1 (b.of o).2 trivial
  obtain ⟨n', t', e', P', -⟩ := v β x' s' u' (b'.of o).1 (b'.of o).2 trivial
  have out : c.exit = .inp g.nArg := by simp only [Call.returns, Bool.and_eq_true, beq_iff_eq] at r; exact r.1.1.1.1.2
  have regions : c.regions = g.regions (aapcs dit) p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o; exact o.1.1.1.2
  have k := List.all_eq_true.1 k
  refine ⟨n, t, _, n', t', _, e, e', by simpa [out, Val.Is] using P.rip, ?_, fun l h0 hs => ?_, fun a same ht hc => ?_⟩
  · exact tame_eq (g := g) (by simp [out, tame]) (fun i h => (ex i h).symm) P'.rip P.rip
  · by_cases m : ∃ v, (Place.reg l, v) ∈ c.post
    · obtain ⟨v, m⟩ := m
      have z := k _ m
      simp only [Bool.or_eq_true, beq_iff_eq, h0, or_false, List.contains_iff_mem, hs] at z
      exact tame_eq z ex (P.places _ m) (P'.places _ m)
    · rw [P.regs l fun v z => m ⟨v, z⟩, P'.regs l fun v z => m ⟨v, z⟩, er]
  · by_cases m : ∃ r ∈ c.regions, r.w = true ∧ ∃ o, r.Has r.base o ∧ a = addr β r.base o ∧ ∃ v, (Place.cell r.base (o / 8), v) ∈ c.post
    · obtain ⟨r, hr, -, o, has, rfl, v, m⟩ := m
      have z := k _ m
      obtain ⟨w, i, j⟩ := P.places _ m
      obtain ⟨w', i', j'⟩ := P'.places _ m
      have q : 8 * (o / 8) + o % 8 = o := Nat.div_add_mod o 8
      have j := j r (List.mem_append_right _ hr) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
      have j' := j' r (List.mem_append_right _ hr) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
      rw [q] at j j'
      simp only at z
      split at z
      · rw [j, j', tame_eq z ex i i']
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at z
        rcases z with ⟨h, z | z⟩
        · exact absurd ⟨o, by omega, by omega, by rw [h]⟩ ht
        · refine absurd ⟨o, ?_, z, by rw [h]⟩ hc
          have hr := (List.mem_filter.1 (regions ▸ hr)).1
          have hi := has.2.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h hi <;> omega
    · rw [(P.mem a).resolve_right m, (P'.mem a).resolve_right m, same]

theorem Keeps.clearsGiven {spec} (h : Keeps env p dit g spec) (s : g.secret) : ClearsGiven env p g dit := fun β x st u b => by
  obtain ⟨c, f, v, o, r, -⟩ := h
  rw [if_pos s] at v
  obtain ⟨T, v'⟩ := apart_valid v.1
  obtain ⟨n, t, e, P, -⟩ := v' β x st u (b.of o).1 (b.of o).2 trivial
  have out : c.exit = .inp g.nArg := by simp only [Call.returns, Bool.and_eq_true, beq_iff_eq] at r; exact r.1.1.1.1.2
  have w := v.2.1
  simp only [Call.wipes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at w
  have regions : c.regions = g.regions (aapcs dit) p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o; exact o.1.1.1.2
  refine ⟨n, t, _, e, by simpa [out, Val.Is] using P.rip, ?_⟩
  rintro _ ⟨k, lt, m, rfl⟩
  obtain ⟨y, hy, ey⟩ := List.mem_filterMap.1 (Sym.placeTrie_mem (w.2 (.cell (p.data.length + 2) (k / 8)) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ m)))))
  obtain ⟨pl, val⟩ := y
  split at ey <;> cases ey
  rename_i c0
  cases (show val = .c 0 by simpa using c0)
  have q : 8 * (k / 8) + k % 8 = k := Nat.div_add_mod k 8
  obtain ⟨_, i, j⟩ := show Place.Is env β (c.all p) x (f x) t (.cell (p.data.length + 2) (k / 8), .c 0) from P.places _ hy
  have hR : (⟨p.data.length + 2, 0, 8 * memoryWords, true⟩ : Region) ∈ g.regions (aapcs dit) p.data.length := List.mem_filter.2 ⟨by simp, by simp [memoryWords]⟩
  have has : (⟨p.data.length + 2, 0, 8 * memoryWords, true⟩ : Region).Has (p.data.length + 2) k := ⟨rfl, Nat.zero_le _, lt⟩
  have j := j _ (List.mem_append_right _ (regions ▸ hR)) (k % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
  rw [q, show _ = (0 : W) from i] at j
  exact j.trans ((by decide : ∀ i < 8, byteOf [0] i = 0) _ (Nat.mod_lt _ (by decide)))

theorem stacksBut_base (h : StacksBut (onlyEnv plain env) base g dit) : StacksBut env machine g dit := by
  rw [← base_eq] at h
  obtain ⟨c, f, v, r⟩ := h
  exact ⟨c, f, only_valid v, r⟩
theorem arrives_whole {o} (h : Arrives (onlyEnv plain env) (cutAt base) (authAt base) g dit o) : Arrives env (cutAt machine) (authAt machine) g dit o := by
  rw [auth_base, ← cut_plain] at h
  obtain ⟨c, f, v, r⟩ := h
  refine ⟨c, f, ?_, r⟩
  cases o
  exacts [only_valid v, only_over v]
theorem cut_held (hl : Loaded env (cutAt machine)) : Loaded (onlyEnv plain env) (cutAt base) := cut_plain ▸ only_loaded hl

variable [Routines]

theorem eightEnds_elim {q pc quiet} (hl : Loaded env q) (e : only quiet q = pq) (P : Planned (onlyEnv quiet env) pq C R X d) {ms l} (h : eightEnds p pq pc U d D ms l) : ∀ m ∈ ms,
    ∃ (d' : Done) (F : Calls) (x : Body), (∀ i y, F.pre i y) ∧ d'.Good X (ideal C R) F env q ∧
      arrives pc p d' false x (call p U.F ((forMode (D.strided l) m.1).run 98)) m.2 ∧ stacksBut p d' x (call p U.F ((forMode (D.strided l) m.1).run 98)) m.2 := fun m hm => by
  subst e
  obtain ⟨F, hp, G⟩ := P
  replace G : d.plain.Good X (ideal C R) F (onlyEnv quiet env) (only quiet q) := ⟨fun u hu => G.uses u (List.mem_filter.1 hu).1, G.same, G.lanes, G.opened⟩
  unfold eightEnds at h
  simp only at h
  generalize d.plain = d at G h
  obtain ⟨x, h⟩ := foundOk_elim h
  obtain ⟨r, e, t⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, List.all_eq_true (l := ms)] at t
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, u⟩, t⟩ := t
  obtain ⟨F', hp', G', -⟩ := extend_good (only_loaded hl) hp G e a b c u
  exact ⟨_, F', x, hp', good_all G', (t m hm).1, (t m hm).2⟩

theorem stacksBut_sound (hl : Loaded env p) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F env p) {x} (h : stacksBut p d x g dit) : StacksBut env p g dit := by
  unfold stacksBut at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨calls, r⟩, b⟩ := h
  obtain ⟨p1, p2, o⟩ := opens_full (n := 0) (uses := d.uses.reverse) (check_shape w)
  exact ⟨full g (aapcs dit) p.data.length c, f.eval F, valid_full p1 p2 ((check_sound hl w fun u hu => G.uses u (List.mem_reverse.1 hu)).mono (fun y _ => calls_pre hp calls y) fun _ _ => rfl), o, r, b⟩

section
variable {l : List ℕ} {m : Mode} (hm : m ∈ groups.flatten) (cpu pace : ℕ)
include hm

theorem runs_arrive (h : groups.all fun ms => l.all fun i => arrivePasses p pq (cutAt p) U d D ms (furtherKind D i) (·.run i)) (hl : Loaded env (cutAt p)) (e : only quiet (cutAt p) = pq)
    (P : Planned (onlyEnv quiet env) pq C R X d) : ∀ i ∈ l, Arrives env (cutAt p) (authAt p) (call p U.F ((inMode D m.1 cpu pace).run i)) m.2 ((D.run i).secret || lifts.contains i) := fun i hi => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  obtain ⟨_, _, _, a, b, c, -⟩ := arrivePasses_elim hl e P (List.all_eq_true.1 (List.all_eq_true.1 h ms s) i hi) m hs
  rw [call_run, show ((D.run i).secret || lifts.contains i) = (furtherKind D i).over by unfold furtherKind kind; split_ifs <;> simp_all [handing, secret, public']]
  exact arrives_sound hl a b c

theorem eight_arrives (h : groups.all fun ms => l.all (eightEnds p pq (cutAt p) U d D ms)) (hl : Loaded env (cutAt p)) (e : only quiet (cutAt p) = pq)
    (P : Planned (onlyEnv quiet env) pq C R X d) : ∀ n ∈ l, Arrives env (cutAt p) (authAt p) (call p U.F ((inMode (D.strided n) m.1 cpu pace).run 98)) m.2 false := fun n hn => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  obtain ⟨_, _, _, a, b, c, -⟩ := eightEnds_elim hl e P (List.all_eq_true.1 (List.all_eq_true.1 h ms s) n hn) m hs
  rw [call_run]; exact arrives_sound hl a b c

theorem eight_stacks {pc} (h : groups.all fun ms => l.all (eightEnds p pq pc U d D ms)) (hl : Loaded env p) (e : only quiet p = pq)
    (P : Planned (onlyEnv quiet env) pq C R X d) : ∀ n ∈ l, StacksBut env p (call p U.F ((inMode (D.strided n) m.1 cpu pace).run 98)) m.2 := fun n hn => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  obtain ⟨_, _, _, a, b, -, c⟩ := eightEnds_elim hl e P (List.all_eq_true.1 (List.all_eq_true.1 h ms s) n hn) m hs
  rw [call_run]; exact stacksBut_sound hl a b c

theorem runs_framed (h : groups.all fun ms => l.all fun i => framePasses p pq U d D ms secret (·.run i)) (hl : Loaded env p) (e : only quiet p = pq)
    (P : Planned (onlyEnv quiet env) pq C R X d) : ∀ i ∈ l, Framed env p (call p U.F ((inMode D m.1 cpu pace).run i)) m.2 := fun i hi => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  rw [call_run]; exact framePasses_sound hl e P (List.all_eq_true.1 (List.all_eq_true.1 h ms s) i hi) m hs
end

theorem hands_base {C : Curve} {R X F E m i} (h : Hands (onlyEnv plain env) base C R X F E m i) : Hands env machine C R X F E m i := by
  obtain ⟨⟨f, ⟨⟨c, v, a⟩, b, o⟩, s⟩, k, c', v', a'⟩ := h
  rw [base_call] at a b o s a'
  refine ⟨⟨f, ⟨?_, fun x y => under_base (b x y), offered_base o⟩, s⟩, k, ?_⟩
  · rw [← base_eq] at v a; exact ⟨c, only_over v, a⟩
  · rw [← base_eq] at v' a'; exact ⟨c', only_over v', a'⟩

/-- What a further run on secrets leaves: zeros as `Clears` says and in the cells that it was given, and otherwise nothing that depends on its inputs but status and output -/
def Forgotten (env : Env) (g : Call) (dit : W) : Prop :=
  Clears env machine g dit ∧ ClearsGiven env machine g dit ∧ Blind env machine g dit ∧ Unmarked env machine g dit

theorem Extra.forgotten {C : Curve} {R X F E m i} (h : Extra env machine C R X F E m i) (s : (call machine F (E.run i)).secret) : Forgotten env (call machine F (E.run i)) m.2 :=
  have c := h.1.clears s ((Nat.le_add_right _ 16).trans (Nat.le_add_right _ (frame machine)))
  ⟨c.1, h.1.clearsGiven s, c.2, h.1.unmarked s⟩

/-- STATUS: the further runs on secrets name no cell as a result and end in END 1, and the cells that the run for eight digests names are those that the run for eight signatures is given. -/
theorem further_results : five.all (fun x => (extraSecrets.all fun i => (x.2.run i).secret && (x.2.run i).memOut.isEmpty && (decode ((x.2.run i).prog.getLastD 0)).n == 1) &&
    (x.2.run 98).memOut == (x.2.run 22).memIn && !(x.2.run 98).memOut.isEmpty) = true := by kernel_decide

end NistP.Small.A64
