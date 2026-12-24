import NistP.GoSmall.Asm.Walk
import NistP.GoSmall.Asm.Look
import NistP.GoSmall.Check.ArmScan
/-! # What the checks of Check/ArmScan.lean give, piece by piece -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
set_option maxHeartbeats 400000
variable {env : Env} {p : Program}

def peek (nD : Nat) (β : Nat → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => word s.mem (β (nD + b)) k

namespace Part
variable (S : Part)
def placed (nD : Nat) : List Region := S.regions.map fun r => { r with base := nD + r.base }

structure After (env : Env) (p : Program) (R : Room) (pos : Nat → Nat ⊕ W) (y : List W) (s s' : State) : Prop where
  rip : S.exit.Is env (R.bases env p pos) (S.ins.map (peek p.data.length (R.bases env p pos) s)) y s'.rip
  outs : S.outs.map (peek p.data.length (R.bases env p pos) s') = y
  left : ∀ e ∈ S.left, (movedVal p.data.length e.2).Is env (R.bases env p pos) (S.ins.map (peek p.data.length (R.bases env p pos) s)) y (peek p.data.length (R.bases env p pos) s' e.1)
  kept : ∀ l ∈ S.kept, s'.reg l = s.reg l
  mem : R.Changed (Covers p.data.length pos (S.placed p.data.length) true) s.mem s'.mem

def Touch (env : Env) (p : Program) (R : Room) (pos : Nat → Nat ⊕ W) (e : Event) : Prop :=
  R.Sees env p (Covers p.data.length pos (S.placed p.data.length) e.isStore)
    (fun e => e.isStore = false ∧ ∃ r ∈ S.placed p.data.length, ∃ b a, r.base = p.data.length + 1 + b ∧ pos b = .inr a ∧ ∃ o, r.lo ≤ o ∧ o + e.size ≤ r.hi ∧ e.addr = a + .ofNat 64 o) e

variable {S}
theorem walk (hl : Loaded env p) {k q} (h : S.ok p k q = true) (F : Calls) : ∃ f, q f = true ∧ wfBody f.nIn f.body = true ∧ f.outs.length = S.outs.length ∧
    ∀ {ι σ : Type} (R : ι → Room) (pos : ι → Nat → Nat ⊕ W) (nums : ι → List W) {A : ι → σ → Event → Prop} {P Q : ι → σ → State → Prop},
    (∀ g x s, P g x s → let β := (R g).bases env p (pos g); let y := S.ins.map (peek p.data.length β s)
      ((R g).Ok env p s.mem ∧ (R g).low.toNat % 16 = 0 ∧ (∀ r ∈ S.placed p.data.length, (R g).Fits p.data.length (pos g) r) ∧ (R g).Sep p.data.length (pos g) (S.placed p.data.length)) ∧
      s.rip = env.sym (.code S.entry) ∧ (∀ e ∈ S.given, (movedVal p.data.length e.2).Is env β y [] (peek p.data.length β s e.1)) ∧ y.take S.pub = nums g ∧ f.Pre F y ∧
      (∀ e, S.Touch env p (R g) (pos g) e → A g x e) ∧ ∀ s', S.After env p (R g) (pos g) (f.eval F y) s s' → Q g x s') → Walk env A P Q := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, f, c1, c2, c3, c4, c5, c6, t, V⟩ := runs_sound hl rfl h.2 F
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.or_eq_true, List.any_eq_true] at t
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩ := t
  obtain ⟨T, V⟩ := aligned_piece V
  refine ⟨f, q6, q5, q4, fun R pos nums A P Q H => ⟨fun g => T ((R g).bases env p (pos g)) (nums g), fun g x s u k => ?_⟩⟩
  obtain ⟨⟨ok, al, fits, sep⟩, rip, giv, pub, pre, touch, post⟩ := H g x s k
  simp only [job] at c1 c2 c3 c4 c5
  replace c2 : c.regions = S.placed p.data.length := c2
  let β := (R g).bases env p (pos g)
  let y := S.ins.map (peek p.data.length β s)
  have before (e) (he : e ∈ c.pre) : ∃ a v, e = (moved p.data.length a, v) ∧ v.Is env β y [] (peek p.data.length β s a) := by
    rw [c4] at he
    rcases List.mem_append.1 he with he | he <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
    · exact ⟨_, _, rfl, giv z hz⟩
    · exact ⟨_, _, rfl, by have := List.mem_zipIdx_iff_getElem?.1 hz; simp [Val.Is, y, List.getD_eq_getElem?_getD, this]⟩
  obtain ⟨n, s', r, Ra, E⟩ := V (R g) (pos g) y s u ok (by rw [c3]; simp only [List.forall_mem_singleton, Room.b_low]; exact al) (c2 ▸ fits) (c2 ▸ sep) (c1 ▸ rip)
    (fun l v h => by obtain ⟨_ | _, _, e, k⟩ := before _ h <;> cases e; exact k) (fun b k v h => by obtain ⟨_ | _, _, e, k⟩ := before _ h <;> cases e; exact k) pre
  have : c.pub.map (y.getD · 0) = nums g := by
    rw [c5, ← pub]
    have : y.length = S.ins.length := List.length_map ..
    show _ = y.take S.pub
    exact List.ext_getElem (by simp; omega) fun i a b => by simp at a b; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < y.length by omega)]
  rw [this] at r E
  have after {a v} (h : (moved p.data.length a, v) ∈ c.post) (i : S.inside a) : v.Is env β y (f.eval F y) (peek p.data.length β s' a) := by
    cases a with
    | reg l => exact Ra.post.places _ h
    | cell b k =>
      simp only [inside, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at i
      obtain ⟨r, hr, ⟨rfl, e2⟩, e3⟩ := i
      exact Ra.cell _ _ _ h ⟨{ r with base := p.data.length + r.base }, c2 ▸ List.mem_map.2 ⟨r, hr, rfl⟩, rfl, e2, e3⟩
  refine ⟨n, s', r, post s' ⟨c6 ▸ Ra.post.rip, ?_, fun e he => after (q2 e he).1 (q2 e he).2, fun l hl => ?_, c2 ▸ Ra.mem⟩, fun e he => touch e (by have := E e he; rwa [c2] at this)⟩
  · refine List.ext_getElem (by simp [Fn.eval, q4]) fun i a b => ?_
    have l : i < S.outs.length := by simpa using a
    have := q1 (S.outs[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [l]))
    rw [List.getElem_map]
    exact (after this.1 this.2).trans ((List.getD_eq_getElem?_getD ..).trans (by rw [List.getElem?_eq_getElem b]; rfl))
  · rcases q3 l hl with h | ⟨⟨a, v⟩, he, ⟨rfl, fv⟩, h⟩
    · exact free_reg Ra.post h
    · have b := Ra.post.places _ h
      obtain ⟨_ | _, _, e, k⟩ := before _ he <;> cases e
      cases v <;> first | exact Eq.trans b (Eq.symm k) | cases fv
end Part

theorem applied_eval {g f n rows} (na : noAsserts g = true) (h : rowsOf g f n rows = true) (F : Calls) (x : List W) :
    f.Pre F x ∧ f.eval F x = rows.map fun r => ((total g).fn 0 (r.map (x.getD · 0))).getD 0 0 := by
  simp only [rowsOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, wf, lt⟩, e⟩ := h
  refine ⟨noAsserts_pre a F x, (noAsserts_eval a F _ x).trans ((sameFn_sound (inlines_lane na) e x).trans ?_)⟩
  have S := (applied n rows).nodes_sat (total g) x wf
  have I := (applied n rows).nodes_in (total g) x
  simp only [Fn.eval]
  generalize (applied n rows).nodes (total g).fn x = σ at S I
  have : ∀ (l : List (List Nat)) i, (∀ r ∈ l, ∀ a ∈ r, a < n) → Sat (total g) σ i (l.map fun r => .app 0 (r.map .n) 1) →
      (List.range l.length).map (fun j => σ (i + j)) = l.map fun r => ((total g).fn 0 (r.map (x.getD · 0))).getD 0 0 := fun l => by
    induction l with
    | nil => intros; rfl
    | cons r l ih =>
      intro i lt S
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, ← ih (i + 1) (fun r h => lt r (.tail _ h)) S.2, S.1 0 one_pos, List.map_map]
      congr 1
      · congr 2; exact List.map_congr_left fun a ha => I a (lt r (.head _) a ha)
      · exact List.map_congr_left fun j _ => congrArg σ (by omega)
  simpa only [applied, List.map_map, Function.comp_def, Atom.eval] using this rows n lt S

theorem tells_sound {f : Fn} {w t outs ks} {x : List W} (F : Calls) (wf : wfBody f.nIn f.body = true) (hw : Window.Holds w (x.getD · 0)) (ht : ∀ i k, t.get i = some k → i < f.nIn ∧ K.Is (x.getD · 0) k (x.getD i 0))
    (e : (tells f w t outs (needed f outs) == ks) = true) : ∀ z ∈ List.zip outs ks, K.Is (x.getD · 0) z.2 ((f.eval F x).getD z.1 0) :=
  run_out wf hw (Memo.default_sound F) (fun i k h => by rw [f.nodes_in F x i (ht i k h).1]; exact (ht i k h).2) (beq_iff_eq.1 e)

theorem plain_window (x : Nat → W) : Window.Holds ⟨0, 0, 0, 0⟩ x := by simp [Window.Holds, Nat.mod_one]

theorem pick_sound {g} (h : pickOk g = true) (a : W) (t : Nat → W) :
    ((total g).fn 0 (a :: -1 :: (List.range 4).map t)).getD 0 0 = a ∧ ∀ r < 4, ((total g).fn 0 (a :: wanted r :: (List.range 4).map t)).getD 0 0 = a ||| t r := by
  simp only [pickOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, wf⟩, n⟩, h1⟩, h2⟩ := h
  have one {c} {l : List W} (i k) (e : (Trie.nil.set 1 (K.c c)).get i = some k) : i < g.nIn ∧ K.Is ((a :: c :: l).getD · 0) k ((a :: c :: l).getD i 0) := by
    rw [Trie.get_set] at e
    split at e
    · cases e; subst_vars; exact ⟨by rw [beq_iff_eq.1 n]; decide, rfl⟩
    · simp at e
  refine ⟨tells_sound _ wf (plain_window _) one h1 (0, _) (.head _), fun r hr => (tells_sound _ wf (plain_window _) one (allBelow_spec h2 r hr) (0, _) (.head _)).trans ?_⟩
  simp [Nat.add_comm 2, hr]

theorem sign_eval (a m : W) : ((total sign).fn 0 [a, m]).getD 0 0 = (a ^^^ m) - m := rfl
theorem differ_eval (F b) (a c : W) : (differ b).eval F [a, c] = [if b then (if a = c then 0 else 1) else if a = c then 1 else 0] := by
  have : a - c = 0 ↔ a = c := BitVec.sub_eq_iff_eq_add.trans (by simp)
  have z : (a - c = 0#64) = (a = c) := propext this
  cases b <;> by_cases h : a = c <;> simp [differ, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range_succ, h, z, W.ofBool]
theorem head_eval (F) (w t δ n : W) (d len : Nat) : headFn.eval F [w, .ofNat 64 d, t, .ofNat 64 len, δ, n] = [w + .ofNat 64 (8 * (192 + d)), t, t + .ofNat 64 (8 * len), δ, n] := by
  have e (i : Nat) : Op.eval .shl (BitVec.ofNat 64 i) 3 0 = BitVec.ofNat 64 (8 * i) := BitVec.eq_of_toNat_eq (by
    simp [Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
  rw [Nat.mul_add, ← plus, ← e d, ← e len]; rfl

end NistP.GoSmall.Asm.Arm
