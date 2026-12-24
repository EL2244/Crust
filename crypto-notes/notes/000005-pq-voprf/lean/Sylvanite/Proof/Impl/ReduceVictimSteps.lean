import Sylvanite.Proof.Impl.ReduceVictimBound
import Sylvanite.Proof.Impl.ReduceDummySized
import Sylvanite.Proof.Impl.ReduceForgerHand
import Sylvanite.Proof.Leak.Bound.Oracle
/-! The bounds on the steps of victim.rs, from bounds on each phase. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Sylvanite.Leak Sylvanite.Leak.Bound ENNReal

namespace Sylvanite.Impl.Victim
open Final Cost Scheme Layer Table

/-- Numbers that hold in all suites. -/
def nums : Nums where
  light := 2 ^ 6
  pwd := 2 ^ 22
  b := 2 ^ 10
  load := (2 ^ 32 + 2 ^ 27, 2 ^ 23, 2 ^ 29)
  prep := (2 ^ 28, 2 ^ 7, 2 ^ 23)
  attempt := (2 ^ 40, 2 ^ 33, 2 ^ 39)
  pick := (2 ^ 20, 2 ^ 4, 2 ^ 11)
  close := (2 ^ 37, 2 ^ 6, 2 ^ 22)

variable {cx : params_ctx.Ctx}

variable (cx) in
def Fits (O : Bytes → Block) (s : victim.VictimPhase) (m : RMsg) (w : alloc.vec.Vec U64)
    (c : ℕ × ℕ × ℕ) (l : ℕ) : Prop :=
  let r := (victimProgram cx).code s 0#u8 m w O
  r.val.isSome → r.steps ≤ c.1 + 2 ^ 10 * l ∧ r.asked.length ≤ c.2.1 ∧
    (r.asked.map List.length).sum ≤ c.2.2 ∧ ∀ x ∈ r.asked, x.length < 2 ^ 30

theorem Fits.of {O s m w c l k}
    (h : @B Wt.steps _ (@victim.step (Hasher.oracle O) cx s 0#u8 m w)
      (@Of.sylvanite_reduce.victim.step.tr (Hasher.oracle O) oracleTr cx s 0#u8 m w) (fun _ => True) k)
    (e : k.s ≤ c.1 + 2 ^ 10 * l ∧ k.h ≤ c.2.1 ∧ k.b ≤ c.2.2 ∧ (k.a < 2 ^ 30 ∨ k.b < 2 ^ 30)) :
    Fits cx O s m w c l := fun hr => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hr
  have w := (B.within h (a := a) (by
    replace ha : Option.ofResult (@victim.step (Hasher.oracle O) cx s 0#u8 m w) = some a := ha
    unfold Option.ofResult at ha; split at ha
    exacts [Option.some.inj ha ▸ Result.match.isOk.1 ‹_›, by cases ha])).2
  refine ⟨w.steps.trans e.1, w.calls.trans e.2.1, w.bytes.trans e.2.2.1, fun x hx => ?_⟩
  rcases e.2.2.2 with y | y
  · exact (w.each x hx).trans_lt y
  · exact ((List.le_sum_of_mem (List.mem_map_of_mem hx)).trans w.bytes).trans_lt y

def Two (m : RMsg) (l : ℕ) : Prop := m.val.length ≤ 2 ∧ All (fun v => v.val.length ≤ l) m.val

def Pre (Z : Sizes cx) (P : (Bytes → Block) → Option V → trie.Trie keygen.Key → U128 → trie.Trie Bool →
    trie.Trie (Option dummy.Dummy) → U128 → RMsg → RMsg → alloc.vec.Vec U64 → ℕ → Prop) : Prop :=
  ∀ O pw ks n vd ss k m x w l, All Z.PK (vals ks) → All (fun o => ∀ y ∈ o, Z.PD y) (vals ss) →
    P O pw ks n vd ss k m x w l

/-- The bounds, phase by phase. -/
structure Heavy (Z : Sizes cx) : Prop where
  none12 : Pre Z fun O _ ks n vd ss k m x w l => Fits cx O (.Called ⟨none, ks, n, vd, ss, k⟩ 12#u8 m) x w (nums.pwd, 0, 0) l
  pw12 : Pre Z fun O _ ks n vd ss k m x w l => ∀ p : V, Two m l → p.val.length ≤ 65535 →
    Fits cx O (.Called ⟨some p, ks, n, vd, ss, k⟩ 12#u8 m) x w (nums.pwd, 0, 0) l
  none13 : Pre Z fun O _ ks n vd ss k m x w l => Fits cx O (.Called ⟨none, ks, n, vd, ss, k⟩ 13#u8 m) x w (nums.pwd, 0, 0) l
  pw13 : Pre Z fun O _ ks n vd ss k m x w l => ∀ p : V, Two m l → p.val.length ≤ 65535 →
    Fits cx O (.Called ⟨some p, ks, n, vd, ss, k⟩ 13#u8 m) x w (nums.pwd, 0, 0) l
  none14 : Pre Z fun O _ ks n vd ss k m x w l => Fits cx O (.Called ⟨none, ks, n, vd, ss, k⟩ 14#u8 m) x w (nums.pwd, 0, 0) l
  pw14 : Pre Z fun O _ ks n vd ss k m x w l => ∀ p : V, Two m l → p.val.length ≤ 65535 →
    Fits cx O (.Called ⟨some p, ks, n, vd, ss, k⟩ 14#u8 m) x w (nums.pwd, 0, 0) l
  set : Pre Z fun O pw ks n vd ss k m x w l => Two m l → Fits cx O (.Called ⟨pw, ks, n, vd, ss, k⟩ 11#u8 m) x w (nums.light, 0, 0) l
  load : Pre Z fun O pw ks n vd ss k m x w l => Two m l → Fits cx O (.Called ⟨pw, ks, n, vd, ss, k⟩ 15#u8 m) x w nums.load l
  short : Pre Z fun O pw ks n vd ss k m x w l => Two m l → Fits cx O (.Called ⟨pw, ks, n, vd, ss, k⟩ 16#u8 m) x w nums.load l
  prep0 : Pre Z fun O _ ks n vd ss k m x w l => Two m l → Fits cx O (.Called ⟨none, ks, n, vd, ss, k⟩ 17#u8 m) x w nums.prep l
  pick : Pre Z fun O pw ks n vd ss k m x w l => Two m l → Fits cx O (.Called ⟨pw, ks, n, vd, ss, k⟩ 18#u8 m) x w nums.pick l
  prep1 : Pre Z fun O _ ks n vd ss k m x w l => ∀ p : V, Two m l → p.val.length ≤ 65535 →
    Fits cx O (.Called ⟨some p, ks, n, vd, ss, k⟩ 17#u8 m) x w nums.prep l
  last : Pre Z fun O pw ks n vd ss k m x w l => Fits cx O (.Called ⟨pw, ks, n, vd, ss, k⟩ 255#u8 m) x w (nums.light, 0, 0) l
  trying : Pre Z fun O pw ks n vd ss k m x w l => ∀ tw a, Two m 65535 → Z.PT tw →
    Fits cx O (.Trying ⟨pw, ks, n, vd, ss, k⟩ m tw a) x w nums.attempt l
  picked : Pre Z fun O pw ks n vd ss k m x w l => ∀ src, Two m l → Z.PS src →
    Fits cx O (.Picked ⟨pw, ks, n, vd, ss, k⟩ m src) x w nums.close l

theorem seq_le {α} {t m} {u : α → Trace} {a b} (h : t.length ≤ a ∧ asked t = [])
    (k : ∀ x, m = .ok x → (u x).length ≤ b ∧ asked (u x) = []) :
    (Tr.seq t m u).length ≤ a + b ∧ asked (Tr.seq t m u) = [] := by
  have : (Tr.after m u).length ≤ b ∧ asked (Tr.after m u) = [] := by
    by_cases e : ∃ x, m = .ok x
    · obtain ⟨x, rfl⟩ := e; rw [Tr.after_ok]; exact k x rfl
    · unfold Tr.after; split
      · rename_i x h; exact (e ⟨x, Result.match.isOk.1 h⟩).elim
      · exact ⟨Nat.zero_le _, rfl⟩
  rw [Tr.seq, List.length_append, asked, List.filterMap_append]
  exact ⟨add_le_add h.1 this.1, by rw [show List.filterMap _ t = [] from h.2]; exact this.2⟩

theorem clones (l : List V) :
    let t := l.flatMap fun a => Prim.alloc.vec.CloneVec.clone 1 core.clone.CloneU8 (fun _ => [Ev.op]) a
    t.length ≤ size (l.map fun v => bytesV v.val) ∧ asked t = [] := by
  induction l with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, size_cons, asked, List.filterMap_append] at ih ⊢
    rw [ih.2]
    refine ⟨add_le_add (by simp [Prim.alloc.vec.CloneVec.clone, bytesV]) ih.1, ?_⟩
    simp [Prim.alloc.vec.CloneVec.clone, List.filterMap_flatMap]

theorem down_steps (op) (m : RMsg) : (Of.sylvanite_reduce.layer.down.tr op m 0#usize).length ≤
    1 + (1 + (1 + (1 + size (ofMsg m)))) ∧ asked (Of.sylvanite_reduce.layer.down.tr op m 0#usize) = [] := by
  refine seq_le ⟨le_rfl, rfl⟩ fun _ _ => seq_le ⟨le_rfl, rfl⟩ fun _ _ => seq_le ⟨le_rfl, rfl⟩ fun s e => ?_
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice V) m ⟨0#usize, m.len⟩
      ⦃ r => r.val = m.val ⦄ := by
    step as ⟨s, hs, _⟩; simp [hs, List.slice]
  obtain ⟨_, e', h⟩ := WP.spec_imp_exists this
  obtain rfl := Result.ok_injective (e'.symm.trans e)
  have := clones m.val
  simp only [Prim.alloc.vec.Vec.extend_from_slice, h, List.length_cons, ofMsg] at this ⊢
  exact ⟨(Nat.add_le_add_right this.1 1).trans_eq (Nat.add_comm ..), this.2⟩

theorem fits_srv (O s) {op : U8} (h : op.val ≤ 10) (m x w) :
    Fits cx O (.Called s op m) x w (nums.light, 0, 0) (size (ofMsg m)) := fun _ => by
  have d := down_steps op m
  have := seq_le (m := layer.down op m 0#usize) (u := fun _ => [Ev.op])
    (t := Tr.call (Of.sylvanite_reduce.layer.down.tr op m 0#usize)) (a := 6 + size (ofMsg m)) (b := 1)
    ⟨by simp [Tr.call]; omega, by simpa [Tr.call, asked] using d.2⟩ fun _ _ => ⟨le_rfl, rfl⟩
  have e : @Of.sylvanite_reduce.victim.step.tr (Hasher.oracle O) oracleTr cx (.Called s op m) 0#u8 x w =
      Tr.arm 2 (Tr.call (Tr.arm 0 (Tr.seq (Tr.call (Of.sylvanite_reduce.layer.down.tr op m 0#usize))
        (layer.down op m 0#usize) fun _ => [Ev.op]))) := by
    simp only [Of.sylvanite_reduce.victim.step.tr, Of.sylvanite_reduce.victim.ready.tr]
    rw [if_pos (by scalar_tac)]
  have a : ((victimProgram cx).code (.Called s op m) 0#u8 x w O).asked = [] :=
    (congrArg asked e).trans (by simpa [Tr.arm, Tr.call, asked] using this.2)
  refine ⟨(congrArg List.length e).trans_le ?_, by simp [a], by simp [a], by simp [a]⟩
  simp only [Tr.arm, Tr.call, List.length_cons, List.length_append, List.length_nil, nums] at this ⊢
  omega

theorem two_of {m : RMsg} (h : (ofMsg m).length ≤ 2) : Two m (size (ofMsg m)) :=
  ⟨by simpa [ofMsg] using h, fun v hv => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := (·.length + 1))
      (List.mem_map_of_mem (f := fun v : V => bytesV v.val) hv))
    simp only [bytesV, List.length_map] at this
    exact (Nat.le_succ _).trans this⟩

variable {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {ε : ℝ≥0∞}
  (K : ClientCode cx S L X E ε) {Z : Sizes cx}

theorem steps_of (h : Heavy Z) : Steps (K.refine Z) nums where
  fuel s := by
    cases s <;> simp only [Nums.lim, Nums.first, nums, Env.fuel] <;> (try split_ifs) <;> norm_num
  step c s x w O _ wf hr := by
    have hd : ∀ {c t}, HeldWf (K.refine Z) c t → All Z.PK (vals t.keys) ∧
        All (fun o => ∀ y ∈ o, Z.PD y) (vals t.sessions) ∧ ∀ p ∈ t.pw, p.val.length ≤ 65535 := fun w =>
      ⟨Forger.all_vals w.ok.1 fun b k e => (w.keys b k e).elim fun _ y => y.2,
        Forger.all_vals w.ok.2.2 fun b o e y hy => (w.sessions b y (by rw [e, show o = some y from hy])).elim
          fun _ z => z.2, fun p hp => (w.pw p hp).le⟩
    rcases s with _ | _ | ⟨⟨pw, ks, n, vd, ss, k⟩, op, m⟩ | _ | ⟨⟨pw, ks, n, vd, ss, k⟩, m, t, a⟩ |
      ⟨⟨pw, ks, n, vd, ss, k⟩, m, src⟩ <;> try cases hr
    · obtain ⟨a, b, p⟩ := hd wf.1
      rcases wf.2.2 with ⟨q, hq, e⟩ | ⟨rfl, -⟩
      swap; · exact h.last O pw ks n vd ss k m x w _ a b
      obtain ⟨rfl, em⟩ := Prod.mk.inj e
      have t : (toldMsg q).2.length ≤ 2 → Two m (size (ofMsg m)) := fun y => two_of (em ▸ y)
      rcases q with (g | _ | _ | _ | _ | (⟨_, r⟩ | _) | _ | _) | _
      · have := fits_srv (cx := cx) O ⟨pw, ks, n, vd, ss, k⟩ (dec_srv hq).2 m x w
        rwa [show (nums.light, 0, 0) = nums.first (srvMsg g).1 from
          (if_pos (.inl ((dec_srv hq).2.trans (by norm_num)))).symm] at this
      · exact h.last O pw ks n vd ss k m x w _ a b
      · cases pw
        exacts [h.none12 O none ks n vd ss k m x w _ a b, h.pw12 O none ks n vd ss k m x w _ a b _ (t le_rfl) (p _ rfl)]
      · cases pw
        exacts [h.none13 O none ks n vd ss k m x w _ a b, h.pw13 O none ks n vd ss k m x w _ a b _ (t le_rfl) (p _ rfl)]
      · cases pw
        exacts [h.none14 O none ks n vd ss k m x w _ a b, h.pw14 O none ks n vd ss k m x w _ a b _ (t le_rfl) (p _ rfl)]
      · exact h.load O pw ks n vd ss k m x w _ a b (t (by cases r <;> simp [toldMsg]))
      · exact h.short O pw ks n vd ss k m x w _ a b (t le_rfl)
      · cases pw
        exacts [h.prep0 O none ks n vd ss k m x w _ a b (t le_rfl),
          h.prep1 O none ks n vd ss k m x w _ a b _ (t le_rfl) (p _ rfl)]
      · exact h.pick O pw ks n vd ss k m x w _ a b (t le_rfl)
      · exact h.set O pw ks n vd ss k m x w _ a b (t (by simp [toldMsg]))
    · obtain ⟨w1, -, ⟨i, g, e, li, -⟩, -, y, -, pt, lt⟩ := wf
      obtain ⟨a', b, -⟩ := hd w1
      refine h.trying O pw ks n vd ss k m x w _ a' b t a ⟨by simp [e], fun v hv => ?_⟩ pt
      simp only [ofMsg, e, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, bytesV, List.length_map] at lt
      simp only [e, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      exacts [(show v.val.length = 16 from li).trans_le (by norm_num), lt]
    · obtain ⟨w1, ⟨i, g, e, -⟩, y, -, ps⟩ := wf
      obtain ⟨a', b, -⟩ := hd w1
      exact h.picked O pw ks n vd ss k m x w _ a' b src (two_of (by simp [ofMsg, e])) ps

end Sylvanite.Impl.Victim
