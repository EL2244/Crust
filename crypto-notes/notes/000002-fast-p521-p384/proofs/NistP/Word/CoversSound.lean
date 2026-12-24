import NistP.Word.Covers
import NistP.Word.NormSound
/-! # Soundness of `covers` -/
namespace NistP.Word
open Isa Isa.Sym

def Met (F : Calls) : Option Nat → List W → Prop
  | none, xs => xs.getD 0 0 ≠ 0
  | some f, xs => F.pre f xs

/-- The assumption holds of some words that it describes. -/
def Tracks (F : Calls) (σ : Nat → W) (m : Need SV) : Prop := ∃ xs, m.2.length = xs.length ∧ Vals σ m.2 xs ∧ Met F m.1 xs

/-- The assumption holds of all words that it describes. -/
def Forces (F : Calls) (σ : Nat → W) (m : Need SV) : Prop := ∀ xs, m.2.length = xs.length → Vals σ m.2 xs → Met F m.1 xs

def CallGood (F : Calls) (call : CallN) : Prop :=
  ∀ f args k b n, b.le (call f args k b n).2.1 ∧
    ∀ σ xs, (call f args k b n).2.1.Holds (total F) σ → args.length = xs.length → Vals σ args xs →
      (∀ j v, j < k → (call f args k b n).1[j]? = some v → v.Is (cxOf σ) ((F.fn f xs).getD j 0)) ∧
      (F.pre f xs → ∀ m ∈ (call f args k b n).2.2, m ∈ n ∨ Tracks F σ m)

theorem keepN_good (F : Calls) : CallGood F keepN := fun f args k b n => by
  obtain ⟨l, s⟩ := keepCall_ok (total F) f args k b
  refine ⟨l, fun σ xs hb hl hv => ⟨s σ xs hb hl hv, fun p m hm => ?_⟩⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact .inr ⟨xs, hl, hv, p⟩
  · exact .inl hm

theorem vals_one {σ τ} {e : SEnv} (h : e.Rel σ τ) (a : Atom) : Vals σ [e.atom a] [a.eval τ] := Vals.map h [a]

theorem needStmt_sound {F call} (hc : CallGood F call) (s : Stmt) (i : Nat) (e : SEnv) (b : Bld) (n : List (Need SV)) :
    b.le (needStmt call s i e b n).2.1 ∧ ∀ σ τ, (needStmt call s i e b n).2.1.Holds (total F) σ → e.Rel σ τ → s.Sat (total F) τ i →
      (needStmt call s i e b n).1.Rel σ τ ∧ (s.Ok F τ → ∀ m ∈ (needStmt call s i e b n).2.2, m ∈ n ∨ Tracks F σ m) := by
  have plain := symStmt_sound (kb := false) (keepCall_ok (total F)) s i e b
  cases s with
  | app f args k =>
    obtain ⟨l1, s1⟩ := hc f (args.map e.atom) k b n
    refine ⟨l1, fun σ τ hb he hs => ?_⟩
    obtain ⟨a, p⟩ := s1 σ _ hb (by simp) (Vals.map he args)
    refine ⟨SEnv.Rel.setAll _ _ _ _ he fun j v hj hv => ?_, p⟩
    rw [hs j hj]
    exact a j v hj hv
  | assert a =>
    refine ⟨b.le_refl, fun σ τ _ he _ => ⟨he, fun p m hm => ?_⟩⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inr ⟨[a.eval τ], rfl, vals_one he a, p⟩
    · exact .inl hm
  | op o x y z => exact ⟨plain.1, fun σ τ hb he hs => ⟨plain.2 σ τ hb he hs, fun _ _ hm => .inl hm⟩⟩
  | cat l => exact ⟨plain.1, fun σ τ hb he hs => ⟨plain.2 σ τ hb he hs, fun _ _ hm => .inl hm⟩⟩
  | sel x alts => exact ⟨plain.1, fun σ τ hb he hs => ⟨plain.2 σ τ hb he hs, fun _ _ hm => .inl hm⟩⟩

theorem needBody_sound {F call} (hc : CallGood F call) : ∀ (l : List Stmt) (i : Nat) (e : SEnv) (b : Bld) (n : List (Need SV)),
    b.le (needBody call l i e b n).2.1 ∧ ∀ σ τ, (needBody call l i e b n).2.1.Holds (total F) σ → e.Rel σ τ → Sat (total F) τ i l →
      (needBody call l i e b n).1.Rel σ τ ∧ (Ok F τ l → ∀ m ∈ (needBody call l i e b n).2.2, m ∈ n ∨ Tracks F σ m)
  | [], _, _, b, _ => ⟨b.le_refl, fun _ _ _ he _ => ⟨he, fun _ _ hm => .inl hm⟩⟩
  | s :: r, i, e, b, n => by
    simp only [needBody]
    obtain ⟨l0, s0⟩ := needStmt_sound hc s i e b n
    obtain ⟨l1, s1⟩ := needBody_sound hc r (i + s.width) (needStmt call s i e b n).1 (needStmt call s i e b n).2.1
      (needStmt call s i e b n).2.2
    refine ⟨Bld.le_trans l0 l1, fun σ τ hb he hs => ?_⟩
    obtain ⟨a0, p0⟩ := s0 σ τ (hb.mono l1) he hs.1
    obtain ⟨a1, p1⟩ := s1 σ τ hb a0 hs.2
    refine ⟨a1, fun ok m hm => ?_⟩
    rcases p1 (fun t ht => ok t (List.mem_cons_of_mem _ ht)) m hm with h | h
    · exact p0 (ok s (List.mem_cons_self ..)) m h
    · exact .inr h

theorem start_rel {F : Calls} {σ xs} (g : Fn) {args : List SV} (hv : Vals σ args xs) :
    (SEnv.setAll .nil 0 g.nIn args).Rel σ (g.nodes F.fn xs) := by
  refine SEnv.Rel.setAll _ _ _ _ (fun i v h => by simp at h) fun j v hj h => ?_
  rw [Nat.zero_add, g.nodes_in F xs j hj]
  exact hv j v h

theorem needFn_sound {F call} (hc : CallGood F call) (g : Fn) (args : List SV) (b : Bld) (n : List (Need SV)) :
    b.le (needFn call g args b n).2.1 ∧ ∀ σ xs, (needFn call g args b n).2.1.Holds (total F) σ → Vals σ args xs →
      Vals σ (needFn call g args b n).1 (g.eval F xs) ∧ (g.Pre F xs → ∀ m ∈ (needFn call g args b n).2.2, m ∈ n ∨ Tracks F σ m) := by
  unfold needFn
  cases w : wfBody g.nIn g.body
  · exact ⟨b.le_refl, fun _ _ _ _ => ⟨fun j v h => by simp at h, fun _ _ hm => .inl hm⟩⟩
  obtain ⟨l1, s1⟩ := needBody_sound hc g.body g.nIn (SEnv.setAll .nil 0 g.nIn args) b n
  refine ⟨l1, fun σ xs hb hv => ?_⟩
  obtain ⟨a, p⟩ := s1 σ _ hb (start_rel (F := F) g hv) (g.nodes_sat (total F) xs w)
  exact ⟨Vals.map a g.outs, p⟩

/-- The functions of the trie are what `F` calls, and they assume no more than `F` says. -/
def InlinesPre (F : Calls) (t : Trie Fn) : Prop :=
  ∀ i g, t.get i = some g → (∀ x, F.fn i x = g.eval F x) ∧ ∀ x, F.pre i x → g.Pre F x

theorem InlinesPre.nil (F : Calls) : InlinesPre F .nil := fun _ _ h => by simp at h

theorem InlinesPre.set {F t i g} (h : InlinesPre F t) (hg : (∀ x, F.fn i x = g.eval F x) ∧ ∀ x, F.pre i x → g.Pre F x) :
    InlinesPre F (t.set i g) := fun j f e => by
  rw [Trie.get_set] at e
  split at e
  · cases e; subst j; exact hg
  · exact h j f e

theorem callN_good {F t} (h : InlinesPre F t) : ∀ d, CallGood F (callN t d)
  | 0 => keepN_good F
  | d + 1 => fun f args k b n => by
    simp only [callN]
    split
    · rename_i g hg
      obtain ⟨l1, s1⟩ := needFn_sound (callN_good h d) g args b n
      refine ⟨l1, fun σ xs hb _ hv => ?_⟩
      obtain ⟨a, p⟩ := s1 σ xs hb hv
      exact ⟨fun j v _ hj => by rw [(h f g hg).1]; exact a j v hj, fun q => p ((h f g hg).2 xs q)⟩
    · exact keepN_good F f args k b n

theorem needBody_keeps : ∀ (l : List Stmt) (i : Nat) (e : SEnv) (b : Bld) (n : List (Need SV)),
    ∀ m ∈ n, m ∈ (needBody keepN l i e b n).2.2
  | [], _, _, _, _, _, hm => hm
  | s :: r, i, e, b, n, m, hm => by
    simp only [needBody]
    refine needBody_keeps r _ _ _ _ m ?_
    cases s <;> first | exact hm | exact List.mem_cons_of_mem _ hm

theorem needBody_forces {F : Calls} : ∀ (l : List Stmt) (i : Nat) (e : SEnv) (b : Bld) (n : List (Need SV)) (σ τ : Nat → W),
    (needBody keepN l i e b n).2.1.Holds (total F) σ → e.Rel σ τ → Sat (total F) τ i l →
      (∀ m ∈ (needBody keepN l i e b n).2.2, Forces F σ m) → Ok F τ l
  | [], _, _, _, _, _, _, _, _, _, _ => fun _ h => nomatch h
  | s :: r, i, e, b, n, σ, τ, hb, he, hs, hf => by
    simp only [needBody] at hb hf
    have l1 := (needBody_sound (keepN_good F) r (i + s.width) (needStmt keepN s i e b n).1 (needStmt keepN s i e b n).2.1
      (needStmt keepN s i e b n).2.2).1
    have a0 := ((needStmt_sound (keepN_good F) s i e b n).2 σ τ (hb.mono l1) he hs.1).1
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · have k := fun m hm => hf m (needBody_keeps r (i + t.width) (needStmt keepN t i e b n).1 (needStmt keepN t i e b n).2.1 _ m hm)
      cases t with
      | app f args c => exact k (some f, args.map e.atom) (List.mem_cons_self ..) _ (by simp) (Vals.map he args)
      | assert a => exact k (none, [e.atom a]) (List.mem_cons_self ..) [a.eval τ] rfl (vals_one he a)
      | _ => trivial
    · exact needBody_forces r _ _ _ _ σ τ hb a0 hs.2 hf t ht

/-- The nodes of `y` have the values that `m` describes. -/
def Names (σ : Nat → W) (m : Need SV) (y : Need Atom) : Prop :=
  y.1 = m.1 ∧ ∀ xs, m.2.length = xs.length → Vals σ m.2 xs → y.2.map (·.eval σ) = xs

theorem needAtoms_sound {F : Calls} {lax} : ∀ (l : List (Need SV)) (b : Bld) (acc : List (Need Atom)) {out b'},
    needAtoms lax l b acc = some (out, b') → b.le b' ∧ ∀ σ, b'.Holds F σ →
      (∀ y ∈ out, y ∈ acc ∨ ∃ m ∈ l, Names σ m y) ∧ (∀ y ∈ acc, y ∈ out) ∧ (lax = false → ∀ m ∈ l, ∃ y ∈ out, Names σ m y)
  | [], b, acc, _, _, h => by
    cases h
    exact ⟨b.le_refl, fun _ _ => ⟨fun _ h => .inl h, fun _ h => h, fun _ _ h => nomatch h⟩⟩
  | x :: r, b, acc, out, b', h => by
    simp only [needAtoms] at h
    split at h
    · rename_i a b1 e
      obtain ⟨l1, s1⟩ := needAtoms_sound (F := F) r b1 _ h
      refine ⟨Bld.le_trans (toAtoms_sound e).1 l1, fun σ hb => ?_⟩
      obtain ⟨p, q, t⟩ := s1 σ hb
      have nm : Names σ x (x.1, a) := ⟨rfl, fun xs hl hv => toAtoms_vals e (hb.mono l1) hl hv⟩
      refine ⟨fun y hy => ?_, fun y hy => q y (List.mem_cons_of_mem _ hy), fun z m hm => ?_⟩
      · rcases p y hy with h1 | ⟨m, hm, h1⟩
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inr ⟨x, List.mem_cons_self .., nm⟩
          · exact .inl h1
        · exact .inr ⟨m, List.mem_cons_of_mem _ hm, h1⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨_, q _ (List.mem_cons_self ..), nm⟩
        · exact t z m hm
    · cases lax
      · cases h
      obtain ⟨l1, s1⟩ := needAtoms_sound (F := F) r b acc h
      refine ⟨l1, fun σ hb => ?_⟩
      obtain ⟨p, q, -⟩ := s1 σ hb
      exact ⟨fun y hy => (p y hy).imp id fun ⟨m, hm, h1⟩ => ⟨m, List.mem_cons_of_mem _ hm, h1⟩, q, nofun⟩

theorem needIndex_mem {S : Need Atom → Prop} : ∀ (l : List (Need Atom)) (t : Trie (List (Need Atom))), (∀ x ∈ l, S x) →
    (∀ k u, t.get k = some u → ∀ x ∈ u, S x) → ∀ k u, (needIndex l t).get k = some u → ∀ x ∈ u, S x
  | [], _, _, ht => ht
  | y :: r, t, hl, ht => by
    simp only [needIndex]
    refine needIndex_mem r _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    cases needIn t y
    · intro k u e x hx
      rw [Bool.cond_false, Trie.get_set] at e
      split at e
      · cases e
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hl _ (List.mem_cons_self ..)
        · cases c : t.get (needKey y) with
          | none => simp [c] at hx
          | some w => exact ht _ w c x (by simpa [c] using hx)
      · exact ht k u e x hx
    · exact ht

theorem needMet_sound {F : Calls} {σ} {old : List (Need Atom)} (ho : ∀ y ∈ old, Met F y.1 (y.2.map (·.eval σ))) {y : Need Atom}
    (h : needMet (needIndex old .nil) y = true) : Met F y.1 (y.2.map (·.eval σ)) := by
  unfold needMet at h
  split at h
  · rename_i v
    intro e
    have : v = 0 := by simpa [Atom.eval] using e
    subst this
    simp at h
  · unfold needIn at h
    cases c : (needIndex old .nil).get (needKey y) with
    | none => simp [c] at h
    | some u =>
      exact needIndex_mem (S := fun y => Met F y.1 (y.2.map (·.eval σ))) old .nil ho (fun _ _ e => by simp at e) _ u c y
        (by simpa [c] using h)

theorem pre_idArgs (F : Calls) (g : Fn) (x : List W) : g.Pre F ((idArgs g.nIn).map (·.val x)) ↔ g.Pre F x := by
  have : (List.range g.nIn).map (((idArgs g.nIn).map (·.val x)).getD · 0) = (List.range g.nIn).map (x.getD · 0) := by
    apply List.map_congr_left
    intro i hi
    have hi : i < g.nIn := by simpa using hi
    simp [idArgs, List.getD, hi, Arg.val, catEval_whole, Atom.eval]
  simp only [Fn.Pre, Fn.nodes, this]

theorem coversBy_sound {F t d f g} (ht : InlinesPre F t) (w : wfBody g.nIn g.body = true) (e : coversBy t d f g = true) (x : List W) :
    f.eval F ((idArgs f.nIn).map (·.val x)) = g.eval F ((idArgs f.nIn).map (·.val x)) ∧
      (f.Pre F ((idArgs f.nIn).map (·.val x)) → g.Pre F ((idArgs f.nIn).map (·.val x))) := by
  unfold coversBy at e
  dsimp only at e
  split at e
  · cases e
  rename_i u b1 h1
  split at e
  · cases e
  rename_i v b2 h2
  split at e
  · cases e
  rename_i old b3 h3
  split at e
  · cases e
  rename_i new b h4
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨fin, hn⟩, hu⟩, hv⟩, huv⟩, hm⟩ := e
  obtain ⟨l1, s1⟩ := needFn_sound (callN_good ht d) f ((idArgs f.nIn).map ofSlices) (Bld.init f.nIn) []
  obtain ⟨l2, s2⟩ := needFn_sound (keepN_good F) g ((idArgs f.nIn).map ofSlices)
    (needFn (callN t d) f ((idArgs f.nIn).map ofSlices) (Bld.init f.nIn) []).2.1 []
  obtain ⟨l3, len3, _⟩ := toAtoms_sound h1
  obtain ⟨l4, len4, _⟩ := toAtoms_sound h2
  obtain ⟨l5, s5⟩ := needAtoms_sound (F := total F) _ _ _ h3
  obtain ⟨l6, s6⟩ := needAtoms_sound (F := total F) _ _ _ h4
  have base : b.base = f.nIn := l6.1.trans (l5.1.trans (l4.1.trans (l3.1.trans (l2.1.trans l1.1))))
  have hb := finish_holds (F := F) fin [] x
  rw [base] at hb
  have hx := args_vals (F := F) (body := b.body) (outs := []) hn x
  have k5 := hb.mono l6
  have k4 := k5.mono l5
  have k3 := k4.mono l4
  have k2 := k3.mono l3
  obtain ⟨r1, p1⟩ := s1 _ _ (k2.mono l2) hx
  have a1 := toAtoms_vals h1 k3 (by simp [Fn.eval, ← len3, hu]) r1
  have a2 := toAtoms_vals h2 k4 (by simp [Fn.eval, ← len4, hv]) (s2 _ _ k2 hx).1
  refine ⟨a1.symm.trans (huv ▸ a2), fun pre => ?_⟩
  have ho : ∀ y ∈ old, Met F y.1 (y.2.map (·.eval (Fn.nodes F.fn ⟨f.nIn, b.body, []⟩ x))) := fun y hy => by
    rcases (s5 _ k5).1 y hy with c | ⟨m, hm, nm⟩
    · cases c
    rcases p1 pre m hm with c | ⟨xs, a, c, z⟩
    · cases c
    rw [nm.1, nm.2 xs a c]; exact z
  unfold needFn at k2 s6
  rw [w, Bool.cond_true] at k2 s6
  refine needBody_forces g.body g.nIn _ _ [] _ _ k2 (start_rel (F := F) g hx) (g.nodes_sat (total F) _ w) fun m hm' xs a c => ?_
  obtain ⟨y, hy, nm⟩ := (s6 _ hb).2.2 rfl m hm'
  have := needMet_sound ho (List.all_eq_true.1 hm y hy)
  rwa [nm.1, nm.2 xs a c] at this

/-- STATUS: if the check `covers` accepts two word functions, and the functions that it inlines are those that are called, they are equal on all inputs, and the assumptions of the first
imply those of the second. -/
theorem covers_sound {F t d f g} (ht : InlinesPre F t) (e : covers t d f g = true) (x : List W) :
    f.eval F x = g.eval F x ∧ (f.Pre F x → g.Pre F x) := by
  simp only [covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_eq] at e
  rcases e with rfl | ⟨⟨n, w⟩, e⟩
  · exact ⟨rfl, id⟩
  have := coversBy_sound ht w e x
  rwa [eval_idArgs, pre_idArgs, n, eval_idArgs, pre_idArgs] at this

theorem covers_nIn {t d f g} (e : covers t d f g = true) : f.nIn = g.nIn := by
  simp only [covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_eq] at e
  rcases e with rfl | ⟨⟨n, -⟩, -⟩
  · rfl
  · exact n

end NistP.Word
