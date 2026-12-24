import Refine.Flat.Proof.Game.One
import Refine.Flat.Proof.Witness.Bytes
import Refine.Flat.Statement.OnDemand
/-! # Draws on demand, and the parser -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Iop (Word)
open Aggregate.Reader (wordsOf cut Nw)
open Aggregate.Flat (form error)

theorem via_up {Q C V α : Type} {R : Q → Type} (H : C → V) (p : Prog Q R α) :
    (p.via fun c => (call (Sum.inl c) : Prog (Q ⊕ C) (Two R fun _ => V) _)).via (withHash H) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask c k ih => exact congrArg (Prog.ask c) (funext ih)
theorem aside_same {Q C V α : Type} {R : Q → Type} [Fintype C] [Fintype V] [Nonempty V] (i : Fintype (C → V))
    (k : Nonempty (C → V)) (p : Prog (Q ⊕ C) (Two R fun _ => V) α) :
    (aside (fun _ => unif V) p).Same (sample (@unif _ i k) >>= fun G => p.via (withHash G)) := by
  rw [unif_eq i Pi.instFintype k Pi.instNonempty]
  refine .trans ?_ ((ahead_then p (fun a _ => pure a) fun _ => none).trans (.right _ fun G => .of_eq (bind_pure _)))
  exact .right _ fun r => (Prog.Same.sample_const _ _).symm

theorem drawn : Drawn := by
  intro Γ Place _ D F U Play read _ _ In Q R Φ party ask A pk
  rw [relayed_eq]
  refine ((aside_same (inferInstance : Fintype Sha) inferInstance _).map read).trans (.of_eq ?_)
  refine congrArg (Prog.draw _) (funext fun r => ?_)
  show read <$> Prog.via (withHash r) (Prog.via _ (A pk)) = read <$> Prog.via _ (A pk)
  refine congrArg _ ?_
  rw [via_via]
  refine congrArg (fun h => Prog.via h (A pk)) (funext fun c => ?_)
  rcases c with c | x
  · exact via_up r _
  · show Prog.via _ ((Φ.source x).elim _ _) = (Φ.source x).elim _ _
    cases Φ.source x with
    | none => rfl
    | some z => exact (via_map _ _ _).trans (congrArg _ (via_up r _))

theorem number_le {n x : ℕ} (h : x < 256 ^ n) : number (le n x) = x := (ofLe_le n x).trans (Nat.mod_eq_of_lt h)
theorem cut_val (l : Iop.CompileOuter.Words Nw) : cut l.1 = l := Subtype.ext (List.take_of_length_le l.2)
theorem parts {P : Bytes} (hP : P.length = 64) (k : Fin 8 → Word) {H : Bytes} (hH : H.length = 8) (B : Bytes) :
    let b := P ++ bytesOf (List.ofFn k) ++ H ++ B
    (fun i : Fin 8 => (wordsOf ((b.drop 64).take 64)).getD i 0) = k ∧ (b.drop 128).take 8 = H ∧ b.drop 136 = B ∧
      b.length = 136 + B.length := by
  have hk : (bytesOf (List.ofFn k)).length = 64 := by simp
  refine ⟨funext fun i => ?_, ?_, List.drop_left' (by simp [hP, hH]), by simp [hP, hH]; omega⟩
  · rw [List.append_assoc, List.append_assoc, List.drop_left' hP, List.take_left' hk, Witness.wordsOf_bytesOf]
    fin_cases i <;> rfl
  · rw [List.append_assoc, List.drop_left' (by simp [hP]), List.take_left' hH]

theorem mem_readings {c : In} {j : ℕ} (h : 8 * j < cells.width c) : (c, j) ∈ readings (cells.frame c j) := by
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | ⟨_ | nm, l⟩ | ⟨cls, i, cv, m⟩⟩
  · exact absurd h (Nat.not_lt_zero _)
  · exact absurd h (Nat.not_lt_zero _)
  · obtain rfl : j = 0 := by have : 8 * j < 8 := h; omega
    obtain ⟨-, -, e, -⟩ := parts (P := pad "aggregate/flat-name") (by decide) 0 (le_length 8 l.1.length) (bytesOf l.1)
    have f : cells.frame (none, .keys (none, l)) 0 =
      pad "aggregate/flat-name" ++ bytesOf (List.ofFn (0 : Fin 8 → Word)) ++ le 8 l.1.length ++ bytesOf l.1 := rfl
    simp only [f, readings, e, Witness.wordsOf_bytesOf, cut_val, List.mem_cons, true_or]
  · obtain rfl : j = 0 := by have : 8 * j < 8 := h; omega
    obtain ⟨e0, -, e, -⟩ := parts (P := pad "aggregate/flat-keys") (by decide) nm (le_length 8 l.1.length) (bytesOf l.1)
    have f : cells.frame (none, .keys (some nm, l)) 0 =
      pad "aggregate/flat-keys" ++ bytesOf (List.ofFn nm) ++ le 8 l.1.length ++ bytesOf l.1 := rfl
    simp only [f, readings, e0, e, Witness.wordsOf_bytesOf, cut_val, List.mem_cons, true_or, or_true]
  · have w : 8 * j < if i = 0 ∧ cv = 0 then 8 else 0 := h
    split_ifs at w with c
    · obtain ⟨rfl, rfl⟩ := c
      obtain rfl : j = 0 := by omega
      obtain ⟨-, e1, e, -⟩ := parts pad_key 0 (H := le 4 m.1.length ++ [0, 0, cls, 0]) (by simp) (bytesOf m.1)
      have f : cells.frame (none, .round cls 0 0 m) 0 =
        pad "aggregate/outer-key" ++ bytesOf (List.ofFn (0 : Fin 8 → Word)) ++ (le 4 m.1.length ++ [0, 0, cls, 0]) ++ bytesOf m.1 := by
        simp only [← List.append_assoc]; rfl
      have g : (le 4 m.1.length ++ [0, 0, cls, 0]).getD 6 0 = cls := rfl
      simp only [f, readings, e1, e, g, Witness.wordsOf_bytesOf, cut_val, List.mem_cons, true_or, or_true]
    · omega
  · have w : 8 * j < if row.1.length < 2 ^ 16 then 8 else 0 := h
    obtain rfl : j = 0 := by split_ifs at w <;> omega
    obtain ⟨e0, e1, e, -⟩ := parts pad_tree k (H := le 4 x ++ ([0, t] ++ le 2 row.1.length)) (by simp) (bytesOf row.1)
    have f : cells.frame (some k, .leaf t x row) 0 =
      pad "aggregate/outer-tree" ++ bytesOf (List.ofFn k) ++ (le 4 x ++ ([0, t] ++ le 2 row.1.length)) ++ bytesOf row.1 := by
      simp only [← List.append_assoc]; rfl
    have g : (le 4 x ++ ([0, t] ++ le 2 row.1.length)).getD 5 0 = t := rfl
    have g' : Fin.ofNat (2 ^ 32) (number ((le 4 x ++ ([0, t] ++ le 2 row.1.length)).take 4)) = x := by
      rw [List.take_left' (le_length _ _), number_le (x.isLt.trans_eq (by norm_num))]
      exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
    simp only [f, readings, e0, e1, e, g, g', Witness.wordsOf_bytesOf, cut_val, List.mem_cons, true_or, or_true]
  · have w : 8 * j < if p.height = 0 then 0 else 8 := h
    obtain rfl : j = 0 := by split_ifs at w <;> omega
    obtain ⟨e0, e1, e, -⟩ := parts pad_tree k (H := le 4 p.index ++ [p.height, p.tree, 8, 0]) (by simp)
      (bytesOf (List.ofFn l ++ List.ofFn r))
    have f : cells.frame (some k, .node p l r) 0 = pad "aggregate/outer-tree" ++ bytesOf (List.ofFn k) ++
        (le 4 p.index ++ [p.height, p.tree, 8, 0]) ++ bytesOf (List.ofFn l ++ List.ofFn r) := by
      simp only [← List.append_assoc]; rfl
    have g : (le 4 p.index ++ [p.height, p.tree, 8, 0]).getD 5 0 = p.tree := rfl
    have g₁ : (le 4 p.index ++ [p.height, p.tree, 8, 0]).getD 4 0 = p.height := rfl
    have g' : Fin.ofNat (2 ^ 32) (number ((le 4 p.index ++ [p.height, p.tree, 8, 0]).take 4)) = p.index := by
      rw [List.take_left' (le_length _ _), number_le (p.index.isLt.trans_eq (by norm_num))]
      exact Fin.ext (Nat.mod_eq_of_lt p.index.isLt)
    have a : (fun i : Fin 4 => (List.ofFn l ++ List.ofFn r).getD i 0) = l := funext fun i => by fin_cases i <;> rfl
    have a' : (fun i : Fin 4 => (List.ofFn l ++ List.ofFn r).getD (4 + i) 0) = r := funext fun i => by fin_cases i <;> rfl
    simp only [f, readings, e0, e1, e, g, g₁, g', a, a', Witness.wordsOf_bytesOf, List.mem_cons, true_or, or_true]
  · exact absurd h (Nat.not_lt_zero _)
  · exact absurd h (Nat.not_lt_zero _)
  · have w : 8 * j < 110 := h
    have lm := words_lt m
    let body := List.ofFn cv ++ List.replicate (zeros m.1.length) 0 ++ m.1
    obtain ⟨e0, e1, e, e2⟩ := parts pad_round k (H := le 4 m.1.length ++ (le 2 i ++ [cls, 0])) (by simp) (bytesOf body ++ le 4 j)
    have f : cells.frame (some k, .round cls i cv m) j = pad "aggregate/outer-round" ++ bytesOf (List.ofFn k) ++
        (le 4 m.1.length ++ (le 2 i ++ [cls, 0])) ++ (bytesOf body ++ le 4 j) := by
      simp only [← List.append_assoc]; rfl
    have g : (le 4 m.1.length ++ (le 2 i ++ [cls, 0])).getD 6 0 = cls := rfl
    have g₁ : number ((le 4 m.1.length ++ (le 2 i ++ [cls, 0])).take 4) = m.1.length := by
      rw [List.take_left' (le_length _ _), number_le (by omega)]
    have g' : Fin.ofNat (2 ^ 16) (number (((le 4 m.1.length ++ (le 2 i ++ [cls, 0])).drop 4).take 2)) = i := by
      rw [List.drop_left' (le_length _ _), List.take_left' (le_length _ _), number_le (i.isLt.trans_eq (by norm_num))]
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have r : (bytesOf body ++ le 4 j).take (136 + (bytesOf body ++ le 4 j).length - 140) = bytesOf body :=
      List.take_left' (by rw [List.length_append, le_length]; omega)
    have a : (fun i : Fin 8 => body.getD i 0) = cv := funext fun i => by fin_cases i <;> rfl
    have a' : body.drop (8 + zeros m.1.length) = m.1 :=
      List.drop_left' (by rw [List.length_append, List.length_ofFn, List.length_replicate])
    have last : number ((pad "aggregate/outer-round" ++ bytesOf (List.ofFn k) ++ (le 4 m.1.length ++ (le 2 i ++ [cls, 0])) ++
        (bytesOf body ++ le 4 j)).drop (136 + (bytesOf body ++ le 4 j).length - 4)) = j := by
      rw [← List.append_assoc, List.drop_left' (by simp [pad_round]; omega), number_le (by omega)]
    simp only [f, readings, e0, e1, e, e2, g, g₁, g', r, a, a', last, Witness.wordsOf_bytesOf, cut_val, List.mem_cons, true_or,
      or_true]

theorem cells_length (c : In) (j : ℕ) : (cells.frame c j).length ≤ 2 ^ 31 := by
  have keys (s : String) (hs : (pad s).length = 64) (k : Fin 8 → Word) (l : Iop.CompileOuter.Words Nw) :
      (begun s k ++ le 8 l.1.length ++ bytesOf l.1).length ≤ 2 ^ 31 := by
    have := words_lt l
    simp only [begun_eq, List.length_append, bytesOf_length, le_length, List.length_ofFn, hs]
    omega
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | ⟨_ | nm, l⟩ | ⟨cls, i, cv, m⟩⟩
  · exact frame_length (none, .leaf t x row) j
  · exact frame_length (none, .node p l r) j
  · exact keys "aggregate/flat-name" (by decide) 0 l
  · exact keys "aggregate/flat-keys" (by decide) nm l
  · exact frame_length (none, .round cls i cv m) j
  · exact frame_length (some k, .leaf t x row) j
  · exact frame_length (some k, .node p l r) j
  · exact frame_length (some k, .keys l) j
  · exact frame_length (some k, .keys l) j
  · exact frame_length (some k, .round cls i cv m) j

theorem parses : Parses := funext fun x => by
  have inj := cells_inj.left
  unfold parse Framing.source
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = z at h1 h2
    have m := mem_readings h1
    rw [← bytes_slice (cells_length z.1 z.2), h2] at m
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun z : In × ℕ => decide (8 * z.2 < cells.width z.1 ∧ slice (cells.frame z.1 z.2) = x))).2 ⟨z, m, decide_eq_true ⟨h1, h2⟩⟩)
    have := List.find?_some hy
    replace := of_decide_eq_true this
    rw [hy, inj y z this.1 h1 (this.2.trans h2.symm)]
  · rename_i h
    exact List.find?_eq_none.2 fun z _ hz => h ⟨z, by simpa using hz⟩

section
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
theorem advantage_same {A B : F.Adversary U} (h : ∀ pk T s, (A pk T s).Same (B pk T s)) :
    advantage A.machine = advantage B.machine := by
  refine Prog.Same.pr (.right _ fun keys => .right _ fun T => .right _ fun s => .left (.left (.serve ?_ _ _) _) _) _
  exact .left (.serve (h _ T s) _ _) _
theorem machine_signs {A : F.Adversary U} {s : ℕ} {o : F.Call U ⊕ F.proof.In → Bool} (ho : ∀ u m, o (.inl (.sign u m)) = true)
    (c : ∀ pk T s₀, (A pk T s₀).Calls o s) (pk T s₀) :
    (A.machine pk T s₀).Calls (· matches .sign ..) s := by
  have k (c log) : (keeps (fun _ : F.proof.In => unif F.proof.Out) (.inr c) log :
      Prog (F.Call U) Call.Answer _).Calls (· matches .sign ..) 0 := by
    unfold keeps
    dsimp only
    split
    · trivial
    · exact fun _ => trivial
  refine Aggregate.calls_bind (b := 0) (calls_serve (fun x log => ?_) (c pk T s₀) _) fun r =>
    Aggregate.calls_bind (a := 0) (b := 0) ?_ fun _ => trivial
  · rcases x with x | x
    · cases x
      · exact ⟨by rw [ho], fun _ => trivial⟩
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact calls_mono (k x log) (Nat.zero_le _)
  · generalize F.proof.verify _ _ = q
    generalize r.2 = log
    induction q generalizing log with
    | ret a => trivial
    | draw l q ih => exact fun a => ih a log
    | ask x q ih => exact Aggregate.calls_bind (a := 0) (b := 0) (k x log) fun a => ih a.1 a.2

variable {Play In Q : Type} {R : Q → Type} [Fintype Block] {read : Play → F.Sub × F.proof.Pf} {Φ : Framing In} {find}
  {party : (c : F.Call U) → Prog Q R c.Answer} {ask : In → Prog Q R (ℕ → Word)}
theorem calls_up {C V α : Type} {m : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls m n) :
    (p.via fun c => (call (Sum.inl c) : Prog (Q ⊕ C) (Two R fun _ => V) _)).Calls (Sum.elim m fun _ => false) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun a => ih a (h a)
  | ask c k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
theorem onDemand_calls {m : Q → Bool} {o : F.Call U ⊕ Slice U8 → Bool} (hp : ∀ c, (party c).Calls m (o (.inl c)).toNat)
    (ha : ∀ z x, (ask z).Calls m (o (.inr x)).toNat) {A : OnBytes F U Play} {pk n} (h : (A pk).Calls o n) :
    (onDemand read Φ find party ask A pk).Calls m n := by
  refine Prog.Calls.map (Prog.Calls.map (calls_serve (o := Sum.elim m fun _ => false) (fun c T => ?_) ?_ _))
  · rcases c with c | x
    · exact ⟨le_rfl, fun _ => trivial⟩
    · unfold keeps
      dsimp only
      split
      · trivial
      · exact fun _ => trivial
  · generalize A pk = p at h
    induction p generalizing n with
    | ret a => trivial
    | draw l k ih => exact fun a => ih a (h a)
    | ask c k ih =>
      rcases c with c | x
      · exact calls_bind (calls_up (hp c)) h.1 fun a => ih a (h.2 a)
      · refine calls_bind (a := (o (.inr x)).toNat) ⟨Nat.zero_le _, fun d => ?_⟩ h.1 fun a => ih a (h.2 a)
        show Prog.Calls _ ((find x).elim _ _) _
        cases find x with
        | none => trivial
        | some z => exact (calls_up (ha z.1 x)).map
end

section
variable [Fintype (Slice U8)] [Fintype Block] {b : Fips204.Bound} {U : ℕ} (A : OnBytes (form b) U Play)
theorem lazily_same (pk T s) : (lazily A pk T s).Same (plainly A pk T s) := by
  unfold lazily plainly
  rw [parses]
  exact drawn _ _ _ (form b) U Play Play.plain In _ _ cells _ _ A pk
theorem lazily_hashes {n : ℕ} (h : ∀ pk, (A pk).Calls (·.isRight) n) : Hashes (lazily A) n := fun pk _ _ =>
  onDemand_calls (o := (·.isRight)) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) (h pk)
theorem lazily_signs {s : ℕ} (h : ∀ pk, (A pk).Calls (· matches .inl (.sign ..)) s) (pk T s₀) :
    (lazily A pk T s₀).Calls (· matches .inl (.sign ..)) s :=
  onDemand_calls (o := (· matches .inl (.sign ..))) (fun c => by cases c <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) (h pk)
theorem lazily_counts {s : ℕ} (h : ∀ pk, (A pk).Calls (· matches .inl (.sign ..)) s) (u : Fin U) (pk) :
    (forger (lazily A).machine (fun _ => ()) (· = u) u pk).Calls (·.isRight) s := by
  have m := machine_signs (A := lazily A) (fun _ _ => rfl) (lazily_signs A h)
  generalize (lazily A).machine = M at m ⊢
  exact (Aggregate.counts _ Unit _ (form b) U M (fun _ => ()) (· = u) s).1 m u pk
theorem plainly_le (holds : Holds) (listed : Listed) (verifies : Verifies) :
    onBytes (code false) id A ≤ advantage (plainly A).machine := by
  let i : Fintype In := inferInstance
  let _ : Fintype (form b).proof.In := i
  exact bytes_le (F := form b) cells (fun _ c => padded <$> call (Sum.inr c)) (fun G _ c => padded (G c))
    (fun _ _ _ => rfl) (unif_plain cells_inj cells_width _ _ _) (fun G t r => sound_plain holds listed verifies
      (Framing.frames_both (Framing.frames_patch cells_inj.left _ r)) t) A (plainly A) fun _ _ _ => rfl
end

theorem boundOnDemand_of (holds : Holds) (listed : Listed) (verifies : Verifies) : BoundOnDemand := by
  intro b U n _ _ A hA
  refine ⟨(plainly_le A holds listed verifies).trans ?_, fun s hs => lazily_counts A hs⟩
  rw [← advantage_same (A := lazily A) (B := plainly A) (lazily_same A)]
  exact Aggregate.Flat.bound b U (lazily A) n (lazily_hashes A hA)

end Refine.Flat
