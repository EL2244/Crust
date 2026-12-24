import Refine.Flat203.Proof.Model.Run
import Refine.Flat203.Proof.Model.Words
import Refine.Flat203.Proof.Opening
import Aggregate.Flat3.Proof.Play
/-! # The interpreter of checks, word by word

The model ends a round with one call and reads a whole run of draws from it. Here the same checks draw word by word, and
trees are climbed by a function. Both accept the same proofs if each run of draws follows new words. -/
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat
open Aggregate.Iop.CompileOuter (leaf)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Reader (cut)
open Refine.Flat.Soft (Tracks)

variable [F : Frame] (g : Cell Srt → Val) {A B : Type}

/-- The nonce word, if there is one, and a run of draws. -/
def drawn {C : Type} (b : ℕ) (d : Decode C) : Soft St C := words (min b 1) >>= fun _ => via (bare g) d
/-- The rows at the positions xs and their siblings, which must lead to the root. -/
def opened (tree depth width : ℕ) (xs : List ℕ) (root : Dig) : Soft St (List (ℕ × List Word)) := do
  let rows ← hint (xs.length * width)
  let sibs ← hint (siblings depth xs * F.hw)
  Flat.Soft.need (Opens g tree depth width xs rows sibs root)
  pure (rowsAt xs width rows)

/-- A check along its steps. -/
def walkOn (p : Plan) (next : A → (ℕ → Dig) → Soft St B) : Iop F.Row A → List Step → List ℕ → (ℕ → Dig) → Soft St B
  | .done o, _, _, roots => o.elim Soft.fail (next · roots)
  | .read i _ xs k, ss, gs, roots => do
    let rows ← opened g (F.tree i).val (p.depth i) (p.width i) ((univ.image xs).sort (· ≤ ·)) (roots i)
    walkOn p next (k fun h => F.row i ((rows.lookup (xs h)).getD [])) ss gs roots
  | .send M k, .msg (M := M') d :: ss, gs, roots => if h : M' = M then
    via words d >>= fun m => walkOn p next (k (cast h m)) ss gs roots else Soft.fail
  | .commit i M k, .msg (M := M') d :: ss, gs, roots => if h : M' = M then words d.w >>= fun w =>
    walkOn p next (k (cast h (rd d fun i => w.getD i 0))) ss gs (Function.update roots i (digOf w)) else Soft.fail
  | .chal C _ k, .draw (C := C') d :: ss, b :: gs, roots =>
    if h : C' = C then drawn g b d >>= fun c => walkOn p next (k (cast h c)) ss gs roots else Soft.fail
  | _, _, _, _ => Soft.fail

/-- Each run of draws has a word and follows new words. fresh says that new words stand before the steps. -/
def Fine : Bool → List Step → List ℕ → Prop
  | _, [], _ => True
  | fresh, .msg d :: ss, gs => Fine (fresh || decide (1 ≤ d.w)) ss gs
  | _, .draw _ :: _, [] => True
  | fresh, .draw d :: ss, b :: gs => (fresh = true ∨ b ≠ 0) ∧ 1 ≤ d.w ∧ Fine false ss gs
/-- Each read is of positions inside its tree. -/
def Inside {Row S : Type} (p : Plan) : Iop Row S → Prop
  | .done _ => True
  | .send _ k => ∀ m, Inside p (k m)
  | .commit _ _ k => ∀ m, Inside p (k m)
  | .chal _ _ k => ∀ x, Inside p (k x)
  | .read i _ xs k => (∀ h, xs h < 2 ^ p.depth i) ∧ ∀ rows, Inside p (k rows)
omit F in
theorem inside_of_keeps {Row S : Type} {p : Plan} : ∀ {q : Iop Row S} {r c o}, p.Keeps q r c o → Inside p q
  | .done _, _, _, _, _ => trivial
  | .send _ _, _, _, _, h => fun m => inside_of_keeps (h m)
  | .commit _ _ _, _, _, _, h => fun m => inside_of_keeps (h.2.2.2 m)
  | .chal _ _ _, _, _, _, h => fun x => inside_of_keeps (h x)
  | .read _ _ _ _, _, _, _, h => ⟨h.2.2.2.1, fun rows => inside_of_keeps (h.2.2.2.2 rows)⟩

/-- Both states hold one transcript and one rest of the proof. -/
def Like (s : St) (t : Tx) : Prop := s.link = t.link ∧ s.rest = t.rest

theorem tracks_bind {C D : Type} {S S' : St → Tx → Prop} {R : A → B → Prop} {R' : C → D → Prop} {a : Soft St A} {a' : Act B}
    {k : A → Soft St C} {k' : B → Act D} {s : St} {t : Tx} (h : Tracks S R (a s) (on g a' t))
    (hk : ∀ x y s' t', R x y → S s' t' → Tracks S' R' (k x s') (on g (k' y) t')) :
    Tracks S' R' ((a >>= k) s) (on g (a' >>= k') t) := by
  rw [on_bind]
  exact h.bind (k' := fun y t' => on g (k' y) t') hk
theorem tracks_hint (n : ℕ) {s : St} {t : Tx} (h : Like s t) :
    Tracks (fun s' t' => Like s' t' ∧ s'.link = s.link) (fun x y => x = y ∧ x.length = n) (hint n s)
      (on g (Aggregate.Flat3.hint n) t) := by
  show Tracks _ _ _ (if n ≤ t.rest.length then _ else _)
  rw [hint_apply, h.2]
  split
  · exact ⟨_, _, _, rfl, id, ⟨rfl, by simp; omega⟩, ⟨h.1, rfl⟩, rfl⟩
  · exact Tracks.none
theorem tracks_absorb (w : List Word) {s : St} {t : Tx} (h : Like s t) :
    Tracks (fun s' t' => Like s' t' ∧ (w ≠ [] ∨ s.fresh → s'.fresh)) (fun _ _ => True) (absorb w s)
      (on g (Aggregate.Flat3.absorb w) t) := by
  refine ⟨_, _, _, rfl, id, trivial, ⟨by simp only [h.1], h.2⟩, ?_⟩
  rintro (h | h | h)
  · exact .inl (by simp [h])
  · exact .inl (by simp [h])
  · exact .inr h
theorem tracks_words (n : ℕ) {s : St} {t : Tx} (h : Like s t) :
    Tracks (fun s' t' => Like s' t' ∧ (1 ≤ n ∨ s.fresh → s'.fresh)) Eq (words n s) (on g (recv n) t) := by
  refine tracks_bind g (tracks_hint g n h) ?_
  rintro w _ s' t' ⟨rfl, hw⟩ ⟨h', e⟩
  refine tracks_bind g (tracks_absorb g w h') ?_
  rintro _ _ s'' t'' - ⟨h'', f⟩
  refine Tracks.pure rfl ⟨h'', fun o => f (o.imp (fun _ e' => by simp [e'] at hw; omega) fun o => ?_)⟩
  unfold St.fresh at o ⊢
  rwa [e]

theorem bare_open {s : St} (hf : ¬ s.fresh) : ∀ n, bare g n s = if s.read + n ≤ 216 ∨ n = 0 then
    some ((List.range n).map fun i => valAt s.link.val (s.read + i), { s with read := s.read + n }, False) else none
  | 0 => by simp [bare, Flat.Soft.pure_apply]
  | n + 1 => by
    rw [bare, Flat.Soft.bind_apply, bare_open hf n]
    by_cases h : s.read + n ≤ 216 ∨ n = 0
    · rw [if_pos h, Option.bind_some, Flat.Soft.bind_apply, word, if_neg (by exact hf)]
      by_cases h' : s.read + n < 216
      · rw [if_pos h', if_pos (.inl (by omega))]
        simp [Flat.Soft.pure_apply, List.range_succ, Nat.add_assoc]
      · rw [if_neg h', if_neg (by omega)]; rfl
    · rw [if_neg h, if_neg (by omega)]; rfl
theorem bare_fresh {s : St} (hf : s.fresh) {n : ℕ} (h1 : 1 ≤ n) : bare g n s = if n ≤ 208 then
    some ((List.range n).map fun i => valAt (g s.link.next.last) (8 + i),
      { s with link := s.link.closed (g s.link.next.last), read := 8 + n }, False) else none := by
  obtain ⟨n, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [(source_bare g).add, bare_one, bind_assoc, Flat.Soft.bind_apply, word, if_pos hf, Option.bind_some, pure_bind,
    Flat.Soft.bind_apply, bare_open g (by simp [St.fresh, Link.closed])]
  by_cases h : n ≤ 207
  · rw [if_pos (.inl (by show 9 + n ≤ 216; omega)), if_pos (by omega)]
    simp only [Option.bind_some, Flat.Soft.pure_apply, Option.map_some, or_self, Link.closed, Nat.add_comm 1 n,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.singleton_append]
    congr 3
    · exact List.map_congr_left fun i _ => congrArg (valAt _) (by show 9 + i = 8 + (i + 1); omega)
    · congr 1; omega
  · rw [if_neg (by show ¬ (9 + n ≤ 216 ∨ n = 0); omega), if_neg (by omega)]; rfl
theorem tracks_draws {C : Type} (b : ℕ) (d : Decode C) {s : St} {t : Tx} (h : Like s t) (hf : s.fresh ∨ b ≠ 0) (h1 : 1 ≤ d.w) :
    Tracks Like Eq (drawn g b d s) (on g (draws b d) t) := by
  refine tracks_bind g (tracks_words g _ h) ?_
  rintro w _ s' t' rfl ⟨h', f⟩
  have hf' := f (hf.symm.imp (fun _ => by omega) id)
  rw [via, Flat.Soft.bind_apply, bare_fresh g hf' h1]
  show Tracks _ _ _ (ev g (dite _ _ _))
  by_cases hw : d.w ≤ 208
  · rw [if_pos hw, dif_pos hw]
    refine ⟨_, _, _, rfl, by simp, ?_, by rw [h'.1], h'.2⟩
    refine congrArg d.run (funext fun i => ?_)
    have hi : 8 + i.val < 216 := by have := i.2; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some,
      valAt, dif_pos hi, h'.1]
    rfl
  · rw [if_neg hw, dif_neg hw]; exact Tracks.none

/-- The rows and the climb of the model, against the hints and the test on the root. -/
def Climbs : Prop := ∀ (tree : Compile.Tree) (depth width : ℕ) (xs : List ℕ) (root : Dig) (s : St) (t : Tx),
  (∀ x ∈ xs, x < 2 ^ depth) → Like s t →
  Tracks (fun s' t' => Like s' t' ∧ s'.link = s.link) Eq (opened g tree.val depth width xs root s)
    (on g ((xs.mapM fun x => Aggregate.Flat3.hint width >>= fun w => pure (x, w)) >>= fun rows =>
      climb tree depth rows root >>= fun _ => pure rows) t)

theorem tracks_walk (hc : Climbs g) (p : Plan) {next : A → (ℕ → Dig) → Soft St B} {next' : A → (ℕ → Dig) → Act B}
    {S : St → Tx → Prop} (hn : ∀ a r s t, Like s t → Tracks S Eq (next a r s) (on g (next' a r) t)) :
    ∀ (q : Iop F.Row A) ss gs roots fresh s t, Inside p q → Fine fresh ss gs → (fresh = true → s.fresh) → Like s t →
      Tracks S Eq (walkOn g p next q ss gs roots s) (on g (playOn p next' q ss gs roots) t) := by
  intro q
  induction q with
  | done o =>
    intro ss gs roots fresh s t _ _ _ h
    rw [walkOn, playOn]
    cases o
    exacts [Tracks.none, hn _ _ _ _ h]
  | read i n xs k ih =>
    intro ss gs roots fresh s t hi hs hf h
    have e : ∀ (a : Act (List (ℕ × List Word))) (c : List (ℕ × List Word) → Act Unit) (k : List (ℕ × List Word) → Act B),
        on g (a >>= fun r => c r >>= fun _ => k r) t = on g ((a >>= fun r => c r >>= fun _ => pure r) >>= k) t := fun a c k => by
      simp only [on_bind, Option.bind_assoc, on_pure, Option.bind_some]
    rw [walkOn, on_read, e]
    refine tracks_bind g (hc _ _ _ _ _ s t (fun x hx => ?_) h) ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.1 ((mem_sort _).1 hx)
      exact hi.1 j
    · rintro rows _ s' t' rfl ⟨h', e'⟩
      exact ih _ ss gs roots fresh s' t' (hi.2 _) hs (fun o => by have := hf o; unfold St.fresh at this ⊢; rwa [e']) h'
  | send M k ih =>
    intro ss gs roots fresh s t hi hs hf h
    rcases ss with _ | ⟨⟨d⟩ | ⟨d⟩, ss⟩
    · rw [walkOn.eq_def, playOn.eq_def]; exact Tracks.none
    · rename_i M'
      rw [walkOn, playOn]
      by_cases e : M' = M
      · subst e
        rw [dif_pos rfl, dif_pos rfl, via, bind_assoc]
        refine tracks_bind g (tracks_words g _ h) ?_
        rintro w _ s' t' rfl ⟨h', f⟩
        rw [pure_bind]
        exact ih _ ss gs roots _ s' t' (hi _) hs (fun o => f ((Bool.or_eq_true _ _ ▸ o).symm.imp of_decide_eq_true hf)) h'
      · rw [dif_neg e, dif_neg e]; exact Tracks.none
    · rw [walkOn.eq_def, playOn.eq_def]; exact Tracks.none
  | commit i M k ih =>
    intro ss gs roots fresh s t hi hs hf h
    rcases ss with _ | ⟨⟨d⟩ | ⟨d⟩, ss⟩
    · rw [walkOn.eq_def, playOn.eq_def]; exact Tracks.none
    · rename_i M'
      rw [walkOn, playOn]
      by_cases e : M' = M
      · subst e
        rw [dif_pos rfl, dif_pos rfl]
        refine tracks_bind g (tracks_words g _ h) ?_
        rintro w _ s' t' rfl ⟨h', f⟩
        exact ih _ ss gs _ _ s' t' (hi _) hs (fun o => f ((Bool.or_eq_true _ _ ▸ o).symm.imp of_decide_eq_true hf)) h'
      · rw [dif_neg e, dif_neg e]; exact Tracks.none
    · rw [walkOn.eq_def, playOn.eq_def]; exact Tracks.none
  | chal C μ k ih =>
    intro ss gs roots fresh s t hi hs hf h
    rcases ss with _ | ⟨⟨d⟩ | ⟨d⟩, ss⟩
    · rw [walkOn.eq_def, playOn.eq_def]; exact Tracks.none
    · rw [walkOn.eq_def, playOn.eq_def]; exact Tracks.none
    · rename_i C'
      rcases gs with _ | ⟨b, gs⟩
      · rw [walkOn.eq_def, playOn.eq_def]; exact Tracks.none
      rw [walkOn, playOn]
      by_cases e : C' = C
      · subst e
        rw [dif_pos rfl, dif_pos rfl]
        refine tracks_bind g (tracks_draws g b d h (hs.1.imp hf id) hs.2.1) ?_
        rintro c _ s' t' rfl h'
        exact ih _ ss gs roots false s' t' (hi _) hs.2.2 (by simp) h'
      · rw [dif_neg e, dif_neg e]; exact Tracks.none

/-! ## Equations -/

variable {g} {p : Plan} {next : A → (ℕ → Dig) → Soft St B}
theorem walk_done (a : A) (ss gs roots) : walkOn g p next (.done (some a)) ss gs roots = next a roots := by rw [walkOn]; rfl
theorem walk_fail (ss gs roots) : walkOn g p next (.done none) ss gs roots = Soft.fail := by rw [walkOn]; rfl
theorem walk_read {i n xs} (k : (Fin n → F.Row) → Iop F.Row A) (ss gs roots) : walkOn g p next (.read i n xs k) ss gs roots =
    opened g (F.tree i).val (p.depth i) (p.width i) ((univ.image xs).sort (· ≤ ·)) (roots i) >>= fun rows =>
      walkOn g p next (k fun h => F.row i ((rows.lookup (xs h)).getD [])) ss gs roots := by rw [walkOn]
theorem walk_send {M} (k : M → Iop F.Row A) (d : Decode M) (ss gs roots) : walkOn g p next (.send M k) (.msg d :: ss) gs roots =
    via words d >>= fun m => walkOn g p next (k m) ss gs roots := by rw [walkOn, dif_pos rfl]; rfl
theorem walk_commit {i M} (k : M → Iop F.Row A) (d : Decode M) (ss gs roots) :
    walkOn g p next (.commit i M k) (.msg d :: ss) gs roots = words d.w >>= fun w =>
      walkOn g p next (k (rd d fun i => w.getD i 0)) ss gs (Function.update roots i (digOf w)) := by
  rw [walkOn, dif_pos rfl]; rfl
theorem walk_chal {C μ} (k : C → Iop F.Row A) (d : Decode C) (ss b gs roots) :
    walkOn g p next (.chal C μ k) (.draw d :: ss) (b :: gs) roots =
      drawn g b d >>= fun c => walkOn g p next (k c) ss gs roots := by rw [walkOn, dif_pos rfl]; rfl

/-! ## Rounds with no trees -/

omit F in
theorem after_bind {Row S T U : Type} (q : S → Prot T) (k : T → Iop Row U) :
    ∀ p : Prot S, Iop.after (p.bind q) k = Iop.after p fun x => Iop.after (q x) k
  | .done none => rfl
  | .done (some _) => rfl
  | .send M c => congrArg (Iop.send M) (funext fun m => after_bind q k (c m))
  | .chal C μ c => congrArg (Iop.chal C μ) (funext fun m => after_bind q k (c m))

variable (g) in
/-- The rounds q, along the steps ss with the grinding values gs, are the step a, whatever follows. -/
def Runs {S : Type} (q : Prot S) (ss : List Step) (gs : List ℕ) (a : Soft St S) : Prop :=
  ∀ (A B : Type) (p : Plan) (next : A → (ℕ → Dig) → Soft St B) (k : S → Iop F.Row A) ss' gs' roots,
    walkOn g p next (.after q k) (ss ++ ss') (gs ++ gs') roots = a >>= fun x => walkOn g p next (k x) ss' gs' roots

namespace Runs
open Aggregate.Circuit.Rounds.Prot
variable {S T : Type} {q : Prot S} {ss ss₂ : List Step} {gs gs₂ : List ℕ} {a a' : Soft St S}
theorem ret (x : S) : Runs g (ret x) [] [] (pure x) := fun _ _ _ _ _ _ _ _ => by rw [pure_bind]; rfl
theorem congr (h : Runs g q ss gs a) (e : a = a') : Runs g q ss gs a' := e ▸ h
theorem steps {ss' gs'} (h : Runs g q ss gs a) (e : ss = ss') (e' : gs = gs') : Runs g q ss' gs' a := e ▸ e' ▸ h
theorem bind {r : S → Prot T} {b : S → Soft St T} (h : Runs g q ss gs a) (hr : ∀ x, Runs g (r x) ss₂ gs₂ (b x)) :
    Runs g (q.bind r) (ss ++ ss₂) (gs ++ gs₂) (a >>= b) := fun _ _ _ _ _ _ _ _ => by
  rw [after_bind, List.append_assoc, List.append_assoc, h, bind_assoc]
  exact bind_congr fun x => hr x ..
theorem map (f : S → T) (h : Runs g q ss gs a) : Runs g (q.map f) ss gs (a >>= fun x => pure (f x)) :=
  (h.bind fun x => ret (f x)).steps (List.append_nil _) (List.append_nil _)
theorem check {P : Prop} [Decidable P] (h : Runs g q ss gs a) : Runs g (check P q) ss gs (Flat.Soft.need P >>= fun _ => a) :=
  fun _ _ _ _ _ _ _ _ => by
    rw [bind_assoc, Soft.need_ite, Aggregate.Circuit.Rounds.Prot.check]
    by_cases hp : P
    · rw [if_pos hp, if_pos hp, h]
    · rw [if_neg hp, if_neg hp]; exact walk_fail ..
theorem send {M : Type} {k : M → Prot S} {b : M → Soft St S} (d : Decode M) (h : ∀ m, Runs g (k m) ss gs (b m)) :
    Runs g (.send M k) (.msg d :: ss) gs (via words d >>= b) := fun _ _ _ _ _ _ _ _ => by
  rw [Iop.after, List.cons_append, walk_send, bind_assoc]
  exact bind_congr fun x => h x ..
theorem chal {C : Type} {μ} {k : C → Prot S} {b : C → Soft St S} (d : Decode C) (n : ℕ) (h : ∀ m, Runs g (k m) ss gs (b m)) :
    Runs g (.chal C μ k) (.draw d :: ss) (n :: gs) (drawn g n d >>= b) := fun _ _ _ _ _ _ _ _ => by
  rw [Iop.after, List.cons_append, List.cons_append, walk_chal, bind_assoc]
  exact bind_congr fun x => h x ..
theorem draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {b : C → Soft St S} (d : Decode C)
    (h : ∀ m, Runs g (k m) ss gs (b m)) : Runs g (draw C k) (.draw d :: ss) (0 :: gs) (via (bare g) d >>= b) :=
  (chal d 0 h).congr (by rw [drawn, show min 0 1 = 0 from rfl, source_words.zero, pure_bind])
theorem ground {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {b : C → Soft St S} (d : Decode C) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ m, Runs g (k m) ss gs (b m)) :
    Runs g (ground n C k) (.draw (Decode.word.pair d) :: ss) (n :: gs) (grind g n >>= fun _ => via (bare g) d >>= b) := by
  refine (chal (Decode.word.pair d) n (b := fun c => Flat.Soft.need (passes n c.1) >>= fun _ => b c.2)
    fun m => check (h m.2)).congr ?_
  rw [drawn, grind, if_neg hn, show min n 1 = 1 by omega, via_pair (source_bare g), via_word, bare_one]
  simp only [bind_assoc, pure_bind]
  exact bind_congr fun _ => bind_congr fun w => (Soft.need_comm ..).symm
end Runs

end Refine.Flat203
