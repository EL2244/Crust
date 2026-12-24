import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Leak.Mosts
import Sylvanite.Proof.Leak.Final.Aim
import Sylvanite.Proof.Leak.Final.Suites
import Sylvanite.Proof.Math.Cost.Tree
/-! How many strings of some kinds the programs that complete the traces hash. -/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000
namespace Sylvanite.Leak
open Cost Final Impl Bound Impl.Code

theorem tree_weight {α : Type} {f : Code α} (hs : f.Seq) (ht : f.Total) {w : Bytes → ℕ} {W}
    (hW : ∀ H, ((f H).asked.map w).sum ≤ W) : ∀ n (L : Table), f.At L →
      (L.keys.map w).sum ≤ W ∧ (f.tree n L).Cost (Sum.elim (fun _ => 0) w) (W - (L.keys.map w).sum) := by
  have le : ∀ L : Table, f.At L → (L.keys.map w).sum ≤ W := fun L hL => le_trans (by
    rw [hL]; exact ((List.take_sublist _ _).map w).sum_le_sum fun _ _ => Nat.zero_le _) (hW (fill L))
  intro n
  induction n with
  | zero =>
    refine fun L hL => ⟨le L hL, ?_⟩
    unfold Code.tree; dsimp only; split
    · exact .pure ..
    · split
      · exact Comp.Cost.query' (n := 0) (fun _ => .pure ..) (Nat.zero_le _)
      · omega
      · exact .pure ..
  | succ n ih =>
    refine fun L hL => ⟨le L hL, ?_⟩
    cases e : (f (fill L)).asked[L.length]? with
    | none => rw [tree_none ht e]; exact Comp.Cost.query' (n := 0) (fun _ => .pure ..) (Nat.zero_le _)
    | some b =>
      rw [tree_some ht e]
      have k := fun a => ih _ (hL.step hs ht e a)
      simp only [List.keys, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] at k ⊢
      exact Comp.Cost.query' (fun a => (k a).2) (by have := (k 0).1; simp only [Sum.elim_inr]; omega)

/-- What is known of the check of a request under every oracle. -/
structure Checked (cx : params_ctx.Ctx) : Prop where
  tame : Tame cx
  all : ∀ O, ∃ E : @Env O (.oracle O), cxOf E = cx
  tweak : ∀ O kid info r, @phash.tweak (Hasher.oracle O) cx kid info = .ok r →
    (asked (@Of.sylvanite_core.phash.tweak.tr (Hasher.oracle O) oracleTr cx kid info)).length ≤ 65
  verify : ∀ O s k info req r, @keygen.load_short (Hasher.oracle O) cx s = .ok (.Ok k) →
    @server.verify_request (Hasher.oracle O) cx k info req = .ok r →
    (asked (verifyTr cx info req O k)).length ≤ 2 ^ 18 - 2 ^ 10

protected theorem _root_.Sylvanite.SuiteId.checked (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) : Checked cx where
  tame := s.tame e
  all O := by
    let := Hashing.oracle O
    obtain ⟨_, e', -, _, L, -⟩ := @SuiteId.codeShows O (.oracle O) s
    exact ⟨L.env, Result.ok_injective (e'.symm.trans e)⟩
  tweak O kid info _ x := by
    cases s
    · exact ((@Bounds.P192T.tweak Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx kid info
        (@Bounds.P192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1).within x).2.calls.trans (by dsimp only; omega)
    · exact ((@Bounds.V192.tweak Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx kid info
        (@Bounds.V192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1).within x).2.calls.trans (by dsimp only; omega)
    · exact ((@Bounds.V192T.tweak Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx kid info
        (@Bounds.V192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1).within x).2.calls.trans (by dsimp only; omega)
    · exact ((@Bounds.B192.tweak Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx kid info
        (@Bounds.B192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1).within x).2.calls.trans (by dsimp only; omega)
  verify O t k info req _ x y := by
    cases s
    · have c := (@Bounds.P192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
      exact ((@Bounds.P192T.verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c
        ((@Bounds.P192T.load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx t c).within x).1).within y).2.calls.trans (by dsimp only; omega)
    · have c := (@Bounds.V192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
      exact ((@Bounds.V192.verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c
        ((@Bounds.V192.load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx t c).within x).1).within y).2.calls.trans (by dsimp only; omega)
    · have c := (@Bounds.V192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
      exact ((@Bounds.V192T.verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c
        ((@Bounds.V192T.load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx t c).within x).1).within y).2.calls.trans (by dsimp only; omega)
    · have c := (@Bounds.B192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx e).1
      exact ((@Bounds.B192.verify_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx k info req c
        ((@Bounds.B192.load_short Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx t c).within x).1).within y).2.calls.trans (by dsimp only; omega)

variable {cx : params_ctx.Ctx} (h : Checked cx) {A : ℕ → Prop} {n : ℕ}
include h

/-- Three counts: all strings of the verification, those of TagLift, and the blocks of the query stream. -/
theorem Checked.most (a : 2 ^ 18 - 2 ^ 10 ≤ n ∨ High 64 A ∧ (A 70 ∧ 65 ≤ n ∨ A 3 ∧ 2 ^ 9 ≤ n)) {O s k} (info req)
    (e : @keygen.load_short (Hasher.oracle O) cx s = .ok (.Ok k)) : Most A n (verifyTr cx info req O k) := by
  let := Hashing.oracle O
  obtain ⟨E, rfl⟩ := h.all O
  obtain ⟨p, -, p₁, p₂⟩ := h.tame
  rcases a with a | ⟨a, ⟨b, c⟩ | ⟨b, c⟩⟩
  · obtain ⟨r, e', x⟩ := WP.spec_imp_exists (load_short_sound E s)
    cases Result.ok_injective (e.symm.trans e')
    obtain ⟨_, _, _, -, -, hk⟩ := x k rfl
    obtain ⟨_, y, -⟩ := WP.spec_imp_exists (verify_request_spec E k hk info req)
    exact .length ((h.verify O s k info req _ e y).trans a)
  · exact Mosts.server.verify_request (a := n) (b := 0) O _ _ _ _ (fun kid info =>
      have ⟨_, y, _⟩ := WP.spec_imp_exists (tweak_spec E kid info)
      .length ((h.tweak O kid info _ y).trans c)) ⟨p₁ ▸ a, p, .inl (p₁ ▸ b), p₂⟩ a.1
  · exact (Mosts.server.verify_request (a := 0) O _ _ _ _ (fun _ _ => .of (Kinds.phash.tweak O _ _ _ b))
      ⟨p₁ ▸ a, p, .inr c, p₂⟩ a.1).mono (zero_add _).le

variable [δ : Dict] (a : 2 ^ 18 - 2 ^ 10 ≤ n ∨ High 64 A ∧ (A 70 ∧ 65 ≤ n ∨ A 3 ∧ 2 ^ 9 ≤ n))
  (k : (High 128 A ∧ A 134) ∧ A 0 ∧ A 16) {w : Bytes → ℕ} (h₁ : ∀ b, w b ≤ 1) (hw : ∀ b, A (kindOf b) → w b = 0)
include a k h₁ hw

theorem seeRequest_most (pk info req c) : (seeRequest cx pk info req c).Cost w n := by
  have m : ∀ O, Most A n (requestTr cx pk info req O) := fun O =>
    .seqR (Kinds.keygen.shorten O k.2.1 k.2.2 _ _) fun
      | .Err _, _ => .of .nil
      | .Ok _, _ => .seqR (Kinds.keygen.load_short O k.2.1 k.2.2 _ _) fun
        | .Err _, _ => .of .nil
        | .Ok _, e => h.most a info req e
  refine Comp.Cost.subst (w := w) (fun b => by split; exacts [Comp.Cost.ask .., .pure ..])
    (Comp.Cost.subst (by rintro (_ | _); exacts [.pure .., Comp.Cost.ask ..])
      (tree_weight (Seq.K.seq (byShort_runs cx pk info req)) (fun O => ?_) (fun O => m O w h₁ hw) c []
        (by simp [Code.At])).2)
  obtain ⟨E, rfl⟩ := h.all O
  obtain ⟨_, e⟩ := byShort_total E pk info req
  simp [Cost.code, Run.of, e, Option.ofResult]

/-- Only the view of a request costs. -/
theorem completeIn_most {p : Final.View → ℕ} (hp : ∀ pk t r, n ≤ p (.request pk t r)) (P lo hi c m v) :
    (completeIn cx P lo hi c m v).Cost w (p v) := by
  have par : ∀ r (f : Array U8 num(digestBytes + 1)#usize → Asking Trace), (∀ q, (f q).Cost w 0) → (parsed r f).Cost w 0 := by
    intro r f h
    unfold parsed; split
    exacts [(h _).map _, .pure ..]
  have s₁ := fun b n => askShort_free (m := fun O => showing (@api.PublicKey.validate_any (Hasher.oracle O) cx.s.id b)
    (@Of.sylvanite_core.api.PublicKey.validate_any.tr (Hasher.oracle O) δ.d cx.s.id b)) hw
    (fun O => Kinds.api.PublicKey.validate_any O k.1 k.2.1 k.2.2 cx.s.id b) n
  have s₂ : ∀ b r n, (seeFull cx.s.id b r n).Cost w 0 := fun b r n =>
    askShort_free hw (fun O => Kinds.api.PublicKey.validate O k.1 k.2.1 k.2.2 cx.s.id b r) n
  have s₃ : ∀ b r n, (seeShort cx.s.id b r n).Cost w 0 := fun b r n =>
    askShort_free hw (fun O => Kinds.api.PublicKey.from_short O k.2.1 k.2.2 cx.s.id b r) n
  rcases v with (_ | _ | _ | _ | _ | (⟨pk, _ | r⟩ | _) | _ | _) <;> simp only [completeIn, Impl.Code.complete]
  · exact .pure ..
  · split
    exacts [((s₂ ..).map _).mono (Nat.zero_le _), .pure ..]
  · split
    · split
      exacts [((seeRequest_most h a k h₁ hw ..).map _).mono (hp ..), .pure ..]
    · exact .pure ..
  · split <;> exact .pure ..
  · exact .pure ..
  · cases slice pk
    exacts [.pure .., (((s₁ ..).map _).map _).mono (Nat.zero_le _)]
  · split
    exacts [((par _ _ fun _ => (s₂ ..).map _).map _).mono (Nat.zero_le _), .pure ..]
  · split
    exacts [((par _ _ fun _ => (s₃ ..).map _).map _).mono (Nat.zero_le _), .pure ..]
  · split <;> exact .pure ..
  · split <;> exact .pure ..

omit a k hw in
/-- At most 65 hashes of a tag, 2^9 blocks of a query stream and 2^18 - 2^10 strings of the client's proof. -/
theorem completeIn_kinds {p : Final.View → ℕ} (hp : ∀ pk t r, n ≤ p (.request pk t r))
    (x : 65 ≤ n ∧ (∀ b, kindOf b ≠ 3 → kindOf b ≠ 0x3d → w b = 0) ∨
      2 ^ 9 ≤ n ∧ (∀ b, kindOf b ≠ 0x46 → kindOf b ≠ 0x7f → w b = 0) ∨
      2 ^ 18 - 2 ^ 10 ≤ n ∧ ∀ b, kindOf b < 0x40 ∨ 0x80 ≤ kindOf b → w b = 0) (P lo hi c m v) :
    (completeIn cx P lo hi c m v).Cost w (p v) := by
  rcases x with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · exact completeIn_most h (A := fun k => k ≠ 3 ∧ k ≠ 0x3d) (.inr ⟨by simp [High], .inl ⟨by simp, x⟩⟩)
      (by simp [High]) h₁ (fun b z => y b z.1 z.2) hp ..
  · exact completeIn_most h (A := fun k => k ≠ 0x46 ∧ k ≠ 0x7f) (.inr ⟨by simp [High], .inr ⟨by simp, x⟩⟩)
      (by simp [High]) h₁ (fun b z => y b z.1 z.2) hp ..
  · exact completeIn_most h (A := fun k => k < 0x40 ∨ 0x80 ≤ k) (.inl x) (by simp [High]) h₁ y hp ..

end Sylvanite.Leak
