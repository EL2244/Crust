import Meta.Num
import Sylvanite.Proof.Impl.ReduceOmuLaw
/-! The cost of the driver from `Undone` on, on all paths, for any linear `Weight` of the operations. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function

namespace Sylvanite.Impl
open Params Hash Cost Nizk Consts Seeding _root_.Sylvanite.Comp

/-- `u` per step or word, `α` per byte and `β` per string hashed or set, `a` per oracle call. -/
structure Weight {X : Type} (w : TOp ⊕ X → ℕ) (u α β a : ℕ) : Prop where
  tick : ∀ n, w (.inl (.tick n)) ≤ u * n
  word : w (.inl .word) ≤ u
  hash : ∀ b, b.length < 2 ^ 31 → w (.inl (.hash b)) ≤ α * b.length + β
  put : ∀ b v, b.length < 2 ^ 31 → w (.inl (.put b v)) ≤ α * b.length + β
  call : ∀ x, w (.inr x) ≤ a

theorem weight_time {X} : Weight (X := X) (wU opCost) 1 697 2642 1 :=
  ⟨fun _ => (one_mul _).ge, le_rfl, fun _ _ => le_rfl, fun _ _ _ => by simp [opCost]; omega, fun _ => le_rfl⟩
theorem weight_fit {X} : Weight (X := X) (Sum.elim opUse fun _ => 0) 0 0 0 0 :=
  ⟨fun _ => Nat.zero_le _, le_rfl, fun _ h => (if_pos h).le.trans (Nat.zero_le _),
    fun _ _ h => (if_pos h).le.trans (Nat.zero_le _), fun _ => le_rfl⟩
theorem weight_plain {X} : Weight (X := X) wMark 0 0 0 0 :=
  ⟨fun _ => Nat.zero_le _, le_rfl, fun _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, fun _ => le_rfl⟩
theorem weight_calls {X} : Weight (X := X) (Sum.elim (fun _ => 0) fun _ => 1) 0 0 0 1 :=
  ⟨fun _ => Nat.zero_le _, le_rfl, fun _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, fun _ => le_rfl⟩

/-- The classes of steps. -/
inductive Kind | light | request | symbol | reply | test | judge | small | publish

def kindOf' : omu.Phase → U8 → ℕ → Kind
  | .Asking .., _, r => if r = 1 then .reply else .symbol
  | .Judging .., _, _ => .judge
  | .Ready _, o, r => if o = 2#u8 then .request else if r = 2 ∨ o = 4#u8 then .test else .light
  | .Coins _ cs, _, _ => if cs.val.length = 4 then .publish else .small
  | .Dead, _, _ => .light
  | _, _, _ => .small

/-- Steps, strings hashed and their bytes for each class, and steps per byte of the input. -/
structure Budget where
  N : Kind → ℕ
  h : Kind → ℕ
  b : Kind → ℕ
  nB : ℕ

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  (F : Links wf h f) (cf : omu.Conf) (k₀ : P.F) (k₁ : Fin P.e → P.F) (M : P.MatA) (mat : P.PubMat) (B : Budget)

def Budget.Holds (cx : params_ctx.Ctx) (cf : omu.Conf) (s : omu.Phase) (o : U8) (m : RMsg) (w : alloc.vec.Vec U64)
    (r : ℕ) : Prop :=
  ((omuProgram cf cx).code s o m w).Fits (B.N (kindOf' s o r) + B.nB * size (ofMsg m)) (B.h (kindOf' s o r))
    (B.b (kindOf' s o r) + size (ofMsg m))

/-- The bounds on single steps. -/
structure Links.Within : Prop where
  fuel : ∀ k, B.h k ≤ Env.fuel
  serve : ∀ k n l d r s o m w, F.Inv k k₀ k₁ n l d r s o (ofMsg m) → Cost.Short (ofMsg m) → B.Holds cx cf s o m w r
  pub : ∀ s o m w, PubInv (c := c) (kc := kc) wf cf k₀ k₁ M mat s (wordsV w.val) → Cost.Short (ofMsg m) →
    B.Holds cx cf s o m w 0

variable {X : Type} {RX : X → Type} (dec : List Bytes → Option X) (enc : ∀ x, RX x → List Bytes)

/-- In the PRF reduction (kinds above 1) the oracle takes and returns field elements. -/
def Fields (P : Params) : Prop := 1 < cf.kind.val →
  ∀ x : P.F, ∃ x', dec [encF x] = some x' ∧ ∀ r, ∃ y : P.F, enc x' r = [encF y]

variable (u α β a : ℕ)
def Budget.κ (k : Kind) : ℕ := u * B.N k + α * B.b k + β * B.h k
def Budget.lin : ℕ := u * B.nB + α + u
/-- One symbol: the call and the step that takes its answer. -/
def Budget.σ (d : ℕ) : ℕ := B.κ u α β (if d = 1 then .symbol else .judge) + B.lin u α * num(fpBytes + 1) + u * num(fpBytes + 1) + a

/-- The reply to a request, if it is still to come. -/
def Budget.ρ (d r : ℕ) : ℕ := if d = 1 ∧ 1 < r then B.κ u α β .reply else 0

variable {F cf k₀ k₁ M mat B dec enc u α β a} {w : TOp ⊕ X → ℕ} (hw : Weight w u α β a)
include hw

/-- One step of `go`. -/
theorem go_cost {s o} {ms : List Bytes} {ws : List Word} (h1 : Cost.Short ms) (h2 : ws.length < 2 ^ 31) {r j n post}
    (hh : ∀ k, B.h k ≤ Env.fuel) {p : omu.Phase × act.Act → Prop}
    (hB : ∀ m v, ofMsg m = ms → wordsV v.val = ws → B.Holds cx cf s o m v r)
    (hp : ∀ O m v, ofMsg m = ms → wordsV v.val = ws → WP.spec (@omu.step (Hasher.oracle O) cf cx s o m v) p)
    (hn : ∀ x, p x → ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) j x).Bound w n post) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) (j + 1) s false (o, ms) ws).Bound w
      (B.κ u α β (kindOf' s o r) + B.lin u α * size ms + u * ws.length + n) post := by
  obtain ⟨m, e1, e2⟩ := toMsg_some h1
  obtain ⟨v, e3, e⟩ := toVec_some (l := u64s ws) (by simpa using h2)
  have ev : wordsV v.val = ws := by rw [e, wordsV_u64s]
  have hf := hB m v e2 ev
  rw [Budget.Holds, e2] at hf
  rw [Env.go_succ _ _ (m := (o, ms)) e1 e3]
  refine Bound.bind (n := u * (size ms + ws.length)) ((Bound.ask _).mono (hw.tick _) fun _ h => h) (fun _ _ =>
    Bound.bind (n := u * (B.N (kindOf' s o r) + B.nB * size ms) + α * (B.b (kindOf' s o r) + size ms) +
      β * B.h (kindOf' s o r)) (m := n) (P := fun x => ∃ y, x = some y ∧ p y) ?_ ?_ le_rfl) ?_
  · refine Upper.lift_tree ((omuProgram cf cx).seq _ _ _ _) (code_total fun O => hp O m v e2 ev) (u := u)
      (c := fun b => w (.inl (.hash b))) hw.tick (fun b => Upper.op_cost _ _) (fun O => (hf O).2.1.trans (hh _))
      (fun O => ?_) fun O => ?_
    · obtain ⟨a1, a2, a3, a4⟩ := hf O
      exact (Nat.add_le_add (Nat.mul_le_mul_left u a1) (((List.sum_le_sum fun b hb => hw.hash b (a4 b hb)).trans_eq
        (sum_affine _ α β)).trans (Nat.add_le_add (Nat.mul_le_mul_left α a3) (Nat.mul_le_mul_left β a2)))).trans_eq
        (add_assoc ..).symm
    · obtain ⟨x, e4, e5⟩ := WP.spec_imp_exists (hp O m v e2 ev)
      exact ⟨x, code_val e4, e5⟩
  · rintro _ ⟨y, rfl, hy⟩; exact hn y hy
  · simp only [Budget.κ, Budget.lin]; ring_nf; omega

theorem return_cost (j s m) {n} {post : _ → Prop} (h1 : u * size (ofMsg m) ≤ n) (h2 : post (some (s, ofMsg m))) :
    ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) j (s, .Return m)).Bound w n post :=
  (((Bound.ask _).mono ((hw.tick _).trans h1) fun _ h => h)).map _ fun _ _ => h2

variable (hB : F.Within cf k₀ k₁ M mat B) (hX : Fields cf dec enc P)
include hB hX

theorem serve_go_cost {k n l d} (r : ℕ) : ∀ {s o ms} j, F.Inv k k₀ k₁ n l d r s o ms → Cost.Short ms → r ≤ j →
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) j s false (o, ms) []).Bound w
      (B.κ u α β (kindOf' s o r) + B.lin u α * size ms + (r - 1) * B.σ u α β a d + B.ρ u α β d r +
        u * (137 + d * 2 ^ 17))
      fun x => ∃ sv m, x = some (.Ready sv, m) ∧ F.Good k k₀ k₁ (n + d) l sv := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro s o ms j i hs hj
  have r0 : 0 < r := by cases i <;> omega
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine (go_cost hw hs (ws := []) (by simp) hB.fuel (fun m v e _ => hB.serve _ _ _ _ _ _ _ _ _ (e ▸ i) (e ▸ hs))
    (fun O m v e _ => i.step (cf := cf) O m e v)
    (n := (r - 1) * B.σ u α β a d + B.ρ u α β d r + u * (137 + d * 2 ^ 17)) ?_).mono (by simp [add_assoc]) fun _ h => h
  rintro ⟨ph, ac⟩ (⟨sv, m, rfl, rfl, g, hm⟩ | ⟨x, r', hr, ⟨m, hm⟩, hph, i'⟩)
  · exact return_cost hw _ _ _ ((Nat.mul_le_mul_left _ hm).trans (Nat.le_add_left _ _)) ⟨_, _, rfl, g⟩
  have go := fun y => ih r' hr j (i' y) (short_encF y) (by omega)
  have hk : kindOf' ph 0#u8 r' = (if d = 1 then if r' = 1 then .reply else .symbol else .judge) ∧ 0 < r' := by
    have := i' 0
    generalize [encF (0 : P.F)] = ms, 0#u8 = o at this
    cases this <;> first | exact absurd rfl (hph _) | exact ⟨rfl, by omega⟩
  have sz : ∀ y : P.F, size [encF y] = num(fpBytes + 1) := fun y => by simp [size]
  have le : B.κ u α β (kindOf' ph 0#u8 r') + B.lin u α * num(fpBytes + 1) + (r' - 1) * B.σ u α β a d + B.ρ u α β d r' +
      (u * num(fpBytes + 1) + a) ≤ (r - 1) * B.σ u α β a d + B.ρ u α β d r := by
    obtain ⟨r'', rfl⟩ : ∃ x, r' = x + 1 := ⟨r' - 1, by omega⟩
    refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show r'' + 1 ≤ r - 1 by omega)) _)
    rw [hk.1, Nat.add_sub_cancel, add_mul, one_mul]
    generalize r'' * B.σ u α β a d = z
    unfold Budget.σ Budget.ρ
    split_ifs <;> omega
  simp only [sz] at go
  split_ifs at hm with kd
  · obtain ⟨rfl, e⟩ := hm
    obtain ⟨x', e1, e2⟩ := hX kd x
    simp only [Env.next, e, sz]
    refine Bound.bind (n := u * num(fpBytes + 1)) ((Bound.ask _).mono (hw.tick _) fun _ h => h) (fun _ _ =>
      Bound.bind (n := a) (m := B.κ u α β (kindOf' ph 0#u8 r') + B.lin u α * num(fpBytes + 1) + (r' - 1) * B.σ u α β a d +
        B.ρ u α β d r' + u * (137 + d * 2 ^ 17)) (P := fun o => ∃ y : P.F, o = some [encF y]) ?_ ?_ le_rfl) ?_
    · simp only [tableEnv, e1, Option.elim]
      exact ((Bound.ask _).mono (hw.call _) fun _ h => h).map _ fun r _ => (e2 r).imp fun _ h => congrArg some h
    · rintro _ ⟨y, rfl⟩; exact go y
    · omega
  · obtain ⟨rfl, e⟩ := hm
    simp only [Env.next, e]
    exact (go _).mono (by omega) fun _ h => h

omit hX in
theorem dead_cost {o ms} (j) (hs : Cost.Short ms) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) (j + 1) .Dead false (o, ms) []).Bound w
      (B.κ u α β .light + B.lin u α * size ms) fun x => x = some (.Dead, []) := by
  refine (go_cost hw hs (ws := []) (r := 0) (n := 0) (by simp) hB.fuel
    (fun m v e e' => hB.pub _ _ _ _ (e' ▸ .dead) (e ▸ hs)) (fun O m v _ _ => @step_dead _ _ (Hasher.oracle O) o m v)
    ?_).mono (by simp [kindOf']) fun _ h => h
  rintro ⟨_, _⟩ ⟨m, rfl, rfl, e⟩
  exact return_cost hw _ _ _ (by simp [e, size]) (by rw [e])

variable (B u α β a) in
/-- The cost of serving one call of the adversary. -/
def Budget.call {S : Suite} : (timed.E ⊕ Bytes) ⊕ WOQ S → ℕ
  | .inl (.inl n) => u * (show ℕ from n)
  | .inl (.inr b) => B.κ u α β .light + u * 137 + B.lin u α * size [b]
  | .inr (.eval i r) => B.κ u α β .light + B.κ u α β .request + B.κ u α β .reply + (S.P.nMain + S.P.nChk) * B.σ u α β a 1 +
      u * (137 + 2 ^ 17) + B.lin u α * size [i, r]
  | .inr (.check i x _) => B.κ u α β .light + B.κ u α β .test + B.σ u α β a 0 + u * 137 +
      B.lin u α * (size [i, x] + num(digestBytes + 1))

variable (F k₀ k₁) in
/-- Dead, or ready with room for `m` more of `q` evaluations. -/
def Links.Idle (q m : ℕ) (s : Option omu.Phase) : Prop :=
  (s = some .Dead ∧ m ≤ q) ∨ ∃ k sv n, s = some (.Ready sv) ∧ n + m ≤ q ∧ F.Good k k₀ k₁ n 0 sv

theorem answer_cost {qE} (hq : qE < 2 ^ 64) (q m s) (i : F.Idle k₀ k₁ qE (wServe q + m) s) :
    ((tableEnv (omuProgram cf cx) dec enc).serve (omuProgram cf cx) (omuCodec (S := C.full c kc) encD) q s).Bound w
      (B.call u α β a q) fun o => F.Idle k₀ k₁ qE m o.2 := by
  have le : wServe q + m ≤ qE := by rcases i with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> omega
  have := wf.num.small
  rcases q with (j | b) | ⟨info, req⟩ | ⟨info, input, out⟩
  · exact ((Bound.ask _).mono (hw.tick _) fun _ h => h).map _ fun _ _ => by simpa [wServe] using i
  · have l : b.length < 2 ^ 31 := by by_contra c; simp only [wServe, if_neg c] at le; omega
    have sh : Cost.Short [b] := ⟨by simp, by simpa using l⟩
    simp only [wServe, if_pos l, zero_add] at i le
    rcases i with ⟨rfl, -⟩ | ⟨k, sv, n, rfl, hn, g⟩
    · refine ((dead_cost hw hB _ sh).mono (by simp only [Budget.call]; omega) fun _ h => h).map _ ?_
      rintro _ rfl; exact .inl ⟨rfl, le⟩
    · refine ((serve_go_cost hw hB hX _ _ (.hash g) sh (by decide)).mono
        (by simp [Budget.call, kindOf', Budget.ρ]; omega) fun _ h => h).map _ ?_
      rintro _ ⟨sv, _, rfl, g⟩; exact .inr ⟨k, sv, n, rfl, hn, g⟩
  · have l : info.length < 2 ^ 31 ∧ req.length < 2 ^ 31 := by
      by_contra c; simp only [wServe, if_neg c] at le; omega
    have sh : Cost.Short [info, req] := ⟨by simp, by simpa using l⟩
    simp only [wServe, if_pos l] at i le
    rcases i with ⟨rfl, -⟩ | ⟨k, sv, n, rfl, hn, g⟩
    · refine ((dead_cost hw hB _ sh).mono (by simp only [Budget.call]; omega) fun _ h => h).map _ ?_
      rintro _ rfl; exact .inl ⟨rfl, by omega⟩
    · refine ((serve_go_cost hw hB hX _ _ (.eval g (by omega)) sh (by unfold Env.fuel; omega)).mono
        (le_of_le_of_eq ?_ (rfl : B.κ u α β .light + B.κ u α β .request + B.κ u α β .reply + (P.nMain + P.nChk) * B.σ u α β a 1 +
          u * (137 + 2 ^ 17) + B.lin u α * size [info, req] = _)) fun _ h => h).map _ ?_
      · simp [kindOf', Budget.ρ]; split_ifs <;> omega
      rintro _ ⟨sv, _, rfl, g⟩; exact .inr ⟨k, sv, n + 1, rfl, by omega, g⟩
  · have l : info.length < 2 ^ 31 ∧ input.length < 2 ^ 31 := by
      by_contra c; simp only [wServe, if_neg c] at le; omega
    have sh : Cost.Short [info, input, encD out] := ⟨by simp, by simpa [length_encD out] using l⟩
    have sz : size [info, input, encD out] = size [info, input] + num(digestBytes + 1) := by simp [size, length_encD out]; omega
    simp only [wServe, if_pos l, zero_add] at i le
    rcases i with ⟨rfl, -⟩ | ⟨k, sv, n, rfl, hn, g⟩
    · refine ((dead_cost hw hB _ sh).mono (by simp only [Budget.call, sz]; omega) fun _ h => h).map _ ?_
      rintro _ rfl; exact .inl ⟨rfl, le⟩
    · refine ((serve_go_cost hw hB hX _ _ (.check g) sh (by decide)).mono
        (by simp [Budget.call, kindOf', sz, Budget.ρ]; omega) fun _ h => h).map _ ?_
      rintro _ ⟨sv, _, rfl, g⟩; exact .inr ⟨k, sv, n, rfl, hn, g⟩

omit hw hB hX in
theorem feed_bound {s m ms n n' t} {p : omu.Phase → Prop}
    (h1 : ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) Env.fuel s false m []).Bound w n
      fun x => ∃ s r, x = some (s, r) ∧ p s)
    (h2 : ∀ s, p s → ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx) ms s).Bound w n' (·.isSome))
    (e : n + n' ≤ t) :
    ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx) (m :: ms) s).Bound w t (·.isSome) := by
  refine h1.bind ?_ e
  rintro _ ⟨s, r, rfl, h⟩
  exact (h2 s h).map _ fun _ h => by simpa using h

omit hX in
theorem feed_dead (ms : List Msg) (hs : ∀ m ∈ ms, Cost.Short m.2) :
    ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx) ms .Dead).Bound w
      (B.κ u α β .light * ms.length + B.lin u α * (ms.map (size ·.2)).sum) (·.isSome) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    refine feed_bound (p := (· = .Dead)) ((dead_cost hw hB _ (hs m (.head _))).mono le_rfl ?_)
      (by rintro _ rfl; exact ih fun x hx => hs x (.tail _ hx)) (le_of_eq (by simp; ring))
    rintro _ rfl; exact ⟨_, _, rfl, rfl⟩

theorem feed_pairs_cost {k n} (b : List (Bytes × Digest)) (hb : ∀ io ∈ b, io.1.length < 2 ^ 31) :
    ∀ l sv, F.Good k k₀ k₁ n l sv → ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx)
      (b.map (fun io => (5#u8, [io.1, encD io.2])) ++ [(6#u8, [])]) (.Ready sv)).Bound w
      ((B.κ u α β .light + u * 137) * (b.length + 1) + B.lin u α * (b.map fun io => size [io.1, encD io.2]).sum +
        l * (B.κ u α β .test + B.σ u α β a 0)) (·.isSome) := by
  induction b with
  | nil =>
    intro l sv g
    refine feed_bound (p := fun _ => True) (n' := 0) ((serve_go_cost hw hB hX _ _ (.done g) ⟨by simp, by simp⟩
      (by decide)).mono le_rfl ?_) (fun _ _ => rfl) (by simp [kindOf', size, Budget.ρ])
    rintro _ ⟨_, _, rfl, -⟩; exact ⟨_, _, rfl, trivial⟩
  | cons io b ih =>
    intro l sv g
    have ih := ih fun io m => hb io (.tail _ m)
    have sh : Cost.Short [io.1, encD io.2] := ⟨by simp, by simpa [length_encD] using hb io (.head _)⟩
    rcases l with _ | l
    · refine feed_bound (p := fun s => ∃ sv, s = .Ready sv ∧ F.Good k k₀ k₁ n 0 sv)
        ((serve_go_cost hw hB hX _ _ (.late g) sh (by decide)).mono le_rfl ?_)
        (by rintro _ ⟨sv, rfl, g⟩; exact ih 0 sv g) (le_of_eq (by simp [kindOf', Budget.ρ]; ring))
      rintro _ ⟨_, _, rfl, g⟩; exact ⟨_, _, rfl, _, rfl, g⟩
    · refine feed_bound (p := fun s => ∃ sv, s = .Ready sv ∧ F.Good k k₀ k₁ n l sv)
        ((serve_go_cost hw hB hX _ _ (.pair g) sh (by decide)).mono le_rfl ?_)
        (by rintro _ ⟨sv, rfl, g⟩; exact ih l sv g) (by simp [kindOf', Budget.ρ]; ring_nf; omega)
      rintro _ ⟨_, _, rfl, g⟩; exact ⟨_, _, rfl, _, rfl, g⟩

variable (B u α β a) in
/-- The cost of judging a forgery with `np` pairs and `lo` bytes after `qE` evaluations. -/
def Budget.out (nMain qE np lo : ℕ) : ℕ := (B.κ u α β .light + u * 137) * (np + 2) + B.κ u α β .test + B.lin u α * lo +
  (qE * nMain + 1) * (B.κ u α β .test + B.σ u α β a 0)

/-- A short forgery with at most `np` pairs and `lo` bytes. -/
def OutOk {S : Suite} (o : S.H.Out → Bytes) (np lo : ℕ) (a : Option (WForgery S)) : Prop :=
  ∃ x, a = some x ∧ ShortOut x ∧ x.2.length ≤ np ∧ ((omuOut o x).map (size ·.2)).sum ≤ lo

variable {A : Bytes → timed.Adv (WOQ (C.full c kc)) WOR (Option (WForgery (C.full c kc)))} {T qE np lo : ℕ}
  (hq : qE < 2 ^ 64) (hT : ∀ b, (A b).Bound (B.call u α β a) T (OutOk (S := C.full c kc) encD np lo))
  (hE : ∀ b, (A b).Cost wServe qE)
include hq hT hE

theorem cont_cost {s r} (i : F.Idle k₀ k₁ qE qE (some s)) :
    (cont cx cf dec enc (S := C.full c kc) encD A (s, r)).Bound w (T + B.out u α β a P.nMain qE np lo) (·.isSome) := by
  refine Bound.map (P := (·.isSome)) (Bound.bind (Bound.sim (v := wServe) (F.Idle k₀ k₁ qE)
    (fun q s m => answer_cost hw hB hX hq q m s) ?_ (hT _) (hE _) i) ?_ le_rfl) _ fun _ h => by simpa using h
  · rintro m m' s e (⟨h1, h2⟩ | ⟨k, sv, n, h1, h2, h3⟩)
    exacts [.inl ⟨h1, by omega⟩, .inr ⟨k, sv, n, h1, by omega, h3⟩]
  rintro ⟨_, s⟩ ⟨⟨⟨info, l⟩, rfl, h1, h2, h3⟩, ⟨rfl, -⟩ | ⟨k, sv, n, rfl, hn, g⟩⟩
  · refine (feed_dead hw hB _ ?_).mono ?_ fun _ h => h
    · simp only [omuOut, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
      exact ⟨⟨by simp, by simpa using h1.1⟩, fun io m => ⟨by simp, by simpa [length_encD io.2] using h1.2 io m⟩,
        ⟨by simp, by simp⟩, by simp⟩
    · have : (omuOut (S := C.full c kc) encD (info, l)).length ≤ np + 2 := by simpa [omuOut] using h2
      have := Nat.mul_le_mul_left (B.κ u α β .light) this
      have := Nat.mul_le_mul_left (B.lin u α) h3
      simp only [Budget.out, add_mul]; omega
  · refine feed_bound (p := fun s => ∃ sv, s = .Ready sv ∧ F.Good k k₀ k₁ n (n * P.nMain + 1) sv)
      ((serve_go_cost hw hB hX _ _ (.tag g (by omega)) ⟨by simp, by simpa using h1.1⟩ (by decide)).mono le_rfl ?_)
      (by rintro _ ⟨sv, rfl, g⟩; exact feed_pairs_cost hw hB hX l h1.2 _ sv g) ?_
    · rintro _ ⟨_, _, rfl, g⟩; exact ⟨_, _, rfl, _, rfl, g⟩
    · have e : size [info] + (l.map fun io => size [io.1, encD io.2]).sum ≤ lo := by
        simpa [omuOut, Function.comp_def, show size [] = 0 from rfl] using h3
      have k : ∀ {κ κ' L s s' z y n' : ℕ}, s + s' ≤ lo → z ≤ np → n' ≤ qE * P.nMain →
          κ' + L * s + (1 - 1) * B.σ u α β a 0 + 0 + u * (137 + 0 * 2 ^ 17) + ((κ + u * 137) * (z + 1) + L * s' + (n' + 1) * y) ≤
          (κ + u * 137) * (np + 2) + κ' + L * lo + (qE * P.nMain + 1) * y := by
        intro κ κ' L s s' z y n' e1 e2 e3
        have := Nat.mul_le_mul_left L e1
        have := Nat.mul_le_mul_left (κ + u * 137) (show z + 1 + 1 ≤ np + 2 by omega)
        have := Nat.mul_le_mul_right y (show n' + 1 ≤ qE * P.nMain + 1 by omega)
        simp only [mul_add L, mul_add (κ + u * 137) (z + 1) 1] at *
        omega
      exact k e h2 (Nat.mul_le_mul_right _ (by omega))

omit hX hq hT hE in
theorem puts_cost {st} {p : publish.Published} (h1 : p.entries.val.length ≤ 2 ^ 23)
    (h2 : ∀ e ∈ p.entries.val, e.1.val.length ≤ 2 ^ 24) (h3 : p.pk.val.length ≤ 2 ^ 25) (d : ℕ) :
    ∀ i x j, i + d = p.entries.val.length → d ≤ j → Put st p i x.1 x.2 →
      ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) j x).Bound w
        (d * (α * 2 ^ 24 + β + B.κ u α β .small) + u * (2 ^ 25 + 1))
        fun o => ∃ r, o = some (.Ready (server st ⟨p.key, st.k1, .Empty, .Empty, .Empty⟩), r) := by
  induction d with
  | zero =>
    rintro i ⟨ph, ac⟩ j e - h
    obtain ⟨m, rfl, rfl, e'⟩ := (dif_neg (by omega)).mp h
    refine return_cost hw _ _ _ ?_ ⟨_, rfl⟩
    rw [e', zero_mul, zero_add]
    exact Nat.mul_le_mul_left _ (by simp [size, length_bytesV]; omega)
  | succ d ih =>
    rintro i ⟨ph, ac⟩ j e hj h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hi : i < p.entries.val.length := by omega
    obtain ⟨i', rfl, e1, rfl⟩ := (dif_pos hi).mp h
    have l := h2 _ (List.getElem_mem hi)
    have g := go_cost hw (dec := dec) (enc := enc) (s := .Putting st p i') (o := 0#u8) (ms := []) (ws := []) (r := 0)
      ⟨by simp, by simp⟩ (by simp) hB.fuel (fun m v e e' => hB.pub _ _ _ _ (e' ▸ .putting h1 h2 h3) (e ▸ ⟨by simp, by simp⟩))
      (p := fun x => Put st p i'.val x.1 x.2) (fun O m v _ _ => putting_spec st p i')
      fun x hx => ih (i + 1) x j (by omega) (by omega) (e1 ▸ hx)
    refine Bound.bind (n := α * 2 ^ 24 + β) (P := (· = some ())) (((Bound.ask _).mono ((hw.put _ _
      (by rw [length_bytesV]; omega)).trans ?_) fun _ h => h).map _ fun _ _ => rfl) (by rintro _ rfl; exact g) ?_
    · rw [length_bytesV]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _
    · simp [kindOf', size, add_mul]; omega

omit hB hX hq hT hE in
theorem words_cost (n) : ((tableEnv (omuProgram cf cx) dec enc).words n).Bound w (u * n) (·.length = n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Env.words]
    exact Bound.bind (n := u) ((Bound.ask _).mono hw.word fun _ h => h)
      (fun _ _ => ih.map _ fun _ h => by simp [h]) (by rw [mul_add]; omega)

variable (B u α β) in
/-- The cost of publishing a key with `n` words of coins. -/
def Budget.start (n : ℕ) : ℕ := 5 * B.κ u α β .small + B.κ u α β .publish + 2 * (u * n) +
  (2 ^ 23 * (α * 2 ^ 24 + β + B.κ u α β .small) + u * (2 ^ 25 + 1))

/-- `Dead`, or `Ready` in the first state. -/
def Links.First (F : Links wf h f) (k₀ : P.F) (k₁ : Fin P.e → P.F) (o : Option (omu.Phase × List Bytes)) : Prop :=
  ∃ s r, o = some (s, r) ∧ ∀ q, F.Idle k₀ k₁ q q (some s)

omit hX hq hT hE in
theorem coins_cost (ok : ConfOk (kc := kc) cf) {st} (hst : Reduce.StartRep wf st k₀ k₁ M mat) (d : ℕ) :
    ∀ (cs : alloc.vec.Vec (alloc.vec.Vec U64)) (ws : List Word) j, cs.val.length + d = 4 → 2 ^ 23 + d < j →
      cs.val.map (·.val.length) ++ [ws.length] = (partsOf C c kc cf).sizes.take (cs.val.length + 1) →
      ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) j (.Coins st cs) false (0#u8, []) ws).Bound w
        (d * B.κ u α β .small + B.κ u α β .publish + u * ws.length +
          2 * (u * ((partsOf C c kc cf).sizes.drop (cs.val.length + 1)).sum) +
          (2 ^ 23 * (α * 2 ^ 24 + β + B.κ u α β .small) + u * (2 ^ 25 + 1))) (F.First k₀ k₁) := by
  have sz : ∀ n ∈ (partsOf C c kc cf).sizes, n < 2 ^ 31 := by
    have := ok.fit; simp only [Consts.parts, List.forall_mem_cons]; simp; omega
  have short : ∀ {cs : alloc.vec.Vec (alloc.vec.Vec U64)} {ws : List Word}, cs.val.map (·.val.length) ++ [ws.length] =
      (partsOf C c kc cf).sizes.take (cs.val.length + 1) → ws.length < 2 ^ 31 :=
    fun e => sz _ (List.mem_of_mem_take (by rw [← e]; simp))
  have s0 : Cost.Short [] := ⟨by simp, by simp⟩
  induction d with
  | succ d ih =>
    intro cs ws j e hj hl
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have lt : cs.val.length + 1 < (partsOf C c kc cf).sizes.length := by change _ < 5; omega
    refine (go_cost hw (r := 0) s0 (short hl) hB.fuel
      (fun m v e1 e2 => hB.pub _ _ _ _ (e2 ▸ .coins hst (by omega) hl) (e1 ▸ s0))
      (p := fun x => ∃ (cs' : alloc.vec.Vec (alloc.vec.Vec U64)) (n : Usize), x = (.Coins st cs', .Draw n false) ∧
        cs'.val.map (·.val.length) = cs.val.map (·.val.length) ++ [ws.length] ∧
        (partsOf C c kc cf).sizes[cs.val.length + 1] = n.val)
      (fun O m v _ e2 => WP.spec_mono (@step_coins _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hasher.oracle O) F ok st cs _ m v (by omega))
        ?_) (n := d * B.κ u α β .small + B.κ u α β .publish +
          2 * (u * ((partsOf C c kc cf).sizes.drop (cs.val.length + 1)).sum) +
          (2 ^ 23 * (α * 2 ^ 24 + β + B.κ u α β .small) + u * (2 ^ 25 + 1))) ?_).mono ?_ fun _ h => h
    · rintro ⟨_, _⟩ ⟨cs', n, rfl, e3, rfl, e4⟩
      exact ⟨cs', n, rfl, by simp [e3, ← e2, wordsV], (List.getElem?_eq_some_iff.1 e4).2⟩
    · rintro _ ⟨cs', n, rfl, e3, e4⟩
      have l' : cs'.val.length = cs.val.length + 1 := by simpa using congrArg List.length e3
      refine (words_cost hw n.val).bind (fun ws' l => (ih cs' ws' j (by omega) (by omega) ?_).mono
        (le_of_eq (by rw [l])) fun _ h => h) ?_
      · rw [l', List.take_succ_eq_append_getElem lt, ← hl, e3, e4, l]
      · rw [l', List.drop_eq_getElem_cons lt, e4, List.sum_cons, mul_add u n.val]; omega
    · simp only [kindOf', if_neg (show ¬ cs.val.length = 4 by omega), size, add_mul]; simp; omega
  | zero =>
    intro cs ws j e hj hl
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have l4 : cs.val.length = 4 := e
    refine (go_cost hw (r := 0) s0 (short hl) hB.fuel
      (fun m v e1 e2 => hB.pub _ _ _ _ (e2 ▸ .coins hst (by omega) hl) (e1 ▸ s0))
      (p := fun x => (∃ m, x = (.Dead, .Return m) ∧ ofMsg m = []) ∨ ∃ p : publish.Published,
        p.entries.val.length ≤ 2 ^ 23 ∧ (∀ e ∈ p.entries.val, e.1.val.length ≤ 2 ^ 24) ∧ p.pk.val.length ≤ 2 ^ 25 ∧
        Put st p 0 x.1 x.2 ∧ ∃ k, F.Good k k₀ k₁ 0 0 (server st ⟨p.key, st.k1, .Empty, .Empty, .Empty⟩))
      (fun O m v _ e2 => ?_) (n := 2 ^ 23 * (α * 2 ^ 24 + β + B.κ u α β .small) + u * (2 ^ 25 + 1)) ?_).mono ?_
      fun _ h => h
    · let _ := Hashing.oracle O
      obtain ⟨r, -, hs⟩ := step_publish (F := F) ok O hst cs 0#u8 m v (by
        rw [l4] at hl; simpa [← e2, wordsV, Consts.parts] using hl)
      refine WP.spec_mono hs ?_
      rintro ⟨_, _⟩ (⟨-, m, rfl, rfl, e⟩ | ⟨p, ⟨pk, π, E⟩, -, hp, hx⟩)
      · exact .inl ⟨m, rfl, e⟩
      · obtain rfl : pk.mat = mat := hp.mat_eq
        refine .inr ⟨p, hp.count, hp.short, hp.pkLen, hx, ⟨pk, π, digestV p.key.kid, M⟩,
          ⟨(fun _ => 0, fun _ _ => none, []), ⟨.of (O := O) ?_, hst.k0⟩, fun _ => le_rfl⟩, .inl rfl⟩
        exact (WP.spec_ok (⟨p.key, st.k1, .Empty, .Empty, .Empty⟩ : serve.State)).1 (begin_spec (E := F.env O)
          (k := ⟨pk, π, digestV p.key.kid, M⟩) (extLink F.ha (F.L O) (F.ok _) 0 (.pure 0)) hp.key hst.k1)
    · rintro x (⟨m, rfl, e⟩ | ⟨p, h1, h2, h3, h4, k, g⟩)
      · exact return_cost hw _ _ _ (by simp [e, size]) ⟨_, _, rfl, fun _ => .inl ⟨rfl, le_rfl⟩⟩
      · refine (puts_cost hw hB h1 h2 h3 _ 0 x j (zero_add _) (by omega) h4).mono
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _) ?_
        rintro _ ⟨r, rfl⟩; exact ⟨_, _, rfl, fun q => .inr ⟨k, _, 0, rfl, by omega, g⟩⟩
    · simp only [kindOf', if_pos l4, size]; simp

omit hX hq hT hE in
theorem start_cost (ok : ConfOk (kc := kc) cf) {st} (hst : Reduce.StartRep wf st k₀ k₁ M mat) {j} (hj : 2 ^ 24 ≤ j) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) j (.Undone st) false (0#u8, []) []).Bound w
      (B.start u α β (partsOf C c kc cf).sizes.sum) (F.First k₀ k₁) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have s0 : Cost.Short [] := ⟨by simp, by simp⟩
  refine (go_cost hw (r := 0) (ws := []) s0 (by simp) hB.fuel
    (fun m v e1 e2 => hB.pub _ _ _ _ (e2 ▸ .undone hst) (e1 ▸ s0))
    (fun O m v _ _ => @step_undone _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hasher.oracle O) F ok st _ m v)
    (n := 4 * B.κ u α β .small + B.κ u α β .publish + 2 * (u * (partsOf C c kc cf).sizes.sum) +
      (2 ^ 23 * (α * 2 ^ 24 + β + B.κ u α β .small) + u * (2 ^ 25 + 1))) ?_).mono ?_ fun _ h => h
  · rintro ⟨_, _⟩ ⟨n, rfl, rfl, e⟩
    have e : num(digestWords) = n.val := Option.some.inj e
    refine (words_cost hw n.val).bind (fun ws l => (coins_cost hw hB ok hst 4 (alloc.vec.Vec.new _) ws j rfl (by omega)
      (by rw [l, ← e]; rfl)).mono (le_of_eq (by rw [l])) fun _ h => h) ?_
    rw [show (partsOf C c kc cf).sizes.sum = num(digestWords) + ((partsOf C c kc cf).sizes.drop (0 + 1)).sum from rfl, mul_add u num(digestWords), ← e]
    exact le_of_eq (by simp only [show (alloc.vec.Vec.new (alloc.vec.Vec U64)).val.length = 0 from rfl]; ring)
  · simp [Budget.start, kindOf', size]; omega

/-- **The cost from `Undone` on.** -/
theorem undone_cost (ok : ConfOk (kc := kc) cf) {st} (hst : Reduce.StartRep wf st k₀ k₁ M mat) {j} (hj : 2 ^ 24 ≤ j) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) j (.Undone st) false (0#u8, []) [] >>=
      rest cx cf dec enc A).Bound w
      (B.start u α β (partsOf C c kc cf).sizes.sum + (T + B.out u α β a P.nMain qE np lo)) (·.isSome) :=
  (start_cost hw hB ok hst hj).bind (by rintro _ ⟨s, r, rfl, i⟩; exact cont_cost hw hB hX hq hT hE (i _)) le_rfl

theorem dead_rest_cost : (rest cx cf dec enc A (some (.Dead, []))).Bound w (T + B.out u α β a P.nMain qE np lo)
    (·.isSome) := cont_cost hw hB hX hq hT hE (.inl ⟨rfl, le_rfl⟩)

variable (B u α β a) in
/-- The cost of serving an adversary's calls. -/
def Budget.calls (slots t qH qE qV l : ℕ) : ℕ := u * t + (B.κ u α β .light + u * 137) * qH +
  (B.κ u α β .light + B.κ u α β .request + B.κ u α β .reply + slots * B.σ u α β a 1 + u * (137 + 2 ^ 17)) * qE +
  (B.κ u α β .light + B.κ u α β .test + B.σ u α β a 0 + u * 137) * qV + B.lin u α * l

omit hw hB hX hq hT hE in
theorem call_bound {t qH qV l pk} (h1 : Ticks (A pk) t) (h2 : Final.Model.Hashes (A pk) qH) (h3 : Final.Model.Calls (A pk) WOQ.wE qE)
    (h4 : Final.Model.Calls (A pk) WOQ.wV qV)
    (h5 : (omuCodec (S := C.full c kc) encD).Writes (omuOut (S := C.full c kc) encD) (A pk) l) :
    (A pk).Bound (B.call u α β a) (B.calls u α β a (P.nMain + P.nChk) t qH qE qV l)
      (OutOk (S := C.full c kc) encD (l / num(digestBytes + 2)) l) := by
  refine (Comp.Bound.guard h5 (((((h1.smul u).add (h2.smul _)).add (h3.smul _)).add (h4.smul _)).add
    (h5.cost.smul _)) ?_).mono le_rfl ?_
  · have k : ∀ m : List Bytes, (open Classical in if Cost.Short m then size m else l + 1) ≤ l →
        (open Classical in if Cost.Short m then size m else l + 1) = size m := fun m e => by
      split at e
      exacts [if_pos ‹_›, by omega]
    rintro ((n | b) | ⟨i, r⟩ | ⟨i, x, y⟩) e
    · exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
    all_goals
      have := k _ e
      simp only [Sum.elim_inl, Sum.elim_inr, this, Budget.call, WOQ.wE, WOQ.wV]
      simp [omuCodec, size, add_assoc]
    · exact Nat.le_add_left _ _
    · rw [length_encD y]; exact Nat.le_add_left _ _
  · rintro _ ⟨x, rfl, s, e⟩
    refine ⟨x, rfl, ⟨(s (4#u8, [x.1]) (by simp [omuOut])).2 _ (by simp), fun io hio =>
      (s (5#u8, [io.1, encD io.2]) (by
        simp only [omuOut, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
        exact .inr (.inl ⟨io, hio, rfl⟩))).2 _ (by simp)⟩, ?_, e⟩
    have : ∀ b : List (Bytes × Digest), b.length * num(digestBytes + 2) ≤ (b.map fun io => size [io.1, encD io.2]).sum := fun b => by
      induction b with
      | nil => rfl
      | cons io b ih => simp [size, length_encD] at ih ⊢; omega
    refine (Nat.le_div_iff_mul_le (by decide)).2 ((this x.2).trans (le_trans ?_ e))
    simp [omuOut, Function.comp_def]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

omit hw hX hq hT hE in
theorem Links.Within.fine (k) : F.Fine cf k k₀ k₁ := fun _ _ _ _ _ _ _ _ O i s =>
  (hB.serve _ _ _ _ _ _ _ _ _ i s O).2.1.trans (hB.fuel _)

omit hw hX hq hT hE in
theorem Links.Within.pubFine : PubFine c kc wf cf k₀ k₁ M mat := fun _ _ _ _ O i s =>
  (hB.pub _ _ _ _ i s O).2.1.trans (hB.fuel _)

omit hB hq hT hE in
/-- **The second half of the driver**, under the hypotheses of the specification on the adversary. -/
theorem back_cost (ok : ConfOk (kc := kc) cf) (hB : ∀ k₀ k₁ M mat, F.Within cf k₀ k₁ M mat B) {t qH qV l}
    (hq : qE < 2 ^ 64) (h1 : ∀ pk, Ticks (A pk) t) (h2 : ∀ pk, Final.Model.Hashes (A pk) qH)
    (h3 : ∀ pk, Final.Model.Calls (A pk) WOQ.wE qE) (h4 : ∀ pk, Final.Model.Calls (A pk) WOQ.wV qV)
    (h5 : ∀ pk, (omuCodec (S := C.full c kc) encD).Writes (omuOut (S := C.full c kc) encD) (A pk) l) {Φ}
    (hΦ : B.start u α β (partsOf C c kc cf).sizes.sum + (B.calls u α β a (P.nMain + P.nChk) t qH qE qV l +
      B.out u α β a P.nMain qE (l / num(digestBytes + 2)) l) ≤ Φ) :
    (∀ st k₀ k₁ M mat, Reduce.StartRep wf st k₀ k₁ M mat → ∀ n ≥ 2 ^ 24,
      ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n (.Undone st) false (0#u8, []) [] >>=
        rest cx cf dec enc A).Bound w Φ (·.isSome)) ∧
    (rest cx cf dec enc A (some (.Dead, []))).Bound w Φ (·.isSome) :=
  have hT := fun pk => call_bound (B := B) (u := u) (α := α) (β := β) (a := a) (h1 pk) (h2 pk) (h3 pk) (h4 pk) (h5 pk)
  have hE := fun pk => (tame_bound h5 h3 pk).cost
  ⟨fun _ _ _ _ _ hst _ hn => (undone_cost hw (hB _ _ _ _) hX hq hT hE ok hst hn).mono hΦ fun _ h => h,
    (dead_rest_cost hw (hB 0 0 0 ⟨0, 0, 0⟩) hX hq hT hE).mono (le_of_add_le_right hΦ) fun _ h => h⟩

omit hw hB hX hq hT hE in
theorem Budget.free (B : Budget) (n slots nMain t qH qE qV l np lo) :
    B.start 0 0 0 n + (B.calls 0 0 0 0 slots t qH qE qV l + B.out 0 0 0 0 nMain qE np lo) ≤ 0 := by
  simp [Budget.start, Budget.calls, Budget.out, Budget.κ, Budget.σ, Budget.lin]

omit hw hB hX hq hT hE in
theorem Budget.count (B : Budget) (n slots nMain t qH qE qV l np lo) :
    B.start 0 0 0 n + (B.calls 0 0 0 1 slots t qH qE qV l + B.out 0 0 0 1 nMain qE np lo) ≤
      slots * qE + qV + (qE * nMain + 1) := by
  simp [Budget.start, Budget.calls, Budget.out, Budget.κ, Budget.σ, Budget.lin]

end Sylvanite.Impl
