import Selection.Proof.Seeds.Zk
import Selection.Proof.Sdith.Rec
/-! The law of the simulator's output. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure)
variable {P : Params} {O' : Sig} {α : Type} {F : (q : O'.Q) → O'.R q}

theorem ex_det {p : Prog O' α} (hp : Deterministic p) (g) : ex F p g = g (ev F p) := Eval.ex_det hp g
theorem ex_vec_of [Enum α] {p : Prog O' α} (hp : ∀ g, ex F p g = avg g) (m g) : ex F (vec p m) g = avg g :=
  Eval.ex_vec hp m g
theorem ex_word (n) (g : Word n → Rat) : ex F (word n) g = avg g := by
  simp only [word, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits]; exact Reg.gf_mk g

variable (f : Fns P)

theorem ex_com (g) : ex f uniformCom g = avg g := by
  simp only [uniformCom, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits, avg_prod g]
theorem ex_masked (g) : ex f uniformMasked g = avg g := by
  simp only [uniformMasked, bind_eq, pure_eq, ex_bind, ex_pure, ex_vec_of (ex_word _), ex_word, avg_masked g]

/-- The simulator's output for given coins. -/
def simOut (pk : PK) (ch : Option (scheme P).Ch) (i : Indices P) (salt : Block) (z : List Block)
    (c : Vector Com P.tau) (y : Masked P) (free : Vector K 3) : (scheme P).Triple :=
  ((rebuilt f pk salt i z c y free).1, (rebuilt f pk salt i z c y free).2, shown ch z)

abbrev nodes (i : Indices P) : Prog (O P) (List Block) := mapList (fun _ => bits 128) i.cover

theorem ex_sim (pk ch g) : ex f (sim pk ch) g = (index ch).expect fun i => avg fun salt => ex f (nodes i) fun z =>
    avg fun c => avg fun y => avg fun free => g (simOut f pk ch i salt z c y free) := by
  simp only [sim, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits, ex_coinsOnly, ex_vec_of (ex_com f), ex_masked,
    ex_vec_of (ex_word _), ex_det (det_recompute ..), simOut]

theorem prob_sim (pk ch) (E : (scheme P).Triple → Prop) {_ : ∀ t, Decidable (E t)} :
    (scheme P).probOthers f (do let t ← sim pk ch; pure (decide (E t))) = ex f (sim pk ch) fun t => ind (E t) :=
  Eval.ex_bind (F := f) _ _ _ |>.trans (by
    simp only [Eval.ex_pure, decide_eq_true_eq, ind_ite]; rfl)

/-! Min-entropy -/

set_option exponentiation.threshold 384 in
theorem avg_free (p : Prop) (s₀ : Vector K 3) : avg (fun s => ind (p ∧ s = s₀)) = 1 / 2 ^ 384 * ind p := by
  simp only [ind_and, avg_mul_left, avg_ind_eq, card_vector, card_gf]
  rw [Rat.mul_comm]; congr 2

theorem minEntropy : MinEntropy := by
  intro P (f : Fns P) pk ch pub a
  rw [prob_sim, prob_sim, ex_sim, ex_sim]
  simp only [← expect_mul_left, ← ex_mul_left, ← avg_mul_left]
  refine expect_mono _ fun i => avg_mono fun salt => expect_mono _ fun z => avg_mono fun c => avg_mono fun y => ?_
  have (free : Vector K 3) : (simOut f pk ch i salt z c y free).1 = (simOut f pk ch i salt z c y default).1 := rebuilt_pub ..
  simp only [this, avg_const]
  rw [← avg_free _ (freeOf a)]
  exact avg_mono fun s => ind_mono fun ⟨h1, h2⟩ => ⟨h1, by rw [← h2]; exact (rebuilt_free ..).symm⟩

/-! Uniform lists with names -/

theorem ex_named_perm {p : Prog O' α} {l l' : List Nat} (h : l.Perm l') (hn : l.Nodup) (G : (Nat → Option α) → Rat) :
    ex F (mapList (fun _ => p) l) (fun xs => G fun v => (l.zip xs).lookup v) =
      ex F (mapList (fun _ => p) l') fun xs => G fun v => (l'.zip xs).lookup v := by
  induction h generalizing G with
  | nil => rfl
  | cons x _ ih =>
    simp only [ex_mapList_cons, List.zip_cons_cons, List.lookup_cons]
    exact ex_congr _ fun b => ih (List.nodup_cons.1 hn).2 fun φ => G fun v => match v == x with | true => some b | false => φ v
  | swap x y l =>
    have hne : y ≠ x := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    simp only [ex_mapList_cons, List.zip_cons_cons, List.lookup_cons]
    rw [ex_comm]
    refine ex_congr _ fun a => ex_congr _ fun b => ex_congr _ fun xs => congrArg G (funext fun v => ?_)
    by_cases h1 : v = x <;> by_cases h2 : v = y <;> simp_all [beq_false_of_ne]
  | trans h _ ih ih' => rw [ih hn, ih' (h.nodup_iff.1 hn)]

theorem ex_mapList_const (p : Prog O' α) (l : List Nat) (g : List α → Rat) :
    ex F (mapList (fun _ => p) l) g = ex F (vec p l.length) fun v => g v.toList := by
  rw [ex_vec_toList]
  generalize hl : List.range l.length = l'
  have : l.length = l'.length := by simp [← hl]
  clear hl
  induction l generalizing l' g with
  | nil => cases l' with | nil => rfl | cons => simp at this
  | cons a l ih =>
    cases l' with
    | nil => simp at this
    | cons b l' => simp only [ex_mapList_cons]; exact ex_congr _ fun _ => ih _ _ (by simpa using this)

theorem leafOf_inj {c c' θ θ'} (h : leafOf c θ = leafOf c' θ') : c = c' ∧ θ = θ' := by
  have := congrArg Vector.toList h
  simp only [leafOf, Vector.toList_append, Vector.toList_mk, List.cons_append, List.nil_append, List.cons.injEq] at this
  exact ⟨Prod.ext this.1 this.2.1, Vector.toList_inj.1 this.2.2⟩

theorem avg_leaves {n : Nat} (g : List (Blocks 128 11) → Rat) :
    avg (fun v : Vector (Blocks 128 11) n => g v.toList) =
      avg fun c : Vector Com n => avg fun θ : Vector (Blocks 128 9) n => g (List.zipWith leafOf c.toList θ.toList) := by
  rw [← avg_prod fun x : Vector Com n × Vector (Blocks 128 9) n => g (List.zipWith leafOf x.1.toList x.2.toList),
    ← avg_inj_card (fun x : Vector Com n × Vector (Blocks 128 9) n => Vector.zipWith leafOf x.1 x.2)]
  · simp
  · simp only [card_prod, card_vector, card_bitVec, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  · intro ⟨c, θ⟩ ⟨c', θ'⟩ h
    have (j) (hj : j < n) := leafOf_inj (by simpa using congrArg (·[j]) h : leafOf c[j] θ[j] = leafOf c'[j] θ'[j])
    exact Prod.ext (Vector.ext fun j hj => (this j hj).1) (Vector.ext fun j hj => (this j hj).2)

theorem expand_congr (salt) (z) {outs outs'} (h : ∀ v, outs.lookup v = outs'.lookup v) :
    expand (P := P) salt ⟨z, outs⟩ = expand salt ⟨z, outs'⟩ := by simp only [expand, h]

/-- Uniform streams give uniform masked values and free coefficients. -/
theorem avg_streams {pk w} (hk : KeyPair f pk w) (salt) (i : Indices P) (z c) (g : Pub P × Vector K 4 → Rat) :
    avg (fun θ => g (signed f pk w salt i z c θ)) = avg fun y => avg fun free => g (rebuilt f pk salt i z c y free) := by
  have := avg_inj_card _ card_answers (answers_inj f pk w salt i z c) fun x => g (rebuilt f pk salt i z c x.1 x.2.1)
  simp only [answers, rec_of_signer f pk w salt i z c hk] at this
  rw [this, avg_prod]
  exact avg_congr fun y => by rw [avg_prod]; simp

end Selection.Sdith
