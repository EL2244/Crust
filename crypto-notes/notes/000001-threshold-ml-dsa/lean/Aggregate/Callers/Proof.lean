import Aggregate.Callers.Statement
import Aggregate.Proof.Extract
/-! A text parses in one way, and a framed index is a fresh pair. -/
noncomputable section
namespace Aggregate.Callers.Proof
open Classical Common Finset Form
set_option linter.unusedSectionVars false
variable {K : Type} {X : Texts K}

theorem length_bitmap (N S) : (bitmap N S).length = (N + 7) / 8 := List.length_ofFn
theorem bitmap_inj {N : ℕ} {S S' : Finset ℕ} (h : S ⊆ range N) (h' : S' ⊆ range N) (e : bitmap N S = bitmap N S') : S = S' := by
  have key : ∀ i < N, (i ∈ S ↔ i ∈ S') := fun i hi => by
    have a := congrArg Fin.val (congrFun (List.ofFn_injective e) ⟨i / 8, by omega⟩)
    have b := congrArg (Nat.testBit · (i % 8)) a
    simp only [Nat.testBit_ofBits_lt _ _ (Nat.mod_lt i (by decide : 0 < 8)), Nat.div_add_mod, decide_eq_decide] at b
    exact b
  ext i
  exact ⟨fun a => (key i (mem_range.1 (h a))).1 a, fun a => (key i (mem_range.1 (h' a))).2 a⟩
theorem header_inj {f f' : Fin 256} {c c' a a' : Bytes} (h : c.length ≤ 255) (h' : c'.length ≤ 255)
    (e : header f c ++ a = header f' c' ++ a') : f = f' ∧ c = c' ∧ a = a' := by
  simp only [header, List.cons_append, List.cons.injEq] at e
  have l : c.length = c'.length := by
    have := congrArg Fin.val e.2.1
    simp only [Fin.val_ofNat] at this
    omega
  exact ⟨e.1, List.append_inj e.2.2 l⟩
theorem bodies (hX : X.Lawful) {r r' : Request K} (h : r.Formed X) (h' : r'.Formed X) (c : r.ctx = r'.ctx) (p : r.pre = r'.pre)
    (e : r.body X = r'.body X) : r.Same r' ∨ r.Clash X r' := by
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hX.2.1, hX.2.1])
  by_cases k : X.code r.ctx r.com = X.code r'.ctx r'.com
  swap
  · exact .inr (.inl ⟨k, e1⟩)
  have com : r.com = r'.com := hX.1 r.ctx h.1.2.1 h'.1.2.1 (k.trans (by rw [c]))
  have sets := bitmap_inj h.2 (com ▸ h'.2)
  rw [← com] at e2
  by_cases w : r.com.whole
  swap
  · simp only [w, Bool.false_eq_true, if_false, List.nil_append] at e2
    exact .inl ⟨c, com, e2, p, fun a => absurd a w⟩
  by_cases s : r.com.short
  · simp only [w, s, if_true] at e2
    obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [hX.2.2.1, hX.2.2.1])
    by_cases b : bitmap r.com.list.length r.set = bitmap r.com.list.length r'.set
    · exact .inl ⟨c, com, e4, p, fun _ => sets b⟩
    · exact .inr (.inr (.inl ⟨com, w, s, b, e3⟩))
  · simp only [w, s, if_true, Bool.false_eq_true, if_false] at e2
    obtain ⟨e3, e4⟩ := List.append_inj e2 (by simp only [length_bitmap])
    exact .inl ⟨c, com, e4, p, fun _ => sets e3⟩
theorem parses : Parses X := by
  intro hX r r' h h' e
  unfold Request.text at e
  cases p : r.pre <;> cases p' : r'.pre <;> simp only [p, p', Option.elim] at e <;>
    obtain ⟨e1, e2, e3⟩ := header_inj h.1.1 h'.1.1 e <;> refine ⟨e2, ?_⟩
  · exact bodies hX h h' e2 (p.trans p'.symm) e3
  · exact absurd e1 (by decide)
  · exact absurd e1 (by decide)
  · obtain ⟨rfl, e4⟩ := List.append_inj e3 (by rw [(hX.2.2.2 _ (h.1.2.2 _ p)).1, (hX.2.2.2 _ (h'.1.2.2 _ p')).1])
    by_cases b : r.body X = r'.body X
    · exact bodies hX h h' e2 (p.trans p'.symm) b
    · exact .inr (.inr (.inr ⟨_, p, p', b, e4⟩))
theorem begins {r : Request K} {cs : Finset Bytes} (h : r.Formed X) (c : r.ctx ∈ cs) : Begins cs (r.text X) := by
  refine ⟨r.ctx, c, h.1.1, ?_⟩
  unfold Request.text
  cases r.pre
  · exact .inl (List.prefix_append _ _)
  · exact .inr (List.prefix_append _ _)

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {X : Texts Γ.PK}
  {kept : (Fin U → Γ.PK) → Fin U → Finset Bytes}
theorem leaves_bind {α β : Type} {P : α → Prop} {P' : β → Prop} {p : Closed α} {f : α → Closed β} (h : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p.bind f) := by
  induction p with
  | ret a => exact hf a h
  | draw μ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact x.elim
theorem leaves_all {α : Type} (p : Closed α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact x.elim
/-- Each signed string is the text of an approval, or begins with no constant of its key. -/
def Tied (X : Texts Γ.PK) (kept : Fin U → Finset Bytes) (log : List (Fin U × Request Γ.PK)) (v : F.View U) : Prop :=
  ∀ y ∈ v.signed, (∃ r, (y.1, r) ∈ log ∧ r.Formed X ∧ y.2 = r.text X) ∨ ¬ Begins (kept y.1) y.2
theorem tied {α : Type} (pk sk) (sign : Fin U → Bytes → Closed (Option Γ.Sig))
    (p : Prog (Move F U ⊕ F.proof.In) (Two Move.Answer fun _ => F.proof.Out) α) (log hashed) (v : F.View U) (h : Tied X (kept pk) log v) :
    Leaves (fun r => Tied X (kept pk) r.1.1.2 r.2) (((p.serve (rules X kept pk) log).serve (keeps fun _ => unif F.proof.Out) hashed).serve
      (host sk sign fun _ => sample (unif F.Salt)) v) := by
  induction p generalizing log hashed v with
  | ret a => exact h
  | draw μ k ih => exact fun b => ih b _ _ _ h
  | ask x k ih =>
    rcases x with (⟨u, r⟩ | ⟨u, m⟩ | u | l) | x
    · simp only [serve_ask, rules]
      split_ifs with c
      · simp only [ask_bind, ret_bind, serve_ask, keeps, map_eq, call_bind, host, bind_eq, pure_eq, bind_assoc']
        refine leaves_bind (leaves_all _) fun a _ => ih _ _ _ _ fun y hy => ?_
        rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl ⟨r, List.mem_cons_self, c.1, rfl⟩
        · exact (h y hy).imp_left fun ⟨r, a, b⟩ => ⟨r, List.mem_cons_of_mem _ a, b⟩
      · exact ih _ _ _ _ h
    · simp only [serve_ask, rules]
      split_ifs with c
      · exact ih _ _ _ _ h
      · simp only [ask_bind, ret_bind, serve_ask, keeps, map_eq, call_bind, host, bind_eq, pure_eq, bind_assoc']
        refine leaves_bind (leaves_all _) fun a _ => ih _ _ _ _ fun y hy => ?_
        rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr c
        · exact h y hy
    · exact ih _ _ _ _ h
    · simp only [serve_ask, rules, ask_bind, ret_bind, keeps, map_eq, call_bind, host]
      split
      · exact ih _ _ _ _ h
      · exact fun _ => ih _ _ _ _ h
    · simp only [serve_ask, rules, ask_bind, ret_bind, keeps]
      cases hashed x
      · exact fun _ => ih _ _ _ _ h
      · exact ih _ _ _ _ h

theorem ends_le_add (A : Caller F U) {P Q R : End F U → Prop} (h : ∀ e, P e → Q e ∨ R e) :
    ends X kept A P ≤ ends X kept A Q + ends X kept A R := by
  rw [ends, ends, ends, chance_eq, chance_eq, chance_eq, ← ENNReal.toReal_add (wp_ind_ne_top _) (wp_ind_ne_top _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨wp_ind_ne_top _, wp_ind_ne_top _⟩) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw, ← wp_add, ← ENNReal.tsum_add, ← mul_add]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (wp_mono _ fun r => wp_mono _ fun z => ?_) _) _
  generalize (⟨_, _, _, _, _, _⟩ : End F U) = e
  by_cases c : P e
  · exact (ind_le_one _).trans ((h _ c).elim (fun a => (ind_true a).symm.le.trans le_self_add)
      fun a => (ind_true a).symm.le.trans le_add_self)
  · exact (ind_false c).le.trans zero_le

theorem unforgeable : Unforgeable F U X := by
  intro hX kept A
  refine ⟨?_, fun n hn pk T s => ?_, fun n pk T s => ⟨fun hn => ?_, fun hn => ?_⟩, fun e he hw => ⟨he, ?_⟩⟩
  · rw [ends, ends, chance_eq, chance_eq, advantage_eq, ← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top
      (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) (wp_ind_ne_top _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
      (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _), wp_ind_ne_top _⟩) ?_
    simp only [onTables, play, Adversary.machine, reduce, bind_eq, pure_eq, map_eq, wp_bind, wp_ret, serve_bind, serve_ret,
      sample_bind, wp_draw, oracle_behind, inside_closed, ← wp_add, ← ENNReal.tsum_add, ← mul_add]
    refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
      (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (wp_leaves (tied _ _ _ _ _ _ _ (by simp [Tied])) fun r hr =>
        wp_mono _ fun z => ?_) _) _
    by_cases c : End.Clashes X ⟨pub keys, r.1.1.1.1, r.1.1.1.2.1, z.1 ∧ F.admitted T r.2.lists r.1.1.1.2.1, r.1.1.2, r.2.corrupt⟩
    · exact (ind_le_one _).trans ((ind_true c).symm.le.trans le_add_self)
    refine (ind_mono ?_).trans le_self_add
    rintro ⟨h0, i, hi, u, h4, h5, h6, h7⟩
    refine ⟨u, _, h0.1, h0.2.2.1 i hi _ h4, rfl, h5, fun hs => ?_⟩
    rcases hr _ hs with ⟨r', a, b, e⟩ | n
    · exact (parses hX _ _ h0.2.1 b e).2.elim (h7 r' a) fun k => c ⟨h0, _, a, e, k⟩
    · exact n (begins h0.2.1 h6)
  iterate 3
    first
      | refine calls_bind (b := 0) (calls_serve (fun x w => ?_) (hn pk T s) _) fun _ => trivial
      | refine calls_bind (b := 0) (calls_serve (fun x w => ?_) hn _) fun _ => trivial
    rcases x with (⟨u, r⟩ | ⟨u, m⟩ | u | l) | x <;> simp only [rules] <;> (try split_ifs) <;>
      first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  by_contra n
  exact absurd (he.2.2.2.trans (sum_le_sum_of_subset fun i hi => by
    rw [mem_filter]; exact ⟨he.2.1.2 hi, fun f => n ⟨i, hi, f⟩⟩)) (not_le.2 hw)

theorem recorded (Y : Reading F) : Recorded U X Y := by
  intro hX hY kept A
  refine (ends_le_add A (Q := fun e => e.Takes X Y ∧ ¬ e.Accepts X) fun e h => h.2.imp_left fun a => ⟨h.1, a⟩).trans
    (add_le_add ?_ (unforgeable hX kept A).1)
  rw [ends, chance_eq, unextracted, failure_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) ?_
  simp only [onTables, play, Adversary.machine, reduce, bind_eq, pure_eq, map_eq, wp_bind, wp_ret, serve_bind, serve_ret,
    sample_bind, wp_draw, oracle_behind, inside_closed]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (wp_mono _ fun r => wp_mono _ fun z => ind_mono ?_) _) _
  rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, n⟩
  refine ⟨h1, fun rel => n ?_⟩
  obtain ⟨b1, b2, b3⟩ := hY _ _ _ _ _ h1.2 rel
  dsimp only at h2 h4 h5 h6
  rw [h2] at b1 b2 b3
  rw [b1] at h5
  have mem : ∀ i ∈ r.1.1.1.1.set, ∃ x, r.1.1.1.1.com.list[i]? = some x ∧ (x.1, r.1.1.1.1.text X) ∈ F.asserts r.1.1.1.2.1 := fun i hi => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (h4 ▸ hi))
    exact h5 p hp ▸ b2 p hp
  refine ⟨h1, ⟨h3, fun i hi => ?_⟩, fun i hi pk ⟨w, hw⟩ => ?_, h6.trans (h4 ▸ b3)⟩
  · obtain ⟨x, a, -⟩ := mem i hi
    exact mem_range.2 (List.getElem?_eq_some_iff.1 a).1
  · obtain ⟨x, a, b⟩ := mem i hi
    cases hw.symm.trans a
    exact b
end Aggregate.Callers.Proof
