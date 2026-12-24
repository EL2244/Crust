import Aggregate.Statement.Lazy
import Aggregate.Proof.Quantum
import Aggregate.Proof.Bounds
/-! Reductions that read the table by calls have the advantages of those that draw it whole. -/
noncomputable section
namespace Aggregate.Lazy.Proof
open Classical Common Function Form
open Aggregate.Quantum (via_bind ans lazy_mean)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q Q' Q'' I E α β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-! ## Programs -/
@[simp] theorem via_ret (g : (x : Q) → Prog Q' R' (R x)) (a : α) : (Prog.ret a).via g = .ret a := rfl
@[simp] theorem via_draw (g : (x : Q) → Prog Q' R' (R x)) (μ : PMF β) (k : β → Prog Q R α) :
    (Prog.draw μ k).via g = .draw μ fun b => (k b).via g := rfl
@[simp] theorem via_call (g : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via g = g x := bind_ret _
@[simp] theorem via_sample (g : (x : Q) → Prog Q' R' (R x)) (μ : PMF β) : (sample μ).via g = sample μ := rfl
@[simp] theorem via_inside (g : (x : Q) → Prog Q' R' (R x)) (p : Closed α) : (inside p).via g = inside p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact x.elim
theorem via_via (h : (x : Q) → Prog Q' R' (R x)) (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) :
    (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => simp only [Prog.via, via_bind, ih]
theorem via_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) (s : σ) :
    (p.serve h s).via g = p.serve (fun x s => (h x s).via g) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b s)
  | ask x k ih => simp only [serve_ask, via_bind, ih]
theorem via_each (g : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α)
    (h : ∀ i, (f i).via g = .ret (v i)) : (each n f).via g = .ret v := by
  induction n with
  | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, bind_eq, pure_eq, via_bind, h, ret_bind, ih (fun i => f i.succ) (fun i => v i.succ) fun i => h _,
      via_ret]
    exact congrArg Prog.ret (Fin.cons_self_tail v)
theorem closed_serve (h : (x : Empty) → σ → Closed (Unit × σ)) (p : Closed α) (s : σ) :
    p.serve h s = p.bind fun a => .ret (a, s) := by
  simpa using serve_inside h p s
theorem aside_serve {C : Type} [Fintype I] [Fintype C] [Nonempty C] (h : (x : Q) → σ → Closed (R x × σ))
    (p : Reading Q R I C α) (s : σ) (f : α × σ → ℝ≥0∞) : wp ((aside (fun _ => unif C) p).serve h s) f =
      ∑' g, unif (I → C) g * wp ((p.via (ans g)).serve h s) f := by
  simp only [aside, map_eq, serve_bind, serve_ret, wp_bind, wp_ret]
  exact lazy_mean h f p (fun _ => none) s
theorem aside_closed {C : Type} [Fintype I] [Fintype C] [Nonempty C] (p : Reading Empty (fun _ => Unit) I C α)
    (f : α → ℝ≥0∞) : wp (aside (fun _ => unif C) p) f = ∑' g, unif (I → C) g * wp (p.via (ans g)) f := by
  have := aside_serve (fun x (_ : Unit) => x.elim) p () fun r => f r.1
  simpa only [closed_serve, wp_bind, wp_ret] using this
theorem aside_via {C : Type} (ν : I → PMF C) (p : Reading Q R I C α) (g : (x : Q) → Closed (R x)) :
    (aside ν p).via g = aside (Z := Empty) (V := fun _ => Unit) ν (p.via fun
      | .inl x => inside (g x) | .inr i => call (Sum.inr i)) := by
  suffices h : ∀ T, (p.serve (keeps ν) T).via g = (p.via (R' := Two (fun _ : Empty => Unit) fun _ => C) fun
      | .inl x => inside (g x) | .inr i => call (Sum.inr i)).serve (keeps ν) T by
    simp only [aside, map_eq, via_bind, via_ret, h]
  induction p with
  | ret a => intro T; rfl
  | draw μ k ih => intro T; exact congrArg (Prog.draw μ) (funext fun b => ih b T)
  | ask x k ih =>
    intro T
    cases x with
    | inl x => simp only [serve_ask, Prog.via, keeps, map_eq, via_bind, via_call, bind_assoc', ret_bind, ih,
        serve_bind, serve_inside, inside_closed]
    | inr i =>
      simp only [serve_ask, Prog.via, via_bind, ih, serve_bind, serve_call, keeps]
      cases T i <;> rfl
theorem tsum_map (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) : ∑' b, μ.map g b * f b = ∑' a, μ a * f (g a) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a) fun b hb => by simp [hb]]
  simp
theorem unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → ℝ≥0∞) :
    ∑' z, unif (α × β) z * f z = ∑' a, unif α a * ∑' b, unif β b * f (a, b) := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.tsum_prod', Fintype.card_prod, Nat.cast_mul, ← ENNReal.tsum_mul_left,
    ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]
theorem unif_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, unif α a * f (e a) = ∑' b, unif β b * f b := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq fun b => (Fintype.card β : ℝ≥0∞)⁻¹ * f b

/-- The test on the table `T`. -/
abbrev onTable (test : Prog I (fun _ => E) α) (T : I → E) : Closed α := test.via fun i => .ret (T i)
theorem onDemand_eq {S C : Type} [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] [Fintype I] (make : S → C → E)
    (test : Prog I (fun _ => E) Prop) : onDemand make test =
      (∑' k, unif S k * ∑' c, unif (I → C) c * wp (onTable test fun i => make k (c i)) ind).toReal := by
  simp only [onDemand, chance_eq, bind_eq, sample_bind, wp_draw, aside_closed, via_via, map_eq, via_bind, via_call, ans,
    ret_bind, via_ret]
theorem onDemand_unif [Fintype I] [Fintype E] [Nonempty E] (test : Prog I (fun _ => E) Prop) :
    onDemand (fun (_ : Unit) (x : E) => x) test = (∑' T, unif (I → E) T * wp (onTable test T) ind).toReal := by
  rw [onDemand_eq, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ## Counts -/
theorem calls_bind' {o : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : p.Calls o a)
    (hl : Leaves P p) (hf : ∀ x, P x → (f x).Calls o b) : (p.bind f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact calls_mono (hf x hl) (by omega)
  | draw μ k ih => exact fun x => ih x (h x) (hl x)
  | ask x k ih => exact ⟨h.1.trans (by omega), fun r => calls_mono (ih r (h.2 r) (hl r)) (by have := h.1; omega)⟩
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ x, Leaves P (f x)) :
    Leaves P (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw μ k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_serve {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (hp : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw μ k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind _ fun r => ih r.1 (hp r.1) r.2
theorem calls_via {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} {c : ℕ}
    (hg : ∀ x, (g x).Calls o' (c * (o x).toNat)) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) :
    (p.via g).Calls o' (c * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    exact calls_mono (calls_bind (hg x) fun r => ih r (hp.2 r)) (by rw [← mul_add, Nat.add_sub_cancel' hp.1])
theorem calls_aside {C : Type} (ν : I → PMF C) {p : Reading Q R I C α} {n : ℕ} (hp : p.Calls (·.isLeft) n) :
    (aside ν p).Calls (fun _ => true) n := by
  refine calls_bind (b := 0) (calls_serve (fun x T => ?_) hp _) fun _ => trivial
  cases x with
  | inl x => exact ⟨le_rfl, fun _ => trivial⟩
  | inr i => simp only [keeps]; split <;> first | trivial | exact fun _ => trivial
theorem calls_each {o : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 1) : (each n f).Calls o n := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_mono (calls_bind (h 0) fun _ => calls_bind (b := 0) (ih fun i => h _) fun _ => trivial) (by omega)
theorem calls_look [Nonempty E] {o : Q → Bool} {read : I → Prog Q R E} (h : ∀ i, (read i).Calls o 1) (l : List I) :
    (look read l).Calls o l.length := by
  induction l with
  | nil => trivial
  | cons i l ih => exact calls_mono (calls_bind (h i) fun _ => calls_bind (b := 0) ih fun _ => trivial) (by simp; omega)

/-! ## Runs -/
/-- The table on the listed places. -/
def only [Nonempty E] (T : I → E) : List I → I → E
  | [] => fun _ => choice inferInstance
  | i :: l => update (only T l) i (T i)
theorem only_eq [Nonempty E] (T : I → E) {l : List I} {i : I} (h : i ∈ l) : only T l i = T i := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    by_cases hj : i = j
    · simp [only, hj]
    · simp only [only, update_of_ne hj]
      exact ih ((List.mem_cons.1 h).resolve_left hj)
theorem look_via [Nonempty E] (g : (x : Q) → Prog Q' R' (R x)) {read : I → Prog Q R E} {T : I → E}
    (h : ∀ i, (read i).via g = .ret (T i)) (l : List I) : (look read l).via g = .ret (only T l) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [look, bind_eq, pure_eq, via_bind, h, ih, ret_bind, via_ret, only]

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  {P : Pointwise D} {names : F.Sub → List Place} (B : Reader F U)

theorem oracle_via {St : Type} (S : ProofSystem St) (g : (x : Q) → Prog Q' R' (R x))
    (q : Prog S.In (fun _ => S.Out) α) (log) : (q.serve S.oracle log).via g = q.serve S.oracle log := by
  rw [via_serve]
  congr 1
  funext c log
  simp only [ProofSystem.oracle, keeps]
  split <;> rfl
theorem oracle_serve {St : Type} (S : ProofSystem St) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (q : Prog S.In (fun _ => S.Out) α) (log) (v : σ) :
    (q.serve S.oracle log).serve h v = (q.serve S.oracle log).bind fun r => .ret (r, v) := by
  induction q generalizing log with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih =>
    simp only [serve_ask, serve_bind, ProofSystem.oracle, keeps]
    cases log x <;> simp [ih]
theorem host_via (g : (x : Q) → Prog Q' R' (R x)) (sk) (sign : Fin U → Bytes → Prog Q R (Option Γ.Sig))
    (salt : F.List' → Prog Q R F.Salt) (c : F.Call U) (v) : (host sk sign salt c v).via g =
      host sk (fun u m => (sign u m).via g) (fun l => (salt l).via g) c v := by
  cases c with
  | sign u m => simp only [host, bind_eq, pure_eq, via_bind, via_ret]
  | corrupt u => rfl
  | register l => simp only [host]; split <;> simp only [bind_eq, pure_eq, via_bind, via_ret]

theorem run_via (hL : Local names) (g : (x : Q) → Prog Q' R' (R x)) (keys s₀) {read : Place → Prog Q R D.Entry}
    {T : D.Table} (h : ∀ β, (read β).via g = .ret (T β)) (sign salt) :
    (run names B keys s₀ read sign salt).via g = (play B.whole.machine keys T s₀ (fun u m => (sign u m).via g)
      fun l => (salt l).via g).bind fun r => .ret (r, only T (names r.sub)) := by
  have first : ∀ (p : Prog ((F.Call U ⊕ Place) ⊕ F.proof.In) (Two (Two Call.Answer fun _ => D.Entry) fun _ => F.proof.Out)
      (F.Sub × F.proof.Pf)) log v, ((p.serve (keeps fun _ => unif F.proof.Out) log).serve
        (parties (fun u => (keys u).2) sign salt read) v).via g =
      ((p.via (fromTable T)).serve (keeps fun _ => unif F.proof.Out) log).serve (host (fun u => (keys u).2)
        (fun u m => (sign u m).via g) fun l => (salt l).via g) v := by
    intro p
    induction p with
    | ret a => intro log v; rfl
    | draw μ k ih => intro log v; exact congrArg (Prog.draw μ) (funext fun b => ih b log v)
    | ask x k ih =>
      intro log v
      rcases x with (c | β) | x
      · simp only [serve_ask, Prog.via, keeps, map_eq, call_bind, ask_bind, ret_bind, via_bind, host_via, ih, parties,
          fromTable]
      · simp only [serve_ask, Prog.via, keeps, map_eq, call_bind, ask_bind, ret_bind, via_bind, h, ih, pure_eq, parties,
          fromTable]
      · simp only [serve_ask, Prog.via, call_bind, keeps, fromTable]
        cases log x <;> simp only [pure_eq, map_eq, sample_bind, draw_bind, ret_bind, serve_draw, via_draw, ih]
  simp only [run, play, Adversary.machine, Reader.whole, bind_eq, pure_eq, via_bind, first, look_via g h, ret_bind,
    oracle_via, via_ret, serve_bind, oracle_serve, serve_ret, bind_assoc']
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨h1, h2, -⟩ := hL (only T (names r.1.1.1)) T r.1.1.1 fun β hβ => only_eq T hβ
  simp only [h1, h2]

theorem run_calls {o : Q → Bool} {t L : ℕ} (hB : B.Reads names t L) (keys s₀) {read : Place → Prog Q R D.Entry}
    {sign salt} (h0 : ∀ β, (read β).Calls o 1) (h1 : ∀ u m, (sign u m).Calls o 0) (h2 : ∀ l, (salt l).Calls o 0) :
    (run names B keys s₀ read sign salt).Calls o (t + L) := by
  refine calls_bind' (calls_serve (o := (·.isRight)) (fun x v => ?_) (calls_serve (fun x T => ?_) (hB _ s₀).1 _) _)
    (leaves_serve _ (leaves_serve _ (hB _ s₀).2 _) _) fun y hy => calls_mono (calls_bind (b := 0 + 0) (calls_look h0 _)
      fun T => calls_bind (calls_serve (o := fun _ => false) (fun c log => ?_) (n := 0) ?_ _) fun _ => trivial) (by omega)
  · cases x with
    | inl c => exact host_calls (o := fun _ => false) h1 h2 c v
    | inr β => exact calls_bind (b := 0) (h0 β) fun _ => trivial
  · rcases x with (c | β) | x
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [keeps]; split <;> first | trivial | exact fun _ => trivial
  · simp only [ProofSystem.oracle, keeps]; split <;> first | trivial | exact fun _ => trivial
  · generalize F.proof.verify _ _ = q
    induction q with
    | ret a => trivial
    | draw μ k ih => exact ih
    | ask x k ih => exact ⟨le_rfl, ih⟩

theorem gap_on (hP : P.Lawful) (test : Prog Place (fun _ => D.Entry) Prop) : D.gap (onTable test) = gap P.make test := by
  simp only [DigestScheme.gap, gap, onDemand_unif, onDemand_eq P.make, chance_eq, bind_eq, sample_bind, wp_draw, hP.1,
    tsum_map, unif_prod]

variable (aim : (Fin U → Γ.PK) → Place) (users : Fin U → Prop)
theorem tester_on (hP : P.Lawful) (hL : Local names) (good) :
    onTable (tester P names B aim users good) = Form.tester B.whole.machine aim users good := by
  funext T₀
  simp only [onTable, tester, Form.tester, bind_eq, pure_eq, via_bind, via_inside, inside_closed, via_sample, via_ret]
  refine congrArg _ (funext fun keys => congrArg _ (funext fun s => ?_))
  rw [run_via B hL _ keys s (T := D.shift (aim (pub keys)) T₀) fun β => by rw [hP.2]; rfl]
  simp only [bind_assoc', ret_bind, via_inside, via_sample, inside_closed]
  refine congrArg _ (funext fun r => ?_)
  rw [(hL _ _ _ fun β hβ => only_eq _ hβ).1]

theorem player_eq (hL : Local names) : player names B aim users = Form.player B.whole.machine aim users := by
  unfold player Form.player
  congr 1
  funext keys _ T s
  simp only [playing, bind_eq, pure_eq, via_bind, via_ret]
  rw [run_via B hL _ keys s (T := T) fun β => by simp [given]]
  simp only [bind_assoc', ret_bind, via_inside, via_call, given]

theorem forger_eq [Inhabited Γ.Sig] (hP : P.Lawful) (hL : Local names) (u) :
    Γ.euf .closed (Form.forger B.whole.machine aim users u) = Γ.euf .closed (forger P names B aim users u) := by
  have e : ∀ A, Γ.euf .closed A = chance _ := fun _ => rfl
  rw [e, e, chance_eq, chance_eq]
  congr 1
  simp only [Form.forger, forger, bind_eq, pure_eq, wp_bind, sample_bind, serve_draw, wp_draw, aside_serve, serve_bind,
    serve_inside, inside_closed, wp_ret, hP.1, tsum_map, unif_prod, forging, via_bind, via_inside, via_draw, via_ret,
    ← wp_tsum]
  refine congrArg _ (funext fun k => congrArg _ (funext fun made => tsum_congr fun x => congrArg _ (tsum_congr fun c =>
    congrArg _ (tsum_congr fun s => congrArg _ ?_))))
  rw [run_via B hL _ _ s (T := D.shift (aim (pub (update made u (k.1, (made u).2)))) fun β => P.make x (c β))
    fun β => by rw [hP.2]; rfl]
  simp only [serve_bind, wp_bind, serve_ret, wp_ret, via_sample, apply_ite (Prog.via (ans c)), via_call, via_inside, ans]
  refine congrArg _ (funext fun r => ?_)
  cases hy : r.1.target aim users _ with
  | none => rfl
  | some y =>
    simp only [Option.elim]
    rw [(hL _ _ _ fun β hβ => only_eq _ hβ).2.2 _ _ _ (target_spec aim users hy).2.1.2.1]

theorem same [Inhabited Γ.Sig] : Same P names B := by
  refine fun hP hL aim users good u => ⟨⟨by rw [← tester_on B aim users hP hL, gap_on hP],
    forger_eq B aim users hP hL u, by rw [player_eq B aim users hL]⟩, fun t L hB => ⟨?_, fun pk k => ?_, fun keys s => ?_⟩⟩
  · unfold tester
    simp only [bind_eq, sample_bind]
    exact calls_mono (calls_bind (b := t + L + 0) (calls_inside _ _) fun keys s => calls_bind (run_calls B hB _ _
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => calls_inside _ _) fun _ _ => trivial) fun _ => trivial) (by omega)
  · unfold forging
    simp only [bind_eq, sample_bind]
    refine calls_mono (calls_bind (b := t + L + 0) (calls_inside _ _) fun made s => calls_bind (run_calls B hB _ _
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun i m => ?_) fun _ _ => trivial) fun _ => trivial) (by omega)
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_inside _ _
  · exact calls_bind (b := 0) (run_calls B hB _ _ (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => calls_inside _ _)
      fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial

theorem bounds [Inhabited Γ.Sig] (hP : P.Lawful) {hides} (hh : ∀ test, gap P.make test ≤ hides test) :
    Bounds P names B hides := by
  intro n ε hL hn euf
  have s := fun aim users good u => (same B hP hL aim users good u).1
  refine ⟨fun addr hp => ⟨fun he => ?_, fun narrow hd hb hf hs => ?_⟩, fun he => ?_⟩
  · refine (Aggregate.Proof.twoLayer _ addr hp).trans (add_le_add (Aggregate.Proof.extraction _ n ε he hn)
      (Finset.sum_le_sum fun u _ => ?_))
    rw [(s _ _ _ u).1, (s _ _ ⊤ u).2.1, (s _ _ ⊤ u).2.2]
    exact add_le_add_left (add_le_add_left (hh _) _) _
  · refine (Aggregate.Proof.flatDigest _ addr hp hd narrow hb hf).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [(s _ _ _ u).1, (s _ _ ⊤ u).2.1]
    exact add_le_add (add_le_add_left (hh _) _) (add_le_add_left (Aggregate.Proof.soundness _ n ε _ hs hn) _)
  · refine (Aggregate.Proof.byPosition _).trans (add_le_add (Aggregate.Proof.extraction _ n ε he hn)
      (Finset.sum_le_sum fun a _ => ?_))
    rw [← tester_on B _ _ hP hL, gap_on hP, ← player_eq B _ _ hL, Finset.sum_congr rfl fun u _ => (s _ _ ⊤ u).2.1]
    exact add_le_add_left (add_le_add_left (hh _) _) _
end Aggregate.Lazy.Proof
