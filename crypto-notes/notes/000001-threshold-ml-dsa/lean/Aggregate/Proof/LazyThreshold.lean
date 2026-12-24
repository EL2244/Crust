import Aggregate.Statement.LazyThreshold
import Aggregate.Proof.Threshold
import Aggregate.Proof.Lazy
/-! The reduction for threshold signatures on three random oracles. -/
noncomputable section
namespace Aggregate.Silent.Proof
open Classical Common Common.Threshold Function Form Lazy.Proof
open Aggregate.Quantum (ans lazy_mean)
open scoped ENNReal
set_option linter.unusedSectionVars false

section Oracles
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
/-- Random oracles as a host with a table. -/
abbrev rom (ν : (z : Z) → PMF (V z)) (z : Z) (T : (z : Z) → Option (V z)) : Closed (V z × ((z : Z) → Option (V z))) :=
  keeps (Z := Empty) (V := fun _ => Unit) ν (.inr z) T
theorem random_wp (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (Env.random ν).Pr p = (wp (p.serve (rom ν) fun _ => none) fun r => ind r.1).toReal := by
  have : ∀ T, lazy ν p T True = wp (p.serve (rom ν) T) fun r => ind r.1 := by
    induction p with
    | ret a => intro T; simp [lazy, ind, eq_comm]
    | draw μ k ih => intro T; simp only [lazy, PMF.bind_apply, ih, serve_draw, wp_draw]
    | ask x k ih =>
      intro T
      simp only [lazy, serve_ask, wp_bind, keeps]
      cases T x with
      | some v => exact ih v T
      | none => simp only [PMF.bind_apply, ih, map_eq, sample_bind, wp_draw, wp_ret]
  rw [Env.Pr, Env.law_random, this]
theorem update_at {I : Type} (T : (z : Z) → Option (V z)) (e : I → Z) (he : Injective e) (x v) :
    (fun i => update T (e x) v (e i)) = update (fun i => T (e i)) x v := by
  funext i
  by_cases h : i = x
  · subst h; rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne (he.ne h)]
theorem update_off {I : Type} (T : (z : Z) → Option (V z)) (e : I → Z) {x} (h : ∀ i, e i ≠ x) (v) :
    (fun i => update T x v (e i)) = fun i => T (e i) := funext fun i => update_of_ne (h i) _ _
theorem rom_split (ν : (z : Z ⊕ Z') → PMF (Two V V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (f : α → ℝ≥0∞) (T) :
    wp (p.serve (rom ν) T) (fun r => f r.1) = wp ((p.serve (keeps fun z => ν (.inr z)) fun z => T (.inr z)).serve
      (rom fun z => ν (.inl z)) fun z => T (.inl z)) fun r => f r.1.1 := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [serve_draw, wp_draw, ih]
  | ask x k ih =>
    rcases x with x | x <;> simp only [serve_ask, serve_bind, wp_bind, keeps, map_eq, call_bind, serve_ret, wp_ret]
    · cases h : T (.inl x) with
      | some v => exact ih v T
      | none =>
        simp only [sample_bind, wp_draw, wp_ret, ih]
        refine tsum_congr fun v => congrArg _ ?_
        rw [update_at T Sum.inl Sum.inl_injective, update_off T Sum.inr fun _ => Sum.inr_ne_inl]
    · cases h : T (.inr x) with
      | some v => exact ih v T
      | none =>
        simp only [sample_bind, serve_draw, serve_ret, wp_draw, wp_ret, ih]
        refine tsum_congr fun v => congrArg _ ?_
        rw [update_at T Sum.inr Sum.inr_injective, update_off T Sum.inl fun _ => Sum.inl_ne_inr]
theorem rom_left (ν : (z : Z ⊕ Z') → PMF (Two V V' z)) (p : Prog Z V α) (f : α → ℝ≥0∞) (T) :
    wp ((p.via fun z => call (R := Two V V') (.inl z)).serve (rom ν) T) (fun r => f r.1) =
      wp (p.serve (rom fun z => ν (.inl z)) fun z => T (.inl z)) fun r => f r.1 := by
  rw [rom_split]
  generalize (fun z => T (.inr z)) = T', (fun z => T (.inl z)) = T
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [Prog.via, serve_draw, wp_draw, ih]
  | ask x k ih => simp only [Prog.via, call_bind, serve_ask, keeps, map_eq, wp_bind, ret_bind, ask_bind, ih]
end Oracles

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  {list : F.Sub → Option (Hashed F)} {names : F.Sub → List Place} {encode whole}
  (M : Model (hashing U list names encode whole)) (C : Finset (Fin U))
  (A : Threshold.Adversary (hashing U list names encode whole) (Forgery (types F U F.Salt)))

theorem via_inside' {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (p : Closed α) :
    (inside p : Prog Q R α).via g = inside p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact x.elim

/-- The mean over tables of a run on the two other oracles. -/
theorem on_tables (p : Prog (Oracle F) Answer Prop) : (Env.random uniform).Pr p = (∑' T, unif D.Table T *
    wp ((p.via (ans T)).serve (rom fun z => uniform (.inl z)) fun _ => none) fun r => ind r.1).toReal := by
  rw [random_wp, rom_split]
  exact congrArg _ (lazy_mean (rom fun z => uniform (F := F) (.inl z)) (fun r => ind r.1) p (fun _ => none) _)

theorem calls_reading {o : (F.Call U ⊕ Place) ⊕ F.proof.In → Bool} {mark : Move (hashing U list names encode whole) → Bool}
    (h0 : ∀ i, o (.inl (.inl (.corrupt i))) = false)
    (h1 : ∀ x, (o (.inr x)).toNat ≤ (mark (.oracle (.inl (.inl x)))).toNat)
    (h2 : ∀ i m run x, (o (.inl (.inl (.sign i m)))).toNat ≤ (mark (.step i run x)).toNat)
    (h3 : ∀ β, (o (.inl (.inr β))).toNat ≤ (mark (.oracle (.inr β))).toNat)
    (h4 : ∀ l : Hashed F, (o (.inl (.inl (.register l.1)))).toNat ≤ (mark (.oracle (.inl (.inr l)))).toNat)
    {c} (h5 : ∀ l, (o (.inl (.inl (.register l)))).toNat ≤ c) {n} (hA : ∀ x, (A x).Calls mark n) (pk s) :
    (reduceReading M C A pk s).Calls o (n + c) := by
  have start (l : List (Fin U)) : ((seize (F := F) pk l).via widen).Calls o 0 := by
    induction l with
    | nil => trivial
    | cons i l ih =>
      simp only [seize, party, bind_eq, ask_bind, ret_bind, Prog.via, widen, reach, Quantum.via_bind]
      exact ⟨by simp [h0], fun _ => calls_mono (calls_bind (a := 0) (b := 0) ih fun _ => trivial) (by simp)⟩
  refine calls_mono (calls_bind (b := n + (c + 0)) (start _) fun st => calls_bind (calls_serve (fun x w => ?_) (hA _) _)
    fun r => calls_bind ?_ fun _ => trivial) (by omega)
  · rcases x with ((x | l) | β) | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · exact ⟨h1 x, fun _ => trivial⟩
    · exact ⟨h4 l, fun _ => trivial⟩
    · exact ⟨h3 β, fun _ => trivial⟩
    · simp only [passes]
      split_ifs
      · refine calls_bind (b := 0) ?_ fun _ => trivial
        rcases x with (_ | _ | r | _ | _) | s <;> try trivial
        simp only [respond]
        split_ifs
        · exact ⟨h2 .., fun _ => trivial⟩
        · trivial
      · trivial
    · simp only [passes]
      split_ifs
      · exact ⟨by simp [h0], fun _ => trivial⟩
      · trivial
    · exact x.elim
  · unfold salted
    cases list r.1.sig.1
    · trivial
    · exact ⟨h5 _, fun _ => trivial⟩

/-- Some request has the text of the forgery, from another input. -/
def Clash (w : Log (hashing U list names encode whole)) (f : Forgery (types F U F.Salt)) : Prop :=
  ∃ i run r o n, .step i run (.inl (.sign r)) o n ∈ w.events ∧
    text encode whole f.origin.key (signers F f.sig.1) f.msg = text encode whole r.share.key r.signers r.msg ∧
    (f.origin.key, if whole then signers F f.sig.1 else ∅, f.msg) ≠ (r.share.key, if whole then r.signers else ∅, r.msg)

theorem split (goal : Goal (hashing U list names encode whole) (Forgery (types F U F.Salt))) :
    M.adv (.random uniform) C goal A ≤
      M.adv (.random uniform) C (fun f g => do pure ((← goal f g) ∧ ¬ Clash g.log f)) A + collides M C A := by
  simp only [Model.adv, collides, random_wp]
  rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _))]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
    (wp_le_one _ fun _ => ind_le_one _), ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _)⟩) ?_
  simp only [Model.game, finder, bind_eq, pure_eq, serve_bind, serve_ret, wp_bind, wp_ret, ← wp_add]
  refine wp_mono _ fun r => ?_
  by_cases h : Clash r.1.2.log r.1.1
  · refine (wp_le_one _ fun _ => ind_le_one _).trans (le_add_left (ind_true ?_).ge)
    obtain ⟨i, run, q, o, n, h1, h2, h3⟩ := h
    cases e : List.find? _ _ with
    | none => exact absurd (List.find?_eq_none.1 e _ (List.mem_filterMap.2 ⟨_, h1, rfl⟩)) fun a => a (decide_eq_true ⟨h3.symm, h2.symm⟩)
    | some x => simpa using List.find?_some e
  · exact le_add_right (wp_mono _ fun _ => ind_mono fun a => ⟨a, h⟩)

theorem widen_back {α : Type} (T : D.Table) (p : Calling F U α) :
    (p.via widen).via (Lazy.fromTable T) = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => cases x <;> exact congrArg (Prog.ask _) (funext ih)

theorem party_any {β : Type} (H : (c : F.Call U) → F.View U → Closed (c.Answer × F.View U)) (c log v) (k : c.Answer → β) (f) :
    wp (((party c).bind fun a => .ret (k a)).serve (behind (keeps fun _ => unif F.proof.Out) H) (log, v)) f =
      wp (H c v) fun r => f (k r.1, log, r.2) := by
  show wp (Prog.bind (Prog.bind (Prog.bind (H c v) _) _) _) f = _
  simp only [wp_bind]
  rfl

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨u, v, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem simulate (hL : Lazy.Local names) (hA : ∀ T l l' o, l ⊆ l' → F.admitted T l o → F.admitted T l' o) :
    M.adv (.random uniform) C (fun f g => do
      pure ((← M.unanswered (if whole then 4 else 1) f g) ∧ ¬ Clash g.log f)) A ≤
      advantage (reduceReading M C A).whole.machine := by
  rw [Model.adv, on_tables, advantage_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) ?_
  simp only [Model.game, Model.play, onTables, bind_eq, pure_eq, Quantum.via_bind, via_inside', serve_bind, serve_inside,
    inside_closed, wp_bind, wp_ret, sample_bind, via_draw, via_ret, serve_draw, wp_draw, serve_ret, ← wp_tsum]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
  simp only [play, Adversary.machine, Lazy.Reader.whole, reduceReading, bind_eq, pure_eq, Quantum.via_bind, widen_back,
    Lazy.Proof.via_serve, via_ret, wp_bind, wp_ret, serve_bind, serve_ret, oracle_behind, seize_eq, Finset.mem_toList]
  rw [serve_serve, serve_serve, serve_serve, wp_bind, wp_bind, wp_bind]
  -- a call for a salt and a registration keep the two tables alike
  have salt : ∀ (l : Hashed F) (tbl : (z : F.proof.In ⊕ Hashed F) → Option (Answer (.inl z))) (v : F.View U) g g',
      (∀ l : Hashed F, tbl (.inr l) = v.lists.lookup l.1) →
      (∀ σ tbl' ls, (fun c => tbl' (.inl c)) = (fun c => tbl (.inl c)) → (∀ l : Hashed F, tbl' (.inr l) = ls.lookup l.1) →
        (l.1, σ) ∈ ls → g (σ, tbl') ≤ g' (σ, { v with lists := ls })) →
      wp (rom (fun z => uniform (.inl z)) (.inr l) tbl) g ≤ wp (host (Q := Empty) (R := fun _ => Unit)
        (fun u => (keys u).2) (fun u m => Γ.sign (keys u).2 m) (fun _ => sample (unif F.Salt)) (.register l.1) v) g' := by
    intro l tbl v g g' h hg
    simp only [keeps, host, if_pos l.2, h l]
    cases e : v.lists.lookup l.1 with
    | some σ => exact hg σ tbl v.lists rfl h (lookup_mem e)
    | none =>
      simp only [map_eq, bind_eq, pure_eq, sample_bind, wp_draw, wp_ret]
      refine ENNReal.tsum_le_tsum fun σ => mul_le_mul_right (hg σ _ _ (update_off tbl Sum.inl (fun _ => Sum.inl_ne_inr) _)
        (fun l' => ?_) List.mem_cons_self) _
      by_cases a : l' = l
      · subst a; simp
      · rw [List.lookup_cons, beq_false_of_ne fun e => a (Subtype.ext e), ← h]
        exact congrFun (update_off tbl (fun _ : Unit => Sum.inr l') (fun _ e => a (Sum.inr.inj e)) _) ()
  refine serve_le (Rel := fun (a : Config (hashing U list names encode whole) ×
        ((z : F.proof.In ⊕ Hashed F) → Option (Answer (.inl z))))
      (b : Log (hashing U list names encode whole) × (F.proof.In → Option F.proof.Out) × F.View U) =>
      a.1.log = b.1 ∧ a.1.state = keys ∧ (fun c => a.2 (.inl c)) = b.2.1 ∧ a.1.log.pub = (pub keys, s) ∧
        Tied keys b.1 b.2.2 ∧ ∀ l : Hashed F, a.2 (.inr l) = b.2.2.lists.lookup l.1)
    (Bad := fun _ => False) (fun _ _ h => h.elim) ?_ _ (fun _ _ h => h.elim) ?_ _ _
    ⟨rfl, rfl, rfl, rfl, ⟨fun i hi => by simpa [Log.Corrupt] using hi, by simp, by simp, by simp [Log.Started]⟩,
      fun _ => rfl⟩
  · rintro x ⟨⟨w, st, z⟩, tbl⟩ ⟨_, _, v⟩ ⟨rfl, rfl, rfl, hp, ht⟩ g g' - hg
    rcases x with ((c | l) | β) | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · simp only [behind, Model.answer, passes, map_eq, Prog.via, ans, Lazy.fromTable, call_bind, serve_ask, serve_ret,
        pure_eq, keeps]
      cases tbl (.inl c) with
      | some y => exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht⟩
      | none =>
        simp only [sample_bind, serve_draw, serve_ret, draw_bind, ret_bind, wp_draw, wp_ret]
        refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right (hg _ _ _ ?_) _
        exact ⟨rfl, rfl, update_at tbl Sum.inl Sum.inl_injective c (some a), hp, ht.1, fun l =>
          (congrFun (update_off tbl Sum.inr (fun _ => Sum.inr_ne_inl) _) l).trans (ht.2 l)⟩
    · simp only [behind, Model.answer, map_eq, Prog.via, ans, call_bind, serve_ask, serve_ret, wp_bind, wp_ret]
      refine le_of_le_of_eq ?_ (party_any _ (.register l.1) _ v (·, w) fun a => g' (a.1.1, a.1.2, a.2)).symm
      exact salt l tbl v _ _ ht.2 fun σ tbl' ls e1 e2 _ => hg _ (_, tbl') (_, _, { v with lists := ls })
        ⟨rfl, rfl, e1, hp, ⟨ht.1.1, ht.1.2, ht.1.3, ht.1.4⟩, e2⟩
    · exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht⟩
    · simp only [behind, Model.answer, passes]
      split_ifs with hc
      swap
      · exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht⟩
      have keep : ∀ x' o n st', st' = st → x = x' → (n = [] ∨ ∃ s, n = [.signature s] ∧ x = .inr s) →
          g (some (o, n), ⟨w.add (.step i run x' o n), st', z⟩, tbl) ≤
            g' (some (o, n), w.add (.step i run x' o n), (fun c => tbl (.inl c)), v) := fun _ o n _ hs e hn => e ▸
        hg _ _ _ ⟨rfl, hs, rfl, hp, ht.1.step hc.2.2 rfl (fun _ h => .inl h) (hn.imp_right .inl), ht.2⟩
      have one : ∀ f : Unit → ℝ≥0∞, ∑' b, (pure () : PMF Unit) b * f b = f () := fun f => by
        rw [show (pure () : PMF Unit) = .pure () from rfl]; simp
      simp only [bind_eq, sample_bind, via_draw, serve_draw, draw_bind, wp_draw, one]
      rcases x with (_ | _ | r | _ | _) | s
      any_goals
        simp only [respond, map_eq, pure_eq, ret_bind, serve_ret, via_ret, wp_ret]
        first
          | exact keep _ none [] _ (same _ _) rfl (.inl rfl)
          | exact keep _ none _ _ (same _ _) rfl (.inr ⟨_, rfl, rfl⟩)
          | skip
      split_ifs with hr
      swap
      · simp only [ret_bind, serve_ret, via_ret, wp_ret]
        exact keep _ none [] _ (same _ _) rfl (.inl rfl)
      simp only [serve_bind, serve_inside, serve_ret, ret_bind, inside_closed, wp_bind, wp_ret, bind_assoc',
        Quantum.via_bind, via_inside', via_ret]
      refine le_of_le_of_eq ?_ (party_sign st (fun _ => sample (unif F.Salt)) i
        (text encode whole r.share.key r.signers r.msg) (fun c => tbl (.inl c)) v
        (·, [Note.release (τ := types F U F.Salt) ()])
        fun a => g' (some a.1, w.add (.step i run (.inl (.sign r)) a.1.1 a.1.2), a.2)).symm
      refine wp_mono _ fun a => hg _ _ (_, _, _) ⟨rfl, same _ _, rfl, hp, ht.1.step hc.2.2 rfl (fun y hy => ?_)
        (.inr (.inr ⟨r, rfl, rfl, hr.2⟩)), ht.2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inr ⟨r, rfl, rfl, rfl, hr.1, rfl⟩
      · exact .inl hy
    · simp only [behind, Model.answer, passes]
      split_ifs with hc
      · exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht.1.seize i, ht.2⟩
      · exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht⟩
    · exact x.elim
  · rintro f ⟨⟨w, st, z⟩, tbl⟩ ⟨_, _, v⟩ ⟨rfl, rfl, rfl, hp, ht⟩
    have loc := hL (Lazy.Proof.only T (names f.sig.1)) T f.sig.1 fun β hβ => only_eq T hβ
    have last : ∀ (tbl' : (z : F.proof.In ⊕ Hashed F) → Option (Answer (.inl z))) l ls, l ⊆ ls →
        wp (((F.proof.verify (F.stmt T s f.sig.1) f.sig.2).via fun c => call (Sum.inl c)).serve
          (rom fun z => uniform (.inl z)) tbl') (fun r => ind (((((r.1 ∧ F.admitted (only T (names f.sig.1)) l f.sig.1) ∧
            Meets encode whole f.origin.key f.msg f.sig.1) ∧ M.Protects w (strictAt (if whole then 4 else 1)) f.origin) ∧
            M.New w w.Answered true (if whole then 4 else 1) f) ∧ ¬ Clash w f)) ≤
        wp ((F.proof.verify (F.stmt T s f.sig.1) f.sig.2).serve F.proof.oracle fun c => tbl' (.inl c)) fun r =>
          ind (∃ u e, Run.Forges ⟨f.sig.1, r.1 ∧ F.admitted T ls f.sig.1, F.proof.extract r.2 (F.stmt T s f.sig.1) f.sig.2,
            { v with lists := ls }⟩ (pub st) u e) := fun tbl' l ls sub => by
      refine (rom_left (fun z => uniform (.inl z)) _ (fun a => ind (((((a ∧ _) ∧ _) ∧ _) ∧ _) ∧ _)) tbl').trans_le
        (wp_mono _ fun r => ind_mono ?_)
      rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h5, -⟩, h6⟩, h7⟩
      obtain ⟨u, e, a, b, c, d⟩ := fresh _ M ht.1 (congrArg Prod.fst hp) f
        (fun _ _ _ _ _ a b => not_not.1 fun c => h7 ⟨_, _, _, _, _, a, b, c⟩) h2 h5 (h6 _ .first)
      exact ⟨u, e, ⟨h0, hA _ _ _ _ sub ((loc.2.1 l).1 h1)⟩, a, b, c, d⟩
    simp only [Model.unanswered, Model.forged, Model.valid, bind_eq, pure_eq, Quantum.via_bind, via_ret, serve_bind,
      serve_ret, wp_bind, wp_ret, look_via (ans T) (T := T) (read := fun β => call (Sum.inr β)) fun _ => rfl,
      Lazy.Proof.via_via, show w.pub = _ from hp, loc.1, salted]
    cases list f.sig.1 with
    | none => exact last tbl [] v.lists (List.nil_subset _)
    | some l =>
      rw [serve_serve, wp_bind]
      refine le_of_le_of_eq ?_ (party_any _ (.register l.1) _ v (fun σ => [(l.1, σ)]) _).symm
      simp only [Option.elim, map_eq, Prog.via, ans, call_bind, serve_ask, serve_ret, wp_bind, wp_ret]
      exact salt l tbl v _ _ ht.2 fun σ tbl' ls e1 _ e3 => e1 ▸ last tbl' [(l.1, σ)] ls (by simpa using e3)

theorem onDemand : OnDemand F U := by
  intro list names encode whole M C A hL hA B
  refine ⟨(split M C A _).trans (add_le_add (simulate M C A hL hA) le_rfl), fun he => ?_, fun n hn pk T s => ?_,
    fun t L h pk s => ⟨?_, ?_⟩, fun n hn => ?_, fun c hc => ?_⟩
  · simp only [collides, random_wp, bind_eq, pure_eq, serve_bind, serve_ret, wp_bind, wp_ret]
    rw [show (fun r : (_ × _) × _ => ind (r.1.1 ≠ r.1.2 ∧ encode r.1.1 = encode r.1.2)) = fun _ => 0 from
      funext fun _ => ind_false fun h => h.1 (he h.2), wp_const, ENNReal.toReal_zero]
  · refine calls_mono (calls_via (c := 1) (o := (·.isRight)) (fun c => ?_) (calls_reading M C A (c := 0) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hn pk s)) (one_mul _).le
    rcases c with (c | β) | x <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · exact calls_reading M C A (c := 0) (fun _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun x => (h x).1) pk s
  · refine leaves_bind _ fun st => ?_
    have := leaves_serve (passes M pk) (h ((pk, s), st)).2 ⟨(pk, s), C.toList.map .corrupt⟩
    revert this
    generalize Prog.serve _ _ _ = p
    intro hp
    induction p with
    | ret a => exact leaves_bind (salted _ _ _) fun _ => hp
    | draw μ k ih => exact fun b => ih b (hp b)
    | ask x k ih => exact fun b => ih b (hp b)
  · exact calls_reading M C A (c := 0) (fun _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) hn
  · exact calls_reading M C A (fun _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) hc

theorem prefixed : Prefixed F U := by
  refine fun header hash code h64 hc => ⟨fun x => by simp [Silent.prefixed, h64, add_assoc], fun _ _ _ M C A => ?_⟩
  simp only [collides, random_wp, bind_eq, serve_bind, wp_bind, pure_eq, serve_ret, wp_ret]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _))
    (wp_mono _ fun ⟨⟨⟨k, b, m⟩, k', b', m'⟩, _⟩ => ind_mono fun ⟨hne, h⟩ => ?_)
  simp only [Silent.prefixed, List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨h1, rfl⟩ := List.append_inj h ((h64 _).trans (h64 _).symm)
  refine ⟨fun e => hne ?_, h1⟩
  cases hc e
  rfl
end Aggregate.Silent.Proof
