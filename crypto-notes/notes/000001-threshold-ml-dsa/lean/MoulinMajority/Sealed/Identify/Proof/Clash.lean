import MoulinMajority.Sealed.Identify.Proof.ClashTally
import MoulinMajority.Sealed.Proof.World
import MoulinMajority.Sealed.Proof.CountsStep
import Common.Hops.Proof.Logged
import MoulinMajority.Proof.LinkFindSmall
import Moulin.Proof.Uniform
/-! # False sums and false tags that pass are collisions -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}

abbrev On (G : Setup) := Prog (Oracle G) (Oracle.Ans G)
def first48 (s : Stream) : Mark := fun k => s ⟨k, k.2.trans (by norm_num)⟩
/-- Streams under sums (false) or hashes of tags (true). -/
def watch (b : Bool) : Oracle G → Bool | .inr (.cover ..) => !b | .inr (.markHash ..) => b | _ => false
abbrev Stamp (G : Setup) := Label × Dig × Party G × Party G × (Mark ⊕ Dig)
def stamp : (z : Oracle G) → Oracle.Ans G z → Option (Stamp G)
  | .inr (.cover l _ v i), y => some (l, v, i, i, .inl (first48 y))
  | .inr (.markHash v j i _), y => some (.view, v, j, i, .inr y)
  | _, _ => none
/-- Reads the two points of an entry of the kind b, and says whether they clash. -/
def Read.test (b : Bool) (keys : Party G → Party G → Dig) : Read G → On G Bool
  | .sum l v s i y => if b then pure false else do
    let u ← total <$> (others s i).mapM fun j => at' (.keyed (keys i j) (.mark l j i v))
    let x ← at' (.cover l y v i); let x' ← at' (.cover l u v i)
    pure (decide (y ≠ u ∧ first48 x = first48 x'))
  | .tag l v j i y => if b then do
      let u ← at' (.keyed (keys i j) (.mark l j i v))
      let x ← at' (.markHash v j i y); let x' ← at' (.markHash v j i u)
      pure (decide (y ≠ u ∧ x = x'))
    else pure false
def anyOf (f : α → On G Bool) : List α → On G Bool
  | [] => pure false
  | a :: l => do let x ← f a; let y ← anyOf f l; pure (x || y)
theorem fixed_mapM (o : Table G) (g : α → On G β) (v : α → β) (h : ∀ a, fixed o (g a) = .pure (v a)) (l : List α) :
    fixed o (l.mapM g) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
theorem test_true (o : Table G) (keys) {x : Read G} (h : x.Clash o keys) : ∃ b, fixed o (x.test b keys) = .pure true := by
  cases x with
  | sum l v s i y =>
    refine ⟨false, ?_⟩
    have e := fixed_mapM o (fun j => at' (.keyed (keys i j) (.mark l j i v))) _ (fun _ => rfl) (others s i)
    simp only [Read.test, Bool.false_eq_true, if_false]
    rw [fixed_bind, fixed_map, e, PMF.pure_map, PMF.pure_bind]
    exact congrArg PMF.pure (decide_eq_true ⟨h.1, funext fun k => h.2 _ k.2⟩)
  | tag l v j i y => exact ⟨true, congrArg PMF.pure (decide_eq_true h)⟩
theorem test_sure (o : Table G) (keys b) (x : Read G) : ∃ c, fixed o (x.test b keys) = .pure c := by
  cases x with
  | sum l v s i y =>
    have e := fixed_mapM o (fun j => at' (.keyed (keys i j) (.mark l j i v))) _ (fun _ => rfl) (others s i)
    simp only [Read.test]; split_ifs
    · exact ⟨_, rfl⟩
    rw [fixed_bind, fixed_map, e, PMF.pure_map, PMF.pure_bind]; exact ⟨_, rfl⟩
  | tag l v j i y => simp only [Read.test]; split_ifs <;> exact ⟨_, rfl⟩
theorem any_true (o : Table G) {f : α → On G Bool} (sure : ∀ a, ∃ c, fixed o (f a) = .pure c) (l : List α) :
    ∃ c, fixed o (anyOf f l) = .pure c ∧ ∀ a ∈ l, fixed o (f a) = .pure true → c = true := by
  induction l with
  | nil => exact ⟨false, rfl, nofun⟩
  | cons a l ih =>
    obtain ⟨c, e⟩ := sure a; obtain ⟨c', e', u⟩ := ih
    refine ⟨c || c', by rw [anyOf, fixed_bind, e, PMF.pure_bind, fixed_bind, e', PMF.pure_bind]; rfl, fun x m w => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · have : PMF.pure c true = 1 := by rw [← e, w]; simp
      cases c
      · simp at this
      · rfl
    · simp [u x m w]

/-! ## The log of the last step -/
theorem grows' (c : Oracle G → Bool) (p : On G α) (L : Hop.Seen (Oracle.Ans G)) : Leaves (fun r => L ⊆ r.2) (p.serve (logger c) L) :=
  Hop.leaves_serve (logger c) (Inv := (L ⊆ ·)) (fun z _ u _ => by dsimp only; split; exacts [List.subset_cons_of_subset _ u, u]) p L (List.Subset.refl _)
theorem both_leaves {P P' : α → Prop} {p : On G α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem apart_sub {L L' : Hop.Seen (Oracle.Ans G)} (s : L ⊆ L') (h : ¬ Hop.Apart stamp L) : ¬ Hop.Apart stamp L' := fun u => h fun a m b m' => u a (s m) b (s m')
theorem test_shows (b keys) (x : Read G) (L) : Leaves (fun r => r.1 → ¬ Hop.Apart stamp r.2) ((x.test b keys).serve (logger (watch b)) L) := by
  cases x with
  | sum l v s i y =>
    cases b
    swap; · exact nofun
    simp only [Read.test, Bool.false_eq_true, if_false]
    rw [Sessions.serve_bind']
    refine Rule.leaves_bind (Rule.leaves_true _) fun r _ x x' e A => ?_
    have e := of_decide_eq_true e
    have := A ⟨_, x⟩ (.tail _ (.head _)) ⟨_, x'⟩ (.head _) (congrArg (fun y => some (l, v, i, i, Sum.inl y)) e.2)
    cases this; exact e.1 rfl
  | tag l v j i y =>
    cases b
    · exact nofun
    intro u x x' e A
    have e := of_decide_eq_true e
    have := A ⟨_, x⟩ (.tail _ (.head _)) ⟨_, x'⟩ (.head _) (congrArg (fun y => some (Label.view, v, j, i, Sum.inr y)) e.2)
    cases this; exact e.1 rfl
theorem any_shows (b keys) (l : List (Read G)) (L) : Leaves (fun r => r.1 → ¬ Hop.Apart stamp r.2) ((anyOf (Read.test b keys) l).serve (logger (watch b)) L) := by
  induction l generalizing L with
  | nil => exact nofun
  | cons a l ih =>
    rw [anyOf, Sessions.serve_bind']
    refine Rule.leaves_bind (test_shows b keys a L) fun r u => ?_
    rw [Sessions.serve_bind']
    refine Rule.leaves_bind (both_leaves (ih r.2) (grows' _ _ _)) fun r' u' e => ?_
    rcases Bool.or_eq_true_iff.1 e with e | e
    exacts [apart_sub u'.2 (u e), u'.1 e]

/-! ## Counts -/
abbrev seenBy (b : Bool) (z : Oracle G) : ℕ := (watch b z).toNat
theorem pay_at (b) (x : Point G) {n} (h : seenBy b (.inr x) ≤ n) : Pay (seenBy b) (at' x) n fun _ => True := .ask (Sum.inr x) id h fun _ => trivial
theorem pay_keyed (b) (k) (u : Keyed G) : Pay (seenBy b) (at' (.keyed k u)) 0 fun _ => True := pay_at b _ le_rfl
theorem pay_marks (b) (l : List α) (k : α → Dig) (lb) (i j : α → Party G) (v) :
    Pay (seenBy b) (l.mapM fun a => at' (.keyed (k a) (.mark lb (i a) (j a) v))) 0 fun y => y.length = l.length := by
  simpa using Pay.mapM (n := 0) l fun a _ => pay_keyed b (k a) (.mark lb (i a) (j a) v)
theorem pay_test (b keys) (x : Read G) : Pay (seenBy b) (x.test b keys) 2 fun _ => True := by
  cases x with
  | sum l v s i y =>
    simp only [Read.test]; split_ifs
    · exact .ret trivial
    exact Pay.bind (n := 0) (m := 1 + (1 + 0)) (P := fun _ => True) (.map _ ((pay_marks ..).mono le_rfl fun _ _ => trivial)) fun _ _ =>
      (pay_at b _ (Bool.toNat_le _)).bind fun _ _ => (pay_at b _ (Bool.toNat_le _)).bind fun _ _ => .ret trivial
  | tag l v j i y =>
    simp only [Read.test]; split_ifs
    swap; · exact .ret trivial
    exact Pay.bind (n := 0) (m := 1 + (1 + 0)) (pay_keyed ..) fun _ _ =>
      (pay_at b _ (Bool.toNat_le _)).bind fun _ _ => (pay_at b _ (Bool.toNat_le _)).bind fun _ _ => .ret trivial
theorem pay_any (b keys) (l : List (Read G)) : Pay (seenBy b) (anyOf (Read.test b keys) l) (2 * l.length) fun _ => True := by
  induction l with
  | nil => exact .ret trivial
  | cons a l ih => exact ((pay_test b keys a).bind fun _ _ => ih.bind (m := 0) fun _ _ => .ret trivial).up (by simp only [List.length_cons]; omega)
def toll : Want G → ℕ | .close _ _ S .. => #S + 1 | .pub (.cover ..) | .pub (.markHash ..) => 1 | _ => 0
theorem pay_real (b i keys hedge) (x : Want G) : Pay (seenBy b) (x.real i keys hedge) (toll x) fun _ => True := by
  have z (x : Point G) (h : seenBy b (.inr x) ≤ 0) := pay_at b x h
  cases x with
  | ora z => exact .ask (Sum.inl z) id le_rfl fun _ => trivial
  | hash x => exact z _ le_rfl
  | pub x => exact pay_at b x (by cases x <;> first | exact le_rfl | exact Bool.toNat_le _)
  | nonce s => exact Pay.bind (m := 0) (z _ le_rfl) fun _ _ => z _ le_rfl
  | seeds s th => exact Pay.bind (m := 0) (z _ le_rfl) fun _ _ => Pay.bind (m := 0) (z _ le_rfl) fun _ _ => z _ le_rfl
  | runKey | tag => exact pay_keyed ..
  | check | expects => exact .map _ (pay_keyed ..)
  | due => exact .map _ ((pay_marks ..).mono le_rfl fun _ _ => trivial)
  | close l v s last m =>
    refine Pay.up (n := 0 + (0 + (#s + 1))) ((pay_marks ..).bind fun _ _ => (pay_marks ..).bind fun due _ => ?_) (by simp [toll])
    dsimp only; split_ifs
    · refine Pay.up (n := _ * 1 + (1 + 0)) ((Pay.mapM _ fun x _ => by exact pay_at b (.markHash v x.1 i x.2) (Bool.toNat_le _)).bind fun _ _ =>
        (pay_at b _ (Bool.toNat_le _)).bind fun _ _ => .ret trivial) ?_
      have := others_card s i
      simp only [List.length_zip]; omega
    · exact Pay.up (n := 0 + (1 + 0)) (Pay.bind (P := fun _ => True) (.ret trivial) fun _ _ => (pay_at b _ (Bool.toNat_le _)).bind fun _ _ => .ret trivial) (by omega)
def Fit (c : Config (layered D)) : Prop := ∀ i p, ∀ a ∈ (c.state i).2.procs p, a.Fit
theorem pay_answer (hG : G.Ok) (b) (x : Threshold.Move (layered D)) (c) (nx : ¬ x.isOracle) (hc : Fit c) :
    Pay (seenBy b) ((model D).answer x c) 129 fun y => Fit y.2 := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt => rw [Model.answer]; split_ifs <;> exact .ret hc
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]; split_ifs
    swap; · exact .ret hc
    have rates : Rates (toll (G := G)) 0 0 0 0 0 0 0 129 0 0 := by constructor <;> intros <;> first | exact le_rfl | (simp only [toll]; omega)
    have := (pay_desk (D := D) (i := i) (l := (c.state i).1.1) rates hG (hc i) x).via (pay_real b i (c.state i).1.2.1 (c.state i).1.2.2)
    intro u _
    show Pay _ (Prog.serve _ ((layered D).step i run x u (c.state i)) c.shared >>= _) _ _
    refine Pay.up (n := 129 + 0) (Pay.bind (P := fun r => ∀ p, ∀ a ∈ r.1.2.2.procs p, a.Fit) ?_ fun r hr => .ret fun j p a m => ?_) le_rfl
    · refine Pay.serve (w := Sum.elim (seenBy b) fun _ => 0) (P := fun r : (Said G × List (Note (Sessions.types G V))) × Store G × Desk G V => ∀ p, ∀ a ∈ r.2.2.procs p, a.Fit) ?_ (fun z s => ?_) _
      · refine Pay.via (w := seenBy b) (.map _ (this.mono (by simp [rate]) fun y hy p a m => (hy.1 p a m).1)) fun z => .ask (Sum.inl z) id le_rfl fun _ => trivial
      · rcases z with z | z
        exacts [.ask z _ le_rfl fun _ => trivial, z.elim]
    · by_cases e : j = i
      · subst e; simp only [update_self] at m; exact hr p a m
      · exact hc j p a (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e r.1.2 c.state ▸ m)
theorem pay_lower (b) {p : On G α} {n P} (h : Pay (seenBy b) p n P) : Pay (fun z => (onSide (Q' := Empty) (watch b) z).toNat) (lower p) n P :=
  h.via fun z => .ask (Sum.inr z) id le_rfl fun _ => trivial
theorem pay_start (b) : Pay (seenBy b) (start' D) 0 fun y => Fit y.2 :=
  .map _ (Pay.bind (m := 0) ((Pay.free _).via fun z => .ask (Sum.inl z) id le_rfl fun _ => trivial) fun _ _ _ _ _ _ => show Fit _ from fun _ _ _ m => by cases m)

theorem mass {n : ℕ} (d : Fin n → Fin 256) : (unif (Fin n → Fin 256)).toOuterMeasure {d} ≤ .ofReal (1 / 2 ^ (8 * n)) := by
  rw [PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
theorem first_law : (unif Stream).map first48 = unif Mark :=
  Moulin.Proof.map_unif_onto ({ toFun := first48, map_zero' := rfl, map_add' := fun _ _ => rfl } : Stream →+ Mark)
    fun d => ⟨fun k => if h : k.1 < 48 then d ⟨k, h⟩ else 0, funext fun k => dif_pos k.2⟩
theorem thin (b : Bool) (z : Oracle G) (w : watch b z) (m : Option (Stamp G)) :
    (Oracle.law G z).toOuterMeasure {y | stamp z y = m} ≤ .ofReal (if b then 1 / 2 ^ 512 else 1 / 2 ^ 384) := by
  rcases z with z | z
  · cases w
  cases z with
  | cover l y v i =>
    cases b
    swap; · cases w
    have : {s : Stream | stamp (G := G) (.inr (.cover l y v i)) s = m} ⊆ first48 ⁻¹' {(m.bind (·.2.2.2.2.getLeft?)).getD 0} := fun s e => by
      cases (show _ = m from e); rfl
    refine (MeasureTheory.measure_mono this).trans (le_of_eq_of_le ?_ (mass (n := 48) ((m.bind (·.2.2.2.2.getLeft?)).getD 0)))
    rw [← first_law, PMF.toOuterMeasure_map_apply]; rfl
  | markHash v j i y =>
    cases b
    · cases w
    have : {s : Dig | stamp (G := G) (.inr (.markHash v j i y)) s = m} ⊆ {(m.bind (·.2.2.2.2.getRight?)).getD 0} := fun s e => by
      cases (show _ = m from e); rfl
    exact (MeasureTheory.measure_mono this).trans (mass (n := 64) _)
  | _ => cases w
theorem clash_le (hG : G.Ok) (b : Bool) {A : Threshold.Adversary (layered D) (α × List (Read G))} {M c} {v : Gains} (gr : Grows v)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) (hc : own G M ≤ c)
    (tally : ∀ z, Tally (!·.isOracle) G.n (A z) 0 fun y k => y.2.length ≤ k) :
    (Game.on (Oracle.law G) (start' D) (model D).answer fun y g => anyOf (Read.test b fun i => (g.state i).1.2.1) y.2).chance A ≤
      v.collide 1 c (if b then 1 / 2 ^ 512 else 1 / 2 ^ 384) := by
  refine (collide_le (Oracle.law G) (start' D) (model D).answer A (watch b) Threshold.Move.isOracle _ stamp (fun _ _ => True)
    (Rule.leaves_true _) (fun _ _ _ _ _ => Rule.leaves_true _) (fun _ _ _ _ _ => Rule.leaves_true _) (fun a s L _ => any_shows b _ _ L) v 1
    ((129 + 2 * G.n) * M) _ (by split_ifs <;> positivity) (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) fun _ => ?_).trans
    (gr.2.2 _ _ _ (le_trans (by unfold own; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]) hc) (by split_ifs <;> positivity)).1
  · cases x with
    | oracle z => exact ⟨.ask (.inr z) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · exact thin b z w _
  · refine (pay_lower b (pay_start b)).spends (Nat.zero_le _) fun y n hy l => ?_
    have (p : Prog _ _ (α × List (Read G))) : ∀ g n m k, Fit g → Law.Calls (!·.isOracle) p m → Tally (!·.isOracle) G.n p k (fun y k => y.2.length ≤ k) →
        (129 + 2 * G.n) * m + 2 * k ≤ n → Layer.Mine (Game.on (Oracle.law G) (start' D) (model D).answer fun y g => anyOf (Read.test b fun i => (g.state i).1.2.1) y.2)
          Threshold.Move.isOracle (onSide (watch b)) p g n := by
      induction p with
      | ret a => exact fun g n m k _ _ t l => Law.calls_mono (pay_lower b (pay_any b _ _)).calls (by have : a.2.length ≤ k := t; omega)
      | draw q f ih => exact fun g n m k u c t l x hx => ih x g n m k u (c x hx) (t x) l
      | ask x f ih =>
        intro g n m k u c t l
        show ite _ _ _
        split
        · rename_i o
          exact fun r => ih r g n m k u (by simpa [o] using c.2 r) (by simpa [o] using t r) l
        · rename_i o
          have c₁ := c.1; simp only [o, Bool.not_false, Bool.toNat_true] at c₁
          obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [Nat.mul_succ] at l
          exact (pay_lower b (pay_answer hG b x g o u)).spends (by omega) fun r n' w l' =>
            ih r.1 r.2 n' m (k + G.n) w (by simpa [o] using c.2 r.1) (by simpa [o] using t r.1) (by omega)
    exact this _ _ _ M 0 hy (hM _) (tally _) (by omega)
theorem play_eq (A : Threshold.Adversary (layered D) α) (l : α → Config (layered D) → On G β) :
    Hop.play (start' D) (model D).answer l A = (model D).play G.corrupt A >>= fun r => l r.1 r.2 := by
  simp only [Model.play, Hop.play, start', bind_map_left, LawfulMonad.bind_assoc]
theorem three {Z : Type} {W : Z → Type} [∀ z, Countable (W z)] (ν : (z : Z) → PMF (W z)) (p a b c : Prog Z W Bool)
    (h : ∀ g, fixed g p true ≤ fixed g a true + (fixed g b true + fixed g c true)) :
    lazy ν p (fun _ => none) true ≤ lazy ν a (fun _ => none) true + (lazy ν b (fun _ => none) true + lazy ν c (fun _ => none) true) := by
  simpa using ByteBlame.Finding.lazy_le_sum ν p [a, b, c] 0 (by simpa using h)
/-- If at each table a win shows a clash or the event E, it costs E and two collisions. -/
theorem split_le (hG : G.Ok) {A : Threshold.Adversary (layered D) (α × List (Read G))} {M c} {v : Gains} (gr : Grows v)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) (hc : own G M ≤ c)
    (tally : ∀ z, Tally (!·.isOracle) G.n (A z) 0 fun y k => y.2.length ≤ k) (W E : α × List (Read G) → Config (layered D) → Prop)
    (h : ∀ o : Table G, ∀ y ∈ (fixed o ((model D).play G.corrupt A)).support, W y.1 y.2 → (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨ E y.1 y.2) :
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (W y g)) A ≤ (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (E y g)) A +
      (v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) := by
  have := countable_oracle (G := G)
  have c₀ := clash_le hG false gr hv hM hc tally; have c₁ := clash_le hG true gr hv hM hc tally
  refine le_trans ?_ (add_le_add le_rfl (add_le_add c₀ c₁))
  rw [adv_eq', adv_eq']
  simp only [chance_on, play_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩⟩) ?_
  refine three _ _ _ _ _ fun o => ?_
  simp only [fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases m : y ∈ (fixed o ((model D).play G.corrupt A)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  by_cases w : W y.1 y.2
  swap; · exact le_of_eq_of_le (by show PMF.pure (@decide _ (propDecidable _)) true = 0; simp [w]) zero_le
  refine (PMF.coe_le_one _ _).trans ?_
  rcases h o y m w with ⟨x, mx, u⟩ | u
  · obtain ⟨b, e⟩ := test_true o _ u
    obtain ⟨r, e', u⟩ := any_true o (test_sure o (fun i => (y.2.state i).1.2.1) b) y.1.2
    cases u x mx e
    cases b <;> rw [e', PMF.pure_apply_self]
    exacts [le_add_left le_self_add, le_add_left le_add_self]
  · refine le_add_right (le_of_eq ?_)
    show 1 = PMF.pure (@decide _ (propDecidable _)) true
    rw [@decide_eq_true _ (propDecidable _) u, PMF.pure_apply_self]
theorem clashes (sure : Sure) : Clashes := fun G V D dec B n _ _ _ _ hG reads told gr hv hM hc fine =>
  split_le hG gr hv hM hc (tally_joined dec B n) _ (fun _ g => Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log) fun o y m w =>
    ((sure G V D dec B n o hG reads told y m w.2.1).resolve_left fun u => fine _ u w.1).imp_right fun u => ⟨u, w.2.2⟩
theorem never (A : Threshold.Adversary (layered D) α) : (model D).adv (.random (Oracle.law G)) G.corrupt (fun _ _ => pure False) A ≤ 0 := by
  have := countable_oracle (G := G)
  rw [adv_eq', chance_on, play_eq]
  refine ENNReal.toReal_le_of_le_ofReal le_rfl ?_
  refine (ByteBlame.Finding.lazy_le_sum (Oracle.law G) _ [] 0 fun o => ?_).trans_eq (by simp)
  simp only [fixed_bind, PMF.bind_apply, List.map_nil, List.sum_nil, add_zero]
  exact le_of_eq (ENNReal.tsum_eq_zero.2 fun y => mul_eq_zero_of_right _ (by show PMF.pure (@decide _ (propDecidable _)) true = 0; simp))
theorem sound_of (sure : SureApart) : SoundWithoutBudget := fun G V D dec B n _ _ hG reads gr hv hM =>
  (split_le hG gr hv hM le_rfl (tally_joined dec B n) _ (fun _ _ => False) fun o y m ⟨x, mx, w⟩ =>
    .inl ((sure G V D dec B n o hG reads y m).resolve_right fun u => w (u x mx))).trans ((add_le_add (never _) le_rfl).trans_eq (zero_add _))
end MoulinMajority.Sealed.Identify
