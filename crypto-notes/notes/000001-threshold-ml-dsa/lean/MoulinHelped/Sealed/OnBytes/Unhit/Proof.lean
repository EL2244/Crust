import MoulinHelped.Sealed.OnBytes.Unhit.Desk
import MoulinHelped.Sealed.OnBytes.Tables.Counts
import Common.Hops.Proof.Logged
import Moulin.Proof.Uniform
/-! # A fork with no copy and no repeated draw is a collision -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.NoHit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type} {N : Setting G V}

def AllLined (c : Config (onBytes N)) (L : Notes G) : Prop := Unhit c.log → Hop.Apart opening64 L →
  ∀ i, Lined N i (c.state i).1 L (c.state i).2 (ages (asRead c).log i) (draws c.log i)
theorem lined_answer (hG : G.Ok) (hN : N.Apart) (x) (nx : ¬ Threshold.Move.isOracle x) {c : Config (onBytes N)} {L} (h : AllLined c L) :
    Logs ((Model.static fun c => c.T - 1 : Model (onBytes N)).answer x c) L fun y L' => AllLined y.2 L' := by
  rw [answer_left]
  cases x with
  | oracle z => exact (nx rfl).elim
  | corrupt i => exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [answering]; split_ifs
    swap; · exact h
    intro _
    show Logs (Prog.via _ (_ >>= _)) L _
    rw [Hop.via_bind, left_via]
    refine (Logs.grow (leaves_via (obeys _ x) _) (List.Subset.refl L)).bind fun o L₁ u₁ => ?_
    rw [Hop.via_map, right_via]
    have older {y s'} (u : Unhit (stepped c i run x y s' ()).log) : Unhit c.log ∧ (∀ p p', x ≠ .inr (.copy p p')) ∧ (drawn x (draws c.log i)).Nodup ∧
        (draws (stepped c i run x y s' ()).log i = drawn x (draws c.log i)) ∧ ∀ j ≠ i, draws (stepped c i run x y s' ()).log j = draws c.log j := by
      have own : draws (stepped c i run x y s' ()).log i = drawn x (draws c.log i) := by
        rcases x with _ | _ | _ | _ <;> simp [draws, stepped, Log.add, drawn]
      have other : ∀ j ≠ i, draws (stepped c i run x y s' ()).log j = draws c.log j := fun j e => by
        rcases x with _ | _ | _ | _ <;> simp [draws, stepped, Log.add, e.symm]
      refine ⟨⟨fun _ _ _ _ _ _ m => u.1 _ _ _ _ _ _ (List.mem_cons_of_mem _ m), fun j => ?_⟩, fun p p' e => by subst e; exact u.1 i run p p' y.1 y.2 (List.mem_cons_self ..), own ▸ u.2 i, own, other⟩
      by_cases e : j = i
      · have := own ▸ u.2 i
        subst e; unfold drawn at this; split at this
        exacts [(List.nodup_cons.1 this).2, this]
      · exact other j e ▸ u.2 j
    have sub {L' : Notes G} (s : L ⊆ L') (A : Hop.Apart opening64 L') : Hop.Apart opening64 L := fun a m b m' => A a (s m) b (s m')
    by_cases good : Unhit c.log ∧ Hop.Apart opening64 L ∧ (∀ p p', x ≠ .inr (.copy p p')) ∧ (drawn x (draws c.log i)).Nodup
    swap
    · exact (Logs.grow (Hop.leaves_true _) u₁.1).bind fun y L₂ u₂ u A => (good ⟨(older u).1, sub u₂.1 A, (older u).2.1, (older u).2.2.1⟩).elim
    have now := h good.1 good.2.1
    refine (logs_step hG hN ((now i).mono u₁.1 (List.Subset.refl _) rfl) u₁.2 good.2.2.1 good.2.2.2).bind fun y L₂ u₂ u A j => ?_
    by_cases e : j = i
    · subst e
      have ag : ages (asRead (stepped c j run x (y.1, []) ((c.state j).1, y.2) ())).log j = aged y.1.2 (ages (asRead c).log j) := by
        funext rid
        obtain ⟨⟨w, _ | ⟨t, r, n⟩⟩, d⟩ := y
        · rfl
        · by_cases v : r = rid <;> simp [ages, asRead, stepped, Log.add, aged, v]
      rw [(older u).2.2.2.1, ag]
      simp only [stepped, update_self]
      exact u₂.2 A
    · have ag : ages (asRead (stepped c i run x (y.1, []) ((c.state i).1, y.2) ())).log j = ages (asRead c).log j := by
        funext rid
        obtain ⟨⟨w, _ | ⟨t, r, n⟩⟩, d⟩ := y
        · rfl
        · exact List.filterMap_cons_none (if_neg fun v => e v.1.symm)
      rw [(older u).2.2.2.2 j e, ag]
      have st : (stepped c i run x (y.1, []) ((c.state i).1, y.2) ()).state j = c.state j := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ c.state
      rw [st]
      exact (now j).mono (List.Subset.trans u₁.1 u₂.1) (List.Subset.refl _) rfl

/-! ## Counts -/
abbrev heed (z : Octet G) : ℕ := (heeded z).toNat
theorem pay_fn (f : Fun) : Pay (heed (G := G)) (fn f) 1 fun _ => True := .ask _ id (Bool.toNat_le _) fun _ => trivial
theorem pay_spare (x : Point G) : Pay heed (spare x) 1 fun _ => True := .ask (Sum.inr (Sum.inr x)) id (Bool.toNat_le _) fun _ => trivial
theorem pay_value (x : Point G) : Pay heed (N.value x) 77 fun _ => True := by
  have plain (x : Point G) : Pay heed ((N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) 77 fun _ => True := by
    cases N.input x
    exacts [(pay_spare x).up (by omega), .map _ ((pay_fn _).up (by omega))]
  cases x with
  | streams rk a b =>
    rw [Setting.value]; split
    swap; · exact (pay_spare _).up (by omega)
    have one (u h) : Pay heed ((streamIn rk a b u h).elim (pure none) fun f =>
        (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn (G := G) f : Octets G (Option Drawn)) 1 fun _ => True := by
      cases streamIn rk a b u h
      exacts [.ret trivial, .map _ (pay_fn _)]
    have len : uses.length ≤ 38 := by rw [uses, length_toList, card_univ]; decide
    exact Pay.up (n := 1 + (38 * (1 + (1 + 0)) + 0)) ((pay_spare _).bind fun _ _ => Pay.bind (.mapM' _ len fun u _ =>
      Pay.bind (P := fun _ => True) (.map _ (one u false)) fun _ _ => (one u true).bind fun _ _ => .ret trivial) fun _ _ => .ret trivial) (by omega)
  | keyed k u =>
    cases u with
    | pad v p =>
      rw [Setting.value]; split
      exacts [Pay.up (n := 1 + (1 + 0)) ((pay_fn _).bind fun _ _ => (pay_fn _).bind fun _ _ => .ret trivial) (by omega), (pay_spare _).up (by omega)]
    | _ => exact plain _
  | dither =>
    rw [Setting.value]; split
    exacts [Pay.up (n := 8 * 1) (Pay.each fun _ => pay_fn _) (by omega), (pay_spare _).up (by omega)]
  | _ => exact plain _
def dear : Oracle G → ℕ | .inl _ => 0 | .inr _ => 77
def toll : Want G → ℕ
  | .ora _ => 0 | .nonce _ | .seeds .. => 231 | .close _ _ S .. => 77 * (3 * #S + 1)
  | .due _ S _ | .deposit _ _ S | .padded _ S .. | .verdict _ S .. => 77 * #S | _ => 77
theorem pay_real (i keys hedge) (x : Want G) : Pay dear (x.real i keys hedge) (toll x) fun _ => True := by
  have z (x : Point G) : Pay dear (at' x) 77 fun _ => True := .ask (Sum.inr x) id le_rfl fun _ => trivial
  have row {γ δ : Type} (S : Finset (Party G)) {l : List γ} (hl : l.length ≤ #S) {f : γ → Prog (Oracle G) (Oracle.Ans G) δ} (hf : ∀ j, Pay dear (f j) 77 fun _ => True) :
      Pay dear (l.mapM f) (77 * #S) fun _ => True := ((Pay.mapM' (n := 77) l hl fun j _ => hf j).mono (Nat.mul_comm ..).le fun _ _ => trivial)
  have pad (S : Finset (Party G)) (v) : Pay dear (padOf i S fun j => at' (.keyed (keys j) (.pad v (pairOf i j)))) (77 * #S) fun _ => True :=
    .map _ (row S (others_card ..) fun _ => .map _ (z _))
  cases x with
  | ora y => exact .ask (Sum.inl y) id le_rfl fun _ => trivial
  | hash | pub | runKey | tag => exact z _
  | nonce => exact Pay.up (n := 77 + 77) (Pay.bind (z _) fun _ _ => z _) (by simp [toll])
  | seeds => exact Pay.up (n := 77 + (77 + 77)) (Pay.bind (z _) fun _ _ => Pay.bind (z _) fun _ _ => z _) le_rfl
  | check | expects => exact .map _ (z _)
  | due v S => exact .map _ (row S (others_card ..) fun _ => z _)
  | deposit => exact pad ..
  | padded | verdict => exact .map _ (pad ..)
  | close l v S last m =>
    refine Pay.up (n := 77 * #S + (77 * #S + (77 * #S + (77 + 0)))) (Pay.bind (row S (others_card ..) fun _ => by exact z _) fun _ _ =>
      Pay.bind (row S (others_card ..) fun _ => by exact z _) fun due _ => ?_) (by simp only [toll]; omega)
    dsimp only; split_ifs
    · exact Pay.bind (row S (by have := others_card S i; simp only [List.length_zip]; omega) fun _ => by exact z _) fun _ _ => Pay.bind (z _) fun _ _ => .ret trivial
    · exact Pay.bind (P := fun _ => True) (.ret trivial) fun _ _ => Pay.bind (z _) fun _ _ => .ret trivial
def AllFit (c : Config (onBytes N)) : Prop := ∀ i p, ∀ a ∈ (c.state i).2.procs p, a.Fit i
theorem pay_octets (z : Oracle G) : Pay heed (N.oracle z) (dear z) fun _ => True := by
  cases z with
  | inl z => exact .ask (Sum.inl z) id le_rfl fun _ => trivial
  | inr x => exact pay_value x
theorem pay_answer (hG : G.Ok) (x) (nx : ¬ Threshold.Move.isOracle x) {c : Config (onBytes N)} (h : AllFit c) :
    Pay heed ((Model.static fun c => c.T - 1 : Model (onBytes N)).answer x c) (2 ^ 9 * G.n + 2 ^ 17) fun y => AllFit y.2 := by
  rw [answer_left]
  cases x with
  | oracle z => exact (nx rfl).elim
  | corrupt i => exact .ret h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [answering]; split_ifs
    swap; · exact .ret h
    intro _ _
    show Pay _ (Prog.via _ (_ >>= _)) _ _
    rw [Hop.via_bind, left_via]
    have rates : Rates (G := G) i toll 0 77 77 231 77 77 77 (77 * 385) (77 * 128) 77 (77 * 128) (77 * 128) := by
      constructor <;> intros <;> first | exact le_rfl | (simp only [toll]; omega)
    refine Pay.up (n := 4 * 1 + (rate G 0 77 77 231 77 77 77 (77 * 385) (77 * 128) 77 (77 * 128) (77 * 128) + 77)) (Pay.bind (P := fun _ => True) ?_ fun o _ => ?_)
      (by unfold rate; omega)
    · refine Pay.via (w := heed) ?_ fun z => .ask z id le_rfl fun _ => trivial
      rcases x with _ | b
      exacts [.ret trivial, .map _ (.ofCalls (order_calls _ b) fun _ => Bool.toNat_le _)]
    rw [Hop.via_map, right_via]
    refine Pay.map _ ((((pay_desk_fit (D := N.form) rates hG (h i) o).via (pay_real i _ _)).via pay_octets).mono le_rfl fun y u j p a m => ?_)
    by_cases e : j = i
    · subst e; simp only [stepped, update_self] at m; exact u p a m
    · exact h j p a (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e ((c.state i).1, y.2) c.state ▸ m)
theorem mass64 (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  rw [show {y | y = d} = {d} from rfl, PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
theorem thin (z : Octet G) (w : heeded z) (d : Dig) : (Octet.law G z).toOuterMeasure {y | opening64 z y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  let cut (s : Stream) : Dig := fun k => s ⟨k, k.2.trans (by norm_num)⟩
  have law : (unif Stream).map cut = unif Dig := Moulin.Proof.map_unif_onto ({ toFun := cut, map_zero' := rfl, map_add' := fun _ _ => rfl } : Stream →+ Dig)
    fun d => ⟨fun k => if h : k.1 < 64 then d ⟨k, h⟩ else 0, funext fun k => dif_pos k.2⟩
  have long : (unif Stream).toOuterMeasure {y | (fun k : Fin 64 => Moulin.Engine.nth y k) = d} ≤ .ofReal (1 / 2 ^ 512) := by
    refine le_of_eq_of_le ?_ (mass64 d)
    rw [← law, PMF.toOuterMeasure_map_apply]
    refine congrArg _ (Set.ext fun y => ?_)
    have : (fun k : Fin 64 => Moulin.Engine.nth y k) = cut y := funext fun k => dif_pos _
    simp [this]
  rcases z with z | f | x
  · cases w
  · cases f with
    | hash y =>
      refine le_of_eq_of_le (congrArg _ (Set.ext fun y => ?_)) (mass64 d)
      have : (fun k : Fin 64 => Moulin.Engine.nth (y : Dig) k) = y := funext fun k => dif_pos k.2
      exact iff_of_eq (congrArg (· = d) this)
    | _ => exact long
  · cases x with
    | hash | draw | nonce => exact mass64 d
    | _ => cases w
/-- Some honest party has taken two steps with one identifier and one number. -/
def Split (c : Config (onBytes N)) : Prop := Unhit c.log ∧ ¬ Forked N.form (asRead c).log fun _ => 0
theorem split_le (hG : G.Ok) (hN : N.Apart) {A : Threshold.Adversary (onBytes N) α} {v : Gains} {M} (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) :
    (Game.on (Octet.law G) (begun (onBytes N) G.corrupt <$> (onBytes N).setup) (Model.static fun c => c.T - 1 : Model (onBytes N)).answer
      fun _ g => pure (decide (Split g))).chance A ≤ v.collide 1 (hashed G M) (1 / 2 ^ 512) := by
  have first : Leaves (fun y : _ × Config (onBytes N) => (∀ i, (y.2.state i).2 = {}) ∧ y.2.log.events = G.corrupt.toList.map Event.corrupt)
      (begun (onBytes N) G.corrupt <$> (onBytes N).setup) := by
    have empty : Leaves (fun r => ∀ i, (r.2.1 i).2 = {}) (layered N.form).setup :=
      Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ => rfl
    exact Hop.leaves_bind (leaves_via empty _) fun _ h => ⟨h, rfl⟩
  have free : Pay heed (begun (onBytes N) G.corrupt <$> (onBytes N).setup) 0 fun _ => True :=
    .map _ (Pay.via (w := dear) (Pay.bind (n := 0) (m := 0) ((Pay.free _).via fun y => .ask (Sum.inl y) id le_rfl fun _ => trivial) fun _ _ _ _ _ _ => trivial) pay_octets)
  have lowered {γ} {p : Octets G γ} {n P} (h : Pay heed p n P) : Pay (fun z => (onSide (Q' := Empty) heeded z).toNat) (lower p) n P :=
    h.via fun z => .ask (Sum.inr z) id le_rfl fun _ => trivial
  refine collide_le (Octet.law G) _ _ A heeded Threshold.Move.isOracle _ opening64 AllLined ?_ (fun x s L o u => ?_)
    (fun x s L o u => (lined_answer hG hN x o u).leaves) (fun a s L u => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv (fun z z' y w _ _ => thin z w _) fun _ => ?_
  · refine Logs.leaves (P := fun y L => AllLined y.2 L) ((Logs.grow first (List.Subset.refl [])).mono fun y L u _ _ i => ?_)
    have no (rid) : ages (asRead y.2).log i rid = [] := by
      simp only [ages, asRead, u.2.2, List.map_map, List.filterMap_map]
      exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
    rw [u.2.1]
    exact ⟨nofun, nofun, fun rid n m => (by rw [no] at m; cases m), fun rid => no rid ▸ .nil⟩
  · cases x with
    | oracle z => exact fun _ => u
    | _ => cases o
  · intro e A
    have e := of_decide_eq_true e
    refine e.2 fun i run x y t rid n notes _ => ?_
    rw [filter_false_of_mem fun j _ => not_not.2 ((u e.1 A j).line rid)]; rfl
  · cases x with
    | oracle z => exact ⟨.ask (.inr z) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · refine (lowered (free.both first)).spends (Nat.zero_le _) fun y n hy l => ?_
    have (p : Prog _ _ α) : ∀ g n m, AllFit g → Law.Calls (!·.isOracle) p m → (2 ^ 9 * G.n + 2 ^ 17) * m ≤ n →
        Layer.Mine (Game.on (Octet.law G) (begun (onBytes N) G.corrupt <$> (onBytes N).setup) (Model.static fun c => c.T - 1 : Model (onBytes N)).answer
          fun (_ : α) g => pure (decide (Split g))) Threshold.Move.isOracle (onSide heeded) p g n := by
      induction p with
      | ret a => exact fun _ _ _ _ _ _ => trivial
      | draw q f ih => exact fun g n m u c l x hx => ih x g n m u (c x hx) l
      | ask x f ih =>
        intro g n m u c l
        show ite _ _ _
        split
        · rename_i o
          exact fun r => ih r g n m u (by simpa [o] using c.2 r) l
        · rename_i o
          have c₁ := c.1; simp only [o, Bool.not_false, Bool.toNat_true] at c₁
          obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [Nat.mul_succ] at l
          exact (lowered (pay_answer hG x o u)).spends (Nat.le_of_add_left_le l) fun r n' w l' =>
            ih r.1 r.2 n' m w (by simpa [o] using c.2 r.1) ((Nat.le_sub_of_add_le l).trans l')
    exact this _ _ _ M (fun i p a m => (Option.some_ne_none a (m.symm.trans (congrArg (fun d : Desk G V => d.procs p) (hy.2.1 i)))).elim) (hM _) (by unfold hashed at l; omega)
theorem on_splits {I Q Z σ γ : Type} {R : Q → Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (I × σ)) (h : (x : Q) → σ → Prog Z W (R x × σ))
    (l : α → σ → Prog Z W γ) (A : I → Prog Q R α) (E E₁ E₂ : γ → Bool) (u : ∀ b, E b → E₁ b ∨ E₂ b) :
    (Game.on ν f h fun a s => E <$> l a s).chance A ≤ (Game.on ν f h fun a s => E₁ <$> l a s).chance A + (Game.on ν f h fun a s => E₂ <$> l a s).chance A := by
  have e (E : γ → Bool) : (Game.on ν f h fun a s => E <$> l a s) =
      { (Game.on ν f h fun _ _ => pure true : Game I R α) with last := fun a s => E <$> lower (l a s) } := by
    unfold Game.on; congr 1; funext a s; exact Hop.via_map ..
  rw [e E, e E₁, e E₂]
  exact tools.splits _ _ _ _ (Game.on ν f h fun _ _ => pure true) A _ (fun a s => lower (l a s)) E E₁ E₂ u
theorem unhit_borne : UnhitBorne := fun G V α N win A v M hG hN hv hM => by
  have few : ∀ ρ, (G.members ρ).Nonempty → G.f ρ + 0 < G.threshold ρ := fun ρ h => ((hG.2 ρ).2.2.resolve_left h.ne_empty).1.2
  refine le_trans ?_ (add_le_add (forked_le (fun _ => 0) hG few win A) (split_le hG hN hv hM))
  let l (a : α) (g : Config (onBytes N)) : Octets G (Prop × Prop × Prop) :=
    (fun b => (b, Unhit g.log, Forked N.form (asRead g).log fun _ => 0)) <$> (win a (asRead g)).via N.oracle
  let is (p : Prop) : Bool := @decide p (propDecidable p)
  have form (P : Config (onBytes N) → Prop) (E : Prop × Prop × Prop → Prop) (e : ∀ b g, E (b, Unhit g.log, Forked N.form (asRead g).log fun _ => 0) = (b ∧ P g)) :
      (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ P g)) A =
      (Game.on (Octet.law G) (begun (onBytes N) G.corrupt <$> (onBytes N).setup) (Model.static fun c => c.T - 1 : Model (onBytes N)).answer
        fun a g => (fun r => is (E r)) <$> l a g).chance A := by
    rw [adv_bytes]
    refine congrArg (fun l => (Game.on _ _ _ l).chance A) (funext fun a => funext fun g => ?_)
    simp only [l, bind_pure_comp, Functor.map_map, e]; rfl
  have : ∀ z, Countable (Octet.Ans G z) := fun z => by
    rcases z with z | z
    exacts [countable_turned (G := G) (.inr (.inl z)), countable_turned (G := G) (.inl z)]
  rw [reachUnhit, reachForked, form (fun g => Unhit g.log) (fun r => r.1 ∧ r.2.1) fun _ _ => rfl,
    form (fun g => Forked N.form (asRead g).log fun _ => 0) (fun r => r.1 ∧ r.2.2) fun _ _ => rfl]
  refine (on_splits _ _ _ l A _ _ (fun r => is (r.2.1 ∧ ¬ r.2.2)) fun r e => by by_cases u : r.2.2 <;> simp_all [is]).trans (add_le_add le_rfl
    (on_le _ (fun _ c c' => c = c') (fun g F F' h => avg_le_avg fun y _ => h _ _ _ rfl) (fun g x c c' F F' u h => ?_) (fun g a c c' u => ?_) A))
  · subst u; exact avg_le_avg fun y _ => h _ _ _ rfl
  · subst u
    rw [Functor.map_map, fixed_map, fixed_pure]
    exact le_of_eq (congrArg (fun p : PMF Bool => p true) (PMF.map_const _ (is (Split c))))
end MoulinHelped.Sealed.OnBytes.NoHit
