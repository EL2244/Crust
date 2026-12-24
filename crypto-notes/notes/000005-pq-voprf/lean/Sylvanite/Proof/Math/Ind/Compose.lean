import Sylvanite.Proof.Math.Ind.Core
import Sylvanite.Proof.Math.Ind.Swap
import Sylvanite.Spec.Final.Spent
import Sylvanite.Proof.Math.Quantum.Defs
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Spec.Leak.ExtraClaims
/-! From the claims on the OPRF to the claims on clients. -/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M M' : Model Q R} {ok' : (∀ q, R q) → Prop}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {S : Scheme Q R Leak} {X : S.ClientSim} {e : Bool}

/-- Ties hold in the world `ideal`. -/
def Keeps (X : S.ClientSim) (e : Bool) (ideal : M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞) : Prop :=
  ∀ (F : Face) (Λ : Leakage F) K leak (B : Abstract Λ) (Y : Simulator _ _ _ B) w δ, Tied X e K leak Y w δ →
    ∀ A m, Calls A (Obs.weight w) m →
      gap (ideal (overCore ((K.on M).play leak A))) (ideal ((Y.on M).play A)) ≤ δ m

theorem keeps (hM : M.Pointwise ok') : Keeps X e fun B : M.Adv _ _ _ => withCore X e ⊤ B true :=
  fun _ _ _ _ _ _ _ _ h _ _ => h.model hM

theorem adv_overCore {D} (E : Emul M M') (A : Env M Leak α) :
    E.adv (overCore (D := D) A) = overCore (E.adv A) :=
  Emul.adv_wrap_fst (k := eager) (k' := eager) (fun q s => by
    rw [eager_classical (M := M), eager_classical (M := M')]; exact pass_classical E _) A _

theorem Keeps.adv {ideal} (h : Keeps (M := M') X e ideal) (E : Emul M M') :
    Keeps X e fun B => ideal (E.adv B) := fun F Λ K leak B Y w δ t A m a => by
  have := h F Λ K leak B Y w δ t (E.adv A) m (E.calls a)
  have k : E.adv ((K.on M).play leak A) = (K.on M').play leak (E.adv A) :=
    Emul.adv_wrap_fst (k := (K.on M).real leak) (k' := (K.on M').real leak) (fun q s => by
      rw [real_classical (M := M), real_classical (M := M')]; exact pass_classical E _) A _
  have y : E.adv ((Y.on M).play A) = (Y.on M').play (E.adv A) :=
    Emul.adv_wrap_fst (k := (Y.on M).ideal) (k' := (Y.on M').ideal) (fun q s => by
      rw [ideal_classical (M := M), ideal_classical (M := M')]; exact pass_classical E _) A _
  simpa only [adv_overCore, k, y] using this

theorem Keeps.composes {ι ideal} (h : Keeps (M := M) X e ideal) {real} {ok : _ → ι → Prop} {ε}
    (hb : ∀ P n, ok P n → gap (real P) (ideal (overCore P)) ≤ ε n) : Composes X e real ideal ok ε := by
  intro F Λ K leak B Y w δ t
  have obs : ∀ A n m, ok ((K.on M).play leak A) n → Calls A (Obs.weight w) m →
      gap (real ((K.on M).play leak A)) (ideal ((Y.on M).play A)) ≤ ε n + δ m := fun A n m a b =>
    (gap_trans _ (ideal (overCore ((K.on M).play leak A))) _).trans
      (add_le_add (hb _ n a) (h F Λ K leak B Y w δ t A m b))
  exact ⟨obs, fun A n m a => swap_le_two (Y.on M) (K.on M) leak real ideal A fun b => obs _ n m (a b).1 (a b).2,
    fun _ _ _ A n m a b => tsub_le_iff_left.1 (le_sup_left.trans (obs _ n m a b))⟩

/-- `ok` speaks of costs only, in which the number of a key does not count. -/
def Counts (ok : ∀ {α}, Env M Leak α → Count → Prop) : Prop :=
  ∀ {α β} {A : Env M Leak α} {B : Env M Leak β} {n}, ok A n →
    (∀ {u w m}, (∀ k k' t x, w (.start k t x) = w (.start k' t x)) → A.Cost (Sum.elim u w) m →
      B.Cost (Sum.elim u w) m) → ok B n

theorem counts_within {M : Model Bytes (Bridge.RB Bytes Block)} :
    Counts (M := M) (Leak := Leak) fun A n => AtClients A n := fun a f =>
  ⟨f (fun _ _ _ _ => rfl) a.hash, f (fun _ _ _ _ => rfl) a.key, f (fun _ _ _ _ => rfl) a.upkeep,
    f (fun _ _ _ _ => rfl) a.eval, f (fun _ _ _ _ => rfl) a.value, f (fun _ _ _ _ => rfl) a.check,
    f (fun _ _ _ _ => rfl) a.session, f (fun _ _ _ _ => rfl) a.close, f (fun _ _ _ _ => rfl) a.load,
    f (fun _ _ _ _ => rfl) a.start, f (fun _ _ _ _ => rfl) a.finish⟩

/-- What the composition and the ties need under every function. -/
def IndLaws (X : S.ClientSim) : Prop := ∀ H, S.LoadLaws H ∧ SimLaws X H

/-- `Blinding` with the step from `R` to no limit left open for other models. -/
structure Blinds (X : S.ClientSim) (Γ : Play M Leak) (ideal : Bool → ℕ∞ → M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞)
    (ok : Env M Leak Bool → Count → ℕ → Prop) (work : Count → ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞)
    (slack : ℕ → ℝ≥0∞) (v : Prop) (tries : ℕ → ℕ → ℝ≥0∞) : Prop where
  blind : ∀ lim P n N T, ok P n N → work n ≤ T →
    gap (Γ.clients lim P) (ideal false lim (overCore (D := X.Dev) P)) ≤ ε n.start n T + ε 0 n T + slack N
  exact : v → ∀ (R : ℕ) P n N T, ok P n N → work n + R ≤ T →
    gap (Γ.clients R P) (ideal true R (overCore P)) ≤ tries R T + ε n.start n T + ε 0 n T + slack N
  free : v → ∀ (R : ℕ) P n N T, ok P n N → work n + R ≤ T → Halts P R →
    gap (Γ.clients ⊤ P) (ideal true ⊤ (overCore P)) ≤ tries R T + ε n.start n T + ε 0 n T + slack N
  keeps : ∀ e, Keeps X e (ideal e ⊤)
  laws : ∀ H, SimLaws X H
  nil : ∀ e lim B, ideal e lim ((fun _ : Bool => false) <$> B) = 0

variable {Γ : Play M Leak} {ideal work ε slack v tries}

theorem Blinds.blinding {ok} (h : Blinds X Γ ideal ok work ε slack v tries) :
    Blinding X Γ ideal ok work ε slack v tries :=
  ⟨h.blind, h.exact, (h.keeps _).composes fun P _ a => h.blind _ P _ _ _ a.1 a.2,
    fun hv R => (h.keeps _).composes fun P _ a => h.free hv R P _ _ _ a.1 a.2.1 a.2.2.halts, h.laws⟩

/-- `Blinds` follows from the bounds for simulated clients (`sim`, `exact`) and for keys (`key`) that the client
claims give. -/
theorem blinds {good} {ok : ∀ {α}, Env M Leak α → Count → Prop} (hc : Counts @ok) (hM : M.Pointwise ok') (hl : IndLaws X)
    (sim : ∀ lim A n T, ok A n → work n ≤ T → gap ((S.play good M).clients lim A)
      ((S.simulated X false).withClients lim A true) ≤ ε n.start n T)
    (key : ∀ A n T, ok A n → work n ≤ T → (S.play good M).key A ≤ ε 0 n T)
    (exact : v → ∀ (R : ℕ) A n T, ok A n → work n + R ≤ T → gap ((S.play good M).clients R A)
      ((S.simulated X true).withClients R A true) ≤ tries R T + ε n.start n T) :
    Blinds X (S.play good M) (fun e lim B => withCore X e lim B true) (fun P n _ => ok P n) work ε
      (fun _ => 0) v tries := by
  have k : ∀ lim (P : Env M Leak Bool) n T, ok P n → work n ≤ T →
      S.keyAdv good (Prod.fst <$> wrap (limit lim) P 0) ≤ ε 0 n T := fun lim P n T a b => by
    refine le_of_eq_of_le ?_ (key ((fun _ => ()) <$> Prod.fst <$> wrap (limit lim) P 0) n T
      (hc a fun _ h => (cost_limit lim h).map _) b)
    simp only [Scheme.play, keyAdv, serve_map, bind_map_left]
  have f := fun {P : Env M Leak Bool} {n} (a : ok P n) => hc a fun s h => cost_firstly s h
  have x := fun hv (R : ℕ) P n (N : ℕ) T a b => ((gap_core X true hM (fun H _ => (hl H).1) good R P).trans
    (add_le_add (exact hv R _ n T (f a) b) (k R P n T a (le_of_add_le_left b)))).trans_eq (add_zero _).symm
  exact ⟨fun lim P n _ T a b => ((gap_core X false hM (fun H _ => (hl H).1) good lim P).trans
      (add_le_add (sim lim _ n T (f a) b) (k lim P n T a b))).trans_eq (add_zero _).symm, x,
    fun hv R P n N T a b c => by
      have := x hv R P n N T a b
      rwa [c.core, c.clients] at this,
    fun _ => keeps hM, fun H => (hl H).2, fun e lim B => by
      simp only [withCore, serve_map, Functor.map_map, run_map']
      exact (PMF.apply_eq_zero_iff ..).2 (by simp)⟩

/-- To a model that `E` emulates. -/
theorem Blinds.carry {Γ' : Play M' Leak} {ok ideal' ok' work' ε'}
    (h : Blinds X Γ' ideal' ok' work' ε' (fun _ => 0) v tries) {E : Emul M M'} {w ps pw c}
    (C : Carries Γ Γ' E w ps pw c slack) (g : Count → Count) (hg : ∀ n, (g n).start = n.start)
    (hok : ∀ P n N, ok P n N → P.Cost (Sum.elim w fun _ => c) N ∧ ok' (E.adv P) (g n) N) :
    Blinds X Γ (fun e lim B => ideal' e lim (E.adv B)) ok (fun n => work' (g n)) (fun q n => ε' q (g n))
      slack v tries := by
  have near : ∀ lim P n N {a b}, ok P n N → gap (Γ'.clients lim (E.adv P)) a ≤ b + 0 →
      gap (Γ.clients lim P) a ≤ b + slack N := fun lim P n N a b o x => by
    have := C.clients lim P N (hok P n N o).1
    refine (gap_trans _ _ _).trans ((add_le_add (sup_le (tsub_le_iff_left.2 this.1) (tsub_le_iff_left.2 this.2))
      (x.trans_eq (add_zero _))).trans_eq (add_comm ..))
  refine ⟨fun lim P n N T a b => ?_, fun hv R P n N T a b => ?_, fun hv R P n N T a b c => ?_,
    fun e => (h.keeps e).adv E, h.laws, fun e lim B => (congrArg _ (by
      simp only [Emul.adv, Comp.sim_map, Functor.map_map])).trans (h.nil e lim (E.adv B))⟩ <;> rw [adv_overCore, ← hg n] <;> refine near _ P n N a ?_
  exacts [h.blind lim _ _ N T (hok P n N a).2 b, h.exact hv R _ _ N T (hok P n N a).2 b,
    h.free hv R _ _ N T (hok P n N a).2 b (c.adv E)]

/-! ### Laws -/
section
omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
variable {Leak' : Type} {H : ∀ q, R q}

theorem gives_snd {β} {c : Comp Q R (Leak × β)} {c' : Comp Q R (Leak' × β)} {f : Leak → Leak'}
    (e : c'.eval H = (c.eval H).map (Prod.map f id)) (g : ∃ o, Gives H c o) :
    (∃ o, Gives H c' o) ∧ ∀ l' b, Gives H c' (l', b) → ∃ l, Gives H c (l, b) := by
  obtain ⟨⟨l, b⟩, g⟩ := g
  rw [g, PMF.pure_map] at e
  refine ⟨⟨_, e⟩, fun l' b' x => ⟨l, ?_⟩⟩
  have : (l', b') ∈ (PMF.pure (f l, b)).support := by
    rw [show PMF.pure (f l, b) = PMF.pure (l', b') from e.symm.trans x]; simp
  cases (PMF.mem_support_pure_iff ..).1 this; exact g

theorem loadLaws_addLeak {E : View → Comp Q R (Leak → Leak')} (hE : ∃ e : View → _, ∀ v, Gives H (E v) (e v))
    (h : S.LoadLaws H) : (S.addLeak E).LoadLaws H := by
  obtain ⟨e, hE⟩ := hE
  have c : ∀ {β} v (c : Comp Q R (Leak × β)), (completed E v c).eval H = (c.eval H).map (Prod.map (e v) id) :=
    fun v c => by
      simp only [completed, Comp.eval_bind, Comp.eval_map, show (E v).eval H = _ from hE v, PMF.pure_map]
      rfl
  have a := fun pk r => gives_snd (c (.load (.full pk r)) _) (h.validate pk r)
  have b := fun sh r => gives_snd (c (.load (.short sh r)) _) (h.stored sh r)
  refine ⟨fun pk r => (a pk r).1, h.shorten, fun sh r => (b sh r).1, fun pk r r' l l' k k' x y => ?_,
    fun pk r l k sh l' k' x y z => ?_⟩
  · exact ((a ..).2 _ _ x).elim fun _ x => ((a ..).2 _ _ y).elim fun _ y => h.same _ _ _ _ _ _ _ x y
  · exact ((a ..).2 _ _ x).elim fun _ x => ((b ..).2 _ _ z).elim fun _ z => h.short _ _ _ _ _ _ _ x y z

theorem loadLaws_mapLeak (f : Leak → Leak') (h : S.LoadLaws H) : (S.mapLeak f).LoadLaws H := by
  have a := fun pk r => gives_snd (f := f) (Comp.eval_map ..) (h.validate pk r)
  have b := fun sh r => gives_snd (f := f) (Comp.eval_map ..) (h.stored sh r)
  refine ⟨fun pk r => (a pk r).1, h.shorten, fun sh r => (b sh r).1, fun pk r r' l l' k k' x y => ?_,
    fun pk r l k sh l' k' x y z => ?_⟩
  · exact ((a ..).2 _ _ x).elim fun _ x => ((a ..).2 _ _ y).elim fun _ y => h.same _ _ _ _ _ _ _ x y
  · exact ((a ..).2 _ _ x).elim fun _ x => ((b ..).2 _ _ z).elim fun _ z => h.short _ _ _ _ _ _ _ x y z

theorem simLaws_mapLeak (f : Leak → Leak') (h : SimLaws X H) : SimLaws (X.mapLeak f) H where
  det := h.det
  devs ck t lens l req st a resp l' d st' b := by
    simp only [May, ClientSim.mapLeak, Comp.eval_map, PMF.mem_support_map_iff] at a b
    obtain ⟨⟨_, _⟩, a, ⟨⟩⟩ := a
    obtain ⟨⟨⟨_, _⟩, _⟩, b, ⟨⟩⟩ := b
    exact h.devs _ _ _ _ _ _ a _ _ _ _ b
  once st resp o st' a resp' o' st'' b := by
    simp only [May, ClientSim.mapLeak, Comp.eval_map, PMF.mem_support_map_iff] at a b
    obtain ⟨⟨⟨_, _⟩, _⟩, a, ⟨⟩⟩ := a
    obtain ⟨⟨⟨_, _⟩, _⟩, b, ⟨⟩⟩ := b
    exact h.once _ _ _ _ a _ _ _ b

theorem may_completed {E : View → Comp Q R (Leak → Leak')} {β v} {c : Comp Q R (Leak × β)} {o}
    (a : May H (completed E v c) o) : ∃ l, May H c (l, o.2) := by
  simp only [May, completed, Comp.eval_bind, Comp.eval_map, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at a
  obtain ⟨x, a, _, -, rfl⟩ := a
  exact ⟨x.1, a⟩

theorem simLaws_addLeak (E : View → Comp Q R (Leak → Leak')) (h : SimLaws X H) : SimLaws (X.addLeak E) H := by
  have fin : ∀ {st r o st'}, May H ((X.addLeak E).finish st r) (o, st') →
      ∃ l, May H (X.finish st.1 r) ((l, o.2), st'.1) := fun a => by
    simp only [May, Comp.eval_map, PMF.mem_support_map_iff] at a
    obtain ⟨x, a, ⟨⟩⟩ := a
    obtain ⟨l, a⟩ := may_completed a
    simp only [May, Comp.eval_map, PMF.mem_support_map_iff] at a
    obtain ⟨⟨⟨_, _⟩, _⟩, b, e⟩ := a
    obtain ⟨_, _, _⟩ := x
    cases e
    exact ⟨_, b⟩
  refine ⟨h.det, fun ck t lens l req st a resp l' d st' b => ?_, fun st resp o st' a resp' o' st'' b => ?_⟩
  · simp only [May, Comp.eval_map, PMF.mem_support_map_iff] at a
    obtain ⟨⟨_, _ | ⟨_, _⟩⟩, a, ⟨⟩⟩ := a
    exact (may_completed a).elim fun _ a => (fin b).elim fun _ b => h.devs _ _ _ _ _ _ a _ _ _ _ b
  · exact (fin a).elim fun _ a => (fin b).elim fun _ b => h.once _ _ _ _ a _ _ _ b

theorem IndLaws.mapLeak (h : IndLaws X) (f : Leak → Leak') : IndLaws (X.mapLeak f) :=
  fun H => ⟨loadLaws_mapLeak f (h H).1, simLaws_mapLeak f (h H).2⟩
end

/-- One form of claims implies another. -/
abbrev Form.Imp (a b : Form Q R) : Prop := ∀ {Leak M S} X Γ ideal ok work ε slack v tries,
  @a Leak M S X Γ ideal ok work ε slack v tries → @b Leak M S X Γ ideal ok work ε slack v tries

theorem blinds_imp : Form.Imp (Q := Q) (R := R) Blinds Blinding := fun _ _ _ _ _ _ _ _ _ => Blinds.blinding

end Sylvanite.Ind
