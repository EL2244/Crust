import Gyre.Party.Proof.HonestDefs
import Gyre.Engine.Proof.ProgressChance
import Gyre.Engine.Proof.ProgressSets
import Gyre.Engine.Proof.GyreGood
import Gyre.Band.Engine.Proof.Good
/-! # An honest batch: the programs in the clear and on pairs -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Circuit (Circ keyPrepare keyFinish)
open Gyre.Engine (Plan keygen spend together afterSet keyRest)
open Gyre.Engine (bySums check folds batch Ext PlainRounds stepClear jointRound Suite)
open Gyre.Engine.Witness (Leads complete value_eq)
open Gyre.Engine.Progress
variable (H : Bytes → Out) (E : Rho → Mat) {α : Type}

/-- The form of a program before its lock, on true sums and any challenges: at most `d` rounds of sums, a challenge only after sums,
and then an echo and one opening. -/
def Shape : Plan Fq → Bool → ℕ → Prop
  | .sum v k, _, d => 0 < d ∧ v.length ≤ 2 ^ 24 ∧ Shape (k v) true (d - 1)
  | .coin f, b, d => b = true ∧ ∀ r, Shape (f r) false d
  | .echo P, _, _ => ∃ u g, P = .show u [] g ∧ u.length ≤ 2 ^ 24 ∧ (g u = .stop ∨ ∃ K, g u = .lock K)
  | .stop, _, _ => True
  | _, _, _ => False
theorem Shape.mono : ∀ {P : Plan Fq} {b d d'}, Shape P b d → d ≤ d' → Shape P b d'
  | .sum _ _, _, _, _, h, l => ⟨by have := h.1; omega, h.2.1, h.2.2.mono (by omega)⟩
  | .coin _, _, _, _, h, l => ⟨h.1, fun r => (h.2 r).mono l⟩
  | .echo _, _, _, _, h, _ => h
  | .stop, _, _, _, _, _ => trivial
theorem shape_ite {p : Prop} {_ : Decidable p} {x y : Plan Fq} {b d} (hx : Shape x b d) (hy : Shape y b d) :
    Shape (if p then x else y) b d := by split_ifs <;> assumption
theorem shape_stop {b d} : Shape .stop b d := trivial
theorem ite_or {β : Type} {p : Prop} {_ : Decidable p} {x y : β} : (if p then x else y) = x ∨ (if p then x else y) = y := by
  split_ifs <;> simp
theorem shape_ends {u : List Fq} {g : List Fq → Plan Fq} {b d} (hu : u.length ≤ 2 ^ 24) (hg : g u = .stop ∨ ∃ K, g u = .lock K) :
    Shape (.echo (.show u [] g)) b d := ⟨u, g, rfl, hu, hg⟩
theorem shape_fold {n m w} {l X Y : ℕ → Ext Fq} {Z k b d} (hn : n ≤ 16) (h : ∀ r X Y Z, Shape (k r X Y Z) false d) :
    Shape (Engine.fold n m w l X Y Z k) b (d + 1) :=
  ⟨by omega, by simp [List.length_flatMap]; omega, rfl, fun _ => h ..⟩
theorem shape_folds (τ : ℕ → Fq) (k : Plan Fq) (i m w X Y Z) : Shape (folds τ k i m w X Y Z) false (i + 1) := by
  have last : ∀ (X Y : ℕ → Ext Fq) (Z : Ext Fq), Shape (Engine.fold 2 1 0 (fun u => Ext.read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop) false (0 + 1) := by
    intro X Y Z
    refine shape_fold (by omega) fun r F G E => ?_
    with_reducible refine shape_ite shape_stop (shape_ends ?_ ?_)
    · simp
    · with_reducible exact ite_or.symm.imp id fun e => ⟨_, e⟩
  induction i generalizing m w X Y Z with
  | zero => rw [folds]; exact last X Y Z; intro _ _ h; cases h
  | succ i ih =>
    match m with
    | m + 2 => rw [folds]; exact shape_fold le_rfl fun r X Y Z => ih ..
    | 0 => rw [folds]; exact (last X Y Z).mono (by omega); intro _ _ _ h; cases h
    | 1 => rw [folds]; exact (last X Y Z).mono (by omega); intro _ _ _ h; cases h
theorem shape_check (τ : ℕ → Fq) (cs) (k : Plan Fq) : Shape (check τ cs k) true 7 := by
  unfold check; split_ifs
  · trivial
  · exact ⟨rfl, fun _ => shape_folds ..⟩
theorem shape_bySums (τ : ℕ → Fq) (k : α → Plan Fq) (c : Circ Fq α) (cs b) (hb : b = true ∨ c.run.1 ≠ [])
    (h : (c.run.1.map List.length).sum ≤ 2 ^ 24) : Shape (bySums (fun a cs => check τ cs (k a)) c cs) b (c.run.1.length + 7) := by
  induction c generalizing cs b with
  | ret a => obtain rfl := hb.resolve_right (by simp [Circ.run]); exact shape_check ..
  | ask r c ih =>
    simp only [Circ.run, List.map_cons, List.sum_cons, List.length_cons] at h ⊢
    refine ⟨by omega, by rw [value_eq]; omega, ?_⟩
    show Shape (bySums _ (c _) _) true _
    rw [value_eq]
    exact (ih _ _ _ (.inl rfl) (by omega)).mono (by omega)
theorem slim_band (A τ) : Slim (Band.Circuit.prepare A τ) 10 157295 := by
  unfold Band.Circuit.prepare
  dsimp only
  refine slim_step (d := 9) (n := 46890) _ _ fun _ _ => ?_
  refine (slim_opens 5660 0 _ _).bind (d' := 8) (n' := 41230) fun _ => ?_
  refine slim_step (d := 7) (n := 38400) _ _ fun _ _ => ?_
  exact (slim_rounding _ _ _ _).bind (d' := 0) (n' := 0) fun _ => trivial
theorem suite_ind {P : Suite → Prop} (x : Task) (h1 : x.wide = true → P Band.Engine.band) (h2 : ¬ x.wide = true → P Engine.gyre) :
    P x.suite := by
  unfold Task.suite; split_ifs with h; exacts [h1 h, h2 h]
/-- Both forms are good, prepare in ten rounds and begin with a round. -/
def Task.good (x : Task) : x.suite.Good := by
  unfold Task.suite; split_ifs; exacts [Band.Engine.good, Engine.gyreGood]
theorem suite_prepare (x : Task) : x.suite.rounds = 10 ∧ 0 < x.suite.len ∧ (∀ A τ, Slim (x.suite.prepare (S := Fq) A τ) 10 157295) ∧
    ∀ A (τ : _ → Fq), (x.suite.prepare A τ).run.1 ≠ [] := by
  refine suite_ind (P := fun Γ => Γ.rounds = 10 ∧ 0 < Γ.len ∧ (∀ A τ, Slim (Γ.prepare (S := Fq) A τ) 10 157295) ∧
    ∀ A (τ : _ → Fq), (Γ.prepare A τ).run.1 ≠ []) x (fun _ => ?_) fun _ => ?_
  · exact ⟨rfl, by decide, slim_band, fun _ _ => List.cons_ne_nil _ _⟩
  · exact ⟨rfl, by decide, fun A τ => (slim_prepare A τ).mono le_rfl (by omega), fun _ _ => List.cons_ne_nil _ _⟩
theorem together_length (g : Bool) (n : ℕ) (cs : List (Circ Fq α)) : (together g n cs).run.1.length ≤ n := by
  induction n generalizing cs with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hc : ∀ c ∈ cs, Engine.Ended c
    · rw [Engine.together_ended _ _ hc]; simp [Circ.run]
    · rw [Engine.together_succ _ _ hc]; simpa [Circ.run] using ih _
theorem readyIn_ended {ρ : Type} (l : List (Circ Fq (Option ρ))) (h : ∀ c ∈ l, Engine.Ended c) :
    Engine.readyIn l = (l.map (·.run.2)).filterMap id := by
  rw [Engine.readyIn, List.filterMap_map]
  exact List.filterMap_congr fun c hc => by obtain ⟨a, rfl⟩ := h c hc; rfl
theorem shape_keygen (τ : ℕ → Fq) :
    Shape (keygen E τ) false 20 ∧ Leads (keygen E τ) (· = keyRest E (keyPrepare fun t => τ (2944 + t)).run.2) := by
  have s := slim_key fun t => τ (2944 + t)
  rw [Engine.keygen_eq]
  refine ⟨(shape_bySums τ _ (keyPrepare fun t => τ (2944 + t)) _ _ (.inr (List.cons_ne_nil _ _)) (s.total.trans (by norm_num))).mono (by have := slim_length s; omega),
    complete τ _ _ (s.total.trans (by norm_num))⟩
theorem shape_sign (x : Task) (a : Rho × Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (w : ℕ) {B : ℕ} (hB : 1 ≤ B ∧ B ≤ 64) (τ : ℕ → Fq) :
    Shape (Engine.sign x.suite H a t s1 w B τ) false 20 ∧ Leads (Engine.sign x.suite H a t s1 w B τ) (· = spend x.suite H (.of a t) t s1 w (2 * B) none
      ((List.range B).filterMap fun b => (x.suite.prepare a.2 fun i => τ (2944 + x.suite.len * b + i)).run.2)) := by
  obtain ⟨h1, -, h3, h4⟩ := suite_prepare x
  have tot : ((Engine.prepareAll x.suite a.2 B τ).run.1.map List.length).sum ≤ 2 ^ 24 := by
    refine (together_total _ _).trans ((List.sum_le_card_nsmul _ 157295 fun y hy => ?_).trans ?_)
    · simp only [List.map_map, List.mem_map] at hy
      obtain ⟨b, -, rfl⟩ := hy
      exact (h3 ..).total
    · simp only [List.length_map, List.length_range, smul_eq_mul]; omega
  have ask : ¬ ∀ c ∈ (List.range B).map fun b => x.suite.prepare a.2 fun i => τ (2944 + x.suite.len * b + i), Engine.Ended c :=
    fun h => h4 _ _ ((Engine.ended_iff _).1 (h _ (List.mem_map_of_mem (a := 0) (List.mem_range.2 (by omega)))))
  rw [Engine.sign_eq]
  refine ⟨(shape_bySums τ _ _ _ _ (.inr ?_) tot).mono (by have := together_length true x.suite.rounds ((List.range B).map fun b =>
    x.suite.prepare a.2 fun i => τ (2944 + x.suite.len * b + i)); unfold Engine.prepareAll; omega), ?_⟩
  · rw [Engine.prepareAll, h1, Engine.together_succ _ _ ask]; exact List.cons_ne_nil _ _
  · have := complete τ (Engine.prepareAll x.suite a.2 B τ) (fun left => spend x.suite H (.of a t) t s1 w (2 * B) none (Engine.readyIn left))
      (tot.trans (by norm_num))
    have e : Engine.readyIn (Engine.prepareAll x.suite a.2 B τ).run.2 =
        (List.range B).filterMap fun b => (x.suite.prepare a.2 fun i => τ (2944 + x.suite.len * b + i)).run.2 := by
      unfold Engine.prepareAll
      rw [readyIn_ended _ (together_ends _ _ fun c hc => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc; exact h1 ▸ slim_length (h3 ..)), Engine.together_run_snd, List.map_map, List.filterMap_map]
      rfl
    rwa [e] at this
def ptHom (i : ℕ) : Two →ₐ[Fq] Fq := (aeval (i : Fq)).comp (AlgHom.fst Fq Fq[X] Fq)
theorem ptHom_eq (i : ℕ) : ⇑(ptHom i) = pt i := funext fun a => by simp [ptHom, pt]
def noSetup : Engine.Setup := ⟨0, 0, 0, 0, 0, ∅, fun _ _ => 0⟩
theorem keygen_in {S : Type} [CommRing S] [Algebra Fq S] (τ : ℕ → S) :
    keygen E τ = Engine.programIn (p := noSetup) Engine.gyre H E 14488 0 τ .keygen := rfl
theorem sign_in {S : Type} [CommRing S] [Algebra Fq S] (x : Task) (a : Rho × Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (w B : ℕ) (τ : ℕ → S) :
    Engine.sign x.suite H a t s1 w B τ =
      Engine.programIn (p := noSetup) x.suite H (fun _ => a.2) (2944 + x.suite.len * B) s1 τ (.sign ⟨fun _ => none, [], a.1, t⟩ w B) := by
  simp [Engine.programIn, Nat.mul_div_cancel_left _ (suite_prepare x).2.1]
/-- The programs on pairs. -/
theorem pair_keygen {f : ℕ} (T : ℕ → Fq[X]) (low : ∀ t, (T t).natDegree ≤ f) : let M : Plan Two := keygen E fun t => (T t, 0)
    (∃ v k, M = .sum v k) ∧ M.map Prod.snd = keygen E 0 ∧ (∀ i, M.map (pt i) = keygen E fun t => (T t).eval (i : Fq)) ∧
      (M.map Prod.fst).Low f := by
  intro M
  have map {S : Type} [CommRing S] [Algebra Fq S] (φ : Two →ₐ[Fq] S) : M.map φ = keygen E (φ ∘ fun t => (T t, 0)) := by
    have := Engine.programIn_map (p := noSetup) φ Engine.gyreGood (fun _ _ => 0) E 14488 0 (fun t => (T t, 0)) .keygen
    exact this.symm
  refine ⟨⟨_, _, rfl⟩, map (AlgHom.snd Fq Fq[X] Fq), fun i => ptHom_eq i ▸ map (ptHom i), ?_⟩
  rw [show M.map Prod.fst = _ from map (AlgHom.fst Fq Fq[X] Fq), keygen_in (fun _ _ => 0)]
  exact Engine.low_programIn Engine.gyreGood _ _ _ _ _ _ (fun _ => by simp) low
theorem pair_sign {f : ℕ} (x : Task) (a : Rho × Mat) (t : Vec 6 Fq) (w : ℕ) {B : ℕ} (hB : 1 ≤ B) (T : ℕ → Fq[X]) (P : Vec 5 Fq[X])
    (low : ∀ t, (T t).natDegree ≤ f) (lowP : ∀ j, (P j).natDegree ≤ f) :
    let M : Plan Two := Engine.sign x.suite H a t (fun j => (P j, 0)) w B fun t => (T t, 0)
    (∃ v k, M = .sum v k) ∧ M.map Prod.snd = Engine.sign x.suite H a t 0 w B 0 ∧
      (∀ i, M.map (pt i) = Engine.sign x.suite H a t (fun j => (P j).eval (i : Fq)) w B fun t => (T t).eval (i : Fq)) ∧
      (M.map Prod.fst).Low f := by
  intro M
  have map {S : Type} [CommRing S] [Algebra Fq S] (φ : Two →ₐ[Fq] S) :
      M.map φ = Engine.sign x.suite H a t (φ ∘ fun j => (P j, 0)) w B (φ ∘ fun t => (T t, 0)) := by
    rw [sign_in, Engine.programIn_map φ x.good, ← sign_in]
  refine ⟨?_, map (AlgHom.snd Fq Fq[X] Fq), fun i => ptHom_eq i ▸ map (ptHom i), ?_⟩
  · have e := map (AlgHom.snd Fq Fq[X] Fq)
    obtain ⟨h1, -, -, h4⟩ := suite_prepare x
    rw [Engine.sign_eq, Engine.prepareAll, h1, Engine.together_succ _ 9] at e
    swap
    · exact fun h => h4 _ _ ((Engine.ended_iff _).1 (h _ (List.mem_map_of_mem (a := 0) (List.mem_range.2 (by omega)))))
    cases hM : M <;> rw [hM] at e <;> first | exact ⟨_, _, rfl⟩ | cases e
  rw [show M.map Prod.fst = _ from map (AlgHom.fst Fq Fq[X] Fq), sign_in]
  exact Engine.low_programIn x.good _ _ _ _ _ _ lowP low
/-- On true values each round opens plain values alone. -/
def TruePlain : Circ Fq α → Prop
  | .ret _ => True
  | .ask r k => r.gates = [] ∧ r.plain.length ≤ 2 ^ 24 ∧ TruePlain (k r.plain)
theorem plain_keyFinish (k) : TruePlain (keyFinish E k) ∧ (keyFinish E k).run.1.length = 2 := by
  refine ⟨⟨rfl, by simp, rfl, by simp, trivial⟩, rfl⟩
/-- The set after several openings, and the set that a note begins. -/
def feedAll : Bool → List (Circ Fq (Option Sig) × Vec 6 (ZMod 16)) → List (List Fq) → List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))
  | _, z, [] => z
  | b, z, o :: os => feedAll false (Lead.feed b z o) os
def freshSet (x : Task) (s : Sharing) (note : Engine.Note) : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16)) := note.map fun (d, m) =>
  (if x.wide then Band.Engine.atLeast 3 (Band.Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, 0, (d.getD · 0)⟩ (muOf H E s m))
    else Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, (d.getD · 0)⟩ (muOf H E s m), fun j => -((d.getD j 0).val : ZMod 16))
theorem tail_getD (l : List (List Fq)) (i : ℕ) : l.tail.getD i [] = l.getD (i + 1) [] := by cases l <;> simp
theorem together_plain (j : ℕ) : ∀ cs : List (Circ Fq α), cs ≠ [] → (∀ c ∈ cs, PlainRounds c j (j + 1)) → cs.length ≤ 8 →
    (∀ c ∈ cs, ∀ o ∈ c.run.1, o.length ≤ 4000) → TruePlain (together false j cs) ∧
    (together false j cs).run = ((List.range j).map fun i => cs.flatMap (·.run.1.getD i []), cs.map (stepClear^[j] ·)) := by
  induction j with
  | zero => exact fun cs _ _ _ _ => ⟨trivial, by simp [Engine.together_zero, Circ.run]⟩
  | succ j ih =>
    intro cs ne h few small
    have e0 : (jointRound false cs).plain = cs.flatMap (·.run.1.getD 0 []) := by
      simp only [jointRound, Bool.false_eq_true, if_false, List.map_flatMap]
      exact List.flatMap_congr fun c hc => Engine.plain_first (h c hc)
    have ev : (jointRound false cs).value = cs.flatMap (·.run.1.getD 0 []) := by rw [← e0]; simp [jointRound, Circuit.Round.value]
    obtain ⟨i1, i2⟩ := ih (cs.map stepClear) (by simpa using ne)
      (fun c hc => by obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc; exact Engine.plain_step (h c₀ hc₀)) (by simpa using few) fun c hc o ho => by
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
        exact small c₀ hc₀ o (List.mem_of_mem_tail (Engine.stepClear_run c₀ ▸ ho))
    rw [Engine.together_succ _ _ (Engine.together_running false (n := 1) one_pos (Nat.succ_pos j) ne h).1]
    refine ⟨⟨rfl, ?_, by show TruePlain (together false j (Engine.feed cs _)); rw [e0, Engine.feed_true h]; exact i1⟩, ?_⟩
    · rw [e0, List.length_flatMap]
      refine (List.sum_le_card_nsmul _ 4000 fun y hy => ?_).trans (by simp; omega)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      cases e : c.run.1 with
      | nil => simp
      | cons o l => exact small c hc o (by simp [e])
    · simp only [Circ.run, ev, Engine.feed_true h, i2, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_map,
        Engine.stepClear_run, Function.comp_def, Function.iterate_succ_apply]
      simp only [tail_getD, Nat.succ_eq_add_one]
/-- Two circuits that differ in their held values alone. -/
def Alike (c z : Circ Fq α) : Prop := c.image (fun _ => PUnit.unit.{1}) id = z.image (fun _ => PUnit.unit.{1}) id
theorem Alike.ask {r k} {z : Circ Fq α} (h : Alike (.ask r k) z) :
    ∃ r' k', z = .ask r' k' ∧ (Engine.gatesOf r').length = r.value.length ∧ ∀ o, Alike (k o) (k' o) := by
  cases z with
  | ret => cases h
  | ask r' k' =>
    simp only [Alike, Circ.image, Circ.ask.injEq, Circuit.Round.mk.injEq] at h
    have h1 := congrArg List.length h.1.1; have h2 := congrArg List.length h.1.2
    exact ⟨_, _, rfl, by simp [Engine.gatesOf, Circuit.Round.value] at h1 h2 ⊢; omega, fun o => congrFun h.2 o⟩
theorem Alike.ret {a : α} {z : Circ Fq α} (h : Alike (.ret a) z) : z = .ret a := by
  cases z with
  | ret b => cases h; rfl
  | ask => cases h
theorem after1_append (w : Vec 6 (ZMod 16)) {o : List Fq} (h : o.length = 308) (l : List Fq) : after1 w (o ++ l) = after1 w o := by
  funext j; simp only [after1]; rw [← unpack_take, List.take_left' h]
/-- The coordinator's set moves on with the attempts. -/
theorem feed_alike {ρ : Type} (b : Bool) (c : ρ → Circ Fq (Option Sig)) (w : ρ → Vec 6 (ZMod 16)) :
    ∀ (rs : List ρ) (zs : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))), List.Forall₂ (fun r z => Alike (c r) z.1 ∧ z.2 = w r) rs zs →
    (b = true → ∀ r ∈ rs, ((c r).run.1.getD 0 []).length = 308) → List.Forall₂ (fun r z => Alike (stepClear (c r)) z.1 ∧
      z.2 = if b then after1 (w r) ((c r).run.1.getD 0 []) else w r) rs (Lead.feed b zs (rs.flatMap fun r => (c r).run.1.getD 0 []))
  | _, _, .nil, _ => .nil
  | r :: rs, (z, u) :: zs, .cons ⟨h, e⟩ t, l => by
    have ih := feed_alike b c w rs zs t fun hb r hr => l hb r (List.mem_cons_of_mem _ hr)
    have l0 := fun hb => l hb r List.mem_cons_self
    obtain rfl : u = w r := e
    rw [List.flatMap_cons]
    cases hc : c r with
    | ret a =>
      rw [hc] at h l0
      obtain rfl : z = .ret a := h.ret
      refine .cons ⟨by rw [hc]; rfl, ?_⟩ ih
      cases b
      · rfl
      · simp [Circ.run] at l0
    | ask q k =>
      rw [hc] at h l0
      obtain ⟨q', k', rfl, n, hk⟩ := h.ask
      simp only [Circ.run, List.getD_cons_zero, Lead.feed, n, List.take_left, List.drop_left] at l0 ⊢
      refine .cons ⟨by rw [hc]; exact hk _, ?_⟩ ih
      cases b
      · rfl
      · simp only [hc, Circ.run, List.getD_cons_zero, if_true]; exact after1_append _ (l0 rfl) _
theorem feedAll_alike {ρ : Type} (w : ρ → Vec 6 (ZMod 16)) (rs : List ρ) (j : ℕ) : ∀ (c : ρ → Circ Fq (Option Sig)) zs,
    List.Forall₂ (fun r z => Alike (c r) z.1 ∧ z.2 = w r) rs zs → List.Forall₂ (fun r z => Alike (stepClear^[j] (c r)) z.1 ∧ z.2 = w r) rs
      (feedAll false zs ((List.range j).map fun i => rs.flatMap fun r => (c r).run.1.getD i [])) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    intro c zs h
    have := ih (fun r => stepClear (c r)) _ (feed_alike false c w rs zs h nofun)
    rw [List.range_succ_eq_map, List.map_cons, feedAll, List.map_map]
    simp only [Engine.stepClear_run, tail_getD] at this
    exact this
/-- After the joint openings, the first attempt that still runs is the first that signs. -/
theorem first_running {ρ : Type} (c : ρ → Circ Fq (Option Sig)) (w : ρ → Vec 6 (ZMod 16)) (yes no : Plan Fq) :
    ∀ (rs : List ρ) (zs : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))), List.Forall₂ (fun r z => Alike (c r) z.1 ∧ z.2 = w r) rs zs →
    (∀ r ∈ rs, PlainRounds (c r) 0 1 ∧ ((c r).run.2.isSome ↔ (c r).run.1 ≠ []) ∧ ∀ o ∈ (c r).run.1, o.length ≤ 4000) →
    match rs.findSome? fun r => (c r).run.2.map (·, w r) with
    | none => afterSet yes no (rs.map c) = no
    | some (σ, u) => ∃ v r f, afterSet yes no (rs.map c) = .tell v yes ∧ v.length ≤ 2 ^ 24 ∧ zs.find? Lead.running = some (.ask r f, u) ∧ f v = .ret (some σ)
  | _, _, .nil, _ => rfl
  | r :: rs, (z, u) :: zs, .cons ⟨h, e⟩ t, l => by
    have ih := first_running c w yes no rs zs t fun r hr => l r (List.mem_cons_of_mem _ hr)
    obtain ⟨p, s, sm⟩ := l r List.mem_cons_self
    obtain rfl : u = w r := e
    rw [List.findSome?_cons, List.map_cons]
    cases hc : c r with
    | ret a =>
      rw [hc] at h s
      obtain rfl : z = .ret a := h.ret
      obtain rfl : a = none := by simpa [Circ.run] using s
      exact ih
    | ask q k =>
      rw [hc] at h s p sm
      obtain ⟨q', k', rfl, -, hk⟩ := h.ask
      have v : q.value = q.plain := by simp [Circuit.Round.value, p.1]
      have p2 := p.2.2 q.plain
      have hk := hk q.plain
      simp only [Circ.run, v] at s sm ⊢
      cases e : k q.plain with
      | ask => rw [e] at p2; exact absurd p2.2.1 (by omega)
      | ret a =>
        rw [e] at hk s
        obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 (s.2 (List.cons_ne_nil _ _))
        exact ⟨q.plain, q', k', rfl, (sm _ List.mem_cons_self).trans (by norm_num), rfl, hk.ret⟩
theorem band_shape (A t) (s1 : Vec 5 Fq) (r : Band.Circuit.Ready Fq) (mu) : ∃ o₁ o₂ : List Fq, o₁.length = 308 ∧ o₂.length = 2816 ∧
    ((Band.Circuit.finish H A t s1 r mu).run = ([o₁, o₂], none) ∨ ∃ o₃ : List Fq, o₃.length ≤ 120 ∧
      ((Band.Circuit.finish H A t s1 r mu).run = ([o₁, o₂, o₃], none) ∨
      ∃ o₄ σ, o₄.length = 1280 ∧ (Band.Circuit.finish H A t s1 r mu).run = ([o₁, o₂, o₃, o₄], some σ))) := by
  have one {γ : Type} (b : ℕ) (v : ℕ → Fq) (k : (ℕ → Fq) → Circ Fq γ) : ∃ o : List Fq, o.length = b ∧
      (Circuit.opens 0 0 b v >>= k).run = (o :: (k (o.getD · 0)).run.1, (k (o.getD · 0)).run.2) :=
    ⟨(List.range b).map v, by simp, rfl⟩
  unfold Band.Circuit.finish
  obtain ⟨o₁, l₁, e₁⟩ := one 308 (Circuit.pack 5 16 (r.e - 1)) _
  rw [e₁]
  dsimp only
  obtain ⟨o₂, l₂, e₂⟩ := one 2816 _ _
  rw [e₂]
  refine ⟨o₁, o₂, l₁, l₂, ?_⟩
  dsimp only
  split
  · next few =>
    obtain ⟨o₃, l₃, e₃⟩ := one _ _ _
    rw [e₃]
    refine .inr ⟨o₃, l₃ ▸ few, ?_⟩
    dsimp only
    split
    · obtain ⟨o₄, l₄, e₄⟩ := one 1280 _ _
      rw [e₄]; exact .inr ⟨o₄, _, l₄, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
attribute [local irreducible] Circuit.finish Band.Circuit.finish Circuit.prepare Band.Circuit.prepare Band.Engine.atLeast
/-- The first opening has 308 values, all are short, and there is a signature exactly if more than `j` rounds open. -/
def Closes (j : ℕ) (c : Circ Fq (Option Sig)) : Prop :=
  (c.run.1.getD 0 []).length = 308 ∧ (∀ o ∈ c.run.1, o.length ≤ 4000) ∧ (c.run.2.isSome ↔ j < c.run.1.length)
theorem closes_band (A t) (s1 : Vec 5 Fq) (r mu) : Closes 3 (Band.Engine.atLeast 3 (Band.Circuit.finish H A t s1 r mu)) := by
  unfold Closes
  rw [Band.Engine.atLeast_run]
  obtain ⟨a, b, la, lb, e | ⟨c, lc, e | ⟨d, σ, ld, e⟩⟩⟩ := band_shape H A t s1 r mu <;> rw [e] <;> simp [*] <;> omega
theorem closes_gyre (A t) (s1 : Vec 5 Fq) (r mu) : Closes 2 (Circuit.finish H A t s1 r mu) := by
  unfold Closes
  obtain ⟨a, b, la, lb, e | ⟨c, σ, lc, e⟩⟩ := finish_shape (H := H) A t s1 r mu <;> rw [e] <;> simp [*]
theorem suite_finish (x : Task) : 1 ≤ x.suite.joint ∧ x.suite.joint ≤ 3 ∧
    ∀ A t (s1 : Vec 5 Fq) r mu, Closes x.suite.joint (x.suite.finish H A t s1 r mu) :=
  suite_ind (P := fun Γ => 1 ≤ Γ.joint ∧ Γ.joint ≤ 3 ∧ ∀ A t (s1 : Vec 5 Fq) r mu, Closes Γ.joint (Γ.finish H A t s1 r mu)) x
    (fun _ => ⟨by decide, by decide, closes_band H⟩) fun _ => ⟨by decide, by decide, closes_gyre H⟩
theorem fresh_alike (x : Task) (A t) (s1 : Vec 5 Fq) (mu) : ∀ r, Alike (x.suite.finish H A t s1 r mu)
    (if x.wide then Band.Engine.atLeast 3 (Band.Circuit.finish H A t 0 ⟨0, 0, 0, 0, 0, ((x.suite.pub r).getD · 0)⟩ mu)
      else Circuit.finish H A t 0 ⟨0, 0, 0, 0, ((x.suite.pub r).getD · 0)⟩ mu) := by
  refine suite_ind (P := fun Γ => ∀ r, Alike (Γ.finish H A t s1 r mu)
    (if x.wide then Band.Engine.atLeast 3 (Band.Circuit.finish H A t 0 ⟨0, 0, 0, 0, 0, ((Γ.pub r).getD · 0)⟩ mu)
      else Circuit.finish H A t 0 ⟨0, 0, 0, 0, ((Γ.pub r).getD · 0)⟩ mu)) x (fun h r => ?_) fun h r => ?_
  · have N := (Band.Circuit.Main.natural Fq PUnit.{1} 0 rfl).2 H A t
    rw [if_pos h, Band.Engine.band_back r]
    exact (Band.Engine.atLeast_image _ _ 3 _).symm.trans ((congrArg _ ((N s1 r mu).symm.trans (N 0 ⟨0, 0, 0, 0, 0, r.d⟩ mu))).trans
      (Band.Engine.atLeast_image _ _ 3 _))
  · have N := (Circuit.Main.natural Fq PUnit.{1} 0 rfl).2.2.2 H A t
    rw [if_neg h, Engine.gyre_back r]
    exact (N s1 r mu).symm.trans (N 0 ⟨0, 0, 0, 0, r.d⟩ mu)
theorem stepClear_snd (j : ℕ) (c : Circ Fq α) : (stepClear^[j] c).run.2 = c.run.2 := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih]; cases c <;> rfl
/-- A set of attempts on true values: what the members do after the joint openings, and what the coordinator then holds. -/
theorem set_run (x : Task) (s : Sharing) (s1 : Vec 5 Fq) (m : Bytes) (rs : List (x.suite.Ready Fq)) (ne : rs ≠ []) (few : rs.length ≤ 8) :
    let T := together false x.suite.joint (rs.map (x.suite.finish H (E s.rho) s.t s1 · (muOf H E s m)))
    let zs := feedAll true (freshSet H E x s (rs.map fun r => (x.suite.pub r, m))) T.run.1
    TruePlain T ∧ 1 ≤ T.run.1.length ∧ T.run.1.length ≤ 3 ∧ zs.length = rs.length ∧ ∀ yes no,
      match rs.findSome? (signed H E x.suite s s1 m) with
      | none => afterSet yes no T.run.2 = no
      | some (σ, w) => ∃ v r f, afterSet yes no T.run.2 = .tell v yes ∧ v.length ≤ 2 ^ 24 ∧ zs.find? Lead.running = some (.ask r f, w) ∧ f v = .ret (some σ) := by
  intro T zs
  obtain ⟨j1, j3, sh⟩ := suite_finish H x
  let c (r : x.suite.Ready Fq) := x.suite.finish H (E s.rho) s.t s1 r (muOf H E s m)
  have pl (r) : PlainRounds (c r) x.suite.joint (x.suite.joint + 1) := x.good.plain ..
  obtain ⟨tp, run⟩ := together_plain x.suite.joint (rs.map c) (by simpa using ne)
    (fun _ h => by obtain ⟨r, -, rfl⟩ := List.mem_map.1 h; exact pl r) (by simpa using few)
    fun _ h => by obtain ⟨r, -, rfl⟩ := List.mem_map.1 h; exact (sh _ _ _ r _).2.1
  have r1 : T.run.1 = _ := congrArg Prod.fst run
  have r2 : T.run.2 = rs.map fun r => stepClear^[x.suite.joint] (c r) := (congrArg Prod.snd run).trans (List.map_map ..)
  let w (r : x.suite.Ready Fq) := after1 (fun j => -(((x.suite.pub r).getD j 0).val : ZMod 16)) ((c r).run.1.getD 0 [])
  have al : List.Forall₂ (fun r z => Alike (stepClear^[x.suite.joint] (c r)) z.1 ∧ z.2 = w r) rs zs := by
    obtain ⟨j, hj⟩ : ∃ j, x.suite.joint = j + 1 := ⟨x.suite.joint - 1, by omega⟩
    have h0 := feed_alike true c (fun r j => -(((x.suite.pub r).getD j 0).val : ZMod 16)) rs
      (freshSet H E x s (rs.map fun r => (x.suite.pub r, m)))
      (by rw [freshSet, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]; exact fun r _ => ⟨fresh_alike H x _ _ s1 _ r, rfl⟩)
      fun _ r _ => (sh _ _ _ r _).1
    have := feedAll_alike w rs j (fun r => stepClear (c r)) _ h0
    simp only [zs, r1, hj, List.range_succ_eq_map, List.map_cons, feedAll, List.map_map, List.flatMap_map, Function.iterate_succ_apply]
    simp only [Engine.stepClear_run, tail_getD] at this
    exact this
  refine ⟨tp, by simpa [r1] using j1, by simpa [r1] using j3, al.length_eq.symm, fun yes no => ?_⟩
  have := first_running (fun r => stepClear^[x.suite.joint] (c r)) w yes no rs zs al fun r _ => by
    obtain ⟨a, b⟩ := Engine.plain_iterate (pl r)
    refine ⟨a, ?_, fun o ho => (sh _ _ _ r _).2.1 o (List.mem_of_mem_drop (b ▸ ho))⟩
    rw [stepClear_snd, b, (sh _ _ _ r _).2.2, ne_eq, List.drop_eq_nil_iff, not_le]
  have e : (fun r => (stepClear^[x.suite.joint] (c r)).run.2.map (·, w r)) = signed H E x.suite s s1 m := by
    funext r
    rw [stepClear_snd, signed]
    refine congrArg (Option.map · _) (funext fun σ => congrArg _ (funext fun j => ?_))
    simp only [w, after1, c, muOf]
    rw [show ∀ l : List (List Fq), l.headD [] = l.getD 0 [] from fun l => by cases l <;> rfl]
    ring
  rw [e] at this
  rw [r2]
  exact this
/-- The result of a circuit on true values. -/
def Gives (c : Circ Fq α) (a : α) : Prop := c.run.2 = a
theorem gives_atLeast {n : ℕ} {c : Circ Fq α} {a : α} (h : Gives (Band.Engine.atLeast n c) a) : Gives c a := by
  unfold Gives at *; rwa [Band.Engine.atLeast_run] at h
theorem accepts_gyre {s : Sharing} {κ k} (hk : (keyPrepare κ).run.2 = some k) (ht : (keyFinish E k).run.2 = (s.rho, s.t)) {τ r m σ}
    (hr : Gives (Circuit.prepare (E s.rho) τ) (some r)) (h : Gives (Circuit.finish H (E s.rho) s.t k.s1 r (muOf H E s m)) (some σ)) :
    Env.closed.Pr (accepts (fun x => pure (H x)) 55 (.of (s.rho, E s.rho) s.t) m σ) = 1 := by
  have := Circuit.Main.signs H E κ τ k r m σ hk
  rw [ht] at this
  unfold Gives at hr h; unfold muOf at h
  dsimp only at this
  exact this hr h
theorem accepts_band {s : Sharing} {κ k} (hk : (keyPrepare κ).run.2 = some k) (ht : (keyFinish E k).run.2 = (s.rho, s.t)) {τ r m σ}
    (hr : Gives (Band.Circuit.prepare (E s.rho) τ) (some r))
    (h : Gives (Band.Engine.atLeast 3 (Band.Circuit.finish H (E s.rho) s.t k.s1 r (muOf H E s m))) (some σ)) :
    Env.closed.Pr (accepts (fun x => pure (H x)) 55 (.of (s.rho, E s.rho) s.t) m σ) = 1 := by
  have := Band.Circuit.Main.signs H E κ τ k r m σ hk
  rw [ht] at this
  replace h := gives_atLeast h
  unfold Gives at hr h; unfold muOf at h
  dsimp only at this
  exact this hr h
theorem signed_accepts (x : Task) {s : Sharing} {κ k} (hk : (keyPrepare κ).run.2 = some k) (ht : (keyFinish E k).run.2 = (s.rho, s.t))
    {τ r} (hr : (x.suite.prepare (E s.rho) τ).run.2 = some r) {m σ w} (h : signed H E x.suite s k.s1 m r = some (σ, w)) :
    Env.closed.Pr (accepts (fun x => pure (H x)) 55 (.of (s.rho, E s.rho) s.t) m σ) = 1 := by
  simp only [signed, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨σ', h, rfl, -⟩ := h
  revert τ r
  refine suite_ind (P := fun Γ => ∀ {τ r}, Gives (Γ.prepare (E s.rho) τ) (some r) →
    Gives (Γ.finish H (E s.rho) s.t k.s1 r (muOf H E s m)) (some σ') →
    Env.closed.Pr (accepts (fun x => pure (H x)) 55 (.of (s.rho, E s.rho) s.t) m σ') = 1) x (fun _ τ r hr h => ?_) fun _ τ r hr h => ?_
  · exact accepts_band H E hk ht hr h
  · exact accepts_gyre H E hk ht hr h
end Gyre.Party
