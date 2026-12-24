import ExactSeeds.Robust.Witness.PointsAdmits
import ExactSeeds.Robust.Witness.PointsPlayBatch
/-! # The controls on admitted forms as whole games

Each program signs a summary for a corrupt prover and asks for two answers. With no test on the form it gets a product of two coefficients of the key,
a bit of `w₁` of a ready attempt, or a coefficient of a nonce, while no message is signed. In the game of the statement it gets nothing. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Affine Lies veil holding only)
open Shares (Rg Seat Place Product Wire)
open Play (four stock)

/-- A program keeps the entries of the table. -/
theorem served_grows {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)} {P : α → Prop}
    {p : Prog (Z ⊕ Z') (Two V V') α} (l : Leaves P p) (T) : Leaves (fun r => P r.1 ∧ Grows T r.2) (p.serve (keeps ν) T) := by
  induction p generalizing T with
  | ret a => exact ⟨l, fun _ _ e => e⟩
  | draw _ _ ih => exact fun b => ih b (l b) T
  | ask x k ih =>
    refine leaves_bind (P := fun r => Grows T r.2) ?_ fun r g => bind_pure ((k r.1).serve (keeps ν) r.2) ▸
      leaves_bind (ih r.1 (l r.1) r.2) fun _ h => ⟨h.1, g.trans h.2⟩
    rcases x with z | z
    · exact fun _ _ _ e => e
    · exact bind_pure (keeps ν (.inr z) T) ▸ leaves_bind (serve_call (h := keeps ν) (.inr z) T ▸ keeps_call z T) fun _ h => h.2

section Tools
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {adm : G.Mem ρ → G.Summary → Prop} {sig : G.Mem ρ → G.Summary → G.Dg → Prop}
  (W : World) (cap : ℕ) (a : Rho × Mat) (s : Pair)
theorem onLoose_of {α : Type} {B : G.Caller ρ W α} {P : Ends ρ α → Prop} (h : ∀ hid, Goes (looseActs adm sig W cap a s hid) (keeps G.uniform)
    (fun r => P (r.1.1, r.1.2.2.1.signed, r.1.2.2.1.given, r.1.2.2.1.values)) B (Mem.start G ρ, State.start (Held.empty ρ), .start _)
      fun _ => none) : Leaves P (onLoose adm sig W cap a s B) := fun hid => by
  simp only [aside, serve_map, Functor.map_map]
  exact leaves_bind (k := fun r => pure _) (h hid) fun _ h => h
/-- All asks but answers run as in the statement. -/
theorem loose_acts (hid) {y : G.Ask ρ} (h : match y with | .answer .. => False | _ => True) (m x) :
    looseActs adm sig W cap a s hid (.inr y) (m, x) = acts ρ W cap a s hid (.inr y) (m, x) := by
  cases y
  case answer => exact h.elim
  all_goals rfl
theorem net_zero {t : G.Streams} (h : t.veil = 0) (j sm c l z) : net t j sm c l z = z := by
  rw [net, veilPoint, h]; exact (congrArg _ (RobustTools.Proof.Veil.veil_zero l)).trans (sub_zero _)
/-- Two answers on one summary, by `l` and `l'`, and a function of their values in the ring `c`. -/
def pair (l l' : G.H) (y : G.Summary) (c : Rg) (φ : G.K c → G.K c → G.K c) : G.Caller ρ W (Option (G.K c)) :=
  asks W (.answer l y) >>= fun o => asks W (.answer l' y) >>= fun o' => pure ((valueOf c o).bind fun z => (valueOf c o').map (φ z))
/-- With no test on the form, both answer under one digest. -/
theorem pair_goes (hid) {l l' : G.H} {y : G.Summary} {c φ} {P : (Option (G.K c) × _) × _ → Prop} {m : G.Mem ρ} {x T} (k : m.known ≠ none)
    (hl : l ∉ G.corrupt) (hl' : l' ∉ G.corrupt) (hj : y.j ∈ G.corrupt)
    (h : ∀ sm T', let z := answerOf ⟨Shares.Wire.value a.2 s x.1.values, m.named⟩ (hid.mix m.streams) y sm
      P ((some (φ (z l c) (z l' c)), m, x), T')) :
    Goes (looseActs (fun _ _ => True) Signed W cap a s hid) (keeps G.uniform) P (pair W l l' y c φ) (m, x) T := by
  refine .step (loose_answer W cap a s hid x k hl trivial (fun _ => .inl hj) T) ?_
  rintro ⟨_, T⟩ ⟨sm, e, -, rfl⟩
  refine .step (loose_answer W cap a s hid x k hl' trivial (fun _ => .inl hj) T) ?_
  rintro ⟨_, T'⟩ ⟨_, -, same, rfl⟩
  obtain rfl := (same _ e).symm
  exact h _ T'
/-- With the test, the first answer is refused. -/
theorem refused_goes (hid) {α : Type} {l : G.H} {y : G.Summary} {m : G.Mem ρ} {x T} {k : G.Answer ρ → G.Caller ρ W (Option α)} (h : ¬ m.Admits y)
    (h' : Leaves (· = none) (k .refused)) :
    Goes (looseActs Mem.Admits Signed W cap a s hid) (keeps G.uniform) (·.1.1 = none) (asks W (.answer l y) >>= k) (m, x) T := by
  refine .step (leaves_served (loose_refuses W cap a s hid _ (.inl h)) _ _) ?_
  rintro ⟨_, T⟩ rfl
  exact leaves_served (P := fun r : _ × _ => r.1 = none) (leaves_served h' _ _) _ _

/-! ## A product of two coefficients of the key -/

variable (j l l' : G.H) (st : G.Dg) (i i' : Fin (5 * 256))
variable (ρ) in
/-- The program names zeros for all known streams and points, and asks `l` and `l'` on the form that multiplies the points on two
coefficients of `s₁`. -/
def multiplies : G.Caller ρ W (Option (G.K .long)) :=
  asks W (.fix quiet 0) >>= fun _ => pair W l l' (onStore j st .long (times .long (.key₁ i) (.key₁ i'))) .long fun z z' =>
    crossed .long l l' z z' / (rise .long 0 l * rise .long 0 l' * (rise .long 0 l - rise .long 0 l'))
variable {j l l'}
/-- **Control.** Let `f` holders be corrupt, the prover among them, and let holders answer with no test on the form. If the public factors of two
honest holders differ, a program of three asks gets the product of two coefficients of `s₁`, while no message is signed. -/
theorem multiplies_shows (full : G.corrupt = G.plus.1) (hj : j ∈ G.corrupt) (hl : l ∉ G.corrupt) (hl' : l' ∉ G.corrupt)
    (ne : rise .long 0 l ≠ rise .long 0 l') : Leaves (fun r => r.1 = some (G.embQ (s.1 i * s.1 i')) ∧ r.2.1 = [])
      (onLoose (fun _ _ => True) Signed W cap a s (multiplies ρ W j l l' st i i')) := by
  refine onLoose_of W cap a s fun hid => ?_
  refine .plain (loose_fix W cap a s hid _) (pair_goes W cap a s hid (by simp [zeroed]) hl hl' hj fun sm _ => ⟨congrArg some ?_, rfl⟩)
  have := times_shows full ⟨Shares.Wire.value a.2 s (Held.empty ρ), (zeroed ρ).named⟩ hid (zeroed ρ).streams j l l' st sm
    (c := .long) (w := .key₁ i) (w' := .key₁ i') fun _ _ => by rw [zeroed_named]; exact ⟨rfl, rfl⟩
  simp only [net_zero (t := (zeroed ρ : G.Mem ρ).streams) rfl] at this
  exact (div_eq_iff (mul_ne_zero (mul_ne_zero (rise_ne _ _ (full ▸ hl)) (rise_ne _ _ (full ▸ hl'))) (sub_ne_zero.2 ne))).2 this
/-- **Contrast.** In the game of the statement the same program gets nothing, for two different coefficients. -/
theorem multiplies_refused (ne : i ≠ i') : Leaves (·.1 = none) (G.onPoints ρ W cap a s (multiplies ρ W j l l' st i i')) := by
  rw [← onLoose_standard]
  refine onLoose_of W cap a s fun hid => ?_
  exact .plain (loose_fix W cap a s hid _) (refused_goes W cap a s hid (times_refused _ _ _ (by simpa using ne)) fun _ => rfl)
end Tools

/-! ## Among four holders -/

variable {G : Engine four} {ρ : Rule}
/-- With holder 0 corrupt the public factors of two holders differ. -/
theorem rise_apart (p : G.plus.1 = {0}) (c : Rg) {l l' : G.H} (ne : l ≠ l') : rise c 0 l ≠ rise c 0 l' := fun e => by
  simp only [rise, Points.phi, p, prod_singleton] at e
  have u := isUnit_ringInverse.2 ((G.slotsK c).slot 0 0)
  exact ((G.ptsK c).apart l l' ne).ne_zero (by linear_combination mul_right_cancel₀ u.ne_zero e)
namespace Choices
variable (x : Choices G ρ) (W : World)
/-- The acts of the batch up to the offer, and then the program `k` on the digest. -/
def offers {α : Type} (k : G.Dg → G.Caller ρ W α) : G.Caller ρ W α :=
  ask W (.fix x.known x.key) >>= fun _ => ask W (.plain (.approve 1 x.msg)) >>= fun _ => ask W (.plain (.approve 2 x.msg)) >>= fun _ =>
  ask W (.plain (.name stock)) >>= fun _ => ask W (.plain (.join 1 0)) >>= fun _ => ask W (.plain (.join 2 0)) >>= fun _ =>
  ask W (.plain (.join 3 0)) >>= fun _ => ask W (.offer x.offer) >>= fun o => k (match o with | .digest g => g | _ => Classical.arbitrary _)
theorem prepare_eq {α : Type} (k : G.Dg → G.Caller ρ W α) : x.prepare W x.msg k = x.offers W fun g => ask W (.go g) >>= fun _ =>
    ask W (.verdict 1 0 true x.points) >>= fun _ => ask W (.verdict 2 0 true x.points) >>= fun _ => k g := rfl
/-- The program asks holder 1 on a summary that reads coefficient `i` of the kept part of the nonce, lets the batch go on, and asks again. -/
def again (st : G.Dg) (i : Fin (3 * 256)) : G.Caller ρ W (Option (G.K .long)) :=
  let y := onStore 0 st .long (reads .long (.kept (0, 0) i) 0)
  x.offers W fun g => asks W (.answer 1 y) >>= fun o => ask W (.go g) >>= fun _ => asks W (.answer 1 y) >>= fun o' =>
    pure ((valueOf .long o).bind fun z => (valueOf .long o').map fun z' => (z' - z) / rise .long 0 1)
/-- The program makes the batch ready, and asks the holders 1 and 2 on the form modulo `q` that reads a point on a bit of `w₁`. -/
def crosses (st : G.Dg) (k : Fin (6 * 256)) (i : Fin 4) : G.Caller ρ W (Option (G.K .long)) :=
  x.prepare W x.msg fun _ => pair W 1 2 (onStore 0 st .long (across .long .two (.top (0, 0) k i))) .long fun z z' =>
    crossed .long 1 2 z z' / (rise .long 0 2 - rise .long 0 1)
/-- Each of the two programs makes one offer and asks for two answers. -/
theorem answers_counts (st n k i) : Counts.Bound (G := G) ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 2⟩ (x.again W st n) ∧
    Counts.Bound (G := G) ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 2⟩ (x.crosses W st k i) := by
  constructor <;> constructor <;> repeat first | exact trivial | refine calls_step rfl fun _ => ?_
variable {adm : G.Mem ρ → G.Summary → Prop} {sig : G.Mem ρ → G.Summary → G.Dg → Prop} {cap : ℕ} (a : Rho × Mat) (s : Pair)
  (hc : G.corrupt = {0}) (cp : 1 ≤ cap)
/-- The state of the rules before the batch goes on. -/
structure Waits (st : St ρ) : Prop where
  batches : st.batches = [⟨stock, false, false, false⟩]
  count : st.count = 0
  joined : ∀ j : Fin 4, j ≠ 0 → (st.party j).joined 0 = some true
  values : st.values = Held.empty ρ
  signed : st.signed = []
include hc
theorem offers_goes (hid) {α : Type} {P} {k : G.Dg → G.Caller ρ W α} (h : ∀ g st T, Waits st →
    Goes (looseActs adm sig W cap a s hid) (keeps G.uniform) P (k g) (x.offered g, st, .start _) T) :
    Goes (looseActs adm sig W cap a s hid) (keeps G.uniform) P (x.offers W k) (Mem.start G ρ, State.start (Held.empty ρ), .start _)
      fun _ => none := by
  have e {y} (n) (m x) := loose_acts (adm := adm) (sig := sig) W cap a s hid (y := y) n m x
  refine .plain ((e trivial ..).trans (x.host_fix ..)) (.plain ((e trivial ..).trans (host_approve ..))
    (.plain ((e trivial ..).trans (host_approve ..)) (.plain ((e trivial ..).trans (x.host_name ..)) ?_)))
  refine .plain ((e (y := .plain (.join 1 0)) trivial ..).trans (host_join W cap a s hid hc _ (by simp) rfl rfl)) ?_
  refine .plain ((e (y := .plain (.join 2 0)) trivial ..).trans (host_join W cap a s hid hc _ (by simp) rfl rfl)) ?_
  refine .plain ((e (y := .plain (.join 3 0)) trivial ..).trans (host_join W cap a s hid hc _ (by simp) rfl rfl)) ?_
  refine .step (leaves_served (e (y := .offer x.offer) trivial .. ▸ x.host_offer W cap a s hid _) _ _) ?_
  rintro ⟨_, T⟩ ⟨g, rfl⟩
  refine h g _ T ⟨rfl, rfl, fun j n => ?_, rfl, rfl⟩
  rcases (by decide : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3) j n with rfl | rfl | rfl <;> rfl
include cp
theorem go_goes (hid) {α : Type} {P} {k : G.Answer ρ → G.Caller ρ W α} {g st T} (w : Waits st) (h : ∀ n o v T', Grows T T' →
    Goes (looseActs adm sig W cap a s hid) (keeps G.uniform) P (k (.plain .done))
      (x.going g, { st with batches := [⟨stock, true, false, false⟩], count := n, owner := o, values := v }, .start _) T') :
    Goes (looseActs adm sig W cap a s hid) (keeps G.uniform) P (ask W (.go g) >>= k) (x.offered g, st, .start _) T := by
  refine .step (served_grows (loose_acts W cap a s hid (y := .go g) trivial .. ▸
    x.host_go W cap a s hid hc cp g w.batches w.count fun j n => by simp [w.joined j n]) _) ?_
  rintro ⟨_, T'⟩ ⟨⟨n, o, v, rfl⟩, grow⟩
  exact h n o v T' grow
theorem prepare_goes (hid) {α : Type} {P} {k : G.Dg → G.Caller ρ W α} (h : ∀ g st T, st.signed = [] →
    Goes (looseActs adm sig W cap a s hid) (keeps G.uniform) P (k g) (x.passed g, st, .start _) T) :
    Goes (looseActs adm sig W cap a s hid) (keeps G.uniform) P (x.prepare W x.msg k) (Mem.start G ρ, State.start (Held.empty ρ), .start _)
      fun _ => none := by
  have e {y} (n) (m x) := loose_acts (adm := adm) (sig := sig) W cap a s hid (y := y) n m x
  rw [prepare_eq]
  refine x.offers_goes W a s hc hid fun g st T w => ?_
  refine x.go_goes W a s hc cp hid w fun n o v T _ => ?_
  refine .plain ((e trivial ..).trans (x.host_pass W cap a s hid hc _ (by simp) rfl (w.joined 1 (by simp)))) ?_
  rw [if_pos (show ¬ (x.going g).passed 0 from id)]
  refine .plain ((e trivial ..).trans (x.host_pass W cap a s hid hc _ (by simp) rfl (w.joined 2 (by simp)))) ?_
  rw [if_neg (not_not.2 (by simp))]
  exact h g _ T w.signed
variable (p : G.plus.1 = {0})
include p
/-- **Control.** Among four holders with holder 0 corrupt, let holders answer with no test on the form. The program that asks before and after
the batch goes on gets a coefficient of the kept part of the nonce, while no message is signed. -/
theorem again_shows (st i) : Leaves (fun r => r.1 = some (G.embQ (r.2.2.2.kept (0, 0) i)) ∧ r.2.1 = [])
    (onLoose (fun _ _ => True) Signed W cap a s (x.again W st i)) := by
  refine onLoose_of W cap a s fun hid => ?_
  rw [again]
  refine x.offers_goes W a s hc hid fun g st' T w => ?_
  refine .step (loose_answer W cap a s hid _ (by simp [offered, Mem.offer]) (by simp [hc]) trivial (fun _ => .inl (by simp [hc, onStore])) T) ?_
  rintro ⟨_, T⟩ ⟨sm, e, -, rfl⟩
  refine x.go_goes W a s hc cp hid w fun n o v T' grow => ?_
  refine .step (loose_answer W cap a s hid _ (by simp [going, offered, Mem.offer]) (by simp [hc]) trivial
    (fun _ => .inl (by simp [hc, onStore])) T') ?_
  rintro ⟨_, T''⟩ ⟨_, -, same, rfl⟩
  obtain rfl := (same _ (grow _ _ e)).symm
  refine ⟨congrArg some ((div_eq_iff (rise_ne _ _ (by simp [p]))).2 ?_), w.signed⟩
  exact changed_shows ⟨Shares.Wire.value a.2 s st'.values, (x.offered g).named⟩ ⟨Shares.Wire.value a.2 s v, (x.offered g).named⟩ 0 1 st sm
    (hid.mix (x.offered g).streams) (c := .long) (w := .kept (0, 0) i) 0 (by rw [w.values]; exact Int.cast_zero) fun _ _ => rfl
/-- **Control.** Among four holders with holder 0 corrupt, let holders answer with no test on the form, and let the program name zeros as known veils
and as points on the batch. It learns a bit of `w₁` of the ready attempt from two answers modulo `q`, while no message is signed. -/
theorem crosses_shows (V : G.Valid) (z : x.known.veil = 0) (z' : x.points = 0) (st k i) :
    Leaves (fun r => r.1 = some (if Shares.bitOf (tops (a.2.app (modq (r.2.2.2.nonce (0, 0)))) k) i = 0 then 0 else 1) ∧ r.2.1 = [])
      (onLoose (fun _ _ => True) Signed W cap a s (x.crosses W st k i)) := by
  refine onLoose_of W cap a s fun hid => ?_
  rw [crosses]
  refine x.prepare_goes W a s hc cp hid fun g st' T w => ?_
  refine pair_goes W cap a s hid (by simp [passed, going, offered, Mem.offer, Mem.name]) (by simp [hc]) (by simp [hc]) (by simp [hc, onStore])
    fun sm _ => ⟨congrArg some ?_, w⟩
  have := across_shows (hc.trans p.symm) ⟨Shares.Wire.value a.2 s st'.values, (x.passed g).named⟩ hid (x.passed g).streams 0 1 2 st sm
    (c := .long) (c' := .two) V (w := .top (0, 0) k i) (fun _ _ => by simp [passed, Mem.name, Shares.Wire.batch, z']) (by simp [hc]) (by simp [hc])
  simp only [net_zero (t := (x.passed g).streams) z] at this
  exact (div_eq_iff (sub_ne_zero.2 (rise_apart p _ (by decide : (2 : Fin 4) ≠ 1)))).2 this
omit p
/-- **Contrast.** In the game of the statement both programs get nothing. -/
theorem both_refused (st i k i') : Leaves (·.1 = none) (G.onPoints ρ W cap a s (x.again W st i)) ∧
    Leaves (·.1 = none) (G.onPoints ρ W cap a s (x.crosses W st k i')) := by
  simp only [← onLoose_standard]
  refine ⟨onLoose_of W cap a s fun hid => ?_, onLoose_of W cap a s fun hid => ?_⟩
  · rw [again]
    refine x.offers_goes W a s hc hid fun g _ _ _ => ?_
    exact refused_goes W cap a s hid (fun h => (reads_admitted _ _ _ _ _).1 h 0 rfl) fun _ _ => rfl
  · rw [crosses]
    refine x.prepare_goes W a s hc cp hid fun g _ _ _ => ?_
    exact refused_goes W cap a s hid (across_refused (c := .long) (c' := .two) _ _ _ (by decide) _) fun _ => rfl
end Choices
/-- **The premises can be met.** Among four holders with holder 0 corrupt there is an engine at the sizes of the design that meets all premises.
On it the three programs get the product, the coefficient of the nonce and the bit if the form is not tested, and nothing in the game of the statement. -/
theorem forms_met : ∃ G : Engine four, G.Fits ∧ G.Sized ∧ ∀ (ρ : Rule) (x : Choices G ρ) (W : World) a s st i i' n k b,
    i ≠ i' → x.known.veil = 0 → x.points = 0 →
    (Leaves (fun r => r.1 = some (G.embQ (s.1 i * s.1 i')) ∧ r.2.1 = []) (onLoose (fun _ _ => True) Signed W 1 a s (multiplies ρ W 0 1 2 st i i')) ∧
      Leaves (fun r => r.1 = some (G.embQ (r.2.2.2.kept (0, 0) n)) ∧ r.2.1 = []) (onLoose (fun _ _ => True) Signed W 1 a s (x.again W st n)) ∧
      Leaves (fun r => r.1 = some (if Shares.bitOf (tops (a.2.app (modq (r.2.2.2.nonce (0, 0)))) k) b = 0 then 0 else 1) ∧ r.2.1 = [])
        (onLoose (fun _ _ => True) Signed W 1 a s (x.crosses W st k b))) ∧
    Leaves (·.1 = none) (G.onPoints ρ W 1 a s (multiplies ρ W 0 1 2 st i i')) ∧ Leaves (·.1 = none) (G.onPoints ρ W 1 a s (x.again W st n)) ∧
      Leaves (·.1 = none) (G.onPoints ρ W 1 a s (x.crosses W st k b)) := by
  obtain ⟨G, fits, z, c, full, -⟩ : ∃ G : Engine four, G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧ G.corrupt = G.plus.1 ∧ _ := four_full 0 0
  have p := full.symm.trans c
  exact ⟨G, fits, z, fun _ x W a s st i i' n k b ne v y => ⟨⟨multiplies_shows W 1 a s st i i' full (by simp [c]) (by simp [c]) (by simp [c])
    (rise_apart p _ (by decide : (1 : Fin 4) ≠ 2)), x.again_shows W a s c le_rfl p st n, x.crosses_shows W a s c le_rfl p fits.engine v y st k b⟩,
    multiplies_refused W 1 a s st i i' ne, x.both_refused W a s c le_rfl st n k b⟩⟩
end ExactSeeds.Robust.Witness.Controls
