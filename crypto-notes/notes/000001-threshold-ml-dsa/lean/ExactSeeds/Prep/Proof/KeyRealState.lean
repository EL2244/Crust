import ExactSeeds.Prep.Statement.KeyIdeal
import ExactSeeds.Prep.Proof.RealSide
import ExactSeeds.Proof.KeyBatchLaw
/-! # Key generation on the functionality of the engine, seen from the simulation -/
noncomputable section
namespace ExactSeeds.Prep.Key.Sim
open Classical Finset Function KeyBatch
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open Prep.Proof.Sim (Tame mean_pi_split pi_mem pi_unif pick_plus known_pick pick_pick streams_eq values_hand note_self put_cases)
open ExactSeeds.Proof.Batch (leaves_any mean_kernel)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {c g : ℕ} {K : Key.Link G c g} {X : G.Profile} {L : Key.Reading G} {A : Rho → Mat}
  {M : G.Program → G.Matching}
open ExactSeeds.Proof.KeyBatch (earlyBy rhoOf keyBy least least_true mean_redraw early_eq opened_eq key_eq)

/-- A seed and a key. -/
def keys : PMF (Rho × Pair) := (unif Rho).bind fun rho => Stock.key.map (rho, ·)
/-- The residues open `o`, and give the seed and key `k`. -/
def Gave (o : Early c g) (k : Rho × Pair) (ξ : Residues c g) : Prop := earlyBy ξ = o ∧ rhoOf ξ.bits = k.1 ∧ keyBy ξ = o.gives k.2
theorem mean_keys (φ : Early c g → Rho → Option Pair → Residues c g → ℝ≥0∞) :
    (mean (draw c g) fun ξ => φ (earlyBy ξ) (rhoOf ξ.bits) (keyBy ξ) ξ) = mean (openings c g) fun o => mean keys fun k =>
      mean (redraw o k.1 (o.gives k.2)) fun ξ => φ o k.1 (o.gives k.2) ξ := by
  simp only [keys, mean_bind, mean_map]; exact mean_redraw φ
theorem gave {o : Early c g} (ho : o ∈ (openings c g).support) {k} (hk : k ∈ keys.support) {ξ}
    (h : ξ ∈ (redraw o k.1 (o.gives k.2)).support) : Gave o k ξ := by
  have e := mean_keys (c := c) (g := g) fun o rho key ξ => ind (¬ (earlyBy ξ = o ∧ rhoOf ξ.bits = rho ∧ keyBy ξ = key))
  simp only [and_self, not_true, ind_neg not_false, mean_const] at e
  have z := e.symm
  rw [mean, ENNReal.tsum_eq_zero] at z
  have z := (mul_eq_zero.1 (z o)).resolve_left ho
  rw [mean, ENNReal.tsum_eq_zero] at z
  exact not_not.1 ((mean_ind_eq_zero _ _).1 ((mul_eq_zero.1 (z k)).resolve_left hk) ξ h)

variable (X M K L A) in
/-- The premises of the claim. -/
structure Given : Prop where
  profile : X.Ok M
  generates : ∀ x y, X.parse x = some y → Generates K L A y.prog
variable (G c g) in
/-- A state of the simulation. -/
structure St where (book : Book G c g) (s : G.Func) (v : G.Dg → Option (Rho × Pair))
def St.set (t : St G c g) (rid : G.Dg) (y : Page G c g) : St G c g := { t with book := update t.book rid (some y) }
def St.side (t : St G c g) (s : G.Func) : St G c g := { t with s := s }
variable (K) in
/-- The hidden stream of a page, given its openings, seed and key. -/
def keyLaw (s : G.Func) (rid : G.Dg) (y : Page G c g) (k : Rho × Pair) : PMF G.Stream :=
  (redraw y.o k.1 (y.o.gives k.2)).bind fun ξ => (K.rest y.R.req.prog).map (K.build y.R.req.prog (known (s.streams y.R.req.prog rid)) ξ)
variable (K) in
def St.coord (t : St G c g) (rid : G.Dg) : PMF G.Stream := (t.book rid).elim (unif _) fun y =>
  y.a.elim ((t.v rid).elim (keys.bind (keyLaw K t.s rid y)) (keyLaw K t.s rid y)) PMF.pure
/-- The record of the functionality, from that of the simulator and the true values in `R`. -/
def truly (S R : G.Record) : G.Record := { S with las := R.las, priv := R.priv }
def St.dress (t : St G c g) (hid : G.Dg → G.Stream) : G.Func :=
  { t.s with hid := hid, records := fun rid => (t.book rid).elim (t.s.records rid) fun y => (t.s.records rid).map (truly y.R) }
variable (K) in
def St.mean (t : St G c g) (F : G.Func → ℝ≥0∞) : ℝ≥0∞ := Common.mean (Subgaussian.pi (t.coord K)) fun hid => F (t.dress hid)
variable (K A) in
structure PageOk (t : St G c g) (rid : G.Dg) (y : Page G c g) (R : G.Record) : Prop where
  (x : y.R.x = R.x) (req : y.R.req = R.req) (first : y.R.first = R.first) (las : y.R.las = 0) (car : y.R.car = 0) (joined : R.Joined)
  opened : y.o ∈ (openings c g).support
  own : ∀ p v, y.R.own p = some v → ∃ j ∈ G.plus.1, ∃ value, y.R.req.prog.role p = .input j value
  priv : ∀ j, (R.priv j).isSome = (y.R.priv j).isSome
  seen : y.a = none → y.seen = (t.v rid).map fun k => (k.1, Common.image (A k.1) k.2)
  key : ∀ k ∈ t.v rid, k ∈ keys.support
  live : y.a = none → ¬ R.spoiled
  passed : R.first ≠ none → y.R.req.prog.span ≤ y.R.stage ∧ y.a = none
  mended : ∀ a ∈ y.a, y.R.priv = R.priv ∧ ∃ ξ κ, a = K.build y.R.req.prog (known (t.s.streams y.R.req.prog rid)) ξ κ ∧ earlyBy ξ = y.o
variable (X K A) in
structure RecOk (t : St G c g) (rid : G.Dg) (R : G.Record) : Prop where
  (known : t.s.known.isSome) (parse : X.parse R.x = some R.req) (car : R.car = 0) (las : ∀ s l, R.las s l ∈ (G.kind s).W)
  (own : R.own = fun _ => none) (stage : R.stage = 0)
  unopened : t.book rid = none → ¬ R.spoiled ∧ R.first = none
  page : ∀ y, t.book rid = some y → PageOk K A t rid y R
variable (X K A) in
structure Inv (t : St G c g) : Prop where
  salt : ∀ i, t.s.salt i ≠ none → i ∉ G.corrupt ∧ t.s.known.isSome
  record : ∀ rid R, t.s.records rid = some R → RecOk K X A t rid R
  store : ∀ k l v, t.s.store k l = some v → v.1 ∈ (G.kind k).W
  joining : ∀ i n rid, t.s.stand i n = .joined rid → i ∉ G.corrupt
  going : ∀ i n rid r, t.s.stand i n = .going rid r → i ∉ G.corrupt ∧ ∃ R, t.s.records rid = some R ∧ R.Joined
  went : ∀ i n y, t.s.went i n = some y → Tame y.1
  booked : ∀ rid y, t.book rid = some y → ∃ R, t.s.records rid = some R
  values : ∀ rid, t.book rid = none → t.v rid = none
variable (K) in
/-- A page between two calls: its ties hold, or it is mended and cannot pass. -/
def Settled (s : G.Func) (rid : G.Dg) (y : Page G c g) : Prop :=
  (y.a = none → y.Ties K s rid) ∧ (y.a ≠ none → y.R.spoiled ∨ ¬ y.Ties K s rid)
variable (K) in
def Rests (t : St G c g) (S : G.Dg → Prop) : Prop := ∀ rid y, ¬ S rid → t.book rid = some y → Settled K t.s rid y
variable (X K A) in
def Good (t : St G c g) : Prop := Inv K X A t ∧ Rests K t fun _ => False

variable {t : St G c g}
theorem tamed {P : G.Program} (h : Generates K L A P) : Tame P :=
  ⟨h.plain.roles, h.plain.claims, h.plain.carried, h.plain.outputs, h.plain.reads, h.plain.bare⟩
theorem RecOk.plain (h : Given K X L A M) {rid R} (r : RecOk K X A t rid R) : Generates K L A R.req.prog ∧ R.req.prog.Shape X :=
  ⟨h.generates _ _ r.parse, (h.profile.good _ _ r.parse).1.shape⟩
theorem ties_eq {s s' : G.Func} (h : s.known.isSome) (e : s'.known = s.known) (rid : G.Dg) (y : Page G c g) :
    y.Ties K s' rid = y.Ties K s rid := by rw [Page.Ties, Page.Ties, streams_eq h e, known_pick]
/-- The true stream of a page. -/
theorem page_from (h : Inv K X A t) {rid y R} (hy : t.book rid = some y) (hR : t.s.records rid = some R) {hid}
    (hh : hid ∈ (Subgaussian.pi (t.coord K)).support) : (∀ a ∈ y.a, hid rid = a) ∧
    ∃ ξ κ, hid rid = K.build y.R.req.prog (known (t.s.streams y.R.req.prog rid)) ξ κ ∧ earlyBy ξ = y.o ∧ (y.a = none → ∀ k ∈ t.v rid, Gave y.o k ξ) := by
  have p := (h.record rid R hR).page y hy
  have m := pi_mem hh rid
  have law {k} (hk : k ∈ keys.support) {a} (m : a ∈ (keyLaw K t.s rid y k).support) :
      ∃ ξ κ, a = K.build y.R.req.prog (known (t.s.streams y.R.req.prog rid)) ξ κ ∧ Gave y.o k ξ := by
    rw [keyLaw, PMF.mem_support_bind_iff] at m
    obtain ⟨ξ, hξ, m⟩ := m
    obtain ⟨κ, -, m⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    exact ⟨ξ, κ, m.symm, gave p.opened hk hξ⟩
  simp only [St.coord, hy, Option.elim_some] at m
  cases a : y.a with
  | some a₀ =>
    rw [a, Option.elim_some, PMF.mem_support_pure_iff] at m
    obtain ⟨-, ξ, κ, e, o⟩ := p.mended a₀ a
    exact ⟨fun _ h => Option.some.inj h ▸ m, ξ, κ, m.trans e, o, nofun⟩
  | none =>
    refine ⟨nofun, ?_⟩
    rw [a, Option.elim_none] at m
    cases v : t.v rid with
    | some k =>
      rw [v, Option.elim_some] at m
      obtain ⟨ξ, κ, e, o⟩ := law (p.key k v) m
      exact ⟨ξ, κ, e, o.1, fun _ _ h => Option.some.inj h ▸ o⟩
    | none =>
      rw [v, Option.elim_none, PMF.mem_support_bind_iff] at m
      obtain ⟨k, hk, m⟩ := m
      obtain ⟨ξ, κ, e, o⟩ := law hk m
      exact ⟨ξ, κ, e, o.1, fun _ => nofun⟩
/-- A change at one name, with the same side of the parties. -/
theorem Inv.at (h : Inv K X A t) {t' : St G c g} {rid : G.Dg} {y' R'} (book : t'.book = update t.book rid (some y'))
    (s : t'.s = t.s.note rid R') (v : ∀ n ≠ rid, t'.v n = t.v n) (j : R'.Joined) (ok : RecOk K X A t' rid R') : Inv K X A t' := by
  have st : t'.s.streams = t.s.streams := by rw [s]; rfl
  refine ⟨s ▸ h.salt, fun n R e => ?_, s ▸ h.store, s ▸ h.joining, fun i n m r e => ?_, s ▸ h.went, fun n y e => ?_, fun n e => ?_⟩
  · by_cases a : n = rid
    · subst a
      obtain rfl : R' = R := by simpa [s, Setting.Func.note] using e
      exact ok
    · have r := h.record n R (by simpa [s, Setting.Func.note, update_of_ne a] using e)
      refine ⟨s ▸ r.known, r.parse, r.car, r.las, r.own, r.stage, fun b => r.unopened ?_, fun y b => ?_⟩
      · rwa [book, update_of_ne a] at b
      · have p := r.page y (by rwa [book, update_of_ne a] at b)
        exact ⟨p.x, p.req, p.first, p.las, p.car, p.joined, p.opened, p.own, p.priv, v n a ▸ p.seen, v n a ▸ p.key, p.live,
          p.passed, st ▸ p.mended⟩
  · obtain ⟨a, R, b, d⟩ := h.going i n m r (s ▸ e :)
    by_cases c : m = rid
    · exact ⟨a, R', by simp [s, Setting.Func.note, c], j⟩
    · exact ⟨a, R, by simpa [s, Setting.Func.note, update_of_ne c] using b, d⟩
  · by_cases c : n = rid
    · exact ⟨R', by simp [s, Setting.Func.note, c]⟩
    · simpa [s, Setting.Func.note, update_of_ne c] using h.booked n y (by rwa [book, update_of_ne c] at e)
  · have c : n ≠ rid := fun c => by simp [book, c] at e
    rw [v n c]; exact h.values n (by rwa [book, update_of_ne c] at e)
theorem mean_split {β : Type} (rid : G.Dg) (μ : PMF β) (f : β → St G c g) (F : G.Func → ℝ≥0∞)
    (law : ∀ φ, mean (t.coord K rid) φ = mean μ fun b => mean ((f b).coord K rid) φ)
    (rest : ∀ b n, n ≠ rid → (f b).coord K n = t.coord K n) (dress : ∀ b, (f b).dress = t.dress) :
    t.mean K F = mean μ fun b => (f b).mean K F := by
  rw [St.mean, mean_pi_split _ rid μ (fun b => (f b).coord K rid) law]
  refine congrArg _ (funext fun b => ?_)
  rw [St.mean, dress b]
  congr 2
  funext n
  by_cases c : n = rid
  exacts [c ▸ update_self .., (update_of_ne c ..).trans (rest b n c).symm]
theorem coord_other {t' : St G c g} {rid n : G.Dg} {y' R'} (book : t'.book = update t.book rid (some y')) (s : t'.s = t.s.note rid R')
    (v : ∀ n ≠ rid, t'.v n = t.v n) (a : n ≠ rid) : t'.coord K n = t.coord K n := by
  simp only [St.coord, book, s, update_of_ne a, v n a]; rfl
/-- The dressed state after a change at one name. -/
theorem dress_at {t' : St G c g} {rid : G.Dg} {y' R'} (book : t'.book = update t.book rid (some y')) (s : t'.s = t.s.note rid R') (hid) :
    t'.dress hid = (t.dress hid).note rid (truly y'.R R') := by
  simp only [St.dress, book, s, Setting.Func.note]
  congr 1
  funext n
  by_cases a : n = rid
  · simp only [a, update_self, Option.elim, Option.map_some]
  · simp only [update_of_ne a]
theorem dress_none {rid} (h : t.book rid = none) (hid) : (t.dress hid).records rid = t.s.records rid := by simp only [St.dress, h]; rfl
theorem dress_some {rid y R} (h : t.book rid = some y) (hR : t.s.records rid = some R) (hid) :
    (t.dress hid).records rid = some (truly y.R R) := by simp only [St.dress, h, hR]; rfl
theorem dress_same {t' : St G c g} {rid : G.Dg} {y' R'} (book : t'.book = update t.book rid (some y')) (s : t'.s = t.s.note rid R')
    (e : ∀ hid, (t.dress hid).records rid = some (truly y'.R R')) : t'.dress = t.dress :=
  funext fun hid => (dress_at book s hid).trans (note_self (e hid))
theorem mean_congr' {F F' : G.Func → ℝ≥0∞} {t' : St G c g} (a : t'.coord K = t.coord K)
    (e : ∀ hid ∈ (Subgaussian.pi (t.coord K)).support, F (t.dress hid) = F' (t'.dress hid)) : t.mean K F = t'.mean K F' := by
  rw [St.mean, St.mean, a]; exact mean_congr _ e
end ExactSeeds.Prep.Key.Sim
