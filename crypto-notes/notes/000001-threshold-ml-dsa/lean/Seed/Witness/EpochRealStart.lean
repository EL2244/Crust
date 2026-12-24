import Seed.Witness.EpochRealTools
import Seed.Witness.SessionSigned
/-! # The session behind the outer layer, the start of the phase, and how the phase follows the session -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World Seed.KeysSim
open Seed.Epoch.Frame (Only)
open Seed.Session.Real (sState expand XCall withSecrets onSeeds SCall SAdversary KCall answerAt)
open Seed.Session.Frame (Safe Book)
variable {w : Seed.EpochReal.World} (seeds : Bool) (pk : w.Pr → w.VK) (ψ : w.Pr → w.Ss) (d : w.SeedDraws) (e :
    w.KeysDraws)
  {α : Type}
abbrev fr := withSecrets w.seed (expand d).1.1 (onSeeds w.kem)
abbrev dr : Seed.Session.Real.Draws (fr d) w.Dg w.Y := (expand d).1.2.to (fr d)
def st (σ : w.State) : Seed.Session.Real.State (fr d) w.Dg :=
  sState (signing pk) w.kem (expand d) (σ.1.filterMap XCall.signed?)
abbrev inside := Seed.EpochReal.World.host seeds pk ψ d e
/-- The game as one host for the adversary's calls. -/
abbrev whole := joined (inside seeds pk ψ d e) front

variable {seeds pk ψ d e} {σ : w.State} {r : w.Run} {u : w.R} {n : Bool}
theorem game_call {x : Seed.Session.Real.Call w.seed w.Dg} (hx : ¬ KCall.Bare (.game x)) (σ : w.State) :
    let o := ends (inside seeds pk ψ d e) (ask (.seed (onGame x))) σ
    o.1 = some (answerAt (fr d) seeds (expand d).1.2 (st pk d σ) (.game x)) ∧ o.2.2 = σ.2 ∧
      st pk d o.2 = Seed.Session.Real.step (dr d) (st pk d σ) Safe (x.to (fr d)) := ⟨if_neg hx, rfl, if_neg hx⟩
theorem standing_ends (σ : w.State) : let o := ends (inside seeds pk ψ d e) (standing r) σ
    (∀ j ∈ parties r, o.1 j = Seed.Session.Real.reply (dr d) (st pk d σ) seeds (st pk d σ) (.standing r j)) ∧
      st pk d o.2 = st pk d σ ∧ o.2.2 = σ.2 :=
  ends_gather (I := fun t => st pk d t = st pk d σ ∧ t.2 = σ.2) _ (fun j _ t a => by
    obtain ⟨b1, b2, b3⟩ := game_call (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) (x := .standing r j) id t
    rw [ends_map, b1, b3, a.1]
    exact ⟨rfl, rfl, b2.trans a.2⟩) σ ⟨rfl, rfl⟩
theorem acts_ends {m} (L : List (Phase.Act Zp w.τ)) (hL : ∀ a ∈ L, a matches .corrupt _ | .erase _) (σ : w.State)
    (hn : σ.2.named = some m) : (ends (inside seeds pk ψ d e) (L.forM fun x => (fun _ => ()) <$> ask (.keys (.act x)))
      σ).2 = (σ.1, { σ.2 with keys := L.foldl (KeysOpen.hostAt w.kem e.1 m.1).step σ.2.keys }) := by
  induction L generalizing σ with
  | nil => rfl
  | cons a L ih =>
    have b : (ends (inside seeds pk ψ d e) ((fun _ => ()) <$> ask (.keys (.act a))) σ).2 =
        (σ.1, { σ.2 with keys := (KeysOpen.hostAt w.kem e.1 m.1).step σ.2.keys a }) := by
      have := hL a List.mem_cons_self
      rw [ends_map, ask, ends_call]
      simp only [inside, World.host, hn]
      cases a <;> first | rfl | cases this
    refine (congrArg Prod.snd (ends_bind _ (fun _ => L.forM _) σ)).trans ?_
    rw [b]
    exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ hn
variable (d) in
/-- In the book b, X holds the parties that are exposed for tails, Y those whose listed process has made its second
erasure, and Z the corrupt ones. -/
structure Lists (b : (fr d).Book) (r : w.Run) (X Y Z : Finset Zp) : Prop where
  read : (fr d).exposedIn b.exposedTail r = X
  wiped : {j ∈ parties r | ∃ π ∈ b.cleared, w.seed.attempt π = r.1 ∧ w.seed.point π = j ∧
    r.2 j = some ((fr d).keys π)} = Y
  corrupt : {j ∈ parties r | w.p.party r.1 j ∈ b.corrupt} = Z
def acts (X Y Z : Finset Zp) : List (Phase.Act Zp w.τ) :=
  X.toList.map Phase.Act.corrupt ++ Y.toList.map Phase.Act.erase ++ Z.toList.map Phase.Act.corrupt
variable {X Y Z : Finset Zp}
theorem follow_ends {m} (hn : σ.2.named = some m) (h : Lists d (st pk d σ).book r X Y Z) :
    let o := (ends (inside seeds pk ψ d e) (follow r) σ).2
    st pk d o = st pk d σ ∧
      o.2 = { σ.2 with keys := (acts X Y Z).foldl (KeysOpen.hostAt w.kem e.1 m.1).step σ.2.keys } := by
  obtain ⟨a, b, c⟩ := standing_ends (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) (r := r) σ
  intro o
  have e1 : {j ∈ parties r | ((ends (inside seeds pk ψ d e) (standing r) σ).1 j).1} = X := by
    rw [← h.read]
    ext j
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := mem_filter.1 x
      exact @of_decide_eq_true _ (_) (a j this.1 ▸ this.2 :)
    · have := (@mem_filter _ _ (_) _ _).1 x
      exact mem_filter.2 ⟨this.1, by rw [a j this.1]; exact @decide_eq_true _ (_) x⟩
  have e2 : {j ∈ parties r | ((ends (inside seeds pk ψ d e) (standing r) σ).1 j).2.1} = Y :=
    (filter_congr fun j hj => by rw [a j hj]; exact @decide_eq_true_iff _ (_)).trans h.wiped
  have e3 : {j ∈ parties r | ((ends (inside seeds pk ψ d e) (standing r) σ).1 j).2.2.1} = Z :=
    (filter_congr fun j hj => by rw [a j hj]; exact @decide_eq_true_iff _ (_)).trans h.corrupt
  have : o = _ := (congrArg Prod.snd (ends_bind _ _ σ)).trans (acts_ends _ (by
    simp only [List.mem_append, List.mem_map]
    rintro _ ((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) <;> rfl) _ (c ▸ hn))
  rw [this, e1, e2, e3, c]
  exact ⟨b, rfl⟩

/-- The states agree on members, on corruption and on second erasures. -/
def Alike (s t : Seed.Session.Real.State (fr d) w.Dg) : Prop := t.mem = s.mem ∧ t.book.corrupt = s.book.corrupt ∧
  t.book.cleared = s.book.cleared ∧ t.book.exposedTail = s.book.exposedTail
theorem Lists.alike {s t} (a : Alike (d := d) s t) (h : Lists d s.book r X Y Z) : Lists d t.book r X Y Z :=
  ⟨a.2.2.2 ▸ h.read, a.2.2.1 ▸ h.wiped, a.2.1 ▸ h.corrupt⟩
theorem alike_step (s) (v) : Alike s (Seed.Session.Real.step (dr d) s Safe (.tail r v)) ∧
    Alike s (Seed.Session.Real.step (dr d) s Safe (.testTail r v)) := by
  simp only [Alike, Seed.Session.Real.step, Book.step, Book.move, true_and]
  constructor <;> split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem test_none {s : Seed.Session.Real.State (fr d) w.Dg} {v} :
    answerAt (fr d) seeds (expand d).1.2 s (.game (.testTail r v)) = none ↔
      ¬ (s.record r ≠ none ∧ (r, v) ∈ (s.book.step Safe (.testTail r v)).tailTests) := by
  change Option.bind (s.record r) (fun D => @ite _ ((r, v) ∈ (s.book.step Safe (.testTail r v)).tailTests) (_) _ _) =
    none ↔ _
  cases s.record r <;> simp
variable (pk d) in
abbrev keeps (σ : w.State) (r : w.Run) (j : Zp) := Seed.Session.Real.kept (dr d) (st pk d σ) r j
theorem start_taken (h0 : σ.2.named = none) (h1 : parties r = w.keys.keys.base.committee) (h2 : w.p.f r.1 = w.f)
    (hm : w.mine r.1)
    (h3 : w.f < #{j ∈ parties r | (keeps pk d σ r j).isSome}) (h4 : (st pk d σ).record r ≠ none)
    (h5 : (r, w.row u) ∈ ((st pk d σ).book.step Safe (.testTail r (w.row u))).tailTests)
    (h : Lists d (st pk d σ).book r X Y Z) : ∃ (σ' : w.State) (θ : Left w.R),
      whole seeds pk ψ d e (.start r u) ((none, n), σ) = (true, (some r, n), σ') ∧ Alike (st pk d σ) (st pk d σ') ∧
      σ'.2 = ⟨some (θ, u), (acts X Y Z).foldl (KeysOpen.hostAt w.kem e.1 θ).step (.start θ.1), σ.2.held⟩ ∧
      θ.1 = parties r \ Seed.Session.dom (p := w.p) r.1 r.2 ∧
      ∀ j ∈ parties r, ∀ y ∈ keeps pk d σ r j, j ∈ θ.2.2 ∧ θ.2.1 j = tails y := by
  obtain ⟨a, b, c⟩ := standing_ends (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) (r := r) σ
  generalize e1 : ends (inside seeds pk ψ d e) (standing r) σ = o₁ at a b c
  obtain ⟨a2, c2, b2⟩ := game_call (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e)
    (x := .testTail r (w.row u)) id o₁.2
  generalize e2 : ends (inside seeds pk ψ d e) (ask (.seed (onGame (.testTail r (w.row u))))) o₁.2 = o₂ at a2 b2 c2
  have k3 := ends_forM (h := inside seeds pk ψ d e) (I := fun t => Alike (st pk d σ) (st pk d t) ∧ t.2 = σ.2)
    (l := (univ.erase u).toList) (g := fun v => (fun _ => ()) <$> ask (.seed (onGame (.tail r (w.row v)))))
    (fun v _ t x => by
      obtain ⟨-, y1, y2⟩ := game_call (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e)
        (x := .tail r (w.row v)) id t
      have z := (alike_step (r := r) (st pk d t) (w.row v)).1
      rw [ends_map]
      exact ⟨y2 ▸ ⟨z.1.trans x.1.1, z.2.1.trans x.1.2.1, z.2.2.1.trans x.1.2.2.1, z.2.2.2.trans x.1.2.2.2⟩,
        y1.trans x.2⟩) o₂.2 ⟨by rw [b2, b]; exact (alike_step _ _).2, c2.trans c⟩
  generalize e3 : ends (inside seeds pk ψ d e) ((univ.erase u).toList.forM fun v =>
    (fun _ => ()) <$> ask (.seed (onGame (.tail r (w.row v))))) o₂.2 = o₃ at k3
  let θ := left r pk d o₃.2.1
  let σ₄ : w.State := (o₃.2.1, ⟨some (θ, u), .start θ.1, σ.2.held⟩)
  obtain ⟨b5, c5⟩ := follow_ends (seeds := seeds) (ψ := ψ) (e := e) (σ := σ₄) rfl (h.alike k3.1)
  refine ⟨(ends (inside seeds pk ψ d e) (follow r) σ₄).2, θ, ?_, b5 ▸ k3.1, c5, rfl, fun j hj y hy => ?_⟩
  · have n3 : ¬ #{j ∈ parties r | (o₁.1 j).2.2.2} ≤ w.f := by
      rw [filter_congr fun j hj => by rw [a j hj]]
      exact not_le.2 h3
    have n4 : ¬ Option.join o₂.1 = none := by
      rw [a2, b]
      exact fun x => test_none.1 x ⟨h4, h5⟩
    have e4 : ∀ a, ends (inside seeds pk ψ d e) (ask (.begin r u a)) o₃.2 = ((), σ₄) := fun a => by
      simp only [ask, ends_call, inside, World.host, KeysOpen.serve, k3.2, h0, if_true]
      rfl
    simp only [whole, joined, front]
    rw [if_neg (by simp [h1, h2, hm]), ends_bind, e1, if_neg n3, ends_bind, e2, if_neg n4, ends_bind, e3, ends_bind, e4,
      ends_bind]
    rfl
  · have : Seed.Session.Real.kept (dr d) (st pk d o₃.2) r j = some y := by
      rw [← Option.mem_def.1 hy, keeps, Seed.Session.Real.kept, Seed.Session.Real.kept, k3.1.1]
    exact ⟨mem_filter.2 ⟨hj, Option.isSome_iff_exists.2 ⟨y, this⟩⟩,
      congrArg (fun x : Option _ => (x.map tails).getD _) this⟩
theorem start_refused (h5 : (r, w.row u) ∉ ((st pk d σ).book.step Safe (.testTail r (w.row u))).tailTests) :
    (whole seeds pk ψ d e (.start r u) ((none, n), σ)).1 = false := by
  obtain ⟨-, b, -⟩ := standing_ends (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) (r := r) σ
  obtain ⟨a2, -, -⟩ := game_call (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e)
    (x := .testTail r (w.row u)) id (ends (inside seeds pk ψ d e) (standing r) σ).2
  simp only [whole, joined, front]
  split_ifs
  · rfl
  rw [ends_bind]
  split_ifs
  · rfl
  rw [ends_bind, if_pos]
  · rfl
  rw [a2, b]
  exact test_none.2 fun x => h5 x.2
/-- Before the start, a call to the session's game is passed on. -/
theorem early {x : Seed.Session.Real.Call w.seed w.Dg} (h1 : ¬ KCall.Bare (.game x)) (h2 : ¬ Barred (onGame x)) :
    ∃ a σ', whole seeds pk ψ d e (.seed (onGame x)) ((none, n), σ) = (a, (none, n), σ') ∧ σ'.2 = σ.2 ∧
      st pk d σ' = Seed.Session.Real.step (dr d) (st pk d σ) Safe (x.to (fr d)) :=
  ⟨_, (onGame x :: σ.1, σ.2), by simp only [whole, joined, front, if_neg h2]; rfl, rfl, if_neg h1⟩
theorem seed_shown (π : w.Pr) (s) : (whole seeds pk ψ d e (.phaseSeed π) (s, σ)).1 =
    (if π ∈ (st pk d σ).book.exposedTail then some (ψ π) else none) ∧
      (whole seeds pk ψ d e (.phaseSeed π) (s, σ)).2.2.2 = σ.2 := by
  obtain ⟨a, b, -⟩ := game_call (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) (x := .bared π) id σ
  simp only [whole, joined, front]
  rw [ends_bind, a]
  by_cases c : π ∈ (st pk d σ).book.exposedTail
  · rw [if_pos c, if_pos (by exact congrArg some (decide_eq_true c))]; exact ⟨rfl, b⟩
  · rw [if_neg c, if_neg (by exact fun x => c (of_decide_eq_true (Option.some.inj x)))]; exact ⟨rfl, b⟩
end Seed.Witness.EpochReal
