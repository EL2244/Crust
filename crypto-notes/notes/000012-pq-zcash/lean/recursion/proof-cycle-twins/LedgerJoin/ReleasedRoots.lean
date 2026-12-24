import Twins.LightSimulatedExtraction
import LedgerJoin.LightTwinTokens
import PrunedLedger.ReleasedRoots
/-! The statement splice_ledger, joined to the pruned ledger model with released roots.
The premise StepsSim is the reading hypothesis off the branch; it is a hypothesis of these theorems. -/
open Classical PrunedLedger PrunedLedger.M PrunedLedger.LedgerResults
namespace LazyTwins.Stamp
variable {T : Ty} {Ξ : Type} (P : Rows) (Tb : Table) (H : Hash Nat) (Sc : Scheme Nat) (dc : Nat) (r : M.Row)
  (rt : T.Root → Nat) (stp : List (Row T) → Row T → Ξ → Option Step) (tc : List (Row T) → Ξ → List Call)
/-- the finder's list: tables, validator, mints, moves, and the calls of the box b of releases -/
def callsFinder (γ : Files T) (b : Bx) (l : List (Row T)) (x : Ξ) : List Call := tc l x ++ b.L ++ anCalls Tb H γ.ch ++
  (γ.st.flatMap fun s => rootCalls Tb H r s.1.forms (an Tb H γ.ch s.1.ℓ)) ++
  ((forms γ.ch).flatMap fun y => γ.κs.flatMap fun κ => [(.mint, [y.2.eff.id]), (.cm, [κ, H .mint [y.2.eff.id], (-y.2.eff.vb).toNat])]) ++
  derCalls Tb H dc r (l.filterMap (stp l · x))
/-- **StepsSim**: the reading hypothesis on an unfolding that is off the branch and may end at roots in the box b -/
def StepsSim (S : Sys T) (br : T.Id → T.W → Prop) (G : (T.C → Option T.V) → List (Row T) → Ξ → Prop) (b : Bx) : Prop :=
  ∀ B rl l x, (∀ e ∈ rl, rt e.2 ∈ b.of r) → G B l x → S.LkSim br rl B l → PrunedLedger.Clean H (tc l x) → ∀ n ∈ l,
  let rs := (S.frame n.id n.W).kids.map (·.root); match stp l n x with
    | some s => s.Ok Tb H Sc b.G dc r (rs.map rt) ∧ s.out H dc = rt n.root
    | none => rt n.root ∈ 0 :: rs.map rt
/-- a splice: the files pass, the box b of the pruned ledger model holds releases, tokens and the simulated roots rl, and a form shows a
handle and is no copy -/
def Splice (γ : Files T) (b : Bx) (Hd : Nat → Prop) (rl : List (T.Id × T.Root)) : Prop :=
  γ.Ok Tb H r rt ∧ Room P γ.ch ∧ Reach P Tb Sc dc H b ∧ (∀ e ∈ rl, rt e.2 ∈ b.of r) ∧ (∀ ot ∈ b.ots, Hd ot) ∧
  ∃ x ∈ forms γ.ch, (∃ w ∈ x.2.eff.A ++ x.2.shows ++ [x.2.cms], Hd w) ∧ ¬ Copy b x.2
variable {P Tb H Sc dc r rt stp tc}
/-- **From StepsSim and the pruned ledger model**: a splice gives a break, a handle among the values, or handles that do not name their cells -/
theorem splice {S : Sys T} {br G γ b Hd} (hP : P.Ok) (hT : Tb.Ok) (A : StepsSim Tb H Sc dc r rt stp tc S br G b) {B l x rl}
    (g : G B l x) (k : S.GraphSim br rl B (γ.st.map (·.2)) l) (y : Splice P Tb H Sc dc r rt γ b Hd rl) :
    let L := callsFinder Tb H dc r stp tc γ b l x
    (∃ e, finder H L = some e ∧ PrunedLedger.Break H e) ∨ (∃ w ∈ 0 :: L.map (·.val H), Hd w) ∨ ¬ Rels P b.rel Hd [] := by
  intro L
  refine (upTo_iff.2 fun C : PrunedLedger.Clean H L => by_contra fun n => ?_).symm
  obtain ⟨v, ro, re, hr, tk, f, fm, fh, nc⟩ := y
  let bx : List Step → Bx := fun o => { b with outs := (o.map fun s => (r, s.out H dc)) ++ b.outs, L := L }
  have of : ∀ o, (bx o).of r = o.map (·.out H dc) ++ b.of r := fun o => by
    simp [bx, Bx.of, List.filter_map, Function.comp_def]
  have sb : b.L ⊆ L := by intro; simp [L, callsFinder]; tauto
  have met : ∀ {m : List (Row T)} {o : List Nat} {c}, (∀ n ∈ m, rt n.root ∈ 0 :: (o ++ b.of r)) → Sys.Met rl m c →
      rt c.root ∈ 0 :: (o ++ b.of r) := fun o e =>
    e.elim (fun ⟨n, e, i⟩ => i.2.2 ▸ o n e) fun e => .tail _ (List.mem_append_right _ (hr _ e))
  have g1 : ∀ m ⊆ l, S.LkSim br rl B m → Good P H (bx (m.filterMap (stp l · x))) ∧
      ∀ n ∈ m, rt n.root ∈ 0 :: ((m.filterMap (stp l · x)).map (·.out H dc) ++ b.of r) := fun m s k' => by
    induction m with
    | nil => exact ⟨(re.good (C.mono sb)).mono (on_ag' _) sb (fun _ => id) (fun _ => id) (fun _ => .inl) fun _ => .inl, nofun⟩
    | cons n m ih =>
      obtain ⟨d, o⟩ := ih (fun _ a => s (List.mem_cons_of_mem _ a)) k'.2.2.2
      have a := A B rl l x hr g k.1 (C.mono (by intro; simp [L, callsFinder]; tauto)) n (s List.mem_cons_self)
      have u : ((S.frame n.id n.W).kids.map (·.root)).map rt ⊆ 0 :: ((m.filterMap (stp l · x)).map (·.out H dc) ++ b.of r) :=
        fun v e => by
          rw [List.map_map] at e
          obtain ⟨c, e', rfl⟩ := List.mem_map.1 e
          exact met o (k'.2.2.1 c e')
      cases e : stp l n x with
      | none =>
        simp only [List.filterMap_cons, e] at a ⊢
        exact ⟨d, List.forall_mem_cons.2 ⟨(List.mem_cons.1 a).elim (· ▸ List.mem_cons_self) (u ·), o⟩⟩
      | some t =>
        have c : t.calls Tb H dc r ⊆ L := fun c a => List.mem_append_right _ (List.mem_flatMap.2
          ⟨_, List.mem_filterMap.2 ⟨n, s List.mem_cons_self, e⟩, a⟩)
        simp only [List.filterMap_cons, e] at a ⊢
        have := d.step (T := Tb) (S' := Sc) (dc := dc) (r := r) C c (by
          rw [of]; exact drop0 (a.1.mono u) fun y m => C.2 y (c m))
        exact ⟨this, List.forall_mem_cons.2 ⟨.tail _ (a.2 ▸ .head _), fun n e =>
          (List.mem_cons.1 (o n e)).elim (· ▸ List.mem_cons_self) fun y => .tail _ (.tail _ y)⟩⟩
  obtain ⟨gd, o⟩ := g1 l (fun _ => id) k.1
  refine nc (held (b := bx (l.filterMap (stp l · x))) (H := H) (c := ⟨γ.st.map fun s => (s.1.ℓ, s.1.forms), γ.κs⟩) hP hT gd C ⟨ro, by intro; simp [bx, L, callsFinder]; tauto,
    fun w m => (v.2.2.2 w m).imp (fun ⟨κ, a, b⟩ => ⟨κ, a, b, fun c e => List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨w, m, List.mem_flatMap.2 ⟨κ, a, e⟩⟩))⟩) fun ⟨a, _, s, c, e1, e2⟩ => ⟨a, _, List.mem_map_of_mem c, e2, ?_⟩⟩
    (not_not.1 fun q => n (.inr q)) (fun w a q => n (.inl ⟨w, a, q⟩)) fm tk fh)
  obtain ⟨q1, q2, -, q3⟩ := v.2.2.1 s c
  have sub : rootCalls Tb H r s.1.forms (an Tb H γ.ch s.1.ℓ) ⊆ L := fun c' e => List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, c, e⟩)))
  have := met o (k.2 _ (List.mem_map_of_mem c))
  rw [q3, Stamp.W, q1] at this
  rw [← e1, Stamped, q1, of]
  exact ⟨q2, sub, (List.mem_cons.1 this).resolve_left (C.2 _ (sub List.mem_cons_self))⟩
/-- with one memo for each plan, a copy is a release but for the anchor's height -/
theorem copy_eq {b : Bx} {Y} (h : ∀ ρ ∈ b.rel, ∀ ρ' ∈ b.rel, ρ.1 = ρ'.1 → ρ.2.1.eff = ρ'.2.1.eff) (c : Copy b Y) :
    ∃ ρ ∈ b.rel, Y = { ρ.2.1 with ℓ := Y.ℓ } := by
  obtain ⟨ρ, m, ⟨ρ', m', e, x⟩, -, y⟩ := c
  exact ⟨ρ, m, by dsimp only; rw [h ρ m ρ' m' e, ← x, ← y.1, ← y.2.1, ← y.2.2.1, ← y.2.2.2]⟩
open Sys in
/-- **On the pruned ledger model**: light, hashed; the last terms are the break term and the handle terms. -/
theorem splice_ledger {U : HTy} {Hs : List (HSys T U)} {Sl : Type} [Fintype Sl] {N q : ℕ} {η : ℝ}
    [Fintype T.V] [Nonempty T.V] {J Sec Tau Mu Nu X α : Type} [Fintype J] [Fintype Sec] [Fintype Tau]
    [Fintype Mu] [Fintype Nu] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J}
    {p εf εh δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A n0 : ℕ} (Fn : Sec → Tau) (sec : T.Id → T.W → Sec) (su : Tau → Sys.P T α)
    (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T) (Gm : Sec → L T → Mu → SG T Sl N) (Sm : Tau → L T → Nu → PG T N)
    {ix : T.C → X} {τ : ℕ → X} (e0 : 0 ≤ εh) (η0 : 0 ≤ η) (δ0 : 0 ≤ δ) (RH : ∀ X ∈ Hs, ∀ t b x, dens (X.bad t b x) ≤ εh)
    (hA : ∀ x, (Finset.univ.filter fun i : _root_.Fin N => τ i = x).card ≤ A)
    {stp : Bx → List (LazyTwins.Row T) → LazyTwins.Row T → (HSys T U → HNode T U → Option U.W) → Option Step}
    {tc : Bx → List (LazyTwins.Row T) → (HSys T U → HNode T U → Option U.W) → List Call} (hP : P.Ok) (hT : Tb.Ok)
    (fl : Pb T → Files T) (bx : Mu → Pb T → Bx) (Hd : Mu → Nat → Prop) :
    let br := fun x i W => Fn (sec i W) = x
    let S' := fun x D => (Sy x D).withBr (br x)
    let g := fun x => ex (fun _ D => if (Sy x D).Keys D then avg fun ν => (S' x D).bRead (br x) D (Sm x D ν) else 0) (su x) []
    (∀ x D, (Sy x D).Light (bd x D) Hs (br x) ∧ (∀ i, ¬ (bd x D).com i) ∧ (Sy x D).RareRows fam p ε t εf a) →
    (∀ s o D, Ends (su (Fn s)) [] o D → (Sy (Fn s) D).Keys D → D.length ≤ n0 ∧
      (∀ y ∈ D, (Sy (Fn s) D).parse y.1 = none ∧ ∀ X ∈ Hs, X.parse y.1 = none) ∧
      (∀ c d i, (Sy (Fn s) D).cls c = .node d i → ∀ X ∈ Hs, X.parse c = none) ∧
      (∀ μ, (S' (Fn s) D).Salted η (Gm s D μ) (D.map (·.1)) q ∧ (Gm s D μ).Tagged ix τ 0) ∧
      (avg fun μ => avg fun ω => (S' (Fn s) D).bRead (br (Fn s)) D ((Gm s D μ).prog ω 0 [])) ≤
        (avg fun ν => (S' (Fn s) D).bRead (br (Fn s)) D (Sm (Fn s) D ν)) + δ) →
    (∀ x D μ b, StepsSim Tb H Sc dc r rt (stp (bx μ b)) (tc (bx μ b)) (S' x D) (br x) ((Sy x D).HRows Hs) (bx μ b)) →
    let ch := fun X : Tau → L T → Mu → Pb T × L T × List (T.Id × T.Root) × List (LazyTwins.Row T) → Prop => avg fun s =>
      ex (fun _ D => avg fun μ => avg fun ω => pr ((S' (Fn s) D).play ω (Gm s D μ) (st0 D)) D fun E =>
        X (Fn s) D μ ((S' (Fn s) D).held ω (Gm s D μ) D (fun b => (fl b).st.map (·.2)) E)) (su (Fn s)) []
    ch (fun x D μ y => (∀ z ∈ y.1.rq, ∀ R, (Sy x D).links ((Sy x D).st z).1.id R = []) ∧
      (∀ u ∈ (fl y.1).st.map (·.2), (S' x D).AccBoth (bd x D) y.1.Hs u) ∧
      Splice P Tb H Sc dc r rt (fl y.1) (bx μ y.1) (Hd μ) y.2.2.1) ≤
      kapLt p ε t εf a Hs.length εh q + A * (n0 + q) * η + δ + ((avg fun s => g (Fn s)) - avg g) +
      Fintype.card Sec / Fintype.card Tau + (avg fun s => pr (su (Fn s)) [] fun D => ¬ (Sy (Fn s) D).Keys D) +
      (ch (fun x D μ y => ∃ b, finder H (callsFinder Tb H dc r (stp (bx μ y.1)) (tc (bx μ y.1)) (fl y.1) (bx μ y.1) y.2.2.2
        fun X => X.tab (Sy x D) y.2.1) = some b ∧ PrunedLedger.Break H b) +
      ch fun x D μ y => (∃ w ∈ 0 :: (callsFinder Tb H dc r (stp (bx μ y.1)) (tc (bx μ y.1)) (fl y.1) (bx μ y.1) y.2.2.2
        fun X => X.tab (Sy x D) y.2.1).map (·.val H), Hd μ w) ∨ ¬ Rels P (bx μ y.1).rel (Hd μ) []) := by
  intro br S' g h h0 a
  have := splice_light Fn sec su Sy bd Gm Sm e0 η0 δ0 RH hA (fun b => (fl b).st.map (·.2))
    (fun _ μ b => Splice P Tb H Sc dc r rt (fl b) (bx μ b) (Hd μ))
    (fun _ μ b l x => ∃ e, finder H (callsFinder Tb H dc r (stp (bx μ b)) (tc (bx μ b)) (fl b) (bx μ b) l x) = some e ∧ PrunedLedger.Break H e)
    (fun _ μ b l x => (∃ w ∈ 0 :: (callsFinder Tb H dc r (stp (bx μ b)) (tc (bx μ b)) (fl b) (bx μ b) l x).map (·.val H), Hd μ w) ∨
      ¬ Rels P (bx μ b).rel (Hd μ) []) h h0 fun x D μ b _ _ _ _ _ k g => splice hP hT (a x D μ b) g k
  exact this
end LazyTwins.Stamp
#print axioms LazyTwins.Stamp.splice
#print axioms LazyTwins.Stamp.splice_ledger
