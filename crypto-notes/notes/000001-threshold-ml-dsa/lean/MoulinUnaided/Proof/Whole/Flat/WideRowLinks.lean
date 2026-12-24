import Moulin.Proof.Engine.WholeWideRows
import MoulinUnaided.Proof.Whole.Channels.DrawRow
import MoulinUnaided.Proof.Whole.Channels.LateRowCells
import MoulinUnaided.Proof.Whole.Channels.LateRowMid
import MoulinUnaided.Proof.Whole.Channels.RowBase
import MoulinUnaided.Proof.Whole.Flat.WideRowBase
open Common.ExpandA Common.Hop Shared.Gauss Moulin.Proof Moulin.Proof.Late Moulin.Proof.Unroll MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts.KemCode MoulinUnaided.Whole.Parts.Sizes
noncomputable section
namespace MoulinUnaided.Whole.Real.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (marks)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public)
open MoulinUnaided.Whole.CrsLayer (Values Unset)
open _root_.Common (Layer Nothing Sends onBelow)
open Common.Hop (tools)
open Shared.Gauss.Top (Owed)
open MoulinUnaided.Whole.Parts.Layouts.Wide (Flat owed_bare)
open MoulinUnaided.Whole.Parts.Solvers (Room inOra inCell inOut inStream inFull)
open MoulinUnaided.Whole.Committees.Solvers (Chained run_coding run_searching)
open MoulinUnaided.Whole.Parts.Sizes.Solvers (making work)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open Moulin.Proof.Late (small_marked)
open Moulin.Proof.Unroll (Small small_all small_zero small_none kept_of)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → Box.X Bool}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem leads_mat : ShapedAbove (toMat l k last) (wide l k last) (free l k last) (fun _ => ()) (fun _ => True) (· + 1) 0 1 2
    False :=
  ⟨_, _, narrow_reads fun _ => rfl, narrow_steps _ _ fun _ h => (congrArg Bool.toNat
    (Bool.eq_false_iff.2 h)).le, narrow_steps _ _ fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
theorem small_ahead : Moulin.Proof.Unroll.Small (ahead l k last) (mark l k last) (wide l k last) (Parts.Solvers.Room G) :=
  let ⟨_, r⟩ := asks_reads l k last
  (small_taking l k last).comp (Owes.small_plain.comp (Moulin.Proof.Unroll.small_zero (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 rfl))
section
variable {ι Q' β D : Type} {R' : Q' → Type}
  {L : Layer (Input k.base) (Two (OnHosts.Up.Reply (net l k last) k.N) KemCode.Val) α ι R' β} {o : Q' → Bool}
theorem behind {data : L.σ → D} {fits c w e} (h : Owed L (marks OnHosts.Up.isOra) o data fits c w e) :
    Owed ((registering l k last).comp L) (mark l k last) o (data ·.2) fits c (2 * w + e) (2 * e) :=
  ((Owed.comp tools (leads_taking l k last) h).mono (fun _ => le_rfl) (by omega) le_rfl fun _ d => d).read (fun d => ((), d))
    (fun _ => rfl) fun _ d => d.2
theorem deep_eq : 2 * inside k + 630 + 2 * 630 = deep k := by unfold inside deep; ring
theorem link {c F data} (h : Owed L (marks OnHosts.Up.isOra) o data Unset c (inside k) 630)
    (u : Moulin.Proof.Unroll.Small L (marks OnHosts.Up.isOra) o (Parts.Solvers.Room G)) (hF : ∀ A, F A = L.run (taken A)) (c1 : c 1 = 1) (c3 : c 3 ≤ 5)
    (a : ∀ y, o y → Nonempty (R' y ↪ Parts.Solvers.Room G) := by exact nofun) : Link l k last L o F data :=
  ⟨deep_eq ▸ owed_bare (behind h) (F := F) (k := 1) (fun A => (hF A).trans (tools.composes ..).symm) c1,
    deep_eq ▸ (behind h).unrolls (k := 2) (((small_taking l k last).comp u).within a) (by simp [c1]) le_rfl (Nat.lt_succ_of_le c3)⟩
end
variable (hc : k.K.Costs k.c) (hB : k.K.Blank)
include hc hB
theorem leads_ahead : ShapedAbove (ahead l k last) (mark l k last) (wide l k last) (fun _ => ()) (fun _ => True) id
    (work k) 6 2 False := by
  obtain ⟨⟨_, r₂⟩, a₂, b₂, d⟩ := OnHosts.KemCode.passing (eng G) _ _ _ α _ k.N k.K k.nb (through k.base)
    (net l k last) k.c 0 1 hc hB costs
  obtain ⟨_, r₁⟩ := taking_reads (β := α) l k last
  obtain ⟨_, r₃⟩ := asks_reads l k last
  have up {γ : Type} {p : Prog (_ ⊕ Empty) (Two (Asks l k last) Nothing) γ} {n} (h : Law.Calls (onBelow (wide l k last)) p n) :
      Law.Calls (Sum.elim (wide l k last) fun _ => true) p n := Top.calls_mark (fun | .inl _, e => e | .inr z, _ => z.elim) h
  have a₃ : (toAsks l k last).Steps (marks (net l k last).free) (Sum.elim (wide l k last) fun _ => true) (fun _ => True)
      (making k) :=
    ⟨fun i => Law.calls_iff.1 (up (Law.calls_mono (asks_first (j := 1) (w := 0) d
        (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => le_rfl) i) (by unfold Solvers.making; omega))),
      fun x t hx _ => Law.calls_iff.1 (up (Law.calls_mono (asks_host (w := 0)
        (fun _ _ e => (congrArg Bool.toNat (Bool.eq_false_iff.2 e)).le) x hx t) (Nat.zero_le _))), fun _ _ _ => trivial⟩
  have f := (Flat.of ⟨_, r₁⟩ (taking_steps l k last _ 0 fun _ h => (congrArg Bool.toNat h).le)
    (taking_steps l k last _ 1 fun _ _ => Bool.toNat_le _)).comp ((Flat.of ⟨_, r₂⟩ a₂ b₂).comp (.of ⟨_, r₃⟩ a₃ (asks_sends d)))
  have r := (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r₁).2.1 _ _ _ _ _ _ _ _ _ _
    ((tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r₂).2.1 _ _ _ _ _ _ _ _ _ _ r₃)
  obtain ⟨ans, r⟩ : ∃ ans, (ahead l k last).Reads (mark l k last) (wide l k last) (fun _ => ((), (), ())) ans id := ⟨_, r⟩
  have c := f.calls
  rw [show 0 * max 1 (id (id 1)) + (1 + 1) * ((2 * 0 + 1024 + 510 * k.c) * max 1 (id 1) + (2 * 1 + 1) * making k) = work k by
    simp only [id, max_self, Solvers.work]; ring] at c
  exact ⟨fun _ => ans ((), (), ()), fun _ => True, ⟨r.host, fun _ => r.weigh ((), (), ())⟩, c, f.sends, fun _ _ => trivial, False.elim⟩
theorem row {ι Q' β D : Type} {R' : Q' → Type} {L : Layer Unit (Told l k last) α ι R' β} {o} {data : L.σ → D}
    {fits c w e F n} (h : Owed L (free l k last) o data fits c w e) (u : Moulin.Proof.Unroll.Small L (free l k last) o (Parts.Solvers.Room G))
    (hF : ∀ A, F A = L.run (keyless A)) (hn : 14 * w + 33 * e ≤ n) (c1 : c 1 = 1 := by rfl) (c4 : c 4 ≤ 6 := by decide)
    (a : ∀ y, o y → Nonempty (R' y ↪ Parts.Solvers.Room G) := by exact nofun) : Row l k last L o F data fits n := by
  have g := ((Owed.comp tools (leads_ahead hc hB) (.comp tools leads_mat h)).mono (fun _ => le_rfl) (w' := n + 2 * work k - 14 * e)
    (e' := 14 * e) (by simp only [c1, Nat.reduceAdd, show max 1 2 = 2 from rfl, max_self]; omega) (by omega) fun _ d => d.2.2).read
    (data' := fun t => data t.2.2) (fits' := fits) (fun d => ((), (), d)) (fun _ => rfl) fun _ d => d
  have f (A) : F A = ((ahead l k last).comp ((toMat l k last).comp L)).run A := by
    rw [hF, keyless]; simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (ahead l k last),
      tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (toMat l k last)]
  have b₁ := owed_bare g f (k := 2) (by simp [c1])
  have b₂ := g.unrolls (k := 3) ((small_ahead.comp ((small_all (leads_mat.profile tools) fun _ => kept_of inFull).comp u)).within a)
    (by simp [c1]) (by decide) (by simp only [id, Nat.reduceAdd]; omega)
  rw [show n + 2 * work k - 14 * e + 14 * e = n + 2 * work k by omega] at b₁ b₂
  exact ⟨b₁, b₂⟩

variable (hl : ∀ a t, Law.Calls (fun _ => true) (last a t) (1024 + tally t))
include hl
theorem owed_game : Owed (game l k last) (mark l k last) (fun _ => false) (values ·.2.2.2.2.1) Unset (fun _ => 1)
    (2 * inside k + 630) (2 * 630) := behind (owed_keys hl hc hB (fun _ => false) fun _ => false).2.2.2
theorem seeded : Seeded l k last := fun ι L m =>
  have h := owed_game (l := l) hc hB hl
  ⟨deep_eq ▸ owed_bare (m.owed h) (F := m.solver.run) (k := 1) (fun _ => rfl) rfl,
    deep_eq ▸ (m.owed h).unrolls (k := 2) ((small_marked m (Owed.profile h)
      ((small_taking l k last).comp (small_linked l k last))).within nofun) (by decide) le_rfl (by decide)⟩
theorem links_hold : Links l k last := by
  obtain ⟨sa, sb, sc⟩ := small_keys l k last (fun _ => false) (fun _ => false)
  obtain ⟨a, b, c, -⟩ := owed_keys (l := l) hl hc hB (fun _ => false) (fun _ => false)
  obtain ⟨-, b', c', -⟩ := owed_keys (l := l) hl hc hB (fun _ => true) (fun _ => true)
  have coded {ι : Type} {L : Layer (Input k.base) _ α Unit (fun y : ι × OnHosts.Public k.N × Chained G => y.2.2.Val) Bool} {data}
      (h : Owed L (marks OnHosts.Up.isOra) (fun _ => false) data Unset (fun _ => 1) (inside k) 630)
      (u : Moulin.Proof.Unroll.Small L (marks OnHosts.Up.isOra) (fun _ => false) (Parts.Solvers.Room G)) :
      Link l k last (L.comp (Solvers.coding k.base ι)) (fun _ => false) (fun A => DigestLayer.OnHosts.coded k.A (L.run (taken A)))
        (data ·.1) :=
    link (h.over tools (L' := Solvers.coding k.base ι) () h (fun _ => trivial) (fun _ _ => trivial)
      fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (u.comp (small_none _ _))
      (fun _ => ((tools.composes ..).trans (run_coding (k := k.base) _)).symm) rfl (by decide)
  have search {ι : Type} {L : Layer (Input k.base) _ α Unit (fun y : ι × OnHosts.Public k.N × Chained G => y.2.2.Val) Bool} {data}
      (h : Owed L (marks OnHosts.Up.isOra) (fun _ => false) data Unset (fun _ => 1) (inside k) 630)
      (h' : Owed L (marks OnHosts.Up.isOra) (fun _ => true) data Unset (fun _ => 1) (inside k) 630)
      (u : Moulin.Proof.Unroll.Small L (marks OnHosts.Up.isOra) (fun _ => false) (Parts.Solvers.Room G)) :
      Link l k last (L.comp (Solvers.searching k.base ι)) (fun _ => false)
        (fun A _ => DigestLayer.OnHosts.asked k.A (L.run (taken A))) (data ·.1) :=
    link (h.over tools (L' := Solvers.searching k.base ι) [] h' (fun _ => trivial) (fun _ _ => trivial)
      fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (u.comp (small_none _ _))
      (fun _ => ((tools.composes ..).trans (funext fun _ => run_searching (k := k.base) _)).symm) rfl (by decide)
  refine ⟨fun c => link (a c) (sa c) (fun _ => rfl) rfl (by decide) ?_, coded b sb, coded c sc, search b b' sb, search c c' sc,
    row hc hB (owed_hashed hl) (small_all (Owed.profile (owed_hashed hl))
      fun | .inl z => kept_of (inOra z) | .inr z => kept_of (inCell z)) (fun _ => rfl) (by omega)⟩
  rintro (_ | _ | _) h
  · cases h
  exacts [Nonempty.intro inOut, Nonempty.intro inStream]
omit hc hB hl in
theorem below {I Q ι Q' β : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α ι R' β} {o o' c m}
    (p : L.Profile o o' c) (u : L.Steps o (onBelow (!o' ·)) (fun _ => True) m) (A N)
    (h : Sends o A N) (i) : Law.Calls (!o' ·) (L.run A i) (m * (N + 2)) :=
  (tools.passes _ _ _ _ _ _ _ _ L _ _ c p).2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ L _ _ _ _ h).1 _ _ u) i
attribute [local irreducible] Layer.run in
theorem asked_holds : Asked l k last := by
  obtain ⟨a, b, c, -⟩ := owed_keys (l := l) hl hc hB (fun _ => false) (fun _ => false)
  have code {ι : Type} {D : Caller fun y : ι × OnHosts.Public k.N × Chained G => y.2.2.Val} {n}
      (h : ∀ i, Law.Calls (fun _ => true) (D i) n) (i) : Law.Calls (fun _ => true) (DigestLayer.OnHosts.coded k.A D i) n :=
    one_mul n ▸ Parts.Layouts.via_calls (k := 1) (c := fun _ => true) (h := DigestLayer.OnHosts.ask k.A) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (h i)
  have front (A : Player l k last) (N) (h : Sends (mark l k last) A N) : Sends (marks OnHosts.Up.isOra) (taken A) (N + 2) :=
    one_mul (N + 2) ▸ below ((leads_taking l k last).profile tools)
      (taking_steps l k last _ 1 fun _ _ => Bool.toNat_le _) A N h
  have one (t) : (kem l k last t).Steps (marks OnHosts.Up.isOra) (onBelow (!Sum.isRight ·)) (fun _ => True) 132096 :=
    OnHosts.most_true ▸ (Owes.below_three hc t).1
  have two : (table l k last).Steps (marks OnHosts.Up.isOra) (onBelow fun _ => true) (fun _ => True) (OnHosts.most true) :=
    Owes.upon_below hc (fun _ => Owes.quiet_hosts hc) fun _ y => by
      cases y <;> first | trivial | exact Pairwise.calls_one _ | exact Law.calls_mono (Owes.quiet_code (hc.2.2 ..)) zero_le_one
  have three : (pair l k last).Steps (marks OnHosts.Up.isOra) (onBelow fun _ => true) (fun _ => True) (OnHosts.most true) :=
    Owes.upon_below hc (fun _ => Owes.quiet_hosts hc) fun _ y => by
      cases y <;> first | trivial | exact Pairwise.calls_one _ | exact Law.calls_mono (Owes.quiet_code (hc.2.2 ..)) zero_le_one
  rw [OnHosts.most_true] at two three
  refine ⟨fun t A N h => below (Owed.profile (a t)) (one t) _ _ (front A N h),
    fun A N h => code (D := forTable A) (below (Owed.profile b) two _ _ (front A N h)),
    fun A N h => code (D := forPair A) (below (Owed.profile c) three _ _ (front A N h)),
    fun ι L m Inv d h => Late.asks (Owed.profile (m.owed (owed_game hc hB hl))) (Inv := fun t => Inv t.1) ?_⟩
  have inner (y t) : Law.Calls (onBelow fun _ => true) ((Draws.number ι L).inner m.layer.V y t) ((onBelow fun _ => true) y).toNat := by
    rcases y with y | z
    exacts [Chain.Wide.calls_right ⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩]
  refine ⟨fun i => Law.spends_map.2 (Top.spends_serve inner (h.first i) _),
    fun x t hx hs => Law.spends_map.2 (Top.spends_serve inner (h.host x t.1 hx hs) _), fun a t hs => Law.calls_bind.2
      ((Top.spends_serve (P := fun _ => True) inner (Law.calls_iff.1 (h.last a t.1 hs)) _).imp fun _ _ _ => trivial)⟩
end MoulinUnaided.Whole.Real.Solvers
