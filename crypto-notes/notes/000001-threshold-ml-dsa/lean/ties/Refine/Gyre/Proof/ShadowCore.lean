import Refine.Gyre.Proof.ShadowUse
/-! # Where the coordinator stands in the program of its batch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

/-- The fields of the coordinator that follow the program. -/
structure Core where
  (task : task.Task) (shadow : Option work.Work) (live left : Usize) (d : alloc.vec.Vec Words) (first : Usize) (mu : Array U8 64#usize)
  (challenges : alloc.vec.Vec finish.Challenge) (psi : Words) (doubts : alloc.vec.Vec finish.Doubt) (rho : Array U8 32#usize)
  (made : Option finish.Key)
/-- The fields of the specification's coordinator that follow the program. -/
structure Node where
  (task : Party.Task) (plan : Plan Fq) (locked : Bool) (shown : ℕ) (set : Followed) (idle : Plan Fq) (tried sums : ℕ)
def node (d : Party.Lead) : Node := ⟨d.task, d.plan, d.locked, d.shown, d.set, d.idle.2, d.tried, d.sums.length⟩
variable [Ext] (k : Core) (p : Node)
namespace Core
def rest : List Words := k.d.val.drop k.first.val
def setOf : List Words := k.rest.take k.task.at_once.val
def Count : Prop := k.first.val ≤ k.d.val.length ∧ k.d.val.length ≤ 64
def keyPlan (m : Material Fq) : Plan Fq := byShows (fun x => .store x.1 x.2 m.s1) (keyFinish E m)
/-- What follows the lock. -/
def Next (K : Plan Fq) : Prop := match k.task.kind with
  | .Sign => k.Count ∧ Rest k.task.form p.task k.rest none K
  | .Keygen => if k.live.val = 0 then K = .stop else ∃ m, K = .echo (keyPlan m)
  | .Reshare => False
def Ending (w : work.Work) (K : Plan Fq) : Prop := match k.task.kind with
  | .Sign => ∃ s ∈ p.task.sharing, ∃ B ≤ 64, AfterSign k.task.form s.rho s.t 0 (p.task.atOnce - 1) B w K
  | .Keygen => AfterKey w K
  | .Reshare => False
def Unused : Prop := p.locked = false ∧ p.shown = 0 ∧ p.set = [] ∧ p.tried = 0 ∧ k.first.val = 0
def Dealing : Prop := k.Unused p ∧ k.shadow = none ∧ k.live.val = 0 ∧ k.left.val = 0 ∧ k.d.val = []
def Products : Prop := k.Unused p ∧ k.d.val = [] ∧ k.task.kind ≠ .Reshare ∧ (∃ v f, p.plan = .sum v f ∧ v.length = p.sums) ∧
  ∃ w n After, k.shadow = some w ∧ ShadowAt k.task After n k.left.val w p.plan ∧ ∀ w K, After w K → k.Ending p w K
def Folding : Prop := k.Unused p ∧ 2 ≤ k.left.val ∧ p.sums = 480 ∧ ∃ K, k.Next p K ∧ FoldsAt K k.left.val p.plan
def Last : Prop := k.Unused p ∧ p.sums = 32 ∧ ∃ K, k.Next p K ∧ FoldsAt K 1 p.plan
def EchoView : Prop := k.Unused p ∧ ((k.task.kind = .Reshare ∧ ∃ v, p.plan = .echo (.lock (.echo (.tell v .stop)))) ∨
  ∃ K Q, k.Next p K ∧ p.plan = .echo Q ∧ EndsAt K Q)
def Ends : Prop := k.Unused p ∧ ∃ K, k.Next p K ∧ EndsAt K p.plan
def Idle : Prop := p.locked = true ∧ k.task.kind = .Sign ∧ k.Count ∧ Rest k.task.form p.task k.rest none p.plan
def EchoUse : Prop := p.locked = true ∧ p.set = [] ∧ p.tried = 0 ∧ match k.task.kind with
  | .Sign => k.Count ∧ k.rest ≠ [] ∧ Rest k.task.form p.task k.rest none p.idle ∧
      ∃ m Q, p.plan = .echo Q ∧ MuOf p.task k.mu m ∧ Rest k.task.form p.task k.rest (some m) Q
  | .Keygen => p.shown = 0 ∧ ∃ m, p.plan = .echo (keyPlan m)
  | .Reshare => ∃ v, p.plan = .echo (.tell v .stop)
/-- A set runs, with j joint rounds to come. -/
def InSet {γ : Type} (xs : List γ) (R : finish.Key → γ → Attempt → Prop) (W : γ → Vec 6 (ZMod 16) → Prop) (j : ℕ) : Prop :=
  k.task.kind = .Sign ∧ k.Count ∧ k.rest ≠ [] ∧ p.tried ≤ k.first.val ∧ xs.length = k.setOf.length ∧ ∃ A B,
    Beyond k.task.form p.task k.mu (k.rest.drop k.task.at_once.val) A B ∧ ∀ s ∈ k.task.sharing, Joint xs (R s.key) W j A B p.plan p.set
def First : Prop := p.locked = true ∧ p.shown = 1 ∧ ((k.task.kind = .Keygen ∧ p.set = [] ∧ ∃ m, p.plan = keyPlan m) ∨
  k.InSet p k.setOf (fun key => Begun k.task.form key k.mu) Before308 (suite k.task.form).joint)
def Second : Prop := p.locked = true ∧ p.shown = 2 ∧ ((k.task.kind = .Keygen ∧ p.set = [] ∧ ∃ v g s1, p.plan = .show v [] g ∧ v.length = 1536 ∧
    ∀ t : List Fq, t.length = 1536 → g t = .store (Rust.fixed 32 k.rho.val) (t.getD · 0) s1) ∨
  k.challenges.val.length = k.setOf.length ∧ k.InSet p (k.setOf.zip k.challenges.val) (fun key a => Challenged k.task.form key a.1 a.2)
    (fun a => High a.2) ((suite k.task.form).joint - 1))
def Third : Prop := p.locked = true ∧ p.shown = 3 ∧ k.task.form = .Wide ∧ k.challenges.val.length = k.setOf.length ∧
  k.doubts.val.length = k.setOf.length ∧ k.InSet p (k.challenges.val.zip k.doubts.val) (fun key a => Banded key a.1 a.2) (fun a => High a.1) 1
def Settle : Prop := p.locked = true ∧ k.task.kind = .Sign ∧ k.Count ∧ ∃ v A ch, p.plan = .tell v A ∧ Rest k.task.form p.task k.rest none A ∧
  k.challenges.val[0]? = some ch ∧ ∀ s ∈ k.task.sharing, match k.task.form with
    | .Short => v.length = 640 ∧ Settles s.key ch (finish.signature s.key ch k.psi.deref) 640 p.set
    | .Wide => v.length = 1280 ∧ ∃ d, k.doubts.val[0]? = some d ∧ Settles s.key ch (finish.Doubt.signature d s.key ch) 1280 p.set
def Storing : Prop := p.locked = true ∧ k.task.kind = .Keygen ∧ ∃ rho t s1, p.plan = .store rho t s1 ∧ (k.made.isSome ↔ Refine.Gyre.Ends rho) ∧
  ∀ key ∈ k.made, KeyIs key rho t
def Giving : Prop := p.locked = true ∧ k.task.kind = .Reshare ∧ ∃ v, p.plan = .tell v .stop
def Answers : Prop := (k.task.kind = .Reshare ∧ k.EchoView p) ∨ k.Products p
end Core
theorem key_first (m : Material Fq) : ∃ v g, Core.keyPlan m = .show v [] g ∧ v.length = 16 ∧ ∀ (o : Slice U32) u, Holds o.val u → u.length = 16 →
    finish.seed_of o ⦃ seed => ∃ v' g', g u = .show v' [] g' ∧ v'.length = 1536 ∧
      ∀ t : List Fq, t.length = 1536 → g' t = .store (Rust.fixed 32 seed.val) (t.getD · 0) m.s1 ⦄ := by
  obtain ⟨a, ha⟩ := exists_holds (List.ofFn m.rho) (by rw [List.length_ofFn]; decide)
  obtain ⟨b, hb⟩ := exists_holds (List.ofFn m.s1) (by rw [List.length_ofFn]; decide)
  obtain ⟨c, hc⟩ := exists_holds (List.ofFn m.s2) (by rw [List.length_ofFn]; decide)
  obtain ⟨v, g, e, hv, -, h⟩ := generates.2 a b.deref c.deref m ha (deref_val b ▸ hb) (deref_val c ▸ hc)
  refine ⟨v, _, by rw [Core.keyPlan, e]; rfl, hv, fun o u ho hu => spec_mono (h o u ho hu) fun seed h => ?_⟩
  obtain ⟨_, -, v', g', e', hv', -, h⟩ := spec_imp_exists h
  refine ⟨v', _, by rw [e']; rfl, hv', fun t ht => ?_⟩
  obtain ⟨z, hz⟩ := exists_holds t (by omega)
  rw [h z.deref t (deref_val z ▸ hz) ht]; rfl
theorem Joint.imp {γ : Type} {xs : List γ} {R R' W j A B P set} (h : Joint xs R W j A B P set) (e : ∀ a c, R a c → R' a c) :
    Joint xs R' W j A B P set :=
  ⟨let ⟨cs, n, h1, h2⟩ := h.1; ⟨cs, n, h1, h2.imp e⟩, h.2.imp fun _ _ h => ⟨e _ _ h.1, h.2⟩⟩
/-- A node with joint rounds to come shows values. -/
theorem Core.InSet.shows {γ : Type} {k : Core} {p : Node} {xs : List γ} {R W j} (h : k.InSet p xs R W (j + 1)) {s} (hs : k.task.sharing = some s)
    (h1 : 1 ≤ k.task.at_once.val) (hR : ∀ a c, R s.key a c → ∃ n Q, Asked c n Q) : ∃ v note g, p.plan = .show v note g := by
  obtain ⟨-, -, hne, -, hl, A, B, -, h⟩ := h
  obtain ⟨⟨cs, note, e, h⟩, -⟩ := h s hs
  have : 0 < xs.length := by
    have := List.length_pos_iff.2 hne
    rw [hl, Core.setOf, List.length_take]; omega
  obtain _ | ⟨hc, -⟩ := h
  · simp at this
  obtain ⟨_, _, v, f, rfl, -⟩ := hR _ _ hc
  rw [e]
  simp only [together]
  split
  · rename_i hr; simpa using hr _ (List.mem_cons_self ..)
  · exact ⟨_, _, _, rfl⟩
end Refine.Gyre
