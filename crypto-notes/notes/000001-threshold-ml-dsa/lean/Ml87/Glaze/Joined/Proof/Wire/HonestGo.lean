import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.RelayMoves
import Ml87.Glaze.Joined.Proof.Engine.HonestWorld
import Ml87.Glaze.Joined.Proof.Wire.Plays
import Ml87.Glaze.Joined.Proof.Wire.Real
-- A copy of `Glaze.Joined.Proof.Wire.HonestGo` at the constants of ML-DSA-87.
/-! # Paths through the channel code for a pool -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Honest
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Outputs Echo Digest Task Piece lawD)
open MoulinUnaided.EngineWire (Suite Parties Message prim tested hear emit wire between nameOf view stream primitives)
open MoulinUnaided.EngineWire.Witness (Path flatStream path_stream)
open Glaze.Game.OnWire (limits)
variable [Cap] {Γ : Setting} {Φ : Suite (setup Γ ∅)} {α β : Type} (r : ℕ) (s : Crs (setup Γ ∅))
attribute [local irreducible] ZMod

abbrev Tossing (Φ : Suite (setup Γ ∅)) := MoulinUnaided.EngineWire.Tosses.State Φ.plan
/-- All keys so far are the default key. -/
def Plainly (K : MoulinUnaided.EngineWire.Handle (setup Γ ∅) → Option Φ.K) : Prop := ∀ x k, K x = some k → k = default
abbrev Held (Γ : Setting) := Parties (setup Γ ∅) × List (Outputs (setup Γ ∅))
/-- The code can give `a`, under the default keys. -/
def Go (p : MoulinUnaided.EngineWire.Code (bare (setup Γ ∅)) Φ β) (h : Held Γ) (z : Tossing Φ) (a : β) (h' : Held Γ) (z' : Tossing Φ) : Prop :=
  ∀ N K, Plainly K → ∃ K', Plainly K' ∧ (a, h', (N, z'), K') ∈ (lawWith (ops r s stores) p (h, (N, z), K)).support
/-- Each toss has the value that weighs nothing. -/
abbrev Even (z : Tossing Φ) : Prop := MoulinUnaided.EngineWire.Witness.Flat z fun _ v => v = ((0, 0, 1, 0), 0)
variable {r s} {h h' h'' : Held Γ} {z z' z'' : Tossing Φ}
theorem Go.pure (a : β) : Go r s (pure a) h z a h z := fun _ K k => ⟨K, k, mem_lawWith_pure.2 rfl⟩
theorem Go.bind {p : MoulinUnaided.EngineWire.Code (bare _) Φ α} {f : α → MoulinUnaided.EngineWire.Code (bare _) Φ β} {a b} (g : Go r s p h z a h' z') (g' : Go r s (f a) h' z' b h'' z'') : Go r s (p >>= f) h z b h'' z'' := fun N K k =>
  let ⟨K₁, k₁, m₁⟩ := g N K k; let ⟨K₂, k₂, m₂⟩ := g' N K₁ k₁; ⟨K₂, k₂, mem_lawWith_seq.2 ⟨_, m₁, m₂⟩⟩
theorem Go.map {p : MoulinUnaided.EngineWire.Code (bare _) Φ α} (f : α → β) {a} (g : Go r s p h z a h' z') : Go r s (f <$> p) h z (f a) h' z' := g.bind (.pure _)
theorem Go.mapM {ι : Type} {f : ι → MoulinUnaided.EngineWire.Code (bare _) Φ β} {v : ι → β} : ∀ l : List ι, (∀ x ∈ l, Go r s (f x) h z (v x) h z) → Go r s (l.mapM f) h z (l.map v) h z
  | [], _ => .pure _
  | x :: l, g => by
    rw [List.mapM_cons]
    exact (g x (by simp)).bind ((Go.mapM l fun y m => g y (by simp [m])).bind (.pure _))
theorem Go.mapM' {ι : Type} {f : ι → MoulinUnaided.EngineWire.Code (bare _) Φ β} {v : ι → β} : ∀ (l : List ι) z, Even z → (∀ x ∈ l, ∀ z, Even z → ∃ z', Go r s (f x) h z (v x) h z' ∧ Even z') →
    ∃ z', Go r s (l.mapM f) h z (l.map v) h z' ∧ Even z'
  | [], z, hz, _ => ⟨z, .pure _, hz⟩
  | x :: l, z, hz, g => by
    obtain ⟨z₁, g1, h1⟩ := g x (by simp) z hz
    obtain ⟨z₂, g2, h2⟩ := Go.mapM' l z₁ h1 fun y m => g y (by simp [m])
    exact ⟨z₂, by rw [List.mapM_cons]; exact g1.bind (g2.bind (.pure _)), h2⟩
theorem Go.ite {c : Prop} [Decidable c] {p q : MoulinUnaided.EngineWire.Code (bare _) Φ α} {f : α → MoulinUnaided.EngineWire.Code (bare _) Φ β} {a b} (g : Go r s (if c then p else q) h z a h' z') (g' : Go r s (f a) h' z' b h'' z'') :
    Go r s (if c then p >>= f else q >>= f) h z b h'' z'' := by split_ifs at g ⊢ <;> exact g.bind g'
theorem go_op {x : MoulinUnaided.EngineWire.Op (bare (setup Γ ∅))} {a} (g : ((a, h'.1), h'.2) ∈ (lawWith (tops' stores) (ofCoins (MoulinUnaided.EngineWire.parties (F := bare _) (rules r) s x h.1)) h.2).support) :
    Go r s (MoulinUnaided.EngineWire.op (Γ := Φ) x) h z a h' z := fun _ K k => ⟨K, k, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, g, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem keyed {p : MoulinUnaided.EngineWire.Streams Φ α} {a} (g : Path (fun y => flatStream Φ y.2) p a) : ∀ K, Plainly K → ∃ K', Plainly K' ∧
    (a, K') ∈ (fixed (fun _ => ()) (p.serve (fun y => underKeys (O := Empty) (RO := Nothing) Φ.F (.inr (y.1, Φ.hashed y.2))) K)).support := by
  induction g with
  | ret a => exact fun K k => ⟨K, k, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw b hb _ ih => exact fun K k => let ⟨K', k', m⟩ := ih K k; ⟨K', k', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩⟩
  | @ask y f a _ ih =>
    intro K k
    rcases e : K y.1 with _ | key
    · obtain ⟨K', k', m⟩ := ih (@update _ _ (fun _ _ => propDecidable _) K y.1 (some default)) fun x u e' => by
        by_cases c : x = y.1
        · subst c; simpa using e'.symm
        · exact k x u (by simpa [c] using e')
      refine ⟨K', k', ?_⟩
      simp only [Prog.serve, underKeys, Channels.Suite.lookup, e]
      exact (PMF.mem_support_bind_iff ..).2 ⟨default, PMF.mem_support_uniformOfFintype _, m⟩
    · obtain ⟨K', k', m⟩ := ih K k
      refine ⟨K', k', ?_⟩
      simp only [Prog.serve, underKeys, Channels.Suite.lookup, e, k _ _ e]
      exact m
theorem go_prim {x : MoulinUnaided.EngineWire.Prim Φ} {a} (g : ∀ N, Path (fun y => flatStream Φ y.2) (primitives x (N, z)) (a, N, z')) : Go r s (prim x) h z a h z' := fun N K k =>
  let ⟨K', k', m⟩ := keyed (g N) K k; ⟨K', k', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem go_toss {x : MoulinUnaided.EngineWire.Tosses.Call Φ.plan} {a} (m : (a, z') ∈ (MoulinUnaided.EngineWire.Tosses.host true x z).support) : Go r s (prim (.toss x)) h z a h z' :=
  go_prim fun N => (Path.sample m).map fun r => (r.1, N, r.2)
theorem go_look : Go r s (MoulinUnaided.EngineWire.op (Γ := Φ) .look) h z (looks h.1) h z := go_op (mem_lawWith_pure.2 rfl)

variable (Φ) in
/-- What member `j` sends at the digest `d`, with the listed entry `x`. -/
def sending (d : Digest (setup Γ ∅)) (j : Party Γ.ρ) (y : Halted (setup Γ ∅)) (x : List ℕ) : Message Φ :=
  ⟨bodyOf y, x, (echoOf y).elim [] fun e => (((d.1.old ∪ d.1.new).erase j).sort (· ≤ ·)).map fun i => (flatStream Φ (.inl (e, j, i, between j i d, x))).1, []⟩
variable {d : Digest (setup Γ ∅)} {i : Party Γ.ρ}
theorem go_tested {e x tags} (ht : ∀ j ∈ (e.senders d.1).erase i, tags j = (flatStream Φ (.inl (e, j, i, between j i d, x j))).1) : Go r s (tested i e d x tags) h z True h z := by
  have := (Go.mapM (r := r) (s := s) (h := h) (z := z) (f := fun j => prim (.test e j i d (x j) (tags j))) (v := fun _ => True)
    (((e.senders d.1).erase i).sort (· ≤ ·)) fun j hj => go_prim fun N => by
      have hj := (mem_sort _).1 hj
      have := (path_stream (N := N) (i := i) (y := .inl (e, j, i, between j i d, x j)) (notMem_empty j)).map (·.1 = tags j, N, z)
      rwa [show ((flatStream Φ (.inl (e, j, i, between j i d, x j))).1 = tags j) = True from eq_true (ht j hj).symm] at this).map (∀ ok ∈ ·, ok)
  rwa [show (∀ ok ∈ List.map (fun _ => True) _, ok) = True from eq_true (by simp)] at this
theorem go_emit (hz : Even z) (hn : d.1.new = ∅) {y : Halted (setup Γ ∅)} {v} : ∃ x, (echoOf y = none ∨ echoOf y = some .final → x = []) ∧
    Go r s (emit i d ⟨bodyOf y, echoOf y, v⟩) h z (sending Φ d i y x) h z := by
  unfold emit sending
  rcases e : echoOf y with _ | e'
  · exact ⟨[], fun _ => rfl, .pure _⟩
  obtain ⟨x, hx, g⟩ : ∃ x, (e' = .final → x = []) ∧ Go r s (if e' ≠ .final ∧ i ∈ e'.pieces d.1 then
      ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e') i (view e' d))) else pure []) h z x h z := by
    split_ifs with q
    · obtain ⟨o, m⟩ := hz.reveal (nameOf d, e') i (view e' d)
      exact ⟨_, fun c => absurd c q.1, (go_toss m).map _⟩
    · exact ⟨[], fun _ => rfl, .pure _⟩
  refine ⟨x, fun c => hx (Option.some.inj (c.resolve_left nofun)), Go.ite g (Go.bind (Go.mapM _ fun j _ => go_prim fun N =>
    (path_stream (notMem_empty j)).map (·.1, N, z)) (Go.ite (a := []) ?_ (.pure _)))⟩
  rw [hn, erase_empty, sort_empty]; split_ifs <;> exact .pure _
theorem go_hear (hz : Even z) (ho : i ∈ d.1.old) (hn : d.1.new = ∅) {x : Moulin.Engine.Common (setup Γ ∅)} {tags sum e}
    (ht : ∀ e' ∈ e, ∀ j ∈ (e'.senders d.1).erase i, tags j = (flatStream Φ (.inl (e', j, i, between j i d, x.aux j))).1)
    (hl : ∀ e', ∀ j ∈ d.1.old, (Φ.plan.list (nameOf d, e') (view e' d) j).1 = 0) :
    ∃ u z', Even z' ∧ Go r s (hear i d x sum tags e) h z (some ((((0, 0, 1, 0), 0), u), 0)) h z' := by
  rcases e with _ | e
  · exact ⟨_, z, hz, .pure _⟩
  obtain ⟨u, z', m1, hz'⟩ := hz.read (nameOf d, e) (view e d) (fun j => (((x.aux j).headD 0 : ℕ) : Piece)) (fun j hj => hl e j (by
    change j ∈ MoulinUnaided.EngineWire.holders _ at hj
    unfold MoulinUnaided.EngineWire.holders at hj; split_ifs at hj
    · cases e <;> first | exact hj | exact absurd (hn.subset hj) (notMem_empty j)
    · cases hj)) _ (fun _ q => q) rfl
  refine ⟨u, z', hz', Go.bind (go_tested (ht e rfl)) ?_⟩
  rw [if_pos trivial]
  refine Go.ite (a := some (_, u)) (by rw [if_pos (.inr ho)]; exact go_toss m1) (Go.ite (a := 0) ?_ (.pure _))
  rw [if_neg fun c => by rw [hn] at c; cases c.2]; exact .pure _

variable {t : Task (setup Γ ∅)} {D : Channel Γ ∅} {o : List (Outputs (setup Γ ∅))} {p : Parties (setup Γ ∅)}
/-- A step of a run, as the channel code reads it. -/
theorem stepped {c : ℕ} {a : Lane (setup Γ ∅)} {l q y} (ht : a.dg.1 = t) (hj : a.party ∈ t.old) (hg : a.given = 0) (hr : a.rest = none) (hk : a.kept = none) (al : OnEngine.Alive y)
    (hop : Hop₁ (q : Moulin.Engine.Steps _ _).run y) : ∃ u b τ, u.1 = bodyOf y ∧ Placed t b a.party a.dg.2 y ∧ τ.head?.map (·.echo) = echoOf y ∧
      ((some u, (⟨l.set c b, τ, [], []⟩ : World (setup Γ ∅))), o) ∈ (lawWith (tops' stores) (ofCoins (World.settle (plainly r s) ⟨l, [], [], []⟩ c a q)) o).support := by
  subst ht
  have m : ((World.after (plainly r s) ⟨l, [], [], []⟩ c a y), o) ∈ (lawWith (tops' stores) (ofCoins (World.settle (plainly r s) ⟨l, [], [], []⟩ c a q)) o).support := by
    rw [plays_law_settle]
    refine (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, ?_, rfl⟩, rfl⟩
    rw [show (plainly r s).exact c = false from rfl, Bool.and_false]; exact hops_upTo hop
  rcases y with (_ | κ) | ⟨n, k⟩
  · exact absurd rfl al.1
  · rw [show World.after (plainly r s) ⟨l, [], [], []⟩ c a (.inl (some κ)) = _ from if_neg id] at m
    exact ⟨({}, 0), { a with wait := none, kept := some κ }, _, rfl, ⟨rfl, rfl, hg, hr, rfl, rfl⟩, by rfl, m⟩
  · obtain ⟨d, τ, e, hτ⟩ : ∃ d τ, World.after (plainly r s) ⟨l, [], [], []⟩ c a (.inr (n, k)) = (some (n.body, d), ⟨l.set c { a with first := if a.dg.2 = [] then n.body.ring else a.first, wait := some (n.echo, k) }, τ, [], []⟩) ∧
        τ.head?.map (·.echo) = n.echo := by
      refine ⟨_, _, by unfold World.after; rfl, ?_⟩
      have four := (al.2 _ rfl).2.2
      rcases e : n.echo with _ | e'
      · simp
      · have : a.party ∈ e'.senders a.dg.1 := by cases e' <;> first | exact hj | exact mem_union_left _ hj | exact absurd e four
        simp [Option.filter, this]
    rw [e] at m
    exact ⟨(n.body, d), { a with first := if a.dg.2 = [] then n.body.ring else a.first, wait := some (n.echo, k) }, τ, rfl, ⟨rfl, rfl, hg, hr, hk, rfl⟩, hτ, m⟩
theorem go_start {S n j x y} (e : t = ⟨.batch S 0 n 4⟩) (ok : t.Ok) (hj : j ∈ t.old) (hc : p.runs.length < r) (hW : s.W = 0) (hD : D.seeded = (Glaze.Game.OnWire.desk s).seeded)
    (hx : x ∈ (lawD false (Moulin.Engine.drawn j)).support) (hop : Hop₁ ((Moulin.Engine.scene (rules r) s t).party j x).run y) (al : OnEngine.Alive y) : ∃ b own, Placed t b j [] y ∧
    Go r s (wire (Γ := Φ) limits s.W (.start j t) D) (p, o) z (true, { D with first := update D.first p.runs.length (bodyOf y) }) (⟨p.runs ++ [b], p.passed, own⟩, o) z := by
  obtain ⟨u, b, τ, hu, pb, -, m⟩ := stepped (r := r) (s := s) (o := o) (c := p.runs.length) (a := .fresh j t x) (l := p.runs ++ [.fresh j t x]) rfl hj rfl rfl rfl al hop
  refine ⟨b, update p.own p.runs.length (τ.head?.elim 0 (·.dealing (some j))), pb, Go.bind (p := MoulinUnaided.EngineWire.op .look) go_look ?_⟩
  have W : D.matrices limits s.W t = some s.W := by
    subst e
    simp only [MoulinUnaided.EngineWire.Desk.matrices, hD, Glaze.Game.OnWire.desk, limits, zero_add, Nat.mod_one, if_true, Option.map_some, hW]
    refine congrArg some (funext fun j => ?_)
    unfold Moulin.Engine.nth; split_ifs <;> simp
  rw [W]
  dsimp only
  rw [if_pos fun c => by subst e; cases c.2]
  refine Go.bind (a := some ⟨u.1, τ.head?.map (·.echo), fun i => τ.head?.elim 0 (·.dealing (some i))⟩)
    (h' := (⟨p.runs ++ [b], p.passed, update p.own p.runs.length (τ.head?.elim 0 (·.dealing (some j)))⟩, o)) (go_op ?_) ?_
  · refine (congrArg (_ ∈ PMF.support ·) ((congrArg (lawWith _ · _) (ofCoins_map ..)).trans (lawWith_map ..))).mpr ((PMF.mem_support_map_iff ..).2 ⟨((some u, ⟨p.runs ++ [b], τ, [], []⟩), o), ?_, rfl⟩)
    rw [show ({ s with W := s.W } : Crs _) = s from rfl, Moulin.Engine.answer_start _ _ _ ⟨ok, mem_sdiff.2 ⟨mem_union_left _ hj, notMem_empty _⟩, hc, fun c => by subst e; cases c.2⟩,
      MoulinUnaided.Joined.ofCoins_bind', mem_lawWith_seq]
    refine ⟨(.inl x, o), ?_, ?_⟩
    · rw [plays_law_advance, upTo_quiet (Moulin.Engine.Quiet.drawn j), show (plainly r s).exact p.runs.length = false from rfl, Bool.and_false, PMF.map_comp]
      exact (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩
    · rw [show p.runs ++ [b] = (p.runs ++ [Moulin.Engine.Run.fresh j t x]).set p.runs.length b by simp]
      rw [← show Moulin.Engine.Mode.steps (rules r) s (plainly r s) p.runs.length j t x = (Moulin.Engine.scene (rules r) s t).party j x by
        unfold Moulin.Engine.Mode.steps; rw [if_pos hj]; exact ite_self _] at m
      exact m
  · simp only [looks, List.length_map, hu]; exact .pure _
theorem go_begin {c : ℕ} {a ns} (hz : Even z) (ha : p.runs[c]? = some a) (dg : a.dg = (t, [])) (hn : D.nonces c = none ∧ ns a.party = .inl c ∧ ∀ j k, ns j = .inl k → k < p.runs.length) : ∃ z', Even z' ∧
    Go r s (wire (Γ := Φ) limits s.W (.begin c ns) D) (p, o) z (some ⟨D.first c, List.replicate 8 0, [], []⟩,
      { D with nonces := update D.nonces c (some ns), listed := update D.listed c (List.replicate 8 0) }) (p, o) z' := by
  obtain ⟨z', g, hz'⟩ := Go.mapM' (r := r) (s := s) (h := (p, o)) (v := fun _ => [0, 0]) (f := fun e : Echo => if a.party ∈ e.pieces t then
      (fun y : Piece × Φ.W => [y.1.val, (Φ.enc.symm y.2).val]) <$> prim (.toss (.commit ((t, ns), e) a.party)) else pure [0, 0]) [Echo.one, .two, .three, .four] z hz fun e _ z hz => by
    split_ifs
    · obtain ⟨z', m, hz'⟩ := hz.commit ((t, ns), e) a.party
      exact ⟨z', by simpa using (go_toss (r := r) (s := s) (h := (p, o)) m).map fun y : Piece × Φ.W => [y.1.val, (Φ.enc.symm y.2).val], hz'⟩
    · exact ⟨z, .pure _, hz⟩
  refine ⟨z', hz', Go.bind (p := MoulinUnaided.EngineWire.op .look) go_look ?_⟩
  simp only [looks, List.getElem?_map, ha, Option.map_some, dg, List.length_map]
  rw [if_pos hn]
  exact (g.map List.flatten).bind (.pure _)
theorem go_reply {S n} {c : ℕ} {a j cs m k ns y} {x : Moulin.Engine.Common (setup Γ ∅)} {held tags} (e : t = ⟨.batch S 0 n 4⟩) (hz : Even z) (hS : #t.old ≤ 256) (ha : p.runs[c]? = some a)
    (pa : Placed t a j cs (.inr (m, k))) (cm : Calm m) (hj : j ∈ t.old) (hn : D.nonces c = some ns) (h1 : cs = [] → x.nonces = ns) (h2 : x.handle = 0) (h3 : x.aux j = D.listed c)
    (ht : ∀ e' ∈ m.echo, ∀ i ∈ t.old.erase j, tags i = (flatStream Φ (.inl (e', i, j, between i j (t, cs), x.aux i))).1)
    (hl : ∀ i ∈ t.old, ∀ k, (cs.getLast?.elim [] (·.aux i)).getD k 0 = 0) (hop : Hop₁ (k ⟨x.body, held, 0, (0, 0, 1, 0), 0, none⟩) y) (al : OnEngine.Alive y) :
    ∃ b own v z', Placed t b j (x :: cs) y ∧ (echoOf y = none ∨ echoOf y = some .final → v = []) ∧ Even z' ∧
      Go r s (wire (Γ := Φ) limits s.W (.reply c x held 0 tags) D) (p, o) z (some (sending Φ (t, x :: cs) j y v), { D with listed := update D.listed c v }) (⟨p.runs.set c b, p.passed, own⟩, o) z' := by
  have new : t.new = ∅ := by subst e; rfl
  obtain ⟨i, d, x₀, f₀, rest, g₀, wait, kept⟩ := a
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := pa
  dsimp only [Sum.elim_inr] at e₁ e₂ e₃ e₄ e₅ e₆
  subst e₁ e₂ e₃ e₄ e₅ e₆
  obtain ⟨u, z', hz', g1⟩ := go_hear (r := r) (s := s) (h := (p, o)) (d := (t, cs)) (x := x) (tags := tags) (sum := 0) (e := m.echo) hz hj new
    (fun e' he q hq => ht e' he q (by cases e' <;> simp_all [Echo.senders])) fun e' q hq => by
      rw [show view e' (t, cs) = (t, cs) by unfold view; split_ifs with w; exacts [by subst e; rfl, rfl]]
      exact (congrArg Nat.cast (hl q hq _)).trans Nat.cast_zero
  obtain ⟨w, b, τ, hw, pb, hτ, hm⟩ := stepped (r := r) (s := s) (o := o) (c := c) (l := p.runs) (t := t)
    (a := ⟨i, (t, x :: cs), x₀, f₀, none, 0, some (m.echo, k), none⟩) (q := k ⟨x.body, held, 0, (0, 0, 1, 0), 0, none⟩) rfl hj rfl rfl rfl al hop
  obtain ⟨v, hv, g2⟩ := go_emit (r := r) (s := s) (h := (⟨p.runs.set c b, p.passed, update p.own c (τ.head?.elim 0 (·.dealing (some i)))⟩, o)) (d := (t, x :: cs)) (i := i) hz' new (y := y)
    (v := fun q => τ.head?.elim 0 (·.dealing (some q)))
  refine ⟨b, update p.own c (τ.head?.elim 0 (·.dealing (some i))), v, z', pb, hv, hz', Go.bind (p := MoulinUnaided.EngineWire.op .look) go_look ?_⟩
  have fix : Φ.fill t (MoulinUnaided.EngineWire.bare { x with nonces := if cs = [] then ns else x.nonces }) = x := by
    rw [show (if cs = [] then ns else x.nonces) = x.nonces by split; exacts [(h1 ‹_›).symm, rfl]]
    subst e; obtain ⟨_, _, _, _⟩ := x; cases h2; rfl
  simp only [looks, List.getElem?_map, ha, Option.map_some, hn, if_pos hj, fix, Option.bind_some, Sum.elim_inr]
  rw [if_pos ⟨h3, by rwa [new, union_empty]⟩]
  refine Go.bind g1 ?_
  dsimp only
  rw [show t.to = none by subst e; rfl]
  simp only [Option.elim_none, ite_self]
  refine Go.bind (a := some ⟨w.1, τ.head?.map (·.echo), fun q => τ.head?.elim 0 (·.dealing (some q))⟩)
    (h' := (⟨p.runs.set c b, p.passed, update p.own c (τ.head?.elim 0 (·.dealing (some i)))⟩, o)) (go_op ?_) ?_
  · rw [if_pos hj, fix]
    simp only [MoulinUnaided.EngineWire.parties, ha, new, notMem_empty, if_false, ite_self, Sum.elim_inr]
    exact (congrArg (_ ∈ PMF.support ·) ((congrArg (lawWith _ · _) (ofCoins_map ..)).trans (lawWith_map ..))).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨((some w, ⟨p.runs.set c b, τ, [], []⟩), o), hm, rfl⟩)
  · rw [hw, hτ]; exact g2.bind (.pure _)
theorem go_pass {c : ℕ} {a tags x} (hS : #(a.dg.1.old ∪ a.dg.1.new) ≤ 256) (ha : p.runs[c]? = some a) (hl : a.Leads) (hk : a.kept.isSome) (hp : c ∉ p.passed) (hx : (sheet p).entry (rules r) s a = some x)
    (ht : ∀ j ∈ (a.dg.1.old ∪ a.dg.1.new).erase a.party, tags j = (flatStream Φ (.inl (.final, j, a.party, between j a.party a.dg, []))).1) :
    Go r s (wire (Γ := Φ) limits s.W (.pass c () tags) D) (p, o) z (some (), D) ({ p with passed := c :: p.passed }, o ++ [x]) z := by
  refine Go.bind (p := MoulinUnaided.EngineWire.op .look) go_look ?_
  simp only [looks, List.getElem?_map, ha, Option.map_some]
  rw [if_pos hS]
  refine Go.bind (go_tested ht) ?_
  rw [if_pos trivial]
  refine Go.map _ (go_op ?_)
  simp only [MoulinUnaided.EngineWire.parties, ha]
  rw [if_pos ⟨hl, hk, hp⟩, ofCoins_map, lawWith_map]
  refine (PMF.mem_support_map_iff ..).2 ⟨(some (), o ++ [x]), ?_, rfl⟩
  simp only [Moulin.Engine.real, show World.entry (rules r) s ⟨p.runs, [], [], []⟩ a = some x from hx, Option.elim_some]
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩

end Glaze.Game.Joined.OnEngine.Wire.Honest
