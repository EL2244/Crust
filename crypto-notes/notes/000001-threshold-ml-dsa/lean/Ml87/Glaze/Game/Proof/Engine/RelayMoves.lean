import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Relay
-- A copy of `Glaze.Game.Proof.Engine.RelayMoves` at the constants of ML-DSA-87.
/-! # Paths through the channel code, before any later game -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness.Batch
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew)
variable {G : Setup} {Γ : Suite G} {α β γ δ : Type}
attribute [local irreducible] ZMod

theorem path_iff {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {p : Prog Q R β} {a} : Path g p a ↔ a ∈ (fixed g p).support := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
    | draw b hb _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih⟩
    | ask _ ih => exact ih
  · induction p with
    | ret b => cases (PMF.mem_support_pure_iff ..).1 h; exact .ret _
    | draw l k ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw b hb (ih b h)
    | ask x k ih => exact .ask (ih _ h)
/-- A later game with a table for its oracles. -/
structure Later (G : Setup) (δ : Type) : Type 1 where (K : MoulinUnaided.Engine.Rest G δ) (g : (z : K.Z) → K.V z)
variable (X : Later G δ) (ρ : Rules G) (s : Crs G)
variable (Γ) in
def oracle (lay : Task G → Layout G) :
    (x : (X.K.after lay).Z ⊕ Handle G × Input G (Digest G) (Name G)) → Two (X.K.after lay).V (fun _ => Γ.Tag × Dealt) x
  | .inl x => X.g x | .inr y => flatStream Γ y.2
theorem keyed {lay} {D : Open (X.K.after lay) Γ Prop} {a} (h : Path (oracle Γ X lay) D a) : ∀ T : Handle G → Option Γ.K,
    (∀ x k, T x = some k → k = default) → ∃ T', Path (R := X.K.V) X.g ((toPrf (X.K.after lay) D).serve (underKeys Γ.F) T) (a, T') := by
  induction h with
  | ret a => exact fun T _ => ⟨T, .ret _⟩
  | draw b hb _ ih => exact fun T h => (ih T h).imp fun _ => .draw b hb
  | @ask x k a _ ih =>
    intro T h
    rcases x with x | y
    · exact (ih T h).imp fun _ p => .ask p
    rcases e : T y.1 with _ | key
    · obtain ⟨T', p⟩ := ih (@update _ _ (fun _ _ => propDecidable _) T y.1 (some default)) fun x k e' => by
        by_cases c : x = y.1
        · subst c; simpa using e'.symm
        · exact h x k (by simpa [c] using e')
      refine ⟨T', Path.bind (a := (flatStream Γ y.2, _)) ?_ p⟩
      simp only [underKeys, Channels.Suite.lookup, e]
      exact .draw default (PMF.mem_support_uniformOfFintype _) (.ret _)
    · obtain ⟨T', p⟩ := ih T h
      refine ⟨T', Path.bind (a := (flatStream Γ y.2, T)) ?_ p⟩
      simp only [underKeys, Channels.Suite.lookup, e, h _ _ e]
      exact .ret _
def Mids (p : Mid X.K.face β) (a : β) : Prop :=
  ∀ k, Path (R := (X.K.after ρ.lay).V) X.g ((ofCoins p).serve (X.K.after ρ.lay).around k) (a, k)
def Go (p : Code X.K.face Γ β) (h : Parties G) (z : Tosses.State Γ.plan) (a : β) (h' : Parties G) (z' : Tosses.State Γ.plan) : Prop :=
  ∀ k N, Path (oracle Γ X ρ.lay) (p.serve (below ρ s (X.K.after ρ.lay)) ((h, k), N, z)) (a, (h', k), N, z')
variable {X ρ s} {h h' h'' : Parties G} {z z' z'' : Tosses.State Γ.plan}
theorem Mids.bind {p : Mid X.K.face β} {f : β → Mid X.K.face γ} {a b} (h : Mids X ρ p a) (h' : Mids X ρ (f a) b) : Mids X ρ (p >>= f) b :=
  fun k => by rw [coins_bind, serve_seq]; exact (h k).bind (h' k)
theorem Mids.pure (a : β) : Mids X ρ (pure a) a := fun _ => .ret _
theorem mids_advance {p : PartyProg G β} {r} (h : Hops p r) : Mids X ρ (advance false p) r := fun k => by
  induction h with
  | ret a => exact .ret _
  | coin i _ ih => exact .draw i (PMF.mem_support_uniformOfFintype i) ih
  | draw x hx _ ih => exact .draw x hx ih
  | fly m k => exact .ret _
theorem mids_settle {l c a} {p : Steps G (Kept G)} {r} (h : Hops p.run r) (hr : r ≠ .inl none) : ∃ y,
    y.1 = (sentOf r).body ∧ Mids X ρ (World.settle (real ρ s) ⟨l, [], [], []⟩ c a p) (some y, ⟨l.set c (landed a r), tagged a r, [], []⟩) := by
  have ha : Mids X ρ (advance (decide a.Leads && (real (F := X.K.face) ρ s).exact c) p.run) r := by
    rw [show (real (F := X.K.face) ρ s).exact c = false from rfl, Bool.and_false]; exact mids_advance h
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact (hr rfl).elim
  · refine ⟨({}, 0), rfl, ha.bind ?_⟩
    dsimp only
    rw [if_neg (show ¬ (real (F := X.K.face) ρ s).stops a kept from id)]
    exact .pure _
  · exact ⟨_, rfl, ha.bind (by simpa only [List.append_nil, tagged, landed] using Mids.pure _)⟩
theorem Go.pure (a : β) : Go X ρ s (pure a) h z a h z := fun _ _ => .ret _
theorem Go.bind {p : Code X.K.face Γ β} {f : β → Code X.K.face Γ γ} {a b} (g : Go X ρ s p h z a h' z') (g' : Go X ρ s (f a) h' z' b h'' z'') :
    Go X ρ s (p >>= f) h z b h'' z'' := fun k N => by rw [serve_seq]; exact (g k N).bind (g' k N)
theorem Go.map {p : Code X.K.face Γ β} (f : β → γ) {a} (g : Go X ρ s p h z a h' z') : Go X ρ s (f <$> p) h z (f a) h' z' := g.bind (.pure _)
theorem Go.mapM {ι : Type} {f : ι → Code X.K.face Γ β} {v : ι → β} : ∀ l : List ι, (∀ x ∈ l, Go X ρ s (f x) h z (v x) h z) →
    Go X ρ s (l.mapM f) h z (l.map v) h z
  | [], _ => .pure _
  | x :: l, g => by
    rw [List.mapM_cons]
    exact (g x (by simp)).bind ((Go.mapM l fun y m => g y (by simp [m])).bind (.pure _))
theorem Go.ite {c : Prop} [Decidable c] {p q : Code X.K.face Γ β} {f : β → Code X.K.face Γ γ} {a b}
    (g : Go X ρ s (if c then p else q) h z a h' z') (g' : Go X ρ s (f a) h' z' b h'' z'') :
    Go X ρ s (if c then p >>= f else q >>= f) h z b h'' z'' := by split_ifs at g ⊢ <;> exact g.bind g'
theorem go_op {x : Op X.K.face} {a} (g : Mids X ρ (parties ρ s x h) (a, h')) : Go X ρ s (op (Γ := Γ) x) h z a h' z := fun k N =>
  Path.bind (a := (a, (h', k), N, z)) (((g k).via (g' := oracle Γ X ρ.lay) (h := fun y => .ask (.inl y) .ret) fun _ => .ask (.ret _)).map
    fun r : (x.Ans × Parties G) × (X.K.after ρ.lay).σ => (r.1.1, (r.1.2, r.2), N, z)) (.ret _)
theorem go_prim {x : Prim Γ} {a} (g : ∀ N, Path (fun y => flatStream Γ y.2) (primitives x (N, z)) (a, N, z')) :
    Go X ρ s (prim x) h z a h z' := fun k N =>
  Path.bind (a := (a, (h, k), N, z')) (((g N).via (g' := oracle Γ X ρ.lay) (h := fun y => .ask (.inr y) .ret)
    fun _ => .ask (.ret _)).map fun r : x.Ans × Named Γ × Tosses.State Γ.plan => (r.1, (h, k), r.2)) (.ret _)
theorem go_toss {x : Tosses.Call Γ.plan} {a} (m : (a, z') ∈ (Tosses.host true x z).support) : Go X ρ s (prim (.toss x)) h z a h z' :=
  go_prim fun N => (Path.sample m).map fun r => (r.1, N, r.2)
theorem go_look : Go X ρ s (op (Γ := Γ) .look) h z (view' h) h z := go_op (.pure _)

variable {P : Echo → Coins G × Coin → Prop} {d : Digest G} {i : Party G}
theorem go_tested {e x tags} (hC : ∀ j ∈ e.senders d.1, j ∉ G.C)
    (ht : ∀ j ∈ (e.senders d.1).erase i, tags j = (flatStream Γ (.inl (e, j, i, between j i d, x j))).1) :
    Go X ρ s (tested i e d x tags) h z True h z := by
  have := (Go.mapM (X := X) (ρ := ρ) (s := s) (h := h) (z := z) (f := fun j => prim (.test e j i d (x j) (tags j))) (v := fun _ => True)
    (((e.senders d.1).erase i).sort (· ≤ ·)) fun j hj => go_prim fun N => by
      have hj := (mem_sort _).1 hj
      have := (path_stream (N := N) (i := i) (y := .inl (e, j, i, between j i d, x j)) (hC j (mem_of_mem_erase hj))).map (·.1 = tags j, N, z)
      rwa [show ((flatStream Γ (.inl (e, j, i, between j i d, x j))).1 = tags j) = True from eq_true (ht j hj).symm] at this).map (∀ ok ∈ ·, ok)
  rwa [show (∀ ok ∈ List.map (fun _ => True) _, ok) = True from eq_true (by simp)] at this
theorem go_emit (hz : Flat z P) (hC : ∀ j ∈ d.1.old ∪ d.1.new, j ∉ G.C) (ho : i ∈ d.1.old) {r : Stop G (Option (Kept G))} {y}
    (hy : ∀ j, echoOf r = some .one → y j = (sentOf r).dealing (some j)) : ∃ x, (echoOf r = some .final → x = []) ∧
    Go X ρ s (emit i d ⟨(sentOf r).body, echoOf r, y⟩) h z (expected Γ d i r x) h z := by
  unfold emit expected
  rcases e : echoOf r with _ | e'
  · exact ⟨[], fun _ => rfl, .pure _⟩
  obtain ⟨x, hx, g⟩ : ∃ x, (e' = .final → x = []) ∧ Go X ρ s (if e' ≠ .final ∧ i ∈ e'.pieces d.1 then
      ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e') i (view e' d))) else pure []) h z x h z := by
    split_ifs with q
    · obtain ⟨o, m⟩ := hz.reveal (nameOf d, e') i (view e' d)
      exact ⟨_, fun c => absurd c q.1, (go_toss m).map _⟩
    · exact ⟨[], fun _ => rfl, .pure _⟩
  refine ⟨x, fun c => hx (Option.some.inj c), Go.ite g (Go.bind (Go.mapM _ fun j hj => go_prim fun N =>
    (path_stream (hC j (mem_of_mem_erase ((mem_sort _).1 hj)))).map (·.1, N, z)) (Go.ite ?_ (.pure _)))⟩
  by_cases q : e' = .one
  · rw [if_pos ⟨q, ho⟩, if_pos q]
    refine Go.mapM _ fun j hj => go_prim fun N => ?_
    rw [← hy j (q ▸ e)]
    exact (path_stream (hC j (mem_union_right _ (mem_of_mem_erase ((mem_sort _).1 hj))))).map (y j + ·.2, N, z)
  · rw [if_neg fun c => q c.1, if_neg q]; exact .pure _
theorem mids_run {c i} {p : World G → Mid X.K.face (Seen G × World G)} {y l τ} (g : Mids X ρ (p ⟨h.runs, [], [], []⟩) (some y, ⟨l, τ, [], []⟩)) :
    Mids X ρ (h.run c i p) (some ⟨y.1, τ.head?.map (·.echo), fun j => τ.head?.elim 0 (·.dealing (some j))⟩,
      ⟨l, h.passed, update h.own c (τ.head?.elim 0 (·.dealing (some i)))⟩) := g.bind (.pure _)
theorem Go.mapM' {ι β : Type} {f : ι → Code X.K.face Γ β} {v : ι → β} : ∀ (l : List ι) z, Flat z P →
    (∀ x ∈ l, ∀ z, Flat z P → ∃ z', Go X ρ s (f x) h z (v x) h z' ∧ Flat z' P) → ∃ z', Go X ρ s (l.mapM f) h z (l.map v) h z' ∧ Flat z' P
  | [], z, hz, _ => ⟨z, .pure _, hz⟩
  | x :: l, z, hz, g => by
    obtain ⟨z₁, g1, h1⟩ := g x (by simp) z hz
    obtain ⟨z₂, g2, h2⟩ := Go.mapM' l z₁ h1 fun y m => g y (by simp [m])
    exact ⟨z₂, by rw [List.mapM_cons]; exact g1.bind (g2.bind (.pure _)), h2⟩
variable {L : Limits}
variable (X ρ s L) in
def Mv (p : Player X.K.face Γ β) (a : Spot Γ) (y : β) (b : Spot Γ) : Prop := Go X ρ s (p.serve (wire L s.W) a.1) a.2.1 a.2.2 (y, b.1) b.2.1 b.2.2
theorem Mv.pure (y : β) (a : Spot Γ) : Mv X ρ s L (pure y) a y a := Go.pure _
theorem Mv.bind {p : Player X.K.face Γ β} {f : β → Player X.K.face Γ γ} {a b c y y'} (h : Mv X ρ s L p a y b) (h' : Mv X ρ s L (f y) b y' c) :
    Mv X ρ s L (p >>= f) a y' c := by unfold Mv; rw [serve_seq]; exact Go.bind h h'
theorem mv_call {x : Move X.K.face Γ} {a b : Spot Γ} {y} (h : Go X ρ s (wire L s.W x a.1) a.2.1 a.2.2 (y, b.1) b.2.1 b.2.2) :
    Mv X ρ s L (call x) a y b := Go.bind h (Go.pure _)
theorem play_turn {l : List (Party G)} (hl : l.Nodup) (d : β) (f : ℕ → Party G → Player X.K.face Γ β) (I : ℕ → Spot Γ → Prop)
    (Q : ℕ → β → Spot Γ → Prop) (step : ∀ c j st, l[c]? = some j → I c st → ∃ y st', Mv X ρ s L (f c j) st y st' ∧
      I (c + 1) st' ∧ Q c y st' ∧ ∀ c' < c, ∀ y', Q c' y' st → Q c' y' st') {st} (h0 : I 0 st) :
    ∃ r st', Mv X ρ s L (turn l d f) st r st' ∧ I l.length st' ∧ ∀ c j, l[c]? = some j → Q c (r j) st' := by
  have aux : ∀ (l₂ : List (Party G)) n st, (∀ k, l₂[k]? = l[n + k]?) → n + l₂.length = l.length → I n st → ∃ ys st',
      Mv X ρ s L ((l₂.zipIdx n).mapM fun x => f x.2 x.1) st ys st' ∧ I l.length st' ∧
      ys.length = l₂.length ∧ (∀ k y, ys[k]? = some y → Q (n + k) y st') ∧ ∀ c' < n, ∀ y', Q c' y' st → Q c' y' st' := by
    intro l₂
    induction l₂ with
    | nil => exact fun n st _ hn h => ⟨[], st, .pure _ _, by simpa using hn ▸ h, rfl, by simp, fun _ _ _ => id⟩
    | cons j l₂ ih =>
      intro n st hk hn h
      obtain ⟨y, st₁, h1, h2, h3, h4⟩ := step n j st (by simpa using (hk 0).symm) h
      obtain ⟨ys, st₂, g1, g2, g3, g4, g5⟩ := ih (n + 1) st₁ (fun k => by simpa [add_assoc, add_comm 1] using hk (k + 1))
        (by simp at hn; omega) h2
      refine ⟨y :: ys, st₂, ?_, g2, by simp [g3], fun k y' hy => ?_, fun c' hc y' hq => g5 c' (by omega) y' (h4 c' hc y' hq)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact h1.bind (g1.bind (.pure _ _))
      · cases k with
        | zero => obtain rfl := Option.some.inj hy; exact g5 n (by omega) _ h3
        | succ k => simpa [add_assoc, add_comm 1] using g4 k y' (by simpa using hy)
  obtain ⟨ys, st', h1, h2, h3, h4, -⟩ := aux l 0 st (by simp) (by simp) h0
  refine ⟨_, st', h1.bind (.pure _ _), h2, fun c j hj => ?_⟩
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have := h4 c (ys[c]'(h3 ▸ hc)) (by simp)
  simpa [hl.idxOf_getElem, List.getD, h3, hc] using this

end MoulinUnaided.EngineWire.Witness.Batch
