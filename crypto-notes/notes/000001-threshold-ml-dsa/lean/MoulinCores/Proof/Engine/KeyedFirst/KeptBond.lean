import MoulinCores.Proof.Engine.KeyedFirst.Plan
import MoulinCores.Proof.Engine.KeyedFirst.KeptLink

/-! # First kind on keys: the invariant, and moves that take no pass and send nothing -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot look)
open Frame.Supply (Port Post moves)
open Enters Follow
open First.Swap (hosting barePorts conv common_eq conv_port)
open First.Stack (move)
open Run.Keyed (Below)
open Run.Stack (Firm)
open SeedEngine.Keyed.Proof (Ends.map' Ends.map Ends.triv Ends.and)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {X : F.Rules C C'}
  (L : Later K) {B : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key)

/-! ## Paths of code above the functionality -/
section Walks
variable {α β : Type} {Φ Φ' : α → Below X → Prop} {Ψ : β → Below X → Prop} {f : Below X}
theorem Walk.bind {x : First.Code F (F.setting C C').Both (Both.Ans _) α} {g : α → First.Code F (F.setting C C').Both (Both.Ans _) β} (h : Walk X Φ x f)
    (k : ∀ a f', Φ a f' → Walk X Ψ (g a) f') : Walk X Ψ (x >>= g) f := by
  induction x generalizing f with
  | ret a => exact k a f h
  | draw l c ih => exact fun b hb => ih b (h b hb)
  | ask z c ih =>
    rcases z with (z | z) | z
    exacts [fun r hr => ih r.1 (h r hr), fun r => ih r (h r), fun r => ih r (h r)]
theorem Walk.map {x : First.Code F (F.setting C C').Both (Both.Ans _) α} {g : α → β} (h : Walk X Φ x f) (k : ∀ a f', Φ a f' → Ψ (g a) f') :
    Walk X Ψ (g <$> x) f := h.bind k
theorem inner_bind {x : F.Code (F.setting C C').Both (Both.Ans _) α} {g : α → F.Code (F.setting C C').Both (Both.Ans _) β} (h : Run.Keyed.Walk X Φ x f)
    (k : ∀ a f', Φ a f' → Run.Keyed.Walk X Ψ (g a) f') : Run.Keyed.Walk X Ψ (x >>= g) f := by
  induction x generalizing f with
  | ret a => exact k a f h
  | draw l c ih => exact fun b hb => ih b (h b hb)
  | ask z c ih =>
    rcases z with (z | z) | z
    exacts [fun r hr => ih r.1 (h r hr), fun r => ih r (h r), fun r => ih r (h r)]
theorem inner_port {x : Prog (F.setting C C').Both (Both.Ans _) α} (h : ∀ r ∈ (lawWith (entered X) x f).support, Φ r.1 r.2) :
    Run.Keyed.Walk X Φ (Frame.port x) f := by
  induction x generalizing f with
  | ret a => exact h (a, f) (mem_lawWith_pure.2 rfl)
  | draw l c ih => exact fun b hb => ih b fun r hr => h r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)
  | ask z c ih => exact fun y hy => ih y.1 fun r hr => h r ((PMF.mem_support_bind_iff _ _ _).2 ⟨y, hy, hr⟩)
/-- One call, with all that its answer and the new state can be. -/
theorem inner_call (c) : Run.Keyed.Walk X (fun a f' => (a, f') ∈ (entered X c f).support) (Frame.port (call c)) f := inner_port (by rewrite [lawWith_call]; exact fun _ h => h)
theorem walk_conv {x : F.Code (F.setting C C').Both (Both.Ans _) α} (h : Run.Keyed.Walk X Φ x f) : Walk X Φ (conv x) f := by
  induction x generalizing f with
  | ret a => exact h
  | draw l c ih => exact fun b hb => ih b (h b hb)
  | ask z c ih =>
    rcases z with (z | z) | z
    exacts [fun r hr => ih r.1 (h r hr), fun r => ih r (h r), fun r _ => ih r (h r)]
theorem walk_port {x : Prog (F.setting C C').Both (Both.Ans _) α} (h : ∀ r ∈ (lawWith (entered X) x f).support, Φ r.1 r.2) : Walk X Φ (port x) f :=
  conv_port (F := F) x ▸ walk_conv (inner_port h)
theorem walk_call {c} {Φ : Both.Ans (F.setting C C') c → Below X → Prop} (h : ∀ r ∈ (entered X c f).support, Φ r.1 r.2) : Walk X Φ (port (call c)) f :=
  walk_port (by rwa [lawWith_call])
end Walks

/-- From the last stage on the kit lies in the pool of the nonce, and before it the view holds no kit. -/
def Kitted (Bk : Book p) (pool : ℕ → Option ℕ) : Prop := ∀ j a s v, Bk.phase j a = some (s, v) →
  if s = .after p.last ∨ s = .releasing then ∃ r, Bk.requests[a.1]? = some r ∧ pool (r.nonce a.2).1 = some v.kit.1 else v.kit = 0
/-- The request of a batch of nonces names a pool of its crew, whose points are named. -/
def Backed (s : F.Front) (m : More F) (o : F.Order) : Prop := o.program = .nonces →
  ∃ k r, poolOf s o = some k ∧ m.named k ≠ none ∧ s.desk.book.requests[k]? = some r ∧ r.crew = o.crew
variable (X) in
/-- The link with the functionality, and the starts of helpers. -/
def Bound (s : F.Front) (m : More F) (res : p.Party → ℕ → Option (F.setting C C').Result) (t : F.Track C C') (f : Below X) : Prop :=
  ∃ b, Linked X s res t f b ∧ ∀ j n o, m.helps j n = some o → b j n = some (.inl o) ∧ j ∉ p.signers o.crew
variable (X) in
/-- The invariant. -/
structure Bond (u : St Z) (f : Below X) : Prop where
  bound : Bound X u.1.base.toFront u.1.more (got u.1) u.2.2.toTrack f
  owned : Client.Owned C u.1.base.toFront
  passed : ∀ j n, u.1.base.desk.book.status j n = .passed ↔ u.1.base.results j n ≠ none
  helps : u.2.2.more.helps = u.1.more.helps
  taken : u.2.2.more.taken = u.1.more.taken
  helped : ∀ j n, (j, n) ∈ u.1.more.taken ↔ u.1.helped j n ≠ none
  helper : ∀ j n, u.1.helped j n ≠ none → ∃ o, u.1.base.orders[n]? = some o ∧ j ∉ p.signers o.crew
  marked : ∀ n x, u.1.more.named n = some x → x = u.2.2.points X n ∧ u.1.base.orders[n]? ≠ none
  named : ∀ j n, u.1.base.desk.book.status j n = .passed → u.1.more.named n ≠ none
  pools : ∀ (n : ℕ) o, u.1.base.orders[n]? = some o → Backed u.1.base.toFront u.1.more o
  kits : Kitted u.1.base.desk.book (pooled u.1)
  released : ∀ a j v, u.1.base.desk.book.releases a j = some v → j ∈ u.2.2.keyed ∧ u.2.2.opened a j = v ∧
    ∃ r, u.1.base.desk.book.requests[a.1]? = some r ∧ pooled u.1 (r.nonce a.2).1 = some v.kit.1
  firm : Firm u.2.1
  keyed : ∀ j ∈ u.2.2.keyed, Run.Stack.Admitted u.2.1 j
/-- What a move gives that takes no pass and sends nothing. -/
def After (u u' : St Z) (f' : Below X) : Prop := Bond X u' f' ∧ Stays Z u u' ∧ got u'.1 = got u.1 ∧ u'.1.kept = u.1.kept ∧ u'.2.2.kept = u.2.2.kept
@[reducible] def anyDraws : Draws where
  law _ _ := .pure 0
  tau _ := 0
  move := MoulinCores.Wire.moveWith fun _ => .pure 0
  hash _ _ _ _ _ _ := rfl
  other C C' N key x a b s h := by
    rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
    cases x <;> first | rfl | exact h.elim
  enter _ _ _ _ _ _ _ _ _ _ _ := rfl

variable {panel L w} {u : St Z} {f f' : Below X}
theorem Bond.knows (h : Bond X u f) {n : ℕ} (e : u.1.base.orders[n]? ≠ none) : Known u.2.2 n := by
  obtain ⟨b, k, -⟩ := h.bound
  obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨rid, _, a, -, -, -, -, c⟩ := k.record e
  exact ⟨by rw [show u.2.2.orders = _ from k.orders, e]; nofun, by rw [show u.2.2.name n = _ from a]; nofun, c⟩
theorem points_onward {t t' : Notes F C C'} (o : Onward t.toTrack t'.toTrack) {n : ℕ} (k : Known t n) : t'.points X n = t.points X n := by
  obtain ⟨x, a⟩ := Option.ne_none_iff_exists'.1 k.1
  obtain ⟨y, b⟩ := Option.ne_none_iff_exists'.1 k.2.1
  funext i
  simp only [Notes.points, a, b, show t'.orders[n]? = some x from o.orders n x a, show t'.name n = some y from o.name n y b,
    show t'.known = t.known from o.known k.2.2]
theorem pooled_mono {s s' : First.Home F C C'} (o : ∀ (n : ℕ) x, s.base.orders[n]? = some x → s'.base.orders[n]? = some x)
    (b : ∀ g n, s.base.batch g = some n → s'.base.batch g = some n) (n k) (e : pooled s n = some k) : pooled s' n = some k := by
  obtain ⟨x, a, c⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨g, c, d⟩ := Option.bind_eq_some_iff.1 c
  exact Option.bind_eq_some_iff.2 ⟨x, o n x a, Option.bind_eq_some_iff.2 ⟨g, c, b g k d⟩⟩
theorem Backed.mono {s s' : F.Front} {m m' : More F} {o} (h : Backed s m o) (b : ∀ g n, s.batch g = some n → s'.batch g = some n)
    (r : ∀ (n : ℕ) x, s.desk.book.requests[n]? = some x → s'.desk.book.requests[n]? = some x) (k : ∀ n, m.named n ≠ none → m'.named n ≠ none) :
    Backed s' m' o := fun e =>
  let ⟨n, x, a, c, d, g⟩ := h e; let ⟨y, a₁, a₂⟩ := Option.bind_eq_some_iff.1 a
  ⟨n, x, Option.bind_eq_some_iff.2 ⟨y, a₁, b y n a₂⟩, k n c, r n x d, g⟩
theorem Kitted.mono {Bk Bk' : Book p} {g g' : ℕ → Option ℕ} (h : Kitted Bk g) (e : ∀ j a s v, Bk'.phase j a = some (s, v) → Bk.phase j a = some (s, v) ∨ s = .ready ∧ v.kit = 0)
    (r : ∀ (n : ℕ) x, Bk.requests[n]? = some x → Bk'.requests[n]? = some x) (k : ∀ n m, g n = some m → g' n = some m) : Kitted Bk' g' := fun j a s v z => by
  rcases e j a s v z with z | ⟨rfl, y⟩
  · have := h j a s v z
    split_ifs at this ⊢
    exacts [let ⟨x, a, b⟩ := this; ⟨x, r _ _ a, k _ _ b⟩, this]
  · rw [if_neg (by simp)]; exact y
theorem Bond.stays (h : Bond X u f) {m'} (s : Run.Stack.Step u.2.1 m') (e : u.2.2.keyed.Nonempty) : m'.1.2.2 = u.2.1.1.2.2 :=
  let ⟨j, hj⟩ := e; s.2 (h.firm j (h.keyed j hj))
/-- A move that keeps results, passes, phases and named points. -/
theorem Bond.after (h : Bond X u f) {s' : First.Home F C C'} {m' t' mt} (bound : Bound X s'.base.toFront s'.more (got u.1) t' f')
    (owned : Client.Owned C s'.base.toFront) (results : s'.base.results = u.1.base.results) (helped : s'.helped = u.1.helped) (kept : s'.kept = u.1.kept)
    (passed : ∀ j n, s'.base.desk.book.status j n = .passed ↔ u.1.base.desk.book.status j n = .passed)
    (phase : s'.base.desk.book.phase = u.1.base.desk.book.phase) (releases : s'.base.desk.book.releases = u.1.base.desk.book.releases)
    (named : s'.more.named = u.1.more.named) (taken : s'.more.taken = u.1.more.taken) (helps : More.helps mt = s'.more.helps) (taken' : mt.taken = u.2.2.more.taken)
    (batch : s'.base.batch = u.1.base.batch) (requests : ∀ (n : ℕ) r, u.1.base.desk.book.requests[n]? = some r → s'.base.desk.book.requests[n]? = some r)
    (pools : ∀ (n : ℕ) o, s'.base.orders[n]? = some o → Backed u.1.base.toFront u.1.more o) (ow : Onward u.2.2.toTrack t')
    (m : Firm m' ∧ Run.Stack.Step u.2.1 m') : After u (s', m', { u.2.2 with toTrack := t', more := mt }) f' := by
  have g : got s' = got u.1 := by funext j n; simp only [got, results, helped]
  have orders (n : ℕ) (o) (z : u.1.base.orders[n]? = some o) : s'.base.orders[n]? = some o :=
    let ⟨_, k, _⟩ := bound; let ⟨_, k₀, _⟩ := h.bound; k.orders ▸ ow.orders n o (k₀.orders ▸ z)
  have pool := pooled_mono orders fun _ _ z => batch ▸ z
  refine ⟨⟨g ▸ bound, owned, fun j n => (passed j n).trans (results ▸ h.passed j n), helps, taken'.trans (h.taken.trans taken.symm), taken ▸ helped ▸ h.helped,
    fun j n z => let ⟨o, a, b⟩ := h.helper j n (helped ▸ z); ⟨o, orders n o a, b⟩, fun n x z => ?_, fun j n z => named ▸ h.named j n ((passed j n).1 z),
    fun n o z => (pools n o z).mono (fun _ _ y => batch ▸ y) requests (named ▸ fun _ => id), h.kits.mono (fun _ _ _ _ z => .inl (phase ▸ z)) requests pool,
    fun a j v z => let ⟨x, y, r, c, d⟩ := h.released a j v (releases ▸ z); ⟨x, y, r, requests _ _ c, pool _ _ d⟩, m.1, fun j hj => m.2.1 j (h.keyed j hj)⟩,
    ⟨fun _ _ _ z => results ▸ z, fun _ _ _ z => helped ▸ z, subset_rfl, h.stays m.2, ow.orders, ow.name, ow.known, pool, fun _ _ z => named ▸ z, requests⟩,
    g, kept, rfl⟩
  obtain ⟨a, b⟩ := h.marked n x (named ▸ z)
  obtain ⟨o, c⟩ := Option.ne_none_iff_exists'.1 b
  exact ⟨a.trans (points_onward (t' := { u.2.2 with toTrack := t', more := mt }) ow (h.knows b)).symm, by rw [orders n o c]; nofun⟩
/-- The same, where the lists of requests stay. -/
theorem Bond.plain (h : Bond X u f) {s' : First.Home F C C'} {m' t'} (bound : Bound X s'.base.toFront u.1.more (got u.1) t' f')
    (owned : Client.Owned C s'.base.toFront) (passed : ∀ j n, s'.base.desk.book.status j n = .passed ↔ u.1.base.desk.book.status j n = .passed)
    (ow : Onward u.2.2.toTrack t') (m : Firm m' ∧ Run.Stack.Step u.2.1 m') (results : s'.base.results = u.1.base.results := by rfl)
    (helped : s'.helped = u.1.helped := by rfl) (kept : s'.kept = u.1.kept := by rfl) (phase : s'.base.desk.book.phase = u.1.base.desk.book.phase := by rfl)
    (releases : s'.base.desk.book.releases = u.1.base.desk.book.releases := by rfl) (named : s'.more.named = u.1.more.named := by rfl)
    (taken : s'.more.taken = u.1.more.taken := by rfl) (helps : s'.more.helps = u.1.more.helps := by rfl) (batch : s'.base.batch = u.1.base.batch := by rfl)
    (requests : s'.base.desk.book.requests = u.1.base.desk.book.requests := by rfl) (orders : s'.base.orders = u.1.base.orders := by rfl) :
    After u (s', m', { u.2.2 with toTrack := t' }) f' :=
  h.after (let ⟨b, k, c⟩ := bound; ⟨b, k, helps ▸ c⟩) owned results helped kept passed phase releases named taken (h.helps.trans helps.symm) rfl batch
    (fun _ _ z => requests ▸ z) (fun n o z => h.pools n o (orders ▸ z)) ow m
theorem Bond.still (h : Bond X u f) (bound : Bound X u.1.base.toFront u.1.more (got u.1) u.2.2.toTrack f') : After u u f' :=
  h.plain bound h.owned (fun _ _ => .rfl) (.refl _) ⟨h.firm, .refl _⟩
theorem After.trans {u' u'' : St Z} {f'' : Below X} (a : After (X := X) u u' f') (b : After (X := X) u' u'' f'') : After (X := X) u u'' f'' :=
  ⟨b.1, ⟨fun _ _ _ z => b.2.1.results _ _ _ (a.2.1.results _ _ _ z), fun _ _ _ z => b.2.1.helped _ _ _ (a.2.1.helped _ _ _ z), a.2.1.keyed.trans b.2.1.keyed,
    fun z => (b.2.1.named (z.mono a.2.1.keyed)).trans (a.2.1.named z), fun _ _ z => b.2.1.orders _ _ (a.2.1.orders _ _ z),
    fun _ _ z => b.2.1.name _ _ (a.2.1.name _ _ z), fun z => (b.2.1.known (a.2.1.known z ▸ z)).trans (a.2.1.known z),
    fun _ _ z => b.2.1.pooled _ _ (a.2.1.pooled _ _ z), fun _ _ z => b.2.1.marked _ _ (a.2.1.marked _ _ z), fun _ _ z => b.2.1.requests _ _ (a.2.1.requests _ _ z)⟩,
    b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩
theorem Bound.same {s s' : F.Front} {m res t} (h : Bound X s m res t f) (e₁ : s'.orders = s.orders := by rfl) (e₂ : s'.salts = s.salts := by rfl)
    (e₃ : s'.runs = s.runs := by rfl) (e₄ : s'.batch = s.batch := by rfl) (e₅ : s'.desk.book.requests = s.desk.book.requests := by rfl) : Bound X s' m res t f :=
  let ⟨b, k, c⟩ := h; ⟨b, k.same e₁ e₂ e₃ e₄ e₅, c⟩
theorem Bound.store {s m res t} (h : Bound X s m res t f) {k l v y r} (hr : r ∈ (entered X (.inl (.store k l v y)) f).support) : Bound X s m res t r.2 :=
  let ⟨b, a, c⟩ := h; ⟨b, a.entered (c := .inl (.store k l v y)) trivial hr, c⟩

end MoulinCores.Run.First.Keyed
