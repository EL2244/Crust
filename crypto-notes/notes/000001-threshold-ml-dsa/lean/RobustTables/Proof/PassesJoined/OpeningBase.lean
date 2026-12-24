import RobustTables.Proof.PassesJoined.OpeningTurns

/-! # The rounds of a run: what stays, and one round -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame (mem_path)
set_option linter.unusedSectionVars false
namespace Unrolling
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {u u' : Sim J C} {α : Type}
  {n : Name} {x : Bytes} {D : Set Name} {N N' : J.Net Z.σ}

variable (J C U ε) in
/-- The premises, and the claims on calls. -/
structure Kit : Prop where
  (fine : X.Fine C U.1 ε) (ok : J.Ok C) (turn : OnTurn) (keeps : Keeps) (recorded : Recorded) (quietly : Quietly) (tells : Tells) (along : Along)
variable (U w key g n x D) in
/-- What holds in all rounds. -/
structure Base (N : J.Net Z.σ) (u : Sim J C) : Prop where
  up : Upheld U w key g u
  filed : Filed N u
  staged : Staged (C := C) n .ready u.state
  fresh : Fresh (insert n D) u
  offer : u.track.offers n ≠ none
  string : ∀ y ∈ u.track.string n, y = x
variable (n) in
/-- The run, the record and the seats of `l` are as they were. -/
def Same (l : p.Party) (u u' : Sim J C) : Prop :=
  u'.track.runs l n = u.track.runs l n ∧ u'.board.records l n = u.board.records l n ∧ ∀ κ, u'.seats.1.seat κ l = u.seats.1.seat κ l
theorem Same.refl (l) (u : Sim J C) : Same n l u u := ⟨rfl, rfl, fun _ => rfl⟩
theorem Same.trans {l} {u'' : Sim J C} (a : Same n l u u') (b : Same n l u' u'') : Same n l u u'' := ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun κ => (b.2.2 κ).trans (a.2.2 κ)⟩
theorem Kit.stays (k : Kit J C U ε) {c : J.Player C α} {a} (h : Acts U w Q key g c u a u') (e : u.Bad) : u'.Bad :=
  lawWith_inv (Inv := Sim.Bad) (fun y u e r hr => (k.recorded p X J C U w Q ε key g k.fine k.ok y u r.1 r.2 hr).2.1 e) c e (a, u') (mem_path.2 h)
theorem Base.known (b : Base U w key g n x D N u) : u.track.known ≠ none := (b.up.runs.offers n b.offer).1
theorem board_offers (h : Upheld U w key g u) (c : Name) : u.board.offers c ≠ none ↔ u.track.offers c ≠ none := by
  rw [show u.board.offers = _ from h.tracks.2.2]; simp
theorem Base.next (b : Base U w key g n x D N u) (up : Upheld U w key g u') (grows : Grows u u') (front : u'.front = u.front) (state : u'.state.1 = u.state.1)
    (fresh : Fresh (insert n D) u') (string : ∀ y ∈ u'.track.string n, y = x) : Base U w key g n x D N u' := by
  have keep (c) (h : u.track.offers c ≠ none) : u'.track.offers c ≠ none := by
    obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 h; rw [grows.offers c o e]; nofun
  exact ⟨up, ⟨b.filed.front.trans front.symm, front ▸ b.filed.named, fun c hc => (board_offers up c).2 (keep c ((board_offers b.up c).1 (b.filed.begun c hc))), b.filed.off⟩,
    fun j hj => by rw [state]; exact b.staged j hj, fresh, keep n b.offer, string⟩
theorem path_rel {Y σ β : Type} {V : Y → Type} {step : (y : Y) → σ → V y → σ → Prop} {ok : Y → Prop} {P : β → Prop} {L : σ → σ → Prop} (refl : ∀ s, L s s)
    (trans : ∀ s t v, L s t → L t v → L s v) (h : ∀ y s r t, ok y → step y s r t → L s t) {c : Prog Y V β} (safe : Safely ok P c) {s a t} (q : Path step c s a t) : L s t := by
  induction c generalizing s with
  | ret b => exact q.2 ▸ refl _
  | draw l c ih => obtain ⟨y, -, q⟩ := q; exact ih y (safe y) q
  | ask y c ih => obtain ⟨r, v, e, q⟩ := q; exact trans _ _ _ (h y s r v safe.1 e) (ih r (safe.2 r) q)
/-- Batches and runs are as they were. -/
def Quite (u u' : Sim J C) : Prop := u'.state.1.spoiled = u.state.1.spoiled ∧ u'.state.1.chosen = u.state.1.chosen ∧
  u'.track.offers = u.track.offers ∧ u'.track.string = u.track.string ∧ u'.track.runs = u.track.runs ∧ u'.seats = u.seats ∧ u'.board.records = u.board.records
theorem Quite.same (h : Quite u u') (l) : Same n l u u' := ⟨by rw [h.2.2.2.2.1], by rw [h.2.2.2.2.2.2], fun _ => by rw [h.2.2.2.2.2.1]⟩
theorem Quite.fresh (h : Quite u u') {E} (f : Fresh E u) : Fresh E u' := fun c hc => by
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]; exact f c hc
theorem quiet_of {y : Bytes ⊕ J.Deed C} (h : Peeping y) : Quiet y := by
  rcases y with z | y
  · trivial
  cases y with
  | move y =>
    rcases y with y | y
    · cases y <;> first | trivial | exact h.elim
    · cases y <;> first | exact .inl ⟨_, rfl⟩ | exact h.elim
  | _ => trivial
/-- The cheaters act. -/
theorem Base.tell (k : Kit J C U ε) (b : Base U w key g n x D N u) {y r} (h : Acts U w Q key g (Knit.tell Z y N) u r u') :
    u'.Bad ∨ Base U w key g n x D r.2 u' ∧ ∀ l, Same n l u u' := by
  have safe := k.tells p X J C Z y N u.state fun _ => False
  have q : Quite u u' := path_rel (L := Quite) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
      b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.trans a.2.2.2.2.2.2⟩)
    (fun y s r t ok e => k.quietly p X J C U w Q ε key g k.fine k.ok y s r t (quiet_of ok.2) e) safe h
  refine (k.along p X J C U w Q ε key g k.fine k.ok _ _ (fun r => ∃ o T, r.2 = { N with own := o, asked := T }) N.fixed N.begun u.state (fun _ => False) u r u'
    (safe.mono (fun _ e => b.filed.front ▸ e.1) fun _ => id) b.up
    (Blame.Calm.refl _) b.filed.named b.filed.begun h).imp_right ?_
  rintro ⟨⟨o, T, e⟩, up, grows, ⟨t, calm⟩, front⟩
  have := b.next up grows front (congrArg (·.1) calm) (q.fresh b.fresh) (q.2.2.2.1 ▸ b.string)
  exact ⟨⟨this.up, by rw [e]; exact ⟨this.filed.front, this.filed.named, this.filed.begun, this.filed.off⟩, this.staged, this.fresh, this.offer, this.string⟩, q.same⟩
theorem acts_turn {y : J.R.Turn C} {r} (h : Acts U w Q key g (turn y) u r u') : Step U w Q key g (.inr (.move (.inr y))) u r u' :=
  (path_call (x := Sum.inr (Deed.move (.inr y))) (R := Two (fun _ => Out) Knit.Deed.Reply)).1 h
/-- One step of a run. -/
theorem Base.turn (k : Kit J C U ε) (b : Base U w key g n x D N u) {y : J.R.Turn C} {r} (h : Step U w Q key g (.inr (.move (.inr y))) u r u') :
    u'.Bad ∨ Upheld U w key g u' ∧ Grows u u' ∧ u'.front = u.front ∧ ∃ z ∈ (turned U w (mid g).links u.inside y).support, r = some z.1.1 ∧
      u'.inside = (Knitting.passed u.inside z.1.2.1 z.1.2.2, z.2) ∧ u'.board.records = Knitting.recordOf (mid g).links u.board.records y z.1.1 := by
  obtain ⟨grows, bad | up⟩ := k.keeps p X J C U w Q ε key g k.fine k.ok _ u r u' trivial b.up trivial h
  · exact .inl bad
  obtain ⟨-, -, -, -, front, z, hz, e₁, e₂, -, e₃⟩ := k.turn p X J C U w Q ε key g k.fine k.ok u u' y r b.up h
  refine .inr ⟨up, grows, front, z.1, ?_, e₁, e₂, e₃⟩
  rw [← trailed_fst U w u.low]
  exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩
theorem parts {T S} (e : u'.inside = (Knitting.passed u.inside T none, S)) : u'.state = u.state ∧ u'.track = T ∧ u'.seats = S :=
  ⟨congrArg (·.1.1) e, congrArg (·.1.2.1) e, congrArg (·.2) e⟩
/-- A call of the clerk on a chain or on the hash of tallies. -/
theorem Base.chain (k : Kit J C U ε) (b : Base U w key g n x D N u) {z : J.R.Extra C} (hz : ∀ c y, z = .inl (.name (c, y)) → c = n) {a}
    (h : Acts U w Q key g (chain z) u a u') : u'.Bad ∨ a = (mid g).links z ∧ Base U w key g n x D N u' ∧ ∀ l, Same n l u u' := by
  obtain ⟨r, h', rfl⟩ := path_map.1 h
  have s := acts_turn h'
  have q : Quite u u' := k.quietly p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inr (.ask z)))) u r u' (Or.inl ⟨z, rfl⟩) s
  refine (b.turn k s).imp_right ?_
  rintro ⟨up, grows, front, y, hy, rfl, e, -⟩
  obtain ⟨e₁, e₂⟩ := mem_ask (fun c t e => hz c t e ▸ b.offer) hy
  rw [e₂] at e
  exact ⟨by rw [e₁]; rfl, b.next up grows front (congrArg (·.1) (parts e).1) (q.fresh b.fresh) (q.2.2.2.1 ▸ b.string), q.same⟩
theorem Base.chains (k : Kit J C U ε) {m : ℕ} {f : Fin m → (J.R.tallying C).commits.Hash} (b : Base U w key g n x D N u) {a : Fin m → J.R.Dg}
    (h : Acts U w Q key g (each m fun l => Knit.chain (.inr (f l))) u a u') :
    u'.Bad ∨ (∀ l, a l = (mid g).links (.inr (f l))) ∧ Base U w key g n x D N u' ∧ ∀ l, Same n l u u' := by
  induction m generalizing u with
  | zero => obtain ⟨-, rfl⟩ := h; exact .inr ⟨fun l => l.elim0, b, fun l => .refl l _⟩
  | succ m ih =>
    rw [Acts, each_succ] at h
    obtain ⟨a₀, u₁, h₁, h⟩ := path_bind.1 h
    obtain ⟨a₁, u₂, h₂, rfl, rfl⟩ := path_bind.1 h
    rcases b.chain k (z := .inr (f 0)) nofun h₁ with bad | ⟨e, b₁, s₁⟩
    · exact .inl (k.stays h₂ bad)
    exact (ih b₁ h₂).imp_right fun ⟨e₂, b₂, s₂⟩ => ⟨Fin.cases e e₂, b₂, fun l => (s₁ l).trans (s₂ l)⟩
/-- The honest answers of a round. -/
theorem answers (k : Kit J C U ε) {β : Type} {m : ℕ} {ι : Fin m → p.Party} (inj : Injective ι) {h : p.Party → J.Player C (Option β)} {pre : p.Party → Sim J C → Prop}
    {post : p.Party → β → Sim J C → Prop} (keep : ∀ l u u', Same n l u u' → (pre l u → pre l u') ∧ ∀ a, post l a u → post l a u')
    (step : ∀ j ∈ X.crew n \ C, ∀ u a u', Base U w key g n x D N u → pre j u → Acts U w Q key g (h j) u a u' →
      u'.Bad ∨ Base U w key g n x D N u' ∧ (∃ y, a = some y ∧ post j y u') ∧ ∀ l ≠ j, Same n l u u')
    (b : Base U w key g n x D N u) (i : ∀ l, ι l ∈ X.crew n \ C → pre (ι l) u) {a : Fin m → Option β}
    (e : Acts U w Q key g (each m fun l => if ι l ∈ X.crew n \ C then h (ι l) else pure none) u a u') :
    u'.Bad ∨ Base U w key g n x D N u' ∧ (∀ l, ι l ∈ X.crew n \ C → ∃ y, a l = some y ∧ post (ι l) y u') ∧ ∀ l ∉ Set.range ι, Same n l u u' := by
  induction m generalizing u with
  | zero => obtain ⟨-, rfl⟩ := e; exact .inr ⟨b, fun l => l.elim0, fun l _ => .refl l _⟩
  | succ m ih =>
    rw [Acts, each_succ] at e
    obtain ⟨a₀, u₁, h₁, e⟩ := path_bind.1 e
    obtain ⟨a₁, u₂, h₂, rfl, rfl⟩ := path_bind.1 e
    have ne (l : Fin m) : ι l.succ ≠ ι 0 := fun c => Fin.succ_ne_zero l (inj c)
    have one : u₁.Bad ∨ Base U w key g n x D N u₁ ∧ (ι 0 ∈ X.crew n \ C → ∃ y, a₀ = some y ∧ post (ι 0) y u₁) ∧ ∀ l ≠ ι 0, Same n l u u₁ := by
      rcases path_ite.1 h₁ with ⟨c, h₁⟩ | ⟨c, -, rfl⟩
      · exact (step _ c u a₀ u₁ b (i 0 c) h₁).imp_right fun t => ⟨t.1, fun _ => t.2.1, t.2.2⟩
      · exact .inr ⟨b, fun t => (c t).elim, fun l _ => .refl l _⟩
    rcases one with bad | ⟨b₁, p₀, s₁⟩
    · exact .inl (k.stays h₂ bad)
    refine (ih (ι := fun l => ι l.succ) (fun _ _ c => Fin.succ_injective _ (inj c)) b₁ (fun l c => (keep _ _ _ (s₁ _ (ne l))).1 (i l.succ c)) h₂).imp_right ?_
    rintro ⟨b₂, p₂, s₂⟩
    refine ⟨b₂, Fin.cases (fun c => ?_) p₂, fun l hl => (s₁ l fun c => hl ⟨0, c.symm⟩).trans (s₂ l fun ⟨t, c⟩ => hl ⟨t.succ, c⟩)⟩
    obtain ⟨y, e, q⟩ := p₀ c
    exact ⟨y, e, (keep _ _ _ (s₂ _ fun ⟨t, c⟩ => ne t c)).2 y q⟩
/-- A round ends with silent cheaters, or goes on from the honest answers. -/
theorem round (k : Kit J C U ε) {β γ : Type} [Inhabited β] {h : p.Party → J.Player C (Option β)} {W : (p.Party → Option β) → J.Word C}
    {t : ∀ a, (W a).Reply → p.Party → Option β} {v : (p.Party → Option β) → J.Player C ((p.Party → Option β) × J.Net Z.σ)}
    (hv : ∀ a, v a = (fun r => (t a r.1, r.2)) <$> Knit.tell Z (W a) N) {f : (p.Party → β) → J.Net Z.σ → J.Player C ((Event p ⊕ γ) × J.Net Z.σ)}
    {pre : p.Party → Sim J C → Prop} {post : p.Party → β → Sim J C → Prop} (keep : ∀ l u u', Same n l u u' → (pre l u → pre l u') ∧ ∀ a, post l a u → post l a u')
    (step : ∀ j ∈ X.crew n \ C, ∀ u a u', Base U w key g n x D N u → pre j u → Acts U w Q key g (h j) u a u' →
      u'.Bad ∨ Base U w key g n x D N u' ∧ (∃ y, a = some y ∧ post j y u') ∧ ∀ l ≠ j, Same n l u u')
    (b : Base U w key g n x D N u) (i : ∀ l ∈ X.crew n \ C, pre l u) {r} (e : Acts U w Q key g (onward Z n h v f) u r u') :
    u'.Bad ∨ (Fresh (insert n D) u' ∧ ∃ y, r.1 = .inl y ∧ y.all.Nonempty ∧ y.all ⊆ X.crew n ∩ C) ∨
      ∃ m N₁ u₁, Base U w key g n x D N₁ u₁ ∧ (∀ j ∈ X.crew n \ C, post j (m j) u₁) ∧ Acts U w Q key g (f m N₁) u₁ r u' := by
  obtain ⟨⟨a, N₁⟩, u₂, h₁, e⟩ := path_bind.1 e
  obtain ⟨a₀, u₁, h₀, h₁⟩ := path_bind.1 h₁
  obtain ⟨⟨a₁, N₂⟩, u₃, h₁, q, rfl⟩ := path_bind.1 h₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
  rw [hv] at h₁
  obtain ⟨y, h₂, q⟩ := path_map.1 h₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
  rcases answers k (ι := id) injective_id keep step b i h₀ with bad | ⟨b₁, p₁, -⟩
  · exact .inl (k.stays e (k.stays h₂ bad))
  rcases b₁.tell k h₂ with bad | ⟨b₂, s₂⟩
  · exact .inl (k.stays e bad)
  have own (j) (hj : j ∈ X.crew n \ C) : j ∉ X.crew n ∩ C := fun c => (mem_sdiff.1 hj).2 (mem_inter.1 c).2
  refine .inr ?_
  rcases path_ite.1 e with ⟨⟨j, hj, c⟩, rfl, rfl⟩ | ⟨-, e⟩
  · refine .inl ⟨b₂.fresh, _, rfl, ⟨j, by simpa [Event.all, hj] using c⟩, fun l hl => ?_⟩
    simp only [Event.all, empty_union, mem_filter] at hl
    by_contra d
    obtain ⟨z, c, -⟩ := p₁ l (mem_sdiff.2 ⟨hl.1, fun c => d (mem_inter.2 ⟨hl.1, c⟩)⟩)
    have := hl.2
    rw [if_neg d] at this
    exact nomatch c.symm.trans this
  · refine .inr ⟨_, _, _, b₂, fun j hj => ?_, e⟩
    obtain ⟨z, c, q⟩ := p₁ j hj
    simp only [if_neg (own j hj)]
    rw [show a₀ j = some z from c]
    exact (keep _ _ _ (s₂ j)).2 z q
end Unrolling

end RobustTables.Passes.Onward
