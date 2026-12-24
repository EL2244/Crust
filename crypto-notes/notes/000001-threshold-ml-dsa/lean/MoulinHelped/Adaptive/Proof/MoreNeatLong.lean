import MoulinHelped.Adaptive.Proof.MoreNeatPut
/-! # The shape of the state after the commit point: entries, replies and sessions of six rounds -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
  {cs cs₁ : List (Crowd G)} {L L₁ : Links G} {op op₁ : List (Party G × Task G × ℕ)} {a a₁ b : OnlineRun G} {c c' : ℕ}
attribute [local instance] noBad
variable {p : PostCommit G (Option ReadyBatch)} {r : Response G}

variable (g) in
/-- Run a₁ is run a once the steps p have sent or ended. -/
def Landed (p : PostCommit G (Option ReadyBatch)) (a a₁ : OnlineRun G) : Prop := match p.head g with
  | .send f k => ∃ m, a₁ = { a with wait := some k, log := (f, m) :: a.log }
  | .done b => a₁ = { a with result := b.map some }
  | _ => a₁ = a
/-- The run with other points. -/
abbrev repoint (φ : ℕ → Party G → OutputShares → OutputShares) (b : OnlineRun G) : OnlineRun G := { b with own := (b.own.1, φ b.own.1 b.party b.own.2) }
theorem settled (p : PostCommit G (Option ReadyBatch)) : ∀ {s : State G} {l τ}, s.runs[c]? = some a →
    (∀ pool, p.head g = .done (some pool) → ∀ (k : ℕ) y, s.runs[k]? = some y → k ≠ c → y.party = a.party → y.own.1 ≠ a.own.1) → Goes (box G g) (State.settle (Sim.hooksAt D) c p s n) l τ ((r, s₁), n₁) l₁ → ∃ φ a₁, s₁.runs = (s.runs.map (repoint φ)).set c a₁ ∧
      Landed g p (repoint φ a) a₁ ∧ s₁.fast = s.fast ∧ ∀ x ∈ s₁.tags, x ∈ s.tags ∨ x.1 = a.party ∧ x.2.1 = a.transcript := by
  have id' (s : State G) : s.runs.map (repoint fun _ _ o => o) = s.runs := List.map_id' _
  induction p with
  | done b =>
    intro s l τ h lone go
    obtain ⟨-, e, -⟩ := goes_pure.1 go
    cases e
    refine ⟨fun no i o => if no = a.own.1 ∧ i = a.party then b.elim o fun p => update o .part (depositShare a.transcript.task a.party p o) else o, _, ?_, rfl, rfl, fun _ => .inl⟩
    show s.runs.modify c _ = _
    rw [List.modify_eq_set_getElem?, h]
    refine List.ext_getElem? fun k => ?_
    by_cases q : c = k
    · subst q
      rw [Option.map_eq_map, Option.map_some, Option.getD_some, set_get h, set_get (x := repoint _ a) (by rw [List.getElem?_map, h]; rfl)]
      simp only [repoint, and_self, if_true]
      cases b <;> rfl
    rw [Option.map_eq_map, Option.map_some, Option.getD_some, List.getElem?_set_ne q, List.getElem?_set_ne q, List.getElem?_map]
    rcases hy : s.runs[k]? with _ | y
    · rfl
    refine congrArg some ?_
    simp only [repoint]
    split_ifs with m
    swap
    · rfl
    cases b with
    | some pool => exact absurd m.1 (lone pool rfl k y hy (Ne.symm q) m.2)
    | none => rfl
  | fail =>
    intro s l τ h _ go
    obtain ⟨-, e, -⟩ := goes_pure.1 go
    cases e
    refine ⟨fun _ _ o => o, a, ?_, rfl, rfl, fun _ => .inl⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
    rw [id', List.set_getElem_self]
  | ask x k ih =>
    intro s l τ h lone go
    simp only [State.settle, h, Option.elim] at go
    change Goes _ (((·, n) <$> viaIdeal (s.serve a x)) >>= _ : OverIdeal _) _ _ _ _ at go
    rw [bind_map_left, goes_bind] at go
    obtain ⟨τ₁, τ₂, y, l₂, -, g₁, g₂⟩ := go
    obtain ⟨-, m⟩ := g₁.via
    rw [fixed_serve, PMF.mem_support_pure_iff] at m
    subst m
    obtain ⟨φ, a₁, e1, e2, e3, e4⟩ := ih _ (by rw [did_runs]; exact h) (by rw [did_runs]; exact lone) g₂
    refine ⟨φ, a₁, by rw [e1, did_runs], e2, e3.trans (by cases x <;> rfl), fun y hy => (e4 y hy).imp_left fun m => ?_⟩
    cases x <;> exact m
  | send f k _ =>
    intro s l τ h _ go
    simp only [State.settle, h, Option.elim] at go
    change Goes _ (@Sim.ahead G (Bad.of D) a f.step s n >>= _ : OverIdeal _) _ _ _ _ at go
    rw [ahead_eq, bind_map_left, goes_bind] at go
    obtain ⟨τ₁, τ₂, v, l₂, -, -, g₂⟩ := go
    obtain ⟨-, e, -⟩ := goes_pure.1 g₂
    let φ (no : ℕ) (i : Party G) (o : OutputShares) := if no = a.own.1 then o + zeroOn D a.transcript.task.committee i • v else o
    have q : (pushed D a.transcript.task.committee a.own.1 v s).runs = s.runs.map (repoint φ) :=
      List.map_congr_left fun b _ => by simp only [φ, repoint]; split_ifs <;> rfl
    simp only [q, List.getElem?_map, h, Option.map_some, Option.getD_some, Prod.mk.injEq] at e
    obtain ⟨⟨-, rfl⟩, -⟩ := e
    refine ⟨φ, _, rfl, ⟨_, rfl⟩, rfl, fun x hx => ?_⟩
    simp only [Run.send] at hx
    split_ifs at hx
    · exact (List.mem_cons.1 hx).symm.imp_right fun e => by rw [e]; exact ⟨rfl, rfl⟩
    · exact .inl hx
theorem Landed.after {a₀ : OnlineRun G} (h : Landed g p a₀ a₁) : a₁.party = a₀.party ∧ a₁.own = a₀.own ∧ a₁.transcript = a₀.transcript ∧ a₀.log <:+ a₁.log := by
  unfold Landed at h
  split at h
  · obtain ⟨m, rfl⟩ := h; exact ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩
  · subst h; exact ⟨rfl, rfl, rfl, List.suffix_rfl⟩
  · subst h; exact ⟨rfl, rfl, rfl, List.suffix_rfl⟩
/-- Run number c, which was a, is a₀ when the steps p begin. -/
theorem Shape.settle {a₀ : OnlineRun G} {s₀ : State G} (h : Shape g F cs s L op) (ha : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C)
    (runs : s₀.runs = s.runs.set c a₀) (tags : s₀.tags = s.tags) (side : s₀.fast = s.fast) (af : After C a a₀) (long : ¬ C.Short a₀.transcript)
    (bare : ¬ Loaded a) (land : ∀ φ a₁, Landed g p (repoint φ a₀) a₁ → Seated g F C a₁)
    (sp : C.Wave a₀.transcript ∨ (∀ (k : ℕ) y, s.runs[k]? = some y → k ≠ c → y.party = a.party → y.own.1 ≠ a.own.1) ∨ a.wait ≠ none)
    (go : Goes (box G g) (State.settle (Sim.hooksAt D) c p s₀ n) l τ ((r, s₁), n₁) l₁) : Shape g F cs s₁ L op ∧ Flows s s₁ := by
  have lone (pool) (e : p.head g = .done (some pool)) (k : ℕ) (y) (hy : s₀.runs[k]? = some y) (ne : k ≠ c) (q : y.party = a₀.party) : y.own.1 ≠ a₀.own.1 := by
    have S := land (fun _ _ o => o) { a₀ with result := some (some pool) } (by rw [Landed, e]; rfl)
    have nw : ¬ C.Wave a₀.transcript := fun w => by have := w.2; have : C.at a₀.transcript = 2 := (S.kept pool rfl).2.1; omega
    rw [runs, List.getElem?_set_ne ne.symm] at hy
    rw [af.party] at q
    rw [af.own]
    rcases sp with w | lone | wait
    · exact absurd w nw
    · exact lone k y hy ne q
    · exact fun e' => wait (((h.apart c k a y ha hy ne.symm q.symm e'.symm).2 C hC).1 fun w => nw (w.of_pre af.pre)).2.1
  obtain ⟨φ, a₁, e1, e2, e3, e4⟩ := settled p (runs ▸ set_get ha) lone go
  obtain ⟨h₂, f₂⟩ := h.push (s₁ := { s with runs := s.runs.map (repoint φ) }) φ rfl rfl rfl
  have get : (s.runs.map (repoint φ))[c]? = some (repoint φ a) := by rw [List.getElem?_map, ha]; rfl
  rw [runs, List.map_set, List.set_set] at e1
  obtain ⟨q1, q2, q3, q4⟩ := e2.after
  have af' : After C (repoint φ a) a₁ := ⟨q1.trans af.party, by rw [q2]; simp only [af.party, af.own], q3 ▸ af.pre, q3 ▸ af.wave, af.log.trans q4, fun q => absurd q bare⟩
  refine ⟨h₂.put_long get e1 af' hC (land φ a₁ e2) ?_ (q3 ▸ long) (fun x hx => (e4 x hx).imp (tags ▸ id) fun e => ⟨e.1.trans af.party, e.2.trans q3.symm⟩)
    (e3.trans side), f₂.trans (flows_set get e1 af' (by rw [e3, side]))⟩
  refine sp.imp (q3 ▸ id) (Or.imp (fun lone k y hy => ?_) fun w ts t => absurd t.1 w)
  rw [List.getElem?_map, Option.map_eq_some_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  exact lone k y hy
theorem head_none (q : PostCommit G Unit) : (∃ f, ∃ k : Broadcast G → (Party G → Vals) → PostCommit G Unit,
    ((fun _ => none) <$> q : PostCommit G (Option ReadyBatch)).head g = .send f fun r l => (fun _ => none) <$> k r l) ∨
    ((fun _ => none) <$> q : PostCommit G (Option ReadyBatch)).head g = .done none ∨ ((fun _ => none) <$> q : PostCommit G (Option ReadyBatch)).head g = .fail := by
  induction q with
  | done b => exact .inr (.inl rfl)
  | fail => exact .inr (.inr rfl)
  | send f k _ => exact .inl ⟨f, k, rfl⟩
  | ask x k ih => exact ih _
/-- Steps that give no batch keep a run plain. -/
theorem seated_plain {a₀ : OnlineRun G} {q : PostCommit G Unit} (under : C.Under a₀.transcript ∧ a₀.party ∈ C.t.parties ∪ C.t.receivers ∧ C.Tries a₀.transcript)
    (up : a₀.party ∉ F) (kind : ¬ C.t matches .batch .. ∨ 3 ≤ C.at a₀.transcript) (long : ¬ C.Short a₀.transcript) (wait : a₀.wait = none)
    (res : ∀ p, a₀.result ≠ some (some p)) (h : Landed g ((fun _ => none) <$> q) a₀ a₁) : Seated g F C a₁ := by
  have main (W R Lg) (hR : ∀ p, R ≠ some (some p)) (hW : ∀ k ∈ W, ∀ r l, ∃ q : PostCommit G Unit, k r l = (fun _ => none) <$> q) :
      Seated g F C { a₀ with wait := W, result := R, log := Lg } :=
    ⟨under, fun m => absurd m up, fun b lt => kind.elim (absurd b) fun ge => absurd lt ge.not_gt, fun _ => ⟨hR, hW⟩, fun p e => absurd e (hR p), fun sh => absurd sh long⟩
  unfold Landed at h
  rcases head_none (g := g) q with ⟨f, k, e⟩ | e | e <;> rw [e] at h
  · obtain ⟨m, rfl⟩ := h
    exact main _ _ _ res fun k' hk r l => by cases hk; exact ⟨_, rfl⟩
  · subst h; exact main _ _ _ nofun (wait ▸ nofun)
  · subst h; exact main _ _ _ res (wait ▸ nofun)
section
variable {t : Task G} {key : KeyInfo} {word own : Vals} {told : ℕ → Option (ℕ → Moulin.Fp)} {f : Outgoing G OutputShares}
  {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
theorem load_sends : ∃ f k, some <$> openMaskedKey t i key word told = .send f k := ⟨_, _, rfl⟩
theorem rest_sends : ∃ f k, some <$> (spreadRest t i (2816, 0) own 0 >>= loadEnd t key word told) = .send f k := ⟨_, _, rfl⟩
theorem load_next (h : some <$> openMaskedKey t i key word told = .send f k) (r : Broadcast G) (l : Party G → Vals) :
    k r l = .fail ∨ ∃ own, k r l = some <$> (spreadRest t i (2816, 0) own 0 >>= loadEnd t key word told) := by
  cases h
  show (((fitted t.parties t.f l).bind _).bind _).bind _ = _ ∨ ∃ own, (((fitted t.parties t.f l).bind _).bind _).bind _ = _
  unfold fitted
  cases fit G.point t.parties t.f l with
  | none => exact .inl rfl
  | some c => exact .inr ⟨c 0, rfl⟩
theorem rest_next (h : some <$> (spreadRest t i (2816, 0) own 0 >>= loadEnd t key word told) = .send f k) (r : Broadcast G) (l : Party G → Vals) :
    f.spread = false ∧ (k r l = .fail ∨ ∃ c, fit G.point t.parties t.f l = some c ∧ (k r l).head g = .done (some ⟨key, g (.a key.rho),
      fun m => (cut (2816, 0) (fun k => c (k % (t.f + 1)) (k / (t.f + 1))) m).1, fun τ => (told τ).map fun x => fun k =>
        (word (1536 * τ + k)).2 + Common.image (g (.a key.rho)) (rounded t x 0) k⟩)) := by
  cases h
  refine ⟨rfl, ?_⟩
  show (((fitted t.parties t.f l).bind _).bind _).bind _ = _ ∨ ∃ c, _ ∧ PartySteps.head g ((((fitted t.parties t.f l).bind _).bind _).bind _) = _
  unfold fitted
  cases fit G.point t.parties t.f l with
  | none => exact .inl rfl
  | some c => exact .inr ⟨c, rfl, rfl⟩
end
/-- A run of a batch before it is ready. -/
theorem seated_load {a₀ : OnlineRun G} (under : C.Under a₀.transcript ∧ a₀.party ∈ C.t.parties ∪ C.t.receivers) (up : a₀.party ∉ F)
    (batch : C.t matches .batch ..) (lt : C.at a₀.transcript < 3)
    (load : ∀ k ∈ a₀.wait, ∃ f m, a₀.log.head? = some (f, m) ∧
      (C.at a₀.transcript = 0 ∧ some <$> openMaskedKey C.t a₀.party (keyOf C.t) (C.base.reply 4).word C.told = .send f k ∨ C.at a₀.transcript = 1 ∧
        ∃ own, some <$> (spreadRest C.t a₀.party (2816, 0) own 0 >>= loadEnd C.t (keyOf C.t) (C.base.reply 4).word C.told) = .send f k))
    (kept : ∀ p, a₀.result = some (some p) → a₀.wait = none ∧ C.at a₀.transcript = 2 ∧ p.key = keyOf C.t ∧ p.A = (poolAt g C a₀.transcript).A ∧
      p.maskedKey = (poolAt g C a₀.transcript).maskedKey ∧ ∀ τ, p.image τ = none ∨ p.image τ = (poolAt g C a₀.transcript).image τ) : Seated g F C a₀ :=
  ⟨⟨under.1, under.2, fun w => absurd w.2 lt.not_ge⟩, fun m => absurd m up, fun _ _ => load, fun q => q.elim (absurd batch) (absurd · lt.not_ge), kept,
    fun sh => absurd sh.1.2 lt.not_ge⟩
theorem Shape.enter {e : Entry G} (h : Shape g F cs s L op) (hC : cs[e.runNo]? = some C) (under : C.Under e.transcript ∧ C.at e.transcript = 0)
    (told : e.revealed = C.told) (seat : e.party ∈ C.t.parties ∪ C.t.receivers ∧ e.party ∉ F) (new : ∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo)
    (word : C.t matches .batch .. → (e.transcript.reply 4).word = (C.base.reply 4).word)
    (go : Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt D) e s n) l τ ((r, s₁), n₁) l₁) : Shape g F cs s₁ L op ∧
      (∀ a ∈ s.runs, ∃ b ∈ s₁.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ a.transcript.Pre b.transcript ∧ a.log <:+ b.log) ∧
      (∀ b ∈ s₁.runs, (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ b.party = e.party ∧ b.own.1 = e.runNo) ∧ s.fast.marks <:+ s₁.fast.marks ∧
      ∀ a ∈ s.runs, Loaded a → ∃ b ∈ s₁.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ Loaded b := by
  have at' : @State.enter (Bad.of F) G _ _ (Sim.hooksAt D) e s n = State.settle (Sim.hooksAt D) s.runs.length e.flow (s.add (e.run s 0)) n := by
    let _ := Bad.of F
    rw [enter_eq]
    obtain ⟨i, ⟨t, past⟩, no, of, told, out⟩ := e
    cases t <;> rfl
  rw [at'] at go
  have nw : ¬ C.Wave e.transcript := fun w => by have := w.2; omega
  have tr : C.Tries e.transcript := fun w => absurd w nw
  have S : Seated g F C (e.run s 0) := ⟨⟨under.1, seat.1, tr⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => nofun, fun _ => ⟨nofun, nofun⟩, nofun, fun sh => absurd sh.1 nw⟩
  have h₀ := h.add (s₁ := s.add (e.run s 0)) rfl hC S rfl (fun a ha => ⟨fun q q' => absurd q' (new a ha q), fun q q' => absurd q'.symm (new a ha q.symm)⟩) rfl rfl
  rw [show opening cs (e.run s 0) = none from by simp only [opening, Entry.run, hC, Option.bind_some]; exact if_neg nw, Option.toList_none, List.append_nil] at h₀
  have get := add_get s (e.run s 0)
  refine (fun hf : Shape g F cs s₁ L op ∧ Flows (s.add (e.run s 0)) s₁ => ?_) <| h₀.settle (a₀ := e.run s 0) get hC (set_same get).symm rfl rfl
    ⟨rfl, rfl, .refl _, id, List.suffix_rfl, id⟩ (fun sh => nw sh.1) nofun (fun φ a₁ ld => ?_) (.inr (.inl fun k y hy ne q => ?_)) go
  · obtain ⟨h₁, fl⟩ := hf
    refine ⟨h₁, fun a ha => fl.stay a (List.mem_append_left _ ha), fun b hb => ?_, fl.marks, fun a ha => fl.ready a (List.mem_append_left _ ha)⟩
    obtain ⟨a, ha, q, q'⟩ := fl.among b hb
    rcases List.mem_append.1 ha with m | m
    · exact .inl ⟨a, m, q, q'⟩
    · rw [List.mem_singleton.1 m] at q q'; exact .inr ⟨q.symm, q'.symm⟩
  · have task := under.1.t
    by_cases batch : C.t matches .batch ..
    · have fl : e.flow = some <$> openMaskedKey C.t e.party (keyOf C.t) (C.base.reply 4).word C.told := by
        rw [← word batch, ← told, ← task]
        rw [← task] at batch
        unfold Entry.flow
        generalize e.transcript.task = t at batch
        cases t <;> first | rfl | cases batch
      obtain ⟨f, k, q⟩ := load_sends (t := C.t) (i := e.party) (key := keyOf C.t) (word := (C.base.reply 4).word) (told := C.told)
      rw [Landed, fl, q] at ld
      obtain ⟨m, rfl⟩ := ld
      exact seated_load ⟨under.1, seat.1⟩ seat.2 batch (under.2.trans_lt (by decide)) (fun k' hk => by cases hk; exact ⟨f, m, rfl, .inl ⟨under.2, q⟩⟩) nofun
    · obtain ⟨q, fl⟩ : ∃ q : PostCommit G Unit, e.flow = (fun _ => none) <$> q := by
        rw [← task] at batch
        unfold Entry.flow
        generalize e.transcript.task = t at batch
        cases t <;> first | exact ⟨_, rfl⟩ | exact absurd rfl batch
      exact seated_plain (a₀ := repoint φ (e.run s 0)) ⟨under.1, seat.1, tr⟩ seat.2 (.inl batch) (fun sh => nw sh.1) rfl nofun (fl ▸ ld)
  · refine new y ?_ q
    have lt := (List.getElem?_eq_some_iff.1 hy).1
    simp only [State.add, List.length_append, List.length_singleton] at lt hy
    exact List.mem_of_getElem? (List.getElem?_append_left (show k < s.runs.length by omega) ▸ hy)
/-- What holds of a run that waits, once it has taken a reply. -/
theorem Seated.took (S : Seated g F C a) (wait : a.wait ≠ none) (r : Broadcast G) : a.party ∉ F ∧ After C a (a.took r) ∧ ¬ C.Short (a.took r).transcript ∧
    (∀ p, a.result ≠ some (some p)) ∧ C.Under (a.took r).transcript ∧ C.Tries (a.took r).transcript ∧ C.at (a.took r).transcript = C.at a.transcript + 1 := by
  have p := a.transcript.pre_cons r
  have nx : C.at (a.took r).transcript = C.at a.transcript + 1 := S.under.1.at_cons r
  have wave (w : C.Wave (a.took r).transcript) : C.Wave a.transcript := by
    refine ⟨w.1, not_lt.1 fun lt => ?_⟩
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 wait
    obtain ⟨f, m, -, q⟩ := S.load w.1 lt k hk
    have := w.2
    rcases q with ⟨q, -⟩ | ⟨q, -⟩ <;> omega
  exact ⟨fun m => wait (S.gone m).1, ⟨rfl, rfl, p, wave, List.suffix_rfl, id⟩, fun sh => wait (S.short (short_back sh p (wave sh.1))).1,
    fun q e => wait (S.kept q e).1, S.under.1.cons r, fun w => Crowd.ts_pre p (wave w).2 ▸ S.under.2.2 (wave w), nx⟩
theorem Shape.next {r' : Broadcast G} {q : Private G} (h : Shape g F cs s L op)
    (go : Goes (box G g) (@State.answer (Bad.of F) G _ _ (Sim.hooksAt D) (.next c r' q) s n) l τ ((r, s₁), n₁) l₁) : Shape g F cs s₁ L op ∧ Flows s s₁ := by
  rw [@answer_next (Bad.of F)] at go
  rcases ha : s.runs[c]? with _ | a <;> simp only [ha] at go
  · cases (goes_pure.1 go).2.1; exact ⟨h, .of_eq rfl List.suffix_rfl⟩
  obtain ⟨C, hC, S⟩ := h.runs a (List.mem_of_getElem? ha)
  rcases hq : @Run.take (Bad.of F) G _ _ _ _ _ a s.tags (fun _ => False) r' q with _ | y | p <;> simp only [hq] at go
  · cases (goes_pure.1 go).2.1; exact ⟨h, .of_eq rfl List.suffix_rfl⟩
  · cases (goes_pure.1 go).2.1
    have wait : a.wait ≠ none := fun e => by simp [Run.take, e] at hq
    obtain ⟨up, af, long, res, un, tr, nx⟩ := S.took wait r'
    exact ⟨h.put_long ha rfl af hC ⟨⟨un, S.under.2.1, tr⟩, fun m => absurd m up, fun _ _ => nofun, fun _ => ⟨res, nofun⟩, fun p e => absurd e (res p),
      fun sh => absurd sh long⟩ (.inr (.inr fun ts t => absurd t.1 wait)) long (fun _ => .inl) rfl, flows_set ha rfl af List.suffix_rfl⟩
  obtain ⟨k, f, m, hk, hd, -, rfl⟩ := (@take_inr (Bad.of F) G ..).1 hq
  have wait : a.wait ≠ none := hk ▸ nofun
  obtain ⟨up, af, long, res, un, tr, nx⟩ := S.took wait r'
  refine h.settle (a₀ := a.took r') (s₀ := s.put c (a.took r')) ha hC rfl rfl rfl af long (fun ⟨p, e⟩ => res p e) (fun φ a₁ ld => ?_) (.inr (.inr wait)) go
  by_cases kind : ¬ C.t matches .batch .. ∨ 3 ≤ C.at a.transcript
  · obtain ⟨q, e⟩ := (S.plain kind).2 k hk r' (if f.spread then q.received false else r'.list)
    exact seated_plain (a₀ := repoint φ (a.took r')) ⟨un, S.under.2.1, tr⟩ up (kind.imp_right fun ge => ge.trans (nx ▸ Nat.le_succ _)) long rfl res (e ▸ ld)
  obtain ⟨batch, lt⟩ := not_or.1 kind
  rw [not_not] at batch
  obtain ⟨f', m', hd', cas⟩ := S.load batch (not_le.1 lt) k hk
  cases hd.symm.trans hd'
  have fail (lt : C.at (a.took r').transcript < 3) : Seated g F C (repoint φ (a.took r')) :=
    seated_load ⟨un, S.under.2.1⟩ up batch lt nofun fun p e => absurd e (res p)
  rcases cas with ⟨at0, e⟩ | ⟨at1, own, e⟩
  · rcases load_next e r' (if f.spread then q.received false else r'.list) with e' | ⟨own, e'⟩ <;> rw [Landed, e'] at ld
    · exact ld ▸ fail (by omega)
    · obtain ⟨f₁, k₁, e₁⟩ := rest_sends (t := C.t) (i := a.party) (key := keyOf C.t) (word := (C.base.reply 4).word) (told := C.told) (own := own)
      rw [e₁] at ld
      obtain ⟨m₁, rfl⟩ := ld
      exact seated_load ⟨un, S.under.2.1⟩ up batch (nx.trans_lt (by omega)) (fun k' hk => by cases hk; exact ⟨f₁, m₁, rfl, .inr ⟨nx.trans (by omega), own, e₁⟩⟩)
        fun p e => absurd e (res p)
  · obtain ⟨sp, e'⟩ := rest_next (g := g) e r' r'.list
    rw [sp, if_neg Bool.false_ne_true] at ld
    rcases e' with e' | ⟨x, hx, e'⟩ <;> rw [Landed, e'] at ld
    · exact ld ▸ fail (by omega)
    · subst ld
      refine seated_load ⟨un, S.under.2.1⟩ up batch (nx.trans_lt (by omega)) nofun fun p e => ?_
      cases e
      have rp : C.rep (a.took r').transcript 2 = r' := by have := S.under.1.rep_cons r'; rwa [at1] at this
      refine ⟨rfl, nx.trans (by omega), rfl, rfl, ?_, fun _ => .inr rfl⟩
      show _ = fun k => (diffAt C (a.took r').transcript k).1
      rw [diffAt, rp, hx]; rfl
end MoulinHelped.Adaptive.More
