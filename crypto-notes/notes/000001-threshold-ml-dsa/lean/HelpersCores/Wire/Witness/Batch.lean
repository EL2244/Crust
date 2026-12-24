import HelpersCores.Wire.Proof.Walks
import HelpersCores.Witness.Run
/-! # A run on messages: the parties, the tools, and a batch -/
noncomputable section
namespace HelpersCores.Wire.Witness
open Classical Finset Function Common Common.KeyOnly Common.Channels
open NunatakCores (Profile Parties Item Vault Core Draw newNonce newCore)
open NunatakCores.Plain (Seen Scene Known Arc Ask keeper truly arcOf shift onItems direct_arc vault)
open NunatakCores.Plain.Witness (crew line nine one first items all_honest one_names one_new one_carries one_plan pass_ready keeper_eq)
open HelpersCores.Witness (design K260 card_K260 basis260 bit Fresh Running Early Ready step_move step_same lift_ask)

theorem units : Nonempty (Fin 25 ↪ K260ˣ) := Function.Embedding.nonempty_of_card_le (by
  rw [Fintype.card_units, card_K260, Fintype.card_fin]
  exact Nat.le_sub_one_of_lt (lt_of_lt_of_le (show 25 < 2 ^ 5 by decide) (Nat.pow_le_pow_right Nat.two_pos (by omega))))
def enter (W : High) (n : Fin (24 * 260)) : K260 := if bit W n = 1 then 1 else 0
def place : (Fin (24 * 260) → K260) →ₗ[K260] Fin 24 → K260 := .pi fun e => ∑ c : Fin 260, basis260 c • LinearMap.proj (finProdFinEquiv (e, c))
theorem place_enter (W : High) (e : Fin 24) : place (enter W) e = basis260.equivFun.symm fun c => bit W (260 * e + c) := by
  simp only [place, enter, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Module.Basis.equivFun_symm_apply,
    finProdFinEquiv_apply_val, smul_eq_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [add_comm]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (bit W (260 * e + c)) with z | z <;> simp [z]
/-- 25 helpers, of which the first eight are corrupt, beside 25 holders. The wires hold single bits of `W`. -/
def cast (p : Profile) (f T : ℕ) (bad named : Finset (Fin 25)) : Cast p ⟨25, f, T, Unit, fun _ => univ.filter (·.val < T), bad, fun _ => 0⟩ design where
  M := 25
  h := 8
  pt a := a.val + 1
  pt' a := (units.some a : K260)
  holder j := j.val + 1
  bad := univ.filter (·.val < 8)
  plus := univ.filter (·.val < 8)
  named := named
  R _ _ := univ.filter (·.val < 9)
  panel _ := univ.filter (·.val < 17)
  m := 24 * 260
  enter := enter
  place := place
theorem pts : Injective (fun a : Fin 25 => (a.val + 1 : Fq)) ∧ ∀ a : Fin 25, (a.val + 1 : Fq) ≠ 0 := ⟨by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 20000 in
theorem cast_ok (p f T bad named) (h : bad ⊆ named ∧ #named + 1 = T) : (cast p f T bad named).Ok where
  points := ⟨pts.1, Units.val_injective.comp units.some.injective, pts.1, fun a => ⟨pts.2 a, (units.some a).ne_zero⟩, pts.2⟩
  helpers := ⟨Subset.refl _, by dsimp only [cast]; decide, fun _ _ => by dsimp only [cast]; decide, fun _ => by dsimp only [cast]; decide⟩
  holders := h
  wires W := funext (place_enter W)
/-- **These parties meet the premise:** 17 of 25 holders, 16 of them corrupt, beside eight corrupt helpers of 25. -/
theorem text_ok (p : Profile) : (cast p 16 17 (univ.filter fun j => 0 < j.val ∧ j.val < 17) (univ.filter fun j => 0 < j.val ∧ j.val < 17)).Ok :=
  cast_ok _ _ _ _ _ ⟨Subset.refl _, by decide⟩
abbrev all : Cast line crew design := cast line 8 9 _ (univ.filter fun j => 0 < j.val ∧ j.val < 9)
theorem all_ok : all.Ok := cast_ok _ _ _ _ _ ⟨by decide, by decide⟩

variable {α β : Type} {Q : ℕ} {g : Bytes → Out} {key : Key} {κ : Keys crew design 1}
abbrev Rows := Fin 1 × Row all → Option all.U
abbrev Tables := (Fin 1 × Row all → Option (Fin 25 → all.U)) × (Fin 1 × Label all → (Fin 25 × Fin 25 → Option all.U) × (Fin 25 → Option all.U))
/-- The real layer under the lock keys `κ`. -/
abbrev layer (κ : Keys crew design 1) := Common.under ((shape all 1).ground Pads.real) ((shape all 1).code κ)
def Zero (T : Tables) : Prop := ∀ r ω, T.1 r = some ω → ω = 0
theorem stream_zero {T : Tables} (h : Zero T) (r) : ∃ T', Zero T' ∧ (0, T') ∈ (lawWith ((shape all 1).ground Pads.real) (Shape.stream r) T).support := by
  rw [Shape.stream, lawWith_call, Shape.ground]
  cases e : T.1 r with
  | some ω => exact ⟨T, h, by rw [ro_some _ e, h r ω e, PMF.pure_map]; exact (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | none =>
    rw [ro_none _ e, PMF.map_comp]
    refine ⟨_, fun r' ω z => ?_, (PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩⟩
    by_cases w : r' = r
    · subst w; simpa using z.symm
    · exact h r' ω (by simpa [w] using z)
theorem send_zero {T : Tables} (h : Zero T) (R j l x c) : ∃ o T', Zero T' ∧ (o, R, T') ∈ (layer κ (.send j l x c) (R, T)).support := by
  have gather (L) {T : Tables} (h : Zero T) : ∃ v T', Zero T' ∧ (v, T') ∈ (lawWith ((shape all 1).ground Pads.real) ((shape all 1).gather j L) T).support := by
    induction L generalizing T with
    | nil => exact ⟨0, T, h, mem_lawWith_pure.2 rfl⟩
    | cons y L ih =>
      obtain ⟨T₁, h₁, a⟩ := stream_zero h y.1
      obtain ⟨v, T₂, h₂, b⟩ := ih h₁
      exact ⟨_, T₂, h₂, mem_lawWith_seq.2 ⟨_, a, mem_lawWith_seq.2 ⟨_, b, mem_lawWith_pure.2 rfl⟩⟩⟩
  have pad (y) (T : Tables) : ∃ o c, (o, T.1, c) ∈ (lawWith ((shape all 1).ground Pads.real) (Shape.pad l y) T).support := by
    rw [Shape.pad, lawWith_call, Shape.ground]
    obtain ⟨z, hz⟩ := (family (fun l => Pads.real ((shape all 1).members l)) (l, y) T.2).support_nonempty
    exact ⟨_, _, (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩⟩
  obtain ⟨v, T₁, h₁, a⟩ := gather _ h
  obtain ⟨_, c, b⟩ := pad (.fix j (x κ + v)) T₁
  obtain ⟨o, c', d⟩ := pad (.reveal j) (T₁.1, c)
  exact ⟨o, (T₁.1, c'), h₁, (PMF.mem_support_map_iff ..).2 ⟨((o, R), _), mem_lawWith_seq.2 ⟨_, a, mem_lawWith_seq.2 ⟨_, b, by
    rw [lawWith_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, d, rfl⟩⟩⟩, rfl⟩⟩
theorem read_zero {T : Tables} (h : Zero T) (r) {γ : Type} (f : (Fin 25 → all.U) → γ) : ∃ T', Zero T' ∧
    (f 0, T') ∈ (lawWith ((shape all 1).ground Pads.real) (f <$> Shape.stream r) T).support :=
  let ⟨T', a, b⟩ := stream_zero h r; ⟨T', a, by rw [lawWith_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, b, rfl⟩⟩

variable (g key κ) in
/-- Some run of code from tables of zeros, which stay zeros, ends in `Φ`. -/
def Does (Φ : α → Below line crew design → Rows → Prop) (x : Wired all 1 α) (u : Below line crew design) (R : Rows) : Prop :=
  ∀ T, Zero T → ∃ r ∈ (lawWith (both (batch nine g key) (layer κ)) x (u, R, T)).support, Zero r.2.2.2 ∧ Φ r.1 r.2.1 r.2.2.1
theorem Does.seq {Ψ : β → _ → Rows → Prop} {x : Wired all 1 α} {f : α → Wired all 1 β} {u R} (h : Does g key κ (fun a u R => Does g key κ Ψ (f a) u R) x u R) :
    Does g key κ Ψ (x >>= f) u R := fun T z => let ⟨b, hb, z', e⟩ := h T z; let ⟨r, hr, w⟩ := e _ z'; ⟨r, mem_lawWith_seq.2 ⟨b, hb, hr⟩, w⟩
theorem Does.pure {Φ : α → _ → Rows → Prop} {a u R} (h : Φ a u R) : Does g key κ Φ (pure a) u R := fun _ z => ⟨_, mem_lawWith_pure.2 rfl, z, h⟩
theorem Does.mono {Φ Ψ : α → _ → Rows → Prop} {x u R} (h : Does g key κ Φ x u R) (i : ∀ a u R, Φ a u R → Ψ a u R) : Does g key κ Ψ x u R :=
  fun T z => let ⟨r, hr, a, b⟩ := h T z; ⟨r, hr, a, i _ _ _ b⟩
theorem Does.map {Ψ : β → _ → Rows → Prop} {x : Wired all 1 α} {f : α → β} {u R} (h : Does g key κ (fun a u R => Ψ (f a) u R) x u R) : Does g key κ Ψ (f <$> x) u R :=
  Does.seq (h.mono fun _ _ _ => Does.pure)
theorem Does.book {Φ : α → _ → Rows → Prop} {x : Code line crew design α} {u R z} (hz : z ∈ (lawWith (batch nine g key) x u).support) (h : Φ z.1 z.2 R) :
    Does g key κ Φ (onBatch x) u R := fun T zt => by
  refine ⟨(z.1, z.2, R, T), ?_, zt, h⟩
  clear h
  induction x generalizing u with
  | ret a => rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw l f ih => obtain ⟨b, hb, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b hz⟩
  | ask y f ih =>
    obtain ⟨b, hb, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    exact (PMF.mem_support_bind_iff ..).2 ⟨(b.1, b.2, R, T), (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩, ih b.1 hz⟩
theorem Does.layer {y : Step all 1} {Φ : y.Reply → _ → Rows → Prop} {u R} (h : ∀ T, Zero T → ∃ o R' T', Zero T' ∧ (o, R', T') ∈ (layer κ y (R, T)).support ∧ Φ o u R') :
    Does g key κ Φ (onLayer y) u R := fun T z => let ⟨o, R', T', a, b, c⟩ := h T z
  ⟨(o, u, R', T'), by rw [onLayer, lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, b, rfl⟩, a, c⟩
theorem does_act {z B D u R} (y : Wire.Act all) : Does g key κ (fun o u' R' => u' = u ∧ (∀ r, R' (0, r) = if y = .row r then
    some ((R (0, r)).getD (rowIn nine key.pub z B D r fun i => κ (0, i))) else R (0, r)) ∧ ∀ r j T, y = .part r j T → o = 0) (y.run nine key.pub z B D 0) u R := by
  cases y with
  | send j l =>
    refine Does.layer (y := .send j (0, l) _ _) fun T z => ?_
    obtain ⟨o, T', a, b⟩ := send_zero (κ := κ) z R j (0, l) _ _
    exact ⟨o, R, T', a, b, rfl, by simp, nofun⟩
  | part r j c =>
    refine Does.layer (y := .part (0, r) j c) fun T z => ?_
    obtain ⟨T', a, b⟩ := read_zero z (0, r) fun ω => ((shape all 1).own (0, r) ω j, R)
    exact ⟨(shape all 1).own (0, r) 0 j, R, T', a, (PMF.mem_support_map_iff ..).2 ⟨_, b, rfl⟩, rfl, by simp, fun _ _ _ _ => by simp [Shape.own]⟩
  | row r =>
    refine Does.layer (y := .row (0, r) _) fun T zt => ?_
    cases e : R (0, r) with
    | some v => exact ⟨v, R, T, zt, (PMF.mem_support_map_iff ..).2 ⟨((v, R), T), by simp only [Shape.code, e]; exact mem_lawWith_pure.2 rfl, rfl⟩, rfl,
        fun r' => by split_ifs with w; exacts [by cases w; simp [e], rfl], nofun⟩
    | none =>
      obtain ⟨T', a, b⟩ := read_zero zt (0, r) fun ω => ((rowIn nine key.pub z B D r fun i => κ (0, i)) - (shape all 1).total (0, r) ω,
        update R (0, r) (some ((rowIn nine key.pub z B D r fun i => κ (0, i)) - (shape all 1).total (0, r) ω)))
      refine ⟨_, _, T', a, (PMF.mem_support_map_iff ..).2 ⟨((_, update R (0, r) (some ((rowIn nine key.pub z B D r fun i => κ (0, i)) - (shape all 1).total (0, r) 0))), T'),
        by simp only [Shape.code, e, Option.elim_none]; convert b, rfl⟩, rfl, fun r' => ?_, nofun⟩
      by_cases w : r = r'; exacts [by subst w; simp [e, Shape.total], by simp [w, Ne.symm w]]
/-- A row shows its input, a part is zero, and rows that have shown stay. -/
theorem does_all {z B D u R} (l : List (Wire.Act all)) : Does g key κ (fun o u' R' => u' = u ∧ (∀ r, R' (0, r) = if .row r ∈ l then
    some ((R (0, r)).getD (rowIn nine key.pub z B D r fun i => κ (0, i))) else R (0, r)) ∧ ∀ r j T, l = [.part r j T] → o = [0]) (runAll nine key.pub z B D 0 l) u R := by
  induction l generalizing R with
  | nil => exact .pure ⟨rfl, by simp, nofun⟩
  | cons y l ih =>
    refine .seq ((does_act y).mono ?_)
    rintro o _ R₁ ⟨rfl, a, b⟩
    refine .seq fun T z => ?_
    obtain ⟨m, hm, z', e⟩ := ih (R := R₁) T z
    refine ⟨m, hm, z', .pure ⟨e.1, fun r => by rw [e.2.1, a]; by_cases w : y = .row r <;> simp [w, eq_comm], ?_⟩⟩
    rintro _ _ _ ⟨⟩
    rw [mem_lawWith_pure.1 hm, b _ _ _ rfl]

abbrev Playing := Prog (Wire.Move all) Wire.Move.Reply
def does (x : Wire.Move all) : Playing x.Reply := call x
def move (x : HelpersCores.Move line crew) : Playing (Option (x.Shows design)) := (·.1.join) <$> does (.call (.move 0 x))
variable (Q g key κ) in
/-- One key, beside the batch and the real layer. -/
def host (x : Wire.Move all) (s : (Book line crew × Desk all) × Below line crew design × Rows × Tables) : 
    PMF (x.Reply × (Book line crew × Desk all) × Below line crew design × Rows × Tables) :=
  (lawWith (both (batch nine g key) (layer κ)) (step nine g Q key.pub (secrets nine key s.2.1) 0 x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
variable (Q g key κ) in
/-- Some run, in which all streams are zero, ends in `Φ`. -/
def Can (Φ : α → Book line crew → Desk all → Below line crew design → Rows → Prop) (A : Playing α) (B : Book line crew) (D : Desk all) (u : Below line crew design) (R : Rows) : Prop :=
  ∀ T, Zero T → ∃ r ∈ (lawWith (host Q g key κ) A ((B, D), u, R, T)).support, Zero r.2.2.2.2 ∧ Φ r.1 r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2.1
variable {Φ : α → Book line crew → Desk all → Below line crew design → Rows → Prop} {B : Book line crew} {D : Desk all} {u : Below line crew design} {R : Rows}
  {c : Cells crew design} {s : Seen line} {V : Vault line} {M : Set (Item line)}
theorem Can.pure {a : α} (h : Φ a B D u R) : Can Q g key κ Φ (pure a) B D u R := fun _ z => ⟨_, mem_lawWith_pure.2 rfl, z, h⟩
theorem Can.seq {Ψ : β → _ → _ → _ → Rows → Prop} {A : Playing α} {k : α → Playing β} (h : Can Q g key κ (fun o B D u R => Can Q g key κ Ψ (k o) B D u R) A B D u R) :
    Can Q g key κ Ψ (A >>= k) B D u R := fun T z => let ⟨b, hb, z', e⟩ := h T z; let ⟨r, hr, w⟩ := e _ z'; ⟨r, mem_lawWith_seq.2 ⟨b, hb, hr⟩, w⟩
theorem Can.mono {Ψ : α → _ → _ → _ → Rows → Prop} {A : Playing α} (h : Can Q g key κ Φ A B D u R) (i : ∀ a B D u R, Φ a B D u R → Ψ a B D u R) :
    Can Q g key κ Ψ A B D u R := fun T z => let ⟨r, hr, a, b⟩ := h T z; ⟨r, hr, a, i _ _ _ _ _ b⟩
theorem Can.step {x : Wire.Move all} {k : x.Reply → Playing α}
    (h : Does g key κ (fun o u R => Can Q g key κ Φ (k o.1) o.2.1 o.2.2 u R) (step nine g Q key.pub (secrets nine key u) 0 x (B, D)) u R) :
    Can Q g key κ Φ (does x >>= k) B D u R := Can.seq fun T z => let ⟨r, hr, a, b⟩ := h T z
  ⟨(r.1.1, r.1.2, r.2), by rw [does, lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩, a, b⟩
theorem no_rows {n y} (r) : Wire.Act.row r ∉ messages key.pub B D n y := by
  have use {γ : Type} {o : Option γ} {f : γ → List (Wire.Act all)} (h : ∀ a, Wire.Act.row r ∉ f a) : Wire.Act.row r ∉ o.elim [] f := by cases o <;> simp [h]
  unfold messages
  split <;> (try split_ifs) <;> first | exact List.not_mem_nil | exact use fun _ => use fun _ => by simp | exact use fun _ => by simp
variable (Q g key) in
def after (x : HelpersCores.Move line crew) (B : Book line crew) (D : Desk all) : Code line crew design (Book line crew × Desk all) :=
  match x with | .bits i .. | .third i _ => opens nine g Q key.pub B D 0 i | _ => pure (B, D)
/-- A move that the book takes, with the calls `opens` after steps 2 and 3. -/
theorem Can.takes {x : HelpersCores.Move line crew} {k : Option (x.Shows design) → Playing α} (kept : ¬ Replaced (L := design) (.move 0 x))
    (gate : ∀ j, x = .take j → ∀ a ∉ all.bad, (0, a) ∈ D.handed) {z} (hz : z ∈ (lawWith (batch nine g key) (Book.step nine g Q key.pub (.move 0 x) B) u).support)
    (ne : z.1.1 ≠ none) {z'} (hz' : z' ∈ (lawWith (batch nine g key) (after Q g key x z.1.2 D) z.2).support)
    (h : Can Q g key κ Φ (k z.1.1) z'.1.1 z'.1.2 z'.2 R) : Can Q g key κ Φ (move x >>= k) B D u R := by
  rw [move, bind_map_left]
  refine .step ?_
  simp only [Wire.step, if_neg kept]
  refine .seq (.book (z := z) (by rwa [if_pos (by cases x <;> first | trivial | exact gate _ rfl)]) ?_)
  rw [if_neg ne]
  refine .seq (.book (z := z') (by cases x <;> exact hz') (.map ((does_all _).mono ?_)))
  rintro _ _ R' ⟨rfl, e, -⟩
  rwa [show R' = R from funext fun ⟨i, r⟩ => by rw [Subsingleton.elim i 0, e, if_neg (no_rows r)]]
theorem Can.quiet {x : HelpersCores.Move line crew} {k : Option (x.Shows design) → Playing α} {o B'} (e : Book.step nine g Q key.pub (.move 0 x) B = Pure.pure (some o, B'))
    (h : Can Q g key κ Φ (k (some o)) B' D u R) (kept : ¬ Replaced (L := design) (.move 0 x) := by exact id)
    (gate : ∀ j, x = .take j → ∀ a ∉ all.bad, (0, a) ∈ D.handed := by nofun)
    (plain : after Q g key x B' D = Pure.pure (B', D) := by rfl) :
    Can Q g key κ Φ (move x >>= k) B D u R :=
  .takes kept gate (z := ((some o, B'), u)) (e ▸ mem_lawWith_pure.2 rfl) nofun (z' := ((B', D), u)) (by rw [plain]; exact mem_lawWith_pure.2 rfl) h
theorem mem_old {y : Ask line} {f : y.Reply → β} (hy : ∀ a, y ≠ .release a) {z} (hz : z ∈ (truly nine g key y s V).support) :
    (f (some z.1), c, s.note y z.1, z.2) ∈ (lawWith (batch nine g key) (f <$> need (L := design) (.old y)) (c, s, V)).support := by
  rw [lawWith_map, need, lawWith_call, batch, keeper_eq hy, PMF.map_comp, PMF.map_comp]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
theorem Can.asks {x : NunatakCores.Plain.Act line crew} {k : Option x.Shows → Playing α} {y : Ask line} {f : y.Reply → Option x.Shows × Book line crew}
    (e : Book.step (L := design) nine g Q key.pub (.move 0 (.same x)) B = f <$> need (.old y)) (hy : ∀ a, y ≠ .release a) {z} (hz : z ∈ (truly nine g key y s V).support)
    (h : Can Q g key κ Φ (k (f (some z.1)).1) (f (some z.1)).2 D (c, s.note y z.1, z.2) R) (ne : (f (some z.1)).1 ≠ none := by nofun) :
    Can Q g key κ Φ (move (.same x) >>= k) B D (c, s, V) R :=
  .takes id nofun (e ▸ mem_old hy hz) ne (mem_lawWith_pure.2 rfl) h
end HelpersCores.Wire.Witness
