import Block.Signer.Proof.Late.Redraw
/-! # A state of the first simulator, and the states of the second that it stands for -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable [S : Setting]
attribute [local irreducible] ranked moved firstPassing pick digest

abbrev Spot := Name × Slot
theorem lookup_map {β γ : Type} (l : List (Name × β)) (f : Name → β → γ) (no : Name) :
    (l.map fun b => (b.1, f b.1 b.2)).lookup no = (l.lookup no).map (f no) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨k, v⟩ := b
    by_cases e : no = k <;> simp_all [List.lookup_cons, beq_eq_false_iff_ne.2]
theorem attempt_set (σ : State) (no no' : Name) (j j' : Slot) (τ : Attempt) :
    (σ.setAttempt no j τ).attempt no' j' = (σ.attempt no' j').map fun x => if (no', j') = (no, j) then τ else x := by
  have e : (σ.setAttempt no j τ).blocks = σ.blocks.map fun b => (b.1, if b.1 = no then update b.2 j τ else b.2) :=
    List.map_congr_left fun b _ => by split_ifs with c; exacts [c ▸ rfl, rfl]
  rw [State.attempt, e, lookup_map σ.blocks fun n x => if n = no then update x j τ else x, State.attempt, Option.map_map, Option.map_map]
  refine congrArg (Option.map · _) (funext fun x => ?_)
  by_cases e : no' = no <;> by_cases e' : j' = j <;> simp [e, e']

/-! ## Responses that will not show are dropped -/
def blank (V : Verdicts) (a : Spot) (τ : Attempt) : Attempt := if (V a).2 then τ else { τ with y := 0 }
def zero (V : Verdicts) (σ : State) : State := { σ with blocks := σ.blocks.map fun b => (b.1, fun k => blank V (b.1, k) (b.2 k)) }
variable {V : Verdicts} {σ : State} {no : Name} {k : Slot} {τ : Attempt}
theorem zero_attempt : (zero V σ).attempt no k = (σ.attempt no k).map (blank V (no, k)) := by
  rw [State.attempt, show (zero V σ).blocks.lookup no = _ from lookup_map σ.blocks (fun n x k => blank V (n, k) (x k)) no, State.attempt,
    Option.map_map, Option.map_map]; rfl
theorem zero_set (x) : zero (update V (no, k) x) (σ.setAttempt no k τ) =
    (zero V σ).setAttempt no k (blank (update V (no, k) x) (no, k) τ) := by
  simp only [zero, State.setAttempt, List.map_map]; congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [comp]
  split_ifs with e
  · refine Prod.ext rfl (funext fun i => ?_)
    by_cases c : i = k
    · subst c; simp only [update_self]
    · simp only [update_of_ne c, blank, update_of_ne fun h : (no, i) = (no, k) => c (Prod.mk.inj h).2, e]
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [blank, update_of_ne fun h : (b.1, i) = (no, k) => e (Prod.mk.inj h).1]
theorem zero_set' : zero V (σ.setAttempt no k τ) = (zero V σ).setAttempt no k (blank V (no, k) τ) := by
  have := zero_set (V := V) (σ := σ) (no := no) (k := k) (τ := τ) (V (no, k))
  rwa [update_eq_self] at this
theorem blank_stage (a s) : blank V a { τ with stage := s } = { blank V a τ with stage := s } := by unfold blank; split <;> rfl
theorem stage_blank (a) : (blank V a τ).stage = τ.stage := by unfold blank; split <;> rfl
theorem around_blank (k a) : around k (blank V a τ) = around k τ := by unfold blank; split <;> rfl
theorem zero_opening : opening (zero V σ) no k = (opening σ no k).map fun x => (x.1, x.2.1, blank V (no, k) x.2.2) := by
  rcases h : opening σ no k with _ | ⟨pk, t, τ⟩
  · rcases h' : opening (zero V σ) no k with _ | ⟨pk, t, τ'⟩
    · rfl
    obtain ⟨a, b, c, d⟩ := opening_some h'
    rw [zero_attempt, Option.map_eq_some_iff] at b
    obtain ⟨τ, b, rfl⟩ := b
    rw [opening_of (σ := σ) a b ((stage_blank _).symm.trans c) d] at h; cases h
  · obtain ⟨a, b, c, d⟩ := opening_some h
    exact opening_of a (by rw [zero_attempt, b]; rfl) ((stage_blank _).trans c) d

/-! ## The table in two layers -/
abbrev Owner := Bytes → Option Spot
def Armed (own : Owner) (V : Verdicts) (y : Bytes) : Prop := ∃ a ∈ own y, (V a).2 = true
def upper (own : Owner) (V : Verdicts) (T : Table) : Table := fun y => if Armed own V y then T y else none
def lowerT (own : Owner) (V : Verdicts) (T : Table) : Table := fun y => if Armed own V y then none else T y
theorem seen_layers (g : Fixed) (own V T) : seenH (laid g (lowerT own V T)) (upper own V T) = seenH g T := by
  funext y; simp only [seenH, laid, upper, lowerT]; split_ifs <;> rfl

/-! ## Calls that read neither the table nor an attempt -/
def Other (x : Call) : Prop := (∀ no j m r p, x ≠ .commit no j m r p) ∧ (∀ no j c, x ≠ .test no j c) ∧ ∀ no j, x ≠ .release no j
theorem other_layers (g : Fixed) (i sd) {x : Call} (hx : Other x) (V σ) {T T₀ T₁ : Table}
    (seen : seenH (laid g T₀) T₁ = seenH g T) : fixed (laid g T₀) (BlockSigner.simulate S.D S.R S.C i sd x (zero V σ, T₁)) =
      (fixed g (BlockSigner.simulate S.D S.R S.C i sd x (σ, T))).map fun y => (y.1, zero V y.2.1, T₁) := by
  have runs : (zero V σ).runs = σ.runs := rfl
  rcases x with (y | r | ⟨s, d⟩) | ⟨n, sid⟩ | n | n | _ | no | ⟨no, file, a⟩ | _ | _ | _
  · simp only [BlockSigner.simulate, fixed_map, read_at, seen, PMF.pure_map]
  · simp only [BlockSigner.simulate]; split_ifs <;> (change PMF.pure _ = PMF.map _ (PMF.pure _); rw [PMF.pure_map]) <;> rfl
  · change PMF.pure _ = PMF.map _ (PMF.pure _); rw [PMF.pure_map]; rfl
  · simp only [BlockSigner.simulate, show (zero V σ).Starts S.C n = σ.Starts S.C n from rfl]
    split_ifs <;> simp only [fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map] <;> rfl
  · simp only [BlockSigner.simulate, runs]
    rcases σ.runs.lookup n with _ | ⟨_, _ | _, _⟩ <;> dsimp only <;> (try split_ifs) <;>
      simp only [fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind] <;> rfl
  · simp only [BlockSigner.simulate, runs]
    rcases σ.runs.lookup n with _ | ⟨_, _ | _, _ | _⟩ <;>
      simp only [fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map] <;> rfl
  · simp only [BlockSigner.simulate, runs, show (zero V σ).published = σ.published from rfl]
    rcases σ.runs.lookup 0 with _ | ⟨_, _ | _, _⟩ <;> cases σ.published <;>
      simp only [fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map] <;> rfl
  · simp only [BlockSigner.simulate, show (zero V σ).Draws S.D S.C no = σ.Draws S.D S.C no from rfl]
    split_ifs <;> simp only [fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map] <;> rfl
  · have e : (zero V σ).Makes S.D S.C no = σ.Makes S.D S.C no := by
      rw [State.Makes, State.Makes, show (zero V σ).blocks.lookup no = _ from lookup_map σ.blocks (fun n x k => blank V (n, k) (x k)) no,
        Option.map_eq_none_iff, zero, List.length_map]
    simp only [BlockSigner.simulate, e, show (zero V σ).coins = σ.coins from rfl]
    rcases σ.coins.lookup no with _ | pub
    · simp only [fixed_pure, PMF.pure_map]
    dsimp only
    split_ifs <;> simp only [fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun u => congrArg (fun l => PMF.pure (_, (⟨_, _, _, l, _, _, _⟩ : State), _)) ?_)
    simp only [zero, State.addBlock, List.map_append, List.map_cons, List.map_nil, blank, ite_self]
  · exact (hx.1 _ _ _ _ _ rfl).elim
  · exact (hx.2.1 _ _ _ rfl).elim
  · exact (hx.2.2 _ _ rfl).elim
theorem other_zero (g : Fixed) (i sd) {x : Call} (hx : Other x) (own V σ T) :
    fixed (laid g (lowerT own V T)) (BlockSigner.simulate S.D S.R S.C i sd x (zero V σ, upper own V T)) =
      (fixed g (BlockSigner.simulate S.D S.R S.C i sd x (σ, T))).map fun y => (y.1, zero V y.2.1, upper own V T) :=
  other_layers g i sd hx V σ (seen_layers ..)
theorem other_grows (i sd) {x : Call} (hx : Other x) (σ T) : Leaves (fun y => ∀ no k, y.2.1.attempt no k = σ.attempt no k ∨
    σ.attempt no k = none ∧ ∀ τ, y.2.1.attempt no k = some τ → τ.stage = .made) (BlockSigner.simulate S.D S.R S.C i sd x (σ, T)) := by
  rcases x with (y | r | ⟨s, d⟩) | ⟨n, sid⟩ | n | n | _ | no | ⟨no, file, a⟩ | _ | _ | _ <;> simp only [BlockSigner.simulate]
  · exact Hop.leaves_map _ fun _ _ _ => .inl rfl
  · split_ifs; exacts [fun _ _ => .inl rfl, fun _ _ _ => .inl rfl]
  · exact fun _ _ _ => .inl rfl
  · split_ifs; exacts [fun _ _ _ => .inl rfl, fun _ _ => .inl rfl]
  · split
    · split_ifs; exacts [fun _ _ => .inl rfl, fun _ _ _ => .inl rfl]
    · exact fun _ _ => .inl rfl
  · split; exacts [fun _ _ _ => .inl rfl, fun _ _ => .inl rfl]
  · split; exacts [fun _ _ _ => .inl rfl, fun _ _ => .inl rfl]
  · split_ifs; exacts [fun _ _ _ => .inl rfl, fun _ _ => .inl rfl]
  · split
    swap; · exact fun _ _ => .inl rfl
    split_ifs
    swap; · exact fun _ _ => .inl rfl
    intro u n k
    simp only [State.attempt, State.addBlock, List.lookup_append]
    rcases σ.blocks.lookup n with _ | b
    · refine .inr ⟨rfl, fun τ h => ?_⟩
      simp only [Option.none_or, List.lookup_cons, List.lookup_nil] at h
      split at h
      · cases h; rfl
      · cases h
    · exact .inl rfl
  · exact (hx.1 _ _ _ _ _ rfl).elim
  · exact (hx.2.1 _ _ _ rfl).elim
  · exact (hx.2.2 _ _ rfl).elim
/-- Coins and blocks are named for sets that the key meets. -/
def Admitted (σ : State) : Prop := (∀ b ∈ σ.coins, b.1.2 ∈ S.D.sets) ∧ ∀ b ∈ σ.blocks, b.1.2 ∈ S.D.sets
omit S in
theorem mem_of_lookup {β : Type} {l : List (Name × β)} {no x} (h : l.lookup no = some x) : (no, x) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  simp [e]
theorem Admitted.of {σ : State} (h : Admitted σ) {no k τ} (e : σ.attempt no k = some τ) : no.2 ∈ S.D.sets := by
  obtain ⟨f, hf, -⟩ := Option.map_eq_some_iff.1 e
  exact h.2 _ (mem_of_lookup hf)
theorem Admitted.set {σ : State} (h : Admitted σ) (no k τ) : Admitted (σ.setAttempt no k τ) := by
  refine ⟨h.1, fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  split_ifs with c
  exacts [c ▸ h.2 a ha, h.2 a ha]
theorem other_admitted (i sd) {x : Call} (hx : Other x) {σ} (h : Admitted σ) (T) :
    Leaves (fun y => Admitted y.2.1) (BlockSigner.simulate S.D S.R S.C i sd x (σ, T)) := by
  rcases x with (y | r | ⟨s, d⟩) | ⟨n, sid⟩ | n | n | _ | no | ⟨no, file, a⟩ | _ | _ | _ <;> simp only [BlockSigner.simulate]
  · exact Hop.leaves_map _ fun _ => h
  · split_ifs; exacts [h, fun _ => h]
  · exact fun _ => h
  · split_ifs; exacts [fun _ => h, h]
  · split
    · split_ifs; exacts [h, fun _ => h]
    · exact h
  · split; exacts [fun _ => h, h]
  · split; exacts [fun _ => h, h]
  · split_ifs with c
    swap; · exact h
    refine fun _ => ⟨fun b hb => (List.mem_append.1 hb).elim (h.1 b) fun e => ?_, h.2⟩
    rw [List.mem_singleton.1 e]; exact c.2.2.1
  · split
    swap; · exact h
    split_ifs
    swap; · exact h
    refine fun _ => ⟨h.1, fun b hb => (List.mem_append.1 hb).elim (h.2 b) fun e => ?_⟩
    rw [List.mem_singleton.1 e]; exact h.1 _ (mem_of_lookup ‹_›)
  · exact (hx.1 _ _ _ _ _ rfl).elim
  · exact (hx.2.1 _ _ _ rfl).elim
  · exact (hx.2.2 _ _ rfl).elim
theorem other_note {x : Call} (hx : Other x) (B : Book) (e r) : B.note e x r = B := by
  cases x <;> first | rfl | exact (hx.1 _ _ _ _ _ rfl).elim | exact (hx.2.2 _ _ rfl).elim
theorem other_spare {x : Call} (hx : Other x) (i u D) :
    spareHost x (i, u, D) = (fun y => (y.1, i, y.2, D)) <$> BlockSigner.simulate S.D S.R S.C i.1 i.2 x u := by
  cases x <;> first
    | exact (hx.1 _ _ _ _ _ rfl).elim | exact (hx.2.1 _ _ _ rfl).elim | exact (hx.2.2 _ _ rfl).elim
    | simp only [spareHost, simulateLate, Functor.map_map]
end BlockSigner.Late
