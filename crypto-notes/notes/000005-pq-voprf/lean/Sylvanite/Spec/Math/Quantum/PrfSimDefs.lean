import Sylvanite.Spec.Lemmas.Math.Quantum.PrfSimDefs
/-!
The simulator of game R4 (the games are listed in PrfDefs.lean). It holds the input hash of the keys in a compressed
oracle, passes the other hashes on, and pays for an output when it opens an input.
-/
open ENNReal Matrix
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)
  {M : Reg (Q S QR)} [DecidableEq QR] [∀ q, Nonempty (RR q)]

variable (S u QR) in
/-- The hash oracle and the random function. -/
abbrev Q₂ := Q S QR ⊕ Tri S u
variable (S u RR) in
abbrev R₂ : Q₂ S u QR → Type := SumR (R S RR) fun _ => Option S.H.Out
instance (q : Q₂ S u QR) : Nonempty (R₂ S u RR q) := by cases q <;> infer_instance
variable (S u QR) in
/-- Classical calls of both, and outputs that the game draws. -/
abbrev Y := Q₂ S u QR ⊕ Tri S u
variable (S u RR) in
abbrev RY : Y S u QR → Type := SumR (R₂ S u RR) fun _ => S.H.Out

def htOf : Q S QR → Q S QR
  | .inl (.h1 kid t _) => .inl (.ht kid t)
  | .inl (.h2 kid t _ _) => .inl (.ht kid t)
  | q => q

variable (u M) in
noncomputable def dom₂ : Finset (Q₂ S u QR) :=
  (M.D ∪ M.D.image htOf).image .inl ∪ Finset.univ.image .inr

variable (u M) in
noncomputable abbrev reg₂ : Reg (Q₂ S u QR) := (reg1 u M).withDb (R1 S u) (dom₂ u M)

variable (u RR M) in
abbrev SP := Prog (R₂ S u RR) (reg₂ u M) (Y S u QR) (RY S u RR)
variable (u RR M) in
abbrev Mix := Mixed (R1 S u) (reg1 u M) (R₂ S u RR) (dom₂ u M)

def lft (H : ∀ q, R₂ S u RR q) : ∀ q, R S RR q := fun q => H (.inl q)
def rgt (H : ∀ q, R₂ S u RR q) : Tri S u → Option S.H.Out := fun p => H (.inr p)

/-- A query that reads nothing. -/
def blank (e : Equiv.Perm (M.W × S.H.RT)) : Query (R1 S u) (reg1 u M) where
  at' _ := none
  σ _ := e
  dom _ _ h := by cases h
  reads _ _ _ _ := rfl
  keeps _ _ := rfl

theorem tri_ht {c : Q S QR} {p} (h : K.tri c = some p) : K.htIn (p.1.1, p.1.2.1) = htOf c := by
  rcases c with (_ | _ | ⟨kid, t, x⟩ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try cases h
  all_goals
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Keys.htIn, htOf, K.kid_idx hi]

theorem mem_inl {c : Q S QR} (h : c ∈ M.D) : (.inl c : Q₂ S u QR) ∈ dom₂ u M := by simp [dom₂, h]

theorem dom_at (q : Query (R S RR) M) (w : M.W × S.H.RT) (c : Q₂ S u QR)
    (h : (q.at' w.1).map .inl = some c) : c ∈ dom₂ u M := by
  obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact mem_inl (q.dom _ _ e)

noncomputable def mLoad (q : Query (R S RR) M) : Mix u RR M where
  q H := blank (load K q (lft H))
  rgt w := (q.at' w.1).map fun c => .inl (htOf c)
  same _ _ := rfl
  dom w c h := by
    obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [dom₂, Finset.mem_union, Finset.mem_image]
    exact .inl ⟨_, .inr ⟨c, q.dom _ _ e, rfl⟩, rfl⟩
  reads _ H H' w h := by
    refine Prod.ext rfl (congrArg (Equiv.swap (rt₀ S) · w.2) ?_)
    rcases e : q.at' w.1 with _ | c
    · rfl
    rcases e' : K.tri c with _ | p <;> simp only [Option.bind_some, e', Option.elim]
    exact h (.inl (K.htIn _)) (by rw [e, tri_ht K e']; rfl)
  keeps _ _ _ := rfl

open Classical in
noncomputable def mHit (q : Query (R S RR) M) (cor : List (Fin u)) : Mix u RR M where
  q H := (reads_hit K G q cor (rgt H) fun _ => Classical.arbitrary _).query
  rgt w := ((q.at' w.1).bind K.tri).bind fun p => if p.1.1 ∈ cor then some (.inr p.1) else none
  same _ _ := rfl
  dom w c h := by
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h; cases h; simp [dom₂]
  reads η H H' w h := Prod.ext (on_congr q w.1 Iff.rfl fun ⟨p, v, e, hc, _⟩ c ec => by
    have := h (.inr p) (by simp [e, hc])
    rw [ec, Option.bind_some] at e
    rcases c with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try rfl
    obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp only [Keys.over, hi, Option.bind_some, rgt, this]) rfl
  keeps η H w := congrArg (fun c => (Option.bind c K.tri).bind _) ((reads_hit K G q cor _ _).keeps η w)

noncomputable def mRest (q : Query (R S RR) M) (cor : List (Fin u)) (T : Log (Q S QR) (R S RR)) :
    Mix u RR M where
  q H := (reads_rest K G q cor (T.overlay (lft H))).query
  rgt w := (q.at' w.1).map .inl
  same _ _ := rfl
  dom := dom_at q
  reads η H H' w h := Prod.ext (on_congr q w.1 Iff.rfl fun _ c ec => join_congr K (by
    simp only [Log.overlay, lft, h (.inl c) (by rw [ec]; rfl)])) rfl
  keeps η H w := congrArg _ ((reads_rest K G q cor _).keeps η w)

noncomputable def mGate (q : Query (R S RR) M) (s : St S u) (z : Tri S u → Option S.H.Out)
    (b : Tri S u → Option S.P.F) : Mix u RR M where
  q H := blank (σGate K q s z (lft H) b)
  rgt w := (q.at' w.1).map .inl
  same _ _ := rfl
  dom := dom_at q
  reads η H H' w h := Prod.ext (on_congr q w.1 Iff.rfl fun _ c ec =>
    over_congr K (h (.inl c) (by rw [ec]; rfl))) rfl
  keeps η H w := congrArg _ ((reads_gate K q s z _).keeps b w)

variable (S u RR) in
/-- The side tables, the open inputs with their points and outputs, the table of the compressed
oracle, and whether no read has failed. -/
structure SS where
  side : Side S u RR := ([], [])
  op : List (Tri S u × S.P.F) := []
  paid : List (Tri S u × Option S.H.Out) := []
  L : Log (Tri S u) (R1 S u) := []
  ok : Bool := true

def SS.z (t : SS S u RR) (p : Tri S u) : Option S.H.Out := (t.paid.lookup p).join

def SS.look (t : SS S u RR) (p : Tri S u) : Option S.P.F :=
  @List.lookup _ _ instBEqOfDecidableEq p t.op

def ycall (y : Y S u QR) : SP u RR M (RY S u RR y) :=
  ask (Q := Op (R₂ S u RR) (reg₂ u M) ⊕ Y S u QR) (R := SumR OpR (RY S u RR)) (.inr y)

noncomputable def orc (L : Log (Tri S u) (R1 S u)) (m : Mix u RR M) : SP u RR M Unit :=
  (COp.oracle (β := Option (Tri S u)) L m).run

noncomputable def mix (L : Log (Tri S u) (R1 S u)) (m : Mix u RR M) : SP u RR M Unit :=
  (m.compile (β := Option (Tri S u)) L).run

/-- Five queries for one. -/
noncomputable def squery (s : St S u) (t : SS S u RR) (q : Query (R S RR) M) : SP u RR M Unit := do
  orc t.L (mLoad K q)
  mix t.L (mHit K G q s.cor)
  mix t.L (mRest K G q s.cor t.side.1)
  orc t.L (mGate K q s t.z t.look)
  orc t.L (mLoad K q)

/-- Reads the input hash and goes on, or records the failure. -/
noncomputable def sread {α : Type} [Nonempty α] (t : SS S u RR) (p : Tri S u)
    (k : S.H.R1 → SP u RR M α) : SP u RR M (α × SS S u RR) := do
  match ← (AP.compile (β := Option (Tri S u)) (M := reg1 u M) (.ask p) t.L).run with
  | some o => (·, { t with L := o.2 }) <$> k o.1
  | none => pure (Classical.arbitrary _, { t with ok := false })

open Classical in
noncomputable def shash (s : St S u) (t : SS S u RR) (q : Q S QR) :
    SP u RR M (R S RR q × SS S u RR) :=
  match K.tri q with
  | none => (fun r : R S RR q => ((t.side.1.get q).getD r, t)) <$> ycall (.inl (.inl q))
  | some (p, none) => sread t p fun r => pure (K.join (fun _ => r) (fun _ => Classical.arbitrary _) q)
  | some (p, some v) => sread t p fun r => do
    let y : R S RR q ← ycall (.inl (.inl q))
    let H := Function.update (fun _ => Classical.arbitrary _) q y
    if p.1 ∈ s.cor then
      let a : S.H.RT ← ycall (.inl (.inl (K.htIn (p.1, p.2.1))))
      let o : Option S.H.Out ← ycall (.inl (.inr p))
      pure (K.over (fun _ _ => if Correct G p.1 a r v then o else none) H q)
    else pure (K.over (gated s t.z fun _ => t.look p) H q)

variable (X : Points (R1 S u) (Grp S u) S.P.F)

open Classical in
noncomputable def sworld : ∀ q : IQ S u, SS S u RR → SP u RR M (IR S u q × SS S u RR)
  | .ht g, t => (·, t) <$> ycall (.inl (.inl (K.htIn g)))
  | .sym i q, t => pure (G i q, t)
  | .reveal g a, t => do
    let o : Option (Tri S u) ← (COp.meas (M := reg1 u M) (X.find g a) t.L).run
    let some p := o.filter fun p => X.grp p = g | pure ((), t)
    let y : Option S.H.Out ← ycall (.inl (.inr p))
    pure ((), { t with op := (p, a) :: t.op, paid := (p, y) :: t.paid })
  | .out p, t => (·, t) <$> ycall (.inr p)
  | .hc _ x c, t => (fun r : S.H.Dig => ((t.side.1.get (hcIn K x c)).getD r, t)) <$>
      ycall (.inl (.inl (hcIn K x c)))
  | .hide _ x, t => (fun d => (d, { t with side := (t.side.1, (x, d) :: t.side.2) })) <$>
      coin (PMF.uniformOfFintype S.H.Dig)
  | .unveil x c, t => pure ((), { t with side := t.side.unveil K x c })

/-- Inputs that the simulator always passes on. -/
def plain : Q S QR → Bool
  | .inl (.h1 ..) | .inl (.h2 ..) | .inl (.hc ..) => false
  | _ => true

/-- The classical calls. After a failed read the simulator passes `plain` calls on and gives the others a fixed answer. -/
noncomputable def scall : ∀ x : Q S QR ⊕ PQ S u, St S u × SS S u RR →
    SP u RR M (SumR (R S RR) (PR S u) x × (St S u × SS S u RR))
  | .inl q, s => if plain q then (·, s) <$> ycall (.inl (.inl q)) else
      if s.2.ok then (fun o => (o.1, s.1, o.2)) <$> shash K G s.1 s.2 q
      else pure (Classical.arbitrary _, s)
  | .inr q, s =>
      if s.2.ok then (fun o => (o.1.1, o.1.2, o.2)) <$> (server K q s.1).sim (sworld K G X) s.2
      else pure (Classical.arbitrary (PR S u q), s)

variable (u M) in
def e₂ : (reg₂ u M).W ≃ M.W × (S.H.RT × Db (R1 S u) (reg1 u M)) := Equiv.prodAssoc _ _ _

section
variable {K₀ : Matrix M.W M.W ℂ} {q : Query (R S RR) M}

theorem onLeft_e₂ [i : DecidableEq (S.H.RT × Db (R1 S u) (reg1 u M))] :
    onLeft (e₂ u M) K₀ = onDb (R1 S u) (anc (u := u) K₀) := by
  ext v w
  by_cases h : v.2 = w.2
  · rw [onDb_pos h]
    exact if_congr (show (v.1.2, v.2) = (w.1.2, w.2) ↔ v.1.2 = w.1.2 by simp [h]) rfl rfl
  · rw [onDb_neg h]; exact if_neg (c := (v.1.2, v.2) = (w.1.2, w.2)) fun e => h (Prod.ext_iff.1 e).2

theorem comm_load (h : (Op.query q).Commutes K₀) : (mLoad K q).Commutes (anc K₀) where
  q H := ⟨fun _ v w => by
    show (if Equiv.swap _ _ v.2 = Equiv.swap _ _ w.2 then K₀ v.1 w.1 else 0) =
      if v.2 = w.2 then K₀ v.1 w.1 else 0
    by_cases e : K₀ v.1 w.1 = 0
    · simp [e]
    · simp only [h.2 _ _ e, EmbeddingLike.apply_eq_iff_eq], fun _ _ _ => rfl⟩
  rgt _ _ e := congrArg (Option.map _) (anc_at h e)

theorem comm_hit (h : (Op.query q).Commutes K₀) (cor) : (mHit K G q cor).Commutes (anc K₀) where
  q H := ⟨fun η => perA_comm h (GateHit K G cor η) fun _ => K.over (fun p _ => rgt H p) _, fun _ _ e =>
    congrArg (fun c => (Option.bind c K.tri).map _) (anc_at h e)⟩
  rgt _ _ e := congrArg (fun c => (Option.bind c K.tri).bind _) (anc_at h e)

theorem comm_rest (h : (Op.query q).Commutes K₀) (cor T) :
    (mRest K G q cor T).Commutes (anc K₀) where
  q H := ⟨fun η => perA_comm h (fun a c => ¬ GateHit K G cor η a c ∧ ¬ Unc K cor c)
    fun _ => K.join η (T.overlay (lft H)), fun _ _ e =>
    congrArg (fun c => (Option.bind c K.tri).map _) (anc_at h e)⟩
  rgt _ _ e := congrArg (Option.map _) (anc_at h e)

theorem comm_gate (h : (Op.query q).Commutes K₀) (s z b) :
    (mGate K q s z b).Commutes (anc K₀) where
  q H := ⟨fun _ => perA_comm h (fun _ => Unc K s.cor) fun _ => K.over (gated s z b) (lft H),
    fun _ _ _ => rfl⟩
  rgt _ _ e := congrArg (Option.map _) (anc_at h e)

theorem squery_local (h : (Op.query q).Commutes K₀) (s t) :
    (squery K G s t q).Commutes (onDb (R1 S u) (anc K₀)) :=
  (COp.oracle_commutes (comm_load K h) _).bind fun _ =>
    (Mixed.compile_commutes (comm_hit K G h _) _).bind fun _ =>
    (Mixed.compile_commutes (comm_rest K G h _ _) _).bind fun _ =>
    (COp.oracle_commutes (comm_gate K h _ _ _) _).bind fun _ => COp.oracle_commutes (comm_load K h) _

variable {A : Matrix (reg1 u M).W (reg1 u M).W ℂ}

theorem ycall_local (y) : (ycall (RR := RR) (M := M) y).Commutes (onDb (R1 S u) A) := .askCall _

theorem sread_local {α : Type} [Nonempty α] (t p) {k : S.H.R1 → SP u RR M α}
    (h : ∀ r, (k r).Commutes (onDb (R1 S u) A)) : (sread t p k).Commutes (onDb (R1 S u) A) :=
  (AP.compile_commutes _ _).bind fun
    | some _ => (h _).map _
    | none => .pure _

theorem shash_local (s t c) : (shash (RR := RR) K G s t c).Commutes (onDb (R1 S u) A) := by
  unfold shash
  split
  · exact (ycall_local _).map _
  · exact sread_local _ _ fun _ => .pure _
  · refine sread_local _ _ fun _ => (ycall_local _).bind fun _ => ?_
    split_ifs
    · exact (ycall_local _).bind fun _ => (ycall_local _).bind fun _ => .pure _
    · exact .pure _

theorem sworld_local (c t) : (sworld (RR := RR) K G X c t).Commutes (onDb (R1 S u) A) := by
  cases c with
  | ht => exact (ycall_local _).map _
  | sym => exact .pure _
  | reveal g a =>
    refine (COp.meas_commutes _ _).bind fun o => ?_
    split
    · exact (ycall_local _).bind fun _ => .pure _
    · exact .pure _
  | out => exact (ycall_local _).map _
  | hc => exact (ycall_local _).map _
  | hide => exact (Prog.Commutes.coin _).map _
  | unveil => exact .pure _

theorem scall_local (x s) : (scall (RR := RR) K G X x s).Commutes (onDb (R1 S u) A) := by
  rcases x with c | c <;> simp only [scall] <;> split_ifs
  · exact (ycall_local _).map _
  · exact (shash_local K G ..).map _
  · exact .pure _
  · exact (Prog.Commutes.sim (sworld_local K G X) _ _).map _
  · exact .pure _
end

variable (M) in
/-- The simulator. After a failed read it ignores superposition queries. -/
noncomputable def sim4 : Phys (R S RR) (R₂ S u RR) M (Q S QR ⊕ PQ S u) (SumR (R S RR) (PR S u))
    (Y S u QR) (RY S u RR) where
  Z := S.H.RT × Db (R1 S u) (reg1 u M)
  decZ := Classical.decEq _
  reg := reg₂ u M
  e := e₂ u M
  z₀ := (rt₀ S, fun _ => none)
  init_eq w := by
    split_ifs with e
    · exact (if_pos (Prod.ext_iff.1 e).2).trans (if_pos (Prod.ext_iff.1 e).1)
    · by_cases h : w.2 = fun _ => none
      · exact (if_pos h).trans (if_neg fun e' => e (Prod.ext e' h))
      · exact if_neg h
  σ := St S u × SS S u RR
  init := ({}, {})
  query q s := if s.2.ok then (fun _ => s) <$> squery K G s.1 s.2 q else pure s
  call := scall K G X
  query_local q s K₀ h := by
    rw [onLeft_e₂ (i := Classical.decEq _)]
    split_ifs
    · exact (squery_local K G h _ _).map _
    · exact .pure _
  call_local x s K₀ := by rw [onLeft_e₂ (i := Classical.decEq _)]; exact scall_local K G X x s

end Sylvanite.Suite.QPrf
