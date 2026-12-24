import Gyre.Keyed.Witness.Stores
import Gyre.Keyed.Proof.ServiceSign
import Gyre.Engine.Witness.Winnable
/-! # Control: a forger that may search for a signature wins against the real parties -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset

/-- A host beside a fixed table. -/
def beside {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → PMF (R x × σ)) (g : (z : Z) → V z) :
    (x : Q ⊕ Z) → σ → PMF (Two R V x × σ) | .inl x, b => h x b | .inr z, b => .pure (g z, b)
/-- A result on a fixed table can occur on the oracle. -/
theorem occurs {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → PMF (R x × σ)} {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z}
    (full : ∀ z, g z ∈ (ν z).support) (c : Prog (Q ⊕ Z) (Two R V) α) (T) (hT : ∀ z v, T z = some v → g z = v) (b) :
    ∀ r ∈ (lawWith (beside h g) c b).support,
      ∃ T', ((r.1, T'), r.2) ∈ (lawWith h (c.serve (keeps ν) T) b).support := by
  induction c generalizing T b with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨T, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨T', e⟩ := ih a T hT b r hr
    exact ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨a, ha, e⟩⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have step {T₁} (h₁ : ∀ z v, T₁ z = some v → g z = v) (m : ((a.1, T₁), a.2) ∈ (lawWith h (keeps ν x T) b).support) :
        ∃ T', ((r.1, T'), r.2) ∈ (lawWith h ((Prog.ask x k).serve (keeps ν) T) b).support :=
      let ⟨T', e⟩ := ih a.1 T₁ h₁ a.2 r hr; ⟨T', mem_lawWith_seq.2 ⟨_, m, e⟩⟩
    rcases x with x | z
    · exact step hT (mem_lawWith_map.2 ⟨a, by rw [lawWith_call]; exact ha, rfl⟩)
    cases (PMF.mem_support_pure_iff ..).1 ha
    cases hz : T z with
    | some v => exact step hT (by simp only [keeps, hz, hT z v hz]; exact mem_lawWith_pure.2 rfl)
    | none =>
      refine step (T₁ := Function.update T z (some (g z))) (fun z' v e => ?_) ?_
      · by_cases ez : z' = z
        · subst ez; simpa using e
        · exact hT z' v (by rwa [Function.update_of_ne ez] at e)
      · simp only [keeps, hz]; exact mem_lawWith_map.2 ⟨(g z, b), mem_lawWith_sample.2 ⟨full z, rfl⟩, rfl⟩

variable {enc : Text P4 T4 → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
abbrev Lead := Prog (In P4 T4 ⊕ Move P4 T4) (Two In.Out fun _ => Sent P4 T4)
def play (mv : Move P4 T4) : Lead (Sent P4 T4) := call (R := Two In.Out fun _ => Sent P4 T4) (.inr mv)
def plays : List (Move P4 T4) → Lead Unit | [] => pure () | mv :: l => play mv >>= fun _ => plays l
theorem serve_play (mv s) : (play mv).serve (answer enc Γ H E) s = drive enc Γ H E mv s := serve_call ..
theorem serve_plays (l s) : (plays l).serve (answer enc Γ H E) s = ((), ·) <$> run enc Γ H E l s := by
  induction l generalizing s with
  | nil => rfl
  | cons mv l ih => rw [plays, serve_seq, serve_play, run_cons, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.2)
variable (H E) (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4))
/-- The moves of the run to a stored key, and the names that member 0 then holds. -/
def lead4 : Lead (List (Label P4 T4)) := do
  plays [.start 0 .keygen, .start 1 .keygen, .start 2 .keygen]
  let d0 ← play (.deal 0 M4 (fun _ => ()) (fun _ => some ()) fun _ => none)
  let d1 ← play (.deal 1 M4 (fun _ => ()) (fun _ => some ()) fun _ => none)
  let d2 ← play (.deal 2 M4 (fun _ => ()) (fun _ => some ()) fun _ => none)
  let h : Party P4 → Option (Head P4 T4) := fun i => if i = 0 then d0.head else if i = 1 then d1.head else if i = 2 then d2.head else none
  plays (L4.map fun j => .test j.val Dh h (fun _ => some ()) fun _ => none)
  plays (movesAlong L4 (·.val) M4 sig4 (sh4 H E c) [] V ++
    ((L4.map fun j => .release j.val) ++ L4.map fun j => .take j.val (polysOf (sh4 H E c V).1) (sigs M4 sig4)))
  (·.names) <$> play (.status 0)
theorem serve_lead : (lead4 H E c V).serve (answer enc Γ H E) ⟨[], [], []⟩ =
    run4 H E Γ c V enc >>= fun s => (fun r => (r.1.names, r.2)) <$> drive enc Γ H E (.status 0) s := by
  have many {α : Type} (l) (f : Unit → Lead α) (s) : (plays l >>= f).serve (answer enc Γ H E) s =
      run enc Γ H E l s >>= fun s' => (f ()).serve (answer enc Γ H E) s' := by rw [serve_seq, serve_plays, _root_.bind_map_left]
  have one {α : Type} (mv) (f : _ → Lead α) (s) : (play mv >>= f).serve (answer enc Γ H E) s =
      drive enc Γ H E mv s >>= fun r => (f r.1).serve (answer enc Γ H E) r.2 := by rw [serve_seq, serve_play]
  simp only [run4, begin4, LawfulMonad.bind_assoc]
  refine (many ..).trans (congrArg _ (funext fun _ => (one ..).trans (congrArg _ (funext fun _ => (one ..).trans (congrArg _ (funext fun _ =>
    (one ..).trans (congrArg _ (funext fun _ => (many ..).trans (congrArg _ (funext fun _ => (many ..).trans (congrArg _ (funext fun _ => ?_))))))))))))
  rw [serve_map, serve_play]
instance : Nonempty (Label P4 T4) := ⟨⟨fun _ => none, ⟨∅, fun _ => none, []⟩, 0, 0⟩⟩
/-- The forger leads the key generation, and then searches for a name that it holds and a signature on `m` under it. -/
def searcher (m : Bytes) : Adversary P4 T4 := fun _ => (fun names =>
  let name := epsilon fun a : Label P4 T4 => a ∈ names ∧ ∃ σ, Valid H (a.rho, E a.rho) a.t m σ
  (name, m, epsilon (Valid H (name.rho, E name.rho) name.t m))) <$> lead4 H E c V
attribute [local irreducible] keyPrepare keyFinish in
/-- Control: with no bound on its work, a forger wins on the real service with a positive chance, so the game's conditions can all be met. -/
theorem winnable (Γ : Suite) (H E) (enc : Text P4 T4 → Bytes) :
    ∃ (𝒜 : Adversary P4 T4) (NG N : ℕ), 0 < chance P4.C False (client enc Γ H E NG N 𝒜) := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Circuit.Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := Engine.Witness.key_fits
  let k : KeyDraw := (fun _ => 4, fun _ => 4, fun _ => 0)
  have hκ := hΨ (fun _ => Engine.Witness.low) k
  rw [hk₀] at hκ
  obtain ⟨c, V, h⟩ := stores_with (Γ := Γ) (H := H) (E := E) hκ ho
  obtain ⟨z, hz⟩ := (dist (seeds T4 (n := P4.N))).support_nonempty
  have h := h enc z fun i l => by have := toy_link' hz i l; simp only [T4, toy, add_zero]; exact this
  have h' : Ends z (table4 c) (fun y => ∃ name, name ∈ y.1 ∧ (name.rho, name.t) = (k.2.2, image (E k.2.2) k.key) ∧
      ∀ a ∈ y.1, (y.2.stored 0 a).isSome) ((lead4 H E c V).serve (answer enc Γ H E) ⟨[], [], []⟩) := by
    rw [serve_lead]
    refine Path.bind h fun s ⟨⟨x, hx, px⟩, name, v, e, key⟩ => ?_
    simp only [drive, Move.proc, Option.mem_def.1 hx, px, map_pure]
    refine ⟨name, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨e, by simp⟩, rfl⟩, key.trans (hF E k), fun a ha => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    rw [State.stored, Option.isSome_map]; exact List.find?_isSome.2 ⟨y, h1, by simpa using h2⟩
  obtain ⟨r, hr⟩ := (lawWith (beside (hostOf P4.C False False z) (table4 c))
    ((lead4 H E c V).serve (answer enc Γ H E) ⟨[], [], []⟩) .empty).support_nonempty
  obtain ⟨name, hn, key, held⟩ := (Path.holds (Inv := fun _ => True) (fun x u _ _ y hy => ⟨by
    rcases x with x | x
    · exact leaves_fixed (real_answers z _ x u) y hy
    · cases (PMF.mem_support_pure_iff ..).1 hy; rfl, trivial⟩) h' trivial r hr).1
  obtain ⟨T, hT⟩ := occurs (ν := In.law) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) _ (fun _ => none) nofun _ r hr
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset ((r.1.2.procs.flatMap (·.said)).filterMap fun x => match x with
    | .vouch V => (match V.rest.getLast? with | some (.message m) => some m | _ => none) | _ => none).toFinset
  refine ⟨searcher H E c V m, r.1.2.born.length, (r.1.2.first.map (·.2.2)).sum, ?_⟩
  rw [chance_eq]
  refine ENNReal.toReal_pos (Engine.Witness.mean_ne_zero hz ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
  have found : ∃ a : Label P4 T4, a ∈ r.1.1 ∧ ∃ σ, Valid H (a.rho, E a.rho) a.t m σ := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj key
    have hs : Online.Short k.key := ⟨by simp [k, KeyDraw.key, Common.size], by simp [k, KeyDraw.key, Common.size]⟩
    obtain ⟨x, σ, h⟩ := Online.zero_accepted H (E k.2.2) hs 0 (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m)
    have := Online.passOut_valid (a := (k.2.2, E k.2.2)) hs (Online.forward hs Online.inRange_zero h).1
    rw [accepts_eq] at this
    exact ⟨name, hn, σ, by rw [e1, e2]; exact of_eq_true (by injection this)⟩
  have ⟨s1, s2⟩ := epsilon_spec found
  set name' := epsilon fun a : Label P4 T4 => a ∈ r.1.1 ∧ ∃ σ, Valid H (a.rho, E a.rho) a.t m σ
  set σ' := epsilon (Valid H (name'.rho, E name'.rho) name'.t m)
  refine Engine.Witness.mean_ne_zero (a := (Valid H (name'.rho, E name'.rho) name'.t m σ' ∧ (∃ i, (r.1.2.stored i name').isSome) ∧
      ¬ r.1.2.Excused name' m ∧ r.1.2.born.length ≤ r.1.2.born.length ∧ (r.1.2.first.map (·.2.2)).sum ≤ (r.1.2.first.map (·.2.2)).sum, r.2))
    (mem_lawWith_seq.2 ⟨(((name', m, σ'), r.1.2), r.2), mem_lawWith_map.2 ⟨((((name', m, σ'), r.1.2), T), r.2), ?_, rfl⟩, ?_⟩) ?_
  · rw [searcher, serve_map, serve_map]; exact mem_lawWith_map.2 ⟨_, hT, rfl⟩
  · dsimp only
    erw [accepts_eq]; exact mem_lawWith_pure.2 rfl
  rw [ind_pos]
  · exact one_ne_zero
  refine ⟨epsilon_spec s2, ⟨0, held _ s1⟩, ?_, le_rfl, le_rfl⟩
  rintro ⟨w, B, M, W, e⟩
  have few : #P4.C < P4.T := by decide
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_lt_add_right (few.trans_le e))
  obtain ⟨x, hx, -, -, -, said⟩ := (mem_filter.1 hj).2
  exact hm (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, List.mem_flatMap.2 ⟨x, hx, said⟩, by simp [Script.push]⟩))
end Gyre.Keyed.Witness
