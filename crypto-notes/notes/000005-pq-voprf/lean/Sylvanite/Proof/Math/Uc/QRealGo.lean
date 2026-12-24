import Sylvanite.Proof.Math.Uc.QRealDefs
import Sylvanite.Proof.Math.Final.ClientCanon
/-! Programs of the middle world under a fixed hash function, call by call. -/
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q Leak τ σ β γ : Type} {R : Q → Type} {M : Model Q R} {S : Scheme Q R Leak}
  (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
  (cl : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ))

variable (S) in
/-- A program against the servers and the clients cl. -/
noncomputable def go (c : M.Adv Both (BothR Leak) β) (s : S.Servers × σ) (t : τ) :
    PMF ((β × S.Servers × σ) × τ) :=
  (drive (M := M.at H e t₀) (fun q s => hon (both S.servers cl q s)) c s).run (M.at H e t₀).step t

variable {H e t₀ cl} {s : S.Servers × σ} {t : τ}

theorem go_pure (a : β) : go S H e t₀ cl (pure a) s t = PMF.pure ((a, s), t) := rfl
theorem go_pure' (a : β) : go S H e t₀ cl (.pure a) s t = PMF.pure ((a, s), t) := rfl
theorem go_bind (c : M.Adv Both (BothR Leak) β) (f : β → M.Adv Both (BothR Leak) γ) :
    go S H e t₀ cl (c >>= f) s t =
      (go S H e t₀ cl c s t).bind fun o => go S H e t₀ cl (f o.1.1) o.1.2 o.2 :=
  (congrArg (Comp.run _ · t) (drive_bind (M := M.at H e t₀) _ c f s)).trans (run_bind ..)
theorem go_map (f : β → γ) (c : M.Adv Both (BothR Leak) β) :
    go S H e t₀ cl (f <$> c) s t =
      (go S H e t₀ cl c s t).bind fun o => PMF.pure ((f o.1.1, o.1.2), o.2) :=
  go_bind c _
theorem go_hon (c : Comp Q R β) : go S H e t₀ cl (alone (hon c)) s t =
    (c.eval H).bind fun a => PMF.pure ((a, s), t) := by
  refine (congrArg (Comp.run _ · t) (drive_alone (M := M.at H e t₀) _ (hon c) s)).trans ?_
  rw [run_map, at_hon', PMF.map_comp]; rfl
theorem go_coin (p : PMF β) : go S H e t₀ cl (Comp.coin p) s t =
    p.bind fun a => PMF.pure ((a, s), t) := rfl
theorem go_toS (q : Srv) : go S H e t₀ cl (toS q) s t =
    ((S.servers q s.1).eval H).bind fun o => PMF.pure ((o.1, o.2, s.2), t) := by
  refine (congrArg (Comp.run _ · t) (drive_call (M := M.at H e t₀) _ (Sum.inl q : Both) s)).trans ?_
  rw [at_hon', both, eval_map, PMF.map_comp]; rfl
theorem go_toC (q : Cli (List Bytes)) : go S H e t₀ cl (toC q) s t =
    ((cl q s.2).eval H).bind fun o => PMF.pure ((o.1, s.1, o.2), t) := by
  refine (congrArg (Comp.run _ · t) (drive_call (M := M.at H e t₀) _ (Sum.inr q : Both) s)).trans ?_
  rw [at_hon', both, eval_map, PMF.map_comp]; rfl

variable {L : S.Last} (hl : S.LastLaws L H)

/-- The value of a key. -/
noncomputable def valOf (sk : S.SK) (t x : Bytes) : Option Bytes :=
  (hl.point sk t x).choose.map fun q => L.out q (H q)

theorem gives_evaluate (sk t x) : ∃ l, Gives H (S.evaluate sk t x) (l, valOf hl sk t x) := by
  obtain ⟨-, -, l, _, _, h, -⟩ := (hl.point sk t x).choose_spec
  exact ⟨l, h⟩

theorem gives_verify (sk t x y) :
    ∃ l, Gives H (S.verify sk t x y) (l, decide (valOf hl sk t x = some y)) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, h⟩ := (hl.point sk t x).choose_spec
  exact (h y).imp fun _ h => h.1

variable {i : ℕ} {sk pk} (hk : s.1.keys[i]? = some (some (sk, pk)))
include hk

theorem go_value (tg x : Bytes) : go (β := List Leak × Option Bytes) S H e t₀ cl (toS (.value i tg x)) s t =
    ((S.evaluate sk tg x).eval H).bind fun r => PMF.pure ((([r.1], r.2), s), t) := by
  rw [go_toS]; simp [Scheme.servers, Scheme.onKey, hk, PMF.bind_map, Function.comp_def]

theorem go_check (tg x y : Bytes) : go (β := List Leak × Bool) S H e t₀ cl (toS (.check i tg x y)) s t =
    ((S.verify sk tg x y).eval H).bind fun r => PMF.pure ((([r.1], r.2), s), t) := by
  rw [go_toS]; simp [Scheme.servers, Scheme.onKey, hk, PMF.bind_map, Function.comp_def]

theorem go_eval (tg x : Bytes) : go (β := List Leak × Option Bytes) S H e t₀ cl (toS (.eval i tg x)) s t =
    ((S.blindEval sk tg x).eval H).bind fun r => PMF.pure ((([r.1], r.2), s), t) := by
  rw [go_toS]; simp [Scheme.servers, Scheme.onKey, hk, PMF.bind_map, Function.comp_def]

theorem go_upkeep : go (β := List Leak × Option Bytes) S H e t₀ cl (toS (.upkeep i)) s t =
    ((S.upkeep sk).eval H).bind fun r => PMF.pure ((([r.1], r.2), s), t) := by
  rw [go_toS]; simp [Scheme.servers, Scheme.onKey, hk, PMF.bind_map, Function.comp_def]

theorem go_corrupt : go (β := Option Bytes) S H e t₀ cl (toS (.corrupt i)) s t =
    PMF.pure ((some (S.secret sk), s), t) := by
  rw [go_toS]; simp [Scheme.servers, Scheme.onKey, hk, PMF.bind_map, Function.comp_def]

theorem go_values (tg : Bytes) (xs : List Bytes) : go S H e t₀ cl (values i tg xs) s t =
    PMF.pure ((xs.map (valOf hl sk tg), s), t) := by
  unfold values
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, h⟩ := gives_evaluate hl sk tg x
    simp [List.mapM_cons, go_bind, go_value hk, h, ih, go_pure']

theorem go_checks {n} {o : Own Unit} (hi : o.i = i) (hx : ∀ x ∈ o.xs, (valOf hl sk o.tag x).isSome) :
    go S H e t₀ cl (checks n o (o.xs.map fun x => (valOf hl sk o.tag x).getD [])) s t =
      PMF.pure ((true, s), t) := by
  have : ∀ l : List (Bytes × Bytes), (∀ p ∈ l, valOf hl sk o.tag p.1 = some p.2) →
      go S H e t₀ cl (l.mapM fun xy => Prod.snd <$> toS (.check o.i o.tag xy.1 xy.2)) s t =
        PMF.pure ((l.map fun _ => true, s), t) := by
    intro l hp
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨l', h⟩ := gives_verify hl sk o.tag p.1 p.2
      subst hi
      simp [List.mapM_cons, go_bind, go_check hk, h, ih fun p m => hp p (.tail _ m), go_pure', hp p (.head _)]
  rw [checks, go_map, this]
  · simp
  · intro p m
    have m := List.mem_of_mem_take m
    have z := List.zip_map' (f := id) (g := fun x => (valOf hl sk o.tag x).getD []) (l := o.xs)
    rw [List.map_id] at z
    obtain ⟨a, m', rfl⟩ := List.mem_map.1 (z ▸ m)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hx a m')
    simp [hy]

end Sylvanite.Final.Uc.Wrap
