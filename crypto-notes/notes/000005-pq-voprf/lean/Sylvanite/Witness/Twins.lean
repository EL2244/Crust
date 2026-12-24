import Sylvanite.Witness.ServerSuites
/-!
The games with many keys and with leakage can be won once the scheme is weakened: when the derivation ignores its label, by
corrupting another key; when KeyGen leaks its key, from the leakage.
-/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.Twins
open Final Final.Model Final.Scheme Omu Witness.Live Privacy Bridge
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- Every label gives the master as the seed. -/
@[reducible] def twin : Scheme Q R Leak := { S with derive := fun m _ => pure m }

/-- Names the value of `x` under `sk` for key 0. -/
def claim {L} (sk : S.SK) (t x : Bytes) : M.Adv Srv (Srv.Ans L) Forgery :=
  (fun y => (0, t, y.2.toList.map (x, ·))) <$> alone (hon (S.evaluate sk t x))

/-- Makes two keys under one master, corrupts the second, reads its seed and forges under the first. -/
def thief (seedOf : Bytes → Bytes) (t x : Bytes) : M.Adv Srv (Srv.Ans Leak) Forgery := do
  let _ ← call (RG := Srv.Ans Leak) (.key (some (0, [0])))
  let _ ← call (RG := Srv.Ans Leak) (.key (some (0, [1])))
  let some b ← call (RG := Srv.Ans Leak) (.corrupt 1) | pure (0, t, [])
  let some k := (← alone (hon (S.keyGen (seedOf b)))).2 | pure (0, t, [])
  claim S k.1 t x

/-- KeyGen shows its key. -/
@[reducible] def loud : Scheme Q R (Option S.SK) :=
  { S.mapLeak fun _ => none with keyGen := fun s => (fun o => (o.2.map Prod.fst, o.2)) <$> S.keyGen s }

def listener (t x : Bytes) : M.Adv Srv (Srv.Ans (Option S.SK)) Forgery := do
  let [some sk] := (← call (RG := Srv.Ans (Option S.SK)) (.key none)).1 | pure (0, t, [])
  claim S sk t x

theorem sure {L σ} {p : PMF (L × Bool)} (w : p.map Prod.snd = PMF.pure true) (st : σ) :
    (∑' a : Bool × σ, if a.1 = true then (p.map fun b => (b.2, st)) a else 0) = 1 := by
  refine Eq.trans (by rw [Pr_eq_tsum]; congr!) (?_ : Pr (p.map fun b => (b.2, st)) (·.1 = true) = 1)
  rw [Pr_map, ← Pr_map p Prod.snd (· = true), w, pr_true_eq]; simp

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {S} (hl : ∀ H, Laws S H) {t x : Bytes}
include hl

theorem thief_wins (hm : S.master = S.seed) {seedOf} (hk : ∀ H, ∀ s ∈ S.seed.support, ∃ o, Gives H (S.keyGen s) o ∧
      ∀ k ∈ o.2, seedOf (S.secret k.1) = s) :
    onKey S (fun sk _ => (·.2.isSome) <$> S.evaluate sk t x) ≤ (twin S).omuAdv (thief (M := rom Q R) S seedOf t x) := by
  classical
  rw [omuAdv, real, rom_run, onKey, ← pr_true_eq, ← pr_true_eq]
  refine ro_le_of_eval _ fun H _ => ?_
  have r0 : ro (fun _ : ℕ => S.master) 0 [] = S.seed.map fun m => (m, [⟨0, m⟩]) := by rw [hm]; rfl
  have r1 : ∀ m, ro (fun _ : ℕ => S.master) 0 [⟨0, m⟩] = PMF.pure (m, [⟨0, m⟩]) := fun _ => rfl
  simp only [omu, thief, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call, servers, newSeed, List.not_mem_nil, if_false,
    map_bind, bind_map_left, bind_assoc, down_bind, down_hon, eval_bind, eval_coin, r0, pr_bind_ex, ex_map]
  refine ex_mono _ fun s hs => ?_
  obtain ⟨⟨l, _ | ⟨sk, pk⟩⟩, g, e⟩ := hk H s hs <;> rw [Gives] at g
  · rw [g, ex_pure]; exact (pr_eq_zero (by simp)).trans_le zero_le
  obtain ⟨⟨l', _ | y⟩, v⟩ := (hl H).evaluate sk t x <;> rw [Gives] at v
  · rw [g, ex_pure]; exact (pr_eq_zero (by simp [v, PMF.pure_map])).trans_le zero_le
  have w := (hl H).verifies sk t x y
  have e : seedOf (S.secret sk) = s := e _ rfl
  refine (ex_le_of_le _ fun _ _ => Pr_le_one ..).trans (ge_of_eq ?_)
  simp [g, r1, Scheme.onKey, e, claim, v, note, OneMore, every, servers, PMF.pure_map, down_bind, down_hon, down_map, ex_pure] at w ⊢
  simpa only [PMF.map_apply] using sure w _

theorem listener_wins :
    onKey S (fun sk _ => (·.2.isSome) <$> S.evaluate sk t x) ≤ (loud S).omuAdv (listener (M := rom Q R) S t x) := by
  classical
  rw [omuAdv, real, rom_run, onKey, ← pr_true_eq, ← pr_true_eq]
  refine ro_le_of_eval _ fun H _ => ?_
  simp only [omu, listener, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call, servers, newSeed,
    map_bind, bind_map_left, bind_assoc, down_bind, down_hon, eval_bind, eval_coin, pr_bind_ex, ex_map, eval_map]
  refine ex_mono _ fun s hs => ex_mono _ ?_
  rintro ⟨l, _ | ⟨sk, pk⟩⟩ -
  · exact (pr_eq_zero (by simp)).trans_le zero_le
  obtain ⟨⟨l', _ | y⟩, v⟩ := (hl H).evaluate sk t x <;> rw [Gives] at v
  · exact (pr_eq_zero (by simp [v, PMF.pure_map])).trans_le zero_le
  have w := (hl H).verifies sk t x y
  refine (Pr_le_one ..).trans (ge_of_eq ?_)
  simp [Scheme.onKey, claim, v, note, OneMore, every, servers, PMF.pure_map, down_bind, down_hon, down_map, mapLeak, ex_pure] at w ⊢
  simpa only [PMF.map_apply] using sure w _

omit hl

/-- The seed in the encoding of a secret key (SPEC 5.4). -/
def seedOf (b : Bytes) : Bytes := (b.drop 2).take num(digestBytes)

variable (s : SuiteId)

theorem seeded (H) : ∀ z ∈ (spec s.setting).seed.support, ∃ o, Gives H ((spec s.setting).keyGen z) o ∧
    ∀ k ∈ o.2, seedOf ((spec s.setting).secret k.1) = z := fun z hz => by
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  have e : Function.partialInv encD (encD d) = some d := Function.partialInv_left encD_injective d
  have a : Always (fun o => ∀ k ∈ o.2, seedOf ((spec s.setting).secret k.1) = encD d) ((spec s.setting).keyGen (encD d)) ∧
      ((spec s.setting).keyGen (encD d)).Det := by
    simp only [spec, withParties, scheme, Scheme.lower, Final.typed, e, attempts]
    refine ⟨((Always.bind (.of_forall (P := fun _ => True) (fun _ => trivial) _) ?_).subst _).subst _,
      det_lower _ (((s.setting.det_keyGen d).map _).bind ?_)⟩
    · rintro ⟨l, _ | ⟨a, k⟩⟩ -
      · exact nofun
      · refine (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ _ e => ?_
        cases e
        simp [seedOf, Consts.encSk, Consts.header]
    · rintro ⟨l, _ | ⟨a, k⟩⟩
      exacts [.pure _, Det.bind (.ask _) fun _ => .pure _]
  obtain ⟨o, h⟩ := a.2.eval_pure H
  exact ⟨o, h, a.1.eval H o (by rw [h]; simp)⟩

/-- In every suite both weakened schemes are broken, without a request, a value or a session. -/
theorem broken {t x} (h : Allowed 1 s.tagged t [x]) :
    1 - 1 / 2 ^ 70 ≤ (twin (spec s.setting)).omuAdv (thief (M := Rom) (spec s.setting) seedOf t x) ∧
    1 - 1 / 2 ^ 70 ≤ (loud (spec s.setting)).omuAdv (listener (M := Rom) (spec s.setting) t x) := by
  have d := (tsub_le_tsub_left (small_of s.err_le).2.2.1 _).trans (defined_one s.setting s.lens (fun _ _ => s.once) h)
  exact ⟨d.trans (thief_wins (laws s.setting s.lens) rfl (seeded s)), d.trans (listener_wins (laws s.setting s.lens))⟩

end Sylvanite.Witness.Twins
