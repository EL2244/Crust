import Sylvanite.Witness.PaidZero
import Sylvanite.Witness.ServerRefuted
import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Uc.DataSealed
import Sylvanite.Spec.Uc.JkxClaims
/-!
The reduction of `Claim.uc` gains nothing by itself: with authenticated responses, the assumption terms of the bound are
zero for every environment that never calls H2, whatever else it does.
-/
open ENNReal
namespace Sylvanite.Witness.UcZero
open Final Final.Model Final.Uc Bridge
open Sylvanite.Comp hiding pure

section
variable {Q A O F Leak Leak' : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O]
  [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F) (bytes : O → Bytes)
  {free : Q → Prop}

theorem any {Q R α} (c : Comp Q R α) : Always (fun _ => True) c := .of_forall (fun _ => trivial) c

/-- The books of the functionality and the two flags are those of `s`. -/
def Same (s s' : Books F) : Prop := s'.f = s.f ∧ s'.short = s.short ∧ s'.dead = s.dead

omit [Fintype O] [Nonempty O] in
theorem out_same (n p ref δ) (s : Books F) :
    Always (Same s ·.2) (bookOut (A := A) (Leak := Leak) P bytes n p ref δ s) := by
  unfold bookOut
  dsimp only
  split_ifs
  · exact (any _).map fun _ _ => ⟨rfl, rfl, rfl⟩
  · split <;> exact (any _).map fun _ _ => ⟨rfl, rfl, rfl⟩
  · exact (any _).map fun _ _ => ⟨rfl, rfl, rfl⟩
  · refine (any _).bind fun v _ => ?_
    cases v <;> exact (any _).map fun _ _ => ⟨rfl, rfl, rfl⟩

omit [Fintype O] [Nonempty O] in
theorem outs_same (n i ref t l) (s : Books F) :
    Always (Same s ·.2) (bookOuts (A := A) (Leak := Leak) P bytes n i ref t l s) := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a l ih => exact (out_same P bytes ..).bind fun o h => (ih _).map fun _ h' =>
      ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

omit [Fintype O] [Nonempty O] in
theorem value_same (i ref t x) (s : Books F) :
    Always (Same s ·.2) (bookValue (A := A) (Leak := Leak) P bytes i ref t x s) := by
  refine (any _).bind fun ⟨_, ok⟩ _ => ?_
  cases ok
  exacts [⟨rfl, rfl, rfl⟩, (out_same P bytes ..).map fun _ h => h]

/-- The filter and the forger have noted the same keys, sessions and answers. -/
def Link (c : Wire) (f : Uc.Fn) : Prop := c.keys = f.keys ∧ c.held = f.held ∧
  c.sessions = f.sessions.map (Option.map fun e => (e.ref, e.tag, e.req)) ∧ c.answers = f.answers

/-- No ticket was missing. -/
def Fine (c : Wire) (s : Books F) : Prop := s.short = none ∧ (s.dead ∨ Link c s.f)

omit [Fintype O] [Nonempty O] in
theorem call_fine (φ : Leak → Leak') (lim n m) (q : Call free) {c : Wire} {s : Books F} (h : s.short = none)
    (l : Link c s.f) (hq : ∀ j r, q = .cli (.finish j r) → ¬ c.alters j r) :
    Always (fun o => Fine (c.note q (q.relabel φ o.1)) o.2) (bookCall P bytes lim n m q s) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := id l
  have same : ∀ {s' : Books F}, Same s s' → Fine c s' := fun e => ⟨e.2.1.trans h, .inr (e.1 ▸ l)⟩
  rcases q with _ | _ | _ | _ | ⟨i, t, req⟩ | _ | _ | (ld | ⟨k, t, xs⟩ | ⟨j, resp⟩) <;> simp only [bookCall]
  · exact (any _).map fun _ _ => ⟨h, .inr l⟩
  · refine (any _).bind fun ⟨_, r⟩ _ => ?_
    cases r
    · exact ⟨h, .inr ⟨congrArg (· ++ _) k₁, k₂, k₃, k₄⟩⟩
    · exact (any _).bind fun _ _ => ⟨h, .inr ⟨congrArg (· ++ _) k₁, k₂, k₃, k₄⟩⟩
  · split_ifs
    exacts [⟨h, .inr l⟩, (any _).map fun _ _ => ⟨h, .inr l⟩]
  · exact (any _).map fun _ _ => ⟨h, .inr l⟩
  · refine (any _).map fun ⟨_, r⟩ _ => ?_
    cases r
    · exact ⟨h, .inr l⟩
    · refine ⟨h, .inr ?_⟩
      simp only [Option.elim, Fn.grant]
      split_ifs <;> exact ⟨k₁, k₂, k₃, congrArg (_ :: ·) k₄⟩
  · split
    exacts [⟨h, .inr l⟩, (value_same P bytes ..).map fun _ e => same e]
  · split
    exacts [⟨h, .inr l⟩, (value_same P bytes ..).bind fun _ e => (any _).map fun _ _ => same e]
  · split_ifs
    exacts [⟨h, .inr ⟨k₁, congrArg (· ++ _) k₂, k₃, k₄⟩⟩,
      (any _).map fun _ _ => ⟨h, .inr ⟨k₁, congrArg (· ++ _) k₂, k₃, k₄⟩⟩]
  · split
    · rename_i ref _ e _
      have : ∀ r : List Leak × Option Bytes, Link (c.note (R := fun _ => A) (free := free) (.cli (.start k t xs))
          (r.1.map φ, r.2)) { s.f with sessions := s.f.sessions ++ [r.2.map (⟨ref, t, ·, xs, true⟩)] } := fun r =>
        ⟨k₁, k₂, by cases r.2 <;> simp [Wire.note, k₂, k₃, e], k₄⟩
      split <;> exact (any _).bind fun r _ => ⟨h, .inr (this r)⟩
    · exact ⟨h, .inr ⟨k₁, k₂, by simp [Wire.note, k₃, Call.relabel, Cli.relabel], k₄⟩⟩
  · have l' : ∀ r {f : Uc.Fn}, Link c f → Link (c.note (R := fun _ => A) (Leak := Leak') (free := free) (.cli (.finish j resp)) r) f :=
      fun _ _ l => l
    split; swap
    · exact ⟨h, .inr l⟩
    rename_i e _ he _
    split
    · exact ⟨h, .inr l⟩
    have l₁ : Link c { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) } := by
      refine ⟨k₁, k₂, ?_, k₄⟩
      rw [k₃, List.map_set]
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_set]
      split_ifs with a b
      · subst a
        rcases g : s.f.sessions[j]? with _ | x <;> simp [g] at he
        simp [g, he]
      · simpa [← a] using b
      · rfl
    split
    · exact (any _).map fun r _ => by split_ifs <;> exact ⟨h, .inr l₁⟩
    rename_i i hi
    refine (any _).bind fun ⟨_, d⟩ _ => ?_
    rcases d with _ | d
    · exact ⟨h, .inr l₁⟩
    have : Fn.served S.reqId { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) } i e.tag
        (S.reqId e.req) := by
      have a := hq j resp rfl
      have b : c.sessions[j]?.join = some (e.ref, e.tag, e.req) := by
        rcases g : s.f.sessions[j]? with _ | x <;> simp [g] at he
        simp [k₃, g, he]
      simp only [Wire.alters, b, Option.any_some, k₁, show s.f.keys.idxOf? (some e.ref) = some i from hi, k₄,
        decide_eq_true_eq, not_or, not_not] at a
      exact List.any_eq_true.2 ⟨_, a.2, by simp⟩
    dsimp only
    rw [if_pos this]
    split_ifs
    · exact (outs_same P bytes ..).map fun _ x => ⟨x.2.1.trans h, .inr (x.1 ▸ l₁)⟩
    · exact ⟨h, .inl rfl⟩
    · exact (outs_same P bytes ..).map fun _ x => ⟨x.2.1.trans h, .inr (x.1 ▸ l₁)⟩

/-- Calls of H2. -/
def loud : (Empty ⊕ Q) ⊕ Call free → ℕ
  | .inl (.inr q) => if (P.read q).isSome then 1 else 0
  | _ => 0

omit [Fintype O] [Nonempty O] in
theorem books_fine {α} (φ : Leak → Leak') (lim n m) {E : Env (rom Q fun _ => A) free Leak' α}
    (h : E.Cost (loud P) 0) :
    Always (·.short = none) (books P bytes lim n m (seeing (Call.relabel φ) (sealed 0 E))) := by
  have one : ∀ (q : Call free) (c : Wire) (s : Books F), Fine c s → (∀ j r, q = .cli (.finish j r) → ¬ c.alters j r) →
      Always (fun o => Fine (c.note q (q.relabel φ o.1)) o.2) (bookStep P bytes lim n m (.inr q) s) := by
    intro q c s g hq
    simp only [bookStep]; split_ifs with o
    · exact ⟨g.1, .inl (by simpa [Books.over, g.1] using o)⟩
    · exact call_fine P bytes φ lim n m q g.1 (g.2.resolve_left fun d => o (by simp [Books.over, d])) hq
  rw [books, seeing, sealed, sim_subst, sim_map, wrap_eq, sim_sim]
  refine Always.map (P := (·.2.short = none)) (Always.map (P := (·.2.short = none)) (Always.map
    (P := fun o => Fine o.2.1 o.2.2) ?_ fun _ x => x.1) fun _ x => x) fun _ x => x
  generalize hs : (({} : Wire), ({} : Books F)) = s
  have g : Fine s.1 s.2 := hs ▸ ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  clear hs
  induction E generalizing s with
  | pure a => exact g
  | sample p k ih => exact fun b _ => ih b (h.of_sample b) s g
  | query q k ih =>
    refine Always.bind (P := fun o => Fine o.2.1 o.2.2) ?_ fun o x => ih _ ((h.of_query.2 _).mono (by omega)) _ x
    refine Always.map (P := fun o => Fine o.1.2 o.2) ?_ fun _ x => x
    rcases q with (e | q) | q
    · exact e.elim
    · have : P.read q = none := by simpa [loud] using h.of_query.1
      simp only [wrapH, sim_map]
      refine Always.map (P := (·.2 = s.2)) ?_ fun _ x => x ▸ g
      erw [alone_ask, sim_ask]
      dsimp only
      erw [alone_ask, sim_ask]
      simp only [bookStep, bookHash, this]
      split_ifs
      exacts [rfl, (any _).map fun _ _ => rfl]
    · have pass : (∀ j r, q = .cli (.finish j r) → ¬ s.1.alters j r) → Always (fun o => Fine o.1.2 o.2)
          ((((fun r => (r, s.1.note q r)) <$> call (RG := Call.Ans _ Leak') q : Env (rom Q fun _ => A) free Leak' _)).sim
            (fun q t => Comp.sim (bookStep P bytes lim n m) (match q with
              | .inl q => alone (Comp.ask q)
              | .inr q => Call.relabel φ q <$> call q) t) s.2) := fun hq => by
        simp only [call, sim_map, sim_ask]
        exact ((one q s.1 s.2 g hq).map fun _ x => x).map fun _ x => x
      rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | ⟨j, r⟩)
      case cli.finish =>
        simp only [wrapH, Wire.step]; split_ifs with c
        · exact g
        · exact pass fun _ _ e a => by cases e; exact c ⟨a, Nat.zero_le _⟩
      all_goals exact pass nofun

theorem always_sim {G G' σ α : Type} {RG : G → Type} {RG' : G' → Type} {p : α → Prop} {c : Comp G RG α}
    (h : Always p c) (k : ∀ q, σ → Comp G' RG' (RG q × σ)) (s : σ) : Always (p ·.1) (c.sim k s) := by
  induction c generalizing s with
  | pure a => exact h
  | query q c ih => exact (any _).bind fun o _ => ih _ (h _) _
  | sample d c ih => exact fun b m => ih b (h b m) s

theorem forger_empty {α} (T) (φ : Leak → Leak') (lim n m) {E : Env (rom Q fun _ => A) free Leak' α}
    (h : E.Cost (loud P) 0) :
    Always (·.2.2 = []) (forger P bytes T lim n m (seeing (Call.relabel φ) (sealed 0 E))) := by
  refine (always_sim (always_sim (always_sim (books_fine P bytes φ lim n m h) _ _) _ _) _ _).bind ?_
  rintro ⟨⟨⟨b, d⟩, _, _⟩, _⟩ (e : b.short = none)
  simp only [e]; rfl
end

/-- **The assumption terms of the bound are zero** for such an environment, in every suite. -/
theorem sealed_zero (s : SuiteId) {free} (lim qH m) {E : Env Rom free (Option Bool) Bool}
    (h : E.Cost (loud s.row.D.ucShape) 0) :
    assumed (against s.row.setup (s.row.D.ucRed Impl.Code.noAttempt lim 1 qH m (sealed 0 E))) = 0 :=
  manyKeys_zero s.D s.codec_ok.tag s.serverCores.eta (misses_of_empty
    (((always_sim (forger_empty _ _ _ _ lim qH m h) _ _).map fun _ x => x).subst _))

set_option exponentiation.threshold 512 in
/-- For such an environment the bound is at most 2^-51 at one key, 2^40 sessions and `T = 2^138`, which admits 2^128 hash calls. -/
theorem sealed_small (s : SuiteId) {free} (lim qH) {E : Env Rom free (Option Bool) Bool}
    (h : E.Cost (loud s.row.D.ucShape) 0) : let n : Count := ⟨2 ^ 128, 1, 0, 2 ^ 40, 2 ^ 40, 2 ^ 40, 0, 0, 2 ^ 40, 2 ^ 40, 2 ^ 40⟩
    ucWork n 0 0 ≤ 2 ^ 138 ∧
      bound s.row.setup s.row.plain (s.row.D.ucRed Impl.Code.noAttempt lim 1 qH 0 (sealed 0 E)) n (2 ^ 138) ≤ 1 / 2 ^ 51 := by
  refine ⟨by decide, ?_⟩
  rw [bound, Numbers.server, sealed_zero s lim qH 0 h, Numbers.client]
  dsimp only
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast,
    toReal_one, toReal_zero]
  cases s <;> norm_num [SuiteId.K, SuiteId.simBits]

set_option exponentiation.threshold 512 in
/-- Fig. 3 at 2^40 sessions and 2^88 hash calls fits the same `T`, and the server fails with probability at most 2^-78. -/
theorem jkx_small (s : SuiteId) : let n : Jkx.Tally := ⟨2 ^ 88, 0, 2 ^ 40, 2 ^ 40, 2 ^ 40, 2 ^ 40⟩
    ucWork n.count n.free n.resp ≤ 2 ^ 138 ∧ n.count.key = 1 ∧ n.count.start = 2 ^ 40 ∧
      s.runFails 0 (2 ^ 42) + (n.calls : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 3) ≤ 1 / 2 ^ 78 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  simp only [SuiteId.runFails, Jkx.Tally.calls, ← one_div]
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one]
  cases s <;> norm_num [SuiteId.runBits, SuiteId.blindBits, SuiteId.tagBits]

end Sylvanite.Witness.UcZero
