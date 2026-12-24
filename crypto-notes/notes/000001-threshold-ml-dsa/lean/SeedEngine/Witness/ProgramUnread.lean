import SeedEngine.Witness.ProgramBundled
import SeedEngine.Proof.Game.MendHides
/-! # The functionality does not read bundles

Let each program of a profile get any bundles. A run against the functionality for the new profile is a run against that for the old
one, in which the known streams of a program are those that were named for its form with bundles. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Game.Hide

variable {G : Setting} [G.Chosen] (bundle : G.Program → G.Place → Option G.Bundle)
  (pack : G.Program → (p : G.Place) → (b : G.Bundle) → (G.kind (G.sort p)).Pack (G.carrier b))

/-- A program with its bundles. -/
def packing (P : G.Program) : G.Program := bundled P (bundle P) (pack P)

/-- The profile whose programs have bundles. -/
def packedProfile (X : G.Profile) : G.Profile :=
  { X with parse := fun x => (X.parse x).map fun y => { y with prog := packing bundle pack y.prog } }

/-- Known streams are named for the programs with bundles, and all other calls go on. -/
def renamed : (c : G.Both) → Prog G.Both (Both.Ans G) (Both.Ans G c)
  | .inr (.fix k) => call (R := Both.Ans G) (.inr (.fix fun P => k (packing bundle pack P)))
  | c => call c

namespace Unread

/-- A record with bundles. -/
def record (B : G.Record) : G.Record := { B with req := { B.req with prog := packing bundle pack B.req.prog } }

/-- A state with bundles and the known streams `k`. -/
def lift (s : G.Func) (k : Option (G.Program → G.Dg → G.Sets → G.Stream)) : G.Func :=
  { s with
    known := k
    went := fun i n => (s.went i n).map fun y => (packing bundle pack y.1, y.2)
    records := fun r => (s.records r).map (record bundle pack) }

/-- The first state is the second with bundles. -/
def Lifts (s' s : G.Func) : Prop := ∃ k, s' = lift bundle pack s k ∧ s.known = k.map fun k P => k (packing bundle pack P)

/-- The same answer, and related states. -/
abbrev Next {β : Type} (r r' : β × G.Func) : Prop := r.1 = r'.1 ∧ Lifts bundle pack r.2 r'.2

variable {bundle pack} {s : G.Func} {k : Option (G.Program → G.Dg → G.Sets → G.Stream)}

theorem streams_eq (e : s.known = k.map fun k P => k (packing bundle pack P)) (P rid) :
    (lift bundle pack s k).streams (packing bundle pack P) rid = s.streams P rid := by
  cases k <;> simp only [Func.streams, lift, e] <;> rfl

omit [G.Chosen] in
theorem note_eq (rid B) : (lift bundle pack s k).note rid (record bundle pack B) = lift bundle pack (s.note rid B) k := by
  simp only [Func.note, lift]
  congr 1
  funext r
  by_cases h : r = rid
  · subst h; simp
  · simp [h]

theorem run_eq (B : G.Record) (t x) : (record bundle pack B).run t x = B.run t x := bundled_run ..

theorem allows_eq (B : G.Record) (t x e) : (record bundle pack B).Allows t x e = B.Allows t x e := by
  simp only [Record.Allows, run_eq]
  rfl

theorem outputs_eq (B : G.Record) (t x rid) : (record bundle pack B).outputs t x rid = B.outputs t x rid := by
  unfold Record.outputs
  rw [run_eq]
  rfl

theorem result_eq (B : G.Record) (t x rid i g got y) :
    (record bundle pack B).result t x rid i g got y = B.result t x rid i g got y := by
  simp only [Record.result, run_eq]
  rfl

theorem enter_eq (B : G.Record) (t x i r e y o u) : (record bundle pack B).enter t x i r e y o u =
    ((B.enter t x i r e y o u).1, record bundle pack (B.enter t x i r e y o u).2) := by
  have d : ∀ a, (fun p => match B.req.prog.role p with
      | .sum .. => (record bundle pack B).shownTerms t x i r a o u p
      | _ => 0 : G.Replies) = fun p => match B.req.prog.role p with | .sum .. => B.shownTerms t x i r a o u p | _ => 0 := fun a => by
    funext p
    split
    · rename_i h
      have : (record bundle pack B).req.prog.senders (.prog p) = B.req.prog.senders (.prog p) := by
        simp only [Program.senders, record, packing, bundled, h]
      simp only [Record.shownTerms, this, run_eq]
      rfl
    · rfl
  unfold Record.enter
  extract_lets P₁ o₁ a₁ d₁ l₁ P₂ o₂ a₂ d₂ l₂
  have : d₁ = d₂ := d _
  clear_value d₁
  subst this
  rfl

variable (X : G.Profile)

theorem user_step (c : G.User) {s' s} (h : Lifts bundle pack s' s) :
    Twin (Next bundle pack) (user (packedProfile bundle pack X) c s') (user X c s) := by
  obtain ⟨k, rfl, e⟩ := h
  cases c with
  | store => exact .ret ⟨rfl, k, rfl, e⟩
  | give => exact .ret ⟨rfl, k, rfl, e⟩
  | result => exact .ret ⟨rfl, k, rfl, e⟩
  | draw i =>
    have : (lift bundle pack s k).known.isSome = s.known.isSome := by cases k <;> rw [e] <;> rfl
    simp only [user, this]
    split_ifs
    exacts [.draw _ fun _ => .ret ⟨rfl, k, rfl, e⟩, .ret ⟨rfl, k, rfl, e⟩]
  | peek i n late =>
    refine .ret ⟨?_, k, rfl, e⟩
    show ((s.went i n).map _).bind _ = (s.went i n).bind _
    cases s.went i n
    · rfl
    rename_i y
    have : (∃ B, (lift bundle pack s k).records y.2 = some B ∧ B.first.isSome) ↔ ∃ B, s.records y.2 = some B ∧ B.first.isSome := by
      simp [lift, record]
    simp only [Option.map_some, Option.bind_some, streams_eq e, this]
    rfl
  | start i x priv =>
    simp only [user, packedProfile]
    cases X.parse x with
    | none => exact .ret ⟨rfl, k, rfl, e⟩
    | some y =>
      simp only [Option.map_some]
      split_ifs with a b b
      · refine .ask _ fun rid => .ret ?_
        let B₀ : G.Record := ⟨x, y, fun k c => ((y.prog.reads k c).bind fun _ =>
          ((s.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0, s.store.at none, fun _ => none, 0, 0,
          fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
        have r : ((lift bundle pack s k).records rid).getD (record bundle pack B₀) = record bundle pack ((s.records rid).getD B₀) := by
          simp only [lift]; cases s.records rid <;> rfl
        erw [r]
        generalize (s.records rid).getD B₀ = B
        by_cases c : B.x = x ∧ B.priv i = none
        · rw [if_pos c, if_pos (by exact c)]
          exact ⟨rfl, k, congrArg (fun z : G.Func => { z with stand := put s.stand i (s.count i) (.joined rid) })
            (note_eq (s := { s with salt := update s.salt i none }) rid { B with priv := update B.priv i (some priv) }), e⟩
        · rw [if_neg c, if_neg (by exact c)]
          exact ⟨rfl, k, rfl, e⟩
      · exact absurd a b
      · exact absurd b a
      · exact .ret ⟨rfl, k, rfl, e⟩

variable {M M' : G.Program → G.Matching} (hM : ∀ P, M' (packing bundle pack P) = M P)
include hM

theorem adversary_step (c : G.Adv) {s' s} (h : Lifts bundle pack s' s) (hc : ∀ k, c ≠ .fix k) :
    Twin (Next bundle pack) (adversary M' c s') (adversary M c s) := by
  obtain ⟨k, rfl, e⟩ := h
  cases c with
  | fix k => exact absurd rfl (hc k)
  | hash z => exact .ask _ fun _ => .ret ⟨rfl, k, rfl, e⟩
  | points => exact .ret ⟨rfl, k, rfl, e⟩
  | go i n =>
    refine .ret ⟨rfl, k, ?_, ?_⟩ <;> simp only [lift] <;> cases s.stand i n <;> try first | rfl | exact e
    all_goals
      rename_i rid
      dsimp only
      cases s.records rid <;> try first | rfl | exact e
      rename_i B
      by_cases c : B.Joined
    · simp only [Option.map_some, if_pos c, if_pos (show (record bundle pack B).Joined from c)]
      congr 1
      funext j m
      simp only [put, update_apply]
      split_ifs with c
      · simp only [update_apply]
        split_ifs
        exacts [rfl, c ▸ rfl]
      · rfl
    · simp only [Option.map_some, if_neg c, if_neg (show ¬ (record bundle pack B).Joined from c)]
    · simp only [if_pos c]; exact e
    · simp only [if_neg c]; exact e
  | name rid a =>
    simp only [adversary, show (lift bundle pack s k).records rid = (s.records rid).map (record bundle pack) from rfl]
    cases s.records rid with
    | none => exact .ret ⟨rfl, k, rfl, e⟩
    | some B =>
      by_cases c : B.Joined ∧ B.stage < B.req.prog.span
      · simp only [Option.map_some]
        rw [if_pos c, if_pos (by exact c)]
        exact .ret ⟨rfl, k, note_eq rid { B with
          named := fun p => if B.req.prog.round p = B.stage + 1 ∧ B.req.prog.target p = none then a p else B.named p
          stage := B.stage + 1 }, e⟩
      · simp only [Option.map_some]
        rw [if_neg c, if_neg (by exact c)]
        exact .ret ⟨rfl, k, rfl, e⟩
  | «show» rid places =>
    refine .ret ⟨funext fun p => ?_, k, rfl, e⟩
    simp only [show (lift bundle pack s k).records rid = (s.records rid).map (record bundle pack) from rfl]
    cases s.records rid with
    | none => rfl
    | some B =>
      have st : (lift bundle pack s k).streams (record bundle pack B).req.prog rid = s.streams B.req.prog rid := streams_eq e ..
      simp only [Option.map_some, st, run_eq]
      rfl
  | enter i n a o =>
    simp only [adversary, show (lift bundle pack s k).stand = s.stand from rfl, show (lift bundle pack s k).entry = s.entry from rfl]
    cases s.stand i n <;> cases s.entry i n <;> try exact .ret ⟨rfl, k, rfl, e⟩
    rename_i rid r y
    simp only [show (lift bundle pack s k).records rid = (s.records rid).map (record bundle pack) from rfl]
    cases s.records rid with
    | none => exact .ret ⟨rfl, k, rfl, e⟩
    | some B =>
      have st : (lift bundle pack s k).streams (record bundle pack B).req.prog rid = s.streams B.req.prog rid := streams_eq e ..
      simp only [Option.map_some, show (record bundle pack B).priv = B.priv from rfl]
      cases B.priv i with
      | none => exact .ret ⟨rfl, k, rfl, e⟩
      | some x =>
        dsimp only
        by_cases c : i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1
        · rw [if_pos c, if_pos (by exact c)]
          simp only [st, enter_eq, note_eq]
          exact .draw _ fun u => .ret ⟨rfl, k, rfl, e⟩
        · rw [if_neg c, if_neg (by exact c)]
          exact .ret ⟨rfl, k, rfl, e⟩
  | spoil rid =>
    simp only [adversary, show (lift bundle pack s k).records rid = (s.records rid).map (record bundle pack) from rfl]
    cases s.records rid with
    | none => exact .ret ⟨rfl, k, rfl, e⟩
    | some B =>
      have st : (lift bundle pack s k).streams (record bundle pack B).req.prog rid = s.streams B.req.prog rid := streams_eq e ..
      have m : M' (record bundle pack B).req.prog = M B.req.prog := hM _
      simp only [Option.map_some, st, m]
      by_cases c : ¬ B.req.prog.Sealed ∧ B.Joined ∧ B.first = none
      · rw [if_pos c, if_pos (by exact c)]
        exact .ret ⟨rfl, k, note_eq rid { B with spoiled := True }, e⟩
      · rw [if_neg c, if_neg (by exact c)]
        exact .ret ⟨rfl, k, rfl, e⟩
  | judge i n o =>
    simp only [adversary, show (lift bundle pack s k).stand = s.stand from rfl]
    cases s.stand i n <;> rcases o with _ | ⟨g, a, got, y⟩ <;> try exact .ret ⟨rfl, k, rfl, e⟩
    rename_i rid r
    simp only [show (lift bundle pack s k).records rid = (s.records rid).map (record bundle pack) from rfl]
    cases s.records rid with
    | none => exact .ret ⟨rfl, k, rfl, e⟩
    | some B =>
      have st : (lift bundle pack s k).streams (record bundle pack B).req.prog rid = s.streams B.req.prog rid := streams_eq e ..
      simp only [Option.map_some, show (record bundle pack B).priv = B.priv from rfl]
      cases B.priv i with
      | none => exact .ret ⟨rfl, k, rfl, e⟩
      | some x =>
        simp only [st, allows_eq, result_eq, outputs_eq]
        by_cases c : B.Allows (s.streams B.req.prog rid) x a ∧ (B.first.elim (s.made g = none) fun a => a.1 = g)
        · rw [if_pos c, if_pos (by exact c)]
          refine .ret ⟨rfl, k, ?_, e⟩
          have := note_eq (bundle := bundle) (pack := pack) (s := s) (k := k) rid { B with first := some (g, (B.first.map (·.2)).getD y) }
          exact congrArg (fun z : G.Func => ({ z with
            stand := put s.stand i n (.passed (B.result (s.streams B.req.prog rid) x rid i g got ((B.first.map (·.2)).getD y)))
            made := update s.made g (some (B.outputs (s.streams B.req.prog rid) x rid))
            holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) } : G.Func)) this
        · rw [if_neg c, if_neg (by exact c)]
          exact .ret ⟨rfl, k, rfl, e⟩

end Unread
open Unread

variable {bundle pack}

/-- **The functionality does not read bundles.** -/
theorem func_packed (X : G.Profile) {M M' : G.Program → G.Matching} (hM : ∀ P, M' (packing bundle pack P) = M P) {α : Type}
    (A : Prog G.Both (Both.Ans G) α) : (func (packedProfile bundle pack X) M').law A = (func X M).law (A.via (renamed bundle pack)) := by
  let host (X : G.Profile) (M : G.Program → G.Matching) : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func)
    | .inl c => user X c
    | .inr c => adversary M c
  have law (X : G.Profile) (M : G.Program → G.Matching) (A : Prog G.Both (Both.Ans G) α) : (func X M).law A =
      (func X M).start.bind fun s => (lawWith G.oracle.answer (Prod.fst <$> A.serve (host X M) s.1) s.2).map Prod.fst := by
    refine congrArg (func X M).start.bind (funext fun s => ext_mean fun φ => ?_)
    rw [mean_map, mean_map, mean_lawWith_map, mean_lawWith_serve]
    rfl
  rw [law, law]
  refine bind_congr_support _ fun s hs => ?_
  obtain ⟨t, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [serve_via]
  refine congrArg (fun p => (lawWith G.oracle.answer p T).map Prod.fst) ((Twin.serve (T := Lifts bundle pack) (o := fun _ => false)
    (fun c u u' _ h => ?_) (.none A 0) (by exact ⟨none, rfl, rfl⟩)).map (T' := Eq) fun _ _ => id).eq
  rcases c with c | c
  · exact (serve_call ..).symm ▸ user_step X c h
  · by_cases f : ∃ k, c = .fix k
    · obtain ⟨k, rfl⟩ := f
      obtain ⟨k', rfl, e⟩ := h
      exact .ret ⟨rfl, some (k'.getD k), rfl, by cases k' <;> simp only [e] <;> rfl⟩
    · have : renamed bundle pack (.inr c) = call (R := Both.Ans G) (.inr c) := by
        cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ f
      rw [this, serve_call]
      exact adversary_step hM c h fun k e => f ⟨k, e⟩

end SeedEngine.Witness
