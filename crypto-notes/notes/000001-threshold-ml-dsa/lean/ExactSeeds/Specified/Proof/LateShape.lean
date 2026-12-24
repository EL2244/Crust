import ExactSeeds.Specified.Proof.LatePot
import SeedEngine.Specified.Proof.RealCountsLayer
import SeedEngine.Specified.Proof.WorkCountsActs
/-! The forms in which the layer over the honest parties answers a call. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof.Later
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Proof SeedEngine.Specified.Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type} (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (g : S.long.Streams)

/-- The layer. A read under a known key takes the pages as they stand, if now is true, and else as they stood when keys were named. -/
def lay (now : Bool) (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) : (c : S.Act) → Notes S → Prog G.Call (Call.Ans G) (c.Ans × Notes S)
  | .read a x, s => pure (Specified.given C F (if now then s.2.1.1 else s.2.2.elim s.2.1.1 Prod.snd) g
      ((s.2.2.map Prod.fst).getD (Classical.arbitrary _)) (.inr (a, x)), s)
  | c, s => layer X I C F d g c s
theorem lay_true (d) : lay X I C F g true d = layer X I C F d g := by
  funext c s; cases c <;> rfl
/-- The layer over the honest parties. -/
def comp (now : Bool) (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (c : S.Act) (u : Notes S × G.Real) :
    Prog G.Hash (Hash.Ans G) (c.Ans × Notes S × G.Real) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lay X I C F g now d c u.1).serve (engine X) u.2

/-- The first coin whose keys a call asks. -/
def point : S.Act → Option (G.Dg × G.K.Λ)
  | .hash (.inr (.first rid o)) => some (rid, o)
  | .run (.hash (.coin rid false o)) => some (rid, o)
  | _ => none
/-- The calls that may bring a name or keys. -/
def marked : S.Act → Bool
  | .hash _ | .run (.start ..) => true
  | _ => false
/-- A call of the hash in typed form. -/
def typed : S.Act → Bool
  | .run (.hash _) => true
  | _ => false
/-- The names so far, after a call. -/
def grow (D : Set G.Dg) : (c : S.Act) → c.Ans → Set G.Dg
  | .run (.start ..), some a => insert a.1 D
  | _, _ => D
/-- The calls of the engine that may ask for a name. -/
def naming : G.Call → Bool
  | .start .. | .hash (.name _) => true
  | _ => false

theorem subset_grow (D : Set G.Dg) (c : S.Act) (a : c.Ans) : D ⊆ grow D c a := by
  unfold grow
  split
  exacts [Set.subset_insert _ _, Set.Subset.rfl]

theorem engine_names (c : G.Call) (s : G.Real) : (engine X c s).Calls isName (1 * (naming c).toNat) := by
  have ha (z : G.Hash) (h : ∀ x, z ≠ .name x) : (call (R := Hash.Ans G) z).Calls isName 0 :=
    .call_zero (by cases z <;> first | rfl | exact absurd rfl (h _)) _
  have send (L : G.Live) (t j y) : (L.send X t j y).Calls isName 0 := by
    unfold Live.send
    dsimp only
    exact .ite (.ite (free_seq (.map (grow_free ha _ _ (fun _ _ => .pure _ _) _)) fun _ => trivial) trivial) trivial
  cases c with
  | hash z => cases z <;> exact .map (.call _)
  | draw i => exact .ite (.map (.sample _ _)) trivial
  | start i x priv =>
    simp only [engine]
    split
    exacts [trivial, .ite (.bind (b := 0) (.call_one _) fun _ => trivial) trivial]
  | join i k y entry =>
    simp only [engine]
    split
    exacts [.ite (free_seq (send ..) fun _ => trivial) trivial, trivial]
  | reply i k e entry =>
    simp only [engine]
    split
    · refine .ite (free_seq (advance_free ha ..) fun o => ?_) trivial
      cases o
      exacts [trivial, free_seq (send ..) fun _ => trivial]
    · trivial
  | aside i k p y => simp only [engine]; split <;> trivial
  | verdict i k y =>
    simp only [engine]
    split
    exacts [.ite trivial trivial, trivial]
  | _ => trivial

theorem watch_names (c : G.Call) (w : Watch G) : (watch X c w).Calls naming (1 * (naming c).toNat) := by
  cases c with
  | reply i n e y =>
    refine free_seq (.call_zero rfl _) fun a => ?_
    split
    · exact .ite (.map (.call_zero rfl _)) trivial
    · trivial
  | _ => exact .map ((Prog.Calls.call _).mono (one_mul _).ge)

theorem step_names (c : G.Call) (d : G.Desk) (w : Watch G) (s : G.Real) :
    (((intake X I c d).serve (watch X) w).serve (engine X) s).Calls isName (naming c).toNat :=
  (Prog.Calls.serve (engine_names X) (Prog.Calls.serve (watch_names X)
    (realIntake_calls (o := naming) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) c d) w) s).mono (by simp)

/-- The name that a start gives stands in the table. -/
theorem start_named (i x priv) (s : G.Real) (T : Tab (Hash.Ans G)) :
    ∀ r ∈ (lawWith (ro (Hash.law G)) (engine X (.start i x priv) s) T).support, ∀ a ∈ r.1.1, a.1 ∈ hopsNames r.2 := by
  intro r hr a ha
  simp only [engine] at hr
  split at hr
  · rw [mem_lawWith_pure.1 hr] at ha; cases ha
  split_ifs at hr
  · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hy
    rw [mem_lawWith_pure.1 hr] at ha ⊢
    cases ha
    have : y.1 ∈ (hopsNames y.2 : Set G.Dg) := by rw [hops_names_step hy]; exact Set.mem_insert _ _
    exact this
  · rw [mem_lawWith_pure.1 hr] at ha; cases ha

/-- A call that asks the keys of a first coin lays the pages out. -/
theorem shape_point {c : S.Act} {i : G.Dg × G.K.Λ} (hc : point c = some i) (ht : typed c = false) (u : Notes S × G.Real) :
    marked c = true ∧ (∀ D a, grow D c a = D) ∧ ∃ e : (Fin Y.first.keys → G.Dg) → G.Expansion × G.Tail → c.Ans × Notes S × G.Real,
      (∀ now d, comp X I C F g now d c u = e (d i) <$> call (Hash.coin i.1 false i.2)) ∧
      ∀ κ a, (e κ a).2.1.2.2 = u.1.2.2 ∧ (e κ a).2.1.2.1.1 = bookLay Y.first κ (Y.join.symm a.2) u.1.2.1.1 := by
  rcases c with c | _ | _ | _ | (_ | _ | ⟨rid, o⟩ | _ | _ | _ | _) | _
  case run => cases c <;> first | (cases hc; done) | (cases ht; done)
  all_goals cases hc
  refine ⟨rfl, fun _ _ => rfl, fun κ a => (κ, (u.1.1, (bookLay Y.first κ (Y.join.symm a.2) u.1.2.1.1, u.1.2.1.2), u.1.2.2), u.2),
    fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- All other calls leave pages and named keys as they are, or name keys, or read. -/
theorem shape_other {c : S.Act} (hc : point c = none) (ht : typed c = false) (u : Notes S × G.Real) :
    (∃ p, (∀ now d, comp X I C F g now d c u = p) ∧ p.Calls isName (marked c).toNat ∧
      Common.Leaves (fun r => r.2.1.2.2 = u.1.2.2 ∧ r.2.1.2.1.1 = u.1.2.1.1) p ∧
      ∀ (D : Set G.Dg) T, D ⊆ hopsNames T → ∀ r ∈ (lawWith (ro (Hash.law G)) p T).support, grow D c r.1.1 ⊆ hopsNames r.2) ∨
    (∃ k, c = .fix k) ∨ ∃ a x, c = .read a x := by
  have plain (e : ∀ now d, comp X I C F g now d c u = comp X I C F g true (Classical.arbitrary _) c u)
      (h : (comp X I C F g true (Classical.arbitrary _) c u).Calls isName (marked c).toNat)
      (l : Common.Leaves (fun r => r.2.1.2.2 = u.1.2.2 ∧ r.2.1.2.1.1 = u.1.2.1.1) (comp X I C F g true (Classical.arbitrary _) c u))
      (k : ∀ D a, grow D c a = D) : ∃ p, (∀ now d, comp X I C F g now d c u = p) ∧ p.Calls isName (marked c).toNat ∧
      Common.Leaves (fun r => r.2.1.2.2 = u.1.2.2 ∧ r.2.1.2.1.1 = u.1.2.1.1) p ∧
      ∀ (D : Set G.Dg) T, D ⊆ hopsNames T → ∀ r ∈ (lawWith (ro (Hash.law G)) p T).support, grow D c r.1.1 ⊆ hopsNames r.2 :=
    ⟨_, e, h, l, fun D T hD r hr => by rw [k]; exact hD.trans (coe_subset.2 (names_prog h r hr).1)⟩
  have step (c' : G.Call) {f : (Call.Ans G c' × G.Desk) × Watch G → c.Ans × Notes S} (hf : ∀ r, (f r).2.2 = u.1.2) :
      Common.Leaves (fun r => r.2.1.2.2 = u.1.2.2 ∧ r.2.1.2.1.1 = u.1.2.1.1) ((fun r => (r.1.1, r.1.2, r.2)) <$>
        (f <$> (intake X I c' u.1.1.1).serve (watch X) u.1.1.2).serve (engine X) u.2) := by
    rw [serve_map, Functor.map_map]
    exact Keyed.Proof.Ends.map _ fun r => by simp only [hf, and_self]
  have cnt (c' : G.Call) {f : (Call.Ans G c' × G.Desk) × Watch G → c.Ans × Notes S} (h : naming c' = marked c) :
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (f <$> (intake X I c' u.1.1.1).serve (watch X) u.1.1.2).serve (engine X) u.2 :
        Prog G.Hash (Hash.Ans G) (c.Ans × Notes S × G.Real)).Calls isName (marked c).toNat := by
    rw [serve_map, ← h]
    exact (step_names X I c' _ _ _).map.map
  cases c with
  | fix k => exact .inr (.inl ⟨k, rfl⟩)
  | read a x => exact .inr (.inr ⟨a, x, rfl⟩)
  | draw i z => exact .inl (plain (fun _ _ => rfl) (cnt (.draw i) rfl) (step (.draw i) fun _ => rfl) fun _ _ => rfl)
  | clock i n v =>
    refine .inl (plain (fun _ _ => rfl) ?_ ?_ fun _ _ => rfl) <;> simp only [comp, lay, layer, clocked] <;> split
    any_goals split_ifs
    all_goals first | trivial | exact ⟨rfl, rfl⟩
  | hash z =>
    refine .inl ?_
    rcases z with x | ⟨r, k, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨k, j, i, h, b⟩ | ⟨κ, p⟩ | ⟨b, z⟩
    · exact plain (fun _ _ => rfl) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl⟩) fun _ _ => rfl
    · exact plain (fun _ _ => rfl) ⟨Nat.zero_le _, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl⟩) fun _ _ => rfl
    · cases hc
    · exact plain (fun _ _ => rfl) ⟨Nat.zero_le _, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl⟩) fun _ _ => rfl
    · exact plain (fun _ _ => rfl) ⟨Nat.zero_le _, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl⟩) fun _ _ => rfl
    · exact plain (fun _ _ => rfl) trivial ⟨rfl, rfl⟩ fun _ _ => rfl
    · refine plain (fun _ _ => rfl) ?_ ?_ fun _ _ => rfl <;>
        simp only [comp, lay, layer, serve_call, shelve, Keyed.fetch] <;> split
      exacts [trivial, fun _ => trivial, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩]
  | run c' =>
    refine .inl ?_
    cases c' with
    | hash z => cases ht
    | fix k => exact plain (fun _ _ => rfl) trivial ⟨rfl, rfl⟩ fun _ _ => rfl
    | draw i => exact plain (fun _ _ => rfl) trivial ⟨rfl, rfl⟩ fun _ _ => rfl
    | start i x priv =>
      refine ⟨comp X I C F g true (Classical.arbitrary _) (.run (.start i x priv)) u, fun _ _ => rfl, cnt (.start i x priv) rfl, step (.start i x priv) fun _ => rfl, fun D T hD r hr => ?_⟩
      have old := hD.trans (coe_subset.2 (names_prog (cnt (.start i x priv) rfl) r hr).1)
      simp only [comp, lay, layer, intake, desk, watch, serve_map, serve_call, Functor.map_map] at hr
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      have new := start_named X i x priv u.2 T y hy
      obtain ⟨⟨_ | a, s⟩, T'⟩ := y
      exacts [old, Set.insert_subset (new a rfl) old]
    | _ => exact plain (fun _ _ => rfl) (cnt _ rfl) (step _ fun _ => rfl) fun _ _ => rfl

theorem comp_local (now : Bool) (c : S.Act) (u : Notes S × G.Real)
    (d d' : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (e : ∀ i, point c = some i → d i = d' i) :
    comp X I C F g now d c u = comp X I C F g now d' c u := by
  cases ht : typed c with
  | true =>
    rcases c with c | _ | _ | _ | _ | _ <;> try cases ht
    cases c <;> try cases ht
    rename_i z
    rcases z with x | ⟨r, k, e⟩ | ⟨rid, _ | _, o⟩ | ⟨k, j, i, h, b⟩
    case coin.false =>
      have k : shelve d (.inr (.first rid o)) u.1.2.1 = shelve d' (.inr (.first rid o)) u.1.2.1 := by
        have := e (rid, o) rfl
        generalize d' = d₀ at this
        have two (a : Fin Y.first.keys → G.Dg) (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (h : d (rid, o) = a) :
            shelve d (.inr (.first rid o)) u.1.2.1 = shelve (fun _ => a) (.inr (.first rid o)) u.1.2.1 := by subst h; rfl
        exact (two _ d this).trans (two _ d₀ rfl).symm
      simp only [comp, lay, layer, Hashing.expand, Hashing.ask, serve_seq, serve_call, serve_map, hops_serve_pages, k]
    all_goals rfl
  | false =>
    cases hc : point c with
    | some i =>
      obtain ⟨-, -, f, a, -⟩ := shape_point X I C F g hc ht u
      rw [a, a, e i hc]
    | none =>
      rcases shape_other X I C F g hc ht u with ⟨p, a, -⟩ | ⟨n, rfl⟩ | ⟨a, x, rfl⟩
      exacts [by rw [a, a], rfl, rfl]
end ExactSeeds.Joined.Specified.Proof.Later
