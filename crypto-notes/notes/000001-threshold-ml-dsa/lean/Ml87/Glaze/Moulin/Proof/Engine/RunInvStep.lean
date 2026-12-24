import Ml87.Glaze.Moulin.Proof.Engine.BaseFlow
import Ml87.Glaze.Moulin.Proof.Engine.Inner
import Ml87.Glaze.Moulin.Proof.Engine.Old
import Ml87.Glaze.Moulin.Proof.Engine.RunLaw
-- A copy of `Moulin.Proof.Engine.RunInvStep`, cut to what is used here, with no constant changed.
open Common Shared.Circuit
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type}

abbrev Halt (G : Setup) (α : Type) := α ⊕ Sent G × (Got G → PartyProg G α)
inductive Next : PartyProg G α → Halt G α → Prop
  | ret (a : α) : Next (.ret a) (.inl a)
  | coin {n k y} (i : Fin (n + 1)) : Next (k i) y → Next (.coin n k) y
  | draw {l k y} (z : ℤ) : Next (k z) y → Next (.ask (.draw l) k) y
  | fly (m k) : Next (.ask (.send m) k) (.inr (m, k))
theorem next_of_leaf {exact : Bool} {p : PartyProg G α} {y : Halt G α} (h : Leaf (advance (F := F) exact p) y) : Next p y := by
  induction p with
  | ret a => cases h; exact .ret a
  | coin n k ih => obtain ⟨i, hi⟩ := Base.leaf_coin.1 h; exact .coin i (ih i hi)
  | ask x k ih =>
    cases x with
    | draw l => obtain ⟨z, hz⟩ := Base.leaf_ask.1 h; exact .draw z (ih z hz)
    | send m => cases h; exact .fly m k
theorem lawU_advance_quiet {p : PartyProg G α} (h : Quiet p) (H : Bytes → Out) (U : Upper F) (exact : Bool) (u : U.σ) :
    lawU H U (advance exact p) u = (lawD exact p).map fun a => (.inl a, u) := by
  rw [lawD_eq]
  induction p with
  | ret b => exact (PMF.pure_map (fun a : α => ((.inl a : Halt G α), u)) b).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i (h i))).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    cases x with
    | draw l =>
      refine (lawU_bind H U (Coin.call (Top.draw exact l)) _ u).trans ?_
      rw [lawU_draw, PMF.bind_map]
      exact (congrArg (PMF.bind _) (funext fun i => ih i (h.2 i))).trans (PMF.map_bind _ _ _).symm
    | send m => exact absurd h.1 (by simp)
variable (ρ : Rules G) (s : Crs G) (μ : Mode F)
def World.after (w : World G) (c : ℕ) (a : Run G) (y : Halt G (Option (Kept G))) : Seen G × World G :=
  let put (b : Run G) (τ : List (Tag G)) : World G := { w with runs := w.runs.set c b, tags := τ ++ w.tags }
  match y with
  | .inr (m, k) => (some (m.body, fun i => if i ∈ a.dg.1.new ∩ G.C then m.dealing (some i) else 0),
      put { a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }
        ((m.echo.filter (a.party ∈ ·.senders a.dg.1)).toList.map (⟨a.party, ·, a.dg, m.dealing, m.coin⟩)))
  | .inl (some kept) => if μ.stops a kept then (none, put { a with wait := none } []) else
      (some ({}, 0), put { a with wait := none, kept := kept } [⟨a.party, .final, a.dg, 0, none⟩])
  | .inl none => (none, put { a with wait := none } [])
theorem settle_eq (w : World G) (c : ℕ) (a : Run G) (p : Steps G (Kept G)) :
    w.settle μ c a p = w.after μ c a <$> advance (decide a.Leads && μ.exact c) p.run :=
  congrArg (advance (decide a.Leads && μ.exact c) p.run >>= ·) (funext fun | .inl none | .inl (some _) | .inr _ => rfl)
def World.Starts (w : World G) (j : Party G) (t : Task G) : Prop := t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ w.runs.length < ρ.nb ∧
  ((honest t.old).head? = some j ∧ t.to.isSome → w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R)
def Run.fresh (j : Party G) (t : Task G) (x : FirstDraws G) : Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
def World.push (w : World G) (a : Run G) : World G := { w with runs := w.runs ++ [a] }
def Mode.steps (c : ℕ) (j : Party G) (t : Task G) (x : FirstDraws G) : Steps G (Kept G) :=
  if (honest t.old).head? = some j then μ.code c (scene ρ s t) j x
  else if j ∈ t.old then (scene ρ s t).party j x else newcomer j (t.to.getD 0)
def World.Admits (w : World G) (c : ℕ) (a : Run G) (e : Option Echo) (r : Common G) : Prop :=
  (a.dg.2 = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧ ∀ n ∈ e, w.Tests a.party n a.dg
def World.heard (w : World G) (a : Run G) (e : Option Echo) (r : Common G) (off : Dealt) : Run G := { a with
  dg := (a.dg.1, r :: a.dg.2), rest := if a.dg.2 = [] then μ.read w a r else a.rest
  given := if e = some .one then off + ∑ i ∈ a.dg.1.old \ G.C, (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given }
def World.got (w : World G) (a : Run G) (e : Option Echo) (r : Common G) (held : Fin 192 → Cell → Fq) (off : Dealt)
    (g : Coin) : Got G :=
  ⟨r.body, held, (w.heard μ a e r off).given, w.coin (e.getD .final) a.dg, g, (w.heard μ a e r off).rest⟩
def World.fourFor (w : World G) (e : Option Echo) (d : Digest G) : Mid F (Coin × World G) :=
  if e = some .four then w.four μ d else pure (0, w)
def World.drop (w : World G) (c : ℕ) (a : Run G) : World G := { w with runs := w.runs.set c { a with wait := none } }
theorem answer_start {w : World G} {j : Party G} {t : Task G} (h : w.Starts ρ j t) : answer ρ s μ (.start j t) w =
    advance (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j) >>= fun
      | .inl x => (w.push (.fresh j t x)).settle μ w.runs.length (.fresh j t x) (μ.steps ρ s w.runs.length j t x)
      | .inr _ => pure (none, w) :=
  (if_pos h).trans (congrArg (_ >>= ·) (funext fun | .inl _ | .inr _ => rfl))
theorem answer_start_not {w : World G} {j : Party G} {t : Task G} (h : ¬ w.Starts ρ j t) :
    answer ρ s μ (.start j t) w = pure (none, w) := if_neg h
theorem answer_reply {w : World G} {c : ℕ} {a : Run G} {e k} (r held off) (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) :
    answer ρ s μ (.reply c r held off) w = if w.Admits c a e r then w.fourFor μ e a.dg >>= fun y =>
      y.2.settle μ c (y.2.heard μ a e r off) (k (y.2.got μ a e r held off y.1)) else pure (none, w.drop c a) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, wait, a8⟩ := a
  obtain rfl : wait = some (e, k) := hw
  simp only [answer, ha]
  by_cases h : w.Admits c ⟨a1, a2, a3, a4, a5, a6, some (e, k), a8⟩ e r
  · rw [if_pos h]; refine (if_pos h).trans ?_
    unfold World.fourFor
    by_cases h4 : e = some .four
    · rw [if_pos h4, if_pos h4]; rfl
    · rw [if_neg h4, if_neg h4]; rfl
  · rw [if_neg h]; exact if_neg h
theorem answer_reply_idle {w : World G} {c : ℕ} (r held off) (h : ∀ a ∈ w.runs[c]?, a.wait = none) :
    answer ρ s μ (.reply c r held off) w = pure (none, w) := by
  cases ha : w.runs[c]? with
  | none => simp only [answer, ha]
  | some a => simp only [answer, ha, h a ha]

def World.Fourth (w : World G) (d : Digest G) (g : Coin) (w' : World G) : Prop :=
  w.fours.lookup d.near = some g ∧ w' = w ∨ w.fours.lookup d.near = none ∧ w' = { w with fours := (d.near, g) :: w.fours }
inductive Moves : Move F → World G → World G → Prop
  | stay (x w) : Moves x w w
  | start {w j t x y} : w.Starts ρ j t →
      x ∈ (lawD (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j)).support →
      Next (μ.steps ρ s w.runs.length j t x).run y →
      Moves (.start j t) w ((w.push (.fresh j t x)).after μ w.runs.length (.fresh j t x) y).2
  | reply {w c a e k r held off g w' y} : w.runs[c]? = some a → a.wait = some (e, k) → w.Admits c a e r →
      (if e = some .four then w.Fourth a.dg g w' else g = 0 ∧ w' = w) → Next (k (w'.got μ a e r held off g)).run y →
      Moves (.reply c r held off) w (w'.after μ c (w'.heard μ a e r off) y).2
  | refuse {w c a r held off} : w.runs[c]? = some a → a.wait.isSome → Moves (.reply c r held off) w (w.drop c a)
  | audit {w c a} : w.runs[c]? = some a → a.kept = none → Moves (.audit c) w (w.drop c a)
  | four {w d g w'} : (d.1.new \ G.C).Nonempty → w.Tagged .four d → w.NearTagged .one d.rid →
      w.Fourth d g w' → Moves (.coin .four d) w w'
  | pass {w c a v} : w.runs[c]? = some a → a.Leads → a.kept.isSome → c ∉ w.passed → w.Tagged .final a.dg →
      Moves (.pass c v) w { w with passed := c :: w.passed }
variable {ρ s μ} {H : Bytes → Out} {U : Upper F}
theorem fourth_of_law {w : World G} {d u r} (h : r ∈ (lawU H U (w.four μ d) u).support) : w.Fourth d r.1.1 r.1.2 := by
  have h := leaf_of_lawU H U h
  unfold World.four at h
  split at h
  · next g hg => rw [leaf_pure.1 h]; exact .inl ⟨hg, rfl⟩
  · next hg => obtain ⟨g, -, e⟩ := leaf_map.1 h; rw [e]; exact .inr ⟨hg, rfl⟩
theorem next_of_settle {w : World G} {c a p u r} (h : r ∈ (lawU H U (w.settle μ c a p) u).support) :
    ∃ y, Next p.run y ∧ r.1 = w.after μ c a y := by
  have h := leaf_of_lawU H U h
  rw [settle_eq] at h
  obtain ⟨y, hy, e⟩ := leaf_map.1 h
  exact ⟨y, next_of_leaf hy, e⟩
theorem moves_of_law {x : Move F} {w u r} (h : r ∈ (lawMove H U ρ s μ x w u).support) : Moves ρ s μ x w r.1.2 := by
  have stay (e : r.1.2 = w) : Moves ρ s μ x w r.1.2 := e ▸ .stay _ _
  have hl : Leaf (answer ρ s μ x w) r.1 := leaf_of_lawU H U h
  unfold lawMove at h
  cases x with
  | base x =>
    simp only [answer] at hl
    split_ifs at hl
    · obtain ⟨_, -, e⟩ := leaf_map.1 hl; exact stay (by rw [e])
    · exact stay (by rw [leaf_pure.1 hl])
  | look => exact stay (by rw [leaf_pure.1 hl])
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start ρ s μ hs, lawU_bind, lawU_advance_quiet (Quiet.drawn j), PMF.bind_map] at h
      obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      obtain ⟨y, hy, e⟩ := next_of_settle h
      rw [e]; exact .start hs hx hy
    · rw [answer_start_not ρ s μ hs] at hl; exact stay (by rw [leaf_pure.1 hl])
  | reply c m held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idle ρ s μ m held off hi] at hl; exact stay (by rw [leaf_pure.1 hl])
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ s μ m held off ha hw] at h hl
    split_ifs at h hl with hA
    · rw [lawU_bind] at h
      obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      obtain ⟨y, hy, e'⟩ := next_of_settle h
      rw [e']
      refine .reply ha hw hA ?_ hy
      unfold World.fourFor at hz
      split_ifs at hz ⊢
      · exact fourth_of_law hz
      · rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact ⟨rfl, rfl⟩
    · rw [leaf_pure.1 hl]; exact .refuse ha (by rw [hw]; rfl)
  | audit c =>
    rw [leaf_pure.1 hl]
    cases ha : w.runs[c]? with
    | none => exact .stay _ _
    | some a =>
      cases hk : a.kept with
      | none => rw [Option.filter_some, if_pos (by rw [hk]; rfl)]; exact .audit ha hk
      | some k => simp only [Option.filter, hk, Option.isNone_some]; exact .stay _ _
  | coin e d =>
    simp only [answer] at h hl
    split_ifs at h hl with h1 h2
    · subst h2
      rw [lawU_map] at h
      obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      rw [← e]; exact .four h1.1 h1.2.1 (h1.2.2 rfl) (fourth_of_law hz)
    · exact stay (by rw [leaf_pure.1 hl])
    · exact stay (by rw [leaf_pure.1 hl])
  | pass c v =>
    cases ha : w.runs[c]? with
    | none => simp only [answer, ha] at hl; exact stay (by rw [leaf_pure.1 hl])
    | some a =>
      simp only [answer, ha] at hl
      split_ifs at hl with h1
      · obtain ⟨z, -, e⟩ := leaf_map.1 hl
        rw [e]; dsimp only; split_ifs
        · exact .pass ha h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        · exact .stay _ _
      · exact stay (by rw [leaf_pure.1 hl])

end Moulin.Engine
