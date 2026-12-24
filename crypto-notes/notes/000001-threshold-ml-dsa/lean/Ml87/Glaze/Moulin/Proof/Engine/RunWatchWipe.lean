import Ml87.Glaze.Moulin.Proof.Engine.RunShape
import Ml87.Glaze.Moulin.Proof.Engine.RunWatchPair
-- A copy of `Moulin.Proof.Engine.RunWatchWipe`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {π : Trapdoor G}
variable (ρ s π) in
def watched : Mode F := { hybrid ρ s π 0 with stops := fun _ _ => False }
theorem watched_exact (c : ℕ) : (watched (F := F) ρ s π).exact c = false := by simp [watched, hybrid]
theorem watched_gate : (watched (F := F) ρ s π).pass = (real ρ s).pass := by
  funext w c a; simp [watched, hybrid]
def Run.wipe (a : Run G) : Run G := { a with rest := none }
def World.wipe (w : World G) : World G := { w with runs := w.runs.map Run.wipe }
def World.Deafs (w : World G) : Prop :=
  ∀ a ∈ w.runs, ∀ p ∈ a.wait, (∀ got r, p.2 { got with rest := r } = p.2 got) ∧ ∀ got, Deaf (p.2 got).run
def Wiped {β : Type} (r r' : β × World G) : Prop := r.1 = r'.1 ∧ r.2 = r'.2.wipe ∧ r'.2.Deafs
variable {w : World G} {a : Run G} {c : ℕ}
theorem wipe_get (c : ℕ) : w.wipe.runs[c]? = w.runs[c]?.map Run.wipe := List.getElem?_map
theorem World.Deafs.set (h : w.Deafs) {b : Run G} (τ : List (Tag G))
    (hb : ∀ p ∈ b.wait, (∀ got r, p.2 { got with rest := r } = p.2 got) ∧ ∀ got, Deaf (p.2 got).run) :
    World.Deafs { w with runs := w.runs.set c b, tags := τ } := fun a ha =>
  (List.mem_or_eq_of_mem_set ha).elim (h a) fun e => e ▸ hb
theorem wiped_after (h : w.Deafs) {p : PartyProg G (Option (Kept G))} (hp : Deaf p) {y} (hy : Next p y) :
    Wiped (w.wipe.after (real (F := F) ρ s) c a.wipe y) (w.after (watched (F := F) ρ s π) c a y) := by
  obtain (_ | kept) | ⟨m, k⟩ := y
  · exact ⟨rfl, by simp [World.after, World.wipe, List.map_set, Run.wipe], h.set _ (by simp)⟩
  · refine ⟨by simp [World.after, real, watched], ?_, ?_⟩
    · simp [World.after, real, watched, World.wipe, List.map_set, Run.wipe]
    · have : ¬ (watched (F := F) ρ s π).stops a kept := id
      simp only [World.after, if_neg this]; exact h.set _ (by simp)
  · refine ⟨rfl, by simp only [World.after, World.wipe, List.map_set]; rfl, h.set _ ?_⟩
    rintro _ ⟨⟩; exact hp.next hy
variable {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
theorem paired_settle (h : w.Deafs) {p : Steps G (Kept G)} (hp : Deaf p.run) : Paired H (Recoined base coins) Wiped
    (w.wipe.settle (real (F := F) ρ s) c a.wipe p) (w.settle (watched ρ s π) c a p) := by
  rw [settle_eq, settle_eq, watched_exact, Bool.and_false, show (real (F := F) ρ s).exact c = false from rfl, Bool.and_false]
  exact (Paired.advance false p.run).map fun y y' hy => hy.1 ▸ wiped_after h hp (hy.1 ▸ hy.2)
theorem paired_four {lay} (hU : IdealRules H U base coins takes lay) (h : w.Deafs) (d : Digest G) : Paired H (Recoined base coins)
    (fun r r' => Wiped r r' ∧ r'.2.runs = w.runs) (w.wipe.four (real (F := F) ρ s) d) (w.four (watched ρ s π) d) := by
  unfold World.four
  rw [show w.wipe.fours = w.fours from rfl]
  cases w.fours.lookup d.near with
  | some g => exact .pure ⟨⟨rfl, rfl, h⟩, rfl⟩
  | none => exact (Paired.toss hU _ _ _).map fun g g' hg => hg ▸ ⟨⟨rfl, rfl, h⟩, rfl⟩
theorem find_wipe {β : Type} (p : Run G → Bool) (hp : ∀ a, p a.wipe = p a) (f : Option (Run G) → β)
    (hf : ∀ a, f (some a.wipe) = f (some a)) : f (w.wipe.runs.find? p) = f (w.runs.find? p) := by
  rw [World.wipe, List.find?_map, show p ∘ Run.wipe = p from funext hp]
  cases w.runs.find? p with
  | none => rfl
  | some a => exact hf a
theorem entry_wipe : w.wipe.entry ρ s a.wipe = w.entry ρ s a := by
  have h1 (j) : (w.wipe.run a.dg j).bind (·.kept) = (w.run a.dg j).bind (·.kept) :=
    find_wipe _ (fun _ => rfl) (·.bind (·.kept)) fun _ => rfl
  have h2 (j) : w.wipe.holds a.dg j = w.holds a.dg j := by
    unfold World.holds
    split_ifs
    · exact find_wipe _ (fun _ => rfl) (·.elim 0 (·.given)) fun _ => rfl
    · rfl
  unfold World.entry
  simp only [show a.wipe.dg = a.dg from rfl, show a.wipe.kept = a.kept from rfl, h1, funext h2]
theorem starts_wipe {j t} : w.wipe.Starts ρ j t ↔ w.Starts ρ j t := by
  simp only [World.Starts, World.wipe, List.length_map, List.countP_map]; rfl
theorem deaf_steps (j t x) : Deaf ((watched (F := F) ρ s π).steps ρ s c j t x).run := by
  unfold Mode.steps
  split_ifs
  exacts [deaf_member .., deaf_member .., deaf_newcomer ..]
theorem paired_start (h : w.Deafs) (j t) : Paired H (Recoined base coins) Wiped
    (answer ρ s (real (F := F) ρ s) (.start j t) w.wipe) (answer ρ s (watched ρ s π) (.start j t) w) := by
  by_cases hs : w.Starts ρ j t
  · rw [answer_start _ _ _ hs, answer_start _ _ _ (starts_wipe.2 hs), watched_exact, Bool.and_false,
      show (real (F := F) ρ s).exact _ = false from rfl, Bool.and_false, show w.wipe.runs.length = w.runs.length by simp [World.wipe]]
    refine (Paired.advance false _).bind ?_
    rintro (x | _) _ ⟨rfl, -⟩
    · have := paired_settle (H := H) (base := base) (coins := coins) (ρ := ρ) (s := s) (π := π) (c := w.runs.length)
        (w := w.push (.fresh j t x)) (a := .fresh j t x) (fun a ha => (List.mem_append.1 ha).elim (h a) (by
          rintro ha _ hp; rw [List.mem_singleton.1 ha] at hp; cases hp)) (deaf_steps (F := F) (ρ := ρ) (s := s) (π := π) (c := w.runs.length) j t x)
      rwa [show (w.push (.fresh j t x)).wipe = w.wipe.push (.fresh j t x) by simp [World.wipe, World.push, Run.fresh, Run.wipe]] at this
    · exact .pure ⟨rfl, rfl, h⟩
  · rw [answer_start_not _ _ _ hs, answer_start_not _ _ _ (mt starts_wipe.1 hs)]
    exact .pure ⟨rfl, rfl, h⟩
theorem wiped_drop (h : w.Deafs) : w.wipe.drop c a.wipe = (w.drop c a).wipe ∧ (w.drop c a).Deafs :=
  ⟨by simp [World.drop, World.wipe, List.map_set, Run.wipe], h.set w.tags (by simp)⟩
theorem paired_reply {lay} (hU : IdealRules H U base coins takes lay) (h : w.Deafs) (r held off) : Paired H (Recoined base coins) Wiped
    (answer ρ s (real (F := F) ρ s) (.reply c r held off) w.wipe)
    (answer ρ s (watched ρ s π) (.reply c r held off) w) := by
  by_cases hw : ∀ a ∈ w.runs[c]?, a.wait = none
  · rw [answer_reply_idle _ _ _ _ _ _ hw, answer_reply_idle]
    · exact .pure ⟨rfl, rfl, h⟩
    · intro a ha
      rw [wipe_get, Option.mem_def, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hw b hb
  push Not at hw
  obtain ⟨a, ha, hw⟩ := hw
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  rw [answer_reply _ _ _ _ _ _ ha hw, answer_reply (a := a.wipe) _ _ _ _ _ _ (by rw [wipe_get, ha]; rfl) hw]
  have hk := h a (List.mem_of_getElem? ha) _ hw
  dsimp only at hk
  refine .ite (by simp only [World.Admits, World.wipe, List.length_map]; rfl) (fun _ => ?_)
    fun _ => .pure ⟨rfl, (wiped_drop h).1, (wiped_drop h).2⟩
  refine Paired.bind (S := Wiped) (.ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, h⟩) ?_
  · exact fun u u' hu g g' hg => paired_four hU h _ u u' hu g g' fun b b' t t' hb => hg b b' t t' hb.1
  · rintro ⟨g, v'⟩ ⟨g', v⟩ ⟨e1, e2, hv⟩
    dsimp only at e1 e2 hv
    subst e1 e2
    have h1 : v.wipe.heard (real (F := F) ρ s) a.wipe e r off = (v.heard (watched (F := F) ρ s π) a e r off).wipe := by
      simp only [World.heard, Run.wipe, real]; congr 1; exact ite_self _
    have h2 : v.wipe.got (real (F := F) ρ s) a.wipe e r held off g =
        { v.got (watched (F := F) ρ s π) a e r held off g with rest := none } := by
      simp only [World.got, h1]; rfl
    simp only [h1, h2, hk.1]
    exact paired_settle hv (hk.2 _)
theorem paired_answer {lay} (hU : IdealRules H U base coins takes lay) (h : w.Deafs) (x : Move F) : Paired H (Recoined base coins) Wiped
    (answer ρ s (real (F := F) ρ s) x w.wipe) (answer ρ s (watched ρ s π) x w) := by
  cases x with
  | base x =>
    rw [answer, answer]
    refine .ite Iff.rfl (fun hx => (Paired.outer hU hx).map ?_) fun _ => .pure ⟨rfl, rfl, h⟩
    exact fun _ _ e => ⟨congrArg some e, rfl, h⟩
  | start j t => exact paired_start h j t
  | reply c r held off => exact paired_reply hU h r held off
  | look => exact .pure ⟨by simp [World.wipe, Run.wipe], rfl, h⟩
  | coin e d =>
    rw [answer, answer]
    refine .ite Iff.rfl (fun _ => .ite Iff.rfl (fun _ => (paired_four hU h d).map ?_) fun _ => .pure ⟨rfl, rfl, h⟩)
      fun _ => .pure ⟨rfl, rfl, h⟩
    exact fun _ _ e' => ⟨congrArg (fun g => some (w.coin e d, g)) e'.1.1, e'.1.2⟩
  | audit c =>
    simp only [answer, wipe_get]
    refine .pure ?_
    cases w.runs[c]? with
    | none => exact ⟨rfl, rfl, h⟩
    | some a =>
      by_cases hk : a.kept.isNone
      · simpa [Option.filter, hk, show a.wipe.kept = a.kept from rfl] using ⟨rfl, (wiped_drop h).1, (wiped_drop h).2⟩
      · simpa [Option.filter, hk, show a.wipe.kept = a.kept from rfl] using ⟨rfl, rfl, h⟩
  | pass c v =>
    simp only [answer, wipe_get]
    cases w.runs[c]? with
    | none => exact .pure ⟨rfl, rfl, h⟩
    | some a =>
      refine .ite Iff.rfl (fun _ => Paired.map (S := Eq) ?_ ?_) fun _ => .pure ⟨rfl, rfl, h⟩
      · simp only [watched_gate, real, entry_wipe]
        cases w.entry ρ s a with
        | none => exact .pure rfl
        | some e => exact .enter hU v e
      · rintro r _ rfl
        refine ⟨rfl, ?_⟩
        dsimp only
        split_ifs
        exacts [⟨rfl, h⟩, ⟨rfl, h⟩]
end Moulin.Engine
