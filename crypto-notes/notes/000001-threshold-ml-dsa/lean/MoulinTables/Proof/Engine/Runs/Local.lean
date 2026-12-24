import MoulinCores.Proof.Engine.Runs.Enters
import Common.Tools.Prog

/-! # The simulator of the engine reads known sources at the name of the run alone, and names no stream after the first call -/
noncomputable section
namespace MoulinTables.Run.Local
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Run.Enters (zero_bind)

section Leaves
variable {Q α β : Type} {R : Q → Type} {P : β → Prop}
theorem leaves_bind {J : α → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (hx : Leaves J x) (h : ∀ a, J a → Leaves P (f a)) :
    Leaves P (x >>= f) := by
  induction x with
  | ret a => exact h a hx
  | draw _ _ ih => exact fun b => ih b (hx b)
  | ask _ _ ih => exact fun b => ih b (hx b)
theorem leaves_true (x : Prog Q R α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_seq (x : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) := leaves_bind (leaves_true x) fun a _ => h a
theorem leaves_map (x : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_seq x h
theorem leaves_map' {J : α → Prop} {x : Prog Q R α} {f : α → β} (hx : Leaves J x) (h : ∀ a, J a → P (f a)) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_bind hx h
theorem leaves_ite {c : Prop} [Decidable c] {x y : Prog Q R β} (hx : Leaves P x) (hy : Leaves P y) : Leaves P (if c then x else y) := by
  split <;> assumption
theorem bind_leaves {J : α → Prop} {x : Prog Q R α} {f g : α → Prog Q R β} (hx : Leaves J x) (h : ∀ a, J a → f a = g a) : x >>= f = x >>= g := by
  induction x with
  | ret a => exact h a hx
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b))
  | ask c k ih => exact congrArg (Prog.ask c) (funext fun b => ih b (hx b))
theorem leaves_via {Q' : Type} {R' : Q' → Type} {J : α → Prop} {x : Prog Q R α} (hx : Leaves J x) (g : (c : Q) → Prog Q' R' (R c)) :
    Leaves J (x.via g) := by
  induction x with
  | ret a => exact hx
  | draw _ _ ih => exact fun b => ih b (hx b)
  | ask c k ih => exact leaves_seq (g c) fun b => ih b (hx b)
/-- Two ways to answer calls agree on a program that makes no marked call. -/
theorem via_congr {Q' : Type} {R' : Q' → Type} {o : Q → Bool} {x : Prog Q R α} (hx : x.Calls o 0) {g g' : (c : Q) → Prog Q' R' (R c)}
    (h : ∀ c, o c = false → g c = g' c) : x.via g = x.via g' := by
  induction x with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b))
  | ask c k ih =>
    have e : o c = false := by simpa using hx.1
    show (g c).bind _ = (g' c).bind _
    rw [h c e]
    exact congrArg _ (funext fun b => ih b (by simpa using hx.2 b))
end Leaves

variable {G : Setting} [G.Chosen]
/-! ## No call names streams -/
def isFix : G.Adv → Bool | .fix _ => true | _ => false
theorem quiet {z : G.Adv} (e : isFix z = false) : (call z : G.Acts _).Calls isFix 0 := Calls.call_zero e 0
theorem grow_calls (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → G.Acts (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls isFix 0) (n : ℕ) :
    (grow (fun c => (call (Adv.hash c) : G.Acts _)) g j part n).Calls isFix 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact zero_bind ih fun _ => zero_bind (hp ..) fun _ => zero_bind (quiet rfl) fun _ => trivial
theorem trees_calls (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) :
    (trees (fun c => (call (Adv.hash c) : G.Acts _)) P g m l).Calls isFix 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => exact zero_bind (grow_calls g j (fun _ _ => Calls.pure _ 0) _) fun _ => zero_bind ih fun _ => trivial
theorem advance_calls (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance (fun c => (call (Adv.hash c) : G.Acts _)) X P j v sent e).Calls isFix 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine Calls.ite trivial (zero_bind (quiet rfl) fun _ => ?_)
    refine Calls.ite (zero_bind (quiet rfl) fun y => ?_) (Calls.ite (zero_bind (quiet rfl) fun y => ?_) (zero_bind trivial fun y => ?_)) <;>
      exact Calls.ite (zero_bind (trees_calls ..) fun _ => trivial) trivial
theorem spoils_calls (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : (spoils M P t rid T).Calls isFix 0 := by
  unfold spoils
  refine Calls.ite (zero_bind (quiet rfl) fun a => ?_) trivial
  split
  · trivial
  · split
    · exact (Calls.sample _ 0).map
    · trivial
theorem follows_calls (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls isFix 0 := by
  unfold follows
  dsimp only
  refine Calls.ite (zero_bind (quiet rfl) fun _ => Calls.sample_bind fun _ => zero_bind trivial fun _ => ?_) (zero_bind trivial fun _ => ?_) <;>
    exact Calls.ite (zero_bind (quiet rfl) fun _ => trivial) trivial
theorem fails_calls (s : G.Sim) (i : G.H) (n : ℕ) : (fails s i n).Calls isFix 0 := (quiet rfl).map
variable {i : G.H} {n : ℕ}
theorem sendsRound_calls (s : G.Sim) (L : G.Copy) (T : G.Track) : (sendsRound s i n L T).Calls isFix 0 := by
  unfold sendsRound
  exact zero_bind (quiet rfl) fun _ => zero_bind (quiet rfl) fun _ => Calls.sample_bind fun _ => Calls.sample_bind fun _ =>
    zero_bind (quiet rfl) fun _ => zero_bind (grow_calls _ _ (fun _ _ => Calls.ite (Calls.pure _ 0) (Calls.sample _ 0)) _) fun _ => trivial
theorem sends_calls (X : G.Profile) (M : G.Matching) (s : G.Sim) (L : G.Copy) (T : G.Track) : (sends X M s i n L T).Calls isFix 0 := by
  unfold sends
  exact Calls.ite (Calls.ite (zero_bind (sendsRound_calls ..) fun _ => trivial) trivial)
    (zero_bind (quiet rfl) fun _ => zero_bind (quiet rfl) fun _ => Calls.sample_bind fun _ => trivial)
variable (X : G.Profile) (M : G.Program → G.Matching) (s : G.Sim)
theorem join_calls (y) : (simulator X M (.join i n y) s).Calls isFix 0 := by
  simp only [simulator]
  split
  · split
    · exact Calls.ite (zero_bind (quiet rfl) fun _ => sends_calls ..) (fails_calls ..).map
    · trivial
  · trivial
theorem reply_calls (e) : (simulator X M (.reply i n e) s).Calls isFix 0 := by
  simp only [simulator]
  split
  · split
    · refine Calls.ite (zero_bind (advance_calls ..) fun a => ?_) (fails_calls ..).map
      split
      · exact (fails_calls ..).map
      · exact Calls.ite (zero_bind (zero_bind (follows_calls ..) fun _ => spoils_calls ..) fun _ => sends_calls ..)
          (zero_bind trivial fun _ => sends_calls ..)
    · trivial
  · trivial
theorem verdict_calls (y) : (simulator X M (.verdict i n y) s).Calls isFix 0 := by
  simp only [simulator]
  split
  · split
    · exact zero_bind (quiet rfl) fun _ => Calls.ite (zero_bind (quiet rfl) fun _ => trivial) (fails_calls ..).map
    · trivial
  · trivial

/-! ## Sources at one name -/
/-- The table whose sources are those of the name `rid`, under all names. -/
def flat (t : G.Table) (rid : G.Dg) : G.Table := { t with src := fun _ => t.src rid }
/-- The state with another table. -/
def onto (k : Option (G.Program → G.Table)) (s : G.Sim) : G.Sim := { s with known := k }
/-- The name of a run that goes on. -/
def nameOf : G.Mirror → Option G.Dg | .joining L | .live L => some L.view.rid | _ => none
/-- All runs that go on have names in `S`. -/
def Within (S : G.Dg → Prop) (s : G.Sim) : Prop := ∀ i n rid, nameOf (s.runs i n) = some rid → S rid
variable {s} {k : Option (G.Program → G.Table)} {S : G.Dg → Prop}
theorem Within.put (h : Within S s) {s' : G.Sim} {i n} {m : G.Mirror} (e : s'.runs = put s.runs i n m) (hm : ∀ rid, nameOf m = some rid → S rid) :
    Within S s' := fun j l rid hr => by
  rw [e, Setting.put] at hr
  by_cases a : j = i
  · subst a
    rw [update_self] at hr
    by_cases b : l = n
    · subst b; rw [update_self] at hr; exact hm _ hr
    · rw [update_of_ne b] at hr; exact h _ _ _ hr
  · rw [update_of_ne a] at hr; exact h _ _ _ hr

theorem sendsRound_onto {L : G.Copy} (T : G.Track)
    (e : flat ((onto k s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid) :
    sendsRound (onto k s) i n L T = sendsRound s i n L T :=
  show sendsRound (onto (some fun _ => flat ((onto k s).table L.req.prog) L.view.rid) s) i n L T =
    sendsRound (onto (some fun _ => flat (s.table L.req.prog) L.view.rid) s) i n L T by rw [e]
theorem error_flat (T : G.Track) (P : G.Program) (t : G.Table) (v : G.View) (c n) : T.error P (flat t v.rid) v c n = T.error P t v c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Track.error, ih]
theorem generators_flat (T : G.Track) (M : G.Matching) (P : G.Program) (t : G.Table) (v : G.View) (sums c) :
    T.generators M P (flat t v.rid) v sums c = T.generators M P t v sums c := by
  funext x
  rcases x with _ | _ | x
  · cases c <;> rfl
  · exact error_flat ..
  · rfl
theorem sendsVerdict_onto (M : G.Matching) {L : G.Copy} (T : G.Track) (las)
    (e : flat ((onto k s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid) :
    sendsVerdict X M (onto k s) i L T las = sendsVerdict X M s i L T las := by
  have one (k' : Option (G.Program → G.Table)) : sendsVerdict X M (onto k' s) i L T las =
      sendsVerdict X M (onto (some fun _ => flat ((onto k' s).table L.req.prog) L.view.rid) s) i L T las := by
    unfold sendsVerdict
    simp only [← generators_flat T M L.req.prog ((onto k' s).table L.req.prog)]
    rfl
  exact (one k).trans (e ▸ (one s.known).symm)
theorem sends_onto (M : G.Matching) {L : G.Copy} (T : G.Track)
    (e : flat ((onto k s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid) :
    sends X M (onto k s) i n L T = (fun r => (r.1, onto k r.2)) <$> sends X M s i n L T := by
  unfold sends
  dsimp only
  split
  · split
    · rw [sendsRound_onto T e, map_bind]; rfl
    · rfl
  · simp only [map_bind, sendsVerdict_onto X M T _ e]; rfl
theorem fails_onto : fails (onto k s) i n = onto k <$> fails s i n := rfl
theorem sends_leaves (M : G.Matching) {L : G.Copy} (T : G.Track) (h : Within S s) (hL : S L.view.rid) :
    Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (sends X M s i n L T) := by
  have live (L' : G.Copy) (e : L'.view.rid = L.view.rid) (rid) (hr : nameOf (Mirror.live L') = some rid) : S rid := by
    cases hr; exact e ▸ hL
  unfold sends
  exact leaves_ite (leaves_ite (leaves_seq _ fun _ => ⟨rfl, h.put rfl (live _ rfl)⟩) ⟨rfl, h.put rfl (live _ rfl)⟩)
    (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, h.put rfl (live _ rfl)⟩)
theorem fails_leaves {β : Type} (b : β) (h : Within S s) :
    Leaves (fun r : β × G.Sim => r.2.known = s.known ∧ Within S r.2) ((b, ·) <$> fails s i n) := by
  rw [fails, Functor.map_map]
  exact leaves_map _ fun _ => ⟨rfl, h.put rfl nofun⟩
theorem advance_leaves (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Leaves (fun a => ∀ v' ∈ a, v'.rid = v.rid) (advance (fun c => (call (Adv.hash c) : G.Acts _)) X P j v sent e) := by
  have last {c : Prop} [Decidable c] (v' : G.View) (h : v'.rid = v.rid) : ∀ w ∈ (if c then none else some v' : Option G.View), w.rid = v.rid := by
    intro w hw; split at hw
    · cases hw
    · cases hw; exact h
  unfold advance
  dsimp only
  split
  · nofun
  · refine leaves_ite nofun (leaves_seq _ fun _ => ?_)
    refine leaves_ite (leaves_seq _ fun y => ?_) (leaves_ite (leaves_seq _ fun y => ?_) (leaves_seq _ fun y => ?_)) <;>
      exact leaves_ite (leaves_seq _ fun _ => last _ rfl) (leaves_seq _ fun _ => last _ rfl)

variable (h : Within S s) (hS : ∀ rid, S rid → ∀ P, flat ((onto k s).table P) rid = flat (s.table P) rid)
include h hS
theorem join_onto (y) : simulator X M (.join i n y) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.join i n y) s := by
  simp only [simulator, show (onto k s).runs = s.runs from rfl, show (onto k s).tracks = s.tracks from rfl]
  split
  · rename_i L hL
    have e := hS _ (h i n L.view.rid (by rw [hL]; rfl)) L.req.prog
    split
    · rw [show ((onto k s).table L.req.prog).join = (s.table L.req.prog).join from (congrArg Table.join e :), apply_ite (Functor.map _), map_bind]
      exact ite_congr rfl (fun _ => congrArg _ (funext fun _ => sends_onto X _ _ e)) fun _ => rfl
    · rfl
  · rfl
theorem reply_onto (y) : simulator X M (.reply i n y) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.reply i n y) s := by
  simp only [simulator, show (onto k s).runs = s.runs from rfl, show (onto k s).tracks = s.tracks from rfl]
  split
  · rename_i L hL
    have e := hS _ (h i n L.view.rid (by rw [hL]; rfl)) L.req.prog
    split
    · rw [apply_ite (Functor.map _), map_bind]
      refine ite_congr rfl (fun _ => bind_leaves (advance_leaves X ..) fun a ha => ?_) fun _ => rfl
      obtain _ | v := a
      · rfl
      · have hv : v.rid = L.view.rid := ha v rfl
        have sp : spoils (M L.req.prog) L.req.prog ((onto k s).table L.req.prog) v.rid = spoils (M L.req.prog) L.req.prog (s.table L.req.prog) v.rid :=
          show spoils _ _ (flat ((onto k s).table L.req.prog) v.rid) v.rid = spoils _ _ (flat (s.table L.req.prog) v.rid) v.rid by rw [hv, e]
        have se (T) := sends_onto (i := i) (n := n) X (M L.req.prog) (L := { L with view := v }) T (k := k) (s := s) (by rw [hv]; exact e)
        dsimp only
        rw [apply_ite (Functor.map _), sp]
        simp only [map_bind, se]
    · rfl
  · rfl
theorem verdict_onto (y) : simulator X M (.verdict i n y) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.verdict i n y) s := by
  have step (k' : Option (G.Program → G.Table)) (L : G.Copy) (hL : s.runs i n = .live L) : simulator X M (.verdict i n y) (onto k' s) =
      (fun r => (r.1, onto k' r.2)) <$> simulator X M (.verdict i n y) (onto (some fun _ => flat ((onto k' s).table L.req.prog) L.view.rid) s) := by
    simp only [simulator, show ∀ k, (onto k s).runs = s.runs from fun _ => rfl, show ∀ k, (onto k s).tracks = s.tracks from fun _ => rfl, hL]
    split
    · rw [map_bind]
      refine congrArg _ (funext fun las => ?_)
      rw [apply_ite (Functor.map _)]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    · rfl
  by_cases hL : ∃ L, s.runs i n = .live L
  · obtain ⟨L, hL⟩ := hL
    have e := hS _ (h i n L.view.rid (by rw [hL]; rfl)) L.req.prog
    rw [step k L hL, e]
    conv_rhs => rw [show s = onto s.known s from rfl, step s.known L hL, Functor.map_map]
    rfl
  · simp only [simulator, show (onto k s).runs = s.runs from rfl]
    split
    · exact absurd ⟨_, ‹_›⟩ hL
    · rfl
omit hS
theorem join_leaves (y) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.join i n y) s) := by
  simp only [simulator]
  split
  · rename_i L hL
    split
    · exact leaves_ite (leaves_seq _ fun _ => sends_leaves X _ _ h (h i n _ (by rw [hL]; rfl))) (fails_leaves _ h)
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
theorem reply_leaves (y) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.reply i n y) s) := by
  simp only [simulator]
  split
  · rename_i L hL
    split
    · refine leaves_ite (leaves_bind (advance_leaves X ..) fun a ha => ?_) (fails_leaves _ h)
      obtain _ | v := a
      · exact fails_leaves _ h
      · have hv : S v.rid := (ha v rfl).symm ▸ h i n _ (by rw [hL]; rfl)
        exact leaves_ite (leaves_seq _ fun _ => sends_leaves X _ _ h hv) (leaves_seq _ fun _ => sends_leaves X _ _ h hv)
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
theorem verdict_leaves (y) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.verdict i n y) s) := by
  simp only [simulator]
  split
  · split
    · exact leaves_seq _ fun _ => leaves_ite (leaves_seq _ fun _ => ⟨rfl, h.put rfl nofun⟩) (fails_leaves _ h)
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
theorem started_leaves (x rid) (hr : S rid) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.started i n x rid) s) := by
  simp only [simulator]
  split
  · exact ⟨rfl, h⟩
  · exact leaves_seq _ fun _ => ⟨rfl, h.put rfl fun _ e => by cases e; exact hr⟩
omit h in
theorem started_onto (x rid) (e : ∀ P, ((onto k s).table P).join = (s.table P).join) :
    simulator X M (.started i n x rid) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.started i n x rid) s := by
  simp only [simulator, e]
  split
  · rfl
  · rw [map_bind]; rfl

end MoulinTables.Run.Local
