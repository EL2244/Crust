import ExactSeeds.Robust.Statement.JoinClaims
import ExactSeeds.Robust.Proof.TopApproved
/-! # A signed message is admitted, and enough honest holders approve it -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Engine (memory)
open Robust.Proof (leaves_settle put startAt)
open Robust.Proof.Approval (approves_act leaves_any leaves_served leaves_aside)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map leaves_serve)
namespace Approving

section Memory
variable {Γ : Profile} {τ Q : Type} {R : Q → Type} {ρ : Rule} {j : Fin Γ.N}
/-- The runs of the party are on admitted messages that it approves, among `2f + 1` or more. -/
def Fair (p : Local Γ) : Prop := ∀ x ∈ p.runs, (Γ.admits x.req.msg ∧ x.req.msg ∈ p.approves) ∧ 2 * Γ.f + 1 ≤ #x.req.O
theorem Fair.of {p p' : Local Γ} (h : Fair p) (a : p.approves ⊆ p'.approves) (r : ∀ x ∈ p'.runs, ∃ y ∈ p.runs, x.req = y.req) : Fair p' :=
  fun x hx => let ⟨y, hy, e⟩ := r x hx; e ▸ ⟨⟨(h y hy).1.1, a (h y hy).1.2⟩, (h y hy).2⟩
theorem Fair.set {n} {p p' : Local Γ} {x y : Run Γ} (h : Fair p) (r : p'.runs = p.runs.set n x) (hy : p.runs[n]? = some y)
    (e : x.req = y.req) (a : p'.approves = p.approves) : Fair p' :=
  h.of (a ▸ List.Subset.refl _) fun z hz =>
    (List.mem_or_eq_of_mem_set (r ▸ hz)).elim (fun k => ⟨z, k, rfl⟩) fun k => ⟨y, List.mem_of_getElem? hy, k ▸ e⟩
theorem fair_put {st st' : Robust.State Γ τ} (h : Fair (st.party j)) {i} {p : Local Γ} (e : st'.party = update st.party i p)
    (f : Fair (st.party i) → Fair p) : Fair (st'.party j) := by
  rw [e]
  by_cases k : j = i
  · subst k; rw [update_self]; exact f h
  · rwa [update_of_ne k]
/-- The rules keep this, for each party alone. -/
theorem fair_memory {cap : ℕ} (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) {G : Engine Γ} (x)
    (st : Robust.State Γ (Held ρ)) (h : Fair (st.party j)) :
    Leaves (fun y => Fair (y.2.party j)) (memory (G := G) ρ cap hash a s x st) := by
  have keep {i} {p : Local Γ} {st' : Robust.State Γ (Held ρ)} (e : st'.party = update st.party i p)
      (a : p.approves = (st.party i).approves) (r : p.runs = (st.party i).runs) : Fair (st'.party j) :=
    fair_put h e fun f => f.of (a ▸ List.Subset.refl _) fun x hx => ⟨x, r ▸ hx, rfl⟩
  cases x with
  | start i r =>
    simp only [memory, Robust.host]
    by_cases c : i ∉ G.corrupt ∧ MayStart st i r
    · rw [if_pos c]
      have ap : (Γ.admits r.msg ∧ r.msg ∈ (st.party i).approves) ∧ 2 * Γ.f + 1 ≤ #r.O := ⟨c.2.2.2.2.2.2.2.2.2.2, c.2.2.1⟩
      have g : Fair ((put st i (startAt (st.party i) r)).party j) := fair_put h rfl fun f x hx =>
        (List.mem_append.1 hx).elim (f x) fun k => List.mem_singleton.1 k ▸ ap
      by_cases f : Quorum G.corrupt (put st i (startAt (st.party i) r)) r
      · refine (congrArg _ (if_pos f)).mpr (leaves_map (leaves_settle _ r _) ?_)
        rintro _ ⟨l, z, -, rfl⟩
        exact g
      · exact (congrArg _ (if_neg f)).mpr g
    · rw [if_neg c]; exact h
  | reply i n x =>
    simp only [memory]; split
    · rename_i r v hr
      refine leaves_then fun c => ?_
      have g (z : Step) {p : Local Γ} {st' : Robust.State Γ (Held ρ)} (e : st'.party = update st.party i p)
          (a : p.approves = ((st.party i).act n ⟨r, v ++ [x], true⟩ z).approves)
          (k : p.runs = ((st.party i).act n ⟨r, v ++ [x], true⟩ z).runs) : Fair (st'.party j) :=
        let ⟨_, q⟩ := Robust.Proof.Requests.act_runs (st.party i) n ⟨r, v ++ [x], true⟩ z
        fair_put h e fun f => f.set (k.trans q) hr rfl (a.trans (approves_act ..))
      split
      · exact leaves_then fun _ => g _ rfl rfl rfl
      · exact g _ rfl rfl rfl
    · exact h
  | approve i msg => exact fair_put h rfl fun f => f.of (List.subset_cons_self ..) fun x hx => ⟨x, hx, rfl⟩
  | name r => exact h
  | join i b =>
    simp only [memory, Robust.host]; split
    · split_ifs
      · exact keep rfl rfl rfl
      · exact h
    · exact h
  | go b z named =>
    simp only [memory, Robust.host]; split
    · split_ifs
      · exact leaves_then fun _ => h
      · exact h
    · exact h
  | spoil b =>
    simp only [memory, Robust.host]; split
    · exact leaves_then fun _ => h
    · exact h
  | verdict i b pass =>
    simp only [memory, Robust.host]; split
    · split_ifs
      · exact keep rfl rfl rfl
      · exact h
    · exact h
  | top a => simp only [memory, Robust.host]; split_ifs <;> exact h
  | look r v a named =>
    simp only [memory, Robust.host]
    refine (Classical.em _).elim (fun c => (congrArg _ (if_pos c)).mpr ?_) fun c => (congrArg _ (if_neg c)).mpr h
    refine leaves_then fun c => ?_
    split <;> (try split_ifs) <;> first | exact h | exact leaves_then fun _ => h
  | audit i l =>
    simp only [memory, Robust.host]; split_ifs
    · exact keep rfl rfl rfl
    · exact h
  | audited O l => simp only [memory, Robust.host]; split_ifs <;> exact h
  | closeRun i n =>
    simp only [memory, Robust.host]; split
    · rename_i x hx
      split_ifs
      · exact fair_put h rfl fun f => f.set rfl hx rfl rfl
      · exact h
    · exact h
  | closeAttempt i a =>
    simp only [memory, Robust.host]; split_ifs
    · exact keep rfl rfl rfl
    · exact h
  | drop i k x =>
    simp only [memory, Robust.host]; split_ifs
    · exact keep rfl rfl rfl
    · exact h
  | restart i =>
    refine fair_put h rfl fun f => f.of (List.Subset.refl _) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, rfl⟩
end Memory

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {hid : G.Streams}
  {streams : J.State → G.H → G.Streams}
/-- The runs of each party are on admitted messages that it approves. -/
def AllFair (st : J.State) : Prop := ∀ j, Fair (st.party j).mind
theorem AllFair.put {st : J.State} (h : AllFair st) {i} {p : J.Party} (f : Fair p.mind) : AllFair (st.put i p) := fun j => by
  by_cases k : j = i
  · subst k; simpa only [State.put, update_self] using f
  · simpa only [State.put, update_of_ne k] using h j
theorem fair_rules (i reqs x) {p : Local Γ} (h : Fair p) : Leaves (fun y => Fair y.2) (rules (J := J) H a s i reqs x p) :=
  leaves_map (fair_memory (j := i) _ a s x _ h) fun _ => id
theorem fair_side (st : J.State) (i) :
    Robust.Proof.Approval.Keeps (fun x => Fair x.1) (fun _ _ => True) (side H a s streams st i) where
  rules y _ _ h := leaves_map (fair_rules i _ y h) fun _ => id
  sends _ _ _ _ _ h := h
  commits _ _ _ _ _ h := by
    simp only [side]; split_ifs
    · exact leaves_any (fun _ => by exact h) _
    · exact h
  reveals _ _ _ _ h := h
  passes _ _ _ _ h := leaves_any (fun _ => by exact h) _
  proves _ _ _ _ _ h := h
  answers _ _ _ _ _ h := h
theorem fair_acts {st : J.State} (h : AllFair st) (i x) : Leaves (fun y => AllFair y.2) (acts H a s streams st i x) :=
  leaves_map ((fair_side st i).front _ _ _ _ _ _ (fun y _ => by cases y <;> trivial) (h i)) fun _ f => h.put f
theorem fair_ends {st : J.State} (h : AllFair st) (i b B out) : Leaves AllFair (ends H a s st i b B out) := by
  have fold (reqs) (l : List (Robust.Ask Γ noRule)) (p : Local Γ) (f : Fair p) :
      Leaves Fair (l.foldlM (fun m x => Prod.snd <$> rules (J := J) H a s i reqs x m) p) := by
    induction l generalizing p with
    | nil => exact f
    | cons x l ih => rw [List.foldlM_cons]; exact leaves_bind (leaves_map (fair_rules i reqs x f) fun _ => id) ih
  exact leaves_bind (fold _ _ _ (h i)) fun _ f => h.put f
theorem fair_host (x) (st : J.State) (h : AllFair st) : Leaves (fun y => AllFair y.2) (Setup.host H a s hid streams x st) := by
  have book {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, Leaves (fun y => AllFair y.2) (k B)) :
      Leaves (fun y => AllFair y.2) (y.elim (pure (.refused, st)) k) := by
    cases y; exacts [h, hk _]
  have wait {c : Prop} [Decidable c] {p : J.Code (J.Answer × J.State)} (hp : Leaves (fun y => AllFair y.2) p) :
      Leaves (fun y => AllFair y.2) (if c then p else pure (.refused, st)) := by
    split; exacts [hp, h]
  have stop (y : J.Answer) (i b B out) : Leaves (fun y => AllFair y.2) ((y, ·) <$> ends H a s st i b B out) :=
    leaves_map (fair_ends h ..) fun _ => id
  rcases x with (z | z | z) | x
  iterate 3 exact leaves_then fun _ => h
  cases x <;> (unfold Setup.host; dsimp only)
  case fix => exact wait (leaves_then fun _ => h)
  case draw i => exact leaves_then fun _ => by split; exacts [h.put (h i), h]
  case start i x =>
    cases J.request x _ _
    · exact h
    · refine leaves_bind (fair_rules i _ _ (h i)) fun _ f => ?_
      split
      · exact leaves_then fun _ => by split; exacts [h.put f, h]
      · exact h
  case root i _ _ => exact wait (book fun B => leaves_then fun _ => by split; exacts [stop .., h.put (h i)])
  case list i _ _ => exact wait (book fun B => leaves_then fun _ => by split; exacts [stop .., h.put (h i)])
  case round i _ _ => exact wait (book fun B => leaves_then fun _ => by split; exacts [stop .., h.put (h i)])
  case ready =>
    refine wait (book fun B => leaves_then fun _ => ?_)
    split
    · exact leaves_then fun _ => by split; exacts [stop .., h]
    · exact h
  case opens =>
    refine book fun B => leaves_then fun _ => ?_
    split
    · exact leaves_map (P := AllFair) (by split; exacts [fair_ends h .., h]) fun _ => id
    · exact h
  case pads => exact book fun B => leaves_then fun _ => h
  case entry => exact book fun B => leaves_then fun _ => h
  case fail => exact wait (book fun B => stop ..)
  case run i r =>
    cases own _ r
    · exact h
    · exact wait (fair_acts h ..)
  case audit i l => cases l.mapM (item (st.party i).books); exacts [h, fair_acts h ..]
  case account j l => exact leaves_any (fun _ => by exact h.put (h j)) _
  case answer => exact wait (leaves_then fun _ => wait (leaves_then fun _ => h))
  case closeAttempt i x => cases item _ x; exacts [h, fair_acts h ..]
  case drop i k x => cases item _ x; exacts [h, fair_acts h ..]
  all_goals exact fair_acts h ..
/-- Each state that the game reaches has this property. -/
theorem fair_play {α : Type} (B : J.Caller α) : ∀ r ∈ (play H a s B).support, AllFair r.2 := by
  intro r hr
  obtain ⟨hid, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨t, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine lawWith_leaves (P := fun r : α × J.State => AllFair r.2)
    (leaves_map (leaves_served (P := fun r : α × J.State => AllFair r.2) (leaves_aside _ ?_) _ _) fun _ => id) z y hy
  exact leaves_serve (I := AllFair) fair_host B fun _ _ hx => absurd hx List.not_mem_nil
end Approving

theorem approved_parties : Approved := by
  intro H Γ G J a s α B _ r hr m ⟨y, e, card, j, _, x, ran⟩
  have fair {j x} (ran : r.2.Ran j y x) : Γ.admits m ∧ m ∈ (r.2.party j).mind.approves := by
    obtain ⟨⟨u, hu, rfl⟩, k⟩ := ran
    have : u.req.msg = m := (congrArg Engine.Named.msg k).trans e
    exact this ▸ (Approving.fair_play B r hr j u hu).1
  refine ⟨(fair ran).1, card.trans ((card_le_card fun i hi => ?_).trans (card_union_le _ _))⟩
  by_cases c : i ∈ G.corrupt
  · exact mem_union_left _ c
  · obtain ⟨x, ran⟩ := (mem_filter.1 hi).2.resolve_left c
    exact mem_union_right _ (mem_filter.2 ⟨mem_compl.2 c, (fair ran).2⟩)
theorem givenSigned : GivenSigned := by
  intro H Γ G J a s α B fits r hr m σ ⟨i, _, u, hu, c, b, x, l, e, _, _, ran, _⟩
  have big := (Approving.fair_play B r hr i u hu).2
  have few : #G.corrupt ≤ Γ.f := (card_le_card fits.corrupt).trans_eq G.plus.2
  obtain ⟨j, hj⟩ : (u.req.O \ G.corrupt).Nonempty := card_pos.1 (by have := le_card_sdiff G.corrupt u.req.O; omega)
  refine ⟨(mem (ρ := noRule) (r.2.party i).books Notes.start).naming u.req l, e, ?_, j, (mem_sdiff.1 hj).2, x j, ran j hj⟩
  refine big.trans (card_le_card fun j hj => mem_filter.2 ⟨hj, ?_⟩)
  by_cases k : j ∈ G.corrupt
  · exact .inl k
  · exact .inr ⟨x j, ran j (mem_sdiff.2 ⟨hj, k⟩)⟩
end ExactSeeds.Robust.Join.Proof
