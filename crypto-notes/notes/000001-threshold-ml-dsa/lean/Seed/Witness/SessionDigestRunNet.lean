import Seed.Witness.SessionRun
import Seed.Proof.SessionDigestsRound
/-! # A log that carries posts with digests between honest processes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session.Dig
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ} {Dg : Type}

section Programs
variable {τ : Types} {X : Type 1} (rd : Pr → Inbox p τ → (Option (Post p τ) → X) → X) (proc : F → Pr)
/-- The posts of the parties in T, as the member at j gets them. -/
def deliver (a : F → Option (Post p τ)) (T : Finset F) (j : F) : Inbox p τ :=
  fun i => if i ∈ T then (a i).map fun y => (y.2.1, y.2.2.1 j, y.2.2.2 j) else none
def sweep (x : F → Inbox p τ) : List F → (F → Option (Post p τ)) → ((F → Option (Post p τ)) → X) → X
  | [], a, k => k a
  | j :: L, a, k => rd (proc j) (x j) fun y => sweep x L (Function.update a j y) k
/-- Each party in M takes a round on the posts of all. -/
def stage (M : Finset F) (k : (F → Option (Post p τ)) → X) (a : F → Option (Post p τ)) : X :=
  sweep rd proc (deliver a M) M.toList a k
end Programs

/-- The draws on objects that the draws on digests give. -/
def pull (c : Real.Code w Dg) (z : Real.Draws w Dg Y) : w.Draws Y where
  part := z.part
  blind := z.blind
  key r := z.key (z.hash (.run r))
  pad r := z.pad (z.hash (.run r))
  stream r := z.stream (z.hash (.run r))
  weigh r i hd := z.weigh (z.hash (.run r)) i (Real.cut (p := p) r.1 (Real.dgHdr c z.hash r.1 hd))
  seed r := z.seed (z.hash (.run r))
  freshSeed := z.freshSeed
  freshTail := z.freshTail

variable {z : w.Draws Y} {r : w.τ.Run}
/-- The member holds honest posts of the committee alone. -/
structure Kept (z : w.Draws Y) (r : w.τ.Run) (m : Member p w.τ) : Prop where
  held : ∀ i d o, m.held i = some (d, o) → i ∈ p.committee r.1 ∧ d = hdealing z r i
  counted : ∀ i d, m.counted i = some d → i ∈ p.committee r.1 ∧ d = hdealing z r i
  files : ∀ j y, m.files j = some y → j ∈ p.committee r.1
  tally : ∀ i, (m.tally i).2 = ∅
/-- The post of i is honest in form. -/
def Fair (z : w.Draws Y) (r : w.τ.Run) (i : F) (y : Post p w.τ) : Prop := match y.2.1 with
  | .deal d => d = hdealing z r i ∧ y.2.2.1 = hparts z r i
  | .state x => ∀ l b id, x l = some (b, id) → id = (r, l, hdealing z r l)
  | .spread (some x) => x.1 = y.2.2.2 ∧ ∀ j ∉ p.committee r.1, x.1 j = none
  | .answer _ => False
  | .show _ => False
  | _ => True
theorem hparts_off {i j : F} (hj : j ∉ p.committee r.1) : hparts z r i j = none :=
  if_neg fun a => hj (membersOf_subset (mem_of_mem_erase a))

variable {c : Real.Code w Dg} {z' : Real.Draws w Dg Y} {π : Pr} {m : Member p w.τ} {M : Finset F}
  {a : F → Option (Post p w.τ)}
theorem reflects (hw : w.Ok N B ε η) (hr : (w.attempt π, m.joins) = r) (hm : Kept (pull c z') r m)
    (ha : ∀ i y, a i = some y → Fair (pull c z') r i y) :
    Real.Reflects c (pull c z') z' π m (deliver a M (w.point π)) := by
  subst hr
  have h0 := hw.zero (w.attempt π)
  have get : ∀ i b u v, deliver a M (w.point π) i = some (b, u, v) → ∃ y, a i = some y ∧ y.2.1 = b ∧
      y.2.2.1 (w.point π) = u ∧ y.2.2.2 (w.point π) = v := fun i b u v h => by
    unfold deliver at h
    split_ifs at h
    obtain ⟨y, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨y, e, rfl, rfl, rfl⟩
  refine ⟨⟨fun i d o h => ⟨(hm.held i d o h).1, by rw [(hm.held i d o h).2]; exact hparts_off h0⟩,
    fun i d h => ⟨(hm.counted i d h).1, by rw [(hm.counted i d h).2]; exact hparts_off h0⟩, hm.files⟩,
    fun i d u v h => ?_, fun i d o h => ⟨rfl, fun j y ⟨u, v⟩ h' b id hy _ => ?_, fun y ⟨u, v⟩ h' => ?_⟩,
    fun i y u v h => ?_⟩
  · obtain ⟨y, e, e1, e2, -⟩ := get _ _ _ _ h
    have f := ha i y e
    simp only [Fair, e1] at f
    obtain ⟨rfl, f⟩ := f
    refine ⟨hparts_off h0, rfl, fun x hx => ?_⟩
    have hx : hparts (pull c z') (w.attempt π, m.joins) i (w.point π) = some x := by rw [← f, e2]; exact hx
    refine iff_of_true ?_ hx.symm
    rw [Real.dgHdr, if_pos (hw.point π), show (hdealing (pull c z') (w.attempt π, m.joins) i).1 = hparts _ _ i from rfl,
      hparts_off (c.free_out _ _ (hw.point π)).1, hx]
    rfl
  · obtain ⟨y', e, e1, -⟩ := get _ _ _ _ h'
    have f := ha j y' e
    simp only [Fair, e1] at f
    rw [f i b id hy, (hm.held i d o h).2]
  · obtain ⟨y', e, e1, -⟩ := get _ _ _ _ h'
    have f := ha i y' e
    simp only [Fair, e1] at f
  · obtain ⟨y', e, e1, -, e3⟩ := get _ _ _ _ h
    have f := ha i y' e
    simp only [Fair, e1] at f
    intro x hx
    have hx : y.1 (w.point π) = some x := by rw [f.1, e3]; exact hx
    refine iff_of_true ?_ hx.symm
    rw [Real.dgSl, if_pos (hw.point π), f.2 _ (c.free_out _ _ (hw.point π)).1, hx]
    rfl
theorem parses {s : S} {i : F} {y : Post p w.τ} (h : Fair z r i y) : Real.Parses z' s (Real.dgB c z'.hash s y.2.1) := by
  obtain ⟨d, b, u⟩ := y
  cases b with
  | deal d => exact fun j hj => if_neg hj
  | state x => exact fun j hj => if_neg hj
  | spread x =>
    cases x with
    | none => trivial
    | some x => exact fun j hj => if_neg hj
  | «show» => exact h
  | _ => trivial

variable {Q St : Type} {R : Q → Type}
/-- A host that plays the game on digests behind view: ask x serves the call x. -/
def Serves (host : (x : Q) → St → R x × St) (view : St → Real.State w Dg) (rule : w.Rule) (real : Bool)
    (z : Real.Draws w Dg Y) (x : Real.Call w Dg) (ask : (x.Reply Y → Prog Q R α) → Prog Q R α) : Prop :=
  ∀ s, ∃ s', view s' = Real.step z (view s) rule x ∧
    ∀ k o, Runs host (k (Real.reply z (view s) real (view s') x)) s' o → Runs host (ask k) s o

variable (c z') (proc : F → Pr) (s : S) in
/-- The processes of M hold the images of the states m, and the images of the posts a are signed. -/
structure Net (M : Finset F) (σ : Real.State w Dg) (a : F → Option (Post p w.τ)) (m : F → Member p w.τ) : Prop where
  book : σ.book = {}
  fixed : σ.fixed = []
  mem : ∀ j ∈ M, σ.mem (proc j) = Real.dgM c z'.hash s (m j)
  log : ∀ i y, a i = some y → (proc i, Real.dgCtx c z'.hash y.1, Real.dgB c z'.hash s y.2.1) ∈ σ.log
variable (c z') (s : S) in
def image (a : F → Option (Post p w.τ)) : F → Option (Post p (Real.τ w Dg)) :=
  fun i => (a i).map (Real.dgPost c z'.hash s)
theorem deliver_image {s : S} (j : F) : deliver (image c z' s a) M j = Real.dgX c z'.hash s (deliver a M j) := by
  funext i
  simp only [deliver, image, Real.dgX]
  split_ifs
  · cases a i <;> rfl
  · rfl

variable {host : (x : Q) → St → R x × St} {view : St → Real.State w Dg} {rule : w.Rule} {real : Bool}
  {rd : Pr → Inbox p (Real.τ w Dg) → (Option (Post p (Real.τ w Dg)) → Prog Q R α) → Prog Q R α} {proc : F → Pr}
  {s : S}
theorem counts_mono {σ σ' : Real.State w Dg} {j b} (h1 : σ'.mem π = σ.mem π) (h2 : σ'.book = σ.book)
    (h3 : σ.log ⊆ σ'.log) (h : Real.Counts z' σ π j b) : Real.Counts z' σ' π j b := by
  unfold Real.Counts Real.Signed at *
  rw [h1, h2]
  split_ifs at h ⊢
  · exact ⟨h.1, h.2.imp id fun ⟨ρ, a1, a2, a3⟩ => ⟨ρ, a1, a2, h3 a3⟩⟩
  · obtain ⟨x, hx, h⟩ := h
    exact ⟨x, hx, fun ρ e => (h ρ e).imp id fun a => ⟨a.1, h3 a.2⟩⟩
/-- The join list under which process π takes its next round. -/
def nextJoins (π : Pr) (m : Member p (Real.τ w Dg)) (x : Inbox p (Real.τ w Dg)) : Joins (F := F) w.τ :=
  if m.last = some .join then Real.joinsIn (τ := Real.τ w Dg) (w.attempt π) x else m.joins
theorem sweep_runs (hs : ∀ π x, Serves host view rule real z' (.round π x) (rd π x))
    {x : F → Inbox p (Real.τ w Dg)} {m : F → Member p (Real.τ w Dg)} {y : F → Post p (Real.τ w Dg)} :
    ∀ (L : List F) (t : St), L.Nodup → (view t).book = {} → (∀ j ∈ L, w.point (proc j) = j) →
      (∀ j ∈ L, Session.round (Real.plan z') (Real.env z' (proc j) (nextJoins (proc j) ((view t).mem (proc j)) (x j)))
        ((view t).mem (proc j)) (x j) = some (m j, y j)) →
      (∀ j ∈ L, ∀ i b, x j i = some b →
        Real.Counts z' (view t) (proc j) i b.1 ∧ Real.Parses z' (w.attempt (proc j)) b.1) →
      ∃ t', (view t').book = (view t).book ∧ (view t').fixed = (view t).fixed ∧
        (∀ j ∈ L, (view t').mem (proc j) = m j) ∧
        (∀ π, (∀ j ∈ L, π ≠ proc j) → (view t').mem π = (view t).mem π) ∧ (view t).log ⊆ (view t').log ∧
        (∀ j ∈ L, (proc j, (y j).1, (y j).2.1) ∈ (view t').log) ∧
        (∀ r, (view t).record r ≠ none → (view t').record r ≠ none) ∧
        (∀ j ∈ L, (m j).passed → (view t').record (w.attempt (proc j), (m j).joins) ≠ none) ∧
        ∀ a k o, Runs host (k fun i => if i ∈ L then some (y i) else a i) t' o → Runs host (sweep rd proc x L a k) t o
  | [], t, _, _, _, _, _ => ⟨t, rfl, rfl, by simp, fun _ _ => rfl, List.Subset.refl _, by simp, fun _ h => h, by simp,
      fun a k r h => by simpa [sweep] using h⟩
  | j :: L, t, hn, hb, hp, hr, hc => by
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    have ne : ∀ i ∈ L, proc i ≠ proc j := fun i hi e =>
      hj ((hp j (by simp)).symm.trans ((congrArg w.point e).symm.trans (hp i (by simp [hi]))) ▸ hi)
    have ho : Real.out z' (view t) (proc j) (x j) = some (m j, y j) := by
      have e : (fun i => (x j i).filter fun b => Real.Counts z' (view t) (proc j) i b.1 ∧
          Real.Parses z' (w.attempt (proc j)) b.1) = x j := funext fun i => by
        rcases e : x j i with _ | b
        · rfl
        · simp [Option.filter, hc j (by simp) i b e]
      refine (if_pos (by simp [hb])).trans (Eq.trans ?_ (hr j (by simp)))
      refine congrArg₂ (fun J x => Session.round (Real.plan z') (Real.env z' (proc j) J) ((view t).mem (proc j)) x)
        (if_congr Iff.rfl (Eq.trans ?_ (congrArg (Real.joinsIn (τ := Real.τ w Dg) _) e)) rfl) e
      funext i
      unfold Real.joinsIn
      beta_reduce
      rcases (x j i).filter _ with _ | ⟨b, a⟩
      · rfl
      · cases b <;> rfl
    obtain ⟨t1, v1, run1⟩ := hs (proc j) (x j) t
    simp only [Real.step, ho] at v1
    simp only [Real.reply, ho, Option.map_some] at run1
    have hm : ∀ π, π ≠ proc j → (view t1).mem π = (view t).mem π := fun π h => by
      rw [v1]; exact Function.update_of_ne h _ _
    have hl : (view t).log ⊆ (view t1).log := by rw [v1]; exact List.subset_cons_self _ _
    have hb1 : (view t1).book = (view t).book := by rw [v1]
    obtain ⟨t', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := sweep_runs hs L t1 hn (hb1.trans hb)
      (fun i hi => hp i (by simp [hi])) (fun i hi => by rw [hm _ (ne i hi)]; exact hr i (by simp [hi]))
      fun i hi i' b e => ⟨counts_mono (hm _ (ne i hi)) hb1 hl (hc i (by simp [hi]) i' b e).1,
        (hc i (by simp [hi]) i' b e).2⟩
    refine ⟨t', b1.trans hb1, b2.trans (by rw [v1]), fun i hi => ?_, fun π hπ => ?_, List.Subset.trans hl b5,
      fun i hi => ?_, fun r e => b7 r ?_, fun i hi hpass => ?_, fun a k o hh => run1 _ o (b9 _ k o ?_)⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [b4 _ fun i' hi' => (ne i' hi').symm, v1]; simp
      · exact b3 i hi
    · rw [b4 π fun i hi => hπ i (by simp [hi]), hm π (hπ j (by simp))]
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact b5 (by rw [v1]; exact List.mem_cons_self)
      · exact b6 i hi
    · rw [v1]
      dsimp only
      split_ifs
      · simp
      · exact e
    · rcases List.mem_cons.1 hi with rfl | hi
      · refine b7 _ ?_
        rw [v1]
        dsimp only
        split_ifs with h
        · simp
        · exact fun e => h ⟨hpass, rfl, e⟩
      · exact b8 i hi hpass
    · convert hh using 3 with i
      by_cases e : i = j
      · subst e; simp
      · simp [e]

/-- A round of all parties in M on digests, from the round on objects. -/
theorem all_runs (hw : w.Ok N B ε η) (hs : ∀ π x, Serves host view rule real z' (.round π x) (rd π x))
    (h : Team w proc M s) {t : St} {m m' : F → Member p w.τ} {y : F → Post p w.τ} (hn : Net c z' proc s M (view t) a m)
    (ha : ∀ i ∉ M, a i = none)
    (hr : ∀ j ∈ M, Session.round w.plan (w.env (pull c z') (proc j)) (m j) (Session.deliver a M j) = some (m' j, y j))
    (hc : ∀ j ∈ M, ∀ i ∈ M, ∀ b, a i = some b → b.1 = context w.plan (w.env (pull c z') (proc j)) (m j) ∧
      ((m j).last = some .join ∨ (m j).joins = joinsOf w proc M))
    (hk : ∀ j ∈ M, Kept (pull c z') (runOf' w proc M s) (m j) ∧ (2 ≤ (m j).rank → (m j).joins = joinsOf w proc M))
    (hf : ∀ i b, a i = some b → Fair (pull c z') (runOf' w proc M s) i b) :
    ∃ t', Net c z' proc s M (view t') (each M y) m' ∧ (∀ r, (view t).record r ≠ none → (view t').record r ≠ none) ∧
      (∀ j ∈ M, (m' j).passed → (view t').record (s, (m' j).joins) ≠ none) ∧
      ∀ k o, Runs host (k (image c z' s (each M y))) t' o → Runs host (stage rd proc M k (image c z' s a)) t o := by
  have at' := fun j hj => (h.proc j hj).1
  have pt := fun j hj => (h.proc j hj).2
  have neat : ∀ j ∈ M, Real.Neat (w.attempt (proc j)) (m j) := fun j hj => by
    have k := (hk j hj).1
    rw [at' j hj]
    exact ⟨fun i d o e => ⟨(k.held i d o e).1, by rw [(k.held i d o e).2]; exact hparts_off (hw.zero _)⟩,
      fun i d e => ⟨(k.counted i d e).1, by rw [(k.counted i d e).2]; exact hparts_off (hw.zero _)⟩, k.files⟩
  obtain ⟨t', b1, b2, b3, -, -, b6, b7, b8, b9⟩ := sweep_runs (proc := proc) hs (x := deliver (image c z' s a) M)
    (m := fun j => Real.dgM c z'.hash s (m' j)) (y := fun j => Real.dgPost c z'.hash s (y j)) M.toList t
    M.nodup_toList hn.book (fun j hj => pt j (mem_toList.1 hj)) (fun j hj => by
      have hj := mem_toList.1 hj
      rw [hn.mem j hj, deliver_image, ← at' j hj, Real.round_dg (z := pull c z') (by
          rw [nextJoins, Real.joinsIn_dg]; rfl) (fun _ _ => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
        (fun h2 => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by
          have := reflects (M := M) (π := proc j) hw (by rw [(hk j hj).2 h2, at' j hj]) (hk j hj).1 hf
          rwa [pt j hj] at this⟩) fun i => by rw [(hk j hj).1.tally]; exact empty_subset _,
        show deliver a M j = Session.deliver a M j from rfl, hr j hj]
      rfl) fun j hj i b e => by
      have hj := mem_toList.1 hj
      simp only [deliver, image] at e
      split_ifs at e with hi
      obtain ⟨b', e1, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨b, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨c1, c2⟩ := hc j hj i hi b e2
      have hl := hn.log i b e2
      refine ⟨?_, by rw [at' j hj]; exact parses (hf i b e2)⟩
      unfold Real.Counts
      rw [hn.mem j hj]
      split_ifs with hlast
      · rw [at' j hj]
        refine ⟨h.sub hi, .inr ⟨proc i, at' i hi, pt i hi, ?_⟩⟩
        rw [c1, context, show (m j).last = _ from hlast] at hl
        exact at' j hj ▸ hl
      · refine ⟨w.keys (proc i), ?_, fun ρ e => .inr ?_⟩
        · exact (congrFun (c2.resolve_left hlast) i).trans (if_pos hi)
        · obtain rfl : proc i = ρ := Sum.inl.inj e
          refine ⟨pt i hi, ?_⟩
          have := Real.context_dg (c := c) (z := pull c z') (z' := z') (J := (m j).joins) (neat j hj)
          rw [at' j hj] at this
          rw [show (Real.dgM c z'.hash s (m j)).joins = (m j).joins from rfl, this, ← c1]
          exact hl
  refine ⟨t', ⟨b1.trans hn.book, b2.trans hn.fixed, fun j hj => b3 j (mem_toList.2 hj), fun i b e => ?_⟩, b7,
    fun j hj hp => at' j hj ▸ b8 j (mem_toList.2 hj) hp, fun k o e => b9 _ k o ?_⟩
  · have hi : i ∈ M := by by_contra hi; rw [each_off _ i hi] at e; cases e
    rw [each_on e]
    exact b6 i (mem_toList.2 hi)
  · convert e using 3 with i
    simp only [mem_toList, image, each]
    split_ifs with hi
    · rfl
    · rw [ha i hi]
end Seed.Witness.Session.Dig
