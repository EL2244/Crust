import SeedEngine.Specified.Proof.IdealJoint
import SeedEngine.Specified.Proof.HopsBase
/-! Counts, names and tuples in a step of the ideal code. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
open SeedEngine.Keyed.Proof (entries IsFix Ends.congr Ends.map Ends.map' Ends.seq Ends.pure Ends.calls Ends.mono Ends.bind Ends.via Ends.and Ends.triv)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {Y : Hashing G} {S : Streaming Y}

theorem joint_eq (c : G.Call) (s : G.Sim × G.Func) :
    joint X M c s = (fun r => (r.1.1, r.1.2, r.2)) <$> (front X M c s.1).serve (both X M) s.2 := rfl

/-! ## Counts -/

/-- The calls of the functionality that may make a call of the class `o`, where `b` says whether names are in this class. -/
def overBoth (o : G.Hash → Bool) (b : Bool) : G.Both → Bool
  | .inr (.hash z) => o z
  | .inl (.start ..) => b
  | _ => false

theorem both_calls {o : G.Hash → Bool} {b : Bool} (h : ∀ x, o (.name x) = b) (x : G.Both) (f : G.Func) :
    (both X M x f).Calls o (1 * (overBoth o b x).toNat) := by
  rw [one_mul]
  rcases x with c | c
  · cases c with
    | draw i => exact .ite (.map (.sample _ _)) trivial
    | start i x priv =>
      simp only [user]
      split
      exacts [trivial, .ite ⟨(congrArg Bool.toNat (h x)).le, fun _ => trivial⟩ trivial]
    | _ => trivial
  · cases c with
    | hash z => exact .map (.call z)
    | enter i n e offset =>
      simp only [adversary]
      repeat' split
      all_goals first | trivial | exact .map (.sample _ _)
    | _ => trivial

theorem served_calls {α : Type} {o : G.Hash → Bool} {b : Bool} (h : ∀ x, o (.name x) = b) {p : Prog G.Both (Both.Ans G) α} {n : ℕ}
    (hp : p.Calls (overBoth o b) n) (f : G.Func) : (p.serve (both X M) f).Calls o n :=
  (Prog.Calls.serve (both_calls h) hp f).mono (one_mul _).le

theorem spares_over {o : G.Hash → Bool} (l : ∀ g j i h b, o (.link g j i h b) = false) (b : Bool) (rid : G.Dg) (i : G.H) (n : ℕ) :
    Spares (fun x => overBoth o b (.inr x)) rid i n := ⟨l, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩

/-- The calls of a class with no link in a step of the simulator. -/
theorem front_over {o : G.Hash → Bool} (l : ∀ g j i h b, o (.link g j i h b) = false) (b : Bool) (c : G.Call) (s : G.Sim) :
    (front X M c s).Calls (overBoth o b) (match c with | .hash _ => 1 | .start .. => b.toNat | .reply .. => 2 | _ => 0) := by
  cases c with
  | hash z => exact .map (.call_one _)
  | fix k => exact acts_calls (.map (.call_zero rfl 0))
  | start i x priv =>
    refine .bind (b := 0) (.call _) fun a => ?_
    rcases a with _ | ⟨rid, k⟩
    exacts [trivial, .map (acts_calls (started_none ..))]
  | join i n y entry => exact none_then (.call_zero rfl 0) fun _ => acts_calls (join_none rfl rfl s (fun _ _ => spares_over l ..) y)
  | reply i n y entry =>
    exact .bind (a := 0) (b := 2) (.call_zero rfl 0) fun _ =>
      acts_calls (reply_two (k := 1) rfl (fun _ => Bool.toNat_le _) s (fun _ _ => spares_over l ..) y)
  | aside i n p y => exact acts_calls (aside_none rfl ..)
  | verdict i n y => exact acts_calls (verdict_none (fun _ => rfl) rfl ..)
  | _ => exact .map (.call_zero rfl 0)

theorem joint_tails (c : G.Call) (s : G.Sim × G.Func) : (joint X M c s).Calls (fun z => hopsTails (.inl z)) (2 * c.active.toNat) :=
  .map ((served_calls (b := true) (fun _ => rfl) (front_over (fun _ _ _ _ _ => rfl) true c s.1) s.2).mono
    (by cases c <;> simp [Call.active]))

/-! ## Requests and names of runs -/

/-- Each run that goes on holds a request of the profile and a name in `D`. -/
def RunsIn (X : G.Profile) (D : Set G.Dg) (s : G.Sim) : Prop :=
  ∀ i n L, s.runs i n = .joining L ∨ s.runs i n = .live L → (∃ x, X.parse x = some L.req) ∧ L.view.rid ∈ D

section Runs
variable {D : Set G.Dg} {s : G.Sim}

theorem RunsIn.put {s' : G.Sim} (hs : RunsIn X D s) {i : G.H} {n : ℕ} {b : G.Mirror} (e : s'.runs = put s.runs i n b)
    (hb : ∀ L, b = .joining L ∨ b = .live L → (∃ x, X.parse x = some L.req) ∧ L.view.rid ∈ D) : RunsIn X D s' := fun j m L h => by
  rw [e, put_apply] at h
  split_ifs at h
  exacts [hb L h, hs j m L h]

theorem RunsIn.live {s' : G.Sim} (hs : RunsIn X D s) {i : G.H} {n : ℕ} {L : G.Copy} (e : s'.runs = Setting.put s.runs i n (.live L))
    (hL : (∃ x, X.parse x = some L.req) ∧ L.view.rid ∈ D) : RunsIn X D s' :=
  hs.put e fun L' h => by
    rcases h with h | h <;> cases h
    exact hL

theorem RunsIn.ended {s' : G.Sim} (hs : RunsIn X D s) {i : G.H} {n : ℕ} (e : s'.runs = Setting.put s.runs i n .over) :
    RunsIn X D s' := hs.put e fun L' h => by rcases h with h | h <;> cases h

theorem runs_sends (hs : RunsIn X D s) (N : G.Matching) (j : G.H) (n : ℕ) {L : G.Copy}
    (hL : (∃ x, X.parse x = some L.req) ∧ L.view.rid ∈ D) (T : G.Track) :
    Common.Leaves (fun r => RunsIn X D r.2) (sends X N s j n L T) := by
  unfold sends
  dsimp only
  split
  · split
    · exact Ends.seq _ fun _ => Ends.pure (hs.live rfl hL)
    · exact Ends.pure (hs.live rfl hL)
  · exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.pure (hs.live rfl hL)

theorem runs_simulator (c : G.Bare) (hc : ∀ i n x rid, c = .started i n x rid → rid ∈ D) (hs : RunsIn X D s) :
    Common.Leaves (fun r => RunsIn X D r.2) (Setting.simulator X M c s) := by
  have stop {β : Type} (b : β) (i n) : Common.Leaves (fun r : β × G.Sim => RunsIn X D r.2) ((b, ·) <$> fails s i n) :=
    fun _ => hs.ended rfl
  cases c with
  | fix k => exact Ends.map _ fun _ => hs
  | started i n x rid =>
    rw [Setting.simulator]
    split
    · exact hs
    · next y hy =>
      exact Ends.seq _ fun _ => Ends.pure (hs.put rfl fun L h => by
        rcases h with h | h <;> cases h
        exact ⟨⟨x, hy⟩, hc _ _ _ _ rfl⟩)
  | join i n y =>
    rw [Setting.simulator]
    split
    · next L hL =>
      split
      · split
        · exact Ends.seq _ fun _ => runs_sends hs _ _ _ (hs _ _ _ (.inl hL)) _
        · exact stop _ _ _
      · exact hs
    · exact hs
  | reply i n e =>
    rw [Setting.simulator]
    split
    · next L hL =>
      split
      · split
        · refine Ends.bind (advance_leaves ..) fun o ho => ?_
          cases o with
          | none => exact stop _ _ _
          | some v =>
            have hv := hs _ _ L (.inr hL)
            rw [← (ho v rfl).1] at hv
            dsimp only
            split <;> exact Ends.seq _ fun _ => runs_sends (L := { L with view := v }) hs _ _ _ hv _
        · exact stop _ _ _
      · exact hs
    · exact hs
  | aside i n p y =>
    rw [Setting.simulator]
    split
    · next L hL =>
      split
      · exact Ends.pure (hs.live rfl (hs _ _ L (.inr hL)))
      · exact stop _ _ _
    · exact hs
  | verdict i n y =>
    rw [Setting.simulator]
    split
    · split
      · refine Ends.seq _ fun _ => ?_
        split
        · exact Ends.seq _ fun _ => Ends.pure (hs.ended rfl)
        · exact stop _ _ _
      · exact hs
    · exact hs
end Runs

/-- The invariant of the ideal code. -/
def IdealInv (X : G.Profile) (D : Set G.Dg) (s : G.Sim × G.Func) : Prop := RunsIn X D s.1 ∧ NamedIn D s.2

theorem IdealInv.mono {D D' : Set G.Dg} {s : G.Sim × G.Func} (h : IdealInv X D s) (l : D ⊆ D') : IdealInv X D' s :=
  ⟨fun i n L e => ⟨(h.1 i n L e).1, l (h.1 i n L e).2⟩, h.2.mono l⟩

theorem joint_gives (c : G.Call) {D : Set G.Dg} {s : G.Sim × G.Func} (h : IdealInv X D s) :
    Gives (joint X M c s) D fun r D' => IdealInv X D' r.2 := by
  have main {β : Type} {p : Prog G.Both (Both.Ans G) (β × G.Sim)} {D : Set G.Dg} {f : G.Func}
      (a : Common.Leaves (fun r => RunsIn X D r.2) p) (b : NamedIn D f) :
      Gives (p.serve (both X M) f) D fun r D' => IdealInv X D' (r.1.2, r.2) :=
    ((Gives.of_leaves (leaves_serve _ a f) D).and (Gives.serve (I := NamedIn) (fun x _ _ i => (both_gives x i).mono fun _ _ e => e.1)
      p b)).mono fun r D' e => ⟨fun i n L q => ⟨(e.1.1 i n L q).1, e.1.2 (e.1.1 i n L q).2⟩, e.2⟩
  have bare (c : G.Bare) (hc : ∀ i n x rid, c ≠ .started i n x rid) :
      Common.Leaves (fun r => RunsIn X D r.2) (acts (Setting.simulator X M c s.1)) :=
    Ends.via (runs_simulator c (fun _ _ _ _ e => absurd e (hc _ _ _ _)) h.1) _
  refine Gives.map (P := fun r D' => IdealInv X D' (r.1.2, r.2)) ?_ fun _ _ e => e
  cases c with
  | start i x priv =>
    simp only [front, serve_seq, serve_call]
    refine ((both_gives (M := M) (.inl (.start i x priv)) h.2).and (Gives.of_leaves (Ends.triv _) D)).bind fun r D' e => ?_
    obtain ⟨_ | ⟨rid, n⟩, f⟩ := r
    · exact ⟨(h.mono e.2.2).1, e.1.1⟩
    · exact main (Ends.map' (Ends.via (runs_simulator _ (fun _ _ _ _ q => by cases q; exact e.1.2 _ rfl) (h.mono e.2.2).1) _)
        fun _ q => q) e.1.1
  | fix k => exact main (bare (.fix k) nofun) h.2
  | join i n y entry => exact main (Ends.seq _ fun _ => bare (.join ..) nofun) h.2
  | reply i n y entry => exact main (Ends.seq _ fun _ => bare (.reply ..) nofun) h.2
  | aside i n p y => exact main (bare (.aside ..) nofun) h.2
  | verdict i n y => exact main (bare (.verdict ..) nofun) h.2
  | _ => exact main (Ends.map _ fun _ => h.1) h.2

/-! ## Tuples -/
section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem grow_via (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (k : (x : Q) → Prog Q' R' (R x)) (g : G.Dg) (j : G.H)
    (part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)) (n : ℕ) :
    (grow ask g j part n).via k = grow (fun z => (ask z).via k) g j (fun i z => (part i z).via k) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [grow, via_bind, via_pure, ih]

theorem trees_via (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (k : (x : Q) → Prog Q' R' (R x)) (P : G.Program) (g : G.Dg)
    (m : G.Msg) (l : List G.H) : (trees ask P g m l).via k = trees (fun z => (ask z).via k) P g m l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [trees, via_bind, via_pure, ih, grow_via]

theorem advance_via (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (P : G.Program) (j : G.H) (v : G.View)
    (sent : G.Msg) (e : G.Str) : advance ask X P j v sent e = (advance call X P j v sent e).via ask := by
  unfold advance
  dsimp only
  split
  · rfl
  · simp only [via_ite, via_bind, via_pure, via_call, via_map, trees_via]
end Via

variable (S) in
/-- A call of the hash as a call of code in query form. -/
abbrev hashing (z : G.Hash) : HopsProg S (Hash.Ans G z) := call (R := HopsAns S) (.inl z)

/-- The calls whose answers hold a tuple. -/
def tupled : G.Hash → Bool
  | .chain .. | .coin .. => true
  | _ => false

theorem blind_of_calls {α : Type} {short : Finset G.Tail} {p : Prog G.Hash (Hash.Ans G) α} (h : p.Calls tupled 0) :
    HopsBlind short (p.via (hashing S)) :=
  .of_calls (Prog.Calls.via (k := 1) (fun z => by cases z <;> first | exact .call_zero rfl _ | exact .call_one _) h)

theorem advance_blind {short : Finset G.Tail} {P : G.Program} (h : ∀ t ∉ short,
    (∀ r u, P.coins r (u, t) = P.coins r (0, t)) ∧ ∀ b u, P.expand b (u, t) = P.expand b (0, t)) (j : G.H) (v : G.View)
    (sent : G.Msg) (e : G.Str) : HopsBlind short (advance (hashing S) X P j v sent e) := by
  have coin (b rid o) : HopsBlind short (P.expand b <$> hashing S (.coin rid b o)) := fun a => by
    refine ⟨congrArg Prog.ret ?_, trivial⟩
    simp only [hopsDrop]
    split_ifs with c
    exacts [rfl, ((h _ c).2 b a.1).symm]
  have tree (g m l) : HopsBlind short (trees (hashing S) P g m l) :=
    .of_calls (trees_none (ask := hashing S) (fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) ..)
  unfold advance
  dsimp only
  split
  · trivial
  split
  · trivial
  refine fun a => ⟨?_, ?_⟩
  · simp only [hopsDrop]
    split
    · rfl
    · next c => simp only [Prog.bind_ret_left, ← (h _ c).1 _ a.2.1]
  · simp only [Prog.bind_ret_left]
    split
    · refine HopsBlind.bind (coin _ _ _) fun _ => ?_
      split
      exacts [HopsBlind.bind (tree _ _ _) fun _ => trivial, trivial]
    · split
      · refine HopsBlind.bind (coin _ _ _) fun _ => ?_
        split
        exacts [HopsBlind.bind (tree _ _ _) fun _ => trivial, trivial]
      · rw [pure_bind]
        split
        exacts [HopsBlind.bind (tree _ _ _) fun _ => trivial, trivial]

theorem joint_blind {short : Finset G.Tail} (h : ∀ x y, X.parse x = some y → ∀ t ∉ short,
    (∀ r u, y.prog.coins r (u, t) = y.prog.coins r (0, t)) ∧ ∀ b u, y.prog.expand b (u, t) = y.prog.expand b (0, t))
    {c : G.Call} (hc : ∀ z, c ≠ .hash z) {D : Set G.Dg} {s : G.Sim × G.Func} (hs : RunsIn X D s.1) :
    HopsBlind short ((joint X M c s).via (hashing S)) := by
  have few := served_calls (X := X) (M := M) (o := tupled) (b := false) (fun _ => rfl) (front_over (X := X) (M := M) (fun _ _ _ _ _ => rfl) false c s.1) s.2
  have none' {β : Type} {p : G.Acts β} (a : p.Calls (fun x => overBoth tupled false (.inr x)) 0) (f : G.Func) :
      HopsBlind short (((acts p).serve (both X M) f).via (hashing S)) :=
    blind_of_calls (served_calls (fun _ => rfl) (acts_calls a) f)
  rw [joint_eq, via_map]
  refine HopsBlind.map ?_ _
  cases c with
  | hash z => exact absurd rfl (hc z)
  | reply i n e entry =>
    simp only [front, serve_seq, serve_call, user, pure_bind]
    generalize ({ s.2 with entry := put s.2.entry i n (some fun _ => entry) } : G.Func) = f
    cases hL : s.1.runs i n with
    | live L =>
      cases hT : s.1.tracks L.view.rid with
      | none => simp only [Setting.simulator, hL, hT]; trivial
      | some T =>
        by_cases hl : L.view.len < L.req.prog.last
        · obtain ⟨⟨x, hx⟩, -⟩ := hs i n L (.inr hL)
          have e₁ : (fun z (f : G.Func) => ((call (Adv.hash z) : G.Acts _).via fun c => call (R := Both.Ans G) (.inr c)).serve (both X M) f) =
              fun z f => (·, f) <$> call z := rfl
          rw [reply_eq hL hT hl, acts, via_bind, serve_seq, advance_via, via_via, serve_via, e₁, serve_still, via_self, via_bind, via_map,
            ← advance_via]
          exact ((advance_blind (h x _ hx) ..).map _).bind fun r => none' (afterView_none rfl _ _ _ fun _ _ =>
            spares_over (fun _ _ _ _ _ => rfl) ..) _
        · simp only [Setting.simulator, hL, hT, if_neg hl]
          exact none' (.map (.map (.call_zero rfl 0))) _
    | _ => simp only [Setting.simulator, hL]; trivial
  | _ => exact blind_of_calls few

end SeedEngine.Specified.Proof
