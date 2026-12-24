import Refine.Seed.Proof.BatchTop.Carries.Counts

/-! # Paths of the machine on bytes, and the reduction to ML-DSA -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)
open _root_.Seed (Sig)
open scoped ENNReal

variable {st : setup.Setup} {G : Given st} {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G} {g : Ghost G}
  {a : Holder} {c : CCall G} {cs ys : List (CCall G)} {α : Type} {z : CDraws G}

theorem read_mono {σ σ' : Scene F (τ G)} (h1 : σ.corrupt ⊆ σ'.corrupt) (h2 : σ.exposed ⊆ σ'.exposed) (h : Read σ a) :
    Read σ' a := by
  unfold Read at h ⊢
  split
  · rw [if_pos ‹_›] at h; exact h1 h
  · rw [if_neg ‹_›] at h; exact h2 h
theorem step_grows {F : Type} [Field F] {τ : _root_.Seed.Phase.Types} (H : Host F τ) (σ : Scene F τ) (u : Act F τ) :
    σ.corrupt ⊆ (H.step σ u).corrupt ∧ σ.exposed ⊆ (H.step σ u).exposed := by
  cases u <;> simp only [Host.step]
  · split
    · exact ⟨fun _ h => by simp [h], subset_rfl⟩
    · split
      · exact ⟨fun _ h => by simp [h], fun _ h => by simp [h]⟩
      · exact ⟨subset_rfl, subset_rfl⟩
  · exact ⟨subset_rfl, subset_rfl⟩
  · split <;> exact ⟨subset_rfl, subset_rfl⟩
  · split <;> exact ⟨subset_rfl, subset_rfl⟩
theorem mNext_keeps : (Read g.σ a → Read (mNext T Nm vk y g c).σ a) ∧
    (mNext T Nm vk y g c).signed = ((asked T Nm vk y g c).map fun r => (r.1, r.2.1)).toList ++ g.signed := by
  unfold mNext
  cases c with
  | game u =>
    simp only [moved]
    split
    · exact ⟨id, rfl⟩
    · refine ⟨fun h => ?_, rfl⟩
      cases u with
      | act u => exact read_mono (step_grows _ _ u).1 (step_grows _ _ u).2 h
      | _ => exact h
  | round j b =>
    simp only [moved, asked]
    rcases outcome T Nm vk j (Rust.nats b.val) y g with _ | _ | _ | ⟨m, o⟩
    · exact ⟨id, rfl⟩
    · exact ⟨id, rfl⟩
    · exact ⟨id, rfl⟩
    · exact ⟨read_mono (step_grows (host y) (unfiltered g.σ) _).1 subset_rfl, rfl⟩
  | fix k b =>
    simp only [moved]
    refine ⟨fun h => ?_, rfl⟩
    split <;> exact h
  | _ => exact ⟨id, rfl⟩
theorem read_later (h : ys <:+ cs) : Read (gAfter T Nm vk y ys).σ a → Read (gAfter T Nm vk y cs).σ a :=
  later (P := fun cs => Read (gAfter T Nm vk y cs).σ a) (fun _ _ => mNext_keeps.1) h

instance : Nonempty (CDraws G) := inferInstance
instance : Nonempty (Key × CDraws G) := ⟨(0, Classical.arbitrary _)⟩
/-- The call c forges a signature under a's key after the calls cs. -/
abbrev ForgedAt (a : Holder) (z : CDraws G) (cs : List (CCall G)) (c : CCall G) : Prop :=
  Forged z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 (gOn z cs) a c
/-- No inputs have met, and no call has forged. -/
def Good (z : CDraws G) (cs : List (CCall G)) : Prop :=
  ¬ (gOn z cs).met ∧ ∀ a c ys, c :: ys <:+ cs → ¬ ForgedAt a z ys c
/-- The first bad call forges a signature under a's key. -/
def Hit (a : Holder) (z : CDraws G) (cs : List (CCall G)) : Prop :=
  ∃ c ys, c :: ys <:+ cs ∧ Good z ys ∧ ForgedAt a z ys c

theorem Good.tail (h : Good z cs) (hy : ys <:+ cs) : Good z ys :=
  ⟨fun m => h.1 (met_later hy m), fun a c zs hz => h.2 a c zs (hz.trans hy)⟩
theorem Good.unforged (ok : Ok G) (h : Good z cs) : ¬ (gOn z cs).forged := by
  induction cs with
  | nil => exact id
  | cons c cs ih =>
    intro f
    rcases forged_of ok f with f | ⟨a, f⟩
    · exact ih (h.tail (List.suffix_cons _ _)) f
    · exact h.2 a c cs List.suffix_rfl f
theorem bad_cases (h : ¬ Good z cs) : (gOn z cs).met ∨ ∃ a ∈ committee st ×ˢ (Finset.univ : Finset Bool), Hit a z cs := by
  induction cs with
  | nil => exact absurd ⟨id, fun _ _ _ e => by simp at e⟩ h
  | cons c cs ih =>
    by_cases k : Good z cs
    · by_contra n
      rw [not_or] at n
      refine h ⟨n.1, fun a d ys e f => ?_⟩
      rcases List.suffix_cons_iff.1 e with e | e
      · cases e
        exact n.2 ⟨a, Finset.mem_product.2 ⟨f.1, Finset.mem_univ _⟩, _, _, List.suffix_rfl, k, f⟩
      · exact k.2 a d ys e f
    · exact (ih k).imp (met_later (List.suffix_cons _ _)) fun ⟨a, ha, d, ys, e, f⟩ =>
        ⟨a, ha, d, ys, e.trans (List.suffix_cons _ _), f⟩

variable (a)
/-- The draws with the challenge's seed in a's place. -/
abbrev seeded (u : Key × CDraws G) : CDraws G := (u.2.1, Function.update u.2.2.1 a u.1, u.2.2.2)
theorem keys_seeded (u : Key × CDraws G) :
    Function.update (keysOf G u.2.2.1) a ((sig G a.2).keygen u.1).1 = keysOf G (seeded a u).2.1 := by
  funext b
  by_cases e : b = a
  · subst e; simp [keysOf]
  · simp [keysOf, Function.update_of_ne e]
variable (G) in
abbrev Noted := Ghost G × List Msg × Option (Msg × Option (List ℕ))
/-- The reduction's answers and state under the signer, with the signer's log. -/
def forging (u : Key × CDraws G) (c : CCall G) (s : Noted G × List Msg) : c.Reply × Noted G × List Msg :=
  let vk := keysOf G (seeded a u).2.1
  let found := s.1.2.2 <|> ((offered u.2.2.2.1 u.2.2.2.2 vk u.2.1 s.1.1 c).find? fun o =>
    o.1 = a ∧ (sig G a.2).verify ((sig G a.2).keygen u.1).1 o.2.1 o.2.2 ∧ o.2.1 ∉ s.1.2.1).map (·.2)
  let reply (v : Option (List ℕ)) := answer u.2.2.2.1 u.2.2.2.2 vk u.2.1 s.1.1 u.2.2.1 v c
  let g := mNext u.2.2.2.1 u.2.2.2.2 vk u.2.1 s.1.1 c
  match asked u.2.2.2.1 u.2.2.2.2 vk u.2.1 s.1.1 c with
  | none => (reply none, (g, s.1.2.1, found), s.2)
  | some r => if r.1 ≠ a then (reply (signWith G u.2.2.1 r), (g, s.1.2.1, found), s.2)
    else if found.isSome then (reply none, (g, s.1.2.1, found), s.2)
    else (reply ((sig G a.2).sign ((sig G a.2).keygen u.1).2 r.2.1 r.2.2), (g, r.2.1 :: s.1.2.1, found), r.2.1 :: s.2)
abbrev forgingAfter (u : Key × CDraws G) (cs : List (CCall G)) :=
  _root_.Seed.Tree.run (forging a u) (({ σ := .start G.first }, [], none), []) cs
/-- The reduction holds a forgery. -/
def Won (u : Key × CDraws G) (cs : List (CCall G)) : Prop :=
  ∃ v ∈ (forgingAfter a u cs).1.2.2, (sig G a.2).verify ((sig G a.2).keygen u.1).1 v.1 v.2 ∧
    v.1 ∉ (forgingAfter a u cs).2
instance : Fintype (Key × CDraws G) := .ofFinite _
theorem euf_eq (𝒜 : Adversary G α) : (sig G a.2).euf (toEuf a 𝒜) =
    (_root_.Seed.Tree.prob (fun u cs c => (forging a u c (forgingAfter a u cs)).1) 𝒜
      fun _ u cs => Won a u cs).toReal := by
  unfold Sig.euf
  refine _root_.Seed.Tree.chance_joined _ _ [] (fun s z => forger z a ((sig G a.2).keygen s).1)
    (fun _ => ({ σ := .start G.first }, [], none)) (fun _ r => r.2.2.2) (forging a) (fun u c s t => ?_) 𝒜 _
    (fun s => ?_) _
  · unfold forger forging mNext
    dsimp only
    rw [keys_seeded]
    rcases asked u.2.2.2.1 u.2.2.2.2 (keysOf G (seeded a u).2.1) u.2.1 s.1 c with _ | r
    · rfl
    · dsimp only
      split_ifs
      · rfl
      · rfl
      · rw [lawWith_map, lawWith_call, PMF.pure_map]
  · unfold toEuf
    rw [lawWith_call_seq, PMF.pure_bind]
    rfl

variable {a} {u : Key × CDraws G}
theorem forging_state : (forgingAfter a u cs).1.1 = gOn (seeded a u) cs ∧
    (forgingAfter a u cs).1.2.1 = (forgingAfter a u cs).2 := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    rw [show forgingAfter a u (c :: cs) = (forging a u c (forgingAfter a u cs)).2 from rfl, gOn,
      gAfter_cons, ← gOn, ← ih.1]
    unfold forging
    dsimp only
    split
    · exact ⟨rfl, ih.2⟩
    · split_ifs
      exacts [⟨rfl, ih.2⟩, ⟨rfl, ih.2⟩, ⟨rfl, congrArg _ ih.2⟩]
theorem won_step (h : Won a u cs) : Won a u (c :: cs) := by
  obtain ⟨v, hv, h⟩ := h
  unfold Won
  rw [show forgingAfter a u (c :: cs) = (forging a u c (forgingAfter a u cs)).2 from rfl]
  unfold forging
  simp only [Option.mem_def.1 hv, Option.orElse_eq_orElse, Option.orElse_some, Option.isSome_some, if_true]
  split
  · exact ⟨v, rfl, h⟩
  · split_ifs <;> exact ⟨v, rfl, h⟩

theorem forged_le (𝒜 : Adversary G α) {rep : List (CCall G) → (c : CCall G) → c.Reply}
    (hrep : ∀ cs c, Good (seeded a u) (c :: cs) → rep cs c = mReply (seeded a u) (gOn (seeded a u) cs) c) :
    _root_.Seed.Tree.val rep (fun _ zs => if Hit a (seeded a u) zs then 1 else 0) 𝒜 [] ≤
      _root_.Seed.Tree.val (fun cs c => (forging a u c (forgingAfter a u cs)).1)
        (fun _ zs => if Won a u zs then 1 else 0) 𝒜 [] := by
  refine _root_.Seed.Tree.val_couple _ _ (Hit a (seeded a u)) _ (fun cs => (forgingAfter a u cs).1.2.2 = none ∧
    (∀ m, m ∈ (forgingAfter a u cs).2 ↔ (a, m) ∈ (gOn (seeded a u) cs).signed) ∧
    ¬ Read (gOn (seeded a u) cs).σ a ∧ Good (seeded a u) cs)
    (fun cs h ⟨c, ys, e, _, f⟩ => absurd f (h.2.2.2.2 a c ys e)) (fun cs c ⟨h1, h2, h3, h4⟩ => ?_) 𝒜 []
    ⟨rfl, fun _ => iff_of_false nofun nofun, by unfold Read; split <;> exact Finset.notMem_empty _, id,
      fun _ _ _ h => by simp at h⟩
  have e : forgingAfter a u (c :: cs) = (forging a u c (forgingAfter a u cs)).2 := rfl
  obtain ⟨s1, s2⟩ := forging_state (a := a) (u := u) (cs := cs)
  have kv : keysOf G (seeded a u).2.1 a = ((sig G a.2).keygen u.1).1 := by simp [keysOf]
  rcases hf : (offered u.2.2.2.1 u.2.2.2.2 (keysOf G (seeded a u).2.1) u.2.1 (forgingAfter a u cs).1.1 c).find? fun o =>
      o.1 = a ∧ (sig G a.2).verify ((sig G a.2).keygen u.1).1 o.2.1 o.2.2 ∧
        o.2.1 ∉ (forgingAfter a u cs).1.2.1 with _ | o
  swap
  · refine .inr (.inl fun zs hz => later (P := Won a u) (fun _ _ => won_step) hz ?_)
    have ho := List.find?_some hf
    simp only [decide_eq_true_eq] at ho
    unfold Won
    rw [e]
    unfold forging
    simp only [h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_some, Option.isSome_some, if_true]
    split
    · exact ⟨_, rfl, ho.2.1, s2 ▸ ho.2.2⟩
    · split_ifs <;> exact ⟨_, rfl, ho.2.1, s2 ▸ ho.2.2⟩
  have h5 : ¬ ForgedAt a (seeded a u) cs c := fun ⟨_, _, o, o1, o2, o3, o4⟩ =>
    List.find?_eq_none.1 hf o (s1 ▸ o1) (decide_eq_true ⟨o2, kv ▸ o3, by rw [s2, h2]; exact o4⟩)
  have past : (∀ ys d, c :: cs <:+ ys → Good (seeded a u) ys → ¬ ForgedAt a (seeded a u) ys d) →
      ∀ zs, c :: cs <:+ zs → ¬ Hit a (seeded a u) zs := fun k zs hz ⟨d, ys, hy, g1, g2⟩ => by
    rcases List.suffix_or_suffix_of_suffix hy hz with w | w <;> rcases List.suffix_cons_iff.1 w with w | w
    · cases w; exact h5 g2
    · exact h4.2 a d ys w g2
    · cases w; exact h5 g2
    · exact k ys d w g1 g2
  by_cases hg : Good (seeded a u) (c :: cs)
  swap
  · exact .inr (.inr (past fun ys _ w g1 _ => hg (g1.tail w)))
  by_cases h6 : Read (gOn (seeded a u) (c :: cs)).σ a
  · exact .inr (.inr (past fun ys _ w _ g2 => g2.2.1 (read_later w h6)))
  have sd : ∀ s, answer u.2.2.2.1 u.2.2.2.2 (keysOf G (seeded a u).2.1) u.2.1 (gOn (seeded a u) cs) (seeded a u).2.1 s c =
      answer u.2.2.2.1 u.2.2.2.2 (keysOf G (seeded a u).2.1) u.2.1 (gOn (seeded a u) cs) u.2.2.1 s c := fun s => by
    cases c with
    | signSeed b =>
      exact ite_congr rfl (fun d => congrArg some (Function.update_of_ne (fun d' : b = a => h3 (d' ▸ d)) ..)) fun _ => rfl
    | _ => rfl
  have sw : ∀ r, r.1 ≠ a → signWith G (seeded a u).2.1 r = signWith G u.2.2.1 r := fun r h => by
    simp only [signWith, Function.update_of_ne h]
  have sa : ∀ r, r.1 = a → signWith G (seeded a u).2.1 r =
      (sig G a.2).sign ((sig G a.2).keygen u.1).2 r.2.1 r.2.2 := fun r h => by
    simp only [signWith, h, Function.update_self]
  have sg : (gOn (seeded a u) (c :: cs)).signed = _ := (mNext_keeps (a := a) (g := gOn (seeded a u) cs) (c := c)).2
  rw [s1] at hf
  refine .inl ⟨⟨?_, fun m => ?_, h6, hg⟩, ?_⟩
  rotate_left 2
  · rw [hrep cs c hg, mReply, sd]
    unfold forging
    simp only [s1, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    rcases asked u.2.2.2.1 u.2.2.2.2 (keysOf G (seeded a u).2.1) u.2.1 (gOn (seeded a u) cs) c with _ | r
    · rfl
    · by_cases d : r.1 = a
      · simp [d, sa _ d]
      · simp [d, sw _ d]
  · rw [e]
    unfold forging
    simp only [s1, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    split
    · rfl
    · split_ifs <;> rfl
  · rw [e, sg]
    unfold forging
    simp only [s1, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    rcases asked u.2.2.2.1 u.2.2.2.2 (keysOf G (seeded a u).2.1) u.2.1 (gOn (seeded a u) cs) c with _ | r
    · exact h2 m
    · by_cases d : r.1 = a
      · simp [d, h2]
      · simp [d, h2, Ne.symm d, Prod.ext_iff]

/-- In a game that answers as the machine does on good paths, the first bad call forges with a chance of Forge at most. -/
theorem hit_le (𝒜 : Adversary G α) {rep : CDraws G → List (CCall G) → (c : CCall G) → c.Reply}
    (hrep : ∀ z cs c, Good z (c :: cs) → rep z cs c = mReply z (gOn z cs) c) :
    (_root_.Seed.Tree.prob rep 𝒜 fun _ z cs =>
      ∃ a ∈ committee st ×ˢ (Finset.univ : Finset Bool), Hit a z cs).toReal ≤ forge 𝒜 := by
  have one : ∀ a, (_root_.Seed.Tree.prob rep 𝒜 fun _ z cs => Hit a z cs).toReal ≤ (sig G a.2).euf (toEuf a 𝒜) :=
    fun a => by
    let e : Key × CDraws G ≃ CDraws G × Key :=
      ⟨fun u => (seeded a u, u.2.2.1 a), fun v => (v.1.2.1 a, v.1.1, Function.update v.1.2.1 a v.2, v.1.2.2),
        fun u => by simp, fun v => by simp [seeded]⟩
    rw [euf_eq, ← _root_.Seed.Tree.prob_comp e]
    exact ENNReal.toReal_mono (_root_.Seed.Tree.prob_ne_top _ _ _) (_root_.Seed.Tree.prob_le_of_equiv (Equiv.refl _) _ _
      𝒜 _ _ fun u => forged_le 𝒜 (hrep (seeded a u)))
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => _root_.Seed.Tree.prob_ne_top _ _ _)
    (_root_.Seed.Tree.prob_exists_le rep 𝒜 _ fun (a : Holder) _ z cs => Hit a z cs)).trans
    ((ENNReal.toReal_sum fun _ _ => _root_.Seed.Tree.prob_ne_top _ _ _).trans_le (Finset.sum_le_sum fun a _ => one a))

end Refine.Seed.BatchTop.Proof.Wrap
