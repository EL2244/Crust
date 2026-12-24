import Refine.Gyre.Proof.Code
import Common.Threshold.Proof.Serve
/-! # The game on the code is the game on the specification -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Classical Common gyre Rust
open _root_.Gyre Common.Threshold.Witness

section Onto
variable {Q Q' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} (I : σ → Prop) (φ : σ → σ')
/-- The program `p'` is `p` with its states mapped, and `p` ends in good states. -/
def Onto (p' : Prog Q' R' (β × σ')) (p : Prog Q' R' (β × σ)) : Prop := p' = (fun r => (r.1, φ r.2)) <$> p ∧ Leaves (fun r => I r.2) p
variable {I φ}
theorem onto_pure {v' : β × σ'} {v : β × σ} (e : v' = (v.1, φ v.2)) (h : I v.2) : Onto I φ (pure v' : Prog Q' R' _) (pure v) :=
  ⟨e ▸ rfl, h⟩
theorem onto_draw (d : PMF α) {g' : α → β × σ'} {g : α → β × σ} (h : ∀ a, g' a = ((g a).1, φ (g a).2) ∧ I (g a).2) :
    Onto I φ (g' <$> sample d : Prog Q' R' _) (g <$> sample d) :=
  ⟨congrArg (Prog.draw d) (funext fun a => congrArg Prog.ret (h a).1), fun a => (h a).2⟩
theorem bind_leaves {P : α → Prop} (p : Prog Q' R' α) (h : Leaves P p) {k k' : α → Prog Q' R' β} (e : ∀ a, P a → k a = k' a) :
    p >>= k = p >>= k' := by
  induction p with
  | ret a => exact e a h
  | draw d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask x f ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem serve_onto (H' : (x : Q) → σ' → Prog Q' R' (R x × σ')) (H : (x : Q) → σ → Prog Q' R' (R x × σ))
    (h : ∀ x s, I s → Onto I φ (H' x (φ s)) (H x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    p.serve H' (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve H s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext fun b => ih b s hs)
  | ask x f ih =>
    show (H' x (φ s) >>= fun r => (f r.1).serve H' r.2) = (fun r => (r.1, φ r.2)) <$> (H x s >>= fun r => (f r.1).serve H r.2)
    rw [(h x s hs).1, Pg.bind_map, Pg.map_bind]
    exact bind_leaves _ (h x s hs).2 fun r hr => ih r.1 r.2 hr
end Onto

section Host
variable [X : Ext] (O : Party.Oracles) (wide : Bool) (R : Bool → member.Member → Party.Member → Prop) (lk : ℕ → Bytes) (ik : ℕ → Party.Identity)
/-- The state of the game on the specification that a state of the game on the code stands for. -/
def shadow (s : Party.State (code O wide)) : Party.State (Party.machine O H E Ends wide) :=
  ⟨s.linked, s.record, s.procs.map fun x => (x.1, x.2.1, x.2.2.2), s.disk.map fun x => (x.1, share x.2), s.approved⟩
structure Tied (s : Party.State (code O wide)) : Prop where
  (record : ∀ c ∈ s.record, c.label.length = 32 ∧ c.origin.length = 64 ∧ c.parent.length = 64) 
  (procs : ∀ x ∈ s.procs, R true x.2.2.1 x.2.2.2 ∧ Party.Owns (lk x.1) x.2.2.2 ∧ x.2.2.2.Lists (ik x.1))
  (disk : ∀ x ∈ s.disk, ShareIs x.2 (share x.2) ∧ (share x.2).link = lk x.1)
variable {O wide R lk ik}
theorem shadow_first (s : Party.State (code O wide)) (i : ℕ) :
    ((shadow O wide s).disk.find? (·.1 = i)).map (·.2) = ((s.disk.find? (·.1 = i)).map (·.2)).map share := by
  simp only [shadow, List.find?_map]
  exact (Option.map_map ..).trans (Option.map_map share (fun x : ℕ × task.Share => x.2) _).symm
theorem shadow_stored (s : Party.State (code O wide)) (i : ℕ) (n : Bytes) : (shadow O wide s).stored i n = (s.stored i n).map share := by
  simp only [shadow, Party.State.stored, List.find?_map]
  exact (Option.map_map ..).trans (Option.map_map share (fun x : ℕ × task.Share => x.2) _).symm
theorem Tied.found {s : Party.State (code O wide)} (h : Tied O wide R lk ik s) (P : ℕ × task.Share → Bool) : Sound ((s.disk.find? P).map (·.2)) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ha
  exact (h.disk x (List.mem_of_find?_eq_some hx)).1
theorem Tied.under {s : Party.State (code O wide)} (h : Tied O wide R lk ik s) {P : ℕ × task.Share → Bool} {i : ℕ} (hP : ∀ x, P x = true → x.1 = i) :
    ∀ a ∈ ((s.disk.find? P).map (·.2)).map share, a.link = lk i := by
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact hP x (List.find?_some hx) ▸ (h.disk x (List.mem_of_find?_eq_some hx)).2
end Host
/-- The link seed of each party. -/
def seedOf {n : ℕ} (links : Fin n → Party.Seed) (i : ℕ) : Bytes := List.ofFn (Circuit.nth links (i - 1))

theorem answer_onto (hW : Words64) (p : Engine.Setup) (κ : Party.Fixed) (g : Party.Table) [X : Ext] (wide : Bool) {R}
    (S : Simulates (Party.oracles κ g) R) (hκ : ∀ s, (κ.keygen s).1.length < 2 ^ 32 ∧ (κ.keygen s).2.length < 2 ^ 32)
    (ids links : Fin p.N → Party.Seed) (x : Party.Move) (s : Party.State (code (Party.oracles κ g) wide))
    (hs : Tied (Party.oracles κ g) wide R (seedOf links) (Party.identity p κ ids · []) s) :
    Onto (Tied (Party.oracles κ g) wide R (seedOf links) (Party.identity p κ ids · [])) (shadow (Party.oracles κ g) wide)
      (Party.answer p κ g (Party.machine (Party.oracles κ g) H E Ends wide) ids links x (shadow _ wide s))
      (Party.answer p κ g (code (Party.oracles κ g) wide) ids links x s) := by
  have fits (i : ℕ) : Fits (Party.identity p κ ids i []) := held_identity (Party.identity p κ ids i []) (hκ _).1 (hκ _).2 (by simp [Party.identity])
  cases x with
  | hash x => exact onto_pure rfl hs
  | link i purpose =>
    simp only [Party.answer, show (shadow _ wide s).linked = s.linked from rfl]
    split
    · exact onto_draw _ fun v => ⟨rfl, hs.record, hs.procs, hs.disk⟩
    · exact onto_pure rfl hs
  | record c =>
    simp only [Party.answer, show (shadow _ wide s).linked = s.linked from rfl, show (shadow _ wide s).record = s.record from rfl]
    split
    · rename_i h
      exact onto_pure rfl ⟨fun c' hc => by cases hc; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1.1, h.2.2.2.2.2.1.2⟩, hs.procs, hs.disk⟩
    · exact onto_pure rfl hs
  | join i job =>
    have fin (q : Option ((code (Party.oracles κ g) wide).σ × Bytes)) (hr : ∀ y, q = some y → R true y.1.1 y.1.2 ∧ Party.Owns (seedOf links i) y.1.2 ∧
        y.1.2.Lists (Party.identity p κ ids i [])) :
        let y := (q.elim (throw .outOfTurn, s) fun y => (pure y.2, { s with procs := s.procs ++ [(i, job, y.1)] }) :
          Except Party.Abort Bytes × Party.State (code (Party.oracles κ g) wide))
        ((q.map fun y => (y.1.2, y.2)).elim (throw .outOfTurn, shadow _ wide s) fun y =>
          (pure y.2, { shadow _ wide s with procs := (shadow _ wide s).procs ++ [(i, job, y.1)] })) = (y.1, shadow _ wide y.2) ∧
          Tied _ wide R (seedOf links) (Party.identity p κ ids · []) y.2 := by
      cases q with
      | none => exact ⟨rfl, hs⟩
      | some y =>
        refine ⟨by simp only [shadow, Option.map_some, Option.elim_some, List.map_append]; rfl, hs.record, fun z hz => ?_, hs.disk⟩
        rcases List.mem_append.1 hz with hz | hz
        · exact hs.procs z hz
        · obtain rfl := List.mem_singleton.1 hz
          exact hr y rfl
    have e1 := shadow_first s i
    have e2 := shadow_stored s i
    have len : (shadow _ wide s).procs.length = s.procs.length := by simp [shadow]
    obtain ⟨linked, record, procs, disk, approved⟩ := s
    cases record with
    | none => exact onto_pure rfl hs
    | some c =>
      have key (v : Party.Seed) (held : Option task.Share) (hh : Sound held) (ho) := code_join S wide (fits i) (hs.record c rfl) job i
        (link := List.ofFn (Circuit.nth links (i - 1))) (fresh := List.ofFn v) List.length_ofFn List.length_ofFn hh ho
      simp only [Party.answer, show (shadow _ wide ⟨linked, some c, procs, disk, approved⟩).record = some c from rfl, len]
      split
      swap
      · exact onto_pure rfl hs
      refine onto_draw _ fun v => ?_
      cases job with
      | keygen =>
        obtain ⟨e, hr⟩ := key v _ (hs.found (·.1 = i)) (hs.under fun _ => of_decide_eq_true)
        dsimp only; erw [e1, e]; exact fin _ hr
      | sign n B w =>
        obtain ⟨e, hr⟩ := key v (Party.State.stored ⟨linked, some c, procs, disk, approved⟩ i n) (hs.found _)
          (hs.under fun _ h => (of_decide_eq_true h).1)
        dsimp only; erw [e2, e]; exact fin _ hr
  | deliver n b =>
    simp only [Party.answer]
    split
    · exact onto_pure rfl hs
    rename_i hb
    rw [show (shadow _ wide s).procs[n]? = (s.procs[n]?).map fun x => (x.1, x.2.1, x.2.2.2) from List.getElem?_map ..]
    cases hx : s.procs[n]? with
    | none => exact onto_pure rfl hs
    | some x =>
      obtain ⟨x1, e1, r1⟩ := code_step S wide hW (fits x.1) (hs.procs x (List.mem_of_getElem? hx)).1 (hs.procs x (List.mem_of_getElem? hx)).2.2 (not_le.1 hb)
      obtain ⟨r, x2, e2, r2, e3, r3⟩ := code_take S wide (x := (x1, _)) r1 (hs.found (·.1 = x.1))
      have e4 := shadow_first s x.1
      generalize hy : Party.Member.step (Party.oracles κ g) H E Ends x.2.2.2 _ b = y at e1 e2 r2 e3
      generalize hz : y.2.takeShare _ = z at r2 e2 e3
      have own : Party.Owns (seedOf links x.1) z.2 ∧ ∀ a ∈ z.1, a.1.link = seedOf links x.1 := by
        rw [← hz, ← hy]; exact ((hs.procs x (List.mem_of_getElem? hx)).2.1.step _ _).take _
      have lists : z.2.Lists (Party.identity p κ ids x.1 []) := by
        rw [← hz, ← hy]; exact ((hs.procs x (List.mem_of_getElem? hx)).2.2.step _ _).take _
      have m1 : (Party.machine (Party.oracles κ g) H E Ends wide).step x.2.2.2 (Party.identity p κ ids x.1 []) b = y := hy
      have m2 : (Party.machine (Party.oracles κ g) H E Ends wide).take y.2 (((shadow _ wide s).disk.find? (·.1 = x.1)).map (·.2)) = z :=
        e4 ▸ hz
      obtain ⟨z1, z2⟩ := z
      subst e3
      dsimp only [Option.map, Option.elim] at m2 e2 ⊢
      erw [m1, m2, e1, e2]
      refine onto_pure ?_ ⟨hs.record, fun z hz => ?_, fun z hz => ?_⟩
      · cases r <;> simp only [shadow, List.map_set, List.map_append] <;> rfl
      · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        exacts [hs.procs z hz, ⟨r2, own.1, lists⟩]
      · rcases List.mem_append.1 hz with hz | hz
        · exact hs.disk z hz
        · cases r with
          | none => cases hz
          | some a =>
            obtain rfl := List.mem_singleton.1 hz
            exact ⟨r3 a.1 rfl, own.2 (share a.1, a.2) rfl⟩
  | approve n ctx m =>
    simp only [Party.answer]
    split
    · exact onto_pure rfl hs
    rename_i hb
    rw [show (shadow _ wide s).procs[n]? = (s.procs[n]?).map fun x => (x.1, x.2.1, x.2.2.2) from List.getElem?_map ..]
    rcases hx : s.procs[n]? with _ | ⟨i, _ | ⟨nm, B, w⟩, x⟩
    · exact onto_pure rfl hs
    · exact onto_pure rfl hs
    obtain ⟨x1, e1, r1⟩ := code_approve S wide hW (hs.procs _ (List.mem_of_getElem? hx)).1 (not_le.1 hb)
    simp only [Option.map_some, shadow_stored]
    cases s.stored i nm with
    | none => exact onto_pure rfl hs
    | some h =>
      simp only [Option.map_some, Option.elim_some]
      rw [e1]
      refine onto_pure (by simp only [shadow, List.map_set]; rfl) ⟨hs.record, fun z hz => ?_, hs.disk⟩
      rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      exacts [hs.procs z hz, ⟨r1, (hs.procs _ (List.mem_of_getElem? hx)).2⟩]
  | endorse i nm m =>
    simp only [Party.answer, shadow_stored]
    split
    · exact onto_pure rfl hs
    cases s.stored i nm with
    | none => exact onto_pure rfl hs
    | some h => exact onto_draw _ fun v => ⟨rfl, hs.record, hs.procs, hs.disk⟩

theorem bind_same {Q α β : Type} {R : Q → Type} (p : Prog Q R α) {k k' : α → Prog Q R β} (e : ∀ a, k a = k' a) : p >>= k = p >>= k' :=
  congrArg _ (funext e)
theorem bind_onto {Q α β γ : Type} {R : Q → Type} {p : Prog Q R α} {p' : Prog Q R β} {f : α → β} (e : p' = f <$> p)
    {k : α → Prog Q R γ} {k' : β → Prog Q R γ} (h : ∀ a, k a = k' (f a)) : p >>= k = p' >>= k' := by
  rw [e, Pg.bind_map]; exact bind_same _ h
/-- Two machines give one game if a map of states carries the runs of one to those of the other. -/
theorem game_eq (p : Engine.Setup) (κ : Party.Fixed) (M M' : Party.Table → Party.Machine) (NG N : ℕ) (𝒜 : Party.Adversary)
    (φ : ∀ g, Party.State (M g) → Party.State (M' g)) (f : ∀ g, (M g).Held → (M' g).Held)
    (run : ∀ g ids links vk, (𝒜 vk).serve (Party.answer p κ g (M' g) ids links) ⟨[], none, [], [], []⟩ =
      (fun r => (r.1, φ g r.2)) <$> (𝒜 vk).serve (Party.answer p κ g (M g) ids links) ⟨[], none, [], [], []⟩)
    (opened : ∀ g s, (φ g s).opened = s.opened) (approved : ∀ g s, (φ g s).approved = s.approved)
    (disk : ∀ g s, (φ g s).disk = s.disk.map fun x => (x.1, f g x.2)) (key : ∀ g h, (M' g).sharing (f g h) = (M g).sharing h) :
    Party.game p κ M H E NG N 𝒜 = Party.game p κ M' H E NG N 𝒜 := by
  unfold Party.game
  generalize unif Party.Table = d
  refine congrArg Env.closed.Pr (bind_same _ fun g => bind_same _ fun ids => bind_same _ fun links => ?_)
  refine bind_onto (run g ids links _) fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
  simp only [Party.State.born, opened, approved, disk, List.find?_map, Function.comp_def, key]
  cases List.find? _ s.disk
  · rfl
  · simp only [Option.map_some, key]
theorem played_of (members : ∀ [Ext] (O : Party.Oracles), Words64 → Answers O → Members O) : Played := by
  intro hW p κ X wide NG N 𝒜 _ hs hA
  have hκ := hs.short
  refine game_eq p κ _ _ NG N 𝒜 (fun g => @shadow (X g) _ wide) (fun _ => share) (fun g ids links vk => ?_) (fun g s => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  · obtain ⟨R, S⟩ := @members (X g) (Party.oracles κ g) hW (hA g)
    exact serve_onto _ _ (@answer_onto hW p κ g (X g) wide R S hκ ids links) (𝒜 vk) ⟨[], none, [], [], []⟩
      (@Tied.mk (X g) _ _ _ _ _ _ (fun _ h => nomatch h) (fun _ h => nomatch h) fun _ h => nomatch h)
  · simp only [Party.State.opened, shadow]
    exact congrArg List.dedup (List.flatMap_map ..)
end Refine.Gyre
