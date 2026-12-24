import MoulinTables.Proof.Engine.Opened.Closed

/-! # The late world and the second host, call by call, under a fixed hash -/
noncomputable section
namespace MoulinTables.Opened.Steps
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog
open MoulinTables.Run.Local (leaves_map leaves_map' leaves_seq leaves_bind leaves_true leaves_ite leaves_via bind_leaves)
open Func Closed Quiet
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α β σ : Type}
variable (X : G.Profile) (M : G.Program → G.Matching) (k : G.Dg → G.Sets → G.Stream) (γ : (z : G.Hash) → Hash.Ans G z)

variable (Y P) in
abbrev Rest := Prog (Own Y P) Own.Ans
variable (S P) in
abbrev Pair := G.Func × Notes S P
abbrev act := MoulinCores.Run.Enters.both X M
def pin (z : G.Hash) : Rest Y P (Hash.Ans G z) := pure (γ z)
/-- The functionality above the answers of the binder. -/
def upper : (c : Ask S P ⊕ Own Y P) → Pair S P → Rest Y P (Two Ask.Ans Own.Ans c × Pair S P)
  | .inl a, s => (fun r => (r.1.1, r.1.2, r.2)) <$> ((office X M a s.1).serve (lateCode X k) s.2).via (pin γ)
  | .inr z, s => (·, s) <$> call z
/-- The binder above the functionality. -/
def lower : (c : Ask S P ⊕ Own Y P) → Pair S P → Rest Y P (Two Ask.Ans Own.Ans c × Pair S P)
  | .inl a, s => (fun r => (r.1.1, r.2, r.1.2)) <$> (((binder X a s.2).via (showing k)).serve (act X M) s.1).via (pin γ)
  | .inr z, s => (·, s) <$> call z
/-- The table of the late world, once streams are named. -/
def full (f : G.Func) : Option (Known G) := f.known.map fun _ _ => k
def abs (s : Pair S P) : Pair S P := (swap (full k s.1) s.1, s.2)
/-- Salts come after an admission and are noted. -/
def Salted (s : Pair S P) : Prop := ∀ i, s.1.salt i ≠ none → s.2.salted ∧ s.1.known.isSome
structure Inv (s : Pair S P) : Prop where
  agree : Agree (full k s.1) s.1
  unused : s.1.known = none → ∀ p rid, ¬ Uses s.1 p rid
  salted : Salted s
/-- Both hosts run the code alike, and it ends in `J`. -/
def Alike (x : Code S P α) (s : Pair S P) (J : α → Pair S P → Prop) : Prop :=
  (fun r => (r.1, abs k r.2)) <$> x.serve (upper X M k γ) s = x.serve (lower X M k γ) (abs k s) ∧
    Leaves (fun r => J r.1 r.2) (x.serve (upper X M k γ) s)

section Rules
variable {X M k γ} {s : Pair S P}
theorem Alike.pure {a : α} {J : α → Pair S P → Prop} (h : J a s) : Alike X M k γ (pure a) s J := ⟨rfl, h⟩
theorem Alike.bind {x : Code S P α} {f : α → Code S P β} {J J'} (h : Alike X M k γ x s J) (h' : ∀ a t, J a t → Alike X M k γ (f a) t J') :
    Alike X M k γ (x >>= f) s J' := by
  refine ⟨?_, by rw [serve_seq]; exact leaves_bind h.2 fun r j => (h' _ _ j).2⟩
  rw [serve_seq, serve_seq, ← h.1, bind_map_left, map_bind]
  exact bind_leaves h.2 fun r j => (h' _ _ j).1
theorem Alike.map {x : Code S P α} {f : α → β} {J : β → Pair S P → Prop} (h : Alike X M k γ x s fun a => J (f a)) : Alike X M k γ (f <$> x) s J := by
  rw [map_eq_pure_bind]; exact h.bind fun a t j => .pure j
theorem Alike.mono {x : Code S P α} {J J' : α → Pair S P → Prop} (h : Alike X M k γ x s J) (i : ∀ a t, J a t → J' a t) : Alike X M k γ x s J' :=
  ⟨h.1, leaves_mono h.2 fun r => i r.1 r.2⟩
theorem Alike.sample (l : PMF α) : Alike X M k γ (sample l : Code S P α) s fun _ t => t = s := ⟨rfl, fun _ => rfl⟩
theorem Alike.call {c} {J} (e : (fun r => (r.1, abs k r.2)) <$> upper X M k γ c s = lower X M k γ c (abs k s))
    (l : Leaves (fun r => J r.1 r.2) (upper X M k γ c s)) : Alike X M k γ (call c) s J := by
  rw [Alike, serve_call, serve_call]; exact ⟨e, l⟩
theorem Alike.silent {x : Code S P α} (h : x.Calls (fun _ => true) 0) {J : α → Prop} (l : Leaves J x) : Alike X M k γ x s fun a t => J a ∧ t = s := by
  induction x with
  | ret a => exact .pure ⟨l, rfl⟩
  | draw m f ih => exact (Alike.sample m).bind fun b t e => e ▸ ih b (h b) (l b)
  | ask c f ih => exact absurd h.1 (by simp)
theorem Alike.serve {Q : Type} {R : Q → Type} {h : (c : Q) → σ → Code S P (R c × σ)} {J : Pair S P → Prop}
    (e : ∀ c u t, J t → Alike X M k γ (h c u) t fun _ => J) (x : Prog Q R α) (u : σ) (j : J s) : Alike X M k γ (x.serve h u) s fun _ => J := by
  induction x generalizing u s with
  | ret a => exact .pure j
  | draw m f ih => exact (Alike.sample m).bind fun b t e => e ▸ ih b u j
  | ask c f ih => exact (e c u s j).bind fun r t j' => ih r.1 r.2 j'
end Rules

/-! ## Calls of the functionality -/
/-- A call for a name whose note would change. -/
def news (n : Notes S P) : G.Hash → Bool
  | .name x => decide (n.noted (γ (.name x)) ≠ (X.parse x).map (·.prog))
  | _ => false
theorem hashes_kept (n : Notes S P) {x : Prog G.Hash (Hash.Ans G) α} (h : x.Calls (news X γ n) 0) :
    (((x.via fun z => core (.hash z)).serve (lateCode X k) n).via (pin γ) : Rest Y P _) = (·, n) <$> x.via (pin γ) := by
  induction x using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, map_bind, fun b => ih b (h b)]
  | hc z f ih =>
    have e : news X γ n z = false := by simpa using h.1
    have one : (lateCode X k (.hash z) n).via (pin γ) = (pure (γ z, n) : Rest Y P _) := by
      cases z with
      | name y =>
        have : n.noted (γ (.name y)) = (X.parse y).map (·.prog) := by simpa [news] using e
        simp only [lateCode, via_map, via_call, pin, map_pure, ← this, update_eq_self]
      | _ => rfl
    simp only [via_bind, via_call, serve_seq, core, serve_call, one, pure_bind, map_bind]
    exact ih _ (by have := h.2 (γ z); rw [e] at this; exact this)
/-- A call that both hosts hand to the functionality. -/
theorem plain {c : G.Both} {s : Pair S P} (o : Agree (full k s.1) s.1) (fx : fixes c = false)
    (up : office X M (.func c : Ask S P) s.1 = (act X M c s.1).via fun z => core (.hash z))
    (low : binder X (.func c : Ask S P) s.2 = (·, s.2) <$> call (R := Late.Ans) (.inl c)) (q : (act X M c s.1).Calls (news X γ s.2) 0)
    {J : Both.Ans G c × G.Func → Prop} (l : Leaves (fun r => J r ∧ r.2.known = s.1.known) (act X M c s.1)) :
    Alike X M k γ (ask (.func c)) s fun a t => J (a, t.1) ∧ t.2 = s.2 := by
  have u : upper X M k γ (.inl (.func c)) s = (fun r => (r.1, r.2, s.2)) <$> (act X M c s.1).via (pin γ) := by
    rw [upper, up, hashes_kept X k γ s.2 q, Functor.map_map]
  have l' := leaves_via l (pin (Y := Y) (P := P) γ)
  refine .call ?_ (u ▸ leaves_map' l' fun r h => ⟨h.1, rfl⟩)
  rw [u, lower, show (abs k s).2 = s.2 from rfl, low, via_map, via_call, showing, serve_map, serve_call, show (abs k s).1 = swap (full k s.1) s.1 from rfl,
    show act X M c _ = _ from both_swap X M o c fx]
  simp only [via_map, Functor.map_map]
  exact map_leaves l' fun r h => by simp only [abs, full, h.2]
theorem Inv.kept {s t : Pair S P} (j : Inv k s) (a : Kept s.1 t.1) (b : t.1.salt = s.1.salt) (c : s.2.salted → t.2.salted) : Inv k t :=
  ⟨by rw [full, a.2.1]; exact j.agree.kept a, fun e p rid u => j.unused (a.2.1 ▸ e) p rid (a.2.2 p rid u),
    fun i h => ⟨c (j.salted i (b ▸ h)).1, a.2.1 ▸ (j.salted i (b ▸ h)).2⟩⟩
theorem name_alike (x : G.Name) {s : Pair S P} (j : Inv k s) : Alike X M k γ (ask (.func (.inr (.hash (.name x))))) s
    fun _ t => Inv k t ∧ news X γ t.2 (.name x) = false :=
  .call rfl ⟨j.kept k (Kept.refl _) rfl id, by simp [news]⟩
theorem draw_alike (i : G.H) {s : Pair S P} (j : Inv k s) : Alike X M k γ (ask (.func (.inl (.draw i)))) s fun _ => Inv k := by
  have e : (full k s.1).isSome = s.1.known.isSome := Option.isSome_map ..
  by_cases c : i ∉ G.corrupt ∧ s.1.known.isSome
  · have c' : i ∉ G.corrupt ∧ (abs k s).1.known.isSome := ⟨c.1, e ▸ c.2⟩
    refine .call ?_ ?_
    · simp only [upper, lower, office, binder, if_pos c, via_map, via_call, showing, serve_map, serve_call, core, lateCode, act,
        MoulinCores.Run.Enters.both, user, if_pos c', via_sample, Functor.map_map, Option.isSome_some, or_true]
      rfl
    · simp only [upper, office, if_pos c, via_map, serve_map, serve_call, core, lateCode, Functor.map_map]
      exact leaves_map _ fun a => ⟨j.agree.kept (Kept.refl _), j.unused, fun _ _ => ⟨trivial, c.2⟩⟩
  · have c' : ¬ (i ∉ G.corrupt ∧ (abs k s).1.known.isSome) := fun h => c ⟨h.1, e ▸ h.2⟩
    refine .call ?_ ?_
    · simp only [upper, lower, office, binder, if_neg c, via_map, via_call, showing, serve_map, serve_call, act,
        MoulinCores.Run.Enters.both, user, if_neg c', map_pure, serve_pure, via_pure, Option.isSome_none, Bool.false_eq_true, or_false]
    · simp only [upper, office, if_neg c]
      exact j
theorem func_alike (c : G.Both) (h : heavy c = false) {s : Pair S P} (j : Inv k s) : Alike X M k γ (ask (.func c)) s fun _ => Inv k := by
  obtain ⟨fx, st⟩ : fixes c = false ∧ starts c = false := by simpa [heavy] using h
  by_cases d : ∃ i, c = .inl (.draw i)
  · obtain ⟨i, rfl⟩ := d; exact draw_alike X M k γ i j
  by_cases n : ∃ x, c = .inr (.hash (.name x))
  · obtain ⟨x, rfl⟩ := n; exact (name_alike X M k γ x j).mono fun _ _ => And.left
  have dr : draws c = false := by
    rcases c with c | c
    · cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ d
    · rfl
  refine (plain X M k γ j.agree fx ?_ ?_ ?_ (J := fun r => Kept s.1 r.2 ∧ r.2.salt = s.1.salt)
    (leaves_mono (leaves_and (both_kept s.1 X M c fx st) (both_salt X M s.1 c dr st)) fun r a => ⟨a, a.1.2.1⟩)).mono
    fun a t e => j.kept k e.1.1 e.1.2 (e.2 ▸ id)
  · rcases c with c | c
    · cases c <;> first | rfl | cases dr
    · rfl
  · rcases c with c | c
    · cases c <;> first | rfl | cases dr
    · cases c with
      | hash z => cases z <;> first | rfl | exact absurd ⟨_, rfl⟩ n
      | _ => rfl
  · by_cases z : hashes c = false
    · exact (both_silent X M s.1 c z st).of_le fun _ _ => rfl
    · obtain ⟨y, rfl⟩ : ∃ z, c = .inr (.hash z) := by
        rcases c with c | c
        · exact absurd rfl z
        · cases c <;> first | exact ⟨_, rfl⟩ | exact absurd rfl z
      refine (Calls.call_zero ?_ 0).map
      cases y <;> first | rfl | exact absurd ⟨_, rfl⟩ n

/-! ## Answers of the binder -/
/-- A call that both hosts answer by the same code on notes. -/
theorem noted {c : Ask S P} {s : Pair S P} {x : ∀ {Q : Type} {R : Q → Type}, Prog Q R (c.Ans × Notes S P)}
    (hx : ∀ {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (c : Q) → Prog Q' R' (R c)), (x : Prog Q R _).via g = x) {φ : c.Ans → G.Func}
    (up : (office X M c s.1).serve (lateCode X k) s.2 = (fun r => ((r.1, φ r.1), r.2)) <$> x) (low : (binder X c s.2).via (showing k) = x)
    (same : ∀ a, swap (full k (φ a)) (φ a) = swap (full k s.1) s.1) {J : c.Ans × Notes S P → Prop} (l : Leaves J (x : Rest Y P _)) :
    Alike X M k γ (ask c) s fun a t => J (a, t.2) ∧ t.1 = φ a := by
  have u : upper X M k γ (.inl c) s = (fun r => (r.1, φ r.1, r.2)) <$> x := by rw [upper, up, via_map, hx, Functor.map_map]
  refine .call ?_ (u ▸ leaves_map' l fun r h => ⟨h, rfl⟩)
  rw [u, lower, show (abs k s).2 = s.2 from rfl, low, serve_closed hx, via_map, hx]
  simp only [Functor.map_map, abs, same]
theorem Inv.notes {s t : Pair S P} (j : Inv k s) (a : Closed.Same s.2 t.2) (b : t.1 = s.1) : Inv k t :=
  j.kept k (b ▸ Kept.refl _) (b ▸ rfl) fun h => a.1 ▸ h
theorem page_alike (y) {s : Pair S P} (j : Inv k s) : Alike X M k γ (ask (.page y)) s fun _ => Inv k :=
  (noted X M k γ (c := .page y) (x := s.2.leaf y) (fun g => leaf_via g _ y) (φ := fun _ => s.1) (by simp only [office, serve_map, core, serve_call, lateCode])
    (leaf_via ..) (fun _ => rfl) (leaf_same _ y)).mono fun _ _ e => j.notes k e.1 e.2
theorem seed_alike (c) {s : Pair S P} (j : Inv k s) : Alike X M k γ (ask (.seed c)) s fun _ => Inv k := by
  by_cases h : s.2.salted ∧ (s.2.noted c.2.2.1).isSome ∧ s.2.Open c
  · refine (noted X M k γ (c := .seed c) (x := s.2.lay c (k c.2.2.1 c.2.2.2) >>= fun n => n.cell c) (fun g => ?_) (φ := fun _ => s.1)
      (by simp only [office, serve_map, core, serve_call, lateCode, if_pos h]) ?_ (fun _ => rfl) (J := fun r => Closed.Same s.2 r.2)
      (leaves_bind (lay_same _ _ _) fun n a => leaves_mono (cell_same n c) fun _ => a.trans)).mono fun _ _ e => j.notes k e.1 e.2
    · rw [via_bind, lay_via]; exact congrArg _ (funext fun n => cell_via g n c)
    · simp only [binder, if_pos h]
      refine (via_bind (showing k) (s.2.lay c (k c.2.2.1 c.2.2.2)) fun n => n.cell c).trans ?_
      rw [lay_via]; exact congrArg _ (funext fun n => cell_via _ n c)
  · exact (noted X M k γ (c := .seed c) (x := s.2.cell c) (fun g => cell_via g _ c) (φ := fun _ => s.1)
      (by simp only [office, serve_map, core, serve_call, lateCode, if_neg h]) (by simp only [binder, if_neg h]; exact cell_via ..) (fun _ => rfl)
      (cell_same _ c)).mono fun _ _ e => j.notes k e.1 e.2
theorem admit_alike (x κ) {s : Pair S P} (j : Inv k s) : Alike X M k γ (ask (.admit x κ)) s fun _ => Inv k := by
  obtain ⟨f, n⟩ := s
  refine .call ?_ ?_
  · obtain ⟨hid, _ | t, _, _, _, _, _, _, _, _, _, _⟩ := f <;> rfl
  · show Inv k ({ f with known := some (f.known.getD (Classical.arbitrary _)) }, { n with keys := some (x, κ) })
    refine ⟨⟨rfl, fun p rid u => ?_⟩, nofun, fun i h => ⟨(j.salted i h).1, rfl⟩⟩
    cases e : f.known with
    | none => exact absurd u (j.unused e p rid)
    | some t => simpa only [Func.streams, Func.swap, full, e, Option.map, Option.getD] using j.agree.2 p rid u
/-- The state after a start that was taken: the table serves all pairs in use but the new one. -/
structure Nearly (p : G.Program) (rid : G.Dg) (s : Pair S P) : Prop where
  agree : ∀ p' rid', Uses s.1 p' rid' → (p' = p ∧ rid' = rid) ∨ (Func.swap (full k s.1) s.1).streams p' rid' = s.1.streams p' rid'
  known : s.1.known.isSome
  now : s.2.salted
theorem values_alike (p rid) {s : Pair S P} (j : Nearly k p rid s) : Alike X M k γ (ask (.values p rid)) s fun _ => Inv k := by
  refine (noted X M k γ (c := .values p rid) (x := Notes.gather p rid (k rid) (univ.erase G.plus).toList s.2) (fun g => gather_via g _ ..)
    (φ := fun a => { s.1 with known := s.1.known.map fun t => update t p (update (t p) rid fun U => (a U).1) })
    (by simp only [office, serve_map, core, serve_call, lateCode, if_pos j.now])
    (by simp only [binder, if_pos j.now]; exact gather_via (showing k) s.2 p rid (k rid) _)
    (fun a => by simp only [Func.swap, full, Option.map_map]; rfl) (gather_same _ p rid _ _)).mono ?_
  rintro a ⟨f, n⟩ ⟨⟨e, v⟩, rfl⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 j.known
  refine ⟨⟨by simp [full], fun p' rid' u => ?_⟩, by simp [ht], fun i _ => ⟨e.1 ▸ j.now, by simp [ht]⟩⟩
  by_cases d : p' = p ∧ rid' = rid
  · obtain ⟨rfl, rfl⟩ := d
    funext U
    simp only [Func.streams, Func.swap, full, ht, Option.map, Option.getD, update_self, pick]
    split_ifs with h
    exacts [rfl, (v U (by simp [h])).symm]
  · have := (j.agree p' rid' u).resolve_left d
    simp only [Func.streams, Func.swap, full, ht, Option.map, Option.getD] at this ⊢
    rw [this]
    by_cases b : p' = p
    · subst b; rw [update_self, update_of_ne fun h => d ⟨rfl, h⟩]
    · rw [update_of_ne b]

/-! ## Code -/
theorem quiet_alike {x : Code S P α} (h : x.Calls loud 0) {s : Pair S P} (j : Inv k s) : Alike X M k γ x s fun _ => Inv k := by
  induction x generalizing s with
  | ret a => exact .pure j
  | draw m f ih => exact (Alike.sample m).bind fun b t e => e ▸ ih b (h b) j
  | ask c f ih =>
    have e : loud c = false := by simpa using h.1
    refine Alike.bind (x := call c) (J := fun _ => Inv k) ?_ fun r t j' => ih r (by have := h.2 r; rw [e] at this; exact this) j'
    rcases c with c | z
    · cases c with
      | func c => exact func_alike X M k γ c e j
      | seed c => exact seed_alike X M k γ c j
      | page y => exact page_alike X M k γ y j
      | keys => exact .call rfl j
      | _ => cases e
    · exact .call (by simp only [upper, lower, Functor.map_map]) (leaves_map _ fun _ => j)
variable (I : Intake G)
theorem begins_alike (i x priv u) {s : Pair S P} (j : Inv k s) : Alike X M k γ (begins X I M i x priv u) s fun _ => Inv k := by
  unfold begins
  split
  · exact .pure j
  refine (name_alike X M k γ x j).bind ?_
  rintro - s ⟨j, q⟩
  have st := plain X M k γ (c := .inl (.start i x priv)) j.agree rfl rfl rfl (start_calls X s.1 i x priv q)
    (leaves_mono (leaves_and (start_kept s.1 X i x priv) (start_salt X s.1 i x priv)) fun r a => ⟨a, a.1.2.1⟩)
  rw [inner_start, LawfulMonad.bind_assoc]
  refine st.bind ?_
  rintro a ⟨f, n⟩ ⟨⟨b, c⟩, rfl⟩
  have old (h : ∀ p rid, Uses f p rid → Uses s.1 p rid) : Inv k (f, s.2) :=
    ⟨by rw [full, show f.known = _ from b.2.1]; exact j.agree.kept ⟨b.1, b.2.1, h⟩, fun e p rid u => j.unused (b.2.1.symm.trans e) p rid (h p rid u),
      fun l h => ⟨(j.salted l (c.2 l h)).1, b.2.1 ▸ (j.salted l (c.2 l h)).2⟩⟩
  obtain _ | ⟨rid, m⟩ := a
  · exact .pure (old fun p r u => (b.2.2 p r u).resolve_right fun ⟨_, _, e, _⟩ => by cases e)
  refine (Alike.silent (started_silent X M i x (rid, m) u _) (started_shows X M i x (rid, m) u)).bind ?_
  rintro ⟨o, w⟩ t ⟨e, rfl⟩
  obtain ⟨⟨r, mac⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  cases hy : X.parse x with
  | none => exact .pure (old fun p r u => (b.2.2 p r u).resolve_right fun ⟨_, _, _, e, _⟩ => by rw [hy] at e; cases e)
  | some y =>
    refine .map (values_alike X M k γ y.prog _ ⟨fun p r' u => ?_, b.2.1 ▸ (j.salted i (c.1 rfl)).2, (j.salted i (c.1 rfl)).1⟩)
    rcases b.2.2 p r' u with h | ⟨_, y', e₁, e₂, e₃⟩
    · have := j.agree.2 p r' h
      refine .inr ?_
      simp only [Func.streams, Func.swap, full, show f.known = _ from b.2.1, show f.hid = _ from b.1] at this ⊢; exact this
    · cases e₁; rw [hy] at e₂; cases e₂; exact .inl ⟨e₃.symm, rfl⟩
variable {B : Type} {RB : B → Type} (T : Setup.Setting.Serves G S.short P) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (F : P.Dg → S.short.Fn) (g : S.long.Streams)
theorem clerk_alike (c) (u : Clerk S Z) {s : Pair S P} (j : Inv k s) : Alike X M k γ (clerk T X I M opens Z F g c u) s fun _ => Inv k := by
  by_cases h : special c = false
  · exact quiet_alike X M k γ (clerk_quiet X I M T opens Z F g c u h) j
  rcases c with c | c
  · exact absurd rfl h
  cases c with
  | fix x =>
    simp only [clerk]
    split
    · exact .pure j
    · exact (quiet_alike X M k γ (Calls.call_zero rfl 0) j).bind fun hid t j' => .map (admit_alike X M k γ _ _ j')
  | run c runs =>
    cases c with
    | start i x priv => exact .map (begins_alike X M k γ I i x priv _ j)
    | _ => exact absurd rfl h
  | _ => exact absurd rfl h
theorem counter_alike (c) (u) {s : Pair S P} (j : Inv k s) : Alike X M k γ (counter T X I M opens Z F g c u) s fun _ => Inv k := by
  rcases c with c | ⟨x, κ, l | l⟩
  · exact .map (Alike.serve (fun c u t j => clerk_alike X M k γ I T opens Z F g c u j) _ _ j)
  · cases l with
    | seed rid U => exact .map (seed_alike X M k γ _ j)
    | _ => exact .pure j
  · exact .pure j

end MoulinTables.Opened.Steps
