import Ml87.Glaze.Groups.Proof.Wire.PlaysWorld
-- A copy of `Ml87.Glaze.Joined.Proof.Wire.Plays` for keys on small groups.
/-! # A move on real messages -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Next Outputs)
open Moulin.Engine.Redraw (runAfter tagsAfter after_eq runAfter_same)
open MoulinUnaided.EngineWire (Suite Parties wire)
open MoulinUnaided.EngineWire.Join (calls_mapM)
open Glaze.Game.OnWire (limits)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {L L' : Type} {r : ℕ} {s : Crs (setup Γ C)} {h : Parties (setup Γ C)} {D : Channel Γ C}
  {enter : Outputs (setup Γ C) → L → PMF L} {enter' : Outputs (setup Γ C) → L' → PMF L'} {l : L} {l' : L'}

variable (r s D h) in
def Fine (x : Act Φ) (y : x.Reply × Channel Γ C) (h' : Parties (setup Γ C)) : Prop := Did r s x y.1 D (sheet h) y.2 (sheet h') ∧ Sound r s y.2 (sheet h')
theorem Sound.keep {c} (o : Sound r s D (sheet h)) {D' : Channel Γ C} {h' : Parties (setup Γ C)} (e : h'.runs = h.runs) (e₁ : D'.nonces = D.nonces) (e₂ : D'.listed = D.listed) :
    Shift r s c (sheet h) (sheet h') ∧ Sound r s D' (sheet h') := by
  have : sheet h' = sheet h := by unfold sheet; rw [e]
  rw [this]
  exact ⟨.same o.orderly o.timed rfl, o.orderly, o.timed, e₁ ▸ o.noted.nonces, e₁ ▸ o.noted.begun, e₂ ▸ o.noted.listed⟩
theorem looks_get (c : ℕ) : (looks h)[c]? = h.runs[c]?.map fun a => (a.party, a.dg, a.wait.bind (·.1)) := List.getElem?_map ..
theorem runs_start (o : Sound r s D (sheet h)) {j t} (ht : t.to = none) : Runs r s enter enter' l l' (wire (Γ := Φ) limits s.W (.start j t) D) h (Fine (Φ := Φ) r s h D (.start j t)) := by
  have no {h' : Parties (setup Γ C)} (e : h'.runs = h.runs) : Fine (Φ := Φ) r s h D (.start j t) (false, D) h' := ⟨⟨(o.keep e rfl rfl).1, rfl, e⟩, (o.keep (c := none) e rfl rfl).2⟩
  refine Runs.look.bind ?_
  rintro _ h ⟨rfl, rfl⟩
  rcases D.matrices limits s.W t with _ | W
  · exact .pure (no rfl)
  dsimp only
  split
  swap; · exact .pure (no rfl)
  refine Runs.start.bind ?_
  rintro y h' (⟨-, rfl, e⟩ | ⟨hs, x, z, hz, hx, e⟩)
  · exact .pure (no e)
  obtain ⟨sh, alive, b₁, b₂, b₃⟩ := shift_start o ht hs hz hx
  have runs : h'.runs = h.runs ++ [runAfter (plainly r s) (.fresh j t x) z] := by
    rw [show h' = (heardOf ..).2 from congrArg Prod.snd e, heardOf, after_eq]; simp [World.push, sheet]
  have w : sheet h' = onRuns _ := congrArg onRuns runs
  have some : y ≠ none := by
    rw [show y = (heardOf ..).1 from congrArg Prod.fst e]
    rcases z with (_ | κ) | ⟨m, f⟩
    · exact absurd rfl alive
    · exact absurd (by simp only [runAfter]; split <;> rfl) alive
    · nofun
  obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 some
  exact .pure ⟨⟨w ▸ sh, rfl, _, runs, b₁, b₂, b₃⟩, w ▸ ⟨sh.orderly, sh.timed, o.noted.push rfl rfl (by rw [b₂])⟩⟩
theorem runs_begin (o : Sound r s D (sheet h)) {c ns} : Runs r s enter enter' l l' (wire (Γ := Φ) limits s.W (.begin c ns) D) h (Fine (Φ := Φ) r s h D (.begin c ns)) := by
  have no : Fine (Φ := Φ) r s h D (.begin c ns) (none, D) h := ⟨⟨(o.keep rfl rfl rfl).1, rfl, rfl⟩, o⟩
  refine Runs.look.bind ?_
  rintro _ h ⟨rfl, rfl⟩
  simp only [looks_get]
  rcases ha : h.runs[c]? with _ | a
  · exact .pure no
  dsimp only [Option.map_some]
  split
  swap; · exact .pure no
  next q =>
  refine (Runs.calm (T := fun _ => True) (Prog.Calls.map (calls_mapM (fun e => by exact .ite (plays_calm_prim _).map trivial) _)) (Leaves.of_forall (fun _ => trivial) _)).bind ?_
  rintro x h ⟨-, rfl⟩
  have fresh {a'} (u : h.runs[c]? = some a') : a'.dg.2 = [] := by_contra fun n => o.noted.begun c a' u n q.1
  refine .pure ⟨⟨(o.keep rfl rfl rfl).1, rfl, rfl⟩, o.orderly, o.timed, fun c' ns' u => ?_, fun c' a' u n => ?_, fun c' a' k u n v => ?_⟩
  · by_cases m : c' = c
    · subst m
      obtain rfl : ns = ns' := by simpa using u
      exact ⟨⟨a, ha, q.2.1⟩, fun j k w => (q.2.2 j k w).trans_eq (List.length_map ..)⟩
    · exact o.noted.nonces c' ns' ((update_of_ne m ..).symm.trans u)
  · have m : c' ≠ c := fun m => n (fresh (m ▸ u))
    exact fun w => o.noted.begun c' a' u n ((update_of_ne m ..).symm.trans w)
  · have m : c' ≠ c := fun m => n (fresh (m ▸ u))
    exact (update_of_ne m ..).trans (o.noted.listed c' a' k u n v)
theorem runs_reply (ok : Γ.OnLines) (o : Sound r s D (sheet h)) {c x held tags} :
    Runs r s enter enter' l l' (wire (Γ := Φ) limits s.W (.reply c x held 0 tags) D) h (Fine r s h D (.reply c x held tags)) := by
  have no {D' : Channel Γ C} (e₁ : D'.nonces = D.nonces) (e₂ : D'.listed = D.listed) (n : ∀ a, h.runs[c]? = some a → x.aux a.party = [] → a.wait ≠ none → past a.dg ∈ Set.Icc 0 2 → False) :
      Fine (Φ := Φ) r s h D (.reply c x held tags) (none, D') h :=
    ⟨⟨(o.keep rfl e₁ e₂).1, rfl, e₁, fun a ha => ⟨a, ha, fun _ => .inl rfl, fun u => absurd rfl u, fun u v w => (n a ha u v w).elim⟩⟩, (o.keep (c := none) rfl e₁ e₂).2⟩
  refine Runs.look.bind ?_
  rintro _ h ⟨rfl, rfl⟩
  simp only [looks_get]
  rcases ha : h.runs[c]? with _ | a
  · exact .pure (no rfl rfl fun _ u => by rw [ha] at u; cases u)
  have only {P : Lane (setup Γ C) → Prop} (p : P a) : ∀ a', h.runs[c]? = some a' → P a' := fun _ u => Option.some.inj (ha.symm.trans u) ▸ p
  dsimp only [Option.map_some]
  rcases hn : D.nonces c with _ | ns
  · exact .pure (no rfl rfl (only fun _ v w => (o.fed ha v w).2.1 hn))
  have mem := List.mem_of_getElem? ha
  have batch := o.orderly.batch a mem
  have old := (mem_sdiff.1 (o.orderly.member mem)).1
  have fill : Φ.fill a.dg.1 (MoulinUnaided.EngineWire.bare { x with nonces := if a.dg.2 = [] then ns else x.nonces }) = entering ns a x := by
    obtain ⟨_, ⟨⟨_ | _ | _⟩, _⟩, _⟩ := a <;> first | rfl | cases batch
  dsimp only
  rw [if_pos old, fill]
  split
  swap
  · next q => exact .pure (no rfl rfl (only fun u v w => q ⟨u.trans (o.fed ha v w).2.2.1.symm, few ok _⟩))
  refine Runs.bind (P := fun y h' => (y = none → a.wait.bind (·.1) ≠ none) ∧ h' = h) ?_ ?_
  · rcases a.wait.bind (·.1) with _ | e
    · exact .pure ⟨nofun, rfl⟩
    · exact (Runs.calm (T := fun _ => True) (plays_calm_hear ..) (Leaves.of_forall (fun _ => trivial) _)).mono fun _ _ q => ⟨fun _ => nofun, q.2⟩
  rintro (_ | ⟨v, y⟩) h ⟨q, rfl⟩
  · exact .pure (no rfl rfl (only fun _ v w => let ⟨_, u⟩ := (o.fed ha v w).2.2.2.2; q rfl (by rw [u]; rfl)))
  dsimp only
  generalize hD : @ite (Channel Γ C) _ (_) _ D = D₁
  have ⟨d₁, d₂⟩ : D₁.nonces = D.nonces ∧ D₁.listed = D.listed := by subst hD; split; (rw [batch]; exact ⟨rfl, rfl⟩); exact ⟨rfl, rfl⟩
  refine (Runs.step ha).bind ?_
  rintro m h' (⟨w, rfl, rfl⟩ | ⟨e, k, b, g, z, hw, tk, kp, first, rest, hg, g0, hz, em⟩)
  · exact .pure (no d₁ d₂ (only fun _ v _ => v w))
  have hk := o.idle ha hw
  have tk : Took a b (entering ns a x) := ⟨tk.party, tk.dg, tk.draws, kp.trans hk⟩
  have sh := shift_step o ha hw tk first rest hg g0 hz fun u => by
    obtain ⟨⟨_, ha', p⟩, p'⟩ := o.noted.nonces c ns hn
    cases ha.symm.trans ha'
    simp only [entering, if_pos u]; exact ⟨p, p'⟩
  obtain ⟨e₁, e₂, -⟩ := runAfter_same (μ := plainly r s) b z
  have runs : h'.runs = h.runs.set c (runAfter (plainly r s) b z) := by rw [show h' = (heardOf ..).2 from congrArg Prod.snd em, heardOf, after_eq]; rfl
  have w : sheet h' = onRuns _ := congrArg onRuns runs
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have em : m = (heardOf h c a.party ((sheet h).after (plainly r s) c b z)).1 := congrArg Prod.fst em
  have fin {y : Option (MoulinUnaided.EngineWire.Message Φ)} {D' : Channel Γ C} (n₁ : D'.nonces = D.nonces) (n₂ : ∀ c', c' ≠ c → D'.listed c' = D.listed c')
      (n₃ : ∀ k, (runAfter (plainly r s) b z).wait = some (none, k) → D'.listed c = []) (dead : y = none ↔ z = .inl none)
      (msg : ∀ m f, z = .inr (m, f) → m.echo = none → y.map (·.body.vals) = some m.body.vals) : Fine (Φ := Φ) r s h D (.reply c x held tags) (y, D') h' := by
    refine ⟨⟨w ▸ sh, by simp only [sheet, runs, List.length_set], n₁, only ⟨_, by simp only [sheet, runs]; exact List.getElem?_set_self lt, fun u => .inr ?_, fun u => ⟨by rw [hw]; nofun, ?_, ns, hn, e₂.trans tk.dg⟩,
      fun _ v p => ?_⟩⟩, w ▸ ⟨sh.orderly, sh.timed, o.noted.stepped ha n₁ n₂ (e₁.trans tk.party) (by rw [hn]; nofun) n₃⟩⟩
    · rw [dead.1 u]; exact fun q => q.elim (fun q => q rfl) fun q => q tk.kept
    · rcases z with (_ | κ) | ⟨m, f⟩
      exacts [absurd (dead.2 rfl) u, .inr (by simp [runAfter, Moulin.Engine.real]), .inl nofun]
    · obtain ⟨ne, -, -, ⟨σ, st⟩, -⟩ := o.fed ha v p
      refine ⟨(e₂.trans tk.dg).trans (by simp only [entering, if_neg ne]), fun p1 => ?_, fun p1 σ st => ?_⟩
      · obtain ⟨m, f, q, -⟩ := st.next hw p.1 p1 g
        rw [q] at hz; cases hz; nofun
      · obtain ⟨m, f, q, u, -⟩ := st.next hw p.1 p1.le g
        have tm := (o.timed a mem).reply (μ := plainly r s) hw tk hz
        have st' := st.reply (μ := plainly r s) hw tk hg hz
        rw [q] at hz; cases hz
        rw [msg m f rfl (st'.waits (k := f) rfl (by rw [e₂, tk.dg, past_cons]; omega) (by rw [e₂, tk.dg, past_cons]; omega)).1, u p1, hg]; rfl
  rcases z with (_ | κ) | ⟨m', f⟩
  · subst em; exact .pure (fin d₁ (fun _ _ => by rw [d₂]) nofun (iff_of_true rfl rfl) nofun)
  · obtain rfl : m = some ⟨{}, some .final, _⟩ := em.trans (by simp only [heardOf, World.after, Moulin.Engine.real, if_false]; rfl)
    exact Runs.emit.bind fun y _ ⟨_, u⟩ => u ▸ .pure (fin d₁ (fun _ n => (update_of_ne n ..).trans (by rw [d₂])) (fun _ q => by simp [runAfter, Moulin.Engine.real] at q) (iff_of_false nofun nofun) nofun)
  · subst em
    refine Runs.emit.bind fun y _ ⟨q, u⟩ => u ▸ .pure (fin d₁ (fun _ n => (update_of_ne n ..).trans (by rw [d₂])) (fun _ v => (update_self ..).trans (q ?_).2) (iff_of_false nofun nofun) fun _ _ v n => ?_)
    · have : m'.echo = none := congrArg Prod.fst (Option.some.inj v)
      simp only [World.after, this]; rfl
    · cases v
      exact congrArg (fun b : Moulin.Engine.Body _ => some b.vals) (q (by simp only [World.after, n]; rfl)).1
theorem Runs.stay {α β : Type} {p : MoulinUnaided.EngineWire.Code (bare (setup Γ C)) Φ α} {T : α → Prop} (hp : Runs r s enter enter' l l' p h fun a h' => T a ∧ h' = h) (k : Keys Φ) {V} {f : α → MoulinUnaided.EngineWire.Code _ Φ β}
    (hf : ∀ a k, T a → Tied V (lawWith (ops r s enter) (f a) ((h, l), k)) (lawWith (ops r s enter') (f a) ((h, l'), k))) :
    Tied V (lawWith (ops r s enter) (p >>= f) ((h, l), k)) (lawWith (ops r s enter') (p >>= f) ((h, l'), k)) := by
  rw [lawWith_seq, lawWith_seq]
  refine (hp k).bind ?_
  rintro ⟨a, ⟨h₁, l₁⟩, k₁⟩ - ⟨b, ⟨h₂, l₂⟩, k₂⟩ - ⟨e₁, e₂, e₃, e₄, e₅, t, e₆⟩
  dsimp only at e₁ e₂ e₃ e₄ e₅ e₆ t ⊢
  subst e₁ e₂ e₃ e₄ e₅ e₆
  exact hf a k₁ t
omit [Cap] in
theorem Tied.all {α β : Type} (p : PMF α) (p' : PMF β) : Tied (fun _ _ => True) p p' := fun φ _ k =>
  (mean_mono p fun a ha => (mean_const p' (φ a)).ge.trans (mean_mono p' fun b hb => k a ha b hb trivial)).trans (mean_const p _).le
/-- **A move on real messages.** -/
theorem plays (ok : Γ.OnLines) (r : ℕ) (s : Crs (setup Γ C)) : Plays r s Φ := by
  rintro L L' enter enter' V x ⟨D, h, k⟩ l l' hx o v gate
  have calm {x : Act Φ} (n : ∀ y, ¬ x.Passes y) (q : Runs r s enter enter' l l' ((x.on (F := bare _) ()).serve (wire limits s.W) D) h (Fine r s h D x)) :
      Tied (fun b b' => b.1 = b'.1 ∧ b.2.1 = b'.2.1 ∧ Did r s x b.1 D (sheet h) b.2.1.1 (sheet b.2.1.2.1) ∧ Sound r s b.2.1.1 (sheet b.2.1.2.1) ∧
        (V b.2.2 b'.2.2 ∧ (x.Passes b.1 → x.Passed true b.1 (sheet h)) ∨ x.Passed false b.1 (sheet h))) (playing r s enter x (D, h, k) l) (playing r s enter' x (D, h, k) l') :=
    .map ((q k).mono fun a _ b _ ⟨e₁, e₂, e₃, e₄, e₅, f⟩ => ⟨by rw [e₁], by rw [e₁, e₂, e₃], f.1, f.2, .inl ⟨e₄ ▸ e₅ ▸ v, fun u => (n _ u).elim⟩⟩)
  have prims {x : Act Φ} {y : MoulinUnaided.EngineWire.Prim Φ} {f : y.Ans → x.Reply} (q : ∀ a, Fine r s h D x (f a, D) h) : Runs r s enter enter' l l' ((fun a => (f a, D)) <$> MoulinUnaided.EngineWire.prim y) h (Fine r s h D x) :=
    .map ((Runs.calm (T := fun _ => True) (plays_calm_prim _) (Leaves.of_forall (fun _ => trivial) _)).mono fun a _ u => u.2 ▸ q a)
  cases x with
  | start j t => exact calm nofun ((serve_call ..).symm ▸ runs_start o hx)
  | begin c ns => exact calm nofun ((serve_call ..).symm ▸ runs_begin o)
  | reply c x held tags => exact calm nofun ((serve_call ..).symm ▸ runs_reply ok o)
  | G x => exact calm nofun ((serve_call ..).symm ▸ prims (x := .G x) (y := .toss (.G x)) (f := id) fun _ => ⟨⟨(o.keep rfl rfl rfl).1, rfl, rfl⟩, o⟩)
  | key n i j κ => exact calm nofun ((serve_call ..).symm ▸ prims (x := .key n i j κ) (y := .key n i j κ) (f := id) fun _ => ⟨⟨(o.keep rfl rfl rfl).1, rfl, rfl⟩, o⟩)
  | pass c tags =>
    have same {h' : Parties (setup Γ C)} (e : h'.runs = h.runs) (y) : Fine (Φ := Φ) r s h D (.pass c tags) (y, D) h' := ⟨⟨(o.keep e rfl rfl).1, e, rfl⟩, (o.keep (c := none) e rfl rfl).2⟩
    let T (b : (Option Unit × Channel Γ C) × (Parties (setup Γ C) × L) × Keys Φ) (b' : (Option Unit × Channel Γ C) × (Parties (setup Γ C) × L') × Keys Φ) : Prop :=
      b.1 = b'.1 ∧ b.2.1.1 = b'.2.1.1 ∧ b.2.2 = b'.2.2 ∧ b.1.2 = D ∧ b.2.1.1.runs = h.runs ∧
        (V b.2.1.2 b'.2.1.2 ∧ (b.1.1.isSome → Act.Passed true (.pass c tags : Act Φ) b.1.1 (sheet h)) ∨ Act.Passed false (.pass c tags : Act Φ) b.1.1 (sheet h))
    have no (k : Keys Φ) : Tied T (.pure ((none, D), (h, l), k)) (.pure ((none, D), (h, l'), k)) := .pure ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨v, nofun⟩⟩
    simp only [playing, Act.on, serve_map, serve_call, lawWith_map, PMF.map_comp]
    refine .map (Tied.mono (r := T) ?_ ?_)
    swap
    · rintro ⟨⟨y, _⟩, ⟨h', _⟩, _⟩ - ⟨_, ⟨_, _⟩, _⟩ - ⟨rfl, rfl, rfl, rfl, e, q⟩
      have f := same e (y.map fun _ => ())
      cases y <;> exact ⟨rfl, rfl, f.1, f.2, q⟩
    refine Runs.look.stay k ?_
    rintro _ k₁ rfl
    simp only [looks_get]
    rcases ha : h.runs[c]? with _ | a
    · exact no k₁
    dsimp only [Option.map_some]
    split
    swap; · exact no k₁
    refine (Runs.calm (T := fun _ => True) (plays_calm_tested ..) (Leaves.of_forall (fun _ => trivial) _)).stay k₁ fun t k₂ _ => ?_
    split
    swap; · exact no k₂
    have one {M : Type} (en : _ → M → PMF M) (m : M) : lawWith (ops r s en) ((·, D) <$> (MoulinUnaided.EngineWire.op (.pass c ()) : MoulinUnaided.EngineWire.Code _ Φ _)) ((h, m), k₂) =
        if a.Leads ∧ a.kept.isSome ∧ c ∉ h.passed then ((sheet h).entry (rules r) s a).elim (.pure ((none, D), (h, m), k₂)) fun e =>
          (en e m).map fun m' => ((some (), D), ({ h with passed := c :: h.passed }, m'), k₂) else .pure ((none, D), (h, m), k₂) := by
      rw [lawWith_map]
      refine (congrArg _ (lawWith_call (ops r s en) (.inl (.pass c ())) _)).trans ?_
      simp only [ops_op, MoulinUnaided.EngineWire.parties, ha]
      split
      swap; · simp only [ofCoins_pure, lawWith_pure, PMF.pure_map]
      rw [ofCoins_map, lawWith_map]
      simp only [Moulin.Engine.real, sheet]
      cases World.entry (rules r) s ⟨h.runs, [], [], []⟩ a with
      | none => simp only [Option.elim_none, ofCoins_pure, lawWith_pure, PMF.pure_map]; rfl
      | some e =>
        simp only [Option.elim_some]
        erw [lawWith_call (tops' en) (.enter () e)]
        simp only [tops', PMF.map_comp]; rfl
    rw [one, one]
    split
    swap; · exact no k₂
    next g =>
    rcases he : (sheet h).entry (rules r) s a with _ | e
    · exact no k₂
    have kept : a.kept ≠ none := Option.isSome_iff_ne_none.1 g.2.1
    by_cases cl : Shut (sheet h) a
    · exact .map ((gate c tags rfl a e ha cl he).mono fun _ _ _ _ u => ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨u, fun _ => ⟨rfl, a, ha, kept, iff_of_true cl rfl⟩⟩⟩)
    · exact .map ((Tied.all _ _).mono fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, .inr ⟨rfl, a, ha, kept, iff_of_false cl nofun⟩⟩)

end Glaze.Game.Joined.OnEngine.Wire
