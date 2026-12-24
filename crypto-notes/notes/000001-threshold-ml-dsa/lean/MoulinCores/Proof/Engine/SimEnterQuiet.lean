import MoulinCores.Proof.Engine.SimEnterFrame

/-! # Entries that send no terms -/
noncomputable section
namespace MoulinCores.Run.Enter
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {f f' : (F.setting C C').Func} {j : p.Party} {m r : ℕ} {rid : F.Dg} {B B' B₁ B₁' : (F.setting C C').Record} {o : F.Order}
  {a a' : F.Sources × F.Values} {s₁ : Vec 5 ℤ} {T : Tab (ZV F C C')}

/-- The state in which an entry stands. -/
abbrev ready (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) : (F.setting C C').Func := { f with entry := put f.entry j m (some fun _ => ()) }
theorem enter_ok (h : f.stand j m = .going rid r) (v : f.records rid = some B) {x} (hx : B.priv j = some x)
    (c : j ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1) (e offset) :
    adversary X.matching (.enter j m e offset) (ready f j m) = (fun u =>
      let z := B.enter (f.streams B.req.prog rid) x j r (B.extend j r e) () offset u
      (z.1, stepTo f rid (f.hid rid) z.2 j m r)) <$> sample (unif _) := by
  have en : put f.entry j m (some fun _ => ()) j m = some (fun _ => ()) := by rw [put_apply, if_pos ⟨rfl, rfl⟩]
  simp only [adversary, h, en, v, hx, if_pos c]
  refine congrArg (· <$> _) (funext fun u => Prod.ext rfl ?_)
  simp only [stepTo, Func.note, update_eq_self, Setting.put, update_idem, update_self]
  rfl
theorem enter_no (S : Sound X s₁ f T) (h : ¬ ∃ rid r B o, Step f j m rid r B o) (e offset) :
    adversary X.matching (.enter j m e offset) (ready f j m) = pure (0, ready f j m) := by
  have en : put f.entry j m (some fun _ => ()) j m = some (fun _ => ()) := by rw [put_apply, if_pos ⟨rfl, rfl⟩]
  simp only [adversary, en]
  split
  · rename_i rid r y st _
    split
    · rename_i B v
      split
      · split_ifs with c
        · obtain ⟨o, x, -⟩ := S.request rid B v
          exact (h ⟨rid, r, B, o, st, v, x, .inr c.2.1, c.2.2⟩).elim
        · rfl
      · rfl
    · rfl
  · rfl
theorem Step.guard (S : Sound X s₁ f T) (h : Step f j m rid r B o) :
    j ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1 := by
  obtain ⟨-, -, -, -, -, c, -, q⟩ := h.facts S
  exact ⟨by rw [q]; exact c, h.depth.le q, h.stage⟩
theorem Step.twin (W : Twin s₁ f f') (h : Step f j m rid r B o) : ∃ B', Step f' j m rid r B' o ∧ RecRel B B' := by
  obtain ⟨B', v, R⟩ := W.record h.record
  have := W.stand j m
  rw [h.stand] at this
  exact ⟨B', ⟨(this.eq (.inl fun _ => nofun)).symm, v, R.x ▸ h.x, h.depth.imp_right (R.req ▸ ·), R.stage ▸ h.stage⟩, R⟩
theorem Step.twin' (W : Twin s₁ f f') (h : Step f' j m rid r B' o) : ∃ B, Step f j m rid r B o := by
  have := W.stand j m
  rw [h.stand] at this
  rcases v : f.records rid with _ | B
  · have := W.record_none v; rw [h.record] at this; cases this
  · obtain ⟨_, v', R⟩ := W.record v
    obtain rfl := Option.some.inj (v'.symm.trans h.record)
    exact ⟨B, this.eq (.inr fun _ => nofun), v, R.x.trans h.x, h.depth.imp_right (R.req ▸ ·), R.stage ▸ h.stage⟩
theorem _root_.MoulinCores.Run.Over.Twin.step (W : Twin s₁ f f') (R : RecRel B₁ B₁')
    (link : ∀ o, B₁.x = .inl o → Born B₁ o →
      Link C' o ((stepTo f rid a B₁ j m r).streams B₁.req.prog rid) s₁ ((stepTo f' rid a' B₁' j m r).streams B₁.req.prog rid)) :
    Twin s₁ (stepTo f rid a B₁ j m r) (stepTo f' rid a' B₁' j m r) := by
  refine { W with stand := fun l k => ?_, records := fun rid' => ?_, link := fun rid' B₀ o₀ v x b => ?_ }
  · rw [stepTo_stand, stepTo_stand]; split_ifs
    exacts [StandRel.refl _, W.stand l k]
  · by_cases c : rid' = rid
    · subst c; simp only [stepTo, update_self]; exact .some R
    · simp only [stepTo, update_of_ne c]; exact W.records rid'
  · rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨c, v⟩
    · exact link o₀ x b
    · rw [stepTo_streams c, stepTo_streams c]; exact W.link _ _ _ v x b
theorem stepTo_same (rid') {P} : (stepTo f rid (f.hid rid) B' j m r).streams P rid' = f.streams P rid' := by
  simp only [stepTo, update_eq_self]; rfl
/-- The known streams agree. -/
theorem known_streams (W : Twin s₁ f f') (k : f.known.isSome) (a a') (U) (hU : U ≠ C') {P} :
    ({ f with hid := a } : (F.setting C C').Func).streams P rid U = ({ f' with hid := a' } : (F.setting C C').Func).streams P rid U := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 k
  simp [Func.streams, ← W.known, e, pick, hU]
/-- The record after an entry. -/
theorem moved (S : Sound X s₁ f T) (h : Step f j m rid r B o) {B₀ : (F.setting C C').Record} {w} (e₀ : B₀ = { B with priv := w })
    (hw : ∀ l, (w l).isSome = (B.priv l).isSome) (t x e offset u) : Moved o j r B (B₀.enter t x j r e () offset u).2 := by
  obtain ⟨r1, -, -, -, -, -, -, q⟩ := h.facts S
  have hq : B₀.req.prog = o.program' (X.layout o) := by rw [e₀, q]; rfl
  subst e₀
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw, ⟨e, rfl⟩, fun a l => ?_, fun y z => ?_⟩
  · rw [enter_terms hq]
    split_ifs with c
    · by_cases d : l = j <;> simp [d, c]
    · simp [c]
  · rw [(enter_lists hq t x j e offset u r1 y).1, Option.isSome_or, Bool.or_eq_true] at z
    exact z.symm.imp id (lists_unformed hq t j)
theorem rel_entry {s c W V y} (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) (E E') :
    Rel N X key ((s, { f with entry := E }), T) (({ c with func := { c.func with entry := E' } }, W, V, y), T) :=
  { R with
    sound := { R.sound with }, copy := { R.copy with }, twin := { R.twin with }, names := { R.names with }, desks := { R.desks with }
    secrets := { R.secrets with } }

section Quiet
variable (M : Moved o j r B B') (q : ¬ (o.program = .attempts ∧ j ∈ p.signers o.crew ∧ r = o.sends))
include M q
theorem quiet_given (ha : o.program = .attempts) {l} (hl : l ∈ p.signers o.crew) : (B'.given l o.sends).isSome ↔ (B.given l o.sends).isSome := by
  rw [M.given_iff]; exact or_iff_right fun ⟨a, b⟩ => q ⟨ha, a ▸ hl, b.symm⟩
theorem quiet_born : Born B' o ↔ Born B o := by
  refine and_congr M.joined (imp_congr_right fun ha => not_congr (forall₂_congr fun l hl => ?_))
  simp only [← Option.not_isSome_iff_eq_none, quiet_given M q ha hl]
end Quiet

/-- No signer has passed the batch of an entry. -/
theorem unpassed {s c W V y n l} (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) (h : Step f j m rid r B o) (e : At s f c.name n o rid B) :
    s.desk.book.status l n ≠ .passed := fun u => by
  obtain ⟨out, v⟩ := Option.isSome_iff_exists.1 ((R.names.results l n).1.2 u)
  obtain ⟨g, -⟩ := (R.names.results l n).2 out v
  obtain ⟨o', rid', B₀, z, e', w, -⟩ := R.names.batch _ _ g
  obtain ⟨-, rfl, -⟩ := e.unique e'
  exact h.other_of_first R.sound e'.2.2.1 w rfl
theorem unrounded {s c W V y n i} (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) (h : Step f j m rid r B o) (e : At s f c.name n o rid B) :
    (n, i) ∉ W.book.rounded := fun u => by
  rw [show W.book = _ from R.desks.book, graft_rounded] at u
  obtain ⟨-, l, z⟩ := (R.names.rounded _).1 u
  exact unpassed R h e z

theorem carried_step {s s' c W y} {V : Vault p} (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) (h : Step f j m rid r B o) (M : Moved o j r B B₁)
    (hs : s'.toFront = s.toFront)
    {rid' B₀ o'} {b : F.Index} {k z} (v : (stepTo f rid a B₁ j m r).records rid' = some B₀) (x : B₀.x = .inl o') (u₁ : o'.Has .attempts b)
    (u₂ : o'.carried b k = some z) (u₃ : ∃ i, p.slot i = k) :
    ∃ n' o' rid' B' y' ω, At s' (stepTo f rid a B₁ j m r) c.name n' o' rid' B' ∧ B'.first = some (z.1, y') ∧ o'.New z.2.2 k ∧
      (∀ g, F.home g = k → ω g = wordsOf C' o' ((stepTo f rid a B₁ j m r).streams B'.req.prog rid') B'.named z.2.2 g) ∧
      ∀ i, p.slot i = k → B₀.car .residue (b, i) = F.e.residues ω i ∧ ∀ k, B₀.car .bit (b, i, k) = F.bits.up (keptOf ω i k) := by
  obtain ⟨B₂, v, x, hc⟩ : ∃ B₂ : (F.setting C C').Record, f.records rid' = some B₂ ∧ B₂.x = .inl o' ∧ B₀.car = B₂.car := by
    rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨-, v⟩
    exacts [⟨_, h.record, M.x ▸ x, M.car⟩, ⟨_, v, x, rfl⟩]
  obtain ⟨n', o₂, rid₂, B₃, y', ω, e, w, z₁, z₂, z₃⟩ := R.secrets.carried _ _ _ b k z v x u₁ u₂ u₃
  rcases h.at_forth (a := a) M hs e with ⟨c, -⟩ | ⟨c, e'⟩
  · exact (h.other_of_first R.sound e.2.2.1 w c).elim
  · exact ⟨n', o₂, rid₂, B₃, y', ω, e', w, z₁, by rw [stepTo_streams c]; exact z₂, hc ▸ z₃⟩

theorem quiet_rel {s c W V y} (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) (h : Step f j m rid r B o) (h' : Step c.func j m rid r B' o)
    (q : ¬ (o.program = .attempts ∧ j ∈ p.signers o.crew ∧ r = o.sends)) (M : Moved o j r B B₁) (M' : Moved o j r B' B₁') (Q : RecRel B₁ B₁')
    (hp : B₁.priv = B.priv) (ht : B₁.terms = B.terms) : Rel N X key ((s, stepTo f rid (f.hid rid) B₁ j m r), T)
      (({ c with func := stepTo c.func rid (c.func.hid rid) B₁' j m r }, W, V, y), T) := by
  have back := fun {n o' rid' B₀} => h.at_back (a := f.hid rid) M (s := s) (s' := s) rfl (name := c.name) (n := n) (o' := o') (rid' := rid') (B₀ := B₀)
  have forth := fun {n o' rid' B₀} => h.at_forth (a := f.hid rid) M (s := s) (s' := s) rfl (name := c.name) (n := n) (o' := o') (rid' := rid') (B₀ := B₀)
  have bo := quiet_born M q
  have D := R.desks; have Z := R.secrets
  refine { R with
    sound := h.sound R.sound M, copy := h'.sound R.copy M', names := h.names R.sound M R.names s.noise
    twin := R.twin.step Q fun o' x b => ?_
    desks := { D with
      made := fun z => (D.made z).trans ⟨?_, ?_⟩, started := fun z => (D.started z).trans ⟨?_, ?_⟩
      entered := fun z l => (D.entered z l).trans ⟨?_, ?_⟩, passed := fun n => ⟨(D.passed n).1, fun o' rid' B₀ g z l e u => ?_⟩
      lead := fun n o' rid' B₀ b e => ?_ }
    secrets := { Z with
      nonces := fun n o' rid' B₀ b e u => ?_, kits := fun n o' rid' B₀ b e u => ?_, cores := fun n o' rid' B₀ b k e u => ?_
      carried := fun rid' B₀ o' b k z v x u₁ u₂ u₃ => ?_, tries := fun n o' rid' B₀ r' b e u => ?_
      rounded := fun n o' rid' B₀ b x i e u => ?_ } }
  · obtain rfl := Sum.inl.inj (x.symm.trans (M.x.trans h.x))
    rw [stepTo_same, stepTo_same, M.req]; exact R.twin.link _ _ _ h.record h.x (bo.1 b)
  · rintro ⟨o', rid', B₀, r', e, b, u⟩
    rcases forth e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [⟨_, _, _, r', e, bo.2 b, u⟩, ⟨_, _, _, r', e, b, u⟩]
  · rintro ⟨o', rid', B₀, r', e, b, u⟩
    rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [⟨_, _, _, r', e, bo.1 b, u⟩, ⟨_, _, _, r', e, b, u⟩]
  · rintro ⟨o', rid', B₀, e, b, u⟩
    rcases forth e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [⟨_, _, _, e, bo.2 b, u⟩, ⟨_, _, _, e, b, u⟩]
  · rintro ⟨o', rid', B₀, e, b, u⟩
    rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [⟨_, _, _, e, bo.1 b, u⟩, ⟨_, _, _, e, b, u⟩]
  · rintro ⟨o', rid', B₀, e, u₁, u₂, u₃, u₄⟩
    rcases forth e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [⟨_, _, _, e, u₁, u₂, u₃, (quiet_given M q u₁ u₃).2 u₄⟩, ⟨_, _, _, e, u₁, u₂, u₃, u₄⟩]
  · rintro ⟨o', rid', B₀, e, u₁, u₂, u₃, u₄⟩
    rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [⟨_, _, _, e, u₁, u₂, u₃, (quiet_given M q u₁ u₃).1 u₄⟩, ⟨_, _, _, e, u₁, u₂, u₃, u₄⟩]
  · rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [(D.passed n).2 _ _ _ g z l e (M.first ▸ u), (D.passed n).2 _ _ _ g z l e u]
  · rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    · rw [M.named]; exact D.lead _ _ _ _ b e
    · exact D.lead _ _ _ _ b e
  · rw [stepTo_same]
    rcases back e with ⟨rfl, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [by rw [M.req]; exact Z.nonces _ _ _ _ b e (bo.1 u), Z.nonces _ _ _ _ b e u]
  · rw [stepTo_same]
    rcases back e with ⟨rfl, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [by rw [M.req]; exact Z.kits _ _ _ _ b e (bo.1 u), Z.kits _ _ _ _ b e u]
  · rw [stepTo_same]
    rcases back e with ⟨rfl, rfl, rfl, e⟩ | ⟨-, e⟩
    · rw [M.req]; exact Z.cores _ _ _ _ b k e (bo.1 u)
    · exact Z.cores _ _ _ _ b k e u
  · exact carried_step R h M rfl v x u₁ u₂ u₃
  · rw [stepTo_same]
    rcases back e with ⟨rfl, rfl, rfl, e⟩ | ⟨-, e⟩
    · rw [hp, ht, M.req]; exact Z.tries _ _ _ _ r' b e (bo.1 u)
    · exact Z.tries _ _ _ _ r' b e u
  · rw [stepTo_same]
    rcases back e with ⟨rfl, rfl, rfl, e⟩ | ⟨-, e⟩
    · exact (unrounded R h e u).elim
    · exact Z.rounded _ _ _ _ b x i e u

end MoulinCores.Run.Enter
