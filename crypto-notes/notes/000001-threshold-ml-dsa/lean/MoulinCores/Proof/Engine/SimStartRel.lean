import MoulinCores.Proof.Engine.SimStartNames

/-! # The relation after a start -/
noncomputable section
namespace MoulinCores.Run.Over.Start
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {s₁ : Vec 5 ℤ} {f : (F.setting C C').Func} {T : Tab (ZV F C C')} {j : p.Party} {o : F.Order} {rid : F.Dg}
  {s : F.Home C C'} {fr : F.Front} {name name' : ℕ → Option F.Dg} {hid hid' : F.Dg → F.Sources × F.Values}
  {c : F.Copy C C'} {W W' : Desk F.rings} {V V' : Vault p} {y : Name → p.Party → Vec 5 Fq}

theorem exists_signer (G : Given X) (cr : p.Crew) : ∃ l ∈ p.signers cr, l ∉ C := by
  by_contra n
  have a : p.signers cr ⊆ C := fun l hl => by_contra fun z => n ⟨l, hl, z⟩
  have b := (card_le_card a).trans (card_le_card G.setting.within)
  have d := G.profile.sizes
  have e : #C'.1 = p.f := C'.2
  have := d.2.2 cr
  change _ ≤ #C'.1 at b
  omega
/-- A request that all have joined is listed. -/
theorem joined_listed (G : Given X) (S : Sound X s₁ f T) (n₀ : Names N s f name) {B} (e : f.records rid = some B) (x : B.x = .inl o)
    (J : B.Joined) : o ∈ s.orders := by_contra fun u => by
  obtain ⟨l, a, b⟩ := exists_signer G o.crew
  obtain ⟨o', x', -, r, -⟩ := S.request rid B e
  obtain rfl : o' = o := Sum.inl.inj (x'.symm.trans x)
  have := J l (by rw [r]; exact (G.frame.roles _).1 a) b
  simp [n₀.unlisted rid B _ e x u l a] at this

/-- The values that a passed batch of attempts gave out on a new block. -/
theorem made_values (VO : ValuesOut) (G : Given X) (S : Sound X key.2.1 f T) (sec : Secrets key s f name W V y) {n' o' rid' B' g y' a' b}
    (A : At s f name n' o' rid' B') (fi : B'.first = some (g, y')) (nw : o'.New a' b) : ∃ ω, (∀ g, F.home g = b → ω g = wordsOf C' o' (f.streams B'.req.prog rid') B'.named a' g) ∧ ∀ i, p.slot i = b →
      (B'.outputs (f.streams B'.req.prog rid') 0 rid' .residue (false, a', i)).map (·.2) = some (F.e.residues ω i) ∧
      ∀ k, (B'.outputs (f.streams B'.req.prog rid') 0 rid' .bit (.inl (a', i, k))).map (·.2) = some (F.bits.up (keptOf ω i k)) := by
  obtain ⟨D, -⟩ := S.first rid' B' o' g y' A.2.2.1 A.2.2.2 fi
  obtain ⟨o₁, x, sz, rq, -, -, fair, -⟩ := S.request rid' B' A.2.2.1
  obtain rfl : o₁ = o' := Sum.inl.inj (x.symm.trans A.2.2.2)
  have all (b' : p.Slot) : ∃ ω, (o₁.New a' b' →
      ∀ g, F.home g = b' → ω g = wordsOf C' o₁ (f.streams B'.req.prog rid') B'.named a' g) ∧ (¬ o₁.New a' b' → ∀ i, p.slot i = b' →
        B'.car .residue (a', i) = F.e.residues ω i ∧ ∀ k, B'.car .bit (a', i, k) = F.bits.up (keptOf ω i k)) := by
    by_cases z : o₁.New a' b'
    · exact ⟨_, fun _ _ _ => rfl, fun n => (n z).elim⟩
    · by_cases w : ∃ i, p.slot i = b'
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun e => z ⟨nw.1, e⟩
        obtain ⟨_, _, _, _, _, ω, -, -, -, -, u⟩ := sec.carried rid' B' o₁ a' b' v A.2.2.1 x nw.1 hv w
        exact ⟨ω, fun n => (z n).elim, fun _ => u⟩
      · exact ⟨0, fun n => (z n).elim, fun _ i e => (w ⟨i, e⟩).elim⟩
  choose ω hω using all
  refine ⟨ω b, (hω b).1 nw, fun i e => ?_⟩
  subst e
  have pr : B'.req.prog = o₁.program' (X.layout o₁) := by rw [rq]; rfl
  have := ((VO p F C C' X o₁ key.2.1 (B'.hand (f.streams B'.req.prog rid')) (B'.privs 0) B'.named B'.stage G sz (pr ▸ fair _) D.stage a').2.2 nw.1 D.ties
    (fun i => D.grid a' i nw.1) ω (fun g z => (hω _).1 z g rfl) (fun i z => (hω _).2 z i rfl) i).2.2 nw
  generalize f.streams B'.req.prog rid' = t at this ⊢
  simp only [Record.outputs, Record.run, Option.map_map, pr]
  exact this

/-- The carried values of a new record. -/
theorem carried_new (VO : ValuesOut) (G : Given X) (h : Taken X key.2.1 f T j o rid) (n₀ : Names N s f name) (sec : Secrets key s f name W V y)
    (e : f.records rid = none) (a : F.Index) {b z} (ha : o.Has .attempts a) (hz : o.carried a b = some z) (hb : ∃ i, p.slot i = b) :
    ∃ n' o' rid' B' y' ω, At s f name n' o' rid' B' ∧ B'.first = some (z.1, y') ∧ o'.New z.2.2 b ∧
      (∀ g, F.home g = b → ω g = wordsOf C' o' (f.streams B'.req.prog rid') B'.named z.2.2 g) ∧ ∀ i, p.slot i = b → (found X f o rid).car .residue (a, i) = F.e.residues ω i ∧
        ∀ k, (found X f o rid).car .bit (a, i, k) = F.bits.up (keptOf ω i k) := by
  obtain ⟨i₀, rfl⟩ := hb
  have addr (i) (part) (u : p.slot i = p.slot i₀) : o.address (C := C) (C' := C') a i part = some ⟨z.2.1, (z.2.2, i, part), if part.isSome then o.bitSlot a i else default, ∅⟩ := by
    simp [Order.address, ha, u, hz]
  have src (i) (u : p.slot i = p.slot i₀) : (o.request (X.layout o)).source .residue (a, i) = (z.1, (false, z.2.2, i)) := by
    simp [Order.request, u, hz]
  have src' (i k) (u : p.slot i = p.slot i₀) : (o.request (X.layout o)).source .bit (a, i, k) = (z.1, .inl (z.2.2, i, k)) := by
    simp [Order.request, u, hz]
  have fit := h.fits.2.2.2.2.1 .residue (a, i₀) _ (addr i₀ none rfl)
  rw [src i₀ rfl] at fit
  dsimp only at fit
  generalize (if (none : Option (Fin F.core.kept)).isSome then o.bitSlot a i₀ else default) = z₀ at fit
  split_ifs at fit with hh
  obtain ⟨rid', B', y', r', fi⟩ := h.sound.made _ (h.sound.holds j _ hh)
  obtain ⟨o', x, -, rq, -⟩ := h.sound.request rid' B' r'
  obtain ⟨D, md, -⟩ := h.sound.first rid' B' o' _ y' r' x fi
  have A := n₀.at h.sound (joined_listed G h.sound n₀ r' x D.born.1) r' x
  have nw : o'.New z.2.2 (p.slot i₀) := by
    by_contra n
    rw [md 0] at fit
    have : B'.outputs (Over.fit (f.streams B'.req.prog rid') B' rid') 0 rid' .residue (false, z.2.2, i₀) = none := by
      have pr : B'.req.prog = o'.program' (X.layout o') := by rw [rq]; rfl
      simp only [Record.outputs, pr]
      exact Option.map_eq_none_iff.2 (if_neg n)
    simp [this] at fit
  obtain ⟨ω, bl, val⟩ := made_values VO G h.sound sec A fi nw
  refine ⟨_, o', rid', B', y', ω, A, fi, nw, bl, fun i u => ?_⟩
  unfold found
  rw [e, Option.getD_none]
  refine ⟨?_, fun k => ?_⟩
  · show Option.getD ((o.address (C := C) (C' := C') a i none).bind _) _ = _
    rw [addr i none u, Option.bind_some, src i u, md 0, Option.bind_some, h.sound.outputs_fit valuesLoose G r', (val i u).1]; rfl
  · show Option.getD ((o.address (C := C) (C' := C') a i (some k)).bind _) _ = _
    rw [addr i _ u, Option.bind_some, src' i k u, md 0, Option.bind_some, h.sound.outputs_fit valuesLoose G r', (val i u).2 k]; rfl

/-- What a start changes in the game on ideal batches. -/
structure Made (X : F.Rules C C') (key : Key) (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) (rid : F.Dg) (n : ℕ) (fr : F.Front)
    (t : F.Streams) (W W' : Desk F.rings) (V V' : Vault p) : Prop where
  book : W'.book = graft fr.desk.book W'.book
  desk : W'.marks = W.marks ∧ W'.tested = W.tested ∧ W'.named = W.named ∧ W'.lead = W.lead
  same : W'.book.started = W.book.started ∧ W'.book.entered = W.book.entered ∧ W'.book.tries = W.book.tries ∧ W'.book.splits = W.book.splits
  made : ∀ y, y ∈ W'.book.made ↔ y ∈ W.book.made ∨
    Born (joinedRecord X f j o rid) o ∧ y.batch = n ∧ ∃ r, fr.desk.book.requests[n]? = some r ∧ r.New n y
  vault : V'.cores = V.cores ∧ V'.tries = V.tries ∧ ∀ a : Name, a.1 ≠ n → V'.nonces a = V.nonces a ∧ V'.kits a = V.kits a
  born : Born (joinedRecord X f j o rid) o → ∀ a : F.Index,
    (o.Has .nonces a → V'.nonces (n, a) = nonceOf C' o t key.2.1 a) ∧ (o.Has .kits a → V'.kits (n, a) = kitOf C' o t a)

theorem rel_after (VO : ValuesOut) (G : Given X) (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) (h : Taken X key.2.1 f T j o rid)
    (h' : Taken X 0 c.func T j o rid) (m : Moved s.toFront fr c.name name' o rid) (keyed : fr.desk.book.keyed = s.desk.book.keyed)
    (n₁ : Names N { s with toFront := fr } (after X f j o rid hid) name') (hh : ∀ r, r ≠ rid → hid r = f.hid r)
    (hh' : ∀ r, r ≠ rid → hid' r = c.func.hid r) (link : Born (joinedRecord X f j o rid) o →
      Link C' o ((after X f j o rid hid).streams (found X f o rid).req.prog rid) key.2.1
        ((after X c.func j o rid hid').streams (found X f o rid).req.prog rid))
    (M : Made X key f j o rid (s.number o) fr ((after X f j o rid hid).streams (found X f o rid).req.prog rid) W W' V V') :
    Rel N X key (({ s with toFront := fr }, after X f j o rid hid), T) ((⟨fr, after X c.func j o rid hid', name'⟩, W', V', y), T) := by
  have n₀ : Names N s f c.name := R.names
  have d : Desks s f c.name W := R.desks
  have sec : Secrets key s f c.name W V y := R.secrets
  obtain ⟨sm, st, sn, sr, -, -, sk⟩ := m.same
  obtain ⟨dm, dt, dn, dl⟩ := M.desk
  obtain ⟨bs, be, bt, bp⟩ := M.same
  obtain ⟨vc, vt, vo⟩ := M.vault
  obtain ⟨fx, -, ff, fg, -⟩ := h.found_facts
  have S₁ := h.after_sound hh
  have old {n o' rid' B} (a : At s f c.name n o' rid' B) (z : B.Joined) : rid' ≠ rid := fun e => (h.old (e ▸ a.2.2.1)).2.2.2.2.1 z
  have rd : W'.book.rounded = s.desk.book.rounded := by rw [M.book]; exact sr
  have rd₀ : W.book.rounded = s.desk.book.rounded := by rw [d.book]; rfl
  have unrounded (a : ℕ) : (s.number o, a) ∉ W'.book.rounded := fun z => by
    obtain ⟨-, l, u⟩ := (n₀.rounded _).1 (rd ▸ z)
    exact not_passed h n₀ l u
  have req {n o' rid' B r} (a : At s f c.name n o' rid' B) (e : fr.desk.book.requests[n]? = some r) : s.desk.book.requests[n]? = some r := by
    obtain ⟨r', z⟩ := n₀.request_at a.1
    rwa [← Option.some.inj (((m.requests n r').1 z).symm.trans e)]
  refine ⟨rfl, rfl, fun k e => R.pub k (sk ▸ e), S₁, h'.after_sound hh', Twin.after R.twin hh hh' fx link, n₁,
    ⟨M.book, dm.trans (d.marks.trans sm.symm), dt.trans (d.tested.trans st.symm), fun z => ?_, fun a => ?_, fun a l => ?_, ?_, fun z e => ?_,
      fun n => ⟨fun z => ?_, fun o' rid' B g y' l a fi ps => ?_⟩, fun n o' rid' B a A z => ?_⟩,
    ⟨fun n o' rid' B a A b ha => ?_, fun n o' rid' B a A b ha => ?_, fun n o' rid' B a b A bo nw => ?_, fun rid' B o' a b z e x ha hz hb => ?_,
      fun n o' rid' B r a A bo ha e => ?_, fun a l => ?_, fun n o' rid' B a x i A z => ?_⟩⟩
  · rw [M.made, d.made]
    constructor
    · rintro (⟨o', rid', B, r, a, b, e, nw⟩ | ⟨b, e, r, u, nw⟩)
      · exact ⟨o', rid', B, r, at_old h n₀ m a (old a b.1), b, (m.requests _ r).1 e, nw⟩
      · exact ⟨o, rid, _, r, e ▸ at_new h n₀ m (joined_listed G S₁ n₁ after_new fx b.1), b, e ▸ u, e ▸ nw⟩
    · rintro ⟨o', rid', B, r, a, b, e, nw⟩
      rcases at_cases h n₀ m a with ⟨-, a⟩ | ⟨rfl, u, rfl, rfl, -⟩
      · exact .inl ⟨o', rid', B, r, a, b, req a e, nw⟩
      · exact .inr ⟨b, u, r, u ▸ e, u ▸ nw⟩
  · rw [bs, d.started]
    constructor <;> rintro ⟨o', rid', B, A, b, u⟩
    · exact ⟨o', rid', B, at_old h n₀ m A (old A b.1), b, u⟩
    · rcases at_cases h n₀ m A with ⟨-, A⟩ | ⟨rfl, -, rfl, rfl, -⟩
      exacts [⟨o', rid', B, A, b, u⟩, (h.born b u.1).elim]
  · rw [be, d.entered]
    constructor <;> rintro ⟨o', rid', B, A, u₁, u₂, u₃, u⟩
    · exact ⟨o', rid', B, at_old h n₀ m A (old A ((h.sound.given _ B o' A.2.2.1 A.2.2.2 l).1 _ u).1), u₁, u₂, u₃, u⟩
    · rcases at_cases h n₀ m A with ⟨-, A⟩ | ⟨rfl, -, rfl, rfl, -⟩
      · exact ⟨o', rid', B, A, u₁, u₂, u₃, u⟩
      · simp [joinedRecord, fg] at u
  · show W'.book.tries = W'.book.started.ncard
    rw [bt, bs]; exact d.tries
  · show fr.desk.book.keyed ∧ _ = fr.named.s₁ ∧ _ = fr.named.s₂ ∧ _ = fr.named.gamma
    rw [keyed, sn]; exact d.key z (dn ▸ e)
  · show W'.named _ = _ ∧ W'.book.splits _ = _
    rw [dn, bp]; exact (d.passed n).1 fun l u => z l ((m.passed l n).2 u)
  · show (W'.named _).isSome ∧ W'.named _ = some (holds _ fr.named _) ∧ W'.book.splits _ = _
    rw [dn, bp, sn]
    rcases at_cases h n₀ m a with ⟨-, a⟩ | ⟨rfl, -, rfl, rfl, -⟩
    · exact (d.passed n).2 o' rid' B g y' l a fi ((m.passed l n).1 ps)
    · exact absurd (ff.symm.trans fi) (by simp)
  · show ∀ i, W'.lead _ i = _
    rw [dl]
    rcases at_cases h n₀ m A with ⟨-, A⟩ | ⟨rfl, rfl, -⟩
    exacts [d.lead n o' rid' B a A (rd₀ ▸ rd ▸ z), (unrounded _ z).elim]
  · rcases at_cases h n₀ m A with ⟨u, A⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · rw [after_streams hh u]; exact ((vo _ (at_ne h n₀ A u)).1).trans (sec.nonces n o' rid' B a A b ha)
    · exact (M.born b a).1 ha
  · rcases at_cases h n₀ m A with ⟨u, A⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · rw [after_streams hh u]; exact ((vo _ (at_ne h n₀ A u)).2).trans (sec.kits n o' rid' B a A b ha)
    · exact (M.born b a).2 ha
  · rcases at_cases h n₀ m A with ⟨u, A⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · rw [after_streams hh u]; show ∃ ω, BlockIs (V'.cores _) ω ∧ _; rw [vc]; exact sec.cores n o' rid' B a b A bo nw
    · exact (h.born bo nw.1.1).elim
  · have lift {B₀ : (F.setting C C').Record} (u : ∃ n' o'' rid'' B' y' ω, At s f c.name n' o'' rid'' B' ∧ B'.first = some (z.1, y') ∧ o''.New z.2.2 b ∧
        (∀ g, F.home g = b → ω g = wordsOf C' o'' (f.streams B'.req.prog rid'') B'.named z.2.2 g) ∧ ∀ i, p.slot i = b → B₀.car .residue (a, i) = F.e.residues ω i ∧
          ∀ k, B₀.car .bit (a, i, k) = F.bits.up (keptOf ω i k)) : ∃ n' o'' rid'' B' y' ω,
        At { s with toFront := fr } (after X f j o rid hid) name' n' o'' rid'' B' ∧ B'.first = some (z.1, y') ∧ o''.New z.2.2 b ∧
        (∀ g, F.home g = b → ω g = wordsOf C' o'' ((after X f j o rid hid).streams B'.req.prog rid'') B'.named z.2.2 g) ∧ ∀ i, p.slot i = b →
          B₀.car .residue (a, i) = F.e.residues ω i ∧ ∀ k, B₀.car .bit (a, i, k) = F.bits.up (keptOf ω i k) := by
      obtain ⟨n', o'', rid'', B', y', ω, A, fi, u⟩ := u
      have ne : rid'' ≠ rid := fun e => h.not_first (e ▸ A.2.2.1) fi
      exact ⟨n', o'', rid'', B', y', ω, at_old h n₀ m A ne, fi, by rwa [after_streams hh ne]⟩
    rcases after_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · obtain rfl : o' = o := Sum.inl.inj (x.symm.trans fx)
      refine lift (B₀ := found X f o' rid') ?_
      rcases e' : f.records rid' with _ | B
      · exact carried_new VO G h n₀ sec e' a ha hz hb
      · rw [(h.old e').1]; exact sec.carried _ B o' a b z e' (h.old e').2.1 ha hz hb
    · exact lift (sec.carried rid' B o' a b z e x ha hz hb)
  · rcases at_cases h n₀ m A with ⟨u, A⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · rw [after_streams hh u]
      have := sec.tries n o' rid' B r a A bo ha (req A e)
      rwa [← vt, ← be, ← bp] at this
    · exact (h.born bo ha.1).elim
  · show y a l = if l ∈ W'.book.entered a then _ else _
    rw [be]; exact sec.noise a l
  · rcases at_cases h n₀ m A with ⟨u, A⟩ | ⟨rfl, rfl, -⟩
    · rw [after_streams hh u]
      have := sec.rounded n o' rid' B a x i A (rd₀ ▸ rd ▸ z)
      rwa [← vt, ← dl] at this
    · exact (unrounded _ z).elim

/-- A start that the functionality refuses after the call of the hash. -/
theorem rel_unsalt (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) :
    Rel N X key ((s, unsalted f j), T) (({ c with func := unsalted c.func j }, W, V, y), T) :=
  have n₀ : Names N s f c.name := R.names
  { R with
    sound := Sound.unsalt R.sound j, copy := Sound.unsalt R.copy j, twin := Twin.unsalt R.twin
    names := { n₀ with key := ⟨fun e => ⟨(n₀.key.1 e).1, fun l => ⟨((n₀.key.1 e).2 l).1, by
      by_cases z : l = j
      · subst z; exact update_self ..
      · exact (update_of_ne z ..).trans ((n₀.key.1 e).2 l).2⟩⟩, n₀.key.2⟩ }
    desks := { R.desks with }, secrets := { R.secrets with } }

end MoulinCores.Run.Over.Start
