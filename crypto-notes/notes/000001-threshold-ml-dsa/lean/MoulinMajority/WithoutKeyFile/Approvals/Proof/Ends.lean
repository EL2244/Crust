import MoulinMajority.WithoutKeyFile.Approvals.Proof.Reply
import MoulinMajority.WithoutKeyFile.Proof.Approvals.All
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.WithoutKeyFile.Approvals.Wire (facts_of inv_first)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {f : ℕ → ℕ} {I : GameState G → Prop}

theorem takes_keeps {I : St G → Prop} (hI : ∀ z, I z → WireFacts o h z) (hs : ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z')
    {x z y z'} (i : I z.2) (t : Takes k o h x z y z') : I z'.2 ∧ Keeps k o h z.1 z.2 z'.1 z'.2 := by
  have pass {x : ByteMove G} {y : x.Reply} (t : Path (Makes k o h) ((·, z.1) <$> call x) z.2 (y, z'.1) z'.2)
      (c : Wrote o h x z.2 y z'.2 → Calm z.2 z'.2 ∧ z'.2.1.links = z.2.1.links) : I z'.2 ∧ Keeps k o h z.1 z.2 z'.1 z'.2 := by
    obtain ⟨y', z₁, m, e, rfl⟩ := t
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain ⟨i', w⟩ := hs _ _ _ _ i m
    rw [e']; exact ⟨i', fun _ => id, fun _ g => g.calm (c w).1 (g.tied_same grows_refl rfl (c w).2 (c w).1.2)⟩
  rcases x with w | x
  · obtain ⟨e, u⟩ := word_keeps w _ _ _ t; rw [e]; exact ⟨i, u⟩
  cases x with
  | committee => exact roster_keeps hs i _ _ _ _ _ t
  | start => exact start_keeps hI hs i _ _ _ _ _ t
  | reply => exact reply_keeps hI hs i _ _ _ _ _ _ t
  | abort => exact stop_keeps hs i _ _ _ _ t
  | sign => exact wave_keeps hI hs i _ _ _ _ _ t
  | ora => exact pass t fun w => by rw [w.2]; exact ⟨⟨rfl, rfl⟩, rfl⟩
  | fn => exact pass t fun w => by rw [w.1]; exact ⟨⟨rfl, rfl⟩, rfl⟩
  | outside => exact pass t id
  | hedge => exact pass t id
  | refused => exact pass t id
theorem reach_sharp (ok : k.Ok) (C : Wire.Steps o I) (i₀ : I .init) (facts : ∀ z, I z → CoreFacts z) (bk : ∀ z, I z → Backs z) {z} (r : Reach k o h z) :
    Wire.Tied o h I z.2.1 z.2.2 ∧ (¬ Clash h z.1.seen → Good k o h z.1 z.2 ∧ ∃ f, Sharp h z.1 z.2 f) := by
  induction r with
  | first pk => exact ⟨inv_first i₀ pk, fun _ => ⟨good_first pk, id, by simp, by simp, by simp, ⟨rfl, by simp, List.prefix_rfl⟩, rfl, .nil, by simp,
      ByteMove.Tie.sane_init, nofun, nofun, nofun, nofun⟩⟩
  | @step x z y z' _ t ih =>
    obtain ⟨i, u⟩ := ih
    obtain ⟨i', s, kp⟩ := takes_keeps (I := fun z => Wire.Tied o h I z.1 z.2) (fun _ i => facts_of facts i) (fun _ _ _ _ i d => wire_step ok C i d) i t
    refine ⟨i', fun n => ?_⟩
    obtain ⟨g, f, m⟩ := u fun c => n (c.mono s)
    refine ⟨kp n g, ?_⟩
    have w : WireFacts o h z.2 := facts_of facts i
    have pass {x : ByteMove G} {y : x.Reply} (t : Path (Makes k o h) ((·, z.1) <$> call x) z.2 (y, z'.1) z'.2) (nr : ∀ c a b, x ≠ .reply c a b)
        (c : Wrote o h x z.2 y z'.2 → Calm z.2 z'.2 ∧ z'.2.1.links = z.2.1.links) : ∃ f, Sharp h z'.1 z'.2 f := by
      obtain ⟨y', z₁, mk, e, rfl⟩ := t
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      rw [e']; exact ⟨f, calm_sharp (c := 0) ok C i m nr mk grows_refl rfl rfl rfl fun v => ⟨(c v).1.pubs, .inl (c v).2⟩⟩
    rcases x with x | x
    · rw [(word_keeps x _ _ _ t).1]; exact ⟨f, word_sharp m x _ _ _ t⟩
    cases x with
    | committee => exact ⟨f, roster_sharp ok C i m _ _ _ _ _ t⟩
    | start => exact start_sharp ok C w i g m _ _ _ _ _ t n
    | reply => exact ⟨f, reply_sharp ok C w i g m (bk _ i.core) _ _ _ _ _ _ t n (kp n g)⟩
    | abort => exact ⟨f, stop_sharp ok C i m _ _ _ _ t⟩
    | sign => exact ⟨f, wave_sharp ok C w i g m _ _ _ _ _ t⟩
    | ora => exact pass t (fun _ _ _ e => by cases e) fun w => by rw [w.2]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    | fn => exact pass t (fun _ _ _ e => by cases e) fun w => by rw [w.1]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    | outside => exact pass t (fun _ _ _ e => by cases e) id
    | hedge => exact pass t (fun _ _ _ e => by cases e) id
    | refused => exact pass t (fun _ _ _ e => by cases e) id
/-- Each honest party of a committed key generation or resharing has a link under the identifier of the session. -/
def Linked (z : St G) : Prop := ∀ a ∈ z.2.2.runs, a.transcript.task.attempts = 0 → ∀ j ∈ honest a.transcript.task,
  ∃ (c : ℕ) (l : Link G), z.1.links[c]? = some l ∧ l.party = j ∧ l.task = a.transcript.task ∧ l.n ≠ 0 ∧ l.sid = List.ofFn (sid a.transcript)
theorem ends_sharp (ok : k.Ok) {α} {out : α → D G (Bool × Win)} {last win} (u : ∀ o h d z a, WireFacts o h z → Linked z ∧ Backs z.2 →
    Wp k o h (out a) d z fun r d' z' => z' = z ∧ ∃ l, d' = d.saw l ∧ (¬ Clash h d'.seen → Good k o h d' z → ∀ f, Sharp h d' z f →
      let b := r.getD (false, .shareModQ 0 0)
      true ∈ (fixed o (last (a, b, d') z.2.2)).support → win ∧ fixed o (adversaryWins false b.2 z.2.2) = pure true)) : Ends k out last win := by
  intro o h z r a b z' p
  have facts (z : GameState G) (i : Core.Inv z) : CoreFacts z := i.facts
  obtain ⟨i, g⟩ := reach_sharp (I := Core.Inv) ok (Core.step ok.1) (by constructor <;> nofun) facts (fun _ i a m => (i.second a m).2) r
  obtain ⟨e, l, e', v⟩ := u o h z.1 z.2 a (facts_of facts i) ⟨fun a m tz j mj => by
    obtain ⟨b, mb, e₁, e₂, n, e₃⟩ := (facts _ i.core).passed (a.party, a.transcript) (List.mem_map_of_mem m) tz j mj
    obtain ⟨l, ml, u⟩ := i.rids b mb n (e₂ ▸ tz)
    obtain ⟨c, ml⟩ := List.mem_iff_getElem?.1 ml
    exact ⟨c, l, ml, u.1.trans e₁, u.2.1.trans e₂, u.2.2.1, u.2.2.2.trans (congrArg _ e₃)⟩, fun a m => (i.core.second a m).2⟩ _ _ _ p
  intro b t
  rw [e] at t ⊢
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨g, f, m⟩ := g fun c => n (e' ▸ c.mono (grows_saw l).seen)
  exact v n (e' ▸ g.saw l) f (e' ▸ m.saw l) t

variable {d : Hosts G} {z : St G}
theorem Sharp.nameOf (m : Sharp h d z f) {x} (a : x ∈ z.1.stored) : NameOf d z.2.2 x.2.1 x.2.2.1 := by
  have p : (x.1, x.2.2.1) ∈ pubs z.2 := m.same ▸ List.mem_map.2 ⟨x, a, rfl⟩
  obtain ⟨y, my, y1, y2⟩ := mem_pubs.1 p
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem a
  obtain ⟨b, c⟩ := m.lined.get (m.lined.length_eq ▸ u) u
  refine ⟨_, List.getElem_mem (m.lined.length_eq ▸ u), c, y.2.2, ?_⟩
  have e : (d.disk[i]'(m.lined.length_eq ▸ u)).1 = y.1 := b.trans y1.symm
  rw [e, ← show y.2.1 = z.1.stored[i].2.2.1 from y2]; exact my
theorem keying_honest {t : Task G} {j} (u : j ∈ keying t) : t.attempts = 0 ∧ j ∈ honest t := by
  cases t with
  | keygen => exact ⟨rfl, by simpa [keying, honest, Task.parties, Task.receivers] using u⟩
  | batch => simp [keying] at u
  | reshare => exact ⟨rfl, u⟩
theorem known_sid {z : GameState G} (u : Known z) {a} (m : a ∈ z.2.runs) (tz : a.transcript.task.attempts = 0) :
    ((z.1.committed.map (·.1))[a.own.1]?.map (·.2.2)).getD 0 = sid a.transcript := by
  obtain ⟨I, hI, c, e⟩ := (u a m tz).1
  rw [e, List.getElem?_idxOf c]
  rw [Option.mem_def, sid_reply fun n => by simp [Transcript.sid, n] at hI] at hI
  cases hI; rfl
theorem own_approvals (w : WireFacts o h z) (L : Linked z ∧ Backs z.2) (n : ¬ Clash h d.seen) (g : Good k o h d z) (m : Sharp h d z f) : OwnApprovals d z.2.2 := by
  let R (x : Task G × ℕ) : Dig := ((z.2.1.committed.map (·.1))[x.2]?.map (·.2.2)).getD 0
  let Q (x : Task G × ℕ) (l : Link G) : Prop := l.task = x.1 ∧ l.n ≠ 0 ∧ l.sid = List.ofFn (R x)
  let P (x : Task G × ℕ) (j : Party G) (c : ℕ) : Prop := ∃ l, z.1.links[c]? = some l ∧ l.party = j ∧ Q x l
  have trace {l} (a : l ∈ z.1.links) : ∃ (c : ℕ) (τ : Trace G), Tied h d z τ l := by
    obtain ⟨c, lt, rfl⟩ := List.getElem_of_mem a
    exact ⟨c, _, g.traces.2 c _ _ (List.getElem?_eq_getElem (g.traces.1 ▸ lt)) (List.getElem?_eq_getElem lt)⟩
  have parts {x l l'} (a : l ∈ z.1.links) (a' : l' ∈ z.1.links) (t : x.1.attempts = 0) (u : Q x l) (u' : Q x l') : l.parts.getD 5 [] = l'.parts.getD 5 [] := by
    obtain ⟨-, _, T⟩ := trace a; obtain ⟨-, _, T'⟩ := trace a'
    obtain ⟨nb, s, q⟩ := T.rid (u.1 ▸ t) u.2.1; obtain ⟨nb', s', q'⟩ := T'.rid (u'.1 ▸ t) u'.2.1
    obtain ⟨ok, -, sh, _, _, _, _, _, p⟩ := w.links l a; obtain ⟨-, -, sh', _, _, _, _, _, p'⟩ := w.links l' a'
    have := rid_start sh sh' (same_input n s s' (q.symm.trans (u.2.2.trans (u'.2.2.symm.trans q'))))
    rw [u.1] at p ok; rw [u'.1] at p'
    obtain ⟨x, _⟩ := x
    cases x with
    | keygen => rw [p.1, p'.1]; rfl
    | batch => exact (batch_tries ok ⟨_, _, _, rfl⟩ t).elim
    | reshare =>
      obtain ⟨_, p, -⟩ := p; obtain ⟨_, p', -⟩ := p'
      rw [p, p'] at this ⊢
      rcases this with a | a <;> simp only [List.cons_prefix_cons] at a
      exacts [a.2.2.2.2.2.1, a.2.2.2.2.2.1.symm]
  refine ⟨fun x j => if e : ∃ c, P x j c then f e.choose else 0,
    fun x => if e : ∃ l ∈ z.1.links, Q x l then e.choose.parts.getD 5 [] else [], fun a ma => ?_⟩
  intro x j hj
  have pick {a} (ma : a ∈ z.2.2.runs) (hj : j ∈ keying a.transcript.task) : ∃ c, P (session a) j c := by
    have := L.1 a ma (keying_honest hj).1 j (keying_honest hj).2
    rwa [← known_sid m.known ma (keying_honest hj).1] at this
  have tz := (keying_honest hj).1
  obtain ⟨l, a₁, a₂, a₃⟩ := (pick ma hj).choose_spec
  refine ⟨?_, fun b mb => ?_⟩
  · have ml := List.mem_of_getElem? a₁
    have ex : ∃ l ∈ z.1.links, Q x l := ⟨l, ml, a₃⟩
    have lt := g.traces.1 ▸ (List.getElem?_eq_some_iff.1 a₁).1
    have T := g.traces.2 _ _ l (List.getElem?_eq_getElem lt) a₁
    obtain ⟨y, b₁, b₂, b₃⟩ := (m.lines _ _ l (List.getElem?_eq_getElem lt) a₁ (a₃.1 ▸ tz)).paid
    rw [T.seat, a₂] at b₁ b₃; rw [T.parts] at b₂
    refine ⟨y, by simp only [x, dif_pos (pick ma hj)]; exact b₁, by simp only [dif_pos ex]; exact b₂.trans (parts ml ex.choose_spec.1 tz a₃ ex.choose_spec.2), ?_⟩
    have fd := m.found.2.1 l ml
    obtain ⟨-, -, -, _, _, _, _, _, p⟩ := w.links l ml
    have et : l.task = x.1 := a₃.1
    rw [et] at b₃ fd p
    generalize x.1 = t at b₃ fd p
    cases t with
    | keygen => exact ⟨b₂.trans (by rw [p.1]; rfl), b₃⟩
    | batch => exact b₃
    | reshare S key ρ =>
      obtain ⟨v, v₁, v₂, rfl, -⟩ := fd S key ρ rfl
      exact ⟨b₂ ▸ v₂ ▸ m.nameOf v₁, b₃⟩
  · intro y hb e
    simp only [x, y, dif_pos (pick ma hj), dif_pos (pick mb hb)] at e
    obtain ⟨l', b₁, -, b₃⟩ := (pick mb hb).choose_spec
    rw [m.apart _ _ _ _ b₁ a₁ (b₃.1 ▸ (keying_honest hb).1) (a₃.1 ▸ tz) e, a₁] at b₁; cases b₁
    have tz' := (keying_honest hb).1
    obtain ⟨I, hI, -, c⟩ := (m.known a ma tz).1; obtain ⟨I', hI', -, c'⟩ := (m.known b mb tz').1
    have := same_session m g w n L.2 (List.mem_map_of_mem mb) (List.mem_map_of_mem ma) tz' tz (by
      rw [← known_sid m.known ma tz, ← known_sid m.known mb tz']; exact List.ofFn_injective (b₃.2.2.symm.trans a₃.2.2))
    exact Prod.ext (b₃.1.symm.trans a₃.1) (c'.trans (Option.some.inj (hI'.symm.trans (this.trans hI)) ▸ c.symm))
theorem Put.wrote (m : Sharp h d z f) (g : Good k o h d z) (w : WireFacts o h z) {e} (me : e ∈ d.disk) : ∃ a key, WroteOn d z.2.2 a e key := by
  obtain ⟨i, D, key, a, b, c, ec⟩ := m.put e me
  obtain ⟨x, mx, ex⟩ := List.mem_map.1 (List.mem_of_getElem? a)
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj ex
  obtain ⟨y, my, y₁, y₂⟩ := mem_pubs.1 ec.pub
  obtain ⟨I, hI, -, sl⟩ := ec.seals
  obtain ⟨I', hI', -, no⟩ := (m.known x mx (ByteMove.Tie.stores_tries ec.stored.puts.1)).1
  obtain rfl : I = I' := Option.some.inj (hI.symm.trans (b.up.trans hI'))
  obtain ⟨e', me', f₁, f₂⟩ := g.of_pub ec.pub
  obtain rfl := g.seat w me' me f₁
  have len {e} (me : e ∈ d.disk) : e.2.name.length = 64 := let ⟨_, _, r⟩ := (g.filed e me).name; r.length
  have cl : e'.2.committee.length = 64 := let ⟨_, u⟩ := g.home.1 (g.filed _ me).home; (congrArg List.length (w.rosters.1 _ u).1).trans (hashOf_length ..)
  refine ⟨x, key, mx, e₁, ⟨y.2.2, by rw [← show y.1 = e'.1 from y₁, ← show y.2.1 = key from y₂]; exact my⟩, (seals_no sl).trans no.symm, ?_⟩
  unfold Made at c
  change Seals x.transcript.task _ _ _ at sl
  revert c sl
  cases x.transcript.task with
  | keygen => exact fun c sl => ⟨⟨cl, len me, .inl c.2.1⟩, sl.2.2 ▸ c.1, f₂.1, f₂.2, c.2.1⟩
  | batch => exact fun c _ => c.elim
  | reshare =>
    rintro ⟨-, c₂, ⟨v, v₁, v₂, rfl⟩, -⟩ sl
    obtain ⟨-, e₀, m₀, -, n₀⟩ := m.entry v₁
    exact ⟨⟨cl, len me, .inr (by rw [← v₂, ← n₀]; exact len m₀)⟩, by rw [show key = _ from sl]; exact c₂, f₂.1, f₂.2, v₂ ▸ m.nameOf v₁,
      by rw [show key = _ from sl]⟩
theorem Sharp.wire (m : Sharp h d z f) {e} (me : e ∈ d.disk) : ∃ x ∈ z.1.stored, e.1 = x.1 ∧ e.2.name = x.2.1 := by
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem me
  exact ⟨_, List.getElem_mem (m.lined.length_eq ▸ u), m.lined.get u (m.lined.length_eq ▸ u)⟩
theorem Sharp.of_name (m : Sharp h d z f) (g : Good k o h d z) (w : WireFacts o h z) {e e' key key'} (me : e ∈ d.disk) (me' : e' ∈ d.disk)
    (p : (e.1, key) ∈ pubs z.2) (p' : (e'.1, key') ∈ pubs z.2) (v : e.2.name = e'.2.name) : key = key' := by
  obtain ⟨x, mx, x₁, x₂⟩ := m.wire me; obtain ⟨y, my, y₁, y₂⟩ := m.wire me'
  rw [pub_one g w p (x₁ ▸ (m.entry mx).1), pub_one g w p' (y₁ ▸ (m.entry my).1)]
  exact m.one x mx y my (x₂.symm.trans (v.trans y₂))
theorem Sharp.of_no (hG : G.Ok) (m : Sharp h d z f) (g : Good k o h d z) (w : WireFacts o h z) {e e' key key'} (me : e ∈ d.disk) (me' : e' ∈ d.disk)
    (p : (e.1, key) ∈ pubs z.2) (p' : (e'.1, key') ∈ pubs z.2) (v : key.runNo = key'.runNo) : e.2.name = e'.2.name := by
  obtain ⟨_, D, _, -, b, -, ec⟩ := m.put e me; obtain ⟨_, D', _, -, b', -, ec'⟩ := m.put e' me'
  obtain rfl := pub_one g w p ec.pub; obtain rfl := pub_one g w p' ec'.pub
  obtain ⟨I, hI, c, sl⟩ := ec.seals; obtain ⟨I', hI', c', sl'⟩ := ec'.seals
  obtain rfl := (List.idxOf_inj c).1 ((seals_no sl).symm.trans (v.trans (seals_no sl')))
  have aux := (same_key hG m.sane ec ec' (hI.trans hI'.symm)).2
  have sd : sid D = sid D' := by
    have := b.up.symm.trans ((hI.trans hI'.symm).trans b'.up)
    rw [sid_reply fun n => by have := b.1.trans_le b.2.1; simp [n] at this, sid_reply fun n => by have := b'.1.trans_le b'.2.1; simp [n] at this] at this
    exact congrArg (·.2.2) (Option.some.inj this)
  obtain ⟨-, -, cs, u, t⟩ := b; obtain ⟨-, -, cs', u', t'⟩ := b'
  obtain rfl : cs = cs' := List.map_injective_iff.2 (List.map_injective_iff.2 Fin.val_injective) (u.symm.trans (aux.trans u'))
  exact t.same (sd ▸ t')
theorem true_names (hG : G.Ok) (w : WireFacts o h z) (g : Good k o h d z) (m : Sharp h d z f) : TrueNames d z.2.2 := by
  have e : d.disk.map (·.1) = z.2.2.stored.map (·.1) := by
    have := (g.disk.imp fun _ _ => And.left); rw [← List.forall₂_map_left_iff (R := fun a (p : _ × KeyInfo) => a = p.1),
      ← List.forall₂_map_right_iff (R := Eq) (f := Prod.fst), List.forall₂_eq_eq_eq] at this
    simpa [pubs, Function.comp_def] using this
  refine ⟨e ▸ List.pairwise_map.2 (g.apart.imp_of_mem fun m m' u v => u (g.seat w m m' v ▸ ⟨rfl, rfl⟩)), e, fun _ => Put.wrote m g w,
    fun e me e' me' y my y' my' a a' => ?_⟩
  have p : (e.1, y.2.1) ∈ pubs z.2 := mem_pubs.2 ⟨y, my, a, rfl⟩
  have p' : (e'.1, y'.2.1) ∈ pubs z.2 := mem_pubs.2 ⟨y', my', a', rfl⟩
  exact ⟨m.of_name g w me me' p p', fun v => m.of_no hG g w me me' p p' (by rw [v])⟩
theorem made_inj {w : World G} {I I'} (c : I ∈ w.committed.map (·.1)) (c' : I' ∈ w.committed.map (·.1)) (u : I.1 matches .keygen _) (u' : I'.1 matches .keygen _)
    (e : made w ((w.committed.map (·.1)).idxOf I) = made w ((w.committed.map (·.1)).idxOf I')) :
    (w.committed.map (·.1)).idxOf I = (w.committed.map (·.1)).idxOf I' := by
  have up {I n} (c : I ∈ w.committed.map (·.1)) (u : I.1 matches .keygen _) (l : (w.committed.map (·.1)).idxOf I < n) :
      made w ((w.committed.map (·.1)).idxOf I) < made w n := by
    have lt : (w.committed.map (·.1)).idxOf I < w.committed.length := by simpa using List.idxOf_lt_length_of_mem c
    have q : w.committed[(w.committed.map (·.1)).idxOf I].1 = I := by
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem c); rwa [List.getElem_map] at this
    refine lt_of_lt_of_le ?_ ((List.take_prefix_take_left l).sublist.countP_le)
    rw [List.take_succ_eq_append_getElem lt, List.countP_append, List.countP_singleton, q]
    split_ifs with v
    exacts [Nat.lt_succ_self _, (v (by revert u; cases I.1 <;> simp)).elim]
  rcases Nat.lt_trichotomy ((w.committed.map (·.1)).idxOf I) ((w.committed.map (·.1)).idxOf I') with l | l | l
  exacts [((up c u l).ne e).elim, l, ((up c' u' l).ne e.symm).elim]
theorem one_key (hG : G.Ok) (w : WireFacts o h z) (g : Good k o h d z) (m : Sharp h d z f) {y y'} (a : y ∈ pubs z.2) (a' : y' ∈ pubs z.2)
    (v : y.2.keyNo = y'.2.keyNo) : y.2.rho = y'.2.rho ∧ y.2.t = y'.2.t := by
  have top {e key} (me : e ∈ d.disk) (og : e.2.origin = []) (p : (e.1, key) ∈ pubs z.2) : ∃ I ∈ z.2.1.committed.map (·.1), (I.1 matches .keygen _) ∧
      key.runNo = (z.2.1.committed.map (·.1)).idxOf I ∧ key.keyNo = made z.2.1 key.runNo := by
    obtain ⟨_, D, _, -, b, c, ec⟩ := m.put e me
    obtain rfl := pub_one g w p ec.pub
    obtain ⟨I, hI, u, sl⟩ := ec.seals
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hI
    refine ⟨_, u, ?_⟩
    unfold Made at c
    rcases D with ⟨t, past⟩
    cases t with
    | keygen => exact ⟨rfl, sl.1, sl.2.1.trans (congrArg _ sl.1.symm)⟩
    | batch => exact c.elim
    | reshare =>
      obtain ⟨-, -, ⟨x, mx, x₁, -⟩, -⟩ := c
      obtain ⟨-, e₀, m₀, -, n₀⟩ := m.entry mx
      obtain ⟨_, -, r⟩ := (g.filed e₀ m₀).name
      have := r.length; rw [n₀, x₁, og] at this; cases this
  obtain ⟨e, me, og, key, p, b₁, b₂, b₃⟩ := m.root y a; obtain ⟨e', me', og', key', p', c₁, c₂, c₃⟩ := m.root y' a'
  obtain ⟨I, u₁, u₂, u₃, u₄⟩ := top me og p; obtain ⟨I', v₁, v₂, v₃, v₄⟩ := top me' og' p'
  have := made_inj u₁ v₁ u₂ v₂ (by rw [← u₃, ← v₃, ← u₄, ← v₄, b₁, c₁, v])
  obtain rfl := m.of_name g w me me' p p' (m.of_no hG g w me me' p p' (u₃.trans (this.trans v₃.symm)))
  exact ⟨b₂.symm.trans c₂, b₃.symm.trans c₃⟩

theorem counts : Counts := fun G d s j ⟨entry, _, u⟩ => by
  refine card_le_card_of_injOn (entry · j) (fun x m => ?_) fun x m y m' e => ?_
  all_goals simp only [coe_filter, List.mem_toFinset, List.mem_map, Set.mem_setOf_eq] at *
  · obtain ⟨⟨a, ma, rfl⟩, hj⟩ := m
    obtain ⟨g, v, -⟩ := (u a ma j hj).1
    exact ⟨by simpa using (List.getElem?_eq_some_iff.1 v).1, by rw [v]; rfl⟩
  · obtain ⟨⟨a, ma, rfl⟩, hj⟩ := m; obtain ⟨⟨b, mb, rfl⟩, hb⟩ := m'
    exact (u b mb j hb).2 a ma hj e
theorem counted : Counted := fun G k ok => (joined linked MoulinMajority.security.2.2.1 G k _ _ _ ok small_unit).1 <|
  ends_sharp ok fun _ _ _ _ _ w L => (wp_pure _).2 ⟨rfl, [], rfl, fun n g _ m t => (event_true t (own_approvals w L n g m)).elim⟩
theorem named : Named := fun G k ok => (joined linked MoulinMajority.security.2.2.1 G k _ _ _ ok small_unit).1 <|
  ends_sharp ok fun _ _ _ _ _ w _ => (wp_pure _).2 ⟨rfl, [], rfl, fun _ g _ m t => (event_true t (true_names ok.1 w g m)).elim⟩
theorem oneKey : OneKey := fun G k ok => (joined linked MoulinMajority.security.2.2.1 G k _ _ _ ok small_unit).1 <|
  ends_sharp ok fun _ _ _ _ _ w _ => (wp_pure _).2 ⟨rfl, [], rfl, fun _ g _ m t => by
    obtain ⟨y, a, y', a', ⟨v, u⟩ | ⟨v, u⟩⟩ := event_true t
    · exact (u (one_key ok.1 w g m (List.mem_map_of_mem a) (List.mem_map_of_mem a') v)).elim
    have p : (y.1, y.2.1) ∈ pubs _ := List.mem_map_of_mem a
    have p' : (y'.1, y'.2.1) ∈ pubs _ := List.mem_map_of_mem a'
    obtain ⟨e, me, e₁, -⟩ := g.of_pub p; obtain ⟨e', me', e₂, -⟩ := g.of_pub p'
    rw [← show e.1 = y.1 from e₁] at p; rw [← show e'.1 = y'.1 from e₂] at p'
    exact (u (m.of_name g w me me' p p' (m.of_no ok.1 g w me me' p p' v))).elim⟩
theorem namesFire : NamesFire := fun G d s e me y my a => ⟨fun e' me' y' my' a' u t => by have := t.2.2.2 e me e' me' y my y' my' a a'; tauto, fun u t => by
  obtain ⟨b, key, b₁, b₂, ⟨v, b₃⟩, b₄, -⟩ := t.2.2.1 e me
  obtain rfl := List.inj_on_of_nodup_map t.1 my b₃ a
  exact u b b₁ b₂ b₄.symm⟩
theorem descends : Descends := fun G k a ok => (joined linked MoulinMajority.security.2.2.1 G k _ _ _ ok small_trust).2 (ends_sharp ok fun o h d z a w _ => by
  simp only [wp_bind, wp_certified, wp_holding, wp_keyHash, wp_pure, saw_saw]
  refine ⟨trivial, _, rfl, fun n g f m t => ⟨trivial, ?_⟩⟩
  obtain ⟨t, y, e, v, u⟩ := event_true t
  obtain ⟨t, og, ke⟩ := of_decide_eq_true t
  obtain ⟨k1, k2⟩ := key_inj n (by simp [Hosts.saw]) (by simp [Hosts.saw]) ke
  obtain ⟨x, mx, x1, x2, x3⟩ := g.of_pub (mem_pubs.2 ⟨y, List.mem_of_getElem? e, rfl, rfl⟩ : (y.1, y.2.1) ∈ _)
  obtain rfl := g.seat w mx v x1
  refine g.certified w ok.1 n List.mem_cons_self (of_decide_eq_true t) e (x2.symm.trans k1.symm) (congrArg _ (x3.symm.trans k2.symm)) fun j _ q => u ?_
  obtain ⟨b, key, c⟩ := Put.wrote m g w q.1
  obtain ⟨_, -, r⟩ := (g.filed _ v).name
  obtain rfl : b.party = j := c.2.1
  have c' := c.2.2.2.2.2.2.2.2
  rcases et : b.transcript.task with ρ | _ | ⟨S, old, ρ⟩ <;> rw [et] at c'
  · have := r.length; rw [← og, show a.2.2.1.origin = [] from c'] at this; cases this
  · exact c'.elim
  obtain ⟨⟨e₀, m₀, n₀, _, s₀⟩, -⟩ := c'
  obtain rfl := m.of_name g w m₀ v (mem_pubs.2 ⟨_, s₀, rfl, rfl⟩) (mem_pubs.2 ⟨y, List.mem_of_getElem? e, rfl, rfl⟩) (n₀.trans og)
  exact ⟨b, key, S, ρ, q.1, c, et⟩) a
end MoulinMajority.WithoutKeyFile.Approvals.Exact
