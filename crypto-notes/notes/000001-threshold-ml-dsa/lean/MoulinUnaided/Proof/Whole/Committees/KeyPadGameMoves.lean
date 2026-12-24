import MoulinUnaided.Proof.Whole.Committees.KeyPadGameAdds
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {β : Type} {H : Bytes → Out} {g : Ghost B.sight} {K : Kem} {f : Prf G T}
  {sk pk : Host N → Bytes} {tab : Slot N → Bytes} {sh : Shifts G T} {w w' : Ground B N} {u : Notes N T}

variable (g sh w) in
def Matched : Prop := ∀ k e, (k, e) ∈ w.2.1.sent → e.name = .inl .one → ∀ t r, g.root w.1 e.d = some (t, r) →
  sh k r e.i e.j = B.sight.sealed w.1.2 e.d e.i e.j
def Later (e : Heard G T) : Prop := e.name ≠ .inl .one
theorem Matched.old (hI : Inv g true u w.1 w.2.1 w.2.2) (hF : Matched g sh w) (h : Rise g w.1 w'.1) {k e} (he : (k, e) ∈ w.2.1.sent)
    (hn : e.name = .inl .one) {t r} (hr : g.root w'.1 e.d = some (t, r)) :
    sh k r e.i e.j = B.sight.sealed w'.1.2 e.d e.i e.j ∧ ∃ c, g.Is w.1 c e.i t r := by
  obtain ⟨c, t', r', hc, hr', -, hl, -⟩ := hI.sent k e he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((h.root _ _ hr').symm.trans hr))
  exact ⟨(hF k e he hn _ _ hr').trans (h.sealed _ _ _ _ (hn ▸ hl)).symm, c, hc⟩
theorem Matched.rise (hI : Inv g true u w.1 w.2.1 w.2.2) (hF : Matched g sh w) (h : Rising g Later w w') : Matched g sh w' :=
  fun _ _ he hn _ _ hr => (hF.old hI h.1 ((h.2.new _ he).resolve_right fun h' => h' hn) hn hr).1
abbrev Duo (sh : Shifts G T) (K : Kem) (sk : Host N → Bytes) (f : Prf G T) (tab : Slot N → Bytes) (H : Bytes → Out) (g : Ghost B.sight)
    (p : Lay B N β) (w : Ground B N) : Prop :=
  Both H (server K f sk tab true) (server K f sk tab false) (fun w => g.lost w.1.2) p p (shifted sh w) w
    fun _ t t' => ∃ sh', t = shifted sh' t' ∧ Matched g sh' t'
theorem Two.duo {p : Lay B N β} (hI : Inv g true u w.1 w.2.1 w.2.2) (hF : Matched g sh w)
    (h : Two sh K sk f tab H g p w fun _ w' => Rising g Later w w') : Duo sh K sk f tab H g p w :=
  Both.mono h fun _ _ _ _ e => ⟨sh, e.1, hF.rise hI e.2⟩
variable (hL : Lawful' H g)
include hL
theorem two_goes {x a e v} (hg : g.Good w.1) (ha : g.Aims w.1 x (some a)) (hs : ∀ r label, a.step ≠ .first r label) :
    Two sh K sk f tab H g (do let (r, done) ← Coin.call (Low.go x v); adds K true tab x a e u r done) w
      fun _ w' => Rising g Later w w' := by
  refine Two.bind hL (two_go hL x v _ hg ha) fun ⟨r, done⟩ w1 _ h1 => ?_
  have no (d y) (hd : done = .echo (.inl .one) d y) : False := by
    obtain ⟨b, hb, -, _, -, -, -, h, -⟩ := h1.2.echo _ _ _ hd
    obtain ⟨r, label, h⟩ := h rfl
    exact hs r label (Option.some.inj hb ▸ h)
  exact (two_adds (P := Later) hL x a e u r done (fun n d y hd _ hn => no d y (by rw [hd]; cases hn; rfl))
    fun d y hd => (no d y hd).elim).mono fun _ _ h => Rising.trans _ _ _ (rising_net h1.2.toGrows.rise h1.1) h
theorem two_test {x a e n d y rid} (hI : Inv g true u w.1 w.2.1 w.2.2) (hF : Matched g sh w) (ha : g.Aims w.1 x (some a))
    (hA : g.Aimed w.1 a) (hs : a.step = .test n d y) (hr : u.rid a.run = some rid) :
    Two sh K sk f tab H g (moves K true pk tab x a e u) w fun _ w' => Rising g Later w w' := by
  have no {y : Svc N T} (h : ∀ n e, y ≠ .eval n (.echo e)) : ∀ n e, y = .eval n (.echo e) → Later e := fun n e h' => (h n e h').elim
  have his : g.Is w.1 a.run a.seat a.task rid := ⟨hA.born (by rw [hs]; exact nofun), hI.rid ▸ hr⟩
  have hroot := (hA.test n d y hs rid his.2).1
  simp only [moves, hs, hr]
  refine Two.bind hL (Two.allM (P := Later) hL (Q := fun i t => ∀ k,
    w.2.1.key (u.key (.inl rid) a.seat i) = .inr k → (k, (⟨n, i, a.seat, d, y i⟩ : Heard G T)) ∈ t.2.1.sent)
    (fun _ _ _ h ht k hk => ht.2.old _ (h k hk)) (fun i t ht => ?_) _) fun ok w1 _ h1 => ?_
  · refine (two_svc (y := .test ..) trivial (no fun _ _ e => nomatch e)).mono fun b t' h => ⟨h.1, fun hb k hk => h.1.2.old _ ?_⟩
    obtain ⟨-, ⟨-, e, -⟩ | ⟨e, -⟩⟩ := h.2
    · rw [hb] at e; cases e
    · exact by_contra fun hk' => e ⟨le_rfl, k, ht.2.keys _ _ hk, hk'⟩
  by_cases hok : ok = true
  swap
  · rw [if_pos hok]; exact .pure h1.1.rising
  have rest (w2 : Ground B N) (h2 : Same Later w1 w2) : Two sh K sk f tab H g (do
      let v ← family fun i => if n = .inl .one ∧ a.seat ∈ a.task.new ∧ i ∈ (a.task.old \ G.C).erase a.seat then do
        pure (e.seals i - (← svc (.eval (u.key (.inl rid) a.seat i) (.encryption rid i a.seat))) - (← Coin.call (Low.sealed d i a.seat)))
        else pure (e.opened n a.task a.seat i)
      let (r, done) ← Coin.call (Low.go x (∑ i, v i)); adds K true tab x a e u r done) w2 fun _ w' => Rising g Later w w' := by
    have h2' := Same.trans _ _ _ h1.1 h2
    refine Two.bind hL (Two.loop (P := Later) hL fun i t ht => ?_) fun v w3 _ h3 => ?_
    · split_ifs with hc
      · obtain ⟨rfl, -, hi⟩ := hc
        have hi' := mem_erase.1 hi
        have hi'' := mem_sdiff.1 hi'.2
        obtain ⟨k, hk, -⟩ := hI.named _ _ _ _ his i (mem_erase.2 ⟨hi'.1, mem_sdiff.2 ⟨mem_union_left _ hi''.1, hi''.2⟩⟩)
        have h4 := Same.trans _ _ _ h2' ht
        have hm := h1.2 hok i ((mem_sort _).2 (mem_erase.2 ⟨hi'.1, mem_union_left _ hi''.1⟩)) k hk
        refine two_open hL _ (h4.2.keys _ _ hk) ?_
        rw [h4.1]
        exact hF k _ ((h1.1.2.new _ hm).resolve_right fun h => h rfl) rfl _ _ hroot
      · exact .pure (.refl _)
    · have h4 := Same.trans _ _ _ h2' h3
      exact (two_goes hL (h4.1 ▸ hI.good) (h4.1 ▸ ha) (by rw [hs]; exact fun _ _ => nofun)).mono
        fun _ _ h => Rising.trans _ _ _ h4.rising h
  have logs (i t) : Two sh K sk f tab H g (if i ∈ (senders a.task n).erase a.seat \ G.C then do
      if ¬ (← Coin.call (Low.logged i n d (y i))) then svc .lose else pure () else pure ()) t fun _ u => Same Later t u := by
    split_ifs
    · refine Two.bind hL (two_call (y := .logged ..) trivial ((on_logged _ _ _ _ t).mono fun _ _ h => .inr h.1))
        fun b t' _ h => ?_
      subst h
      split_ifs
      · exact .pure (.refl _)
      · exact two_svc' trivial (no fun _ _ e => nomatch e)
    · exact .pure (.refl _)
  rw [if_neg (not_not.2 hok), if_pos trivial]
  split_ifs
  · exact Two.bind hL (Two.loop (P := Later) hL fun i t _ => logs i t) fun _ w2 _ h2 =>
      Two.bind hL (Two.pairs (P := Later) hL fun _ _ _ => two_svc' trivial (no fun _ _ e => nomatch e))
        fun _ w3 _ h3 => rest w3 (Same.trans _ _ _ h2 h3)
  · exact Two.bind hL (Two.loop (P := Later) hL fun i t _ => logs i t) fun _ w2 _ h2 => rest w2 h2
theorem duo_first {x a e rid label} (hI : Inv g true u w.1 w.2.1 w.2.2) (hF : Matched g sh w) (ha : g.Aims w.1 x (some a))
    (hA : g.Aimed w.1 a) (hs : a.step = .first rid label) : Duo sh K sk f tab H g (moves K true pk tab x a e u) w := by
  have hb := hA.born (by rw [hs]; exact nofun)
  simp only [moves, hs]
  split_ifs
  swap
  · exact Both.pure ⟨sh, rfl, hF⟩
  refine Both.bind (stays hL false) (two_go (sh := sh) hL x 0 _ hI.good ha) fun ⟨r, done⟩ t w1 _ ⟨ht, h1, hW⟩ => ?_
  subst ht
  have h01 : Rising g Later w w1 := rising_net hW.toGrows.rise h1
  cases done with
  | echo n d y => ?_
  | _ => exact Both.pure ⟨sh, rfl, hF.rise hI h01⟩
  obtain ⟨rfl, -, hrid, hnew⟩ := hW.first a rfl rid label hs n d y rfl
  obtain ⟨b, hb', -, r', hr', hroot, hl, -⟩ := hW.echo _ _ _ rfl
  obtain rfl := Option.some.inj hb'
  obtain rfl : r' = rid := Option.some.inj ((Option.mem_def.1 hr').symm.trans hrid)
  have fresh : u.rings (.inl r', a.seat) = none := Option.not_isSome_iff_eq_none.1 fun h => by
    obtain ⟨c, t, hc⟩ := (hI.ring _ _).1 h
    exact (hnew c _ t hc.1 hc.2).1 rfl
  let sh' : Shifts G T := fun k r i j => if r = r' ∧ i = a.seat then B.sight.sealed w1.1.2 d i j else sh k r i j
  have e1 : shifted sh w1 = shifted sh' w1 := by
    refine congrArg (fun F => (w1.1, w1.2.1, F)) (shift_congr fun k r i j h => (if_neg ?_).symm)
    rintro ⟨rfl, rfl⟩
    have := hI.seals k _ _ j (h1 ▸ h)
    rw [fresh] at this; cases this
  let P : Heard G T → Prop := fun e => e.name = .inl .one → e.i = a.seat ∧ e.d = d
  rw [e1]
  refine Both.mono (P := fun _ t t' => t = shifted sh' t' ∧ Rising g P w1 t') ?_ fun _ t w' _ ⟨ht, h⟩ => ⟨sh', ht, ?_⟩
  · refine Two.bind hL (Two.family (P := P) hL (Q := fun i n t => i ∉ G.C → Keyed a.task a.seat i → ∃ k, t.2.1.key n = .inr k)
      (fun _ _ _ _ h ht hi hk => (h hi hk).imp fun _ => ht.2.keys _ _) fun i t ht => ?_) fun ring w2 _ h2 => ?_
    · have ho := (hI.own _ _ _ hb).2.2.2.1 i
      split
      · next s hs =>
        refine (two_svc (y := .pair ..) trivial fun _ _ e => nomatch e).mono fun n t' h => ⟨h.1, fun _ hk => ?_⟩
        rw [if_pos hk] at hs
        obtain ⟨hr, hj⟩ := hI.bound _ _ _ hs
        obtain ⟨b, hj⟩ := Option.isSome_iff_exists.1 hj
        have up (j c) (h : u.host j = some c) : t.2.1.host j = some c := ht.2.host _ _ (by rw [h1, ← hI.host]; exact h)
        have e := h.2.1.2 (up _ _ hr) (by rw [up _ _ hj]; rfl)
        rw [show n = _ from congrArg Prod.fst e, show t'.2.1 = _ from congrArg Prod.snd e]
        exact ⟨_, key_add _ _ _⟩
      · next own e =>
        have no : i ∉ G.C → Keyed a.task a.seat i → False := fun h h' => by
          obtain ⟨s, hs, -⟩ := ho h h'; rw [if_pos h', hs] at e; cases e
        split_ifs
        · exact (two_svc' (y := .pairC ..) trivial fun _ _ e => nomatch e).mono fun _ _ h => ⟨h, fun h h' => (no h h').elim⟩
        · exact .pure ⟨.refl _, fun h h' => (no h h').elim⟩
      · next e => exact .pure ⟨.refl _, fun h h' => by obtain ⟨s, hs, -⟩ := ho h h'; rw [if_pos h', hs] at e; cases e⟩
    refine (two_adds (P := P) hL x a e _ r _ (fun n d y hd _ _ => by cases hd; exact ⟨rfl, rfl⟩)
      fun d' y' hd rid hrid' => ?_).mono fun _ _ h => Rising.trans _ _ _ h2.1.rising h
    cases hd
    obtain rfl : r' = rid := by simpa using hrid'
    refine ⟨h2.1.1 ▸ hl, fun i hi => ?_⟩
    have hi' := mem_erase.1 hi
    have hi'' := mem_sdiff.1 hi'.2
    obtain ⟨k, hk⟩ := h2.2 i hi''.2 ⟨hi'.1, mem_union_right _ hi''.1, .inl hi''.1⟩
    refine ⟨k, ?_, by rw [h2.1.1]; exact if_pos ⟨rfl, rfl⟩⟩
    simpa [Notes.key, Notes.keep, fresh] using hk
  · intro k e he hn t r hr
    obtain he | he := h.2.new _ he
    · obtain ⟨h3, c, hc⟩ := hF.old (w' := w') hI (Rising.trans _ _ _ (P := P) (rising_net hW.toGrows.rise h1) h).1 (h1 ▸ he) hn hr
      refine (if_neg ?_).trans h3
      rintro ⟨rfl, e'⟩
      exact (hnew c _ t hc.1 hc.2).1 e'
    · obtain ⟨e1, e2⟩ := he hn
      rw [e2] at hr ⊢
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((h.1.root _ _ hroot).symm.trans hr))
      rw [e1]
      exact (if_pos ⟨rfl, rfl⟩).trans (h.1.sealed _ _ _ _ hl).symm
theorem duo_moves {x a e} (hI : Inv g true u w.1 w.2.1 w.2.2) (hF : Matched g sh w) (ha : g.Aims w.1 x (some a))
    (hA : g.Aimed w.1 a) : Duo sh K sk f tab H g (moves K true pk tab x a e u) w := by
  cases hs : a.step with
  | first rid label => exact duo_first hL hI hF ha hA hs
  | test n d y =>
    cases hr : u.rid a.run with
    | some rid => exact (two_test hL hI hF ha hA hs hr).duo hI hF
    | none => simp only [moves, hs, hr]; exact Both.pure ⟨sh, rfl, hF⟩
  | start =>
    simp only [moves, hs]
    split_ifs
    · exact (two_goes hL hI.good ha (by rw [hs]; exact fun _ _ => nofun)).duo hI hF
    · exact Both.pure ⟨sh, rfl, hF⟩
  | other =>
    simp only [moves, hs]
    exact (two_goes hL hI.good ha (by rw [hs]; exact fun _ _ => nofun)).duo hI hF
end MoulinUnaided.Whole.Pairwise.OnHosts
