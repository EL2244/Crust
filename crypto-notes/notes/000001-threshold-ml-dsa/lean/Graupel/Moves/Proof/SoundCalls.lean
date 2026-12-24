import Graupel.Moves.Proof.SoundRead
/-! # Calls that leave the stores' keys alone -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-- A new entry. -/
theorem Base.begin (b : Base C w) {y : Entry L kem.CT} (free : w.g s r = none) (began : Began C w s r y) (cap : ∀ k, y.cap k = none)
    (new : ∀ s' r', ∀ y' ∈ w.g s' r', y'.nonce ≠ y.nonce) : Base C { w with g := w.edit s r (·.or (some y)) } := by
  set w' : World E L kem := { w with g := w.edit s r (·.or (some y)) }
  have up {s' r' z} (m : z ∈ w.g s' r') : z ∈ w'.g s' r' :=
    (edit_ne w (·.or (some y)) fun e => by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2, free] at m; cases m).trans m
  have down {s' r' z} (m : z ∈ w'.g s' r') : z ∈ w.g s' r' ∨ s' = s ∧ r' = r ∧ z = y := by
    by_cases e : (s', r') = (s, r)
    · cases e; exact .inr ⟨rfl, rfl, by simpa [w', free, eq_comm] using m⟩
    · exact .inl ((edit_ne w (·.or (some y)) e).symm.trans m)
  have m : Le w w' := Still.le ⟨⟨List.suffix_refl _, List.Subset.refl _, List.suffix_refl _, List.Subset.refl _, Subset.refl _, fun _ => rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩ fun _ _ z a => ⟨z, up a, .refl z⟩
  refine ⟨b.top, fun e a => (b.marks e a).mono m, fun s' r' z a => ?_, fun s₁ r₁ s₂ r₂ z a z' a' e => ?_,
    fun s₁ r₁ k₁ s₂ r₂ k₂ z a z' a' u c u' c' e => ?_, fun _ _ _ z a => (b.sent _ _ _ z a).imp fun _ u => ⟨up u.1, u.2⟩,
    fun _ _ _ z a => (b.dest _ _ _ z a).imp fun _ u => ⟨up u.1, u.2⟩, fun _ _ _ z a => (b.link _ _ _ z a).imp fun _ u => ⟨up u.1, u.2⟩,
    b.links, fun s' o a => (b.origin s' o a).mono m ⟨_, rfl, fun e => nomatch e.symm.trans a⟩, b.pairs⟩
  · rcases down a with a | ⟨rfl, rfl, rfl⟩; exacts [(b.runs _ _ _ a).mono m, began.mono m]
  · rcases down a with d | ⟨e₁, e₂, e₃⟩ <;> rcases down a' with d' | ⟨f₁, f₂, f₃⟩
    exacts [b.nonces _ _ _ _ _ d _ d' e, (new _ _ _ d (f₃ ▸ e)).elim, (new _ _ _ d' (e₃ ▸ e.symm)).elim, ⟨e₁.trans f₁.symm, e₂.trans f₂.symm⟩]
  · rcases down a with d | ⟨-, -, e₃⟩
    · rcases down a' with d' | ⟨-, -, f₃⟩
      · exact b.caps _ _ _ _ _ _ _ d _ d' _ c _ c' e
      · rw [f₃, cap] at c'; cases c'
    · rw [e₃, cap] at c; cases c
theorem still_of (v : w'.v = w.v) (l : w'.l = w.l) (a : w.tr.hashed ⊆ w'.tr.hashed) (a' : w.tr.strings <:+ w'.tr.strings) : Still w w' :=
  ⟨⟨l ▸ List.suffix_refl _, a, a', v ▸ List.Subset.refl _, v ▸ Subset.refl _, fun _ => v ▸ rfl⟩, v ▸ rfl, v ▸ rfl, v ▸ rfl, v ▸ rfl, v ▸ rfl, v ▸ rfl⟩
theorem still_grown (x : KeyCall L kem.CT) (tr : w'.tr = grown w.tr x) (v : w'.v = w.v) (l : w'.l = w.l) : Still w w' := by
  refine still_of v l ?_ ?_ <;> rw [tr] <;> unfold grown <;> split <;> simp
theorem world_eq (tr : w'.tr = w.tr) (v : w'.v = w.v) (l : w'.l = w.l) (g : w'.g = w.g) : w' = w := by
  cases w; cases w'; cases tr; cases v; cases l; cases g; rfl
theorem Still.with (h : Still w w') (g) : Still w { w' with g := g } :=
  ⟨⟨h.l, h.hashed, h.strings, h.log, h.fallen, h.hk⟩, h.still, h.ring, h.dest, h.link, h.origin, h.inner⟩
theorem Still.entered (h : Still w w') {f} (g : w'.g = w.edit s r f) (le : ∀ y, ∃ y' ∈ f (some y), y.Le y') : Even C s r w w' :=
  h.even' (fun _ _ n => g ▸ edit_ne w _ n) (h.le fun s' r' y a => by
    rw [g]; by_cases e : (s', r') = (s, r)
    · cases e; rw [edit_same, a]; exact le y
    · exact ⟨y, (edit_ne w _ e).trans a, .refl y⟩)
theorem edit_congr (e : w'.g = w.g) (f) : w.edit s r f = w'.edit s r f := by unfold World.edit; rw [e]
theorem not_stray (B : Base C w) {o} {j : Party} (k : Keeps w.v s o) (n : j.val < L.n s.1 ∨ j = s.2) : ¬ w.v.Stray s j := by
  unfold Vault.Stray
  rcases e : w.v.origin s with _ | y
  · exact fun n => n (k.2 e)
  · have := origin_size B e; rcases n with n | rfl <;> simp <;> omega
theorem listed_coins {h b x i string u c} (t : tagOf x = tagOf (.base (.coins i string u c))) (a : InFits C w h b x) :
    string ∈ w.tr.strings := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> cases t; exact a
theorem listed_draw {h b x me string d c} (t : tagOf x = tagOf (.draw me string d c)) (a : InFits C w h b x) : string ∈ w.tr.strings := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> cases t <;> exact a
/-- The key under which number me draws. -/
def coinAt (g : Ring kem) (s : Seat L) (me : Number) : Key := if me.val < 128 then g.held s.2 else g.hk
theorem coin_fits {me : Number} (k : me.val < 128 → ∃ o, Keeps w.v s o) :
    ∃ h, w.v.label s (coinOf s me) = some h ∧ KeyFits w (coinAt (w.v.ring s) s me) h ∧ h.ends = (s, s) := by
  unfold coinOf coinAt; split
  · obtain ⟨o, k⟩ := k ‹_›; exact ⟨.coin s o, by simp [Vault.label, k.1], ⟨k, rfl⟩, rfl⟩
  · exact ⟨.hk s, rfl, rfl, rfl⟩
/-- The mark and the value of the key that a reference names. -/
def under : Ref → Under CT | .held j => .held j | .made r k => .made r k
def keyAt (g : Ring kem) : Ref → Key | .held j => g.held j | .made r k => g.made r k
theorem shut_eq (v : Vault L kem) (ref : Ref) : v.shut s ref = (v.label s (under ref)).filter v.Hidden := by cases ref <;> rfl
theorem link_fits (B : Base C w) {k h} (a : w.v.link s r k = some h) : KeyFits w ((w.v.ring s).made r k) h := by
  obtain ⟨y, -, z, -, got, rfl, -⟩ := B.link s r k h a
  revert a; unfold named; split <;> exact fun a => ⟨s, r, k, a, rfl⟩
/-- The key of a participant toward another one. -/
theorem slot_fits (B : Base C w) {rid k} {o : Role L} {z} (a : At w rid o.me s r z) (e : z.o = o) (p : (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me) :
    under (o.ref r k) = (slot r o.me k : Under kem.CT) ∧ (∀ j, o.ref r k = .held j → ¬ w.v.Stray s j) ∧
      ∀ h, w.v.label s (slot r o.me k) = some h → KeyFits w (keyAt (w.v.ring s) (o.ref r k)) h ∧ Toward w h rid o.me k := by
  subst e
  have R := B.runs s r z a.1
  have keeps (l) := (R.keeps l).imp fun _ u => u.1
  rw [ref_slot R.part p.1 p.2]
  refine ⟨by unfold slot; split <;> rfl, ?_, fun h l => ⟨?_, s, r, z, a, l, keeps⟩⟩
  · split
    · rename_i c; rintro _ ⟨⟩
      obtain ⟨o, u⟩ := keeps c.1
      have : s.1 = z.o.q.old := by rw [R.seat]; simp [Request.seat, c.1]
      exact not_stray B u (.inl (this ▸ R.admits.1 _ (p.1.resolve_right fun n => by have := n.1; omega).2))
    · nofun
  · revert l; unfold slot; split
    · rename_i c; intro l
      obtain ⟨o, u⟩ := keeps c.1
      have n : k.party ≠ s.2 := fun e => p.2 (by rw [← old_party c.1, ← old_party c.2, e, R.seat]; rfl)
      obtain rfl : .pair s.1 o (min s.2 k.party) (max s.2 k.party) = h := by simpa [Vault.label, n, ← u.1] using l
      exact ⟨s.2, k.party, n.symm, rfl, rfl, u, rfl⟩
    · exact link_fits B
theorem either {h rid me k} (a : Toward w h rid me k) :
    Toward w h rid (min me k) (max me k) ∨ Toward w h rid (max me k) (min me k) := by
  rcases le_total me k with l | l
  · exact .inl (by rwa [min_eq_left l, max_eq_right l])
  · exact .inr (by rwa [min_eq_right l, max_eq_left l])
variable {q : Request L} {ek : Seat L → kem.EK} {b : Bool}
/-- The state on which the store starts, after the warnings. -/
def ready (b : Bool) (w : World E L kem) (s : Seat L) (ek : Seat L → kem.EK) (x : KeyCall L kem.CT) : World E L kem :=
  { joins b w x with l := warned (joins b w x).l (joins b w x).v (.key s ek x) ++ (joins b w x).l }
/-- A call that makes one read. It is not passed on, or the read starts from ready and the marks follow it. -/
theorem one_read {x : KeyCall L kem.CT} {y} (h : serves C s r q ek b (.key x) w y w') {u k z} {f : PrfIn.Ans z → x.Ans}
    (e : store C.F s.2 x (w.v.ring s) = (fun a => (f a, w.v.ring s)) <$> call (Need.prf u k z))
    (after : ∀ v' g, (joins b w x).v.after v' s g x = { v' with ring := update v'.ring s g }) (last : ∀ g, closing s g x = []) :
    (¬ w'.tr.Alive C.F C.handle ∧ w'.v = w.v ∧ w'.l = w.l) ∨ w'.tr.Alive C.F C.handle ∧ ∃ a t, needs C s ek (.prf u k z) (ready b w s ek x) a t ∧
      y = f a ∧ w'.tr = t.tr ∧ w'.v = t.v ∧ w'.l = noted C.F (joins b w x).v t.v (.key s ek x) y ++ t.l := by
  obtain ⟨tr, -, d⟩ := h
  have ring : (joins b w x).v.ring = w.v.ring := by unfold joins; split <;> rfl
  have tr' : (joins b w x).tr = grown w.tr x := by unfold joins; split <;> rfl
  rw [tr]; split at d
  · refine .inr ⟨‹_›, ?_⟩
    obtain ⟨g, t, ⟨a, R, p⟩, v, l⟩ := key_spec d (P := fun p t => ∃ a, needs C s ek (.prf u k z) (ready b w s ek x) a t ∧ p = (f a, w.v.ring s))
      (by rw [ring, e]; exact fun a t R => ⟨a, R, rfl⟩)
    cases p
    have v : w'.v = t.v := by
      rw [v, after, ← ring, show (joins b w x).v.ring = t.v.ring from (read_adds R).1.ring.symm, update_eq_self]
    exact ⟨a, t, R, rfl, ((read_adds R).2.1.trans tr').symm, v, by rw [l, last, v, List.append_nil]⟩
  · exact .inl ⟨‹_›, d⟩
variable (i : Inv C w) (hs : s ∉ w.v.fallen)
include i
theorem Inv.same (v : w'.v.log = w.v.log) (l : w'.l = w.l) (base : Fine C w' → Base C w') : Inv C w' :=
  ⟨by rw [v, l]; exact i.log, l ▸ i.clean, base⟩
theorem Inv.dead (n : ¬ w'.tr.Alive C.F C.handle) (v : w'.v = w.v) (l : w'.l = w.l) : Inv C w' := i.same (v ▸ rfl) l fun f => (n f.1).elim
theorem Inv.fits (f : Fine C w) {h k x b} (m : .used h k x b ∈ w.v.log) : InFits C w h b x := ((i.base f).marks _ ((i.log _).1 m)).2
theorem Inv.quiet (m : Quiet w w') (v : w'.v.log = w.v.log) (l : w'.l = w.l) : Inv C w' :=
  i.same v l fun f => (i.base (f.anti m.toGrows)).quiet m fun _ a => .inl (l ▸ a)
theorem Inv.edit (m : Still w w') (v : w'.v.log = w.v.log) (l : w'.l = w.l) {f : Entry L kem.CT → Entry L kem.CT}
    (g : w'.g = w.edit s r (Option.map f)) (le : ∀ y, Entry.Le y (f y) ∧ (f y).cap = y.cap)
    (began : Fine C w' → ∀ y ∈ w.g s r, Began C w' s r (f y)) : Inv C w' :=
  i.same v l fun a => (i.base (a.anti m.toGrows)).edit m g le (began a) fun _ a => .inl (l ▸ a)
theorem Inv.joins (b) (x : KeyCall L kem.CT) : Inv C (joins b w x) := by
  have base (f : Fine C (Sound.joins b w x)) := (i.base (f.anti (joins_soft (C := C) (s := (0, 0)) (r := 0) b w x).2.toGrows)).joins b x
  revert base; unfold Sound.joins; split <;> intro base
  · exact (i.mark (e := .joined _) ⟨nofun, nofun, nofun⟩ fun _ => trivial).same rfl rfl base
  · exact i.same rfl rfl base
/-- The state after the warning on a call that sends no capsule. -/
theorem Inv.ready {x : KeyCall L kem.CT} (a : (grown w.tr x).Alive C.F C.handle) (n : ∀ r m f k t d, x ≠ .send r m f k t d)
    (fit : Fine C w → ¬ Odd (Sound.joins b w x).l (Sound.joins b w x).v s x) :
    Inv C (ready b w s ek x) ∧ Quiet (Sound.joins b w x) (ready b w s ek x) := by
  have tr : (Sound.joins b w x).tr = grown w.tr x := by unfold Sound.joins; split <;> rfl
  have e : warned (Sound.joins b w x).l (Sound.joins b w x).v (.key s ek x) =
      if Odd (Sound.joins b w x).l (Sound.joins b w x).v s x then [.odd] else [] := by
    cases x <;> first | rfl | exact (n _ _ _ _ _ _ rfl).elim
  unfold Sound.ready; rw [e]
  refine ⟨(i.joins b x).odd (tr ▸ a) fun f => fit (f.anti (joins_soft (C := C) (s := s) (r := 0) b w x).2.toGrows), ?_⟩
  split; exacts [.mark .., .refl _]
/-- An input of the hash that names no run and no view. -/
theorem call_hash {x y} (h : serves C s r q ek b (.hash x) w y w') (n : (∀ a u, x ≠ .inr (.run a u)) ∧ ∀ a u, x ≠ .inr (.view a u)) :
    y = C.F.hash x ∧ Inv C w' ∧ Quiet w w' ∧ x ∈ w'.tr.hashed := by
  obtain ⟨rfl, rfl⟩ := h
  have m : Quiet w (hashed C s r w x) := ⟨still_of rfl rfl (List.subset_cons_self ..) (List.suffix_refl _), by
    unfold hashed; dsimp only; split; exacts [(n.1 _ _ rfl).elim, (n.2 _ _ rfl).elim, rfl]⟩
  exact ⟨rfl, i.quiet m rfl rfl, m, List.mem_cons_self⟩
theorem call_run {tid u y} (h : serves C s r q ek b (.hash (.inr (.run tid u))) w y w')
    (pre : Fine C w → ∃ z ∈ w.g s r, z.tid = tid ∧ z.rid = none ∧ z.view = none ∧ u z.o.me = some z.nonce) :
    y = C.F.hash (.inr (.run tid u)) ∧ Inv C w' ∧ Still w w' ∧ Even C s r w w' ∧
      w'.g s r = (w.g s r).map fun z => { z with rid := z.rid.or (some y) } := by
  obtain ⟨rfl, rfl⟩ := h
  have m : Still w (hashed C s r w (.inr (.run tid u))) := still_of rfl rfl (List.subset_cons_self ..) (List.suffix_refl _)
  have le (z : Entry L kem.CT) (d) : z.Le { z with rid := z.rid.or d } :=
    ⟨rfl, rfl, rfl, fun _ _ => id, fun _ a => by simp [Option.mem_def.1 a], fun _ => id, id⟩
  have e := m.even (C := C) rfl fun z => le z _
  refine ⟨rfl, i.edit m rfl rfl rfl (fun z => ⟨le z _, rfl⟩) fun f z a => ?_, m, e.1, edit_same ..⟩
  obtain ⟨z', a', rfl, n, n', me⟩ := pre (f.anti m.toGrows); cases a.symm.trans a'
  have B := ((i.base (f.anti m.toGrows)).runs _ _ _ a).mono e.2
  exact { B with
    rid := fun d c => ⟨u, List.mem_cons_self, by simpa [n, eq_comm] using c, me⟩
    view := fun d c => nomatch n'.symm.trans c }
theorem call_view {rid x y} (h : serves C s r q ek b (.hash (.inr (.view rid x))) w y w') (pre : Fine C w → ∃ z ∈ w.g s r, z.rid = some rid) :
    y = C.F.hash (.inr (.view rid x)) ∧ Inv C w' ∧ Still w w' ∧ Even C s r w w' ∧
      w'.g s r = (w.g s r).map fun z => { z with view := z.view.or (some y) } := by
  obtain ⟨rfl, rfl⟩ := h
  have m : Still w (hashed C s r w (.inr (.view rid x))) := still_of rfl rfl (List.subset_cons_self ..) (List.suffix_refl _)
  have le (z : Entry L kem.CT) (d) : z.Le { z with view := z.view.or d } :=
    ⟨rfl, rfl, rfl, fun _ _ => id, fun _ => id, fun _ a => by simp [Option.mem_def.1 a], id⟩
  have e := m.even (C := C) rfl fun z => le z _
  refine ⟨rfl, i.edit m rfl rfl rfl (fun z => ⟨le z _, rfl⟩) fun f z a => ?_, m, e.1, edit_same ..⟩
  obtain ⟨z', a', n⟩ := pre (f.anti m.toGrows); cases a.symm.trans a'
  have B := ((i.base (f.anti m.toGrows)).runs _ _ _ a).mono e.2
  refine { B with view := fun d c => ?_ }
  rcases v : z.view with _ | d'
  · exact ⟨rid, n, x, List.mem_cons_self, by simpa [v, eq_comm] using c⟩
  · exact B.view d (by simpa [v] using c)
/-- The same for a call that reads no stream. -/
theorem Inv.ready' {x : KeyCall L kem.CT} (a : (grown w.tr x).Alive C.F C.handle) (n : ∀ r m f k t d, x ≠ .send r m f k t d)
    (n' : ∀ r m k d p, x ≠ .point r m k d p) (fit : Fine C w → ¬ Odd w.l w.v s x) :
    Inv C (Sound.ready b w s ek x) ∧ Quiet w (Sound.ready b w s ek x) := by
  have e : Sound.joins b w x = { w with tr := grown w.tr x } := by unfold Sound.joins; split; exacts [(n' _ _ _ _ _ rfl).elim, rfl]
  have := i.ready (b := b) (ek := ek) a n (by rw [e]; exact fit)
  exact ⟨this.1, Quiet.trans (e ▸ ⟨still_grown x rfl rfl rfl, rfl⟩) this.2⟩
include hs
/-- A pad or a gate value toward another signer, or coins at the first use of a string or at a later one. -/
theorem call_sign {j x y} (h : serves C s r q ek b (.key (.sign j x)) w y w') (pre : Fine C w → ∃ o, Keeps w.v s o ∧
      ((j ≠ s.2 ∧ j.val < L.n s.1 ∧ ∃ view, Root C w.tr.hashed view s.1 o ∧
        ((∃ m a d, x = .pad (min s.2 j) (max s.2 j) m ⟨view, a, d⟩) ∨ ∃ t, x = .gate (min s.2 j) (max s.2 j) view t)) ∨
      j = s.2 ∧ ∃ string u c, x = .coins s.2 string u c ∧ (u ≠ .coinOpener → Owns w s string))) :
    Inv C w' ∧ Quiet w w' ∧ (Fine C w' → ∀ i string u c, x = .coins i string u c → Owns w' s string) := by
  have g : w'.g = w.g := h.2.1
  rcases one_read h (u := .held j) (k := (w.v.ring s).held j) (z := .base x) (f := id) rfl (fun _ _ => rfl) (fun _ => rfl) with
    ⟨n, v, l⟩ | ⟨a, y', t, R, -, tr, v, l⟩
  · exact ⟨i.dead n v l, ⟨still_grown _ h.1 v l, g⟩, fun f => (n f.1).elim⟩
  have a' := h.1 ▸ a
  obtain ⟨i₀, q₀⟩ := i.ready' (b := b) (ek := ek) a' nofun nofun fun f =>
    let ⟨_, k, c⟩ := pre f; not_stray (i.base f) k (c.imp (·.2.1) (·.1))
  have A := read_adds R; have m := q₀.trans A.1
  obtain rfl : w' = t := world_eq tr v l (g.trans m.g.symm)
  refine ⟨i₀.read a' R nofun fun h₀ b' lab _ f _ => ?_, m, fun f _ _ _ _ e => ?_⟩
  · replace f := f.anti q₀.toGrows; change w.v.label s _ = _ at lab
    obtain ⟨o, k, ⟨n, -, view, root, e⟩ | ⟨rfl, string, u, c, rfl, own⟩⟩ := pre f
    · obtain rfl : Label.pair s.1 o (min s.2 j) (max s.2 j) = h₀ := by simpa [Vault.label, n, k.1] using lab
      refine ⟨⟨s.2, j, n.symm, rfl, rfl, k, rfl⟩, ?_⟩
      rcases e with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨⟨_, _, rfl, root.mono q₀.hashed⟩, ⟨nofun, nofun⟩, trivial⟩
    · obtain rfl : Label.coin s o = h₀ := by simpa [Vault.label, k.1] using lab
      refine ⟨⟨k, rfl⟩, ?_⟩
      by_cases e : u = .coinOpener
      · subst e
        exact ⟨List.mem_cons_self, ⟨fun _ => .inr fun _ _ _ _ t m => (List.nodup_cons.1 a'.2.1).1 (listed_coins t (i.fits f m)), nofun⟩, trivial⟩
      · obtain ⟨o', κ, u', c', k', m⟩ := own e
        obtain rfl := k.1.trans k'.1.symm
        exact ⟨q₀.strings.subset (i.fits f m), ⟨fun _ => .inl ⟨κ, _, _, by rfl, m⟩, nofun⟩, trivial⟩
  · obtain ⟨o, k, ⟨-, -, _, -, ⟨_, _, _, c⟩ | ⟨_, c⟩⟩ | ⟨rfl, string, u, c, rfl, -⟩⟩ := pre (f.anti m.toGrows)
    · cases c.symm.trans e
    · cases c.symm.trans e
    · cases e; exact ⟨o, _, _, _, k.mono m.le, A.2.2.2.2 _ (by simp [Vault.label, k.1]; rfl) ⟨hs, hs⟩ nofun⟩
omit i hs in
theorem store_draw {me string d view} {g : Ring kem} : store C.F s.2 (.draw me string d view) g =
    (fun a => (a, g)) <$> call (Need.prf (coinOf s me) (coinAt g s me) (.draw me string d view)) := by
  by_cases c : me.val < 128
  · rw [show coinOf s me = .held s.2 from if_pos c, show coinAt g s me = g.held s.2 from if_pos c]; simp only [store, c, ↓reduceIte]
  · rw [show coinOf s me = .hk from if_neg c, show coinAt g s me = g.hk from if_neg c]; simp only [store, c, ↓reduceIte]
omit hs in
/-- The blinds or the bytes of a run. -/
theorem call_draw {me string d view y} (h : serves C s r q ek b (.key (.draw me string d view)) w y w') (n : d ≠ .nonce)
    (pre : Fine C w → ∃ z ∈ w.g s r, z.o.me = me ∧ z.o.fresh = string) : Inv C w' ∧ Quiet w w' := by
  have g : w'.g = w.g := h.2.1.trans (by cases d <;> first | rfl | exact (n rfl).elim)
  rcases one_read h (z := .draw ..) (f := id) store_draw (fun _ _ => rfl) (fun _ => rfl) with ⟨n, v, l⟩ | ⟨a, y', t, R, -, tr, v, l⟩
  · exact ⟨i.dead n v l, still_grown _ h.1 v l, g⟩
  have a' := h.1 ▸ a
  obtain ⟨i₀, q₀⟩ := i.ready' (b := b) (ek := ek) a' nofun nofun fun f c => by
    obtain ⟨z, e, rfl, -⟩ := pre f
    obtain ⟨o, k, -⟩ := ((i.base f).runs _ _ _ e).keeps c.1; exact not_stray (i.base f) k (.inr rfl) c.2
  have m := q₀.trans (read_adds R).1
  obtain rfl : w' = t := world_eq tr v (l.trans (by cases d <;> first | rfl | exact (n rfl).elim)) (g.trans m.g.symm)
  refine ⟨i₀.read a' R nofun fun h b' lab _ f _ => ?_, m⟩
  replace f := f.anti q₀.toGrows
  obtain ⟨z, e, rfl, rfl⟩ := pre f
  have B := (i.base f).runs _ _ _ e
  obtain ⟨h₁, κ, l₁, u⟩ := B.own; obtain ⟨h₂, l₂, key, -⟩ := coin_fits fun c => (B.keeps c).imp fun _ => And.left
  cases l₁.symm.trans lab; cases l₂.symm.trans lab
  exact ⟨key.mono q₀.le, q₀.strings.subset (i.fits f u), ⟨fun _ => .inl ⟨κ, _, _, by rfl, u⟩, by cases d <;> first | exact (n rfl).elim | nofun⟩,
    trivial⟩
/-- The nonce, which begins the entry of the run. -/
theorem call_nonce {me string tid y} (h : serves C s r q ek b (.key (.draw me string .nonce tid)) w y w')
    (pre : Fine C w → w.g s r = none ∧ Names C w.tr.hashed tid q ∧ q.Admits ∧ s = q.seat me ∧ (q.Old me ∨ q.New me) ∧
      (me.val < 128 → ∃ o, Keeps w.v s o ∧ Root C w.tr.hashed q.handle s.1 o)) :
    Inv C w' ∧ Still w w' ∧ Even C s r w w' ∧ (Fine C w' → w'.g s r = some ⟨⟨q, me, string⟩, tid, y, fun _ => none, none, none, false⟩ ∧
      ∀ k, Unsent w' s r string k ∧ w'.v.link s r k = none) := by
  have g : w'.g = w.edit s r (·.or (some ⟨⟨q, me, string⟩, tid, y, fun _ => none, none, none, false⟩)) := h.2.1
  have even (m : Still w w') : Even C s r w w' := m.entered g fun y => ⟨y, rfl, .refl y⟩
  rcases one_read h (z := .draw ..) (f := id) store_draw (fun _ _ => rfl) (fun _ => rfl) with ⟨n, v, l⟩ | ⟨a, y', t, R, -, tr, v, l⟩
  · have m := still_grown _ h.1 v l; exact ⟨i.dead n v l, m, even m, fun f => (n f.1).elim⟩
  have a' := h.1 ▸ a
  obtain ⟨i₀, q₀⟩ := i.ready' (b := b) (ek := ek) a' nofun nofun fun f c =>
    let ⟨_, k, _⟩ := (pre f).2.2.2.2.2 c.1; not_stray (i.base f) k (.inr rfl) c.2
  have A := read_adds R
  have new (f : Fine C w) {h k x b} (t : InFits C w h b x → string ∈ w.tr.strings) : .used h k x b ∉ w.v.log :=
    fun m => (List.nodup_cons.1 a'.2.1).1 (t (i.fits f m))
  have coin (f) := coin_fits fun c => ((pre f).2.2.2.2.2 c).imp fun _ => And.left
  have i₁ : Inv C (t.mark (.drew y)) := (i₀.read a' R nofun fun h b' lab _ f _ => by
    replace f := f.anti q₀.toGrows
    obtain ⟨h', l', key, -⟩ := coin f; cases l'.symm.trans lab
    exact ⟨key.mono q₀.le, List.mem_cons_self, ⟨fun _ => .inr fun _ _ _ _ t => new f (listed_draw t), fun _ _ _ => new f id⟩, trivial⟩).mark
      ⟨nofun, nofun, nofun⟩ fun _ => trivial
  have m := (q₀.trans A.1).trans (.mark t (.drew y))
  obtain ⟨G, hG⟩ : ∃ G, w'.g = G := ⟨_, rfl⟩
  obtain rfl : w' = { t.mark (.drew y) with g := G } := world_eq tr v l hG
  have g' := g.trans (edit_congr m.g _)
  refine ⟨i₁.same rfl rfl fun f => ?_, m.toStill.with _, even (m.toStill.with _), fun f => ?_⟩
  · have f' : Fine C w := Fine.anti (w' := t.mark _) f m.toGrows
    obtain ⟨free, names, admits, seat, part, keeps⟩ := pre f'
    obtain ⟨h', l', -, ends⟩ := coin f'
    have B := i₁.base f
    obtain rfl : G = _ := g'
    refine B.begin (m.g ▸ free) ⟨names.mono m.hashed, admits, seat, part, fun c => (keeps c).imp fun _ u => ⟨u.1.mono m.le, u.2.mono m.hashed⟩,
      List.mem_cons_self, ⟨h', _, ?_, A.2.2.2.2 _ l' (by rw [Vault.Hidden, ends]; exact ⟨hs, hs⟩) nofun⟩, nofun, nofun, nofun⟩
      (fun _ => rfl) fun s' r' y' u e => ?_
    · rw [← l']; unfold coinOf; split <;> simp [Vault.label, m.origin]
    · refine (f.last (List.suffix_refl _)).1 (.inr (.inr (.inr (.inl ⟨y, rfl, ?_⟩))))
      exact (q₀.trans A.1).l.subset ((show y'.nonce = y from e) ▸ ((i.base f').runs s' r' y' (m.g ▸ u)).drew)
  · have f' : Fine C w := Fine.anti (w' := t.mark _) f m.toGrows
    have free : (t.mark (.drew y)).g s r = none := m.g ▸ (pre f').1
    have B := i₁.base f
    have e := (congrFun₂ g s r).trans (by rw [edit_same, (pre f').1, Option.none_or])
    refine ⟨e, fun k => ⟨⟨fun _ _ _ u => ?_, fun _ _ _ _ _ u => ?_, fun z u => by cases e.symm.trans u; rfl⟩, ?_⟩⟩
    · obtain ⟨_, u, -⟩ := B.marks _ u; cases free.symm.trans u
    · rcases A.2.2.2.1 _ u with u | u | ⟨_, _, -, u⟩
      · exact new f' id u
      · cases u
      · cases u
    · exact Option.eq_none_iff_forall_not_mem.2 fun _ u => let ⟨_, u, _⟩ := B.link _ _ _ _ u; nomatch free.symm.trans u
omit hs in
/-- The read of a tag between two participants. -/
theorem tag_read {o : Role L} {rid name view k sender x a t} (p : (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me)
    (form : x = .tag (o.ref r k) (o.tagIn rid name view k sender) ∨ ∃ t, x = .test (o.ref r k) (o.tagIn rid name view k sender) t)
    (alive : (grown w.tr x).Alive C.F C.handle) (R : needs C s ek (.prf (under (o.ref r k)) (keyAt (w.v.ring s) (o.ref r k))
      (.tag (o.tagIn rid name view k sender))) (ready b w s ek x) a t) (pre : Fine C w → ∃ z, At w rid o.me s r z ∧ z.o = o) :
    Inv C t ∧ Quiet w t := by
  have ⟨i₀, q₀⟩ := i.ready' (s := s) (b := b) (ek := ek) alive (by rcases form with rfl | ⟨_, rfl⟩ <;> nofun)
    (by rcases form with rfl | ⟨_, rfl⟩ <;> nofun) fun f => by
      obtain ⟨z, a, e⟩ := pre f
      have := (slot_fits (i.base f) a e p).2.1
      revert this; rcases form with rfl | ⟨_, rfl⟩ <;> cases o.ref r k <;> first | exact fun u => u _ rfl | exact fun _ => id
  refine ⟨i₀.read (by rcases form with rfl | ⟨_, rfl⟩ <;> exact alive) R nofun fun h b' lab _ f _ => ?_, q₀.trans (read_adds R).1⟩
  replace f := f.anti q₀.toGrows
  obtain ⟨z, a, e⟩ := pre f
  obtain ⟨u, -, fit⟩ := slot_fits (i.base f) a e p
  obtain ⟨key, t⟩ := fit h (by rw [← u, ← lab]; rcases form with rfl | ⟨_, rfl⟩ <;> rfl)
  exact ⟨key.mono q₀.le, either (t.mono q₀.le), ⟨nofun, nofun⟩, trivial⟩
omit hs in
theorem call_tag {o : Role L} {rid name view k y} (h : serves C s r q ek b (.key (.tag (o.ref r k) (o.tagIn rid name view k o.me))) w y w')
    (p : (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me)
    (pre : Fine C w → ∃ z, At w rid o.me s r z ∧ z.o = o ∧ (name = .weights → z.view = some view)) :
    Inv C w' ∧ Still w w' ∧ Even C s r w w' ∧ w'.g s r = (w.g s r).map fun z => { z with dealt := z.dealt || decide (name = .dealt) } := by
  have g : w'.g = w.edit s r (Option.map fun z => { z with dealt := z.dealt || decide (name = .dealt) }) :=
    h.2.1.trans (by cases name <;> simp [entered, Role.tagIn, World.edit])
  have le (z : Entry L kem.CT) (d) : z.Le { z with dealt := z.dealt || d } :=
    ⟨rfl, rfl, rfl, fun _ _ => id, fun _ => id, fun _ => id, fun a => by simp [a]⟩
  have done (m : Still w w') := And.intro m (And.intro (m.even (C := C) g fun z => le z _).1 ((congrFun₂ g s r).trans (edit_same ..)))
  rcases one_read h (u := under (o.ref r k)) (k := keyAt (w.v.ring s) (o.ref r k)) (z := .tag _) (f := id) (by cases o.ref r k <;> rfl)
    (fun _ _ => rfl) (fun _ => rfl) with ⟨n, v, l⟩ | ⟨a, y', t, R, -, tr, v, l⟩
  · exact ⟨i.dead n v l, done (still_grown _ h.1 v l)⟩
  obtain ⟨i₀, m⟩ := tag_read i p (.inl rfl) (h.1 ▸ a) R fun f => (pre f).imp fun _ u => ⟨u.1, u.2.1⟩
  have g' : w'.g = t.edit s r _ := g.trans (edit_congr m.g _)
  have m' := ((Still.refl t).with w'.g).even (C := C) g' fun z => le z _
  have i₁ : Inv C { t with g := w'.g } := i₀.edit ((Still.refl t).with _) rfl rfl g' (fun z => ⟨le z _, rfl⟩) fun f z u =>
    { ((i₀.base f).runs _ _ _ u).mono m'.2 with }
  change _ = ((w.v.shut s _).map _).toList ++ _ at l
  rcases e : w.v.shut s (o.ref r k) with _ | h' <;> rw [e] at l
  · have := world_eq (w := { t with g := w'.g }) tr v l rfl
    exact ⟨this ▸ i₁, done (this ▸ m.toStill.with _)⟩
  · have := world_eq (w := World.mark { t with g := w'.g } (.told h' _)) tr v l rfl
    have m₁ : Still w w' := this ▸ (m.toStill.with _).trans (Quiet.mark ..).toStill
    refine ⟨this ▸ i₁.mark ⟨nofun, nofun, nofun⟩ fun f => ?_, done m₁⟩
    rw [← this] at f ⊢
    have f' := f.anti m₁.toGrows
    obtain ⟨z, c, oz, we⟩ := pre f'
    obtain ⟨u, -, fit⟩ := slot_fits (i.base f') c oz p
    have lab := (Option.filter_eq_some_iff.1 ((shut_eq ..).symm.trans e)).1
    have le' := (done m₁).2.1.le f
    obtain ⟨_, _, _, -, -, keeps⟩ := (fit h' (u ▸ lab)).2
    have keeps (l) := (((i.base f').runs _ _ _ c.1).keeps (oz ▸ l)).imp fun _ => And.left
    exact ⟨k, p.2, rfl, rfl, s, r, { z with dealt := z.dealt || decide (name = .dealt) }, ⟨(done m₁).2.2.trans (by rw [c.1]; rfl), c.2.1, c.2.2⟩, label_mono le' (u ▸ lab) keeps,
      fun l => (keeps l).imp fun _ u => u.mono le', we, fun e => by simp [show name = .dealt from e]⟩
theorem call_test {o : Role L} {rid name view k t y} (h : serves C s r q ek b (.key (.test (o.ref r k) (o.tagIn rid name view k k) t)) w y w')
    (p : (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me) (pre : Fine C w → ∃ z, At w rid o.me s r z ∧ z.o = o ∧ Tied w s r o) :
    Inv C w' ∧ Quiet w w' ∧ (Fine C w' → y = true → o.q.seat k ∉ w'.v.fallen →
      ∃ h, w'.v.label s (slot r o.me k) = some h ∧ Heard w' h rid name view o.me k) := by
  have g : w'.g = w.g := h.2.1
  rcases one_read h (u := under (o.ref r k)) (k := keyAt (w.v.ring s) (o.ref r k)) (z := .tag _) (f := fun a => decide (a = t))
    (by cases o.ref r k <;> rfl) (fun _ _ => rfl) (fun _ => rfl) with ⟨n, v, l⟩ | ⟨a, y', u, R, -, tr, v, l⟩
  · exact ⟨i.dead n v l, ⟨still_grown _ h.1 v l, g⟩, fun f => (n f.1).elim⟩
  obtain ⟨i₀, m⟩ := tag_read i p (.inr ⟨t, rfl⟩) (h.1 ▸ a) R fun f => (pre f).imp fun _ u => ⟨u.1, u.2.1⟩
  have g' := g.trans m.g.symm
  cases y
  · obtain rfl := world_eq tr v l g'; exact ⟨i₀, m, nofun⟩
  change _ = ((w.v.shut s _).map _).toList ++ _ at l
  have main : Inv C w' ∧ Quiet w w' := by
    rcases e : w.v.shut s (o.ref r k) with _ | h' <;> rw [e] at l
    · obtain rfl := world_eq tr v l g'; exact ⟨i₀, m⟩
    · obtain rfl := world_eq (w := u.mark (.passed h' _)) tr v l g'
      exact ⟨i₀.mark ⟨nofun, nofun, nofun⟩ fun _ => trivial, m.trans (.mark ..)⟩
  refine ⟨main.1, main.2, fun f _ up => ?_⟩
  have f' := f.anti main.2.toGrows; have B := i.base f'
  obtain ⟨z, c, rfl, tied⟩ := pre f'
  rw [main.2.still] at up
  obtain ⟨h', lab⟩ : ∃ h', w.v.label s (slot r z.o.me k) = some h' := by
    unfold slot; split
    · exact ⟨_, rfl⟩
    · rename_i n
      refine Option.isSome_iff_exists.1 (tied k ⟨p.2, p.1.symm.imp_right fun u => ⟨u, ?_⟩⟩ up)
      have := u.1; omega
  have hid : w.v.Hidden h' := by rcases ends_slot B c.1 p.1 p.2 lab with e | e <;> rw [Vault.Hidden, e]; exacts [⟨hs, up⟩, ⟨up, hs⟩]
  have shut : w.v.shut s (z.o.ref r k) = some h' := by rw [shut_eq, (slot_fits B c rfl p).1, lab]; simp [hid]
  obtain ⟨k', -, lo, hi, heard⟩ := (main.1.base f).marks _ (told_of_passed f.2.1 (h := h') (y := z.o.tagIn rid name view k k) (by simp [l, shut]))
  obtain rfl : z.o.me = k' := other_eq p.2.symm ((min_comm ..).trans lo) ((max_comm ..).trans hi)
  exact ⟨h', label_mono main.2.le lab fun l => ((B.runs _ _ _ c.1).keeps l).imp fun _ => And.left, heard⟩
omit hs in
/-- The stream between an old signer and a new party. The old signer has heard the new party. -/
theorem call_point {o : Role L} {rid k pad y} (h : serves C s r q ek b (.key (.point r o.me k rid pad)) w y w')
    (pre : Fine C w → ∃ z, At w rid o.me s r z ∧ z.o = o ∧
      ((o.me.val < 128 ∧ o.q.New k ∧ pad = decide (k.party ∉ low (L.t o.q.new)) ∧
        (o.q.seat k ∉ w.v.fallen → ∃ h, w.v.link s r k = some h ∧ Toward w h rid k o.me)) ∨
      128 ≤ o.me.val ∧ o.q.Old k ∧ pad = decide (o.me.party ∉ low (L.t o.q.new)))) :
    Inv C w' ∧ Soft C s r w w' ∧ w'.g = w.g ∧ w'.v.link = w.v.link ∧
      (Fine C w' → .joined rid ∈ w'.l ∧ w'.v.inner = (w.v.join rid (b ∧ o.me.val < 128)).inner) := by
  have g : w'.g = w.g := h.2.1
  rcases one_read h (u := .made r k) (k := (w.v.ring s).made r k) (z := .point rid (min o.me k) (max o.me k) pad) (f := id) rfl
    (fun _ _ => rfl) (fun _ => rfl) with ⟨n, v, l⟩ | ⟨a, y', t, R, -, tr, v, l⟩
  · exact ⟨i.dead n v l, (Quiet.even ⟨still_grown _ h.1 v l, g⟩ s r).toSoft, g, v ▸ rfl, fun f => (n f.1).elim⟩
  have a' := h.1 ▸ a
  obtain ⟨i₀, q₀⟩ := i.ready (s := s) (b := b) (ek := ek) a' nofun fun _ => id
  have j := joins_soft (C := C) (s := s) (r := r) b w (.point r o.me k rid pad)
  have m := q₀.trans (read_adds R).1; have le := j.2.trans q₀.le
  obtain rfl : w' = t := world_eq tr v l (g.trans m.g.symm)
  refine ⟨i₀.read a' R nofun fun h₀ b' lab hid f _ => ?_, j.1.trans (m.even s r).toSoft, g, m.link,
    fun _ => ⟨m.l.subset List.mem_cons_self, m.inner⟩⟩
  replace f := f.anti le.toGrows; have B := i.base f
  change w.v.link s r k = _ at lab; change _ ↔ w.v.Hidden h₀ at hid
  obtain ⟨z, c, rfl, side⟩ := pre f
  have p : (z.o.q.Old k ∨ z.o.q.New k) ∧ k ≠ z.o.me ∧ ¬ (z.o.me.val < 128 ∧ k.val < 128) := by
    rcases side with ⟨a, u, -⟩ | ⟨a, u, -⟩
    · have := u.1; exact ⟨.inr u, by rintro rfl; omega, by omega⟩
    · have := u.1; exact ⟨.inl u, by rintro rfl; omega, by omega⟩
  have lab' : w.v.label s (slot r z.o.me k) = some h₀ := by rw [slot, if_neg p.2.2]; exact lab
  refine ⟨(link_fits B lab).mono le, InFits.mono le ⟨either ((slot_fits B c rfl ⟨p.1, p.2.1⟩).2.2 _ lab').2, fun e => ?_⟩, ⟨nofun, nofun⟩,
    q₀.l.subset List.mem_cons_self⟩
  rcases side with ⟨a, u, rfl, peer⟩ | ⟨a, u, rfl⟩
  · have lt : z.o.me ≤ k := Fin.le_def.2 (by have := u.1; omega)
    rw [min_eq_left lt, max_eq_right lt]
    obtain ⟨h', l', s', r', y', c', l'', -⟩ := peer (by
      have := hid.1 e; rcases ends_slot B c.1 p.1 p.2.1 lab' with e | e <;> rw [Vault.Hidden, e] at this; exacts [this.2, this.1])
    cases lab.symm.trans l'
    rw [slot, if_neg (by have := u.1; omega)] at l''
    exact ⟨a, u.1, s', r', y', c', l'', by rw [(c.request B f c').1]⟩
  · have lt : k ≤ z.o.me := Fin.le_def.2 (by have := u.1; omega)
    rw [min_eq_right lt, max_eq_left lt]
    exact ⟨u.1, a, s, r, z, c, lab, rfl⟩
end Graupel.Reshare.Moves.Sound
