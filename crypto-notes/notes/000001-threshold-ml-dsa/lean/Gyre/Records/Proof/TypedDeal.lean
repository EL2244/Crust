import Gyre.Records.Proof.TypedDealParcels
/-! # The move deal -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem calm_gamma {o} (sid j d) : Calm o (gamma (p := p) (π := π) sid j d) := (calm_hash _).bind fun _ => calm_ask
/-- The challenge of an honest header is that of the table below. -/
theorem ev_gamma (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) (sid n d) (nb : ¬ (ev mat Γ H E g z b (gamma sid n d) r).2.2.bad)
    {a j w} (hb : r.1.batch sid = some a) (hj : member a.1.com n = some j) (hw : r.1.wires sid j d = some w) :
    (ev mat Γ H E g z b (gamma sid n d) r).1 = g.1 (.deal a j w) := by
  unfold gamma at nb ⊢
  simp only [ev_bind, ev_hash] at nb ⊢
  rw [ev_quiet b] at nb ⊢
  dsimp only at nb ⊢
  rw [next_plain (by simp [isFirst])] at nb ⊢
  obtain ⟨-, q⟩ := gamma_step F.keeps h sid n d nb
  have L := after_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) F.keeps r (.hash (.gamma sid n d)) 0
    (val g r.1 (.hash (.gamma sid n d)))
  exact (q a j (L.grows.batch hb) hj).2 w (L.grows.wires hw)
/-- Both sides run the same public code, from books that are related. -/
theorem public_step (F : Fine Γ z z' enc enc₀) {c : Code p π β} (hc : Calm false c) {c₀ ap r₀ w} (B : Books g z enc enc₀ c₀ ap r₀ b d.book w.2)
    (e : d.core = r.1) {f : β → Code p π (α × State p π)} {f' : β → Ex p π α}
    (next : ∀ a r', ev mat Γ H E g z b c r = (a, r') → ¬ r'.2.bad →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f a) (b, r')) (law2 Γ H E g z enc₀ (f' a) { d with core := r'.1 } w)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (c >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E c >>= f') d w) := by
  rw [law1, lawWith_seq, ← law1, law1_calm hc, PMF.pure_bind, law2_bind, law2_own F hc B e, PMF.pure_bind]
  by_cases nb : (ev mat Γ H E g z b c r).2.2.bad
  · exact bad_alike F nb _ _
  · exact next _ _ rfl nb
theorem purpose_com (j : Records.Job p π.bare) : j.purpose.2.2 = j.com := by rcases j with _ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> rfl
theorem mirrors_deal (F : Fine Γ z z' enc enc₀) (n M a o) : Mirrors mat Γ H E g z z' enc enc₀ (.deal n M a o) := by
  rintro ⟨sd, ps, dk, fs, ap⟩ ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : ps[n]? with _ | x
  · have hf : d.faces[n]? = none := by simpa [h.length.2] using hx
    simp only [drive, Move.proc, hx, hf]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  obtain ⟨y, f, hy, hf, T, q⟩ := h.procs _ _ hx
  rcases y with ⟨yj, yjob, yslot, yspare, ymembers, yout, ycoins, yown, ymine, yobj, ykeys, ypoints, yscript, yhalted, ysaid⟩
  obtain ⟨rfl, rfl⟩ : yj = x.party ∧ yslot = x.slot := T.party
  have hcom : yjob.com = x.duty.who.com := T.com
  have hkeys : yjob.record.keys = x.duty.who.keys := T.keys
  rcases f with ⟨fj, fd, fhello, fb, fo, fV, fa⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := T.face
  simp only [drive, Move.proc, hx, hf]
  unfold deal
  dsimp only [Proc.num]
  rw [_root_.map_bind]
  refine public_bind F h (calm_vetted ..) fun v r₁ d₁ e₁ nb₁ L₁ h₁ hf₁ => ?_
  by_cases cond : x.batch = none ∧ M x.party = some (x.nonce, x.spare.1) ∧ (∀ i, (M i).isSome → i ∈ x.duty.who.com.members) ∧ v
  swap
  · simp only [if_pos cond, map_pure]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    rw [set_same hx]; exact h₁
  obtain ⟨hb, hM, hin, hv⟩ := cond
  rw [if_neg (not_not.2 ⟨hb, hM, hin, hv⟩), if_neg (not_not.2 ⟨hb, hM, hin, hv⟩), _root_.map_bind]
  have V := ev_vetted (b := b) F h.good x.duty.who x.duty.task M a o (by rw [e₁]; exact hv) (by rw [e₁]; exact nb₁)
  rw [e₁] at V
  refine public_bind F h₁ (calm_hash _) fun sid r₂ d₂ e₂ nb₂ L₂ h₂ hf₂ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  dsimp only at V
  obtain ⟨M₀, l₁, l₂, l₃, l₄⟩ := hash_list (b₀ := b₀) F h₁ (T.mono L₁) V hM hin nb₂
  have hl₁ : (r₁.next z.public mat Γ H E g (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com (objs o))))).1.listing (val g r₁.1 (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com (objs o))))) =
    some ((yjob, M₀), objs o) := l₁
  clear l₁
  have hl₂ : (r₁.next z.public mat Γ H E g (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com {y | (o y.1 y.2).isSome = true})))).1.listing
      (val g r₁.1 (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com {y | (o y.1 y.2).isSome = true})))) = some ((yjob, M₀), objs o) := hl₁
  clear hl₁
  generalize hsid : val g r₁.1 (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com {y | (o y.1 y.2).isSome = true}))) = sid at hl₂ ⊢
  generalize r₁.next z.public mat Γ H E g (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com {y | (o y.1 y.2).isSome = true}))) = r₂ at hl₂ h₂ nb₂ L₂ ⊢
  have hb₂ : d₂.core.batch sid = some (yjob, M₀) := h₂.core ▸ listing_batch hl₂
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [hb₂]
  rw [law2_bind, law2_move]
  simp only [Records.drive, Records.Move.proc, hy]
  rw [lawR, lawWith_map, ← lawR]
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ := T.idle hb
  have hC : x.party ∉ p.C := T.honest
  have hfl0 : ∀ l ∉ p.C, o l x.party = none := fun l hl => Option.eq_none_iff_forall_ne_some.2 fun σ ho =>
    hC (objected_corrupt F h₁ hl T.seated T.member.1 h₁.good.wf (.refl _) (V.2 l x.party σ ho).1 (V.2 l x.party σ ho).2.1)
  erw [real_deal (fl := fun l => (o l x.party).isSome) ?hhe hC i₁ l₃ ?hh ?ho]
  case hhe => exact fun _ => rfl
  case hh =>
    intro i m hm
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 ((l₂ i).symm.trans (Option.isSome_iff_exists.2 ⟨m, hm⟩) ▸ rfl :
      (M i).isSome = true)
    have e : ((M i).getD (x.nonce, x.spare.1)).2 = mm.2 := by rw [hmm]; rfl
    show peek (lower z) b₀ (.verify i (enc₀ (.hello m yjob ((M i).getD (x.nonce, x.spare.1)).2)) ())
    rw [e]
    exact h₂.books.passes fun hi => l₄ i hi mm hmm m hm
  case ho =>
    intro l
    rcases ho : o l x.party with _ | σ
    · refine ⟨fun q => (Bool.noConfusion q.1 : False).elim, fun q => ?_⟩
      cases q
    · refine ⟨fun _ => rfl, fun _ => ⟨rfl, h₂.books.passes fun hl => ?_⟩⟩
      exact nomatch (hfl0 l hl).symm.trans ho
  rw [_root_.map_bind, law1, lawWith_sample_seq]
  simp only [PMF.map_bind, PMF.bind_bind]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun kc _ e => ?_).mono (fun _ _ q => q) (by simp) (by simp)
  cases e
  obtain ⟨k, coins⟩ := kc
  dsimp only
  set sp : Party p → π.bare.kem.EK := fun i => ((M i).getD (x.nonce, x.spare.1)).2 with hsp
  set fl : Party p → Bool := fun l => (o l x.party).isSome with hfl
  have hu : r₂.1.purpose x.duty.purpose = some yjob.purpose := (L₁.trans L₂).grows.purpose T.duty.who.1
  rw [_root_.map_bind]
  refine Linked.step (b := b) (Linked.each (P := fun l e => (M l).isSome → l ∉ p.C →
    ∀ c ∈ sd.slot fun v => v.2.2.2 = x.duty.who.keys l ∧ v.2.1 = x.duty.purpose, ∀ a ∈ e, ∃ u, a = ((z.link u c).1,
      (uniformKey True z c (z.link u c).1).getD (z.link u c).2)) fun l => ?_) h₂.books.links fun L w hL => ?_
  · have e₀ := l₂ l
    rcases hm : M l with _ | m <;> rcases ho : o l x.party with _ | σ <;> rw [hm] at e₀
    · simp only [hfl, ho, e₀, Option.isSome_none, Bool.false_eq_true, if_false]; exact .pure nofun
    · exact absurd (V.2 l x.party σ ho).2.2.2.1 (by simp [hm])
    · simp only [hfl, ho, e₀, hkeys, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true]
      exact (h₂.linkTo hu _ _ _ (by rw [purpose_com, hcom])).imp fun _ q _ _ => q
    · simp only [hfl, ho, Option.isSome_some, if_true, hsp, hm, Option.getD_some]
      exact .pure fun _ hl => nomatch (hfl0 l hl).symm.trans ho
  have own := fun l hl hl' => h₂.ownSlot hu (keys := x.duty.who.keys) (l := l) (by rw [purpose_com, hcom]; exact T.member.2.2.2.1)
    (by rw [purpose_com, hcom]; exact T.member.2.2.2.2.2) (by rw [purpose_com]; exact hl) hl'
  replace h₂ := h₂.wraps w
  change Party p → Option (π.bare.kem.CT × Key) at L
  clear V e₁ h₁ h l₄
  generalize ({ b with wraps := w } : Book p.N π) = b₁ at h₂ ⊢
  generalize ({ b₀ with wraps := w } : Book p.N π.bare) = b₂ at h₂ ⊢
  rename' b => a₁, b₀ => a₂, b₁ => b, b₂ => b₀
  dsimp only
  have hsz : (x.duty.who.com.T ≤ #{i | (M i).isSome = true} ∧
      #{i | (M i).isSome = true} ≤ x.duty.who.com.T + x.duty.who.com.f ∧ ∀ l, (M l).isSome = true → (L l).isSome = true) ↔ Sized (yjob, M₀) L := by
    simp only [Sized, l₂, hcom]
    exact (and_iff_right hin).symm
  split_ifs with c₁ c₂ c₂
  rotate_left
  · exact absurd (hsz.1 c₁) c₂
  · exact absurd (hsz.2 c₂) c₁
  · simp only [map_pure, PMF.pure_map, PMF.pure_bind]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    rw [set_same hx, set_same hy]; exact h₂
  simp only [PMF.pure_map, PMF.pure_bind]
  have hb₂' : r₂.1.batch sid = some (yjob, M₀) := listing_batch hl₂
  have hrows : Records.Batch.rows (yjob, M₀) = x.duty.rows M := rows_eq F.blind (a := (yjob, M₀)) T.duty l₂
  have hsome : ∀ i, (M₀ i).isSome = (listed M i).isSome := fun i => by rw [l₂]; simp [listed]
  have hp (l) (hl : (M l).isSome) : r₂.1.pair sid (num x.duty.who.com x.party) (num x.duty.who.com l) = some ((yjob, M₀), x.party, l) :=
    pair_num hb₂' hcom T.member.2.1 T.member.1 (hin l hl)
  have hκ : ev mat Γ H E g z b (each p.N fun l => if (M l).isSome then
      ask (In.kappa (k l) sid (num x.duty.who.com x.party) (num x.duty.who.com l)) else pure 0) r₂ =
      (fun l => if (M l).isSome then dκ g (yjob, M₀) x.party k l else 0, r₂) :=
    ev_each b fun l => by
      split_ifs with hl
      exacts [(ev_quiet b).trans (congrArg (·, r₂) (val_kappa (hp l hl) _)), rfl]
  have hs : ev mat Γ H E g z b (each p.N fun l => if (M l).isSome then
      spread (x.duty.rows M) <$> ask (In.stream (k l) sid (num x.duty.who.com x.party) (num x.duty.who.com l)) else pure 0) r₂ =
      (fun l => if (M l).isSome then dS g (yjob, M₀) x.party k l else 0, r₂) :=
    ev_each b fun l => by
      split_ifs with hl
      · rw [ev_map, ev_quiet b, val_stream (hp l hl)]; simp only [dS, hrows]
      · rfl
  have hq (t) : (through x.duty.who.com (listed M) x.party fun l => (if (M l).isSome then dS g (yjob, M₀) x.party k l else 0) t) =
      through x.duty.who.com (listed M) x.party fun l => dS g (yjob, M₀) x.party k l t :=
    through_congr fun l hl => by rw [if_pos (by simpa [listed] using seeded_listed hl)]
  rw [_root_.map_bind, law1_step (o := false) ?calm, hκ]
  case calm => exact .each fun _ => .ite calm_ask (.pure _)
  dsimp only
  rw [_root_.map_bind, law1_step (o := false) ?calm, hs]
  case calm => exact .each fun _ => .ite (.map _ calm_ask) (.pure _)
  simp only [hq]
  set W : Party p → Option (Parcel π) := fun l => ((dH g (yjob, M₀) x.party L fl k).wires l).map fun a =>
    ⟨a.ct, a.c, a.kappa, if l ∈ seeded x.duty.who.com (listed M) x.party then [] else flat (x.duty.rows M) a.item⟩ with hWdef
  have hseed : seeded x.duty.who.com (listed M) x.party = seeded yjob.com M₀ x.party := by rw [hcom, seeded_same hsome]
  have hthrough : through x.duty.who.com (listed M) x.party = through yjob.com M₀ x.party := by
    funext v; simp only [through, hseed, hcom]
  have hW : ∀ l, ev mat Γ H E g z b ((((M l).filter fun _ => l ≠ x.party).bind fun _ => L l).elim (pure none)
      fun e => (fun m => some (⟨e.1, m, if (M l).isSome then dκ g (yjob, M₀) x.party k l else 0, if l ∈ seeded x.duty.who.com (listed M) x.party then [] else
        flat (x.duty.rows M) fun t => x.duty.who.com.at (through x.duty.who.com (listed M) x.party fun x_1 => dS g (yjob, M₀) x.party k x_1 t) l -
          (if (M l).isSome then dS g (yjob, M₀) x.party k l else 0) t⟩ : Parcel π)) <$> masked (o l x.party).isSome e sid
        (num x.duty.who.com x.party) (num x.duty.who.com l) (if (M l).isSome then dκ g (yjob, M₀) x.party k l else 0) (k l)) r₂ =
      (W l, r₂) := by
    intro l
    simp only [hWdef, dH, dW]
    have e₀ : (M l).isSome = (M₀ l).isSome := (l₂ l).symm
    rcases hm : M l with _ | m <;> rcases hm₀ : M₀ l with _ | m₀ <;> rw [hm, hm₀] at e₀ <;> simp only [Option.isSome_none,
      Option.isSome_some, reduceCtorEq] at e₀
    · rfl
    · by_cases hl : l = x.party
      · subst hl; simp
      · simp only [Option.filter, hl, ne_eq, not_false_eq_true, decide_true, if_true, Option.bind_some]
        rcases hd : L l with _ | e
        · rfl
        · simp only [Option.elim_some, Option.map_some, masked, ev_map, hthrough, dC, hcom, Option.isSome_some, if_true]
          rw [ev_quiet b (x := In.mask _ _ _ _ _ _ _) rfl, val_mask (hp l (by rw [hm]; rfl))]
          rfl
  have hW' := ev_each (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b hW
  rw [_root_.map_bind, law1, lawWith_seq, ← law1, law1_calm (o := false) ?calm]
  case calm => exact .each fun _ => .elim (.pure _) fun _ => .map _ (.map _ calm_ask)
  erw [hW']
  rw [PMF.pure_bind]
  dsimp only
  have B₂ : Books g z enc enc₀ sd ap r₂ b d₂.book
      { b₀ with signed := (x.party, enc₀ (.head (yjob, M₀) (dH g (yjob, M₀) x.party L fl k))) :: b₀.signed } :=
    ⟨h₂.books.enrolled, h₂.books.signed, h₂.books.links, h₂.books.below, fun y hy => (h₂.books.texts y hy).imp fun _ q =>
      ⟨q.1, q.2.mono (.refl _) (fun _ q => List.mem_cons_of_mem _ q) (fun _ q => q) List.prefix_rfl⟩⟩
  rw [_root_.map_bind]
  refine public_step F (.mapM (fun _ => calm_hash _) _) B₂ h₂.core fun dg r₃ e₃ nb₃ => ?_
  have hroll : roll x.duty.who.com (listed M) = roll yjob.com M₀ := by rw [hcom, roll_congr hsome]
  have hWj : W x.party = none := by simp [hWdef, dH, dW]
  have hWs : ∀ l ∈ roll yjob.com M₀, l ≠ x.party → (W l).isSome := fun l hl hne => by
    have hm₀ : (M₀ l).isSome := roll_mem.1 hl
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (c₂.2.2.2 l hm₀)
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hm₀
    simp [hWdef, dH, dW, hm, hne, hu, Option.filter]
  have hWr : ∀ l u, W l = some u → l ∈ roll yjob.com M₀ := fun l u hu => by
    by_contra hl
    have : M₀ l = none := by simpa [roll_mem] using hl
    simp [hWdef, dH, dW, this] at hu
  have hjl : x.party ∈ roll yjob.com M₀ := by simp [roll_mem, l₃]
  have hlen : ∀ l u, W l = some u → u.item.length = if l ∈ seeded yjob.com M₀ x.party then 0 else Records.Batch.rows (yjob, M₀) + 16 := by
    intro l u hu
    simp only [hWdef, Option.map_eq_some_iff] at hu
    obtain ⟨a', -, rfl⟩ := hu
    rw [← hseed, hrows]
    split_ifs <;> simp [flat]
  have e₃' : ev mat Γ H E g z b ((roll yjob.com M₀).mapM fun l => hash (.parcel (W l))) r₂ = (dg, r₃) := by rw [← hroll]; exact e₃
  have wires₃ := ev_parcels (b := b) F h₂.good (a := (yjob, M₀)) hl₂ T.honest W hWj hWs hWr hjl hlen (by rw [e₃']; exact nb₃)
  rw [e₃'] at wires₃
  dsimp only at wires₃
  have ok : yjob.com.Ok := hcom ▸ T.member.2.1
  have hzero : ∀ (v : Party p → Long) (t : Fin (p.rows + 16)), Records.Batch.rows (yjob, M₀) ≤ t.val → t.val < p.rows →
      (through yjob.com M₀ x.party fun x_1 => spread (Records.Batch.rows (yjob, M₀)) (v x_1) t) = 0 := fun v t h₁ h₂ => by
    have : (fun x_1 => spread (Records.Batch.rows (yjob, M₀)) (v x_1) t) = fun _ => 0 := by
      funext x_1; simp only [spread]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this, through_zero]
  have hdW : (fun l => if l = x.party then none else (W l).map fun u => (⟨decide ((l, x.party) ∈ objs o), u.ct, u.c, u.kappa,
      embed (Records.Batch.rows (yjob, M₀)) u.item⟩ : Wire p π.bare)) = (dH g (yjob, M₀) x.party L fl k).wires := by
    funext l
    simp only [hWdef, dH, dW]
    by_cases hl : l = x.party
    · subst hl; simp
    rw [if_neg hl]
    rcases hm : M₀ l with _ | m
    · simp
    simp only [Option.filter, hm, hl, ne_eq, not_false_eq_true, decide_true, if_true, Option.bind_some, Option.map_map]
    rcases hd : L l with _ | e
    · rfl
    have hsp : decide ((l, x.party) ∈ objs o) = fl l := by simp [objs, hfl]
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq, hsp]
    congr 1
    by_cases hs : l ∈ seeded x.duty.who.com (listed M) x.party
    · simp only [hs, if_true]
      have hs' : l ∈ seeded yjob.com M₀ x.party := hseed ▸ hs
      funext t
      simp only [embed, List.getD_nil, ite_self, dC, dS]
      rw [through_at ok c₂.1 hs']; simp
    · simp only [hs, if_false]
      rw [← hrows]
      refine Gyre.Keyed.Typed.embed_flat fun t h₁ h₂ => ?_
      have h0 := hzero (fun x_1 => g.1 (.stream (k x_1) (yjob, M₀) x.party x_1)) t h₁ h₂
      simp only [dC, dS] at h0 ⊢
      rw [h0]
      simp only [spread]
      rw [if_neg (by omega), if_neg (by omega)]; simp [Committee.at]
  rw [hdW] at wires₃
  obtain ⟨L₃, G₃⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps
    ((roll yjob.com M₀).mapM fun l => hash (.parcel (W l))) (r := r₂)
  rw [e₃'] at L₃ G₃
  have good₃ := G₃ h₂.good nb₃
  have B₃ := B₂.grow L₃
  rw [_root_.map_bind]
  refine public_step F (calm_gamma _ _ _) B₃ rfl fun γ r₄ e₄ nb₄ => ?_
  have hγ : γ = g.1 (.deal (yjob, M₀) x.party (dH g (yjob, M₀) x.party L fl k).wires) := by
    have := ev_gamma (b := b) F good₃ sid (num x.duty.who.com x.party) dg (by rw [e₄]; exact nb₄) (L₃.grows.batch hb₂')
      (hcom ▸ member_of ok (hcom ▸ T.member.1)) wires₃
    rw [e₄] at this; exact this
  subst hγ
  have hsig : (header (x.duty.rows M) (fun t => through x.duty.who.com (listed M) x.party fun x_1 => dS g (yjob, M₀) x.party k x_1 t)
      (g.1 (.deal (yjob, M₀) x.party (dH g (yjob, M₀) x.party L fl k).wires))).sigma =
      (dH g (yjob, M₀) x.party L fl k).sigma := by
    simp only [dH, dC, hthrough, hrows]; rfl
  simp only [hsig]
  obtain ⟨L₄, G₄⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (gamma sid (num x.duty.who.com x.party) dg) (r := r₃)
  rw [e₄] at L₄ G₄
  have good₄ := G₄ good₃ nb₄
  have B₄ := B₃.grow L₄
  unfold signOn
  rw [_root_.map_bind, LawfulMonad.bind_assoc, own_bind, LawfulMonad.bind_assoc]
  refine public_step F (calm_hash _) B₄ rfl fun dh r₅ e₅ nb₅ => ?_
  simp only [ev_hash] at e₅
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₅
  rw [law1, lawWith_seq, ← law1, law1_sign T.honest, PMF.bind_map, law2_bind, law2_sign F T.honest, PMF.bind_map]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun σ _ e => ?_).mono (fun _ _ q => q) (by simp) (by simp)
  cases e
  simp only [Function.comp_apply, map_pure, law2_bind, law2_setFace, PMF.pure_bind]
  refine alike_pure fun nb₆ => ⟨rfl, ?_⟩
  set hd' : Head p := ⟨dg, values x.duty.who.com (listed M) x.party (dH g (yjob, M₀) x.party L fl k).sigma⟩ with hhd
  set r₅ := r₄.next z.public mat Γ H E g (.hash (.head sid (num x.duty.who.com x.party) (hd'.lines x.duty.who.com)))
  have L₅ : Later r₄ r₅ := next_later F.keeps r₄ _
  have good₅ : Good z.public mat Γ H E g r₅ := next_good F.keeps good₄ _ nb₆
  have Lr := L₃.trans (L₄.trans L₅)
  -- the base relation at the new record
  have hR₃ := h₂.ev F (.mapM (fun _ => calm_hash (o := false) _) (roll yjob.com M₀)) (k := (roll yjob.com M₀).mapM fun l => hash (.parcel (W l)))
    (by rw [e₃']; exact nb₃)
  rw [e₃'] at hR₃
  have hR₄ := hR₃.ev F (calm_gamma (o := false) sid (num x.duty.who.com x.party) dg) (by rw [e₄]; exact nb₄)
  rw [e₄] at hR₄
  have hR₅ := hR₄.hash F (.head sid (num x.duty.who.com x.party) (hd'.lines x.duty.who.com)) nb₆
  dsimp only at hR₅
  -- facts on the header
  have hM₀ : yjob.com.f + 1 ≤ #{i | (M₀ i).isSome} := (by have := ok.2.1; omega : yjob.com.f + 1 ≤ yjob.com.T).trans c₂.2.1
  have hcoef : coefficients yjob.com M₀ x.party hd'.sums = (dH g (yjob, M₀) x.party L fl k).sigma := by
    simp only [hhd]; rw [← hcom, values_congr (fun i => (hsome i).symm)]
    exact coefficients_values ok c₂.1 hM₀ (cut_header _ (fun _ => cut_through ..) _)
  have hdH : (dH g (yjob, M₀) x.party L fl k) = ⟨(dH g (yjob, M₀) x.party L fl k).wires,
      coefficients yjob.com M₀ x.party hd'.sums, g.1 (.deal (yjob, M₀) x.party (dH g (yjob, M₀) x.party L fl k).wires)⟩ := by
    rw [hcoef]; rfl
  have fair : Fairly g z sd r₅.1 (yjob, M₀) x.party (dH g (yjob, M₀) x.party L fl k).wires := by
    intro l hl a' ha
    have hfl' : fl l = false := by simp only [hfl, hfl0 l hl, Option.isSome_none]
    simp only [dH, dW] at ha
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨m, hm, he⟩ := Option.bind_eq_some_iff.1 he
    have hm' : (M₀ l).isSome := by rw [(Option.filter_eq_some_iff.1 hm).1]; rfl
    obtain ⟨c, v, hc, hv⟩ := own l (c₂.1 l hm') hl
    obtain ⟨u, rfl⟩ := hL l (l₂ l ▸ hm') hl c hc e he
    exact ⟨hfl', u, c, k l, ⟨_, v, hkeys ▸ hv, Lr.grows.purpose hu⟩, rfl, rfl, by rw [hfl']⟩
  have Lt : Later r r₅ := (L₁.trans L₂).trans Lr
  have B₅ := hR₅.books.sign (i := x.party) (m := (.header, g.2 (.hash (.head sid (num x.duty.who.com x.party) (hd'.lines x.duty.who.com)))))
    (l₀ := (x.party, enc₀ (.head (yjob, M₀) (dH g (yjob, M₀) x.party L fl k))) :: b₀.signed)
    (fun _ q => List.mem_cons_of_mem _ q)
    ⟨sid, hd', (yjob, M₀), (dH g (yjob, M₀) x.party L fl k).wires, by rw [show (yjob, M₀).1.com = _ from hcom]; exact hash_logged F good₄ _ nb₆,
      (L₅.grows.batch (L₄.grows.batch (L₃.grows.batch hb₂'))), L₅.grows.wires (L₄.grows.wires wires₃), fair,
      fun e he => if_neg (by rw [← hcom]; exact not_le.2 he),
      by rw [← hdH]; exact List.mem_cons_self⟩
  have hW_some : ∀ l, (W l).isSome ↔ (M l).isSome ∧ l ≠ x.party := fun l => by
    simp only [hWdef, Option.isSome_map, dH, dW]
    rw [← l₂]
    rcases hm : M₀ l with _ | m
    · simp
    · by_cases hlj : l = x.party
      · simp [hlj]
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (c₂.2.2.2 l (by simp [hm]))
        simp [hlj, hu, Option.filter]
  refine (hR₅.rebook B₅).set ⟨T.honest, ⟨rfl, rfl⟩, T.duty.mono Lt.grows, T.member, Lt.grows.get _ _ T.nonce, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨T.same.1, rfl, rfl, by simp only [dC, hthrough, hcom], T.same.2.2.2.2.1, T.same.2.2.2.2.2.1, T.same.2.2.2.2.2.2.1, T.same.2.2.2.2.2.2.2⟩,
    T.objected, fun e he => (T.approved e he).imp fun _ q => ⟨q.1.mono Lt, q.2⟩, fun q => by simp at q, fun B₁ q => ?_, T.seated, T.keyed⟩ q
  cases q
  refine ⟨(yjob, M₀), L₅.grows.listing (L₄.grows.listing (L₃.grows.listing hl₂)), rfl, ⟨sp, rfl, fun i m hm => by
    have hm' : M i = some m := hm
    show ((M i).getD _).2 = m.2; rw [hm']; rfl⟩, fun i => by rw [l₂], ⟨c₂.1, c₂.2.1⟩, ⟨hd', W, (dH g (yjob, M₀) x.party L fl k).wires,
    rfl, congrArg some hdH, L₅.grows.wires (L₄.grows.wires wires₃), fun l => by simp only [hWdef, Option.map_map]; rfl, hW_some⟩, .inl ⟨i₃, i₄⟩, ?_⟩
  simp only [i₅]; rw [show ysaid = [] from i₆]; exact .nil
end Gyre.Records.Typed
