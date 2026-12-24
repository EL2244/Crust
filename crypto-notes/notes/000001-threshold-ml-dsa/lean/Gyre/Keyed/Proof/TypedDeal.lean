import Gyre.Keyed.Proof.TypedDealParcels
/-! # The move deal -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem calm_gamma {o} (sid j d) : Calm o (gamma (p := p) (π := π) sid j d) := (calm_hash _).bind fun _ => calm_ask
/-- The challenge of an honest header is that of the table below. -/
theorem ev_gamma (F : Fine Γ z z' enc enc₀) (h : Good mat Γ H E g r) (sid j d) (nb : ¬ (ev mat Γ H E g z b (gamma sid j d) r).2.2.bad)
    {a w} (hb : r.1.batch sid = some a) (hw : r.1.wires sid j d = some w) : (ev mat Γ H E g z b (gamma sid j d) r).1 = g.1 (.deal a j w) := by
  unfold gamma at nb ⊢
  simp only [ev_bind, ev_hash] at nb ⊢
  rw [ev_quiet b] at nb ⊢
  dsimp only at nb ⊢
  rw [next_plain (by simp [isFirst])] at nb ⊢
  obtain ⟨-, -, q⟩ := gamma_step F.keeps F.ok h sid j d nb
  have L := after_later (mat := mat) (Γ := Γ) (H := H) (E := E) F.keeps F.ok r (.hash (.gamma sid j d)) 0 (val g r.1 (.hash (.gamma sid j d)))
  exact q a w (L.grows.batch hb) (L.grows.wires hw)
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
theorem mirrors_deal (F : Fine Γ z z' enc enc₀) (n M a o) : Mirrors mat Γ H E g z z' enc enc₀ (.deal n M a o) := by
  rintro ⟨lk, rec, ps, dk, fs, ap, fg⟩ ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  have hr := h.desk.2.1
  dsimp only at hr
  rcases rec with _ | c₀
  · simp only [drive, hr]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  rcases hx : ps[n]? with _ | x
  · have hf : d.faces[n]? = none := by simpa [h.length.2] using hx
    simp only [drive, Move.proc, hx, hf, hr]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  obtain ⟨y, f, hy, hf, T, q⟩ := h.procs _ _ hx
  rcases y with ⟨yj, yjob, yspare, ymembers, yout, ycoins, yown, ymine, yobj, ykeys, ypoints, yscript, yhalted, ysaid⟩
  obtain rfl : yj = x.party := T.party
  rcases f with ⟨fj, fjob, ftask, fkey, fhello, fb, fo, fV, fa⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := T.face
  simp only [drive, Move.proc, hx, hf, hr]
  unfold deal
  dsimp only
  rw [_root_.map_bind]
  refine public_bind F h (calm_vetted ..) fun v r₁ d₁ e₁ nb₁ L₁ h₁ hf₁ => ?_
  by_cases cond : x.batch = none ∧ M x.party = some (x.nonce, x.spare.1) ∧ v
  swap
  · simp only [if_pos cond, map_pure]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    rw [set_same hx]; exact h₁
  obtain ⟨hb, hM, hv⟩ := cond
  rw [if_neg (not_not.2 ⟨hb, hM, hv⟩), if_neg (not_not.2 ⟨hb, hM, hv⟩), _root_.map_bind]
  have V := ev_vetted (b := b) F h.good c₀ x.task M a o (by rw [e₁]; exact hv) (by rw [e₁]; exact nb₁)
  rw [e₁] at V
  refine public_bind F h₁ (calm_hash _) fun sid r₂ d₂ e₂ nb₂ L₂ h₂ hf₂ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  dsimp only at V
  have hx₁ : ps[n]? = some x := hx
  obtain ⟨M₀, l₁, l₂, l₃, l₄⟩ := hash_list (b₀ := b₀) F h₁ rfl hx₁ (T.mono L₁) V hM nb₂
  have hl₁ : (r₁.next mat Γ H E g (.hash (.list x.task M (objs o)))).1.listing (val g r₁.1 (.hash (.list x.task M (objs o)))) =
    some ((yjob, M₀), objs o) := l₁
  clear l₁
  have hl₂ : (r₁.next mat Γ H E g (.hash (.list x.task M {y | (o y.1 y.2).isSome = true}))).1.listing
      (val g r₁.1 (.hash (.list x.task M {y | (o y.1 y.2).isSome = true}))) = some ((yjob, M₀), objs o) := hl₁
  clear hl₁
  generalize hsid : val g r₁.1 (.hash (.list x.task M {y | (o y.1 y.2).isSome = true})) = sid at hl₂ ⊢
  generalize r₁.next mat Γ H E g (.hash (.list x.task M {y | (o y.1 y.2).isSome = true})) = r₂ at hl₂ h₂ nb₂ L₂ ⊢
  have hb₂ : d₂.core.batch sid = some (yjob, M₀) := h₂.core ▸ listing_batch hl₂
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [hb₂]
  rw [law2_bind, law2_move]
  simp only [Keyed.drive, Keyed.Move.proc, hy]
  rw [lawR, lawWith_map, ← lawR]
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ := T.idle hb
  have hC : x.party ∉ p.C := T.party ▸ T.honest
  erw [real_deal (fl := fun l => (o l x.party).isSome) ?hhe hC i₁ (T.party ▸ l₃) ?hh ?ho]
  case hhe => exact fun _ => rfl
  case hh =>
    intro i m hm
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 ((l₂ i).symm.trans (Option.isSome_iff_exists.2 ⟨m, hm⟩) ▸ rfl :
      (M i).isSome = true)
    obtain ⟨-, σ, hσ⟩ := V.1 i mm hmm
    have e : ((M i).getD (x.nonce, x.spare.1)).2 = mm.2 := by rw [hmm]; rfl
    show peek (lower z) b₀ (.verify i (enc₀ (.hello m yjob ((M i).getD (x.nonce, x.spare.1)).2)) ())
    rw [e]
    exact h₂.books.passes hσ fun hi => l₄ i hi mm hmm m hm
  case ho =>
    intro l
    rcases ho : o l x.party with _ | σ
    · refine ⟨fun q => (Bool.noConfusion q.1 : False).elim, fun q => ?_⟩
      cases q
    · obtain ⟨lg, hσ, -⟩ := V.2 l x.party σ ho
      refine ⟨fun _ => rfl, fun _ => ⟨rfl, h₂.books.passes hσ fun hl => ?_⟩⟩
      exact (no_honest_objection F h rfl (List.mem_of_getElem? hx) hl T.honest h₂.good.wf (L₁.trans L₂) (lg.mono L₂) hσ).elim
  rw [_root_.map_bind, law1, lawWith_sample_seq]
  simp only [PMF.map_bind, PMF.bind_bind]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun kc _ e => ?_).mono (fun _ _ q => q) (by simp) (by simp)
  cases e
  obtain ⟨k, coins⟩ := kc
  dsimp only
  set sp : Party p → π.bare.kem.EK := fun i => ((M i).getD (x.nonce, x.spare.1)).2 with hsp
  set fl : Party p → Bool := fun l => (o l x.party).isSome with hfl
  have hlinks : ev mat Γ H E g z b (each p.N fun l => match M l, o l x.party with
      | some m, some _ => pure (some (π.wrap m.2 (coins l)))
      | _, _ => use (.link x.party l)) r₂ = (dL z b₀ x.party sp fl coins, r₂) := by
    refine ev_each b fun l => ?_
    rcases hm : M l with _ | m <;> rcases ho : o l x.party with _ | σ
    · simp only [dL, hfl, ho, Option.isSome_none, Bool.false_eq_true, if_false]
      show (peek z b (.link x.party l), r₂) = (peek (lower z) b₀ (.link x.party l), r₂)
      simp only [peek, h₂.books.links]; rfl
    · exact absurd (V.2 l x.party σ ho).2.2.2.1 (by simp [hm])
    · simp only [dL, hfl, ho, Option.isSome_none, Bool.false_eq_true, if_false]
      show (peek z b (.link x.party l), r₂) = (peek (lower z) b₀ (.link x.party l), r₂)
      simp only [peek, h₂.books.links]; rfl
    · simp only [dL, hfl, ho, Option.isSome_some, if_true, hsp, hm, Option.getD_some]; rfl
  rw [_root_.map_bind, lawWith_seq, ← law1, law1_calm (o := true) (.each fun l => by
    split; exacts [.pure _, ⟨rfl, fun _ => trivial⟩])]
  erw [hlinks]
  rw [PMF.pure_bind]
  dsimp only
  have hsz : (p.T ≤ #{i | (M i).isSome = true} ∧ #{i | (M i).isSome = true} ≤ p.T + p.f ∧
      ∀ l, (M l).isSome = true → (dL z b₀ x.party sp fl coins l).isSome = true) ↔ Sized z b₀ (yjob, M₀) x.party sp fl coins := by
    have e : #{i | (M₀ i).isSome = true} = #{i | (M i).isSome = true} := by simp only [l₂]
    simp only [Sized, e, l₂]
  split_ifs with c₁ c₂ c₂
  rotate_left
  · exact absurd (hsz.1 c₁) c₂
  · exact absurd (hsz.2 c₂) c₁
  · simp only [map_pure, PMF.pure_map, PMF.pure_bind]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    rw [set_same hx, set_same hy]; exact h₂
  simp only [PMF.pure_map, PMF.pure_bind]
  have hb₂' : r₂.1.batch sid = some (yjob, M₀) := listing_batch hl₂
  have hmeans : Means r₂.1 x.job yjob := (T.job.1).mono (L₁.trans L₂).grows
  have hrows : Keyed.Batch.rows (yjob, M₀) = rows x.job M := rows_eq (c := r₂.1) hmeans fun i => l₂ i
  have hsome : ∀ i, (M₀ i).isSome = (listed M i).isSome := fun i => by rw [l₂]; simp [listed]
  have hκ : ev mat Γ H E g z b (each p.N fun l => ask (In.kappa (k l) sid x.party l)) r₂ = (dκ g (yjob, M₀) x.party k, r₂) :=
    ev_each b fun l => (ev_quiet b).trans (congrArg (·, r₂) (val_kappa hb₂' _ _ _))
  have hs : ev mat Γ H E g z b (each p.N fun l => spread (rows x.job M) <$> ask (In.stream (k l) sid x.party l)) r₂ =
      (dS g (yjob, M₀) x.party k, r₂) :=
    ev_each b fun l => by rw [ev_map, ev_quiet b, val_stream hb₂']; simp only [dS, hrows]
  rw [_root_.map_bind, lawWith_seq, ← law1, law1_calm (c := each p.N fun l => ask (In.kappa (k l) sid x.party l)) (o := false) (.each fun _ => calm_ask), hκ, PMF.pure_bind]
  dsimp only
  rw [_root_.map_bind, lawWith_seq, ← law1, law1_calm (c := each p.N fun l => spread (rows x.job M) <$> ask (In.stream (k l) sid x.party l)) (o := false)
    (.each fun _ => .map _ calm_ask), hs, PMF.pure_bind]
  dsimp only
  set W : Party p → Option (Parcel π) := fun l => ((dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires l).map fun a =>
    ⟨a.ct, a.c, a.kappa, if l ∈ seeded (listed M) x.party then [] else flat (rows x.job M) a.item⟩ with hWdef
  have hthrough : through (listed M) x.party = through M₀ x.party := through_congr (fun i => (hsome i).symm) _
  have hW : ∀ l, ev mat Γ H E g z b ((((M l).filter fun _ => l ≠ x.party).bind fun _ => dL z b₀ x.party sp fl coins l).elim (pure none)
      fun e => (fun m => some (⟨e.1, m, dκ g (yjob, M₀) x.party k l, if l ∈ seeded (listed M) x.party then [] else
        flat (rows x.job M) fun t => (through (listed M) x.party fun x_1 => dS g (yjob, M₀) x.party k x_1 t).at l -
          dS g (yjob, M₀) x.party k l t⟩ : Parcel π)) <$> masked (o l x.party).isSome e sid x.party l (dκ g (yjob, M₀) x.party k l) (k l)) r₂ =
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
        rcases hd : dL z b₀ x.party sp fl coins l with _ | e
        · rfl
        · simp only [Option.elim_some, Option.map_some, masked, ev_map, hthrough, dC]
          rw [ev_quiet b (x := In.mask _ _ _ _ _ _ _) rfl, val_mask hb₂']
  have hW' := ev_each (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b hW
  rw [_root_.map_bind, lawWith_seq, ← law1, law1_calm (o := false) ?calm]
  case calm => exact .each fun _ => .elim (.pure _) fun _ => .map _ (.map _ calm_ask)
  erw [hW']
  rw [PMF.pure_bind]
  dsimp only
  have B₂ : Books g z enc enc₀ (some c₀) ap r₂ b d₂.book
      { b₀ with signed := (x.party, enc₀ (.head (yjob, M₀) (dH g z b₀ (yjob, M₀) x.party sp fl k coins))) :: b₀.signed } :=
    ⟨h₂.books.enrolled, h₂.books.signed, h₂.books.links, h₂.books.below, fun y hy => (h₂.books.texts y hy).imp fun _ q =>
      ⟨q.1, q.2.mono (.refl _) (fun _ q => List.mem_cons_of_mem _ q) (fun _ q => q) fun _ q => q⟩⟩
  rw [_root_.map_bind]
  refine public_step F (.mapM (fun _ => calm_hash _) _) B₂ h₂.core fun dg r₃ e₃ nb₃ => ?_
  have hroll : roll (listed M) = roll M₀ := roll_congr fun i => (hsome i).symm
  have hWj : W x.party = none := by simp [hWdef, dH, dW]
  have hWs : ∀ l ∈ roll M₀, l ≠ x.party → (W l).isSome := fun l hl hne => by
    have hm₀ : (M₀ l).isSome := by simpa [roll] using hl
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (c₂.2.2 l hm₀)
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hm₀
    simp [hWdef, dH, dW, hm, hne, hu, Option.filter]
  have hWr : ∀ l u, W l = some u → l ∈ roll M₀ := fun l u hu => by
    by_contra hl
    have : M₀ l = none := by simpa [roll] using hl
    simp [hWdef, dH, dW, this] at hu
  have hjl : x.party ∈ roll M₀ := by simp [roll, l₃]
  have hlen : ∀ l u, W l = some u → u.item.length = if l ∈ seeded M₀ x.party then 0 else Keyed.Batch.rows (yjob, M₀) + 16 := by
    intro l u hu
    simp only [hWdef, Option.map_eq_some_iff] at hu
    obtain ⟨a', -, rfl⟩ := hu
    rw [seeded_congr hsome, hrows]
    split_ifs <;> simp [flat]
  have e₃' : ev mat Γ H E g z b ((roll M₀).mapM fun l => hash (.parcel (W l))) r₂ = (dg, r₃) := by rw [← hroll]; exact e₃
  have wires₃ := ev_parcels (b := b) F h₂.good (a := (yjob, M₀)) hl₂ T.honest W hWj hWs hWr hjl hlen (by rw [e₃']; exact nb₃)
  rw [e₃'] at wires₃
  dsimp only at wires₃
  have hzero : ∀ (v : Party p → Long) (t : Fin (p.rows + 16)), Keyed.Batch.rows (yjob, M₀) ≤ t.val → t.val < p.rows →
      (through M₀ x.party fun x_1 => spread (Keyed.Batch.rows (yjob, M₀)) (v x_1) t) = 0 := fun v t h₁ h₂ => by
    have : (fun x_1 => spread (Keyed.Batch.rows (yjob, M₀)) (v x_1) t) = fun _ => 0 := by
      funext x_1; simp only [spread]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this, through_zero]
  have hdW : (fun l => if l = x.party then none else (W l).map fun u => (⟨decide ((l, x.party) ∈ objs o), u.ct, u.c, u.kappa,
      embed (Keyed.Batch.rows (yjob, M₀)) u.item⟩ : Wire p π.bare)) = (dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires := by
    funext l
    simp only [hWdef, dH, dW]
    by_cases hl : l = x.party
    · subst hl; simp
    rw [if_neg hl]
    rcases hm : M₀ l with _ | m
    · simp
    simp only [Option.filter, hm, hl, ne_eq, not_false_eq_true, decide_true, if_true, Option.bind_some, Option.map_map]
    rcases hd : dL z b₀ x.party sp fl coins l with _ | e
    · rfl
    have hsp : decide ((l, x.party) ∈ objs o) = fl l := by simp [objs, hfl]
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq, hsp]
    congr 1
    by_cases hs : l ∈ seeded (listed M) x.party
    · simp only [hs, if_true]
      have hs' : l ∈ seeded M₀ x.party := (seeded_congr hsome _) ▸ hs
      funext t
      simp only [embed, List.getD_nil, ite_self, dC, dS]
      rw [through_at F.ok hs']; simp
    · simp only [hs, if_false]
      rw [← hrows]
      refine embed_flat fun t h₁ h₂ => ?_
      have h0 := hzero (fun x_1 => g.1 (.stream (k x_1) (yjob, M₀) x.party x_1)) t h₁ h₂
      simp only [dC, dS] at h0 ⊢
      rw [h0]
      simp only [spread]
      rw [if_neg (by omega), if_neg (by omega)]; simp [Poly.at]
  rw [hdW] at wires₃
  obtain ⟨L₃, G₃⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps F.ok
    ((roll M₀).mapM fun l => hash (.parcel (W l))) (r := r₂)
  rw [e₃'] at L₃ G₃
  have good₃ := G₃ h₂.good nb₃
  have B₃ := B₂.grow L₃
  rw [_root_.map_bind]
  refine public_step F (calm_gamma _ _ _) B₃ rfl fun γ r₄ e₄ nb₄ => ?_
  have hγ : γ = g.1 (.deal (yjob, M₀) x.party (dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires) := by
    have := ev_gamma (b := b) F good₃ sid x.party dg (by rw [e₄]; exact nb₄) (L₃.grows.batch hb₂') wires₃
    rw [e₄] at this; exact this
  subst hγ
  have hsig : (header (rows x.job M) (fun t => through (listed M) x.party fun x_1 => dS g (yjob, M₀) x.party k x_1 t)
      (g.1 (.deal (yjob, M₀) x.party (dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires))).sigma =
      (dH g z b₀ (yjob, M₀) x.party sp fl k coins).sigma := by
    simp only [dH, dC, hthrough, hrows]; rfl
  simp only [hsig]
  obtain ⟨L₄, G₄⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps F.ok (gamma sid x.party dg) (r := r₃)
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
  set hd' : Head p := ⟨dg, values (listed M) x.party (dH g z b₀ (yjob, M₀) x.party sp fl k coins).sigma⟩ with hhd
  set r₅ := r₄.next mat Γ H E g (.hash (.head sid x.party hd'))
  have L₅ : Later r₄ r₅ := next_later F.keeps F.ok r₄ _
  have good₅ : Good mat Γ H E g r₅ := next_good F.keeps F.ok good₄ _ nb₆
  have L := L₃.trans (L₄.trans L₅)
  -- the base relation at the new record
  have hR₃ := h₂.ev F (.mapM (fun _ => calm_hash (o := false) _) (roll M₀)) (k := (roll M₀).mapM fun l => hash (.parcel (W l)))
    (by rw [e₃']; exact nb₃)
  rw [e₃'] at hR₃
  have hR₄ := hR₃.ev F (calm_gamma (o := false) sid x.party dg) (by rw [e₄]; exact nb₄)
  rw [e₄] at hR₄
  have hR₅ := hR₄.hash F (.head sid x.party hd') nb₆
  dsimp only at hR₅
  -- facts on the header
  have hM₀ : p.f + 1 ≤ #{i | (M₀ i).isSome} := (by have := F.ok.2.1; omega : p.f + 1 ≤ p.T).trans c₂.1
  have hcoef : coefficients M₀ x.party hd'.sums = (dH g z b₀ (yjob, M₀) x.party sp fl k coins).sigma := by
    simp only [hhd]; rw [values_congr (fun i => (hsome i).symm), coefficients_values F.ok hM₀]
  have hdH : (dH g z b₀ (yjob, M₀) x.party sp fl k coins) = ⟨(dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires,
      coefficients M₀ x.party hd'.sums, g.1 (.deal (yjob, M₀) x.party (dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires)⟩ := by
    rw [hcoef]; rfl
  have fair : Fair g z (yjob, M₀) x.party (dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires := by
    intro l hl a' ha
    have hfl0 : fl l = false := by
      rcases ho : o l x.party with _ | σ
      · show (o l x.party).isSome = false; simp [ho]
      · exact (no_honest_objection F h rfl (List.mem_of_getElem? hx) hl T.honest h₂.good.wf (L₁.trans L₂)
          ((V.2 l x.party σ ho).1.mono L₂) (V.2 l x.party σ ho).2.1).elim
    have hdl : dL z b₀ x.party sp fl coins l = some ((z.link x.party l).1,
        (uniformKey p.C True z l (z.link x.party l).1).getD (z.link x.party l).2) := by
      simp only [dL, hfl0, Bool.false_eq_true, if_false]
      simp only [peek, T.honest, hl, if_false, not_false_eq_true, if_true]; rfl
    simp only [dH, dW, hdl] at ha
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨_, -, he⟩ := Option.bind_eq_some_iff.1 he
    cases Option.some.inj he
    exact ⟨hfl0, rfl, k l, rfl, by rw [hfl0]⟩
  have Lt : Later r r₅ := (L₁.trans L₂).trans L
  have B₅ := hR₅.books.sign (i := x.party) (m := (.header, g.2 (.hash (.head sid x.party hd'))))
    (l₀ := (x.party, enc₀ (.head (yjob, M₀) (dH g z b₀ (yjob, M₀) x.party sp fl k coins))) :: b₀.signed)
    (fun _ q => List.mem_cons_of_mem _ q)
    ⟨sid, hd', (yjob, M₀), (dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires, hash_logged F good₄ _ nb₆,
      (L₅.grows.batch (L₄.grows.batch (L₃.grows.batch hb₂'))), L₅.grows.wires (L₄.grows.wires wires₃), fair,
      by rw [← hdH]; exact List.mem_cons_self⟩
  have hW_some : ∀ l, (W l).isSome ↔ (M l).isSome ∧ l ≠ x.party := fun l => by
    simp only [hWdef, Option.isSome_map, dH, dW]
    rw [← l₂]
    rcases hm : M₀ l with _ | m
    · simp
    · by_cases hlj : l = x.party
      · simp [hlj]
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (c₂.2.2 l (by simp [hm]))
        simp [hlj, hu, Option.filter]
  refine (hR₅.rebook B₅).set ⟨T.honest, rfl, ⟨T.job.1.mono Lt.grows, Lt.grows.task T.job.2⟩,
    fun a₁ w₁ B₁ e => ⟨(T.key a₁ w₁ B₁ e).1, (T.key a₁ w₁ B₁ e).2.1, Lt.grows.get _ _ (T.key a₁ w₁ B₁ e).2.2⟩,
    Lt.grows.get _ _ T.nonce, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨T.same.1, rfl, rfl, by simp only [dC, hthrough], T.same.2.2.2.2.1, T.same.2.2.2.2.2.1, T.same.2.2.2.2.2.2.1, T.same.2.2.2.2.2.2.2⟩,
    T.objected, fun e he => (T.approved e he).imp fun _ q => ⟨q.1.mono Lt, q.2⟩, fun q => by simp at q, fun B₁ q => ?_⟩ q
  cases q
  refine ⟨(yjob, M₀), L₅.grows.listing (L₄.grows.listing (L₃.grows.listing hl₂)), rfl, ⟨sp, rfl, fun i m hm => by
    have hm' : M i = some m := hm
    show ((M i).getD _).2 = m.2; rw [hm']; rfl⟩, fun i => by rw [l₂], ⟨hd', W, (dH g z b₀ (yjob, M₀) x.party sp fl k coins).wires,
    rfl, congrArg some hdH, L₅.grows.wires (L₄.grows.wires wires₃), fun l => by simp only [hWdef, Option.map_map]; rfl, hW_some⟩, .inl ⟨i₃, i₄⟩, ?_⟩
  simp only [i₅]; rw [show ysaid = [] from i₆]; exact .nil
end Gyre.Keyed.Typed
