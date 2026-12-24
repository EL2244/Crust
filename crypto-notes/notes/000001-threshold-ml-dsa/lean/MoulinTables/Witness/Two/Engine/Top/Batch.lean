import MoulinTables.Witness.Two.Engine.Top.Plan
import MoulinTables.Witness.Engine.Top.Batch
import MoulinTables.Witness.Two.Engine.Top.Mail
import MoulinTables.Proof.Two.Engine.Rules

/-! # The batch in the topmost game, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire
open _root_.MoulinTables.Two.Run.Frame Over Honest Honest.Mail MoulinTables.Top SeedEngine.Specified.Witness
open MoulinTables.Honest (only_bind only_map only_call only_forM only_pure)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {V : Build (F.setting ∅ C')} {L : Layers V} {G : Digests L} {α β : Type}
  {H : Bytes → Out} {a : (z : L.Ask) → z.Ans} {b : (z : Digests.Ask L) → G.Ans z} {g : (z : Wire.Table F.R) → z.Val} {N : ℕ} {key : Key}

/-! ## Code that calls the build alone -/
variable (G H a b g) in
/-- Code of `Layers.turn` under the functions. -/
def flat (m : F.Code L.Call L.Ans α) : V.Game α := plain G H a b g (m.via G.route)
theorem flat_pure (x : α) : flat G H a b g (pure x) = pure x := rfl
theorem flat_bind (m : F.Code L.Call L.Ans α) (k : α → F.Code L.Call L.Ans β) : flat G H a b g (m >>= k) = flat G H a b g m >>= fun x => flat G H a b g (k x) := by
  simp only [flat, plain, via_bind]
theorem flat_map (m : F.Code L.Call L.Ans α) (k : α → β) : flat G H a b g (k <$> m) = k <$> flat G H a b g m := by simp only [flat, plain, via_map]
theorem flat_lift (m : V.Game α) : flat G H a b g (port (L.lift m)) = m := by
  rw [flat, plain, port, Layers.lift, via_via, via_via, via_via]
  conv_rhs => rw [← via_self m]
  congr 1
theorem flat_forM {ι : Type} (f : ι → V.Game Unit) (l : List ι) : flat G H a b g (l.forM fun i => port (L.lift (f i))) = l.forM f := by
  induction l with
  | nil => rfl
  | cons i l ih => erw [flat_bind, flat_lift]; exact congrArg _ (funext fun _ => ih)
theorem flat_each {n : ℕ} (f : Fin n → V.Game α) : flat G H a b g (each n fun i => port (L.lift (f i))) = each n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [each_succ, each_succ, flat_bind, flat_lift]; simp only [flat_bind, ih, flat_pure]

/-- The moves of the batch. -/
def Bare : Bytes ⊕ Digests.Move L → Prop
  | .inr (.inl ⟨.key .., _⟩) | .inr (.inl ⟨.draw _, _⟩) | .inr (.inl ⟨.start .., _⟩) | .inr (.inl ⟨.collect .., _⟩) | .inr (.inl ⟨.engine (.inl _), _⟩) => True
  | _ => False
variable (G H a b g N key) in
/-- The host under the functions. -/
abbrev served (x : Bytes ⊕ Digests.Move L) (s : F.Home × L.Rings) := plain G H a b g (answer G N key x s)
theorem served_engine (z : V.Post) (h) (s : F.Home × L.Rings) : served G H a b g N key (.inr (.inl ⟨.engine (.inl z), h⟩)) s = (·, s) <$> (call z.call : V.Game z.Ans) := by
  show flat G H a b g ((fun r => (r.1, r.2, s.2)) <$> ((·, s.1) <$> port (L.lift (call z.call)))) = _
  rw [flat_map, flat_map, flat_lift, Functor.map_map]
theorem served_draw (j h) (s : F.Home) (k : L.Rings) : served G H a b g N key (.inr (.inl ⟨.draw j, h⟩)) (s, k) =
    if s.desk.book.key = none then pure (none, s, k) else raise V (.draw j) >>= fun d : Option F.Dg => if d.isSome then
      let s' := { s with salts := update s.salts j (s.salts j + 1) }
      if k j = none then (each p.N fun l => V.top (.stream j (Layers.pair j l) L.label)) >>= fun r => pure (d, s', update k j (some r)) else pure (d, s', k)
    else pure (d, s, k) := by
  show flat G H a b g (L.turn N key 0 (.draw j) (s, k)) = _
  rw [Layers.turn, turn]
  by_cases c : s.desk.book.key = none
  · rw [if_pos c, if_pos c, pure_bind]; exact (congrArg _ (if_neg (by simp))).trans rfl
  · rw [if_neg c, if_neg c, bind_map_left, flat_bind]
    erw [flat_lift]
    refine congrArg _ (funext fun d => ?_)
    cases d
    · rfl
    · simp only [Option.isSome_some, true_and, if_true]
      split_ifs
      · rw [flat_bind, flat_each]; rfl
      · rfl
/-- The memory after a start. -/
def started (s : F.Home) (j : p.Party) : Option (F.Dg × (p.Party → F.Mac)) → F.Order ⊕ Bytes → F.Home
  | some b, .inl o => { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (b.1, o))) }
  | _, _ => s
theorem served_start (j x h) (s : F.Home) (k : L.Rings) : served G H a b g N key (.inr (.inl ⟨.start j x, h⟩)) (s, k) =
    if s.fixed ∧ s.desk.book.key ≠ none then (fun b : Option (F.Dg × (p.Party → F.Mac)) => (b, started s j b x, k)) <$> raise V (.start j x ()) else pure (none, s, k) := by
  show flat G H a b g ((fun r => (r.1, r.2, k)) <$> turn N L.ports key 0 (.start j x) s) = _
  rw [turn]
  split_ifs
  · rw [flat_map, flat_map]; erw [flat_lift]; rw [Functor.map_map]
    exact congrArg (· <$> _) (funext fun b => by cases b <;> cases x <;> rfl)
  · rfl
theorem served_collect (j n ρ h) (s : F.Home) (k : L.Rings) : served G H a b g N key (.inr (.inl ⟨.collect j n ρ, h⟩)) (s, k) =
    (s.runs j n).elim (pure (False, s, k)) fun r => (fun out : Option (F.setting ∅ C').Result => out.elim (False, s, k) fun out => let ρ := (s.pairs r.1).getD ρ; (True, { s with
      desk := { s.desk with book := (r.2.items r.1).foldl (fun B y => still ∅ C'.1 N B (.hold j y)) s.desk.book }
      pairs := update s.pairs r.1 (some ρ)
      mine := update s.mine j (learn (s.mine j) r.1 out ρ) }, k)) <$> raise V (.result j n) := by
  show flat G H a b g ((fun r => (r.1, r.2, k)) <$> turn N L.ports key 0 (.collect j n ρ) s) = _
  rw [turn]
  cases s.runs j n
  · rfl
  · simp only [Option.elim_some, flat_map]; erw [flat_lift]; rw [Functor.map_map]
    exact congrArg (· <$> _) (funext fun out => by cases out <;> rfl)
variable (F C' key) in
/-- The memory after the key. -/
def withKey (named : Option Public → Named F.R) (s : F.Home) : F.Home := let k := if KeyTest key.2 then some key.pub else none
  { s with
    desk := { s.desk with book := { s.desk.book with key := k, keyed := True } }
    mine := fun j => { s.mine j with s₁ := fun t l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) ((named k).s₁ t · l) j } }
variable (F C' key) in
/-- The calls that store the key. -/
def stores (ring : F.R.Slot × Entry → p.Party → F.words.R) (l : F.R.Slot × Entry) : (F.setting ∅ C').Call :=
  .store (.ring p.row.wideTop) l (coefficient key l.2 : F.words.R) (F.words.pts.fill (F.words.slot l.1) C'.1 (coefficient key l.2) (ring l))
variable (F C' key) in
@[inherit_doc stores] def grams (gr : Fin 128 → p.Party → F.L) (i : Fin 128) : (F.setting ∅ C').Call :=
  .store .wide i (F.up (gained p key i) : F.L) (F.ptsL.fill 0 C'.1 (F.up (gained p key i)) (gr i))
theorem served_key (nm ring gr h) (s : F.Home) (k : L.Rings) : served G H a b g N key (.inr (.inl ⟨.key nm ring gr, h⟩)) (s, k) =
    if s.desk.book.keyed then pure (s.desk.book.key, s, k) else if KeyTest key.2 then
      (univ.toList.forM fun l => (raise V (stores F C' key (ring (some key.pub)) l) : V.Game Unit)) >>= fun _ =>
      ((List.finRange 128).forM fun i => (raise V (grams F C' key (gr (some key.pub)) i) : V.Game Unit)) >>= fun _ => pure (some key.pub, withKey F C' key nm s, k)
    else pure (none, withKey F C' key nm s, k) := by
  show flat G H a b g ((fun r => (r.1, r.2, k)) <$> turn N L.ports key 0 (.key nm ring gr) s) = _
  rw [turn]
  by_cases c : s.desk.book.keyed
  · rw [if_pos c, if_pos c]; rfl
  rw [if_neg c, if_neg c]
  by_cases t : KeyTest key.2
  · simp only [withKey, if_pos t, Option.isSome_some, if_true, flat_map, flat_bind]
    erw [flat_forM, flat_forM]; simp only [_root_.map_bind]; rfl
  · simp only [withKey, if_neg t, Option.isSome_none, Bool.false_eq_true, if_false]; rfl
theorem served_free {H' a' b' g'} {x} (hx : Bare x) (s) : served G H a b g N key x s = served G H' a' b' g' N key x s := by
  obtain ⟨s, k⟩ := s
  rcases x with _ | ⟨x, h⟩ | _ <;> try exact hx.elim
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (z | _) <;> try exact hx.elim
  exacts [by rw [served_key, served_key], by rw [served_draw, served_draw], by rw [served_start, served_start], by rw [served_collect, served_collect],
    by rw [served_engine, served_engine]]
theorem step_free {σ : Type} {h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)} {H' a' b' g'} {q : G.Player α} (hq : Only Bare q) (s) :
    lawWith (step G H a b g h N key) q s = lawWith (step G H' a' b' g' h N key) q s := by
  induction q generalizing s with
  | ret x => rfl
  | draw l k ih => exact bind_congr_support l fun y hy => ih y (hq y hy) s
  | ask x k ih =>
    have e : step G H a b g h N key x s = step G H' a' b' g' h N key x s := congrArg (fun m => (lawWith h m s.2).map _) (served_free hq.1 s.1)
    exact (congrArg (PMF.bind · _) e).trans (congrArg _ (funext fun r => ih _ (hq.2 _) _))

/-! ## The moves of the coordinator on messages, on both sides -/
variable {X : F.Rules ∅ C'} {τ run g₁ val κ} (Z : Stage V X.profile τ run g₁ val κ) (P : (F.setting ∅ C').Program) {υ : F.Dg → F.Rounds}
/-- The moves of a batch whose requests hold the program `P`. -/
def Soon : Bytes ⊕ F.Turn ∅ C' (F.Mail ∅ C') → Prop
  | .inr (.key ..) | .inr (.fix _) | .inr (.draw _) | .inr (.collect ..) | .inr (.engine _) => True
  | .inr (.start _ x) => ∀ y, X.profile.parse x = some y → y.prog = P
  | _ => False
/-- A party reads its layer keys at its first salt. -/
def Keyed (κ : Sym2 p.Party → L.Secret) (s : F.Home) (k : L.Rings) : Prop := s.fixed ∧ ∀ j, let r : L.Ring := fun l => if l = j then none else some (κ s(j, l))
  (k j = none ∨ k j = some r) ∧ (0 < s.salts j → k j = some r)
/-- The two states. -/
def Twin (t : (F.Home × L.Rings) × Z.σ) (m : F.Home × (F.setting ∅ C').Real) : Prop :=
  t.1.1 = m.1 ∧ Keyed (fun e => κ e L.label) t.1.1 t.1.2 ∧ Rel Z P t.2 m.2
variable {Z P} (hP : P.Shape X.profile) (plain' : V.I = ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩)
theorem of_sims (x h x') {s k u y} (e : x.Reply (p.Party → F.Mac) (Layers.Post.Ans L) → Turn.Reply (p.Party → F.Mac) (fun z : F.Mail ∅ C' => Setting.Call.Ans _ z.call) x' → Prop)
    (i : Rel Z P u y) (sim : Sims Z P (fun r r' => e r.1 r'.1 ∧ r.2.1 = r'.2 ∧ Keyed (fun e => κ e L.label) r.2.1 r.2.2)
      (served G H a b g N key (.inr (.inl ⟨x, h⟩)) (s, k)) (plainOn H g (turn N (F.mailPorts ∅ C') key υ x' s))) :
    ∀ r ∈ (lawWith (step G H a b g Z.host N key) (move G x h) ((s, k), u)).support,
      ∃ r' ∈ (onMail X N H g key υ (typed g₁) (.inr x') (s, y)).support, e r.1 r'.1 ∧ Twin Z P r.2 r'.2 := by
  intro r hr
  rw [move, lawWith_call] at hr
  obtain ⟨r₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨r', hr', ⟨a₁, a₂, a₃⟩, a₄⟩ := sim u y i r₁ h₁
  exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨r', hr', rfl⟩, a₁, a₂, a₃, a₄⟩
include hP plain' in
theorem twin_move {x} (hx : Soon (X := X) P x) {t m} (i : Twin Z P t m) : ∀ r ∈ (lawWith (step G H a b g Z.host N key) (toTop G x) t).support,
    ∃ r' ∈ (onMail X N H g key υ (typed g₁) x m).support, r.1 = r'.1 ∧ Twin Z P r.2 r'.2 := by
  obtain ⟨⟨s, k⟩, u⟩ := t
  obtain ⟨_, y⟩ := m
  obtain ⟨rfl, ky, rel⟩ := i
  dsimp only at ky rel
  have one (c : (F.setting ∅ C').Call) (hc : ¬ Keyed.Proof.IsFix c := by rintro ⟨_, ⟨⟩⟩) (peek : ∀ i n l, c ≠ .peek i n l := by rintro _ _ _ ⟨⟩)
      (start : ∀ i x priv, c = .start i x priv → ∀ y, X.profile.parse x = some y → y.prog = P := by rintro _ _ _ ⟨⟩) : Sims Z P Eq (raise V c) (call c) :=
    Sims.call hP plain' c hc peek start
  rcases x with _ | x
  · exact hx.elim
  cases x <;> try exact hx.elim
  case key nm ring gr =>
    refine of_sims (.key nm ring gr) ⟨trivial, trivial⟩ (.key nm ring gr) (fun a b => a = b) rel ?_
    erw [served_key]
    rw [turn]
    by_cases c : s.desk.book.keyed
    · rw [if_pos c, if_pos c]; exact .pure ⟨rfl, rfl, ky⟩
    rw [if_neg c, if_neg c]
    by_cases t : KeyTest key.2
    · simp only [if_pos t, Option.isSome_some, if_true, plain_bind]
      erw [plain_forM, plain_forM]
      exact (Sims.forM (fun l => one (stores F C' key (ring (some key.pub)) l)) _).bind fun _ _ _ =>
        (Sims.forM (fun i => one (grams F C' key (gr (some key.pub)) i)) _).bind fun _ _ _ => .pure ⟨rfl, by simp only [withKey, if_pos t], ky⟩
    · simp only [if_neg t, Option.isSome_none, Bool.false_eq_true, if_false]
      exact .pure ⟨rfl, by simp only [withKey, if_neg t], ky⟩
  case fix kn =>
    intro r hr
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨((), s, y), ?_, rfl, rfl, ky, rel⟩
    rw [onMail, step_turn, turn, if_pos ky.1]
    exact (PMF.mem_support_map_iff ..).2 ⟨(((), s), y), mem_lawWith_pure.2 rfl, rfl⟩
  case draw j =>
    refine of_sims (.draw j) ⟨trivial, trivial⟩ (.draw j) (fun a b => a = b) rel ?_
    erw [served_draw]
    rw [turn]
    by_cases c : s.desk.book.key = none
    · rw [if_pos c, if_pos c]; exact .pure ⟨rfl, rfl, ky⟩
    rw [if_neg c, if_neg c, plain_map, plain_port, ← bind_pure_comp]
    refine (one (.draw j)).bind ?_
    rintro (_ | d) _ rfl
    · exact .pure ⟨rfl, rfl, ky⟩
    have fin {k' : L.Rings} (e : k' j = some fun l => if l = j then none else some (κ s(j, l) L.label)) (o : ∀ l, l ≠ j → k' l = k l) :
        Keyed (fun e => κ e L.label) { s with salts := update s.salts j (s.salts j + 1) } k' := ⟨ky.1, fun l => by
      by_cases z : l = j
      · subst z; exact ⟨.inr e, fun _ => e⟩
      · have := ky.2 l
        simp only [update_of_ne z, o l z]; exact this⟩
    simp only [Option.isSome_some, if_true]
    split_ifs with z
    · exact .still (fun x => ring_still _ _ x fun l => Z.stream j l L.label x) (.pure ⟨rfl, rfl, fin (update_self ..) fun l ne => update_of_ne ne ..⟩)
    · exact .pure ⟨rfl, rfl, fin ((ky.2 j).1.resolve_left z) fun _ _ => rfl⟩
  case start j x =>
    refine of_sims (.start j x) ⟨trivial, trivial⟩ (.start j x) (fun a b => a = b) rel ?_
    erw [served_start]
    rw [turn]
    split_ifs
    · rw [plain_map, plain_port]
      refine (one (.start j x ()) (start := by rintro _ _ _ ⟨⟩; exact hx)).map ?_
      rintro o _ rfl
      cases o <;> cases x <;> exact ⟨rfl, rfl, ky⟩
    · exact .pure ⟨rfl, rfl, ky⟩
  case collect j n ρ =>
    refine of_sims (.collect j n ρ) ⟨trivial, trivial⟩ (.collect j n ρ) (fun a b => a = b) rel ?_
    erw [served_collect]
    rw [turn]
    cases s.runs j n
    · exact .pure ⟨rfl, rfl, ky⟩
    · simp only [Option.elim_some, plain_map, plain_port]
      refine (one (.result j n)).map ?_
      rintro o _ rfl
      cases o <;> exact ⟨rfl, rfl, ky⟩
  case engine z =>
    have pass (z : F.Mail ∅ C') : plainOn H g (turn N (F.mailPorts ∅ C') key υ (.engine z) s) = (·, s) <$> call z.call := by
      rw [turn, plain_map, plain_port]; rfl
    cases z
    case hash z =>
      intro r hr
      obtain ⟨x, -, rfl, -⟩ := id rel
      rw [toTop] at hr
      erw [code_still (g := g₁) (hash := fun w => move G (.engine (.inl (.hash w)))) (fun w => ?_)] at hr
      · erw [fixed_of (expand_pure g₁ z)] at hr
        erw [PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr
        refine ⟨(typed g₁ z, s, y), ?_, rfl, rfl, ky, rel⟩
        rw [onMail, step_turn, pass]
        exact (PMF.mem_support_map_iff ..).2 ⟨((typed g₁ z, s), y), mem_lawWith_map.2 ⟨(typed g₁ z, y), by
          rw [lawWith_call]; exact (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩, rfl⟩
      · refine (lawWith_call ..).trans ?_
        show (lawWith Z.host (served G H a b g N key _ (s, k)) _).map _ = _
        erw [served_engine]
        rw [lawWith_map]
        erw [Z.hash w x, PMF.pure_map, PMF.pure_map]
        rfl
    case join j n m =>
      refine of_sims (.engine (.inl (.join j n m id))) ⟨trivial, trivial⟩ (.engine (.join j n m)) (fun a b => a = b) rel ?_
      erw [served_engine]
      rw [pass]; exact (one (.join j n m id)).map fun _ _ e => ⟨e, rfl, ky⟩
    case reply j n m =>
      refine of_sims (.engine (.inl (.reply j n m ()))) ⟨trivial, trivial⟩ (.engine (.reply j n m)) (fun a b => a = b) rel ?_
      erw [served_engine]
      rw [pass]; exact (one (.reply j n m ())).map fun _ _ e => ⟨e, rfl, ky⟩
    case verdict j n m =>
      refine of_sims (.engine (.inl (.verdict j n m))) ⟨trivial, trivial⟩ (.engine (.verdict j n m)) (fun a b => a = b) rel ?_
      erw [served_engine]
      rw [pass]; exact (one (.verdict j n m)).map fun _ _ e => ⟨e, rfl, ky⟩
include hP plain' in
theorem twin_run {q : F.MailPlayer ∅ C' α} (hq : Only (Soon (X := X) P) q) {t m} (i : Twin Z P t m) :
    ∀ r ∈ (lawWith (step G H a b g Z.host N key) (q.via (toTop G)) t).support,
      ∃ r' ∈ (lawWith (onMail X N H g key υ (typed g₁)) q m).support, r.1 = r'.1 ∧ Twin Z P r.2 r'.2 := by
  induction q generalizing t m with
  | ret x => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨(x, m), mem_lawWith_pure.2 rfl, rfl, i⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih y (hq y hy) i r hr).imp fun _ z => ⟨(PMF.mem_support_bind_iff ..).2 ⟨y, hy, z.1⟩, z.2⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y', hy', e, i'⟩ := twin_move (υ := υ) hP plain' hq.1 i y hy
    obtain ⟨r', hr', z⟩ := ih _ (hq.2 _) i' r hr
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨y', hy', e ▸ hr'⟩, z⟩

/-! ## The whole batch -/
theorem bare_via {Q : Type} {R : Q → Type} {f : (x : Q) → G.Player (R x)} (hf : ∀ x, Only Bare (f x)) (q : Prog Q R α) : Only Bare (q.via f) :=
  MoulinTables.Wire.Witness.only_via hf q
theorem bare_top {q : F.MailPlayer ∅ C' α} (hq : Only (Soon (X := X) P) q) : Only Bare (q.via (toTop G)) := by
  induction q with
  | ret x => trivial
  | draw l k ih => exact fun y hy => ih y (hq y hy)
  | ask x k ih =>
    refine only_bind ?_ fun r => ih r (hq.2 r)
    have hx := hq.1
    rcases x with _ | x
    · exact hx.elim
    cases x <;> try exact hx.elim
    case engine z => cases z <;> first | exact only_call trivial | exact bare_via (fun _ => by exact only_call trivial) _
    all_goals first | exact only_call trivial | trivial
theorem soon_mail {write lead back d} (lay : ∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) :
    Only (Soon (X := X) ((Honest.order fun _ => d).program (X.layout (Honest.order fun _ => d)))) (prepareMail X write lead back d) := by
  set P := (Honest.order (F := F) fun _ => d).program (X.layout (Honest.order fun _ => d))
  have fold {α : Type} {f : α → p.Party → F.MailPlayer ∅ C' α} (h : ∀ a j, Only (Soon (X := X) P) (f a j)) (l : List p.Party) (a) :
      Only (Soon (X := X) P) (l.foldlM f a) := by
    induction l generalizing a with
    | nil => trivial
    | cons j l ih => rw [List.foldlM_cons]; exact only_bind (h ..) ih
  have one (x) (h : Soon (X := X) P (.inr x)) : Only (Soon (X := X) P) (mail (.inr x)) := only_call h
  refine only_bind (one _ trivial) fun _ => only_bind (one _ trivial) fun _ => only_bind (fold (fun _ j => only_map _ (one (.draw j) trivial)) ..) fun salt =>
    only_bind (fold (fun _ j => only_map _ (one (.start j _) fun y hy => ?_)) ..) fun _ =>
      only_bind (MoulinTables.Wire.Witness.only_via (fun z => by cases z <;> first | trivial | exact only_call trivial) _) fun _ =>
      only_bind (only_forM (fun j => only_bind (one (.collect j 1 0) trivial) fun _ => only_pure _) _) fun _ => only_pure _
  simp only [Rules.profile] at hy
  split_ifs at hy
  cases hy
  show (Honest.order salt).program (X.layout (Honest.order salt)) = _
  rw [lay]; rfl
/-- The calls of the set-up pass through the game. -/
theorem law_posted {σ : Type} {h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)} {q : Prog V.Post Build.Post.Ans α}
    (hq : Only (fun z => ∀ j a x, z ≠ .stream j a x) q) (s u) : lawWith (step G H a b g h N key) (q.via (posted G)) (s, u) =
      (lawWith h (q.via fun z : V.Post => (call z.call : V.Game z.Ans)) u).map fun r => (r.1, s, r.2) := by
  induction q generalizing u with
  | ret x => exact (PMF.pure_map (fun r : α × σ => (r.1, s, r.2)) (x, u)).symm
  | draw l k ih => exact (bind_congr_support l fun y hy => ih y (hq y hy) u).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have one (h') : lawWith (step G H a b g h N key) (move G (.engine (.inl z)) h') (s, u) = (h z.call u).map fun r => (r.1, s, r.2) := by
      rw [move, lawWith_call]
      show (lawWith h (served G H a b g N key _ s) u).map _ = _
      rw [served_engine, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    have e : lawWith (step G H a b g h N key) (posted G z) (s, u) = (h z.call u).map fun r => (r.1, s, r.2) := by
      cases z <;> first | exact one _ | exact absurd rfl (hq.1 _ _ _)
    refine (lawWith_seq ..).trans ?_
    rw [e, PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun r => ih r.1 (hq.2 _) r.2)) ?_
    rw [← PMF.map_bind]
    exact congrArg _ ((lawWith_seq h (call z.call : V.Game z.Ans) _ u).trans (by rw [lawWith_call])).symm

theorem batch : Batch := by
  intro p F C' X V L G k N ε key d rid write lead back τ run g val κ Z a t υ J ht ha lay rd P tb bk plain' name off src
  have fits : (Honest.order (F := F) fun _ => d).Fits := by have := a.2; simp only [Order.Fits, Honest.order]; omega
  have gd := ((programGood p F ∅ C' X J.frame J.rules).1.good (.inl (Honest.order fun _ => d)) _ (if_pos fits)).1
  let H : Bytes → Out := fun _ => Classical.arbitrary _
  let a' : (z : L.Ask) → z.Ans := fun z => (L.law z).support_nonempty.some
  let b : (z : Digests.Ask L) → G.Ans z := fun z => (G.law z).support_nonempty.some
  let g₀ : (z : Wire.Table F.R) → z.Val := fun z => z.law.support_nonempty.some
  let s₀ : F.Home × L.Rings := ({ fixed := True }, fun _ => none)
  let u₀ := Z.at' { Real.first Z.idle with known := some fun _ => Z.idle }
  obtain ⟨r, hr⟩ := (lawWith (step G H a' b g₀ Z.host N key) ((prepareMail X write lead back d).via (toTop G)) (s₀, u₀)).support_nonempty
  obtain ⟨r', hr', e, i₁, i₂, -⟩ := twin_run (υ := fun _ => υ) (P := P) gd.shape plain' (soon_mail lay) (t := (s₀, u₀))
    (m := ({ fixed := True }, { Real.first tb with known := some fun _ => tb })) ⟨rfl, ⟨trivial, fun _ => ⟨.inl rfl, fun c => absurd c (lt_irrefl 0)⟩⟩, rel_first⟩ r hr
  obtain ⟨e', m, salts⟩ := mail_all (N := N) (H := H) (g := g₀) (υ := fun _ => υ) (hash := typed g) (lead := lead) programGood (setting_ok F J.sets.1 J.sets.2) J ht tb tb ha lay rd bk name off r' hr'
  obtain ⟨o, ⟨s, rings⟩, u⟩ := r
  dsimp only at e i₁ i₂
  refine ⟨s, rings, u, fun H' a'' b' g' => ?_, ?_, fun j hj => (i₂.2 j).2 (i₁ ▸ salts j hj)⟩
  · have op : Only (fun z : V.Post => ∀ j a x, z ≠ .stream j a x) (opening V τ run) :=
      only_bind (MoulinTables.Wire.Witness.only_via (fun _ => only_call nofun) _) fun _ => only_forM (fun _ => only_call nofun) _
    refine mem_lawWith_seq.2 ⟨((), s₀, u₀), ?_, ?_⟩
    · rw [law_posted op]; exact (PMF.mem_support_map_iff ..).2 ⟨_, Z.opens, rfl⟩
    · rw [step_free (H' := H) (a' := a') (b' := b) (g' := g₀) (bare_top (soon_mail lay)), ← e', ← e]; exact hr
  · have same : (tb.mix tb).src rid = (tb.mix (table F C' fun _ => υ)).src rid := MoulinTables.Run.Top.mix_src _ _ _ _ fun U c => (congrFun src U).trans (if_neg c)
    obtain ⟨salt, e₀, out, x₁, x₂, x₃, x₄, v, rfl, x₅⟩ := m
    refine ⟨salt, e₀, out, i₁ ▸ x₁, i₁ ▸ x₂, ?_, i₁ ▸ x₄, v, rfl, fun j => (x₅ j).trans ?_⟩
    · exact same ▸ x₃
    · simp only [Live.result, Live.world, Plan.live]
      erw [same]; rfl

end MoulinTables.Two.Run.Top
