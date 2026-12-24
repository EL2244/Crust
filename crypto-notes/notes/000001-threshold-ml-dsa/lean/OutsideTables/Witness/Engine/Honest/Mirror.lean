import OutsideTables.Witness.Engine.Honest.After
import OutsideTables.Proof.Engine.Over.Whole

/-! # After the batch the run has the law of the game on messages -/
noncomputable section
namespace OutsideTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Over.Hand
open MoulinTables (Name)

theorem bind_on {α β : Type} {l : PMF α} {f g : α → PMF β} (h : ∀ a ∈ l.support, f a = g a) : l.bind f = l.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases z : l a = 0
  · simp [z]
  · rw [h a z]
/-- A program behind a change of calls has the law of the program, seen through `see`. -/
theorem law_via {Q Q' σ τ α : Type} {A : Q → Type} {A' : Q' → Type} {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q') → τ → PMF (A' x × τ)}
    {f : (x : Q) → Prog Q' A' (A x)} {see : τ → σ} {Inv : τ → Prop} {ok : Q → Prop}
    (step : ∀ x t, ok x → Inv t → (lawWith h' (f x) t).map (fun r => (r.1, see r.2)) = h x (see t) ∧ ∀ r ∈ (lawWith h' (f x) t).support, Inv r.2)
    {P : Prog Q A α} (only : Only ok P) {t} (i : Inv t) :
    (lawWith h' (P.via f) t).map (fun r => (r.1, see r.2)) = lawWith h P (see t) ∧ ∀ r ∈ (lawWith h' (P.via f) t).support, Inv r.2 := by
  induction P generalizing t with
  | ret a => exact ⟨PMF.pure_map .., fun r hr => by rw [mem_lawWith_pure.1 hr]; exact i⟩
  | draw l k ih =>
    refine ⟨(PMF.map_bind ..).trans (bind_on fun b hb => (ih b (only b hb) i).1), fun r hr => ?_⟩
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b (only b hb) i).2 r hr
  | ask x k ih =>
    obtain ⟨e, s⟩ := step x t only.1 i
    refine ⟨?_, fun r hr => ?_⟩
    · show (lawWith h' (f x >>= fun r => (k r).via f) t).map _ = (h x (see t)).bind _
      rw [lawWith_seq, ← e, PMF.map_bind, PMF.bind_map]
      exact bind_on fun r hr => (ih r.1 (only.2 _) (s r hr)).1
    · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith h' (f x >>= fun r => (k r).via f) t).support from hr)
      exact (ih y.1 (only.2 _) (s y hy)).2 r hr

variable {p : Profile} {F : Frame p} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {key : Key} {υ : F.Dg → F.Rounds} {α γ Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)}
theorem plain_port (m : Prog Q A α) : plainOn H g (port m) = m := by
  rw [plainOn, port, via_via]; simp only [via_call]; exact via_self m
theorem plain_bind (m : F.Code Q A α) (k : α → F.Code Q A γ) : plainOn H g (m >>= k) = plainOn H g m >>= fun a => plainOn H g (k a) := via_bind ..
theorem plain_map (m : F.Code Q A α) (k : α → γ) : plainOn H g (k <$> m) = k <$> plainOn H g m := via_map ..
theorem step_turn (x s u) : stepOn Cs cap H g E h key υ (.inr x) (s, u) =
    (lawWith h (plainOn H g (turn Cs cap E key υ x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem plain_outer (c : With F.R Bytes (fun _ => Out) α) (u : τ) : lawWith h (plainOn H g (outer c)) u = (fixed (oracles H g) c).map (·, u) := by
  induction c with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => rcases z with z | z <;> exact ih _
theorem plain_wired (x s u) : lawWith h (plainOn H g (wired ∅ C' Cs cap key x s)) u =
    (fixed (oracles H g) (move ∅ C'.1 Cs cap key x (s.desk, { shifts := s.shifts }))).map fun r => ((r.1, { s with desk := r.2.1, shifts := r.2.2.shifts }), u) := by
  rw [wired_eq, plain_map, lawWith_map, plain_outer, PMF.map_comp]; rfl

/-- What is named on messages: the slots of the frame and the points `y` of `C⁺`. -/
def namedBy (y : (F.setting ∅ C').Outs) : Named F.R := { parts {} with points l := learn fun k n => y k n l }
/-- The moves after the batch with the name `b`. -/
def Later (b : Name) (ν : Named F.R) : Bytes ⊕ Move F.R → Prop
  | .inr (.hand _ b' ν') => b' = b ∧ ν' = ν
  | .inr (.call (.join _ b')) => b' = b
  | .inr x => Frame.Late x
  | .inl _ => True
/-- The state of the game on messages that a memory stands for, with the nonces and kits `I`. -/
def seen (ν : Named F.R) (I : MoulinTables.Vault p.helpers) (s : F.Home) : Desk F.R × Vault p :=
  ({ s.desk with book := wear Set.univ s.desk.book, named b := (s.desk.named b).map fun _ => ν }, { items := I, shifts := s.shifts })
/-- What stays after the batch. -/
structure Kept (key : Key) (o : F.Order) (rid : F.Dg) (s : F.Home) : Prop where
  (key : s.desk.book.key = some key.pub) (points : s.desk.key = fun _ => {}) (order : s.desk.book.orders (F.number rid) = some o.toOrder)
  (runs : ∀ a, s.runs a 1 = some (rid, o)) (done : ∀ a, (a, 1) ∈ s.done ↔ (a, F.number rid) ∈ s.desk.handed)
  (named : ∀ ν ∈ s.desk.named (F.number rid), ν = parts {}) (clash : ¬ s.clash)
/-- Nonces, kits, screens and factors are those of the streams `t`. -/
def Gives (C' : Sets p.Helper p.h) (g : (z : Wire.Table F.R) → z.Val) (key : Key) (rid : F.Dg) (t : F.Streams) (I : MoulinTables.Vault p.helpers) : Prop :=
  ∀ a, I.nonces (item rid a) = nonceOf C' t key.2 (I.nonces (item rid a)).mask a ∧ I.kits (item rid a) = kitOf C' t a ∧ Keys t a (g (.guards (item rid a)))

variable {X : F.Rules ∅ C'} {o : F.Order} {rid : F.Dg} {t : F.Streams} {y : (F.setting ∅ C').Outs} {u : τ} {I : MoulinTables.Vault p.helpers} {s : F.Home} {k ε ε'}
theorem late_step (i : Kept key o rid s) {x : Move F.R} (hx : Signing x) (ν : Named F.R) :
    ((lawWith h (plainOn H g (wired ∅ C' Cs cap key x s)) u).map fun r => (r.1.1, seen ν I r.1.2)) =
      fixed (oracles H g) (move ∅ C'.1 Cs cap key x (seen ν I s)) ∧
    ∀ r ∈ (lawWith h (plainOn H g (wired ∅ C' Cs cap key x s)) u).support, Kept key o rid r.1.2 ∧ r.2 = u := by
  have st (r) (hr : r ∈ (fixed (oracles H g) (move ∅ C'.1 Cs cap key x (s.desk, { shifts := s.shifts }))).support) : Over.Still s.desk r.2.1 := by
    rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact lawWith_leaves (move_still x hx) _ z hz
  rw [plain_wired]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [show fixed (oracles H g) (move ∅ C'.1 Cs cap key x (seen ν I s)) = _ from
      (move_same (W := (seen ν I s).1) (V := (seen ν I s).2) (W₀ := s.desk) (V₀ := { shifts := s.shifts }) x hx rfl rfl).fixed_eq _, fixed_map, PMF.map_comp]
    refine bind_on fun r hr => congrArg PMF.pure ?_
    simp only [comp, seen, Over.lifted]
    rw [(st r hr).1]
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, b, c⟩ := st z hz
    exact ⟨⟨b.trans i.key, by rw [a]; exact i.points, (congrFun c _).trans i.order, i.runs, by rw [a]; exact i.done, by rw [a]; exact i.named, i.clash⟩, rfl⟩

theorem hand_step (J : Joined Cs X k ε ε') (fits : o.toOrder.Fits) (ps : Passed X E h key o rid t y u) (gv : Gives C' g key rid t I) (i : Kept key o rid s) (a : p.Helper) :
    ((lawWith h (plainOn H g (turn Cs cap E key υ (.hand a 1 {}) s)) u).map fun r => (r.1.1, seen (namedBy y) I r.1.2)) =
      fixed (oracles H g) (move ∅ C'.1 Cs cap key (.hand a (F.number rid) (namedBy y)) (seen (namedBy y) I s)) ∧
    ∀ r ∈ (lawWith h (plainOn H g (turn Cs cap E key υ (.hand a 1 {}) s)) u).support, Kept key o rid r.1.2 ∧ r.2 = u := by
  letI := exactDraws
  have G : Given X ε ε' := ⟨J.layer.ok, J.layer.rings, J.frame, J.rules, J.layer.sub⟩
  have ord : (seen (namedBy y) I s).1.book.orders (F.number rid) = some o.toOrder := i.order
  obtain ⟨hd, named, out, ht, las, res⟩ := ps.result
  rw [show seen (namedBy y) I s = ((seen (namedBy y) I s).1, (seen (namedBy y) I s).2) from rfl]
  simp only [turn, move, i.runs a, ord, Option.elim_some]
  by_cases dn : (a, 1) ∈ s.done
  · rw [if_pos dn, if_neg fun r => r.2.2.2.1 ((i.done a).1 dn)]
    exact ⟨PMF.pure_map .., fun r hr => by rw [mem_lawWith_pure.1 hr]; exact ⟨i, rfl⟩⟩
  have hk : s.desk.book.key ≠ none := by rw [i.key]; nofun
  have n₁ : s.desk.naming (F.number rid) (parts {}) = parts {} := by
    rw [Desk.naming, i.points]
    cases e : s.desk.named (F.number rid) with
    | none => rfl
    | some ν => rw [i.named ν e]; rfl
  have n₂ : (seen (namedBy y) I s).1.naming (F.number rid) (namedBy y) = namedBy y := by
    simp only [Desk.naming, seen, i.points]
    cases s.desk.named (F.number rid) <;> rfl
  rw [if_neg dn, if_pos ⟨notMem_empty _, hk, fits, fun q => dn ((i.done a).2 q), fun _ _ _ => Set.mem_univ _⟩, n₁, n₂, plain_bind, plain_port, lawWith_seq,
    (res a).1, PMF.pure_bind, fold_commit (W := (seen (namedBy y) I s).1) _ (F.number rid) _ (split_sums G.profile G.rings G.within C'.2 _) _ hk fun _ _ => Set.mem_univ _, pure_bind]
  obtain ⟨cm, tr, form⟩ := counted_form (cap := cap) (F.number rid) (List.range o.attempts) s.desk.book
  have fl : (List.range o.attempts).foldl (fun B i => counted cap B (nameOf (F.number rid) i)) s.desk.book =
    { s.desk.book with committed := cm, tries := tr } := form s.desk.book.made
  have fr : countedAll cap (F.number rid) (List.range o.attempts) (seen (namedBy y) I s).1.book =
    { s.desk.book with made := Set.univ, committed := cm, tries := tr } := form _
  simp only [Option.elim_some, fl, fr]
  have nm : (fun b => (update s.desk.named (F.number rid) (some (parts {})) b).map fun _ => namedBy y) =
      update (fun b => (s.desk.named b).map fun _ => namedBy y) (F.number rid) (some (namedBy y)) := by
    funext b; by_cases e : b = F.number rid <;> simp [e]
  have kn : ∀ ν ∈ update s.desk.named (F.number rid) (some (parts {})) (F.number rid), ν = parts {} := fun ν e => by simpa [eq_comm] using e
  by_cases all : ∀ i < o.attempts, nameOf (F.number rid) i ∈ cm
  swap
  · rw [if_neg all, if_neg all]
    exact ⟨(PMF.pure_map ..).trans (by simp only [seen, nm]; rfl),
      fun r hr => by rw [mem_lawWith_pure.1 hr]; exact ⟨⟨i.key, i.points, i.order, i.runs, i.done, kn, i.clash⟩, rfl⟩⟩
  rw [if_pos all, if_pos all]
  let P := o.program (X.layout o)
  let rc : (F.setting ∅ C').Record := ⟨.inl o, ⟨P, o.fresh, fun _ c => c.elim⟩, hd.car, hd.las, fun _ => some (), named, P.depth, fun _ _ => none,
    fun _ _ => none, fun _ => none, False, none⟩
  have hh : rc.hand t = hd := by
    subst ht
    obtain ⟨_, _, _, _⟩ := hd
    simp only [Record.hand, rc, Hand.mk.injEq, true_and, and_self, and_true]
    funext _ c; exact c.elim
  have pts : (fun k n => (((out a).held k n).map (·.point)).getD 0) =
      fun k n => (((rc.result t () rid a (out a).digest (fun _ => none) y).held k n).map (·.point)).getD 0 := by
    funext k n
    rw [(res a).2 k n]
    simp only [Record.result, Record.run, hh, Option.map_map]; rfl
  have same := same_learn (j := a) (d := (out a).digest) (got := fun _ => none) (B := rc) (y := y) (V := { items := I, shifts := s.shifts }) valuesOut G rfl fits
    (hh ▸ las) le_rfl gv (z := (namedBy y).points) (fun _ => rfl) (g .locks)
    (k := ((truth key {} (g .locks) 0).fill C'.1 0 (fun l => { toKeyPart := s.desk.key l }) a).toKeyPart) (by simp only [Mine.fill, truth, i.points]; rfl)
  rw [← pts] at same
  have mat : Desk.matrix { (seen (namedBy y) I s).1 with
      book := { s.desk.book with made := Set.univ, committed := cm, tries := tr }, named := update (seen (namedBy y) I s).1.named (F.number rid) (some (namedBy y)) } =
      key.1.2 := by simp only [Desk.matrix, i.key, Option.map_some, Option.getD_some]; rfl
  have lk {δ : Type} (c : F.R.L × F.R.K → F.Code Q A δ) : plainOn H g (look .locks >>= c) = plainOn H g (c (g .locks)) := rfl
  rw [lk, plain_map, ← outer_hand, lawWith_map, plain_outer, fixed_bind, Calm.fixed_points, PMF.pure_bind, mat, fixed_map,
    hand_congr ∅ Cs same (ν := parts {}) (ν' := namedBy y) rfl rfl key.1.2 a (y' := fun n => Mine.noise _ (namedBy y) n a) fun n hn => by
      have := noise_same same (ν := parts {}) (ν' := namedBy y) rfl rfl a n hn
      rwa [noise_exact, noise_exact] at this]
  refine ⟨?_, fun r hr => ?_⟩
  · simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun w => by simp only [comp, seen, nm])
  · rw [PMF.map_comp] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨⟨i.key, i.points, i.order, i.runs, fun l => by simp [i.done l], kn, i.clash⟩, rfl⟩

/-- **After the batch the run has the law of the game on messages,** behind any ports and under fixed oracles: output, book but for the made items, hand-offs and
shifts. No two requests get one name. -/
theorem afterBatch (J : Joined Cs X k ε ε') (fits : o.toOrder.Fits) (ps : Passed X E h key o rid t y u) (gv : Gives C' g key rid t I)
    {P : Wire.Player F.R α} (only : Only (Later (F.number rid) (namedBy y)) P) (i : Kept key o rid s) :
    (lawWith (stepOn Cs cap H g E h key υ) (P.via (lower β B o)) (s, u)).map (fun r => (r.1, seen (namedBy y) I r.2.1)) =
      lawWith (wire (H := H) (g := g) (C' := C'.1) (Cs := Cs) (cap := cap) (key := key)) P (seen (namedBy y) I s) ∧
    ∀ r ∈ (lawWith (stepOn Cs cap H g E h key υ) (P.via (lower β B o)) (s, u)).support, ¬ r.2.1.clash := by
  letI := exactDraws
  refine (law_via (see := fun z : F.Home × τ => seen (namedBy y) I z.1) (Inv := fun z => Kept key o rid z.1 ∧ z.2 = u) ?_ only (t := (s, u)) ⟨i, rfl⟩).imp_right
    fun m r hr => (m r hr).1.clash
  clear i
  rintro x ⟨s, u'⟩ hx ⟨i, eu⟩
  obtain rfl : u = u' := eu.symm
  dsimp only at i ⊢
  have turned {x : F.Turn ∅ C' Z} {μ : PMF (x.Reply β B × Desk F.R × Vault p)}
      (e : ((lawWith h (plainOn H g (turn Cs cap E key υ x s)) u).map fun r => (r.1.1, seen (namedBy y) I r.1.2)) = μ ∧
        ∀ r ∈ (lawWith h (plainOn H g (turn Cs cap E key υ x s)) u).support, Kept key o rid r.1.2 ∧ r.2 = u) :
      ((lawWith (stepOn Cs cap H g E h key υ) (askOn β B (.inr x)) (s, u)).map fun r => (r.1, seen (namedBy y) I r.2.1)) = μ ∧
        ∀ r ∈ (lawWith (stepOn Cs cap H g E h key υ) (askOn β B (.inr x)) (s, u)).support, Kept key o rid r.2.1 ∧ r.2.2 = u := by
    rw [askOn, lawWith_call, step_turn, PMF.map_comp]
    exact ⟨e.1, fun r hr => by obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact e.2 z hz⟩
  have late (x : Move F.R) (hx : Frame.Late x) : ((lawWith (stepOn Cs cap H g E h key υ) (askOn β B (.inr (.late x))) (s, u)).map fun r =>
      (r.1, seen (namedBy y) I r.2.1)) = fixed (oracles H g) (move ∅ C'.1 Cs cap key x (seen (namedBy y) I s)) ∧
      ∀ r ∈ (lawWith (stepOn Cs cap H g E h key υ) (askOn β B (.inr (.late x))) (s, u)).support, Kept key o rid r.2.1 ∧ r.2.2 = u := by
    refine turned ?_
    rw [turn, if_pos hx]
    by_cases he : ∃ a S, x = .enrol a S
    swap; · exact late_step i (signing_of hx he) _
    obtain ⟨a, S, rfl⟩ := he
    rw [plain_wired, show seen (namedBy y) I s = ((seen (namedBy y) I s).1, (seen (namedBy y) I s).2) from rfl]
    simp only [move, show (seen (namedBy y) I s).1.book.key = s.desk.book.key from rfl]
    split_ifs
    · simp only [fixed_bind, Calm.fixed_points, PMF.pure_bind, fixed_map, PMF.map_comp]
      rw [enrol_congr (m' := (Calm.truthAt g key I 0).fill C'.1 ((seen (namedBy y) I s).1.naming 0).slot ((seen (namedBy y) I s).1.naming 0).points a)
        (by simp only [Mine.fill, Calm.truthAt, truth, Desk.naming, seen])]
      exact ⟨rfl, fun r hr => by obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨i, rfl⟩⟩
    · simp only [fixed_pure, PMF.pure_map]
      exact ⟨trivial, fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨i, rfl⟩⟩
  rcases x with z | x
  · rw [lower, askOn, lawWith_call]
    have : stepOn Cs cap H g E h key υ (.inl z) (s, u) = .pure (H z, s, u) := PMF.pure_map ..
    rw [this]
    exact ⟨PMF.pure_map .., fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨i, rfl⟩⟩
  cases x
  case hand a b ν => obtain ⟨rfl, rfl⟩ := hx; exact turned (hand_step J fits ps gv i a)
  case call x =>
    cases x
    case join j b =>
      obtain rfl : b = F.number rid := hx
      have fl : s.file rid o = s := by
        have c : (s.clash ∨ o.toOrder ≠ o.toOrder) = s.clash := by simp
        simp only [Home.file, i.order, c]
      obtain ⟨e₁, e₂⟩ := late_step (h := h) (H := H) (g := g) (Cs := Cs) (cap := cap) (u := u) (I := I) i (x := .call (.join j (F.number rid))) (fun _ => trivial) (namedBy y)
      have tn : lawWith h (plainOn H g (turn Cs cap E key υ (.join j o) s)) u =
          (lawWith h (plainOn H g (wired ∅ C' Cs cap key (.call (.join j (F.number rid))) s)) u).map fun r => ((r.1.1.1, r.1.2), r.2) := by
        rw [turn, if_neg (by rw [i.key]; nofun), plain_bind, plain_port, lawWith_seq, ps.name, PMF.pure_bind, fl, plain_map, lawWith_map]
      have no (r) (hr : r ∈ (lawWith h (plainOn H g (wired ∅ C' Cs cap key (.call (.join j (F.number rid))) s)) u).support) : r.1.1.2 = none := by
        rw [plain_wired, move, if_pos (by trivial), Calm.fixed_sending, PMF.map_comp] at hr
        obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        rfl
      rw [lower, lawWith_map, askOn, lawWith_call, step_turn, tn]
      simp only [PMF.map_comp]
      refine ⟨Eq.trans ?_ e₁, fun r hr => by obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact e₂ z hz⟩
      exact bind_on fun r hr => congrArg PMF.pure (Prod.ext (Prod.ext rfl (no r hr).symm) rfl)
    all_goals exact late _ hx
  all_goals exact late _ hx

end OutsideTables.Run.Honest
